module

public import Mathlib

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# ONCOMATH — concrete continuous-time treatment-order dominance

Includes the algebraic core, Euler estimates, invariant ODE existence and
finite-schedule dominance for the exact two-type example. The general
branching-process probability interpretation and full manuscript are outside
this formalization. Independent verification of this revision is pending.
-/

namespace ONCOMATH

noncomputable section

open scoped BigOperators

section GeneralBracket

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Backward survival vector field. -/
def field (M : ι → ι → ℝ) (b q : ι → ℝ) (i : ι) : ℝ :=
  (∑ j, M i j * q j) - b i * q i ^ 2

/-- Algebraic action of the Jacobian of `field` on a vector. -/
def jacAction (M : ι → ι → ℝ) (b q z : ι → ℝ) (i : ι) : ℝ :=
  (∑ j, M i j * z j) - 2 * b i * q i * z i

def bracket (A B : ι → ι → ℝ) (a b q : ι → ℝ) (i : ι) : ℝ :=
  jacAction A a q (field B b q) i - jacAction B b q (field A a q) i

/-- General cancellation of cubic terms, for any finite number of types.
The diagonal quadratic terms are included in the sum in this equivalent
version of the manuscript's identity. -/
theorem bracket_expansion (A B : ι → ι → ℝ) (a b q : ι → ℝ) (i : ι) :
    bracket A B a b q i =
      ∑ j, (A i j * (∑ l, B j l * q l) -
             B i j * (∑ l, A j l * q l) +
             (B i j * a j - A i j * b j) * q j ^ 2 +
             2 * (b i * A i j - a i * B i j) * q i * q j) := by
  unfold bracket jacAction field
  have hA : (∑ j, A i j * ((∑ l, B j l * q l) - b j * q j ^ 2)) =
      (∑ j, A i j * (∑ l, B j l * q l)) -
      (∑ j, A i j * (b j * q j ^ 2)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hB : (∑ j, B i j * ((∑ l, A j l * q l) - a j * q j ^ 2)) =
      (∑ j, B i j * (∑ l, A j l * q l)) -
      (∑ j, B i j * (a j * q j ^ 2)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have h1 : (∑ j, 2 * b i * A i j * q i * q j) =
      2 * b i * q i * (∑ j, A i j * q j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have h2 : (∑ j, 2 * a i * B i j * q i * q j) =
      2 * a i * q i * (∑ j, B i j * q j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  -- Normalize the cross terms inside their finite sum before using h1/h2.
  have hc : (∑ j, 2 * (b i * A i j - a i * B i j) * q i * q j) =
      (∑ j, 2 * b i * A i j * q i * q j) -
      (∑ j, 2 * a i * B i j * q i * q j) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  -- Use a separate sum identity for pure quadratic terms.
  have hp : (∑ j, (B i j * a j - A i j * b j) * q j ^ 2) =
      (∑ j, B i j * (a j * q j ^ 2)) -
      (∑ j, A i j * (b j * q j ^ 2)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  simp only [hA, hB, Finset.sum_add_distrib, Finset.sum_sub_distrib, hp, hc, h1, h2]
  ring

end GeneralBracket

section QuadraticMinimization

/-- Convex stationary point: exact global minimum, without division. -/
theorem quadratic_stationary_min (u l r y : ℝ) (hu : 0 ≤ u)
    (hr : 2*u*r+l=0) : u*r^2+l*r ≤ u*y^2+l*y := by
  have he : u*y^2+l*y - (u*r^2+l*r) =
      u*(y-r)^2 + (2*u*r+l)*(y-r) := by ring
  rw [hr, zero_mul, add_zero] at he
  apply sub_nonneg.mp
  rw [he]
  exact mul_nonneg hu (sq_nonneg (y-r))

/-- A concave quadratic has an endpoint minimum on [0,1]. -/
theorem quadratic_concave_min (u l y : ℝ) (hu : u ≤ 0)
    (hy : 0 ≤ y) (hy1 : y ≤ 1) : min 0 (u+l) ≤ u*y^2+l*y := by
  have hprod : 0 ≤ (-u)*y*(1-y) :=
    mul_nonneg (mul_nonneg (neg_nonneg.mpr hu) hy) (sub_nonneg.mpr hy1)
  have h0 : min 0 (u+l) ≤ 0 := min_le_left _ _
  have h1 : min 0 (u+l) ≤ u+l := min_le_right _ _
  have h2 := mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr hy1)
  have h3 := mul_nonneg (sub_nonneg.mpr h1) hy
  linarith only [show u*y^2+l*y-min 0 (u+l) =
    (-u)*y*(1-y) + (0-min 0 (u+l))*(1-y) + (u+l-min 0 (u+l))*y by ring,
    hprod, h2, h3]

end QuadraticMinimization

section Simplex

variable {ι : Type*} [Fintype ι]

/-- Nonnegative quadratic Bernstein coefficients certify positivity on a simplex.
The barycentric normalization is unnecessary for this implication. -/
theorem bernstein_certificate (C : ι → ι → ℝ) (w : ι → ℝ)
    (hC : ∀ i j, 0 ≤ C i j) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ ∑ i, ∑ j, C i j * w i * w j := by
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
    mul_nonneg (mul_nonneg (hC i j) (hw i)) (hw j)))

end Simplex

section Example

/-- Exact survival fields for the corrected Section 7 example. -/
def A1 (x y : ℝ) : ℝ := -2*x + y - 2*x^2
def A2 (x y : ℝ) : ℝ := 2*x - 3*y - y^2
def B1 (x y : ℝ) : ℝ := -5*x + 2*y - x^2
def B2 (x y : ℝ) : ℝ := x - 4*y - y^2/2

def H1 (x y : ℝ) : ℝ :=
  (-2-4*x)*B1 x y + B2 x y - ((-5-2*x)*A1 x y + 2*A2 x y)
def H2 (x y : ℝ) : ℝ :=
  2*B1 x y + (-3-2*y)*B2 x y - (A1 x y + (-4-y)*A2 x y)

theorem example_bracket_one (u w : ℝ) :
    H1 u (u+w) = 2*u^2 + (3/2)*(w-u)^2 + 3*w := by
  unfold H1 A1 A2 B1 B2
  ring

theorem example_bracket_two (u w : ℝ) :
    H2 u (u+w) = (5/2)*(u+w)^2 + 3*w := by
  unfold H2 A1 A2 B1 B2
  ring

/-- Both components are nonnegative on the ordered simplex (indeed on y ≥ x). -/
theorem example_ordered_bracket (x y : ℝ) (h : x ≤ y) :
    0 ≤ H1 x y ∧ 0 ≤ H2 x y := by
  have hw : 0 ≤ y-x := sub_nonneg.mpr h
  have he : x+(y-x) = y := by ring
  have h1 := example_bracket_one x (y-x)
  have h2 := example_bracket_two x (y-x)
  rw [he] at h1 h2
  constructor
  · rw [h1]
    positivity
  · rw [h2]
    positivity

/-- The same example fails the full-cube bracket condition. -/
theorem example_negative_cube_witness : H1 (1/10 : ℝ) 0 < 0 := by
  norm_num [H1, A1, A2, B1, B2]

/-- Tangency on the ordered face for each treatment. -/
theorem example_ordered_face (x : ℝ) :
    0 ≤ A2 x x - A1 x x ∧ 0 ≤ B2 x x - B1 x x := by
  constructor
  · unfold A1 A2
    nlinarith [sq_nonneg x]
  · unfold B1 B2
    nlinarith [sq_nonneg x]

/-- Exact noncommutation, expressed by the first entry of AB-BA. -/
theorem example_noncommutation :
    (-2 : ℝ)*(-5) + 1*1 - ((-5)*(-2) + 2*2) = -3 := by
  norm_num

end Example


end

end ONCOMATH

/-!
# Analytical reduction and schedule sorting

The sorting theorem below is a complete abstract order-theoretic proof.
The abstract sorting theorem takes local exchange as a hypothesis. Later
sections establish it for the concrete ODE example. The perturbation lemma
assumes endpoint error estimates; later sections derive trajectory estimates.
-/
namespace ONCOMATH
noncomputable section
open scoped BigOperators NNReal

section Sorting

/-- Nonnegative exposure times and chronological treatment blocks. -/
inductive TreatmentBlock where
  | a (t : ℝ≥0)
  | b (t : ℝ≥0)

def totalA : List TreatmentBlock → ℝ≥0
  | [] => 0
  | .a t :: xs => t + totalA xs
  | .b _ :: xs => totalA xs

def totalB : List TreatmentBlock → ℝ≥0
  | [] => 0
  | .a _ :: xs => totalB xs
  | .b t :: xs => t + totalB xs

variable {X : Type*} [Preorder X]

/-- Backward evaluation of a chronological block schedule. -/
def runBlocks (A B : ℝ≥0 → X → X) : List TreatmentBlock → X → X
  | [], x => x
  | .a t :: xs, x => A t (runBlocks A B xs x)
  | .b t :: xs, x => B t (runBlocks A B xs x)

/-- Exact global sorting for every finite schedule, given the local exchange
inequality and monotone semigroup laws. The type X may be an invariant domain
with its inherited componentwise order. No ODE hypothesis is hidden. -/
theorem global_schedule_sorting (A B : ℝ≥0 → X → X)
    (hA0 : ∀ x, A 0 x = x) (hB0 : ∀ x, B 0 x = x)
    (hA : ∀ s t x, A (s+t) x = A s (A t x))
    (hB : ∀ s t x, B (s+t) x = B s (B t x))
    (hmonoA : ∀ t, Monotone (A t))
    (hmonoB : ∀ t, Monotone (B t))
    (hswap : ∀ s t x, B s (A t x) ≤ A t (B s x))
    (xs : List TreatmentBlock) (x : X) :
    B (totalB xs) (A (totalA xs) x) ≤ runBlocks A B xs x := by
  induction xs with
  | nil => simp only [totalA, totalB, runBlocks, hA0, hB0, le_refl]
  | cons hd tl ih =>
    cases hd with
    | a t =>
      simp only [totalA, totalB, runBlocks]
      calc
        B (totalB tl) (A (t + totalA tl) x) =
            B (totalB tl) (A t (A (totalA tl) x)) := by rw [hA]
        _ ≤ A t (B (totalB tl) (A (totalA tl) x)) := hswap _ _ _
        _ ≤ A t (runBlocks A B tl x) := hmonoA t ih
    | b t =>
      simp only [totalA, totalB, runBlocks]
      rw [hB]
      exact hmonoB t ih

end Sorting

section Extinction
variable {ι : Type*} [Fintype ι]

/-- Each index denotes an individual initial lineage (repeated phenotypes
are allowed). Componentwise survival dominance reverses extinction order. -/
theorem extinction_product_order (q r : ι → ℝ)
    (hqr : ∀ i, q i ≤ r i) (hr : ∀ i, r i ≤ 1) :
    (∏ i, (1-r i)) ≤ ∏ i, (1-q i) := by
  classical
  have hnonneg : ∀ i, 0 ≤ (1 : ℝ) - r i :=
    fun i => sub_nonneg.mpr (hr i)
  have hle : ∀ i, (1 : ℝ) - r i ≤ 1 - q i :=
    fun i => sub_le_sub_left (hqr i) 1
  have hprod : ∀ s : Finset ι,
      (∏ i ∈ s, (1 - r i)) ≤ ∏ i ∈ s, (1 - q i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hle a) ih
        (Finset.prod_nonneg (fun i _ => hnonneg i))
        (le_trans (hnonneg a) (hle a))
  exact hprod Finset.univ

/-- Positive weighted pairing detects any nonzero nonnegative matrix.
This is the last algebraic step of the positive-commutator obstruction. -/
theorem nonnegative_pairing_zero (L : ι → ι → ℝ) (u v : ι → ℝ)
    (hL : ∀ i j, 0 ≤ L i j) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (hz : (∑ i, ∑ j, u i * L i j * v j) = 0) : ∀ i j, L i j = 0 := by
  classical
  intro i j
  have hterm : ∀ r s, 0 ≤ u r * L r s * v s := fun r s =>
    mul_nonneg (mul_nonneg (le_of_lt (hu r)) (hL r s)) (le_of_lt (hv s))
  have hrow : ∀ r, 0 ≤ ∑ s, u r * L r s * v s := fun r =>
    Finset.sum_nonneg (fun s _ => hterm r s)
  have hi : (∑ s, u i * L i s * v s) ≤ ∑ r, ∑ s, u r * L r s * v s := by
    exact Finset.single_le_sum (fun r _ => hrow r) (Finset.mem_univ i)
  have hj : u i * L i j * v j ≤ ∑ s, u i * L i s * v s := by
    exact Finset.single_le_sum (fun s _ => hterm i s) (Finset.mem_univ j)
  by_contra hn
  have hp : 0 < L i j := lt_of_le_of_ne (hL i j) (Ne.symm hn)
  have ht : 0 < u i * L i j * v j := mul_pos (mul_pos (hu i) hp) (hv j)
  linarith
end Extinction

section Perturbation

/-- Two independent endpoint estimates imply the difference estimate.
Instantiate E with the Gronwall bound, once established analytically. -/
theorem perturbation_difference (a b a' b' E : ℝ)
    (ha : |a' - a| ≤ E) (hb : |b' - b| ≤ E) :
    |(a' - b') - (a - b)| ≤ 2*E := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  apply abs_le.mpr
  constructor <;> linarith [ha'.1, ha'.2, hb'.1, hb'.2]

/-- A strict reference margin survives endpoint errors smaller than half
that margin. This is the algebraic conclusion of the robustness theorem. -/
theorem strict_margin_stable (a b a' b' E m : ℝ)
    (ha : |a' - a| ≤ E) (hb : |b' - b| ≤ E)
    (hm : m ≤ a-b) (he : 2*E < m) : b' < a' := by
  have h := abs_le.mp (perturbation_difference a b a' b' E ha hb)
  linarith [h.1]

end Perturbation


end
end ONCOMATH

/-! # Analytical layer
The Gronwall estimates below use Mathlib's differential inequality theorem.
The positive-kernel reduction assumes a variation-of-constants representation;
existence and positivity of the variational propagator for the branching ODE
are not established here. This is a partial formalization of Paper I.
-/
namespace ONCOMATH
noncomputable section
open scoped BigOperators

section Gronwall
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Differential error estimate, including nonzero initial error. -/
theorem trajectory_gronwall (e e' : ℝ → E) (a T δ L ε : ℝ)
    (hL : 0 < L)
    (hc : ContinuousOn e (Set.Icc a T))
    (hd : ∀ x ∈ Set.Ico a T, HasDerivWithinAt e (e' x) (Set.Ici x) x)
    (hinit : ‖e a‖ ≤ δ)
    (hbound : ∀ x ∈ Set.Ico a T, ‖e' x‖ ≤ L * ‖e x‖ + ε)
    (x : ℝ) (hx : x ∈ Set.Icc a T) :
    ‖e x‖ ≤ δ * Real.exp (L*(x-a)) + ε/L * (Real.exp (L*(x-a))-1) := by
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hc hd hinit hbound x hx
  simpa [gronwallBound, ne_of_gt hL] using h

/-- The differential error inequality follows from a Lipschitz vector field
and a uniform perturbation bound, expressed at the two trajectories. -/
theorem vector_field_error_bound (f g : E → E) (u v : E) (L ε : ℝ)
    (hlip : ‖f u - f v‖ ≤ L * ‖u-v‖)
    (hpert : ‖g v - f v‖ ≤ ε) :
    ‖f u - g v‖ ≤ L * ‖u-v‖ + ε := by
  calc
    ‖f u - g v‖ = ‖(f u - f v) + (f v - g v)‖ := by
      congr 1
      abel
    _ ≤ ‖f u - f v‖ + ‖f v - g v‖ := norm_add_le _ _
    _ = ‖f u - f v‖ + ‖g v - f v‖ := by rw [norm_sub_rev (f v) (g v)]
    _ ≤ L * ‖u-v‖ + ε := add_le_add hlip hpert

/-- Gronwall bound for two actual differentiable trajectories, with the
vector-field equations and pointwise Lipschitz/perturbation bounds explicit. -/
theorem two_trajectory_gronwall (f g : ℝ → E → E) (u v : ℝ → E)
    (a T δ L ε : ℝ) (hL : 0 < L)
    (hu : ContinuousOn u (Set.Icc a T)) (hv : ContinuousOn v (Set.Icc a T))
    (hdu : ∀ x ∈ Set.Ico a T, HasDerivWithinAt u (f x (u x)) (Set.Ici x) x)
    (hdv : ∀ x ∈ Set.Ico a T, HasDerivWithinAt v (g x (v x)) (Set.Ici x) x)
    (hinit : ‖u a-v a‖ ≤ δ)
    (hlip : ∀ x ∈ Set.Ico a T, ‖f x (u x)-f x (v x)‖ ≤ L*‖u x-v x‖)
    (hpert : ∀ x ∈ Set.Ico a T, ‖g x (v x)-f x (v x)‖ ≤ ε)
    (x : ℝ) (hx : x ∈ Set.Icc a T) :
    ‖u x-v x‖ ≤ δ*Real.exp (L*(x-a)) + ε/L*(Real.exp (L*(x-a))-1) := by
  apply trajectory_gronwall (fun z => u z-v z) (fun z => f z (u z)-g z (v z))
    a T δ L ε hL (hu.sub hv) _ hinit _ x hx
  · intro z hz
    exact (hdu z hz).sub (hdv z hz)
  · intro z hz
    exact vector_field_error_bound (f z) (g z) (u z) (v z) L ε
      (hlip z hz) (hpert z hz)

/-- Composition of two block estimates gives exactly the total-duration
bound, without assuming differentiability across the switching time. -/
theorem two_block_error (d₁ d₂ L ε s t : ℝ)
    (h₁ : d₁ ≤ ε/L*(Real.exp (L*s)-1))
    (h₂ : d₂ ≤ d₁*Real.exp (L*t)+ε/L*(Real.exp (L*t)-1)) :
    d₂ ≤ ε/L*(Real.exp (L*(s+t))-1) := by
  calc
    d₂ ≤ d₁*Real.exp (L*t)+ε/L*(Real.exp (L*t)-1) := h₂
    _ ≤ (ε/L*(Real.exp (L*s)-1))*Real.exp (L*t)+ε/L*(Real.exp (L*t)-1) :=
      add_le_add (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos (L*t)).le) (le_refl _)
    _ = ε/L*(Real.exp (L*(s+t))-1) := by
      rw [mul_add, Real.exp_add]
      ring

end Gronwall

section CooperativeAlgebra
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact secant matrix action for the branching field. Its off-diagonal
entries equal M, so averaging Jacobians preserves the Metzler property. -/
theorem field_secant (M : ι → ι → ℝ) (b u v : ι → ℝ) (i : ι) :
    field M b u i - field M b v i =
      (∑ j, M i j * (u j-v j)) - b i*(u i+v i)*(u i-v i) := by
  unfold field
  have h : (∑ j, M i j*(u j-v j)) = (∑ j, M i j*u j)-(∑ j, M i j*v j) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [h]
  ring

/-- Quasimonotonicity at a contact face, the algebraic premise of Kamke
comparison for the branching field. -/
theorem field_contact_monotone (M : ι → ι → ℝ) (b u v : ι → ℝ) (i : ι)
    (hM : ∀ j, j ≠ i → 0 ≤ M i j)
    (huv : ∀ j, u j ≤ v j) (hi : u i = v i) :
    field M b u i ≤ field M b v i := by
  have hs : (∑ j, M i j*u j) ≤ ∑ j, M i j*v j := by
    apply Finset.sum_le_sum
    intro j hj
    by_cases h : j = i
    · subst j
      rw [hi]
    · exact mul_le_mul_of_nonneg_left (huv j) (hM j h)
  unfold field
  rw [hi]
  -- The diagonal equality also rewrites the reaction term; the sum
  -- inequality is independent of the rewriting of that term.
  exact sub_le_sub_right hs _

end CooperativeAlgebra

section PositiveKernel
open MeasureTheory

/-- A positive variational kernel and nonnegative bracket forcing imply
nonnegative G via a supplied variation-of-constants identity. This proves
its sign step, not existence of the positive kernel or the identity itself. -/
theorem positive_variation_integral {ι : Type*} [Fintype ι]
    (P : ℝ → ι → ι → ℝ) (H : ℝ → ι → ℝ) (G : ι → ℝ) (T : ℝ)
    (hT : 0 ≤ T)
    (hP : ∀ x ∈ Set.Icc 0 T, ∀ i j, 0 ≤ P x i j)
    (hH : ∀ x ∈ Set.Icc 0 T, ∀ j, 0 ≤ H x j)
    (hG : ∀ i, G i = ∫ x in (0:ℝ)..T, ∑ j, P x i j * H x j) :
    ∀ i, 0 ≤ G i := by
  intro i
  rw [hG i]
  apply intervalIntegral.integral_nonneg hT
  intro x hx
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (hP x hx i j) (hH x hx j))
end PositiveKernel

end
end ONCOMATH

/-! Concrete Euler maps for the noncommuting two-type example.
The finite-step results below are unconditional. Later sections establish
the continuous-time bridge and the required flow laws. -/
namespace ONCOMATH
noncomputable section
open Filter
open scoped NNReal Topology

abbrev OrderedState := {p : ℝ × ℝ // 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1}

def rawEulerA (h : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + h * A1 p.1 p.2, p.2 + h * A2 p.1 p.2)

def rawEulerB (h : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + h * B1 p.1 p.2, p.2 + h * B2 p.1 p.2)

/-- Every small A Euler step preserves the ordered simplex. -/
theorem rawEulerA_invariant (h x y : ℝ) (hh : 0 ≤ h) (hs : h ≤ 1/128)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    0 ≤ (rawEulerA h (x,y)).1 ∧
      (rawEulerA h (x,y)).1 ≤ (rawEulerA h (x,y)).2 ∧
      (rawEulerA h (x,y)).2 ≤ 1 := by
  have hy0 : 0 ≤ y := le_trans hx hxy
  have hx1 : x ≤ 1 := le_trans hxy hy
  have hc : 0 ≤ 1-2*h-2*h*x := by
    nlinarith [mul_nonneg hh (sub_nonneg.mpr hx1)]
  have hd : 0 ≤ 1-h*(4+x+y) := by
    nlinarith [mul_nonneg hh (show 0 ≤ 2-x-y by linarith)]
  simp only [rawEulerA, A1, A2]
  constructor
  · nlinarith only [mul_nonneg hc hx, mul_nonneg hh hy0]
  constructor
  · nlinarith only [mul_nonneg hd (sub_nonneg.mpr hxy), mul_nonneg hh (sq_nonneg x)]
  · have hf : 2*x-3*y-y^2 ≤ 0 := by nlinarith [sq_nonneg y]
    nlinarith only [mul_nonneg hh (neg_nonneg.mpr hf), hy]

/-- Every small B Euler step preserves the ordered simplex. -/
theorem rawEulerB_invariant (h x y : ℝ) (hh : 0 ≤ h) (hs : h ≤ 1/128)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    0 ≤ (rawEulerB h (x,y)).1 ∧
      (rawEulerB h (x,y)).1 ≤ (rawEulerB h (x,y)).2 ∧
      (rawEulerB h (x,y)).2 ≤ 1 := by
  have hy0 : 0 ≤ y := le_trans hx hxy
  have hx1 : x ≤ 1 := le_trans hxy hy
  have hc : 0 ≤ 1-5*h-h*x := by
    nlinarith [mul_nonneg hh (sub_nonneg.mpr hx1)]
  have hd : 0 ≤ 1-h*(6+(x+y)/2) := by
    nlinarith [mul_nonneg hh (show 0 ≤ 2-x-y by linarith)]
  simp only [rawEulerB, B1, B2]
  constructor
  · nlinarith only [mul_nonneg hc hx, mul_nonneg hh hy0]
  constructor
  · nlinarith only [mul_nonneg hd (sub_nonneg.mpr hxy), mul_nonneg hh (sq_nonneg x)]
  · have hf : x-4*y-y^2/2 ≤ 0 := by nlinarith [sq_nonneg y]
    nlinarith only [mul_nonneg hh (neg_nonneg.mpr hf), hy]

/-- Small-step scalar reaction plus a nonnegative off-diagonal term. -/
theorem euler_coordinate_mono (h d b c x y X Y : ℝ)
    (hh : 0 ≤ h) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hstep : h*(d+2*b) ≤ 1) (hx : x ≤ X) (hy : y ≤ Y)
    (hx1 : x ≤ 1) (hX1 : X ≤ 1) :
    x+h*(-d*x+c*y-b*x^2) ≤ X+h*(-d*X+c*Y-b*X^2) := by
  have hp : 0 ≤ h*b*(2-X-x) :=
    mul_nonneg (mul_nonneg hh hb) (by linarith)
  have hm : 0 ≤ 1-h*(d+b*(X+x)) := by nlinarith only [hp, hstep]
  nlinarith only [mul_nonneg hm (sub_nonneg.mpr hx),
    mul_nonneg (mul_nonneg hh hc) (sub_nonneg.mpr hy)]

def eulerA (h : ℝ) (hh : 0 ≤ h) (hs : h ≤ 1/128) (p : OrderedState) : OrderedState :=
  ⟨rawEulerA h p.val, rawEulerA_invariant h p.val.1 p.val.2 hh hs p.property.1 p.property.2.1 p.property.2.2⟩

def eulerB (h : ℝ) (hh : 0 ≤ h) (hs : h ≤ 1/128) (p : OrderedState) : OrderedState :=
  ⟨rawEulerB h p.val, rawEulerB_invariant h p.val.1 p.val.2 hh hs p.property.1 p.property.2.1 p.property.2.2⟩

theorem eulerA_mono (h : ℝ) (hh : 0 ≤ h) (hs : h ≤ 1/128) : Monotone (eulerA h hh hs) := by
  intro p q hpq
  change p.val.1 ≤ q.val.1 ∧ p.val.2 ≤ q.val.2 at hpq
  change (rawEulerA h p.val).1 ≤ (rawEulerA h q.val).1 ∧
    (rawEulerA h p.val).2 ≤ (rawEulerA h q.val).2
  have hp := p.property
  have hq := q.property
  constructor
  · simpa [rawEulerA, A1] using euler_coordinate_mono h 2 2 1 p.val.1 p.val.2 q.val.1 q.val.2 hh (by norm_num) (by norm_num) (by linarith) hpq.1 hpq.2 (le_trans hp.2.1 hp.2.2) (le_trans hq.2.1 hq.2.2)
  · have he := euler_coordinate_mono h 3 1 2 p.val.2 p.val.1 q.val.2 q.val.1 hh (by norm_num) (by norm_num) (by linarith) hpq.2 hpq.1 hp.2.2 hq.2.2
    simp only [rawEulerA, A2]
    nlinarith only [he]

theorem eulerB_mono (h : ℝ) (hh : 0 ≤ h) (hs : h ≤ 1/128) : Monotone (eulerB h hh hs) := by
  intro p q hpq
  change p.val.1 ≤ q.val.1 ∧ p.val.2 ≤ q.val.2 at hpq
  change (rawEulerB h p.val).1 ≤ (rawEulerB h q.val).1 ∧
    (rawEulerB h p.val).2 ≤ (rawEulerB h q.val).2
  have hp := p.property
  have hq := q.property
  constructor
  · simpa [rawEulerB, B1] using euler_coordinate_mono h 5 1 2 p.val.1 p.val.2 q.val.1 q.val.2 hh (by norm_num) (by norm_num) (by linarith) hpq.1 hpq.2 (le_trans hp.2.1 hp.2.2) (le_trans hq.2.1 hq.2.2)
  · have he := euler_coordinate_mono h 4 (1/2) 1 p.val.2 p.val.1 q.val.2 q.val.1 hh (by norm_num) (by norm_num) (by linarith) hpq.2 hpq.1 hp.2.2 hq.2.2
    simp only [rawEulerB, B2]
    nlinarith only [he]

/-- Strengthened bracket margin on the ordered simplex. -/
theorem example_bracket_margin (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    y^2 ≤ H1 x y ∧ y^2 ≤ H2 x y := by
  have he : x+(y-x)=y := by ring
  have h1 := example_bracket_one x (y-x)
  have h2 := example_bracket_two x (y-x)
  rw [he] at h1 h2
  constructor
  · rw [h1]
    nlinarith only [sq_nonneg x, sq_nonneg (y-x-x), sub_nonneg.mpr hxy,
      mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 2-x-y by linarith)]
  · rw [h2]
    nlinarith only [sq_nonneg y, sub_nonneg.mpr hxy]

/-- Uniform bounds for B on the ordered simplex. -/
theorem example_B_square_bound (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    B1 x y ^ 2 ≤ 64*y^2 ∧ B2 x y ^ 2 ≤ 64*y^2 := by
  have hy0 : 0 ≤ y := le_trans hx hxy
  have hx1 : x ≤ 1 := le_trans hxy hy
  have hxx := mul_nonneg hx (sub_nonneg.mpr hx1)
  have hyy := mul_nonneg hy0 (sub_nonneg.mpr hy)
  have h1l : -8*y ≤ B1 x y := by unfold B1; nlinarith
  have h1u : B1 x y ≤ 8*y := by unfold B1; nlinarith [sq_nonneg x]
  have h2l : -8*y ≤ B2 x y := by unfold B2; nlinarith
  have h2u : B2 x y ≤ 8*y := by unfold B2; nlinarith [sq_nonneg y]
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr h1u) (show 0 ≤ 8*y+B1 x y by linarith)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr h2u) (show 0 ≤ 8*y+B2 x y by linarith)]

/-- Exact finite-step exchange identity; no limiting argument. -/
theorem euler_exchange_identity (h k x y : ℝ) :
    (rawEulerA h (rawEulerB k (x,y))).1 - (rawEulerB k (rawEulerA h (x,y))).1 =
      h*k*(H1 x y - 2*k*B1 x y ^ 2 + h*A1 x y ^ 2) ∧
    (rawEulerA h (rawEulerB k (x,y))).2 - (rawEulerB k (rawEulerA h (x,y))).2 =
      h*k*(H2 x y - k*B2 x y ^ 2 + h*(1/2)*A2 x y ^ 2) := by
  constructor <;> simp only [rawEulerA, rawEulerB, H1, H2, A1, A2, B1, B2] <;> ring

/-- Concrete local exchange for the actual polynomial Euler maps. -/
theorem example_euler_exchange (h k : ℝ) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hs : h ≤ 1/128) (ks : k ≤ 1/128) (p : OrderedState) :
    eulerB k hk ks (eulerA h hh hs p) ≤ eulerA h hh hs (eulerB k hk ks p) := by
  let x := p.val.1
  let y := p.val.2
  have hx : 0 ≤ x := p.property.1
  have hxy : x ≤ y := p.property.2.1
  have hy : y ≤ 1 := p.property.2.2
  have hm := example_bracket_margin x y hx hxy hy
  have hb := example_B_square_bound x y hx hxy hy
  have h1 : 2*k*B1 x y ^ 2 ≤ y^2 := by
    nlinarith only [mul_nonneg hk (sub_nonneg.mpr hb.1),
      mul_nonneg (show 0 ≤ 1-128*k by linarith) (sq_nonneg y)]
  have h2 : k*B2 x y ^ 2 ≤ y^2 := by
    nlinarith only [mul_nonneg hk (sub_nonneg.mpr hb.2),
      mul_nonneg (show 0 ≤ 1-64*k by linarith) (sq_nonneg y)]
  have hc1 : 0 ≤ H1 x y-2*k*B1 x y ^ 2+h*A1 x y ^ 2 := by
    nlinarith only [hm.1,h1,mul_nonneg hh (sq_nonneg (A1 x y))]
  have hc2 : 0 ≤ H2 x y-k*B2 x y ^ 2+h*(1/2)*A2 x y ^ 2 := by
    nlinarith only [hm.2,h2,mul_nonneg hh (sq_nonneg (A2 x y))]
  have he := euler_exchange_identity h k x y
  change (rawEulerB k (rawEulerA h p.val)).1 ≤ (rawEulerA h (rawEulerB k p.val)).1 ∧
    (rawEulerB k (rawEulerA h p.val)).2 ≤ (rawEulerA h (rawEulerB k p.val)).2
  have hp : p.val = (x,y) := rfl
  rw [hp]
  constructor
  · apply sub_nonneg.mp
    rw [he.1]
    exact mul_nonneg (mul_nonneg hh hk) hc1
  · apply sub_nonneg.mp
    rw [he.2]
    exact mul_nonneg (mul_nonneg hh hk) hc2

section Iteration
variable {X : Type*} [Preorder X]

def repeatMap (f : X → X) : ℕ → X → X
  | 0, x => x
  | n+1, x => f (repeatMap f n x)

theorem repeatMap_mono (f : X → X) (hf : Monotone f) (n : ℕ) : Monotone (repeatMap f n) := by
  induction n with
  | zero => exact monotone_id
  | succ n ih => intro x y h; exact hf (ih h)

theorem repeatMap_swap (f g : X → X) (hf : Monotone f) (hg : Monotone g)
    (hs : ∀ x, g (f x) ≤ f (g x)) (m n : ℕ) (x : X) :
    repeatMap g n (repeatMap f m x) ≤ repeatMap f m (repeatMap g n x) := by
  have single : ∀ n x, repeatMap g n (f x) ≤ f (repeatMap g n x) := by
    intro n
    induction n with
    | zero => intro x; exact le_refl _
    | succ n ih =>
      intro x
      exact le_trans (hg (ih x)) (hs (repeatMap g n x))
  induction m with
  | zero => exact le_refl _
  | succ m ih => exact le_trans (single n (repeatMap f m x)) (hf ih)

/-- A finite chronological word; true denotes A and false denotes B. -/
def runWord (f g : X → X) : List Bool → X → X
  | [], x => x
  | true :: xs, x => f (runWord f g xs x)
  | false :: xs, x => g (runWord f g xs x)

def countA : List Bool → ℕ
  | [] => 0
  | true :: xs => countA xs + 1
  | false :: xs => countA xs

def countB : List Bool → ℕ
  | [] => 0
  | true :: xs => countB xs
  | false :: xs => countB xs + 1

theorem repeatMap_word_sort (f g : X → X) (hf : Monotone f) (hg : Monotone g)
    (hs : ∀ x, g (f x) ≤ f (g x)) (xs : List Bool) (x : X) :
    repeatMap g (countB xs) (repeatMap f (countA xs) x) ≤ runWord f g xs x := by
  induction xs with
  | nil => exact le_refl _
  | cons hd tl ih =>
    cases hd with
    | false => exact hg ih
    | true =>
      exact le_trans (repeatMap_swap f g hf hg hs 1 (countB tl) (repeatMap f (countA tl) x)) (hf ih)

end Iteration

/-- Unconditional finite-schedule result for fixed small Euler step sizes. -/
theorem example_euler_schedule (h k : ℝ) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hs : h ≤ 1/128) (ks : k ≤ 1/128) (xs : List Bool) (p : OrderedState) :
    repeatMap (eulerB k hk ks) (countB xs) (repeatMap (eulerA h hh hs) (countA xs) p) ≤
      runWord (eulerA h hh hs) (eulerB k hk ks) xs p := by
  exact repeatMap_word_sort _ _ (eulerA_mono h hh hs) (eulerB_mono k hk ks)
    (example_euler_exchange h k hh hk hs ks) xs p

/-- Exchange for composed Euler approximants, of arbitrary lengths. -/
theorem example_euler_blocks (h k : ℝ) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hs : h ≤ 1/128) (ks : k ≤ 1/128) (m n : ℕ) (p : OrderedState) :
    repeatMap (eulerB k hk ks) n (repeatMap (eulerA h hh hs) m p) ≤
    repeatMap (eulerA h hh hs) m (repeatMap (eulerB k hk ks) n p) :=
  repeatMap_swap _ _ (eulerA_mono h hh hs) (eulerB_mono k hk ks)
    (example_euler_exchange h k hh hk hs ks) m n p

/-- Limit bridge. The two convergence hypotheses are not proved here.
The step sequences/counts must be instantiated by a genuine ODE convergence
argument before this can be used for continuous-time treatment maps. -/
theorem example_exchange_of_euler_limits
    (h k : ℕ → ℝ) (hh : ∀ n, 0 ≤ h n) (hk : ∀ n, 0 ≤ k n)
    (hs : ∀ n, h n ≤ 1/128) (ks : ∀ n, k n ≤ 1/128)
    (m l : ℕ → ℕ) (p : OrderedState) (ba ab : ℝ × ℝ)
    (hba : Tendsto (fun n => (repeatMap (eulerB (k n) (hk n) (ks n)) (l n)
      (repeatMap (eulerA (h n) (hh n) (hs n)) (m n) p)).val) atTop (nhds ba))
    (hab : Tendsto (fun n => (repeatMap (eulerA (h n) (hh n) (hs n)) (m n)
      (repeatMap (eulerB (k n) (hk n) (ks n)) (l n) p)).val) atTop (nhds ab)) : ba ≤ ab := by
  apply le_of_tendsto_of_tendsto' hba hab
  intro n
  exact example_euler_blocks (h n) (k n) (hh n) (hk n) (hs n) (ks n) (m n) (l n) p

end
end ONCOMATH

/-! Quantitative Euler approximation for actual invariant ODE trajectories.
This section derives quantitative convergence without assuming local exchange.
Later sections construct invariant solution families and prove their semigroup laws. -/
namespace ONCOMATH
noncomputable section
open scoped NNReal Topology

section ErrorEstimate
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The one-step truncation error follows from the ODE and bounded Lipschitz field. -/
theorem euler_local_error (F : E → E) (S : Set E) (u : ℝ → E)
    (a h L M : ℝ) (hh : 0 ≤ h) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hu : ∀ r ∈ Set.Icc a (a+h), u r ∈ S)
    (hd : ∀ r ∈ Set.Icc a (a+h), HasDerivAt u (F (u r)) r)
    (hb : ∀ p ∈ S, ‖F p‖ ≤ M)
    (hl : ∀ p ∈ S, ∀ q ∈ S, ‖F p-F q‖ ≤ L*‖p-q‖) :
    ‖u (a+h) - (u a + h • F (u a))‖ ≤ L*M*h^2 := by
  have ha : a ∈ Set.Icc a (a+h) := ⟨le_rfl, by linarith⟩
  have hend : a+h ∈ Set.Icc a (a+h) := ⟨by linarith, le_rfl⟩
  have speed : ∀ r ∈ Set.Icc a (a+h), ‖u r-u a‖ ≤ M*(r-a) := by
    intro r hr
    exact norm_image_sub_le_of_norm_deriv_le_segment'
      (fun z hz => (hd z hz).hasDerivWithinAt)
      (fun z hz => hb (u z) (hu z ⟨hz.1, hz.2.le⟩)) r hr
  let v : ℝ → E := fun r => u r - (r-a) • F (u a)
  have hv : ∀ r ∈ Set.Icc a (a+h), HasDerivWithinAt v (F (u r)-F (u a)) (Set.Icc a (a+h)) r := by
    intro r hr
    have hs : HasDerivAt (fun z : ℝ => (z-a) • F (u a)) (F (u a)) r := by
      simpa using ((hasDerivAt_id r).sub_const a).smul_const (F (u a))
    exact ((hd r hr).sub hs).hasDerivWithinAt
  have hbound : ∀ r ∈ Set.Ico a (a+h), ‖F (u r)-F (u a)‖ ≤ L*M*h := by
    intro r hr
    have hr' : r ∈ Set.Icc a (a+h) := ⟨hr.1, hr.2.le⟩
    calc
      ‖F (u r)-F (u a)‖ ≤ L*‖u r-u a‖ := hl _ (hu r hr') _ (hu a ha)
      _ ≤ L*(M*(r-a)) := mul_le_mul_of_nonneg_left (speed r hr') hL
      _ ≤ L*M*h := by
        nlinarith only [mul_nonneg (mul_nonneg hL hM) (show 0 ≤ h-(r-a) by linarith [hr.2])]
  have he := norm_image_sub_le_of_norm_deriv_le_segment' hv hbound (a+h) hend
  have hv0 : v a = u a := by simp [v]
  have hv1 : v (a+h) = u (a+h)-h • F (u a) := by
    dsimp [v]
    rw [show a+h-a = h by ring]
  rw [hv0, hv1] at he
  calc
    ‖u (a+h) - (u a + h • F (u a))‖ = ‖u (a+h)-h • F (u a)-u a‖ := by
      congr 1
      abel
    _ ≤ (L*M*h)*((a+h)-a) := he
    _ = _ := by ring

/-- The Euler step is Lipschitz with factor 1+Lh on the same domain. -/
theorem euler_step_error (F : E → E) (p q : E) (h L : ℝ) (hh : 0 ≤ h)
    (hl : ‖F p-F q‖ ≤ L*‖p-q‖) :
    ‖(p+h • F p)-(q+h • F q)‖ ≤ (1+L*h)*‖p-q‖ := by
  calc
    ‖(p+h • F p)-(q+h • F q)‖ = ‖(p-q)+h • (F p-F q)‖ := by
      congr 1
      rw [smul_sub]
      abel
    _ ≤ ‖p-q‖ + ‖h • (F p-F q)‖ := norm_add_le _ _
    _ ≤ ‖p-q‖ + h*(L*‖p-q‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hl hh)
    _ = _ := by ring

/-- Discrete Gronwall: errors from N Euler steps are bounded by exp(LNh)
    times the initial error plus the sum of local errors. -/
theorem euler_error_accumulate (e : ℕ → ℝ) (N : ℕ) (h L C δ : ℝ)
    (hh : 0 ≤ h) (hL : 0 ≤ L) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hinit : e 0 ≤ δ)
    (hrec : ∀ j < N, e (j+1) ≤ (1+L*h)*e j+C*h^2) :
    e N ≤ Real.exp (L*(N:ℝ)*h)*(δ+(N:ℝ)*C*h^2) := by
  have hp : 0 ≤ L*h := mul_nonneg hL hh
  have hstep : 1+L*h ≤ Real.exp (L*h) := by
    simpa [add_comm] using Real.add_one_le_exp (L*h)
  have hn : ∀ j ≤ N, e j ≤ Real.exp (L*(j:ℝ)*h)*(δ+(j:ℝ)*C*h^2) := by
    intro j
    induction j with
    | zero => intro _; simpa using hinit
    | succ j ih =>
      intro hj
      have hj' : j < N := Nat.lt_of_succ_le hj
      have prev := ih hj'.le
      have ha : 0 ≤ δ+(j:ℝ)*C*h^2 := by positivity
      have he : 1 ≤ Real.exp (L*(j:ℝ)*h+L*h) := by
        rw [← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        positivity
      calc
        e (j+1) ≤ (1+L*h)*e j+C*h^2 := hrec j hj'
        _ ≤ (1+L*h)*(Real.exp (L*(j:ℝ)*h)*(δ+(j:ℝ)*C*h^2))+C*h^2 :=
          add_le_add (mul_le_mul_of_nonneg_left prev (by linarith)) (le_refl _)
        _ ≤ Real.exp (L*h)*(Real.exp (L*(j:ℝ)*h)*(δ+(j:ℝ)*C*h^2))+C*h^2 :=
          add_le_add (mul_le_mul_of_nonneg_right hstep (mul_nonneg (Real.exp_pos _).le ha)) (le_refl _)
        _ = Real.exp (L*(j:ℝ)*h+L*h)*(δ+(j:ℝ)*C*h^2)+C*h^2 := by
          rw [Real.exp_add]
          ring
        _ ≤ Real.exp (L*(j:ℝ)*h+L*h)*(δ+(j:ℝ)*C*h^2)+Real.exp (L*(j:ℝ)*h+L*h)*(C*h^2) := by
          exact add_le_add (le_refl _) (le_mul_of_one_le_left (by positivity) he)
        _ = _ := by
          rw [Nat.cast_succ]
          rw [show L*((j:ℝ)+1)*h = L*(j:ℝ)*h+L*h by ring]
          ring
  exact hn N le_rfl

/-- Complete quantitative approximation to a trajectory on a finite grid.
    No Euler convergence hypothesis is used. -/
theorem euler_trajectory_grid (F : E → E) (S : Set E) (u : ℝ → E)
    (z : ℕ → E) (N : ℕ) (h L M : ℝ)
    (hh : 0 ≤ h) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hu : ∀ r ∈ Set.Icc 0 ((N:ℝ)*h), u r ∈ S)
    (hd : ∀ r ∈ Set.Icc 0 ((N:ℝ)*h), HasDerivAt u (F (u r)) r)
    (hz : ∀ j ≤ N, z j ∈ S)
    (hupdate : ∀ j < N, z (j+1) = z j+h • F (z j))
    (hb : ∀ p ∈ S, ‖F p‖ ≤ M)
    (hl : ∀ p ∈ S, ∀ q ∈ S, ‖F p-F q‖ ≤ L*‖p-q‖) :
    ‖z N-u ((N:ℝ)*h)‖ ≤
      Real.exp (L*(N:ℝ)*h)*(‖z 0-u 0‖+(N:ℝ)*(L*M)*h^2) := by
  let e : ℕ → ℝ := fun j => ‖z j-u ((j:ℝ)*h)‖
  apply euler_error_accumulate e N h L (L*M) ‖z 0-u 0‖ hh hL
    (mul_nonneg hL hM) (norm_nonneg _) (by simp [e])
  intro j hj
  let a : ℝ := (j:ℝ)*h
  have hja : (j:ℝ) ≤ (N:ℝ) := by exact_mod_cast hj.le
  have hjb : (j:ℝ)+1 ≤ (N:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hab : a+h ≤ (N:ℝ)*h := by
    dsimp [a]
    nlinarith only [mul_nonneg hh (sub_nonneg.mpr hjb)]
  have hsub : ∀ r ∈ Set.Icc a (a+h), r ∈ Set.Icc 0 ((N:ℝ)*h) :=
    fun r hr => ⟨le_trans ha hr.1, le_trans hr.2 hab⟩
  have hs := euler_local_error F S u a h L M hh hL hM
    (fun r hr => hu r (hsub r hr)) (fun r hr => hd r (hsub r hr)) hb hl
  have haq : a ∈ Set.Icc 0 ((N:ℝ)*h) := hsub a ⟨le_rfl, by linarith⟩
  have ht := euler_step_error F (z j) (u a) h L hh (hl _ (hz j hj.le) _ (hu a haq))
  change ‖z (j+1)-u (((j+1:ℕ):ℝ)*h)‖ ≤ (1+L*h)*‖z j-u a‖+L*M*h^2
  rw [hupdate j hj, Nat.cast_succ, show ((j:ℝ)+1)*h = a+h by dsimp [a]; ring]
  calc
    ‖(z j+h • F (z j))-u (a+h)‖ =
        ‖((z j+h • F (z j))-(u a+h • F (u a))) +
          ((u a+h • F (u a))-u (a+h))‖ := by
      congr 1
      abel
    _ ≤ ‖(z j+h • F (z j))-(u a+h • F (u a))‖ +
        ‖(u a+h • F (u a))-u (a+h)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add ht (by rwa [norm_sub_rev])
end ErrorEstimate
end
end ONCOMATH

namespace ONCOMATH
noncomputable section
open scoped NNReal Topology

/-- Ordered domain in the ambient normed vector space. -/
def orderedDomain : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1}
def exampleFieldA (p : ℝ × ℝ) : ℝ × ℝ := (A1 p.1 p.2, A2 p.1 p.2)
def exampleFieldB (p : ℝ × ℝ) : ℝ × ℝ := (B1 p.1 p.2, B2 p.1 p.2)

/-- Secant bound for each scalar quadratic reaction term. -/
theorem coordinate_lipschitz (d b c x y X Y R : ℝ)
    (hd : 0 ≤ d) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hX : 0 ≤ X) (hX1 : X ≤ 1)
    (hR : 0 ≤ R) (hrx : |x-X| ≤ R) (hry : |y-Y| ≤ R) :
    |(-d*x+c*y-b*x^2)-(-d*X+c*Y-b*X^2)| ≤ (d+2*b+c)*R := by
  have hcoef : 0 ≤ d+b*(x+X) := by positivity
  have hcoef' : d+b*(x+X) ≤ d+2*b := by
    nlinarith only [mul_nonneg hb (show 0 ≤ 2-x-X by linarith)]
  have he : (-d*x+c*y-b*x^2)-(-d*X+c*Y-b*X^2) =
      -(d+b*(x+X))*(x-X)+c*(y-Y) := by ring
  rw [he]
  calc
    |-(d+b*(x+X))*(x-X)+c*(y-Y)| ≤
        |-(d+b*(x+X))*(x-X)|+|c*(y-Y)| := abs_add_le _ _
    _ = (d+b*(x+X))*|x-X|+c*|y-Y| := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hcoef, abs_of_nonneg hc]
    _ ≤ (d+b*(x+X))*R+c*R :=
      add_le_add (mul_le_mul_of_nonneg_left hrx hcoef) (mul_le_mul_of_nonneg_left hry hc)
    _ ≤ _ := by
      nlinarith only [mul_le_mul_of_nonneg_right hcoef' hR]

/-- Concrete uniform Lipschitz constants in the sup norm. -/
theorem example_fields_lipschitz (p q : ℝ × ℝ)
    (hp : p ∈ orderedDomain) (hq : q ∈ orderedDomain) :
    ‖exampleFieldA p-exampleFieldA q‖ ≤ 10*‖p-q‖ ∧
    ‖exampleFieldB p-exampleFieldB q‖ ≤ 10*‖p-q‖ := by
  change 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1 at hp
  change 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ 1 at hq
  let R := ‖p-q‖
  have hR : 0 ≤ R := norm_nonneg _
  have hx : |p.1-q.1| ≤ R := by
    dsimp [R]
    rw [Prod.norm_def]
    exact le_max_left _ _
  have hy : |p.2-q.2| ≤ R := by
    dsimp [R]
    rw [Prod.norm_def]
    exact le_max_right _ _
  have hpx := le_trans hp.2.1 hp.2.2
  have hqx := le_trans hq.2.1 hq.2.2
  have hpy := le_trans hp.1 hp.2.1
  have hqy := le_trans hq.1 hq.2.1
  have ha1 := coordinate_lipschitz 2 2 1 p.1 p.2 q.1 q.2 R (by norm_num) (by norm_num) (by norm_num) hp.1 hpx hq.1 hqx hR hx hy
  have ha2 := coordinate_lipschitz 3 1 2 p.2 p.1 q.2 q.1 R (by norm_num) (by norm_num) (by norm_num) hpy hp.2.2 hqy hq.2.2 hR hy hx
  have hb1 := coordinate_lipschitz 5 1 2 p.1 p.2 q.1 q.2 R (by norm_num) (by norm_num) (by norm_num) hp.1 hpx hq.1 hqx hR hx hy
  have hb2 := coordinate_lipschitz 4 (1/2) 1 p.2 p.1 q.2 q.1 R (by norm_num) (by norm_num) (by norm_num) hpy hp.2.2 hqy hq.2.2 hR hy hx
  have hA1 : |A1 p.1 p.2-A1 q.1 q.2| ≤ 10*R := by
    unfold A1
    have he : (-2*p.1+p.2-2*p.1^2)-(-2*q.1+q.2-2*q.1^2) =
      (- (2:ℝ)*p.1+1*p.2-2*p.1^2)-(- (2:ℝ)*q.1+1*q.2-2*q.1^2) := by ring
    rw [he]
    linarith only [ha1,hR]
  have hA2 : |A2 p.1 p.2-A2 q.1 q.2| ≤ 10*R := by
    unfold A2
    have he : (2*p.1-3*p.2-p.2^2)-(2*q.1-3*q.2-q.2^2) =
      (- (3:ℝ)*p.2+2*p.1-1*p.2^2)-(- (3:ℝ)*q.2+2*q.1-1*q.2^2) := by ring
    rw [he]
    linarith only [ha2,hR]
  have hB1 : |B1 p.1 p.2-B1 q.1 q.2| ≤ 10*R := by
    unfold B1
    have he : (-5*p.1+2*p.2-p.1^2)-(-5*q.1+2*q.2-q.1^2) =
      (- (5:ℝ)*p.1+2*p.2-1*p.1^2)-(- (5:ℝ)*q.1+2*q.2-1*q.1^2) := by ring
    rw [he]
    linarith only [hb1,hR]
  have hB2 : |B2 p.1 p.2-B2 q.1 q.2| ≤ 10*R := by
    unfold B2
    have he : (p.1-4*p.2-p.2^2/2)-(q.1-4*q.2-q.2^2/2) =
      (- (4:ℝ)*p.2+1*p.1-(1/2)*p.2^2)-(- (4:ℝ)*q.2+1*q.1-(1/2)*q.2^2) := by ring
    rw [he]
    linarith only [hb2,hR]
  exact ⟨by change max |A1 p.1 p.2-A1 q.1 q.2| |A2 p.1 p.2-A2 q.1 q.2| ≤ 10*R; exact max_le hA1 hA2,
    by change max |B1 p.1 p.2-B1 q.1 q.2| |B2 p.1 p.2-B2 q.1 q.2| ≤ 10*R; exact max_le hB1 hB2⟩

/-- The fields vanish at zero, so the Lipschitz estimate gives bounded speed. -/
theorem example_fields_bounded (p : ℝ × ℝ) (hp : p ∈ orderedDomain) :
    ‖exampleFieldA p‖ ≤ 10 ∧ ‖exampleFieldB p‖ ≤ 10 := by
  have hzero : (0 : ℝ × ℝ) ∈ orderedDomain := by norm_num [orderedDomain]
  have hl := example_fields_lipschitz p 0 hp hzero
  have hzA : exampleFieldA 0 = 0 := by norm_num [exampleFieldA,A1,A2]
  have hzB : exampleFieldB 0 = 0 := by norm_num [exampleFieldB,B1,B2]
  simp only [hzA,hzB,sub_zero] at hl
  change 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1 at hp
  have hn : ‖p‖ ≤ 1 := by
    change max |p.1| |p.2| ≤ 1
    rw [abs_of_nonneg hp.1,abs_of_nonneg (le_trans hp.1 hp.2.1)]
    exact max_le (le_trans hp.2.1 hp.2.2) hp.2.2
  exact ⟨by linarith [hl.1],by linarith [hl.2]⟩

/-- Quantitative Euler error for both actual fields. The exact trajectory
    must solve the ODE and stay in the ordered domain; no convergence axiom. -/
theorem example_euler_grid_error (a : Bool) (h : ℝ) (hh : 0 ≤ h) (hs : h ≤ 1/128)
    (p : OrderedState) (u : ℝ → ℝ × ℝ) (N : ℕ)
    (hu : ∀ r ∈ Set.Icc 0 ((N:ℝ)*h), u r ∈ orderedDomain)
    (hd : ∀ r ∈ Set.Icc 0 ((N:ℝ)*h),
      HasDerivAt u ((if a then exampleFieldA else exampleFieldB) (u r)) r) :
    ‖(repeatMap (if a then eulerA h hh hs else eulerB h hh hs) N p).val - u ((N:ℝ)*h)‖ ≤
      Real.exp (10*(N:ℝ)*h)*(‖p.val-u 0‖+(N:ℝ)*100*h^2) := by
  let F := if a then exampleFieldA else exampleFieldB
  let z : ℕ → ℝ × ℝ := fun j => (repeatMap (if a then eulerA h hh hs else eulerB h hh hs) j p).val
  have hz : ∀ j ≤ N, z j ∈ orderedDomain := by
    intro j _
    exact (repeatMap (if a then eulerA h hh hs else eulerB h hh hs) j p).property
  have hup : ∀ j < N, z (j+1) = z j + h • F (z j) := by
    intro j _
    cases a <;> rfl
  have hb : ∀ q ∈ orderedDomain, ‖F q‖ ≤ 10 := by
    intro q hq
    cases a
    · exact (example_fields_bounded q hq).2
    · exact (example_fields_bounded q hq).1
  have hl : ∀ q ∈ orderedDomain, ∀ r ∈ orderedDomain, ‖F q-F r‖ ≤ 10*‖q-r‖ := by
    intro q hq r hr
    cases a
    · exact (example_fields_lipschitz q r hq hr).2
    · exact (example_fields_lipschitz q r hq hr).1
  have he := euler_trajectory_grid F orderedDomain u z N h 10 10 hh (by norm_num) (by norm_num) hu hd hz hup hb hl
  change ‖(repeatMap (if a then eulerA h hh hs else eulerB h hh hs) N p).val-u ((N:ℝ)*h)‖ ≤
    Real.exp (10*(N:ℝ)*h)*(‖p.val-u 0‖+(N:ℝ)*(10*10)*h^2) at he
  norm_num at he ⊢
  exact he

end
end ONCOMATH

/-! The continuous exchange inequality below is derived directly from the
ODE equations, for a supplied family of invariant trajectories. It does
not assume exchange, monotonicity or convergence of Euler approximations.
Existence of the invariant families is established in the final section. -/
namespace ONCOMATH
noncomputable section
open scoped NNReal Topology

/-- A family of actual differentiable trajectories on the ordered domain.
The extensions to negative times are only used for two-sided differentiation
at time zero; no invariance condition is imposed at negative times. -/
structure InvariantTreatmentFamily (F : (ℝ × ℝ) → ℝ × ℝ) where
  map : ℝ≥0 → OrderedState → OrderedState
  curve : OrderedState → ℝ → ℝ × ℝ
  initial : ∀ p, map 0 p = p
  agrees : ∀ p (t : ℝ≥0), curve p (t:ℝ) = (map t p).val
  ode : ∀ p t, 0 ≤ t → HasDerivAt (curve p) (F (curve p t)) t

def chosenEuler (a : Bool) (h : ℝ) (hh : 0 ≤ h) (hs : h ≤ 1/128) : OrderedState → OrderedState :=
  if a then eulerA h hh hs else eulerB h hh hs

/-- Full endpoint error, permitting a perturbed starting point. -/
theorem example_flow_endpoint_error (a : Bool)
    (P : InvariantTreatmentFamily (if a then exampleFieldA else exampleFieldB))
    (t : ℝ≥0) (N : ℕ) (hN : 0 < N) (hs : (t:ℝ)/(N:ℝ) ≤ 1/128)
    (p q : OrderedState) :
    ‖(repeatMap (chosenEuler a ((t:ℝ)/(N:ℝ)) (by positivity) hs) N p).val-(P.map t q).val‖ ≤
      Real.exp (10*(t:ℝ))*(‖p.val-q.val‖+100*(t:ℝ)^2/(N:ℝ)) := by
  let h : ℝ := (t:ℝ)/(N:ℝ)
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have ht : (N:ℝ)*h = (t:ℝ) := by
    dsimp [h]
    field_simp <;> ring
  have hu : ∀ r ∈ Set.Icc 0 ((N:ℝ)*h), P.curve q r ∈ orderedDomain := by
    intro r hr
    let r' : ℝ≥0 := ⟨r,hr.1⟩
    change P.curve q (r':ℝ) ∈ orderedDomain
    rw [P.agrees]
    exact (P.map r' q).property
  have hd : ∀ r ∈ Set.Icc 0 ((N:ℝ)*h), HasDerivAt (P.curve q)
      ((if a then exampleFieldA else exampleFieldB) (P.curve q r)) r :=
    fun r hr => P.ode q r hr.1
  have he := example_euler_grid_error a h hh hs p (P.curve q) N hu hd
  have hzero : P.curve q 0 = q.val := by
    simpa only [NNReal.coe_zero,P.initial] using P.agrees q 0
  have hcost : (N:ℝ)*100*h^2 = 100*(t:ℝ)^2/(N:ℝ) := by
    dsimp [h]
    field_simp <;> ring
  rw [ht,hzero,hcost,P.agrees] at he
  have he' : 10*(N:ℝ)*h = 10*(t:ℝ) := by rw [mul_assoc,ht]
  rw [he'] at he
  exact he

/-- A pair of arbitrarily accurate, ordered approximations establishes order
of the two limiting points; expressed without assuming a limit theorem. -/
theorem pair_order_of_arbitrary_error (p q : ℝ × ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ p' q' : ℝ × ℝ,
      p' ≤ q' ∧ ‖p'-p‖ ≤ ε ∧ ‖q'-q‖ ≤ ε) : p ≤ q := by
  change p.1 ≤ q.1 ∧ p.2 ≤ q.2
  constructor
  · by_contra! hn
    obtain ⟨p',q',hord,hp,hq⟩ := h ((p.1-q.1)/3) (by linarith)
    have hp' : |p'.1-p.1| ≤ (p.1-q.1)/3 := le_trans (by exact le_max_left _ _) hp
    have hq' : |q'.1-q.1| ≤ (p.1-q.1)/3 := le_trans (by exact le_max_left _ _) hq
    have ho : p'.1 ≤ q'.1 := hord.1
    linarith [(abs_le.mp hp').1,(abs_le.mp hq').2]
  · by_contra! hn
    obtain ⟨p',q',hord,hp,hq⟩ := h ((p.2-q.2)/3) (by linarith)
    have hp' : |p'.2-p.2| ≤ (p.2-q.2)/3 := le_trans (by exact le_max_right _ _) hp
    have hq' : |q'.2-q.2| ≤ (p.2-q.2)/3 := le_trans (by exact le_max_right _ _) hq
    have ho : p'.2 ≤ q'.2 := hord.2
    linarith [(abs_le.mp hp').1,(abs_le.mp hq').2]

/-- Continuous exchange for actual invariant ODE families. The proof uses
quantitative Euler error and the concrete small-step ordering, not an assumed
exchange inequality or a supplied convergence hypothesis. -/
theorem example_continuous_exchange
    (A : InvariantTreatmentFamily exampleFieldA)
    (B : InvariantTreatmentFamily exampleFieldB)
    (s t : ℝ≥0) (p : OrderedState) :
    B.map s (A.map t p) ≤ A.map t (B.map s p) := by
  change (B.map s (A.map t p)).val ≤ (A.map t (B.map s p)).val
  apply pair_order_of_arbitrary_error
  intro ε hε
  let C : ℝ := Real.exp (10*(s:ℝ))*(Real.exp (10*(t:ℝ))*100*(t:ℝ)^2+100*(s:ℝ)^2)
  let D : ℝ := Real.exp (10*(t:ℝ))*(Real.exp (10*(s:ℝ))*100*(s:ℝ)^2+100*(t:ℝ)^2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (128*((s:ℝ)+(t:ℝ))+1+(C+D)/ε)
  have hfrac : 0 ≤ (C+D)/ε := by positivity
  have hss : 0 ≤ (s:ℝ) := s.val_nonneg
  have htt : 0 ≤ (t:ℝ) := t.val_nonneg
  have hn' : 0 < (N:ℝ) := by linarith
  have hn : 0 < N := by exact_mod_cast hn'
  have hs : (s:ℝ)/(N:ℝ) ≤ 1/128 := (div_le_iff₀ hn').2 (by linarith)
  have ht : (t:ℝ)/(N:ℝ) ≤ 1/128 := (div_le_iff₀ hn').2 (by linarith)
  let a := repeatMap (eulerA ((t:ℝ)/(N:ℝ)) (by positivity) ht) N p
  let b := repeatMap (eulerB ((s:ℝ)/(N:ℝ)) (by positivity) hs) N p
  let ba := repeatMap (eulerB ((s:ℝ)/(N:ℝ)) (by positivity) hs) N a
  let ab := repeatMap (eulerA ((t:ℝ)/(N:ℝ)) (by positivity) ht) N b
  have ha : ‖a.val-(A.map t p).val‖ ≤ Real.exp (10*(t:ℝ))*(100*(t:ℝ)^2/(N:ℝ)) := by
    simpa [a,chosenEuler] using example_flow_endpoint_error true A t N hn ht p p
  have hb : ‖b.val-(B.map s p).val‖ ≤ Real.exp (10*(s:ℝ))*(100*(s:ℝ)^2/(N:ℝ)) := by
    simpa [b,chosenEuler] using example_flow_endpoint_error false B s N hn hs p p
  have hba : ‖ba.val-(B.map s (A.map t p)).val‖ ≤ C/(N:ℝ) := by
    have he := example_flow_endpoint_error false B s N hn hs a (A.map t p)
    calc
      ‖ba.val-(B.map s (A.map t p)).val‖ ≤
        Real.exp (10*(s:ℝ))*(‖a.val-(A.map t p).val‖+100*(s:ℝ)^2/(N:ℝ)) := he
      _ ≤ Real.exp (10*(s:ℝ))*(Real.exp (10*(t:ℝ))*(100*(t:ℝ)^2/(N:ℝ))+100*(s:ℝ)^2/(N:ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add ha (le_refl _)) (Real.exp_pos _).le
      _ = C/(N:ℝ) := by dsimp [C]; ring
  have hab : ‖ab.val-(A.map t (B.map s p)).val‖ ≤ D/(N:ℝ) := by
    have he := example_flow_endpoint_error true A t N hn ht b (B.map s p)
    calc
      ‖ab.val-(A.map t (B.map s p)).val‖ ≤
        Real.exp (10*(t:ℝ))*(‖b.val-(B.map s p).val‖+100*(t:ℝ)^2/(N:ℝ)) := he
      _ ≤ Real.exp (10*(t:ℝ))*(Real.exp (10*(s:ℝ))*(100*(s:ℝ)^2/(N:ℝ))+100*(t:ℝ)^2/(N:ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hb (le_refl _)) (Real.exp_pos _).le
      _ = D/(N:ℝ) := by dsimp [D]; ring
  have hnlarge : (C+D)/ε ≤ (N:ℝ) := by linarith
  have hsum := (div_le_iff₀ hε).1 hnlarge
  refine ⟨ba.val,ab.val,?_,?_,?_⟩
  · exact example_euler_blocks _ _ (by positivity) (by positivity) ht hs N N p
  · exact le_trans hba ((div_le_iff₀ hn').2 (by nlinarith only [hsum,hD]))
  · exact le_trans hab ((div_le_iff₀ hn').2 (by nlinarith only [hsum,hC]))

/-- Finite-schedule dominance for the same ODE families, assuming their
semigroup laws and monotonicity (the local exchange itself is now proved). -/
theorem example_continuous_schedule
    (A : InvariantTreatmentFamily exampleFieldA)
    (B : InvariantTreatmentFamily exampleFieldB)
    (hA : ∀ s t p, A.map (s+t) p = A.map s (A.map t p))
    (hB : ∀ s t p, B.map (s+t) p = B.map s (B.map t p))
    (hmA : ∀ t, Monotone (A.map t)) (hmB : ∀ t, Monotone (B.map t))
    (xs : List TreatmentBlock) (p : OrderedState) :
    B.map (totalB xs) (A.map (totalA xs) p) ≤ runBlocks A.map B.map xs p :=
  global_schedule_sorting A.map B.map A.initial B.initial hA hB hmA hmB
    (example_continuous_exchange A B) xs p
end
end ONCOMATH

namespace ONCOMATH
noncomputable section
open scoped NNReal Topology

/-- Monotonicity of an actual invariant treatment family follows from its
Euler approximations, without a separate comparison-theorem hypothesis. -/
theorem example_flow_monotone (a : Bool)
    (P : InvariantTreatmentFamily (if a then exampleFieldA else exampleFieldB))
    (t : ℝ≥0) : Monotone (P.map t) := by
  intro p q hpq
  change (P.map t p).val ≤ (P.map t q).val
  apply pair_order_of_arbitrary_error
  intro ε hε
  let C : ℝ := Real.exp (10*(t:ℝ))*100*(t:ℝ)^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have ht0 : 0 ≤ (t:ℝ) := t.val_nonneg
  obtain ⟨N,hN⟩ := exists_nat_gt (128*(t:ℝ)+1+C/ε)
  have hf : 0 ≤ C/ε := by positivity
  have hn' : 0 < (N:ℝ) := by linarith
  have hn : 0 < N := by exact_mod_cast hn'
  have hs : (t:ℝ)/(N:ℝ) ≤ 1/128 := (div_le_iff₀ hn').2 (by linarith)
  let E := chosenEuler a ((t:ℝ)/(N:ℝ)) (by positivity) hs
  have hm : Monotone E := by
    cases a
    · exact eulerB_mono _ (by positivity) hs
    · exact eulerA_mono _ (by positivity) hs
  have herr : ∀ r : OrderedState, ‖(repeatMap E N r).val-(P.map t r).val‖ ≤ ε := by
    intro r
    have he := example_flow_endpoint_error a P t N hn hs r r
    have he' : ‖(repeatMap E N r).val-(P.map t r).val‖ ≤ C/(N:ℝ) := by
      calc
        _ ≤ Real.exp (10*(t:ℝ))*(‖r.val-r.val‖+100*(t:ℝ)^2/(N:ℝ)) := he
        _ = _ := by simp only [sub_self,norm_zero,zero_add,C]; ring
    have hN' : C/ε ≤ (N:ℝ) := by linarith
    exact le_trans he' ((div_le_iff₀ hn').2 (by simpa [mul_comm] using (div_le_iff₀ hε).1 hN'))
  exact ⟨(repeatMap E N p).val,(repeatMap E N q).val,
    repeatMap_mono E hm N hpq,herr p,herr q⟩

/-- Uniqueness of two invariant trajectories with the same initial point,
using the previously verified differential Gronwall theorem. -/
theorem example_invariant_trajectory_unique (a : Bool) (u v : ℝ → ℝ × ℝ) (T : ℝ)
    (hT : 0 ≤ T) (h0 : u 0 = v 0)
    (hu : ∀ r ∈ Set.Icc 0 T, u r ∈ orderedDomain)
    (hv : ∀ r ∈ Set.Icc 0 T, v r ∈ orderedDomain)
    (hdu : ∀ r ∈ Set.Icc 0 T, HasDerivAt u ((if a then exampleFieldA else exampleFieldB) (u r)) r)
    (hdv : ∀ r ∈ Set.Icc 0 T, HasDerivAt v ((if a then exampleFieldA else exampleFieldB) (v r)) r) :
    u T = v T := by
  let F := if a then exampleFieldA else exampleFieldB
  have hc₁ : ContinuousOn u (Set.Icc 0 T) := fun r hr => (hdu r hr).continuousAt.continuousWithinAt
  have hc₂ : ContinuousOn v (Set.Icc 0 T) := fun r hr => (hdv r hr).continuousAt.continuousWithinAt
  have h₁ : ∀ r ∈ Set.Ico 0 T, HasDerivWithinAt u (F (u r)) (Set.Ici r) r :=
    fun r hr => (hdu r ⟨hr.1,hr.2.le⟩).hasDerivWithinAt
  have h₂ : ∀ r ∈ Set.Ico 0 T, HasDerivWithinAt v (F (v r)) (Set.Ici r) r :=
    fun r hr => (hdv r ⟨hr.1,hr.2.le⟩).hasDerivWithinAt
  have hL : ∀ r ∈ Set.Ico 0 T, ‖F (u r)-F (v r)‖ ≤ 10*‖u r-v r‖ := by
    intro r hr
    have hh := example_fields_lipschitz (u r) (v r) (hu r ⟨hr.1,hr.2.le⟩) (hv r ⟨hr.1,hr.2.le⟩)
    cases a
    · exact hh.2
    · exact hh.1
  have he := two_trajectory_gronwall (fun _ => F) (fun _ => F) u v 0 T 0 10 0
    (by norm_num) hc₁ hc₂ h₁ h₂ (by simp [h0]) hL (by intro r hr; simp) T ⟨hT,le_rfl⟩
  have hz : ‖u T-v T‖ ≤ 0 := by simpa using he
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hz (norm_nonneg _)))

/-- Time translation plus uniqueness establishes the semigroup law. -/
theorem example_flow_semigroup (a : Bool)
    (P : InvariantTreatmentFamily (if a then exampleFieldA else exampleFieldB))
    (s t : ℝ≥0) (p : OrderedState) : P.map (s+t) p = P.map s (P.map t p) := by
  let u : ℝ → ℝ × ℝ := fun r => P.curve p (r+(t:ℝ))
  let v : ℝ → ℝ × ℝ := P.curve (P.map t p)
  have hzero : u 0 = v 0 := by
    dsimp [u,v]
    rw [zero_add,P.agrees]
    simpa only [NNReal.coe_zero,P.initial] using (P.agrees (P.map t p) 0).symm
  have hu : ∀ r ∈ Set.Icc 0 (s:ℝ), u r ∈ orderedDomain := by
    intro r hr
    let z : ℝ≥0 := ⟨r+(t:ℝ),add_nonneg hr.1 t.val_nonneg⟩
    change P.curve p (z:ℝ) ∈ orderedDomain
    rw [P.agrees]
    exact (P.map z p).property
  have hv : ∀ r ∈ Set.Icc 0 (s:ℝ), v r ∈ orderedDomain := by
    intro r hr
    let z : ℝ≥0 := ⟨r,hr.1⟩
    change P.curve (P.map t p) (z:ℝ) ∈ orderedDomain
    rw [P.agrees]
    exact (P.map z (P.map t p)).property
  have hdu : ∀ r ∈ Set.Icc 0 (s:ℝ), HasDerivAt u ((if a then exampleFieldA else exampleFieldB) (u r)) r := by
    intro r hr
    have hd := P.ode p (r+(t:ℝ)) (add_nonneg hr.1 t.val_nonneg)
    have hshift : HasDerivAt (fun z : ℝ => z + (t:ℝ)) 1 r := by
      simpa only [id_eq] using (hasDerivAt_id r).add_const (t:ℝ)
    simpa only [u, Function.comp_def, one_smul] using hd.scomp r hshift
  have hdv : ∀ r ∈ Set.Icc 0 (s:ℝ), HasDerivAt v ((if a then exampleFieldA else exampleFieldB) (v r)) r :=
    fun r hr => P.ode _ r hr.1
  have he := example_invariant_trajectory_unique a u v (s:ℝ) s.val_nonneg hzero hu hv hdu hdv
  apply Subtype.ext
  change P.curve p ((s:ℝ)+(t:ℝ)) = P.curve (P.map t p) (s:ℝ) at he
  change P.curve p ((s+t:ℝ≥0):ℝ) = P.curve (P.map t p) (s:ℝ) at he
  rw [P.agrees,P.agrees] at he
  exact he

/-- Finite-schedule dominance for every pair of invariant solution families.
No exchange, convergence, monotonicity or semigroup assumption is needed.
The final section constructs such families for the example. -/
theorem example_continuous_schedule_from_ode
    (A : InvariantTreatmentFamily exampleFieldA)
    (B : InvariantTreatmentFamily exampleFieldB)
    (xs : List TreatmentBlock) (p : OrderedState) :
    B.map (totalB xs) (A.map (totalA xs) p) ≤ runBlocks A.map B.map xs p :=
  example_continuous_schedule A B (example_flow_semigroup true A)
    (example_flow_semigroup false B) (example_flow_monotone true A)
    (example_flow_monotone false B) xs p
end
end ONCOMATH

/-! # Existence of the concrete invariant flows
Extend the fields by a nonexpansive retraction, use Picard–Lindelöf on
arbitrary bounded intervals, and glue solutions by uniqueness. Quantitative
Euler approximation then proves invariance, without assuming invariance of
continuous trajectories. -/
namespace ONCOMATH
noncomputable section
open Filter
open scoped NNReal Topology

/-- The minimum of two real coordinates is nonexpansive in the sup norm. -/
theorem minimum_error (x y X Y R : ℝ) (hx : |x-X| ≤ R) (hy : |y-Y| ≤ R) :
    |min x y-min X Y| ≤ R := by
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  apply abs_le.mpr
  rcases le_total x y with h | h <;> rcases le_total X Y with k | k
  · rw [min_eq_left h, min_eq_left k]; exact hx'
  · rw [min_eq_left h, min_eq_right k]; constructor <;> linarith [hx'.1,hx'.2,hy'.1,hy'.2]
  · rw [min_eq_right h, min_eq_left k]; constructor <;> linarith [hx'.1,hx'.2,hy'.1,hy'.2]
  · rw [min_eq_right h, min_eq_right k]; exact hy'

theorem maximum_error (x y X Y R : ℝ) (hx : |x-X| ≤ R) (hy : |y-Y| ≤ R) :
    |max x y-max X Y| ≤ R := by
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  apply abs_le.mpr
  rcases le_total x y with h | h <;> rcases le_total X Y with k | k
  · rw [max_eq_right h, max_eq_right k]; exact hy'
  · rw [max_eq_right h, max_eq_left k]; constructor <;> linarith [hx'.1,hx'.2,hy'.1,hy'.2]
  · rw [max_eq_left h, max_eq_right k]; constructor <;> linarith [hx'.1,hx'.2,hy'.1,hy'.2]
  · rw [max_eq_left h, max_eq_left k]; exact hx'

def clamp01 (x : ℝ) : ℝ := min 1 (max 0 x)

theorem clamp01_bounds (x : ℝ) : 0 ≤ clamp01 x ∧ clamp01 x ≤ 1 := by
  unfold clamp01
  exact ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

theorem clamp01_eq (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : clamp01 x = x := by
  simp only [clamp01,max_eq_right h0,min_eq_right h1]

theorem clamp01_error (x y R : ℝ) (hR : 0 ≤ R) (h : |x-y| ≤ R) :
    |clamp01 x-clamp01 y| ≤ R := by
  unfold clamp01
  exact minimum_error 1 (max 0 x) 1 (max 0 y) R (by simpa using hR)
    (maximum_error 0 x 0 y R (by simpa using hR) h)

/-- A retraction onto the closed ordered simplex, in the product sup norm. -/
def orderedRetract (p : ℝ × ℝ) : ℝ × ℝ :=
  (min (clamp01 p.1) (clamp01 p.2), clamp01 p.2)

theorem orderedRetract_mem (p : ℝ × ℝ) : orderedRetract p ∈ orderedDomain := by
  change 0 ≤ min (clamp01 p.1) (clamp01 p.2) ∧
    min (clamp01 p.1) (clamp01 p.2) ≤ clamp01 p.2 ∧ clamp01 p.2 ≤ 1
  exact ⟨le_min (clamp01_bounds p.1).1 (clamp01_bounds p.2).1,
    min_le_right _ _, (clamp01_bounds p.2).2⟩

theorem orderedRetract_eq (p : ℝ × ℝ) (hp : p ∈ orderedDomain) : orderedRetract p = p := by
  change 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1 at hp
  have hx := clamp01_eq p.1 hp.1 (le_trans hp.2.1 hp.2.2)
  have hy := clamp01_eq p.2 (le_trans hp.1 hp.2.1) hp.2.2
  apply Prod.ext
  · change min (clamp01 p.1) (clamp01 p.2) = p.1
    rw [hx,hy,min_eq_left hp.2.1]
  · exact hy

theorem orderedRetract_nonexpansive (p q : ℝ × ℝ) :
    ‖orderedRetract p-orderedRetract q‖ ≤ ‖p-q‖ := by
  let R := ‖p-q‖
  have hR : 0 ≤ R := norm_nonneg _
  have hx : |p.1-q.1| ≤ R := by
    change _ ≤ max |p.1-q.1| |p.2-q.2|
    exact le_max_left _ _
  have hy : |p.2-q.2| ≤ R := by
    change _ ≤ max |p.1-q.1| |p.2-q.2|
    exact le_max_right _ _
  have h1 := clamp01_error p.1 q.1 R hR hx
  have h2 := clamp01_error p.2 q.2 R hR hy
  change max |min (clamp01 p.1) (clamp01 p.2)-min (clamp01 q.1) (clamp01 q.2)|
    |clamp01 p.2-clamp01 q.2| ≤ R
  exact max_le (minimum_error _ _ _ _ R h1 h2) h2

def extendedField (a : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  (if a then exampleFieldA else exampleFieldB) (orderedRetract p)

theorem extendedField_eq (a : Bool) (p : ℝ × ℝ) (hp : p ∈ orderedDomain) :
    extendedField a p = (if a then exampleFieldA else exampleFieldB) p := by
  simp only [extendedField, orderedRetract_eq p hp]

theorem extendedField_bounded (a : Bool) (p : ℝ × ℝ) : ‖extendedField a p‖ ≤ 10 := by
  have h := example_fields_bounded (orderedRetract p) (orderedRetract_mem p)
  cases a
  · exact h.2
  · exact h.1

theorem extendedField_lipschitz (a : Bool) (p q : ℝ × ℝ) :
    ‖extendedField a p-extendedField a q‖ ≤ 10*‖p-q‖ := by
  have h := example_fields_lipschitz (orderedRetract p) (orderedRetract q)
    (orderedRetract_mem p) (orderedRetract_mem q)
  have h' := mul_le_mul_of_nonneg_left (orderedRetract_nonexpansive p q) (show (0:ℝ) ≤ 10 by norm_num)
  cases a
  · exact le_trans h.2 h'
  · exact le_trans h.1 h'

/-- Global existence for bounded Lipschitz autonomous fields, obtained by
constructing solutions on arbitrary symmetric intervals and gluing them. -/
theorem bounded_lipschitz_global_solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (F : E → E) (L K : ℝ≥0)
    (hb : ∀ x, ‖F x‖ ≤ (L:ℝ)) (hl : LipschitzWith K F) (x : E) :
    ∃ u : ℝ → E, u 0 = x ∧ ∀ t, HasDerivAt u (F (u t)) t := by
  classical
  have localExists : ∀ r : ℝ≥0, ∃ u : ℝ → E, u 0 = x ∧
      ∀ t ∈ Set.Ioo (-((r:ℝ)+1)) ((r:ℝ)+1), HasDerivAt u (F (u t)) t := by
    intro r
    let R : ℝ≥0 := r+1
    have hR : 0 < (R:ℝ) := by dsimp [R]; positivity
    let t0 : Set.Icc (-(R:ℝ)) (R:ℝ) := ⟨0,by constructor <;> linarith⟩
    have hp : IsPicardLindelof (fun _ : ℝ => F) t0 x (L*R) 0 L K := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro t ht
        exact hl.lipschitzOnWith
      · intro y hy
        exact continuous_const.continuousOn
      · intro t ht y hy
        exact hb y
      · change (L:ℝ)*max ((R:ℝ)-0) (0-(-(R:ℝ))) ≤ (L:ℝ)*(R:ℝ)-0
        simp
    obtain ⟨u,h0,hd⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    refine ⟨u,h0,?_⟩
    intro t ht
    change t ∈ Set.Ioo (-(R:ℝ)) (R:ℝ) at ht
    exact (hd t ⟨ht.1.le,ht.2.le⟩).hasDerivAt
      (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) (fun y hy => ⟨hy.1.le,hy.2.le⟩))
  choose u h0 hd using localExists
  have agree : ∀ (r s : ℝ≥0) (t : ℝ), |t| < (r:ℝ)+1 → |t| < (s:ℝ)+1 → u r t = u s t := by
    intro r s t hr hs
    let R : ℝ := min ((r:ℝ)+1) ((s:ℝ)+1)
    have hR : 0 < R := by dsimp [R]; exact lt_min (by positivity) (by positivity)
    have hr' : R ≤ (r:ℝ)+1 := min_le_left _ _
    have hs' : R ≤ (s:ℝ)+1 := min_le_right _ _
    have ht : t ∈ Set.Ioo (-R) R := abs_lt.mp (lt_min hr hs)
    have eqn : Set.EqOn (u r) (u s) (Set.Ioo (-R) R) := by
      apply ODE_solution_unique_of_mem_Ioo (v := fun _ => F) (s := fun _ => Set.univ) (K := K) (t₀ := 0)
      · intro z hz; exact hl.lipschitzOnWith
      · exact ⟨by linarith, hR⟩
      · intro z hz
        exact ⟨hd r z ⟨by linarith [hz.1],lt_of_lt_of_le hz.2 hr'⟩,Set.mem_univ _⟩
      · intro z hz
        exact ⟨hd s z ⟨by linarith [hz.1],lt_of_lt_of_le hz.2 hs'⟩,Set.mem_univ _⟩
      · exact (h0 r).trans (h0 s).symm
    exact eqn ht
  let radius : ℝ → ℝ≥0 := fun t => ⟨|t|,abs_nonneg t⟩
  let w : ℝ → E := fun t => u (radius t) t
  refine ⟨w,h0 _,?_⟩
  intro t
  have ht : |t| < ((radius t:ℝ≥0):ℝ)+1 := by
    change |t| < |t| + 1
    linarith
  have hmem := abs_lt.mp ht
  have heq : w =ᶠ[𝓝 t] u (radius t) := by
    filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with z hz
    apply agree (radius z) (radius t) z _ (abs_lt.mpr hz)
    change |z| < |z| + 1
    linarith
  have hdt := hd (radius t) t hmem
  have hw : w t = u (radius t) t := rfl
  rw [hw]
  exact hdt.congr_of_eventuallyEq heq

/-- Closedness of the ordered region, in a form suited to quantitative
approximation by invariant Euler endpoints. -/
theorem orderedDomain_of_approx (p : ℝ × ℝ)
    (h : ∀ ε > 0, ∃ q ∈ orderedDomain, ‖q-p‖ ≤ ε) : p ∈ orderedDomain := by
  change 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1
  have coord : ∀ q : ℝ × ℝ, ∀ ε : ℝ, ‖q-p‖ ≤ ε →
      |q.1-p.1| ≤ ε ∧ |q.2-p.2| ≤ ε := by
    intro q ε hq
    change max |q.1-p.1| |q.2-p.2| ≤ ε at hq
    exact ⟨le_trans (le_max_left _ _) hq,le_trans (le_max_right _ _) hq⟩
  refine ⟨?_,?_,?_⟩
  · by_contra! hn
    obtain ⟨q,hq,he⟩ := h (-p.1/2) (by linarith)
    have hq0 : 0 ≤ q.1 := hq.1
    linarith [(abs_le.mp (coord q _ he).1).2]
  · by_contra! hn
    obtain ⟨q,hq,he⟩ := h ((p.1-p.2)/3) (by linarith)
    have hq0 : q.1 ≤ q.2 := hq.2.1
    have hc := coord q _ he
    linarith [(abs_le.mp hc.1).1,(abs_le.mp hc.2).2]
  · by_contra! hn
    obtain ⟨q,hq,he⟩ := h ((p.2-1)/2) (by linarith)
    have hq0 : q.2 ≤ 1 := hq.2.2
    linarith [(abs_le.mp (coord q _ he).2).1]

/-- Every actual solution of the extended ODE starting in the ordered
simplex stays there for all nonnegative times. No invariant-flow premise. -/
theorem extended_solution_invariant (a : Bool) (p : OrderedState) (u : ℝ → ℝ × ℝ)
    (h0 : u 0 = p.val) (hd : ∀ t, HasDerivAt u (extendedField a (u t)) t)
    (t : ℝ) (ht : 0 ≤ t) : u t ∈ orderedDomain := by
  apply orderedDomain_of_approx
  intro ε hε
  let C : ℝ := Real.exp (10*t)*100*t^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (128*t+1+C/ε)
  have hfrac : 0 ≤ C/ε := by positivity
  have hn : 0 < (N:ℝ) := by linarith
  let h : ℝ := t/(N:ℝ)
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hs : h ≤ 1/128 := (div_le_iff₀ hn).2 (by linarith)
  have htime : (N:ℝ)*h = t := by dsimp [h]; field_simp [ne_of_gt hn]
  let z : ℕ → ℝ × ℝ := fun j => (repeatMap (chosenEuler a h hh hs) j p).val
  have hz : ∀ j, z j ∈ orderedDomain := fun j => (repeatMap (chosenEuler a h hh hs) j p).property
  have hup : ∀ j < N, z (j+1) = z j+h • extendedField a (z j) := by
    intro j hj
    rw [extendedField_eq a (z j) (hz j)]
    cases a <;> rfl
  have err := euler_trajectory_grid (extendedField a) Set.univ u z N h 10 10 hh
    (by norm_num) (by norm_num) (fun _ _ => Set.mem_univ _) (fun r _ => hd r)
    (fun _ _ => Set.mem_univ _) hup (fun q _ => extendedField_bounded a q)
    (fun q _ r _ => extendedField_lipschitz a q r)
  have hz0 : z 0 = p.val := rfl
  rw [hz0,h0,sub_self,norm_zero,zero_add,htime] at err
  have he : Real.exp (10*(N:ℝ)*h)*((N:ℝ)*(10*10)*h^2) = C/(N:ℝ) := by
    rw [show 10*(N:ℝ)*h = 10*t by rw [mul_assoc,htime]]
    dsimp [C,h]
    field_simp [ne_of_gt hn] <;> ring
  have he' : ‖z N-u t‖ ≤ C/(N:ℝ) := by
    -- normalize only the time factor, since the endpoint was already rewritten
    have e : Real.exp (10*(N:ℝ)*h) = Real.exp (10*t) := by rw [mul_assoc,htime]
    rw [e] at he
    simp only [e] at err
    exact err.trans_eq he
  have hsmall : C/(N:ℝ) ≤ ε := (div_le_iff₀ hn).2 (by
    have h' : C/ε ≤ (N:ℝ) := by linarith
    have h'' := (div_le_iff₀ hε).1 h'
    linarith [show ε*(N:ℝ) = (N:ℝ)*ε by ring])
  exact ⟨z N,hz N,le_trans he' hsmall⟩

/-- The concrete A and B ODEs possess global invariant trajectories. -/
theorem example_invariant_solution_exists (a : Bool) (p : OrderedState) :
    ∃ u : ℝ → ℝ × ℝ, u 0 = p.val ∧
      (∀ t, 0 ≤ t → u t ∈ orderedDomain) ∧
      ∀ t, 0 ≤ t → HasDerivAt u ((if a then exampleFieldA else exampleFieldB) (u t)) t := by
  have hl : LipschitzWith (10 : ℝ≥0) (extendedField a) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [dist_eq_norm,dist_eq_norm]
    exact extendedField_lipschitz a p q
  obtain ⟨u,h0,hd⟩ := bounded_lipschitz_global_solution (extendedField a) 10 10
    (extendedField_bounded a) hl p.val
  have hi : ∀ t, 0 ≤ t → u t ∈ orderedDomain := fun t ht => extended_solution_invariant a p u h0 hd t ht
  refine ⟨u,h0,hi,?_⟩
  intro t ht
  have h := hd t
  rwa [extendedField_eq a (u t) (hi t ht)] at h

/-- A chosen, now unconditionally existing, invariant treatment family. -/
def actualTreatment (a : Bool) : InvariantTreatmentFamily (if a then exampleFieldA else exampleFieldB) where
  curve p := Classical.choose (example_invariant_solution_exists a p)
  map t p := ⟨Classical.choose (example_invariant_solution_exists a p) (t:ℝ),
    (Classical.choose_spec (example_invariant_solution_exists a p)).2.1 _ t.val_nonneg⟩
  initial p := Subtype.ext (Classical.choose_spec (example_invariant_solution_exists a p)).1
  agrees _ _ := rfl
  ode p := (Classical.choose_spec (example_invariant_solution_exists a p)).2.2

/-- The local exchange inequality for the actual concrete treatment flows. -/
theorem actual_treatment_exchange (s t : ℝ≥0) (p : OrderedState) :
    (actualTreatment false).map s ((actualTreatment true).map t p) ≤
      (actualTreatment true).map t ((actualTreatment false).map s p) :=
  example_continuous_exchange (actualTreatment true) (actualTreatment false) s t p

/-- Unconditional global sorting for the displayed noncommuting example.
The flows are constructed from their polynomial ODEs; no exchange, existence,
invariance, semigroup or monotonicity hypotheses occur in this statement. -/
theorem actual_treatment_schedule_dominance (xs : List TreatmentBlock) (p : OrderedState) :
    (actualTreatment false).map (totalB xs) ((actualTreatment true).map (totalA xs) p) ≤
      runBlocks (actualTreatment true).map (actualTreatment false).map xs p :=
  example_continuous_schedule_from_ode (actualTreatment true) (actualTreatment false) xs p

end
end ONCOMATH

namespace ONCOMATH
noncomputable section
open scoped NNReal

/-- The exact polynomial ODEs have invariant treatment families with local
exchange and global finite-schedule dominance, without any additional hypotheses. -/
theorem example_exists_dominant_flows :
    ∃ (A : InvariantTreatmentFamily exampleFieldA)
      (B : InvariantTreatmentFamily exampleFieldB),
      (∀ (s t : ℝ≥0) (p : OrderedState), B.map s (A.map t p) ≤ A.map t (B.map s p)) ∧
      (∀ (xs : List TreatmentBlock) (p : OrderedState),
        B.map (totalB xs) (A.map (totalA xs) p) ≤ runBlocks A.map B.map xs p) := by
  exact ⟨actualTreatment true, actualTreatment false,
    actual_treatment_exchange, actual_treatment_schedule_dominance⟩

end
end ONCOMATH
