module

public import Mathlib

@[expose] public section

/-!
# ONCOMATH — algebraic core of Paper I

Statement-only audit module. Deliberate sorry placeholders here are checked against Solution.lean by Comparator.
This file does not formalize the ODE comparison or branching-process semantics.
The ODE comparison and branching-process semantics are outside this submission.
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
  sorry
end GeneralBracket

section QuadraticMinimization

/-- Convex stationary point: exact global minimum, without division. -/
theorem quadratic_stationary_min (u l r y : ℝ) (hu : 0 ≤ u)
    (hr : 2*u*r+l=0) : u*r^2+l*r ≤ u*y^2+l*y := by
  sorry
/-- A concave quadratic has an endpoint minimum on [0,1]. -/
theorem quadratic_concave_min (u l y : ℝ) (hu : u ≤ 0)
    (hy : 0 ≤ y) (hy1 : y ≤ 1) : min 0 (u+l) ≤ u*y^2+l*y := by
  sorry
end QuadraticMinimization

section Simplex

variable {ι : Type*} [Fintype ι]

/-- Nonnegative quadratic Bernstein coefficients certify positivity on a simplex.
The barycentric normalization is unnecessary for this implication. -/
theorem bernstein_certificate (C : ι → ι → ℝ) (w : ι → ℝ)
    (hC : ∀ i j, 0 ≤ C i j) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ ∑ i, ∑ j, C i j * w i * w j := by
  sorry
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
  sorry
theorem example_bracket_two (u w : ℝ) :
    H2 u (u+w) = (5/2)*(u+w)^2 + 3*w := by
  sorry
/-- Both components are nonnegative on the ordered simplex (indeed on y ≥ x). -/
theorem example_ordered_bracket (x y : ℝ) (h : x ≤ y) :
    0 ≤ H1 x y ∧ 0 ≤ H2 x y := by
  sorry
/-- The same example fails the full-cube bracket condition. -/
theorem example_negative_cube_witness : H1 (1/10 : ℝ) 0 < 0 := by
  sorry
/-- Tangency on the ordered face for each treatment. -/
theorem example_ordered_face (x : ℝ) :
    0 ≤ A2 x x - A1 x x ∧ 0 ≤ B2 x x - B1 x x := by
  sorry
/-- Exact noncommutation, expressed by the first entry of AB-BA. -/
theorem example_noncommutation :
    (-2 : ℝ)*(-5) + 1*1 - ((-5)*(-2) + 2*2) = -3 := by
  sorry
end Example


end

end ONCOMATH

/-!
# Analytical reduction and schedule sorting

The sorting theorem below is a complete abstract order-theoretic proof.
The local exchange inequality is an explicit hypothesis; this file does
not establish that inequality for the branching ODE. The perturbation lemma assumes individual
trajectory error estimates; the later analytical layer uses Mathlib’s Gronwall inequality.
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
  sorry
end Sorting

section Extinction
variable {ι : Type*} [Fintype ι]

/-- Each index denotes an individual initial lineage (repeated phenotypes
are allowed). Componentwise survival dominance reverses extinction order. -/
theorem extinction_product_order (q r : ι → ℝ)
    (hqr : ∀ i, q i ≤ r i) (hr : ∀ i, r i ≤ 1) :
    (∏ i, (1-r i)) ≤ ∏ i, (1-q i) := by
  sorry
/-- Positive weighted pairing detects any nonzero nonnegative matrix.
This is the last algebraic step of the positive-commutator obstruction. -/
theorem nonnegative_pairing_zero (L : ι → ι → ℝ) (u v : ι → ℝ)
    (hL : ∀ i j, 0 ≤ L i j) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (hz : (∑ i, ∑ j, u i * L i j * v j) = 0) : ∀ i j, L i j = 0 := by
  sorry
end Extinction

section Perturbation

/-- Two independent endpoint estimates imply the difference estimate.
Instantiate E with the Gronwall bound, once established analytically. -/
theorem perturbation_difference (a b a' b' E : ℝ)
    (ha : |a' - a| ≤ E) (hb : |b' - b| ≤ E) :
    |(a' - b') - (a - b)| ≤ 2*E := by
  sorry
/-- A strict reference margin survives endpoint errors smaller than half
that margin. This is the algebraic conclusion of the robustness theorem. -/
theorem strict_margin_stable (a b a' b' E m : ℝ)
    (ha : |a' - a| ≤ E) (hb : |b' - b| ≤ E)
    (hm : m ≤ a-b) (he : 2*E < m) : b' < a' := by
  sorry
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
  sorry
/-- The differential error inequality follows from a Lipschitz vector field
and a uniform perturbation bound, expressed at the two trajectories. -/
theorem vector_field_error_bound (f g : E → E) (u v : E) (L ε : ℝ)
    (hlip : ‖f u - f v‖ ≤ L * ‖u-v‖)
    (hpert : ‖g v - f v‖ ≤ ε) :
    ‖f u - g v‖ ≤ L * ‖u-v‖ + ε := by
  sorry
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
  sorry
/-- Composition of two block estimates gives exactly the total-duration
bound, without assuming differentiability across the switching time. -/
theorem two_block_error (d₁ d₂ L ε s t : ℝ)
    (h₁ : d₁ ≤ ε/L*(Real.exp (L*s)-1))
    (h₂ : d₂ ≤ d₁*Real.exp (L*t)+ε/L*(Real.exp (L*t)-1)) :
    d₂ ≤ ε/L*(Real.exp (L*(s+t))-1) := by
  sorry
end Gronwall

section CooperativeAlgebra
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact secant matrix action for the branching field. Its off-diagonal
entries equal M, so averaging Jacobians preserves the Metzler property. -/
theorem field_secant (M : ι → ι → ℝ) (b u v : ι → ℝ) (i : ι) :
    field M b u i - field M b v i =
      (∑ j, M i j * (u j-v j)) - b i*(u i+v i)*(u i-v i) := by
  sorry
/-- Quasimonotonicity at a contact face, the algebraic premise of Kamke
comparison for the branching field. -/
theorem field_contact_monotone (M : ι → ι → ℝ) (b u v : ι → ℝ) (i : ι)
    (hM : ∀ j, j ≠ i → 0 ≤ M i j)
    (huv : ∀ j, u j ≤ v j) (hi : u i = v i) :
    field M b u i ≤ field M b v i := by
  sorry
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
  sorry
end PositiveKernel

end
end ONCOMATH
