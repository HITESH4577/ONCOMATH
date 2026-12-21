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
this formalization. Challenge specification: seven selected theorem bodies are intentionally
replaced by sorry; the initial algebraic declarations and required definitions are retained. Independent verification of the solution is pending.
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
      (∑ j, B i j * a j * q j ^ 2) -
      (∑ j, A i j * b j * q j ^ 2) := by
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

theorem example_ordered_bracket (x y : ℝ) (h : x ≤ y) :
    0 ≤ H1 x y ∧ 0 ≤ H2 x y := by
  sorry

theorem example_negative_cube_witness : H1 (1/10 : ℝ) 0 < 0 := by
  sorry

theorem example_ordered_face (x : ℝ) :
    0 ≤ A2 x x - A1 x x ∧ 0 ≤ B2 x x - B1 x x := by
  constructor
  · unfold A1 A2
    nlinarith [sq_nonneg x]
  · unfold B1 B2
    nlinarith [sq_nonneg x]

theorem example_noncommutation :
    (-2 : ℝ)*(-5) + 1*1 - ((-5)*(-2) + 2*2) = -3 := by
  sorry

end Example
end
end ONCOMATH

namespace ONCOMATH
noncomputable section
open scoped BigOperators NNReal
section Sorting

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
def runBlocks (A B : ℝ≥0 → X → X) : List TreatmentBlock → X → X
  | [], x => x
  | .a t :: xs, x => A t (runBlocks A B xs x)
  | .b t :: xs, x => B t (runBlocks A B xs x)

end Sorting
end
end ONCOMATH

namespace ONCOMATH
noncomputable section
open Filter
open scoped NNReal Topology

abbrev OrderedState := {p : ℝ × ℝ // 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1}

end
end ONCOMATH

namespace ONCOMATH
noncomputable section
open scoped NNReal Topology

def orderedDomain : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1}
def exampleFieldA (p : ℝ × ℝ) : ℝ × ℝ := (A1 p.1 p.2, A2 p.1 p.2)
def exampleFieldB (p : ℝ × ℝ) : ℝ × ℝ := (B1 p.1 p.2, B2 p.1 p.2)

end
end ONCOMATH

namespace ONCOMATH
noncomputable section
open scoped NNReal Topology

structure InvariantTreatmentFamily (F : (ℝ × ℝ) → ℝ × ℝ) where
  map : ℝ≥0 → OrderedState → OrderedState
  curve : OrderedState → ℝ → ℝ × ℝ
  initial : ∀ p, map 0 p = p
  agrees : ∀ p (t : ℝ≥0), curve p (t:ℝ) = (map t p).val
  ode : ∀ p t, 0 ≤ t → HasDerivAt (curve p) (F (curve p t)) t

theorem example_continuous_exchange
    (A : InvariantTreatmentFamily exampleFieldA)
    (B : InvariantTreatmentFamily exampleFieldB)
    (s t : ℝ≥0) (p : OrderedState) :
    B.map s (A.map t p) ≤ A.map t (B.map s p) := by
  sorry

end
end ONCOMATH

namespace ONCOMATH
noncomputable section
open scoped NNReal Topology

theorem example_continuous_schedule_from_ode
    (A : InvariantTreatmentFamily exampleFieldA)
    (B : InvariantTreatmentFamily exampleFieldB)
    (xs : List TreatmentBlock) (p : OrderedState) :
    B.map (totalB xs) (A.map (totalA xs) p) ≤ runBlocks A.map B.map xs p := by
  sorry

end
end ONCOMATH

namespace ONCOMATH
noncomputable section
open Filter
open scoped NNReal Topology

theorem example_invariant_solution_exists (a : Bool) (p : OrderedState) :
    ∃ u : ℝ → ℝ × ℝ, u 0 = p.val ∧
      (∀ t, 0 ≤ t → u t ∈ orderedDomain) ∧
      ∀ t, 0 ≤ t → HasDerivAt u ((if a then exampleFieldA else exampleFieldB) (u t)) t := by
  sorry

end
end ONCOMATH

namespace ONCOMATH
noncomputable section
open scoped NNReal

theorem example_exists_dominant_flows :
    ∃ (A : InvariantTreatmentFamily exampleFieldA)
      (B : InvariantTreatmentFamily exampleFieldB),
      (∀ (s t : ℝ≥0) (p : OrderedState), B.map s (A.map t p) ≤ A.map t (B.map s p)) ∧
      (∀ (xs : List TreatmentBlock) (p : OrderedState),
        B.map (totalB xs) (A.map (totalA xs) p) ≤ runBlocks A.map B.map xs p) := by
  sorry

end
end ONCOMATH
