module

public import Mathlib

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! # Concrete continuous-time treatment-order dominance
The seven statements below specify the noncommuting two-type example,
its ordered-domain bracket sign, global invariant solutions, local exchange,
and finite-schedule dominance. Supporting proofs are in Solution.lean.
-/

namespace ONCOMATH
noncomputable section
open scoped BigOperators
section Example

def A1 (x y : ℝ) : ℝ := -2*x + y - 2*x^2
def A2 (x y : ℝ) : ℝ := 2*x - 3*y - y^2
def B1 (x y : ℝ) : ℝ := -5*x + 2*y - x^2
def B2 (x y : ℝ) : ℝ := x - 4*y - y^2/2

def H1 (x y : ℝ) : ℝ :=
  (-2-4*x)*B1 x y + B2 x y - ((-5-2*x)*A1 x y + 2*A2 x y)
def H2 (x y : ℝ) : ℝ :=
  2*B1 x y + (-3-2*y)*B2 x y - (A1 x y + (-4-y)*A2 x y)

theorem example_ordered_bracket (x y : ℝ) (h : x ≤ y) :
    0 ≤ H1 x y ∧ 0 ≤ H2 x y := by
  sorry

theorem example_negative_cube_witness : H1 (1/10 : ℝ) 0 < 0 := by
  sorry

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
