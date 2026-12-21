# ONCOMATH

## Exact Algebraic Certificates for Treatment-Order Dominance in Multitype Branching Processes

**Author:** Hitesh Singh Anottra

This revision addresses the automated Palomar review of commit `4ace28fa83b29faf18221828e2e22cf84818f5bc`. The earlier submission established bracket positivity but did not derive the actual treatment-flow exchange inequality. The present formalization supplies that missing link for the displayed two-type example.

## Concrete result

The vector fields are

- A(x,y) = (-2x + y - 2x², 2x - 3y - y²).
- B(x,y) = (-5x + 2y - x², x - 4y - y²/2).

On K = {(x,y) : 0 ≤ x ≤ y ≤ 1}, both fields have global forward invariant solution families. Write their time maps as ΦA and ΦB. For every nonnegative s,t and p in K,

    ΦB(s, ΦA(t,p)) ≤ ΦA(t, ΦB(s,p))

in componentwise order. Moreover, among all finite schedules of the same total exposures, the backward composition with the B block outside the A block is pointwise minimal. The full-cube bracket test fails at (1/10,0); the example is noncommuting.

## Proof method

1. Exact polynomial Euler exchange with sufficiently small nonnegative steps.
2. Ordered-domain invariance and monotonicity of the Euler maps.
3. Quantitative Euler error estimates, deriving convergence rather than assuming it.
4. Global existence by a nonexpansive retraction, a bounded Lipschitz extension and Picard–Lindelöf; invariance by the error estimates.
5. Continuous exchange, uniqueness, semigroup laws and finite-list sorting.

## Main Lean declarations

- `ONCOMATH.example_invariant_solution_exists`
- `ONCOMATH.example_continuous_exchange`
- `ONCOMATH.example_continuous_schedule_from_ode`
- `ONCOMATH.actual_treatment_exchange`
- `ONCOMATH.actual_treatment_schedule_dominance`
- `ONCOMATH.example_exists_dominant_flows`

The final declaration explicitly asserts the existence of actual invariant treatment families satisfying both exchange and finite-schedule dominance, without additional assumptions. The focused Challenge lists seven research statements, including the counterexample to full-cube positivity.

## Verification

The 70-theorem existence extension was reported by the author to compile in the Lean web editor. Solution.lean retains these proofs and adds one wrapper theorem. A fresh build and independent Comparator audit of the revised repository are pending. The Challenge contains intentional proof placeholders; the Solution contains none.

The general theorem for arbitrary vector fields, full manuscript, and stochastic branching-process semantics are not claimed to be completely formalized. This is theoretical mathematical research, not clinical evidence or treatment advice.

## Environment and submission

Lean 4 and Mathlib are pinned by the existing repository configuration. Run `lake build` and the existing Comparator CI workflow. Submission: https://submit.palomar-registry.org/

## AI Disclosure

OpenAI's ChatGPT was used to assist with mathematical derivations and rechecking, Lean 4 formalization, and computational verification. The author directed the research and tested the formal proof scripts.

## License

Apache License 2.0.
