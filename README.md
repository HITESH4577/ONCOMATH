# ONCOMATH
[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-21-000080.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000080)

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

## Independent Verification
- **Verified commit:** `e5a331038ca731c1b78768f633a3a48a8b26b964`

ONCOMATH was independently verified and registered in the Palomar Registry on 21 December 2026.

All seven selected mathematical declarations passed Comparator verification and were successfully checked by Lean's kernel and the independent con-ron and nanoda kernels.

- **Registry ID:** PALOMAR-2026-12-21-000080 v1
- **Lean version:** v4.37.1
- **Permitted axioms:** propext, Quot.sound, Classical.choice
- **Statement dependencies:** Mathlib only
- **Automated editorial review:** No blocking problems identified

[Official Palomar Registry Record](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000080&version=1)

Before submission, the formalization was checked using the Lean web editor and GitHub CI. Independent verification was subsequently completed by Palomar.

The registration establishes formal mathematical correctness of the selected statements, rather than clinical efficacy, human peer review or independent confirmation of novelty.

## Environment and submission

Lean 4 and Mathlib are pinned by the existing repository configuration. Run `lake build` and the existing Comparator CI workflow. Submission: https://submit.palomar-registry.org/

## AI Disclosure

OpenAI's ChatGPT was used to assist with mathematical derivations and rechecking, Lean 4 formalization, and computational verification. The author directed the research and tested the formal proof scripts.

## License

Apache License 2.0.
