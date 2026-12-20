# ONCOMATH

## Exact Algebraic Certificates for Treatment-Order Dominance in Multitype Branching Processes

**Author:** Hitesh Singh Anottra

ONCOMATH investigates treatment-order dominance, extinction probabilities, and resistance dynamics in heterogeneous cell populations through multitype branching processes, cooperative dynamical systems, and algebraic optimization.

This repository contains the Lean 4 formalization accompanying the research manuscript.

## Mathematical Contributions

- General finite-dimensional Lie-bracket expansion.
- Exact quadratic minimization lemmas.
- Bernstein polynomial positivity certificates.
- Ordered-simplex bracket positivity.
- Noncommuting generators with bidirectional phenotype switching.
- Conditional global treatment-schedule sorting.
- Extinction probability ordering.
- Cooperative vector-field inequalities.
- Grönwall perturbation estimates.
- Strict-margin stability.

## Formal Verification

The repository contains 22 formal theorem declarations and their corresponding proofs. The original solution successfully compiled in Lean 4 with Mathlib.

The formalization covers algebraic results, supporting analytical estimates and conditional schedule-ordering theorems. Full invariant-domain ODE comparison and end-to-end formalization of the manuscript remain outside the present scope.

Independent Comparator verification is pending.

## Repository Structure

| File | Description |
|---|---|
| Challenge.lean | Formal mathematical statements |
| Solution.lean | Lean 4 proofs |
| comparator.json | Verification configuration |
| formalization.yaml | Formalization metadata |
| lean-toolchain | Pinned Lean version |
| lakefile.toml | Project configuration |
| lake-manifest.json | Dependency specifications |

## Environment

- Lean 4 v4.37.1
- Mathlib v4.37.1
- Palomar Comparator

## Research Scope

The results concern mathematical branching-process models and theoretical treatment optimization. They do not constitute clinical recommendations or experimental evidence of treatment efficacy.

## AI Disclosure

OpenAI’s ChatGPT was used to assist with mathematical rechecking, Lean 4 formalization, and computational verification.

## License

Apache License 2.0.

## Palomar Submission

https://submit.palomar-registry.org/
