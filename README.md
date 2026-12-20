# ONCOMATH — partial Lean 4 formalization

Companion formalization of *Exact Algebraic Certificates for Treatment-Order Dominance in Multitype Branching Processes*, Hitesh Singh Anottra, unpublished manuscript v1.1 (December 2026).

## Mathematical content

For a finite type space, define the polynomial vector field f(M,b,q) = Mq − b ⊙ q². The explicit algebraic Jacobian action is J(M,b,q)z = Mz − 2b ⊙ q ⊙ z. The bracket J(A,a,q)f(B,b,q) − J(B,b,q)f(A,a,q) has no cubic terms and has a rowwise separable quadratic structure. The source proves this identity and scalar quadratic minimization lemmas. It also proves that a quadratic form with nonnegative coefficients is nonnegative on nonnegative barycentric weights.

The two-type example uses matrices A = [[−2,1],[2,−3]], B = [[−5,2],[1,−4]] and division vectors (2,1), (1,1/2). Its bracket is nonnegative on x ≤ y, while the first component is strictly negative at (1/10,0). The source proves the ordered-face tangency inequalities and a nonzero commutator entry. This illustrates the distinction between the full cube and ordered-domain algebraic certificates; it does not itself prove invariant-domain flow ordering.

For abstract monotone semigroups on a preordered space, the formal sorting theorem establishes that the sorted two-block schedule is pointwise minimal among finite schedules of equal exposures, **assuming** the local exchange inequality. A separate finite product lemma translates componentwise survival order into reversed extinction-product order. The weighted pairing lemma, cooperative-field contact inequality, Gronwall trajectory estimates and conditional positive-kernel integral lemma are supporting formal results.

## Verification scope

All 22 theorem declarations from `ONCOMATH_Analytical_Fixed.lean` are included in `Solution.lean`, unchanged. The submitter reported successful compilation in the Lean web editor on 20 December 2026; its exact toolchain was not recorded. This packaged repository pins Lean and Mathlib v4.37.1, taken from the official PalomarTemplate, and **requires a fresh build and Comparator run**. No independent registry verification or registration is claimed.

Not proved here: the full ODE comparison theorem; existence, positivity and representation of its variational propagator; simplex invariance; actual differentiation of the polynomial field; the exact polynomial-time algorithm and complexity; full Bernstein representation; the full SCC/Perron–Frobenius obstruction; branching-process semantics; the unconditional global extinction optimization claim. The mathematical source is a theoretical model, not clinical evidence. The manuscript itself is not included in this archive; add your existing v1.1 PDF if you have permission to redistribute it.

## Build and check

Install elan and the pinned Lean toolchain, then run from the repository root:

```sh
lake exe cache get
lake build
lake env lean Solution.lean
lake comparator --config comparator.json
```

Use Linux with bubblewrap installed for Comparator. Palomar independently configures its bundled checkers; a local default Comparator run is not a registry decision. Challenge.lean intentionally contains one `sorry` per advertised statement; Solution.lean must compile without proof placeholders or custom axioms. The permitted axioms are propext, Quot.sound, and Classical.choice. Do not import Challenge into Solution.

## Provenance and licence

The research and Lean development were directed by Hitesh Singh Anottra with substantial OpenAI ChatGPT assistance in mathematical derivation, proof scripting and manuscript development. The submitter tested successive files in the web editor. AI critiques do not establish mathematical priority or independent review. The proposed source licence is Apache-2.0; confirm authorship, maintainership and permission to license the files before public upload. See formalization.yaml for exact scope and automation disclosure.
