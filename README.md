# An explicit Mertens-type bound for inert primes, and the Heegner–Stark theorem, in Lean 4

This repository contains a Lean 4 / Mathlib formalization of three results:

1. an **explicit upper bound for the sum of `log p / p` over primes inert in a quadratic field**
   (Theorem 5.2 of the manuscript cited below);
2. the same bound with an **absolute, effective constant** (Theorem 5.1), the estimate which,
   by the classical argument recalled in the manuscript, rules out Landau–Siegel zeros;
3. the **Heegner–Stark theorem**: the imaginary quadratic fields of class number one are exactly
   those of discriminant `-3, -4, -7, -8, -11, -19, -43, -67, -163`.

The proofs follow closely the arguments of

> V. Blomer, B. Green, A. Pascadi, K. Pratt, L. Silberman and T. Tao,
> *The log-product formula method and Landau–Siegel zeros*, manuscript in preparation.

The manuscript is not yet public. This README will be updated with a reference once it is.

## The results

The statements of record are in [`Challenge.lean`](Challenge.lean), written using Mathlib
definitions only; the proofs are in [`Solution.lean`](Solution.lean), which derives each
statement from the library [`LandauSiegel/`](LandauSiegel). All logarithms are natural.

Throughout, `D ≠ 1` is a fundamental discriminant, i.e. the discriminant of a quadratic field
(Mathlib's `Int.IsFundamentalDiscr`, which also counts `D = 1`, so that case is excluded
explicitly). A prime `p` is *inert* in `ℚ(√D)` when the Kronecker symbol `(D/p)` equals `-1`. In
the Lean statements this is written out as `jacobiSym D p = -1` for odd `p`, and as
`D ≡ 3, 5 (mod 8)` for `p = 2`.

**Theorem 5.2 (`HeegnerStarkChallenge.inert_prime_sum_le_explicit`).** Let `N ≥ √|D|` be a
natural number, and put `s = √|D|`, `t = log N` and `m(x) = ∑_{p ≤ x} log p / p − log x`. Then

```text
∑_{p ≤ N, (D/p) = −1} log p / p
    ≤ (1/2) log N + (1/4) log |D| + log log N + log 13 + A(t) + B(s, t) + m(13t/2),
```

where

```text
A(t)    = 3 (1 + (13t + 2)/(2eᵗ))² (log 4 + 4/13 + (log 4 + 5t)/(2eᵗ)),
B(s, t) = (1 + 3/eᵗ) (1/13 + (2 log s + 4 log 2)/(26t)).
```

**Theorem 5.1 (`HeegnerStarkChallenge.inert_prime_sum_le`).** There is an absolute constant `C`
such that for every fundamental discriminant `D ≠ 1` and every natural number `N ≥ √|D|`,

```text
∑_{p ≤ N, (D/p) = −1} log p / p ≤ (1/2) log N + (1/4) log |D| + log log N + C.
```

**The Heegner–Stark theorem (`HeegnerStarkChallenge.heegner_stark`).** Let `−d` be a negative
fundamental discriminant. Then the imaginary quadratic field of discriminant `−d` has class number
one if and only if `d ∈ {3, 4, 7, 8, 11, 19, 43, 67, 163}`.

In Lean, "the field of discriminant `−d` has class number one" is
expressed as the existence of a number field `K` with `[K : ℚ] = 2`, `NumberField.discr K = −d`
and `NumberField.classNumber K = 1`. A quadratic field is determined by its discriminant, but
that fact is neither stated nor needed. For each of the nine values, the proof exhibits an
explicit field `ℚ[x]/(x² + d)` (or `ℚ[x]/(x² + d/4)`) with the required properties.

## Relation to the manuscript

The Lean proofs follow the manuscript's arguments closely:

* **Theorems 5.1 and 5.2** (§5, *Proof of no Landau–Siegel zeros*) are proved by the manuscript's
  log-product formula method: an auxiliary determinant built from a discrete triangle of lattice
  points, an Archimedean upper bound via Hadamard's inequality, and a lower bound coming from the
  divisibility of the determinant by powers of the inert primes, with the explicit parameter
  choices of the manuscript. See
  [`LandauSiegel/Theorem5_2.lean`](LandauSiegel/Theorem5_2.lean).
* **The Heegner–Stark theorem** (§8, *No tenth discriminant*) is proved via the manuscript's
  Theorem 8.2: a negative fundamental discriminant of class number one has `d < 50000`. This
  combines Theorem 5.2 with the explicit Mertens estimate of Corollary 8.4 and the split-prime
  bound of Lemma 8.5 ([`LandauSiegel/Theorem8_2.lean`](LandauSiegel/Theorem8_2.lean) and its
  subdirectories).
* **The finite range.** The manuscript sketches the hand calculation that disposes of the range
  `d < 50000`. Here that calculation is carried out in Lean, along the same lines
  ([`LandauSiegel/Sieve/`](LandauSiegel/Sieve) and [`LandauSiegel/Classify/`](LandauSiegel/Classify)).
  Genus theory forces `d` to be prime (or `d ≤ 8`); inertness at `2, 3, 5, 7` confines `d` to the
  classes `43, 67, 163, 403, 547, 667` mod `840`; inertness at the primes `11 ≤ p ≤ 37` then leaves
  no `d` with `163 < d < 50000`; and the bound `d < 4p` for every split prime `p` excludes the
  remaining candidates `d ≤ 163`. Conversely,
  class number one for the nine fields follows from Minkowski's bound, by checking that the few
  primes below it are inert.

**This repository is not a formalization of the whole manuscript.** It formalizes only the three
results above, together with the intermediate results their proofs need. In particular:

* the manuscript's other applications of the log-product formula method (§§2–4, 6, 7 and 9) are
  not formalized;
* the deduction from Theorem 5.1 to the absence of Landau–Siegel zeros (Appendix B), and the
  historical discussion (Appendix C), are not formalized. The results stated here are about sums
  over primes; no statement about zeros of `L`-functions is proved.

Some standard background results are taken from libraries instead of being re-proved:

* from [Mathlib](https://github.com/leanprover-community/mathlib4): Minkowski's bound in the form
  of the class-number criteria for rings of integers, and the general theory of number fields;
* from [Tau Ceti](https://github.com/TauCetiProject/TauCeti): Hadamard's inequality for Gram
  determinants; the rings of integers and discriminants of quadratic fields (`𝓞 = ℤ[√d]` or
  `ℤ[(1+√d)/2]`, with discriminant `4d` or `d`); and class number one for quadratic fields with
  `|disc| ≤ 9`.

The Heegner–Stark classification of imaginary quadratic fields of class number one is listed as a
target in Tau Ceti's
[*Imaginary quadratic class numbers* roadmap](https://taucetiproject.org/roadmap.html?id=TauCetiRoadmap%2FImaginaryQuadraticClassNumber).
The statement proved here may be of use there.

## Verification

The repository is a single Lake project. Its only direct dependency is Tau Ceti, pinned to a
fixed commit in [`lakefile.toml`](lakefile.toml); Mathlib comes in through Tau Ceti at the
revision recorded in [`lake-manifest.json`](lake-manifest.json). The toolchain is in
[`lean-toolchain`](lean-toolchain).

```sh
lake exe cache get   # download prebuilt Mathlib
lake build           # builds the library, Challenge.lean and Solution.lean
```

[`comparator.json`](comparator.json) lists the three compared theorems for
[Comparator](https://github.com/leanprover/comparator), which checks that `Solution.lean` proves
exactly the statements of `Challenge.lean` using only the axioms `propext`, `Quot.sound` and
`Classical.choice`. `Challenge.lean` contains one deliberate `sorry` for each of the three
statements; the library and `Solution.lean` contain none. All finite computations (the sieve
over residue classes, the Kronecker-symbol tables and the primality checks) are checked by the
Lean kernel through `decide` and `norm_num`; `native_decide` is not used.

## Provenance

The initial Lean development was generated using the SAIR Open Math Model OS, following the
manuscript. It was then refactored for submission to the [Palomar](https://palomar-registry.org)
registry by Claude (Anthropic). The refactoring moved the code to current Mathlib and Mathlib's
module system, replaced copied and re-proved standard material with the Tau Ceti library, removed
unused code, and added the definition-free statements of `Challenge.lean`. The mathematical
arguments are unchanged, except that in a few places a standard result proved in the manuscript
(or in the initial development) is now obtained by citing a Mathlib or Tau Ceti theorem.

## Licence

Apache 2.0; see [`LICENSE`](LICENSE).
