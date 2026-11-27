module

public import Mathlib.NumberTheory.FundamentalDiscriminant
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# An explicit Mertens-type bound for inert primes, and the Heegner–Stark theorem

This file states, without proof, the results registered from this repository. The proofs are in
`Solution.lean`, which derives each statement from the library `LandauSiegel`.

The source is the expository manuscript of V. Blomer, B. Green, A. Pascadi, K. Pratt,
L. Silberman and T. Tao on the log-product formula method and Landau–Siegel zeros (work in
progress). Theorem numbers below refer to that manuscript.

## Conventions

* *Fundamental discriminant.* `Int.IsFundamentalDiscr D` is Mathlib's notion: `D ≡ 0, 1 (mod 4)`
  and `D` is not `f ^ 2` times a smaller discriminant. Mathlib counts `D = 1` as fundamental, so
  the inert-prime theorems add `D ≠ 1`; the fundamental discriminants other than `1` are exactly
  the discriminants of quadratic fields.
* *Inert primes.* A prime `p` is inert in `ℚ(√D)` exactly when the Kronecker symbol `(D/p)`
  equals `-1`. For odd `p` this is the Jacobi (here Legendre) symbol `jacobiSym D p = -1`; for
  `p = 2` it is the classical rule `D ≡ 3, 5 (mod 8)`. Both cases are written out below; no
  Kronecker symbol is defined.
* *Sums over primes.* `∑ p ∈ Finset.range (N + 1) with P p, f p` is the sum over `p ≤ N` with
  `P p`. All logarithms are natural logarithms; `√` is the real square root.

There are no definitions in this file: every quantity is written out in terms of Mathlib.
-/

namespace HeegnerStarkChallenge

/-- **Theorem 5.2 (`siegel-explicit`).** Let `D ≠ 1` be a fundamental discriminant and let
`N` be a natural number with `N ≥ √|D|`. Put `s = √|D|` and `t = log N`, and let
`m(x) = ∑_{p ≤ x} log p / p - log x` be the error term in Mertens' theorem. Then
```
∑_{p ≤ N, (D/p) = -1} log p / p
    ≤ (1/2) log N + (1/4) log |D| + log log N + log 13 + A(t) + B(s, t) + m(13t/2),
```
where
```
A(t)    = 3 (1 + (13t + 2) / (2eᵗ))² (log 4 + 4/13 + (log 4 + 5t) / (2eᵗ)),
B(s, t) = (1 + 3/eᵗ) (1/13 + (2 log s + 4 log 2) / (26t)).
```
The sum on the left is over the primes `p ≤ N` that are inert in `ℚ(√D)`. -/
theorem inert_prime_sum_le_explicit (D : ℤ) (hD : Int.IsFundamentalDiscr D) (hD1 : D ≠ 1)
    (N : ℕ) (hN : √|(D : ℝ)| ≤ N) :
    let s : ℝ := √|(D : ℝ)|
    let t : ℝ := Real.log N
    let m : ℝ → ℝ := fun x ↦
      (∑ p ∈ Finset.range (⌊x⌋₊ + 1) with p.Prime, Real.log p / p) - Real.log x
    let A : ℝ := 3 * (1 + (13 * t + 2) / (2 * Real.exp t)) ^ 2 *
      (Real.log 4 + 4 / 13 + (Real.log 4 + 5 * t) / (2 * Real.exp t))
    let B : ℝ := (1 + 3 / Real.exp t) * (1 / 13 + (2 * Real.log s + 4 * Real.log 2) / (26 * t))
    ∑ p ∈ Finset.range (N + 1) with
        p.Prime ∧ ((p = 2 ∧ (D % 8 = 3 ∨ D % 8 = 5)) ∨ (p ≠ 2 ∧ jacobiSym D p = -1)),
      Real.log p / p ≤
      1 / 2 * t + 1 / 4 * Real.log |(D : ℝ)| + Real.log t +
        (Real.log 13 + A + B + m (13 * t / 2)) := by
  sorry

/-- **Theorem 5.1 (`thm:landau`).** There is an absolute constant `C` such that for every
fundamental discriminant `D ≠ 1` and every natural number `N ≥ √|D|`,
```
∑_{p ≤ N, (D/p) = -1} log p / p ≤ (1/2) log N + (1/4) log |D| + log log N + C.
```
The constant is effective; this form follows from `inert_prime_sum_le_explicit`. -/
theorem inert_prime_sum_le :
    ∃ C : ℝ, ∀ D : ℤ, Int.IsFundamentalDiscr D → D ≠ 1 → ∀ N : ℕ, √|(D : ℝ)| ≤ N →
      ∑ p ∈ Finset.range (N + 1) with
          p.Prime ∧ ((p = 2 ∧ (D % 8 = 3 ∨ D % 8 = 5)) ∨ (p ≠ 2 ∧ jacobiSym D p = -1)),
        Real.log p / p ≤
        1 / 2 * Real.log N + 1 / 4 * Real.log |(D : ℝ)| + Real.log (Real.log N) + C := by
  sorry

/-- **The Heegner–Stark theorem (Theorem `stark`).** Let `-d` be a negative fundamental
discriminant. Then the imaginary quadratic field of discriminant `-d` has class number one if and
only if `d` is one of `3, 4, 7, 8, 11, 19, 43, 67, 163`.

"The quadratic field of discriminant `-d` has class number one" is expressed as: there is a
number field `K` of degree `2` over `ℚ` with `NumberField.discr K = -d` and class number `1`.
Since a quadratic field is determined up to isomorphism by its discriminant, this is the usual
statement; that uniqueness is standard but is neither stated nor used here. In particular the
reverse direction exhibits, for each of the nine values, an explicit field of discriminant `-d`
with class number one. -/
theorem heegner_stark (d : ℕ) (hd : Int.IsFundamentalDiscr (-(d : ℤ))) :
    (∃ (K : Type) (_ : Field K) (_ : NumberField K),
        Module.finrank ℚ K = 2 ∧ NumberField.discr K = -(d : ℤ) ∧
          NumberField.classNumber K = 1) ↔
      d ∈ ({3, 4, 7, 8, 11, 19, 43, 67, 163} : Finset ℕ) := by
  sorry

end HeegnerStarkChallenge
