/-
# The even branch as a norm statement

`EvenBranch` (the `d ≤ 8` half of `genus_theory`) is reduced to the even-case analogue of `NormRealization`:

`NormTwoRealization : class number one + even d ⟹ ∃ α : 𝓞K, |N α| = 2`

Proof: m5's identity `4 * N α = t² + d·m²` (pinned snapshot) turns `|N α| = 2` into
`t² + d m² = ±8`; the sign `-` is impossible, and for `+` we get `m ≠ 0` (else `t² = 8`)
hence `d ≤ d m² ≤ 8`.  No case analysis on `d` is needed.
-/
module

public import Mathlib
public import LandauSiegel.Theorem5_2
public import LandauSiegel.Theorem8_2.Basic
public import LandauSiegel.Theorem8_2.RamifiedNorm

@[expose] public section

namespace LandauSiegel
namespace Theorem8_2

open NumberField

/-- The even half of genus theory. -/
def EvenBranch : Prop :=
  ∀ (d : ℕ), IsFundamentalDiscriminant (-(d : ℤ)) → HasClassNumberOne d → ¬ Odd d → d ≤ 8

/-- The elementary parity split used in the assembled proof. -/
theorem even_or_odd_nat (d : ℕ) : Even d ∨ Odd d := by
  rcases Nat.even_or_odd d with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- The even-case norm input: a class-number-one quadratic field of even discriminant
`-d` has an element of norm `±2` in its ring of integers. -/
def NormTwoRealization : Prop :=
  ∀ (d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
    NumberField.discr K = -(d : ℤ) → NumberField.classNumber K = 1 → ¬ Odd d →
      ∃ α : NumberField.RingOfIntegers K, (Algebra.norm ℤ α).natAbs = 2

/-- **`NormTwoRealization` gives the even branch of `genus_theory`.** -/
theorem evenBranch_of_norm_two (h : NormTwoRealization) : EvenBranch := by
  intro d hD hc hne
  obtain ⟨K, hKfield, hKnum, hrank, hdisc, hclass⟩ := hc
  obtain ⟨α, hα⟩ := h d (K := K) hrank hdisc hclass hne
  have hsign : Algebra.norm ℤ α = 2 ∨ Algebra.norm ℤ α = -2 := by
    have h1 := Int.natAbs_eq_iff.mp hα
    omega
  obtain ⟨t, m, htm⟩ := LandauSiegel.RamifiedNorm.exists_four_norm_eq (K := K) hrank hdisc α
  rcases hsign with hs | hs
  · -- `t² + d·m² = 8`
    rw [hs] at htm
    have hm0 : m ≠ 0 := by
      rintro rfl
      have h8 : t ^ 2 = 8 := by linarith
      have hn : t.natAbs ^ 2 = 8 := by
        have := congrArg Int.natAbs h8
        simpa [Int.natAbs_pow] using this
      have hb : t.natAbs ≤ 3 := by nlinarith [hn]
      interval_cases t.natAbs <;> norm_num at hn
    have hdnn : (0 : ℤ) ≤ (d : ℤ) := by positivity
    have hm2 : (1 : ℤ) ≤ (m : ℤ) ^ 2 := by
      have habs : (1 : ℤ) ≤ |m| := Int.one_le_abs hm0
      nlinarith [habs, sq_abs m]
    nlinarith [mul_nonneg hdnn (sq_nonneg (m : ℤ))]
  · -- `t² + d·m² = -8` is impossible
    rw [hs] at htm
    have hdnn : (0 : ℤ) ≤ (d : ℤ) := by positivity
    nlinarith [sq_nonneg t, mul_nonneg hdnn (sq_nonneg (m : ℤ))]


end Theorem8_2
end LandauSiegel
