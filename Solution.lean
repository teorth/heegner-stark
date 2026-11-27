module

public import LandauSiegel.Theorem5_2
public import LandauSiegel.Classify.Full

@[expose] public section

/-!
# Proofs of the statements in `Challenge.lean`

Each theorem below restates its counterpart in `Challenge.lean` verbatim and derives it from the
library `LandauSiegel`. The library phrases these results with a few local definitions
(`IsFundamentalDiscriminant`, `kroneckerPrime`, `inertSum`, `mainBound`, `HasClassNumberOne`,
`goodSet`); the lemmas in this file translate them into the definition-free statements of the
Challenge.

* `LandauSiegel.IsFundamentalDiscriminant D` is the paper's squarefree description of a
  fundamental discriminant, which excludes `D = 1`; `isFundamentalDiscriminant_of` derives it from
  Mathlib's `Int.IsFundamentalDiscr D` together with `D ≠ 1`.
* `LandauSiegel.kroneckerPrime D p` is the Kronecker symbol `(D/p)` at a prime `p`;
  `kroneckerPrime_eq_neg_one_iff` unfolds the condition `(D/p) = -1`.
-/

open Finset

namespace HeegnerStarkChallenge

/-- Mathlib's notion of fundamental discriminant, with `D ≠ 1`, implies the library's. -/
theorem isFundamentalDiscriminant_of {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hD1 : D ≠ 1) :
    LandauSiegel.IsFundamentalDiscriminant D := by
  refine ⟨hD.ne_zero, hD1, ?_⟩
  rcases Int.isFundamentalDiscr_iff_squarefree.mp hD with h | ⟨h4, hsq, hm⟩
  · exact Or.inl h
  · exact Or.inr ⟨D / 4, by omega, hm, hsq⟩

/-- The library's Kronecker symbol at a prime takes the value `-1` exactly under the
condition written out in `Challenge.lean`. -/
theorem kroneckerPrime_eq_neg_one_iff (D : ℤ) (p : ℕ) :
    LandauSiegel.kroneckerPrime D p = -1 ↔
      (p = 2 ∧ (D % 8 = 3 ∨ D % 8 = 5)) ∨ (p ≠ 2 ∧ jacobiSym D p = -1) := by
  unfold LandauSiegel.kroneckerPrime
  by_cases hp : p = 2
  · subst hp
    simp only [ite_true, true_and, ne_eq, not_true_eq_false, false_and, or_false]
    rcases Int.emod_two_eq_zero_or_one D with h | h
    · have he : Even D := Int.even_iff.mpr h
      simp only [he, ite_true]
      omega
    · have he : ¬ Even D := Int.not_even_iff.mpr h
      simp only [he, ite_false]
      split_ifs <;> simp <;> omega
  · simp [hp]

/-- The library's inert-prime sum, written as in `Challenge.lean`. -/
theorem inertSum_eq (D : ℤ) (N : ℕ) :
    LandauSiegel.inertSum D N =
      ∑ p ∈ Finset.range (N + 1) with
          p.Prime ∧ ((p = 2 ∧ (D % 8 = 3 ∨ D % 8 = 5)) ∨ (p ≠ 2 ∧ jacobiSym D p = -1)),
        Real.log p / p := by
  rw [LandauSiegel.inertSum, LandauSiegel.primeSum, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hk := kroneckerPrime_eq_neg_one_iff D p
  by_cases hp : p.Prime
  · by_cases hkp : LandauSiegel.kroneckerPrime D p = -1
    · have hQ := hk.mp hkp
      simp only [hp, hkp, hQ, and_self, ite_true]
    · have hQ : ¬ ((p = 2 ∧ (D % 8 = 3 ∨ D % 8 = 5)) ∨ (p ≠ 2 ∧ jacobiSym D p = -1)) :=
        fun h ↦ hkp (hk.mpr h)
      simp only [hp, hkp, hQ, and_false, ite_true, ite_false]
  · simp only [hp, false_and, ite_false]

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
  intro s t m A B
  have h := LandauSiegel.Theorem5_2.theorem_5_2 (isFundamentalDiscriminant_of hD hD1) hN
  rw [inertSum_eq] at h
  exact h

theorem inert_prime_sum_le :
    ∃ C : ℝ, ∀ D : ℤ, Int.IsFundamentalDiscr D → D ≠ 1 → ∀ N : ℕ, √|(D : ℝ)| ≤ N →
      ∑ p ∈ Finset.range (N + 1) with
          p.Prime ∧ ((p = 2 ∧ (D % 8 = 3 ∨ D % 8 = 5)) ∨ (p ≠ 2 ∧ jacobiSym D p = -1)),
        Real.log p / p ≤
        1 / 2 * Real.log N + 1 / 4 * Real.log |(D : ℝ)| + Real.log (Real.log N) + C := by
  obtain ⟨C, -, hC⟩ := LandauSiegel.Theorem5_2.theorem_5_1
  refine ⟨C, fun D hD hD1 N hN ↦ ?_⟩
  rw [← inertSum_eq]
  exact hC D N (isFundamentalDiscriminant_of hD hD1) hN

theorem heegner_stark (d : ℕ) (hd : Int.IsFundamentalDiscr (-(d : ℤ))) :
    (∃ (K : Type) (_ : Field K) (_ : NumberField K),
        Module.finrank ℚ K = 2 ∧ NumberField.discr K = -(d : ℤ) ∧
          NumberField.classNumber K = 1) ↔
      d ∈ ({3, 4, 7, 8, 11, 19, 43, 67, 163} : Finset ℕ) :=
  LandauSiegel.Theorem8_2.classification_unconditional
    (isFundamentalDiscriminant_of hd (by omega))

end HeegnerStarkChallenge
