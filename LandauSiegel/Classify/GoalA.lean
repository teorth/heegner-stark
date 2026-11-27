module

public import LandauSiegel.TenthImproved
public import LandauSiegel.Theorem8_2.OrderIso

@[expose] public section

set_option maxRecDepth 100000

namespace LandauSiegel
namespace Theorem8_2

open NumberField

/-! ## Step 1: class number one rules out split primes below `d/4`

`SplitPrime.split_gt_fourth_of_rep` (already proved in the repository) says that a
prime `p` with `(-d/p) = 1` is represented by the principal form, hence satisfies
`d < 4p`.  The principal-form representation comes from `IsPrincipalIdealRing (R d)`,
which `SplitPrime.isPrincipalIdealRing_R` obtains from class number one. -/

theorem split_gt_quarter_of_hc {d : ℕ} (hc : HasClassNumberOne d) (hmod : d % 4 = 3)
    (hd4 : 4 ≤ d) (hsqZ : Squarefree (d : ℤ)) {p : ℕ} (hp : p.Prime)
    (hk : kroneckerPrime (-(d : ℤ)) p = 1) : (d : ℝ) < 4 * (p : ℝ) := by
  obtain ⟨K, hF, hNF, hfin, hdisc, hclass⟩ := hc
  letI : Field K := hF
  letI : NumberField K := hNF
  exact SplitPrime.split_gt_fourth_of_rep hmod hd4
    (SplitPrime.splitRep_of_pid hmod hd4
      (SplitPrime.isPrincipalIdealRing_R hmod (by omega) hsqZ hfin hdisc hclass)) hp hk

/-- Contrapositive form: a split prime `p` with `4p < d` contradicts class number one. -/
theorem not_hc_of_split_small {d : ℕ} (hc : HasClassNumberOne d) (hmod : d % 4 = 3)
    (hd4 : 4 ≤ d) (hsqZ : Squarefree (d : ℤ)) {p : ℕ} (hp : p.Prime)
    (hk : kroneckerPrime (-(d : ℤ)) p = 1) (hsmall : 4 * p < d) : False := by
  have h := split_gt_quarter_of_hc hc hmod hd4 hsqZ hp hk
  have h' : ((4 * p : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast hsmall
  push_cast at h'
  linarith

/-! ## Step 2: the thirteen bad primes `≤ 163` -/

/-- The primes `≡ 3 (mod 4)` below `164` that are not in the Heegner list. -/
def badSet : Finset ℕ := {23, 31, 47, 59, 71, 79, 83, 103, 107, 127, 131, 139, 151}

/-- The nine candidates. -/
def goodSet : Finset ℕ := {3, 4, 7, 8, 11, 19, 43, 67, 163}

theorem bad_prime_excluded {d : ℕ} (hc : HasClassNumberOne d) (hmod : d % 4 = 3)
    (hsqZ : Squarefree (d : ℤ)) (hd : d ∈ badSet) : False := by
  have hd4 : 4 ≤ d := by
    simp only [badSet, Finset.mem_insert, Finset.mem_singleton] at hd
    omega
  simp only [badSet, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_hc_of_split_small hc (by norm_num) (by norm_num) hsqZ (p := 3)
      (by norm_num) (by norm_num [kroneckerPrime]) (by norm_num)
  · exact not_hc_of_split_small hc (by norm_num) (by norm_num) hsqZ (p := 2)
      (by norm_num) (by norm_num [kroneckerPrime]) (by norm_num)
  · exact not_hc_of_split_small hc (by norm_num) (by norm_num) hsqZ (p := 2)
      (by norm_num) (by norm_num [kroneckerPrime]) (by norm_num)
  · exact not_hc_of_split_small hc (by norm_num) (by norm_num) hsqZ (p := 3)
      (by norm_num) (by norm_num [kroneckerPrime]) (by norm_num)
  · exact not_hc_of_split_small hc (by norm_num) (by norm_num) hsqZ (p := 2)
      (by norm_num) (by norm_num [kroneckerPrime]) (by norm_num)
  · exact not_hc_of_split_small hc (by norm_num) (by norm_num) hsqZ (p := 2)
      (by norm_num) (by norm_num [kroneckerPrime]) (by norm_num)
  · exact not_hc_of_split_small hc (by norm_num) (by norm_num) hsqZ (p := 3)
      (by norm_num) (by norm_num [kroneckerPrime]) (by norm_num)
  · exact not_hc_of_split_small hc (by norm_num) (by norm_num) hsqZ (p := 2)
      (by norm_num) (by norm_num [kroneckerPrime]) (by norm_num)
  · exact not_hc_of_split_small hc (by norm_num) (by norm_num) hsqZ (p := 3)
      (by norm_num) (by norm_num [kroneckerPrime]) (by norm_num)
  · exact not_hc_of_split_small hc (by norm_num) (by norm_num) hsqZ (p := 2)
      (by norm_num) (by norm_num [kroneckerPrime]) (by norm_num)
  · exact not_hc_of_split_small hc (by norm_num) (by norm_num) hsqZ (p := 3)
      (by norm_num) (by norm_num [kroneckerPrime]) (by norm_num)
  · exact not_hc_of_split_small hc (by norm_num) (by norm_num) hsqZ (p := 5)
      (by norm_num) (by norm_num [kroneckerPrime]) (by norm_num)
  · exact not_hc_of_split_small hc (by norm_num) (by norm_num) hsqZ (p := 2)
      (by norm_num) (by norm_num [kroneckerPrime]) (by norm_num)

/-! ## Step 3: the candidate list is exhaustive below `164` -/

lemma cover_aux : ∀ d : Fin 164, Nat.Prime d.val → d.val % 4 = 3 →
    d.val ∈ goodSet ∨ d.val ∈ badSet := by
  decide

lemma cover_candidates (d : ℕ) (hd163 : d ≤ 163) (hdp : Nat.Prime d) (hmod : d % 4 = 3) :
    d ∈ goodSet ∨ d ∈ badSet :=
  cover_aux ⟨d, by omega⟩ hdp hmod

/-! ## Step 4: fundamental-discriminant arithmetic -/

/-- `-2` is not a fundamental discriminant. -/
theorem not_fund_two : ¬ IsFundamentalDiscriminant (-(2 : ℤ)) := by
  intro hD
  obtain ⟨-, -, hcase⟩ := hD
  rcases hcase with ⟨h1, -⟩ | ⟨m, hm, -, -⟩
  · norm_num at h1
  · omega

/-- For `d` an odd prime, `-d` fundamental forces `d ≡ 3 (mod 4)`. -/
theorem mod_four_of_fund_prime {d : ℕ} (hdp : d.Prime) (hne2 : d ≠ 2)
    (hD : IsFundamentalDiscriminant (-(d : ℤ))) : d % 4 = 3 := by
  obtain ⟨-, -, hcase⟩ := hD
  rcases hcase with ⟨h1, -⟩ | ⟨m, hm, -, -⟩
  · omega
  · exfalso
    have h4 : (4 : ℤ) ∣ (d : ℤ) := ⟨-m, by linarith⟩
    have h4n : 4 ∣ d := by exact_mod_cast h4
    have h2 : 2 ∣ d := dvd_trans (by norm_num : (2 : ℕ) ∣ 4) h4n
    have h2d : d = 2 := (hdp.dvd_iff_eq (by norm_num)).mp h2
    exact hne2 h2d

/-- `Squarefree d` from `-d` fundamental and `d ≡ 3 (mod 4)`. -/
theorem squarefree_of_fund {d : ℕ} (hD : IsFundamentalDiscriminant (-(d : ℤ)))
    (hmod : d % 4 = 3) : Squarefree d := by
  obtain ⟨-, -, hcase⟩ := hD
  rcases hcase with ⟨-, hsq⟩ | ⟨m, hm, -, -⟩
  · have h := Int.squarefree_natAbs.mpr hsq
    rwa [Int.natAbs_neg, Int.natAbs_natCast] at h
  · exfalso
    have h4 : (4 : ℤ) ∣ (d : ℤ) := ⟨-m, by linarith⟩
    have h4n : 4 ∣ d := by exact_mod_cast h4
    omega

/-- The small-d end of Goal (A): `d ≤ 8` with `-d` fundamental gives `d ∈ {3,4,7,8}`. -/
theorem fund_le_eight {d : ℕ} (h8 : d ≤ 8) (hD : IsFundamentalDiscriminant (-(d : ℤ))) :
    d ∈ goodSet := by
  obtain ⟨h0, -, hcase⟩ := hD
  rcases hcase with ⟨h1, -⟩ | ⟨m, hm, -, -⟩
  · have hmod : d % 4 = 3 := by omega
    simp only [goodSet, Finset.mem_insert, Finset.mem_singleton]
    omega
  · have h4 : (4 : ℤ) ∣ (d : ℤ) := ⟨-m, by linarith⟩
    have h4n : 4 ∣ d := by exact_mod_cast h4
    have hne : d ≠ 0 := by
      rintro rfl
      exact h0 (by norm_num)
    simp only [goodSet, Finset.mem_insert, Finset.mem_singleton]
    omega

/-! ## Goal (A): membership -/

/-- **Goal (A)**: if `-d` is a negative fundamental discriminant with class number
one, then `d` is one of `3, 4, 7, 8, 11, 19, 43, 67, 163`. -/
theorem mem_goodSet_of_hasClassNumberOne (d : ℕ) (hc : HasClassNumberOne d)
    (hD : IsFundamentalDiscriminant (-(d : ℤ))) : d ∈ goodSet := by
  have hd163 : d ≤ 163 := tenth_le_163 d hc hD
  rcases genus_theory hD hc with hdp | h8
  · have hne2 : d ≠ 2 := by intro h; subst h; exact not_fund_two hD
    have hmod : d % 4 = 3 := mod_four_of_fund_prime hdp hne2 hD
    have hsqNat : Squarefree d := squarefree_of_fund hD hmod
    have hsqZ : Squarefree (d : ℤ) := by
      rw [← Int.squarefree_natAbs]
      simpa using hsqNat
    rcases cover_candidates d hd163 hdp hmod with h | h
    · exact h
    · exact absurd (bad_prime_excluded hc hmod hsqZ h) (not_false)
  · exact fund_le_eight h8 hD


/-! ## Convention facts for the nine values

`-d` is a fundamental discriminant exactly for the nine listed values of `d ≤ 163`
that occur; in particular `d = 47` is fundamental but is *not* Heegner, so it must be
excluded by Goal (A), which it is. -/

/-- For an odd prime `d ≡ 3 (mod 4)`, `-d` is a fundamental discriminant. -/
theorem fund_of_prime_mod_four {d : ℕ} (hdp : Nat.Prime d) (hmod : d % 4 = 3) :
    IsFundamentalDiscriminant (-(d : ℤ)) := by
  refine ⟨by omega, by omega, Or.inl ⟨by omega, ?_⟩⟩
  have hpr : Prime (-(d : ℤ)) := Int.prime_iff_natAbs_prime.mpr (by simpa using hdp)
  exact hpr.squarefree

/-- `-4` is a fundamental discriminant. -/
theorem fund_four : IsFundamentalDiscriminant (-(4 : ℤ)) := by
  refine ⟨by norm_num, by norm_num, Or.inr ⟨-1, by norm_num, ?_, ?_⟩⟩
  · norm_num
  · exact (isUnit_one.neg).squarefree

/-- `-8` is a fundamental discriminant. -/
theorem fund_eight : IsFundamentalDiscriminant (-(8 : ℤ)) := by
  refine ⟨by norm_num, by norm_num, Or.inr ⟨-2, by norm_num, ?_, ?_⟩⟩
  · norm_num
  · have hpr : Prime (-(2 : ℤ)) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
    exact hpr.squarefree

/-- For each of the nine Heegner discriminants, `-d` is a fundamental discriminant. -/
theorem fund_of_mem_goodSet {d : ℕ} (h : d ∈ goodSet) :
    IsFundamentalDiscriminant (-(d : ℤ)) := by
  simp only [goodSet, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fund_of_prime_mod_four (by norm_num) (by norm_num)
  · exact fund_four
  · exact fund_of_prime_mod_four (by norm_num) (by norm_num)
  · exact fund_eight
  · exact fund_of_prime_mod_four (by norm_num) (by norm_num)
  · exact fund_of_prime_mod_four (by norm_num) (by norm_num)
  · exact fund_of_prime_mod_four (by norm_num) (by norm_num)
  · exact fund_of_prime_mod_four (by norm_num) (by norm_num)
  · exact fund_of_prime_mod_four (by norm_num) (by norm_num)

/-- `-47` *is* a fundamental discriminant, so the exclusion of `d = 47` in Goal (A)
is not for free: it is one of the thirteen certificates. -/
theorem fund_neg_fortyseven : IsFundamentalDiscriminant (-(47 : ℤ)) :=
  fund_of_prime_mod_four (by norm_num) (by norm_num)

/-- `47` is excluded: it is fundamental but not Heegner. -/
theorem not_hc_fortyseven (hc : HasClassNumberOne 47) : False := by
  have hD : IsFundamentalDiscriminant (-(47 : ℤ)) := fund_neg_fortyseven
  have h := mem_goodSet_of_hasClassNumberOne 47 hc hD
  simpa [goodSet] using h

/-! ## Assembly

The whole classification, with the nine positive witnesses as the single input.
Each of the nine is exactly `HasClassNumberOne d` in the sense of `HasClassNumberOne`, i.e. the
existence of a number field of degree two, discriminant `-d` and class number one. -/

/-- The nine positive instances of the converse direction. -/
def NineWitnesses : Prop :=
  HasClassNumberOne 3 ∧ HasClassNumberOne 4 ∧ HasClassNumberOne 7 ∧ HasClassNumberOne 8 ∧
    HasClassNumberOne 11 ∧ HasClassNumberOne 19 ∧ HasClassNumberOne 43 ∧
      HasClassNumberOne 67 ∧ HasClassNumberOne 163

/-- Componentwise access to `NineWitnesses`. -/
theorem nine_of_mem {d : ℕ} (h : NineWitnesses) (hd : d ∈ goodSet) : HasClassNumberOne d := by
  obtain ⟨h3, h4, h7, h8, h11, h19, h43, h67, h163⟩ := h
  simp only [goodSet, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h3
  · exact h4
  · exact h7
  · exact h8
  · exact h11
  · exact h19
  · exact h43
  · exact h67
  · exact h163

/-- **The classification of negative fundamental discriminants of class number
one** (modulo the nine positive witnesses): for `-d` a fundamental discriminant,
class number one holds exactly for the nine Heegner values. -/
theorem classification (h : NineWitnesses) {d : ℕ}
    (hD : IsFundamentalDiscriminant (-(d : ℤ))) :
    HasClassNumberOne d ↔ d ∈ goodSet :=
  ⟨fun hc => mem_goodSet_of_hasClassNumberOne d hc hD, fun hd => nine_of_mem h hd⟩

/-- The same statement with the hypotheses on both sides, without needing `hD` for
the reverse direction. -/
theorem classification_iff (h : NineWitnesses) (d : ℕ) :
    (HasClassNumberOne d ∧ IsFundamentalDiscriminant (-(d : ℤ))) ↔ d ∈ goodSet := by
  constructor
  · rintro ⟨hc, hD⟩
    exact mem_goodSet_of_hasClassNumberOne d hc hD
  · intro hd
    exact ⟨nine_of_mem h hd, fund_of_mem_goodSet hd⟩

/-- The exact-image form: a negative fundamental discriminant of class number one
lies in the nine-element set, and this is the sharp list. -/
theorem classNumberOne_image (h : NineWitnesses) :
    {d : ℕ | HasClassNumberOne d ∧ IsFundamentalDiscriminant (-(d : ℤ))} =
      {d : ℕ | d ∈ goodSet} := by
  ext d
  simp only [Set.mem_setOf_eq]
  exact classification_iff h d


end Theorem8_2
end LandauSiegel
