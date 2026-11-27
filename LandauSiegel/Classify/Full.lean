/-
# The classification of negative fundamental discriminants of class number one

This file assembles the classification from

* `LandauSiegel.Sieve.tenth_le_163` and `Theorem8_2.genus_theory` ,
* the necessary direction (`GoalA`: `mem_goodSet_of_hasClassNumberOne`,
  `NineWitnesses`, `classification`),
* the explicit fields `QF d` (`QField`, `OddOrder.discr_odd`) and the witnesses for
  `d = 3,4,7,8` (`Final`),
* the inertness criterion (`QuadInert.classNumber_eq_one_*`: every degree-two
  field of discriminant `-d` has class number one, for each of the nine `d`),

into `NineWitnesses` and the classification theorem.
-/
module

public import LandauSiegel.Classify.GoalA
public import LandauSiegel.Classify.Final
public import LandauSiegel.Classify.QuadInert
public import LandauSiegel.Classify.Witness
public import LandauSiegel.Classify.QField
public import LandauSiegel.Classify.OddOrder

@[expose] public section

set_option maxHeartbeats 4000000

namespace LandauSiegel
namespace Theorem8_2

open QuadWitness Polynomial Module
open scoped NumberField

/- Irreducibility of `X² + d` for the five large Heegner values, as global instances so that
the statements below can mention `QF d` directly. -/
instance : Fact (Irreducible (qpoly 11)) := ⟨qpoly_irreducible 11 (by norm_num)⟩
instance : Fact (Irreducible (qpoly 19)) := ⟨qpoly_irreducible 19 (by norm_num)⟩
instance : Fact (Irreducible (qpoly 43)) := ⟨qpoly_irreducible 43 (by norm_num)⟩
instance : Fact (Irreducible (qpoly 67)) := ⟨qpoly_irreducible 67 (by norm_num)⟩
instance : Fact (Irreducible (qpoly 163)) := ⟨qpoly_irreducible 163 (by norm_num)⟩

theorem discr_QF_11 : NumberField.discr (QF 11) = -(11 : ℤ) := by
  have h := discr_odd (d := 11) (by norm_num) (by norm_num)
    (Int.squarefree_natCast.mpr (by norm_num : Nat.Prime 11).squarefree)
  simpa using h

theorem discr_QF_19 : NumberField.discr (QF 19) = -(19 : ℤ) := by
  have h := discr_odd (d := 19) (by norm_num) (by norm_num)
    (Int.squarefree_natCast.mpr (by norm_num : Nat.Prime 19).squarefree)
  simpa using h

theorem discr_QF_43 : NumberField.discr (QF 43) = -(43 : ℤ) := by
  have h := discr_odd (d := 43) (by norm_num) (by norm_num)
    (Int.squarefree_natCast.mpr (by norm_num : Nat.Prime 43).squarefree)
  simpa using h

theorem discr_QF_67 : NumberField.discr (QF 67) = -(67 : ℤ) := by
  have h := discr_odd (d := 67) (by norm_num) (by norm_num)
    (Int.squarefree_natCast.mpr (by norm_num : Nat.Prime 67).squarefree)
  simpa using h

theorem discr_QF_163 : NumberField.discr (QF 163) = -(163 : ℤ) := by
  have h := discr_odd (d := 163) (by norm_num) (by norm_num)
    (Int.squarefree_natCast.mpr (by norm_num : Nat.Prime 163).squarefree)
  simpa using h

theorem hc_eleven : HasClassNumberOne 11 := by
  haveI : Fact (Irreducible (qpoly 11)) := ⟨qpoly_irreducible 11 (by norm_num)⟩
  have hdisc : NumberField.discr (QF 11) = -(11 : ℤ) := by
    have h := discr_odd (d := 11) (by norm_num) (by norm_num)
      (Int.squarefree_natCast.mpr (by norm_num : Nat.Prime 11).squarefree)
    simpa using h
  exact ⟨QF 11, inferInstance, inferInstance, finrank_QF, hdisc,
    Inert.classNumber_eq_one_11 finrank_QF hdisc⟩

theorem hc_nineteen : HasClassNumberOne 19 := by
  haveI : Fact (Irreducible (qpoly 19)) := ⟨qpoly_irreducible 19 (by norm_num)⟩
  have hdisc : NumberField.discr (QF 19) = -(19 : ℤ) := by
    have h := discr_odd (d := 19) (by norm_num) (by norm_num)
      (Int.squarefree_natCast.mpr (by norm_num : Nat.Prime 19).squarefree)
    simpa using h
  exact ⟨QF 19, inferInstance, inferInstance, finrank_QF, hdisc,
    Inert.classNumber_eq_one_19 finrank_QF hdisc⟩

theorem hc_forty_three : HasClassNumberOne 43 := by
  haveI : Fact (Irreducible (qpoly 43)) := ⟨qpoly_irreducible 43 (by norm_num)⟩
  have hdisc : NumberField.discr (QF 43) = -(43 : ℤ) := by
    have h := discr_odd (d := 43) (by norm_num) (by norm_num)
      (Int.squarefree_natCast.mpr (by norm_num : Nat.Prime 43).squarefree)
    simpa using h
  exact ⟨QF 43, inferInstance, inferInstance, finrank_QF, hdisc,
    Inert.classNumber_eq_one_43 finrank_QF hdisc⟩

theorem hc_sixty_seven : HasClassNumberOne 67 := by
  haveI : Fact (Irreducible (qpoly 67)) := ⟨qpoly_irreducible 67 (by norm_num)⟩
  have hdisc : NumberField.discr (QF 67) = -(67 : ℤ) := by
    have h := discr_odd (d := 67) (by norm_num) (by norm_num)
      (Int.squarefree_natCast.mpr (by norm_num : Nat.Prime 67).squarefree)
    simpa using h
  exact ⟨QF 67, inferInstance, inferInstance, finrank_QF, hdisc,
    Inert.classNumber_eq_one_67 finrank_QF hdisc⟩

theorem hc_hundred_sixty_three : HasClassNumberOne 163 := by
  haveI : Fact (Irreducible (qpoly 163)) := ⟨qpoly_irreducible 163 (by norm_num)⟩
  have hdisc : NumberField.discr (QF 163) = -(163 : ℤ) := by
    have h := discr_odd (d := 163) (by norm_num) (by norm_num)
      (Int.squarefree_natCast.mpr (by norm_num : Nat.Prime 163).squarefree)
    simpa using h
  exact ⟨QF 163, inferInstance, inferInstance, finrank_QF, hdisc,
    Inert.classNumber_eq_one_163 finrank_QF hdisc⟩

/-- **The nine witnesses**: `HasClassNumberOne d` for every `d` in the Heegner set, each
with an actual number field of degree two, discriminant `-d` and class number one. -/
theorem nineWitnesses : NineWitnesses :=
  ⟨QuadWitness.hasClassNumberOne_three, QuadWitness.hasClassNumberOne_four,
    QuadWitness.hasClassNumberOne_seven, QuadWitness.hasClassNumberOne_eight,
    hc_eleven, hc_nineteen, hc_forty_three, hc_sixty_seven, hc_hundred_sixty_three⟩

/-- **The classification of negative fundamental discriminants of class number one**:
for `-d` a fundamental discriminant, class number one holds exactly for
`d ∈ {3,4,7,8,11,19,43,67,163}`. -/
theorem classification_unconditional {d : ℕ}
    (hD : IsFundamentalDiscriminant (-(d : ℤ))) :
    HasClassNumberOne d ↔ d ∈ goodSet :=
  classification nineWitnesses hD

/-- The hypotheses-on-both-sides form (no `hD` needed in the reverse direction). -/
theorem classification_iff_unconditional (d : ℕ) :
    (HasClassNumberOne d ∧ IsFundamentalDiscriminant (-(d : ℤ))) ↔ d ∈ goodSet :=
  classification_iff nineWitnesses d

/-- Exact image form: the negative fundamental discriminants of class number one are
exactly the nine Heegner values. -/
theorem classNumberOne_image_unconditional :
    {d : ℕ | HasClassNumberOne d ∧ IsFundamentalDiscriminant (-(d : ℤ))} =
      {d : ℕ | d ∈ goodSet} :=
  classNumberOne_image nineWitnesses

/-- The explicit field for each of the five large odd discriminants: `K = ℚ[x]/(x²+d)`. -/
theorem witness_fields :
    (Module.finrank ℚ (QF 11) = 2 ∧ NumberField.discr (QF 11) = -(11 : ℤ) ∧
      NumberField.classNumber (QF 11) = 1) ∧
    (Module.finrank ℚ (QF 19) = 2 ∧ NumberField.discr (QF 19) = -(19 : ℤ) ∧
      NumberField.classNumber (QF 19) = 1) ∧
    (Module.finrank ℚ (QF 43) = 2 ∧ NumberField.discr (QF 43) = -(43 : ℤ) ∧
      NumberField.classNumber (QF 43) = 1) ∧
    (Module.finrank ℚ (QF 67) = 2 ∧ NumberField.discr (QF 67) = -(67 : ℤ) ∧
      NumberField.classNumber (QF 67) = 1) ∧
    (Module.finrank ℚ (QF 163) = 2 ∧ NumberField.discr (QF 163) = -(163 : ℤ) ∧
      NumberField.classNumber (QF 163) = 1) :=
  ⟨⟨finrank_QF, discr_QF_11, Inert.classNumber_eq_one_11 finrank_QF discr_QF_11⟩,
   ⟨finrank_QF, discr_QF_19, Inert.classNumber_eq_one_19 finrank_QF discr_QF_19⟩,
   ⟨finrank_QF, discr_QF_43, Inert.classNumber_eq_one_43 finrank_QF discr_QF_43⟩,
   ⟨finrank_QF, discr_QF_67, Inert.classNumber_eq_one_67 finrank_QF discr_QF_67⟩,
   ⟨finrank_QF, discr_QF_163, Inert.classNumber_eq_one_163 finrank_QF discr_QF_163⟩⟩


end Theorem8_2
end LandauSiegel
