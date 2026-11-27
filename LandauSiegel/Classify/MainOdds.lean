module

public import LandauSiegel.Theorem8_2.Basic
public import LandauSiegel.Classify.OddOrder
public import LandauSiegel.Classify.ClassNumber

@[expose] public section

set_option maxHeartbeats 1000000

/-!
# Witnesses: `d = 3` and `d = 7` have class number one
-/

namespace QuadWitness

open Polynomial Module
open scoped NumberField

theorem hasClassNumberOne_three : LandauSiegel.Theorem8_2.HasClassNumberOne 3 := by
  haveI : Fact (Irreducible (qpoly 3)) := ⟨qpoly_irreducible 3 (by norm_num)⟩
  have hdisc : NumberField.discr (QF 3) = -(3 : ℤ) := by
    have h := discr_odd (d := 3) (by norm_num) (by norm_num)
      (Int.squarefree_natCast.mpr Nat.prime_three.squarefree)
    simpa using h
  refine ⟨QF 3, inferInstance, inferInstance, finrank_QF, hdisc, ?_⟩
  exact classNumber_eq_one (K := QF 3) finrank_QF (by rw [hdisc]; norm_num)
    (by rw [hdisc]; norm_num)

theorem hasClassNumberOne_seven : LandauSiegel.Theorem8_2.HasClassNumberOne 7 := by
  haveI : Fact (Irreducible (qpoly 7)) := ⟨qpoly_irreducible 7 (by norm_num)⟩
  have hdisc : NumberField.discr (QF 7) = -(7 : ℤ) := by
    have h := discr_odd (d := 7) (by norm_num) (by norm_num)
      (Int.squarefree_natCast.mpr (by norm_num : Nat.Prime 7).squarefree)
    simpa using h
  refine ⟨QF 7, inferInstance, inferInstance, finrank_QF, hdisc, ?_⟩
  exact classNumber_eq_one (K := QF 7) finrank_QF (by rw [hdisc]; norm_num)
    (by rw [hdisc]; norm_num)

end QuadWitness
