module

public import LandauSiegel.Classify.ClassNumber
public import LandauSiegel.Theorem8_2.Basic

@[expose] public section

set_option maxHeartbeats 1000000

/-!
# Witnesses: `d = 4` and `d = 8` have class number one
-/

namespace QuadWitness

open Polynomial Module
open scoped NumberField

instance fact_qpoly_one : Fact (Irreducible (qpoly 1)) := ⟨qpoly_irreducible 1 (by norm_num)⟩

instance fact_qpoly_two : Fact (Irreducible (qpoly 2)) := ⟨qpoly_irreducible 2 (by norm_num)⟩

theorem discr_QF_one : NumberField.discr (QF 1) = -(4 : ℤ) := by
  have h := discr_even (M := 1) (by norm_num) squarefree_one (Or.inl (by norm_num))
  rw [h]; norm_num

theorem discr_QF_two : NumberField.discr (QF 2) = -(8 : ℤ) := by
  have h := discr_even (M := 2) (by norm_num)
    (Int.squarefree_natCast.mpr Nat.prime_two.squarefree) (Or.inr (by norm_num))
  rw [h]; norm_num

theorem classNumber_QF_one : NumberField.classNumber (QF 1) = 1 :=
  classNumber_eq_one (K := QF 1) finrank_QF (by rw [discr_QF_one]; norm_num)
    (by rw [discr_QF_one]; norm_num)

theorem classNumber_QF_two : NumberField.classNumber (QF 2) = 1 :=
  classNumber_eq_one (K := QF 2) finrank_QF (by rw [discr_QF_two]; norm_num)
    (by rw [discr_QF_two]; norm_num)

/-- `d = 4` is a fundamental discriminant of class number one. -/
theorem hasClassNumberOne_four : LandauSiegel.Theorem8_2.HasClassNumberOne 4 :=
  ⟨QF 1, inferInstance, inferInstance, finrank_QF, discr_QF_one, classNumber_QF_one⟩

/-- `d = 8` is a fundamental discriminant of class number one. -/
theorem hasClassNumberOne_eight : LandauSiegel.Theorem8_2.HasClassNumberOne 8 :=
  ⟨QF 2, inferInstance, inferInstance, finrank_QF, discr_QF_two, classNumber_QF_two⟩

end QuadWitness
