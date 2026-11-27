module

public import LandauSiegel.Classify.EvenOrder
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import TauCeti.NumberTheory.NumberField.ClassNumber.SmallDiscriminant

@[expose] public section

/-!
# Class number one from a small discriminant

If `K` is a degree-two number field with `discr K < 0` and `|discr K| < 9` (i.e.
`|discr K| < π²`), then `𝓞 K` is a principal ideal ring, hence `classNumber K = 1`.

The point is Minkowski's bound: for a quadratic field with one complex place the bound is
`2√|discr|/π`, so if `|discr| < π²` every ideal class has a representative of norm `1`.
This standard consequence of Minkowski's bound is taken from Tau Ceti
(`TauCeti.NumberField.isPrincipalIdealRing_of_finrank_eq_two_of_natAbs_discr_le_nine`, which
allows `|discr K| ≤ 9`).
-/

namespace QuadWitness

open scoped NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- **`|discr| < 9` gives class number one** in degree two. -/
theorem isPrincipalIdealRing_of_discr_lt_nine (hfin : Module.finrank ℚ K = 2)
    (_hdisc : NumberField.discr K < 0) (hsmall : |NumberField.discr K| < 9) :
    IsPrincipalIdealRing (𝓞 K) :=
  TauCeti.NumberField.isPrincipalIdealRing_of_finrank_eq_two_of_natAbs_discr_le_nine hfin
    (by rw [abs_lt] at hsmall; omega)

/-- **Class number one** from a small negative discriminant. -/
theorem classNumber_eq_one (hfin : Module.finrank ℚ K = 2)
    (hdisc : NumberField.discr K < 0) (hsmall : |NumberField.discr K| < 9) :
    NumberField.classNumber K = 1 :=
  NumberField.classNumber_eq_one_iff.mpr (isPrincipalIdealRing_of_discr_lt_nine hfin hdisc hsmall)

end QuadWitness
