/-
# Goal (B): from a degree-two field of discriminant `-d` to `HasClassNumberOne d`

`classNumber_eq_one_*` (QuadInert.lean) proves that **every** degree-two number field `K`
with `NumberField.discr K = -(d:ℤ)` has `classNumber K = 1`, for each of the nine
discriminants.  Hence `HasClassNumberOne d` — which only asks for
*some* such field — reduces to the bare existence of a degree-two field of discriminant
`-d`, with no class-group or principality work left.

This file states that reduction in the exact shape the assembly needs.
-/
module

public import LandauSiegel.Theorem8_2.Basic
public import LandauSiegel.Classify.QuadInert

@[expose] public section

open NumberField

namespace LandauSiegel.Theorem8_2.Inert

/-- **The reduction.**  A degree-two field with `discr = -d`, plus class number one for
every such field, gives `HasClassNumberOne d`. -/
theorem hasClassNumberOne_of_field {d : ℕ}
    (hex : ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Module.finrank ℚ K = 2 ∧ NumberField.discr K = -(d : ℤ))
    (hcl : ∀ (K : Type) [Field K] [NumberField K],
      Module.finrank ℚ K = 2 → NumberField.discr K = -(d : ℤ) →
        NumberField.classNumber K = 1) :
    LandauSiegel.Theorem8_2.HasClassNumberOne d := by
  obtain ⟨K, hF, hNF, hfin, hdisc⟩ := hex
  letI : Field K := hF
  letI : NumberField K := hNF
  exact ⟨K, hF, hNF, hfin, hdisc, hcl K hfin hdisc⟩

/-- **The nine witnesses**, stated uniformly: for `d` in the nine-element set, the
existence of a degree-two field of discriminant `-d` alone yields `HasClassNumberOne d`. -/
theorem hasClassNumberOne_of_mem {d : ℕ}
    (hd : d ∈ ({3, 4, 7, 8, 11, 19, 43, 67, 163} : Finset ℕ))
    (hex : ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Module.finrank ℚ K = 2 ∧ NumberField.discr K = -(d : ℤ)) :
    LandauSiegel.Theorem8_2.HasClassNumberOne d := by
  fin_cases hd
  · exact hasClassNumberOne_of_field hex (fun K _ _ h => classNumber_eq_one_3 h)
  · exact hasClassNumberOne_of_field hex (fun K _ _ h => classNumber_eq_one_4 h)
  · exact hasClassNumberOne_of_field hex (fun K _ _ h => classNumber_eq_one_7 h)
  · exact hasClassNumberOne_of_field hex (fun K _ _ h => classNumber_eq_one_8 h)
  · exact hasClassNumberOne_of_field hex (fun K _ _ h => classNumber_eq_one_11 h)
  · exact hasClassNumberOne_of_field hex (fun K _ _ h => classNumber_eq_one_19 h)
  · exact hasClassNumberOne_of_field hex (fun K _ _ h => classNumber_eq_one_43 h)
  · exact hasClassNumberOne_of_field hex (fun K _ _ h => classNumber_eq_one_67 h)
  · exact hasClassNumberOne_of_field hex (fun K _ _ h => classNumber_eq_one_163 h)

end LandauSiegel.Theorem8_2.Inert
