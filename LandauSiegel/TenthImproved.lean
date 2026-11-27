/-
# The tenth-discriminant bound, sharpened to 163

The finite sieve corrects the residue data printed in the paper and checks every
candidate without `native_decide`.
-/
module

public import LandauSiegel.Sieve.Final

@[expose] public section

namespace LandauSiegel.Theorem8_2

/-- A negative fundamental discriminant of class number one has `d ≤ 163`. -/
theorem tenth_le_163 (d : ℕ) (hc : HasClassNumberOne d)
    (hD : IsFundamentalDiscriminant (-(d : ℤ))) : d ≤ 163 :=
  Sieve.tenth_le_163 d hc hD

/-- The strict form of the same bound, `d < 164`. -/
theorem tenth_lt_164 (d : ℕ) (hc : HasClassNumberOne d)
    (hD : IsFundamentalDiscriminant (-(d : ℤ))) : d < 164 :=
  Sieve.tenth_lt_164 d hc hD

end LandauSiegel.Theorem8_2

