/-
# Integration: the odd case of `genus_theory` in the project's own terms

`LandauSiegel.Theorem8_2.genus_theory` asserts
`IsFundamentalDiscriminant (-(d:ℤ)) → HasClassNumberOne d → d.Prime ∨ d ≤ 8`.
For `-d ≡ 1 (mod 4)`, i.e. `d ≡ 3 (mod 4)`, this is the odd case, and it is proved here
outright.

The hypothesis `IsFundamentalDiscriminant (-(d:ℤ))` is not needed for the odd case beyond
`d % 4 = 3`, which is equivalent to `-(d:ℤ) % 4 = 1`.
-/
module

public import LandauSiegel.Theorem5_2
public import LandauSiegel.Theorem8_2.Basic
public import LandauSiegel.Theorem8_2.RamifiedNorm

@[expose] public section

namespace LandauSiegel.Theorem8_2

/-- **Odd case of `genus_theory`**: for `d ≡ 3 (mod 4)`, class number one forces `d` prime. -/
theorem prime_of_hasClassNumberOne_mod_four {d : ℕ} (hmod : d % 4 = 3)
    (hc : HasClassNumberOne d) : d.Prime :=
  LandauSiegel.RamifiedNorm.prime_of_hasClassNumberOne (by omega)
    (by rw [Nat.odd_iff]; omega) hc

/-- Odd case with the discriminant condition phrased as `-d ≡ 1 (mod 4)`. -/
theorem prime_of_hasClassNumberOne_neg_disc {d : ℕ} (hmod : (-(d : ℤ)) % 4 = 1)
    (hc : HasClassNumberOne d) : d.Prime := by
  have hd : d % 4 = 3 := by omega
  exact prime_of_hasClassNumberOne_mod_four hd hc

/-- The odd branch of `genus_theory`, in the exact shape used by `tenth`. -/
theorem genus_theory_odd {d : ℕ} (hD : IsFundamentalDiscriminant (-(d : ℤ)))
    (hc : HasClassNumberOne d) (hmod : d % 4 = 3) : d.Prime ∨ d ≤ 8 :=
  Or.inl (prime_of_hasClassNumberOne_mod_four hmod hc)


end LandauSiegel.Theorem8_2
