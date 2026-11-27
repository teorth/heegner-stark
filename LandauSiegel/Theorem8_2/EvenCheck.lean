module

public import LandauSiegel.Theorem8_2.RamifiedPrime

@[expose] public section

open LandauSiegel

/-- For even `d`, `-(d:ℤ)` a fundamental discriminant forces `4 ∣ d`. -/
theorem four_dvd_of_fund_even {d : ℕ} (hD : IsFundamentalDiscriminant (-(d : ℤ)))
    (hev : Even d) : 4 ∣ d := by
  obtain ⟨-, -, hcase⟩ := hD
  obtain ⟨k, hk⟩ := hev
  rcases hcase with ⟨hmod, -⟩ | ⟨m, hm, -, -⟩
  · exfalso
    have hd : (d : ℤ) = (k : ℤ) + (k : ℤ) := by exact_mod_cast hk
    omega
  · have h4 : (4 : ℤ) ∣ (d : ℤ) := ⟨-m, by linarith⟩
    exact_mod_cast h4

/-- `d % 4 = 2` is excluded by the fundamental-discriminant hypothesis: so the even
branch of `genus_theory` is *not* about `d ≡ 2 (mod 4)`. -/
theorem not_fund_of_two_mod_four {d : ℕ} (h : d % 4 = 2) :
    ¬ IsFundamentalDiscriminant (-(d : ℤ)) := by
  intro hD
  have hev : Even d := by rw [even_iff_two_dvd]; omega
  have h4 := four_dvd_of_fund_even hD hev
  have h0 : d % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
  omega

