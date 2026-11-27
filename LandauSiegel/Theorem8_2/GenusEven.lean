module

public import LandauSiegel.Theorem8_2.EvenIdeal
public import LandauSiegel.Theorem8_2.GenusOdd
public import LandauSiegel.Theorem8_2.QuadraticSqrt

@[expose] public section

open NumberField
namespace LandauSiegel.Theorem8_2

lemma integral_sqrt_neg_of_sq'' {K : Type*} [Field K] [NumberField K] {d : ℤ} (δ : K)
    (hδ : δ * δ = -(d : K)) : ∃ β : 𝓞 K, ((β : K)) ^ 2 = -(d : K) := by
  have h2 : IsIntegral ℤ (δ ^ 2) := by
    rw [pow_two, hδ]
    simpa using isIntegral_intCast (B := K) (-d)
  have hint : IsIntegral ℤ δ := h2.of_pow (by norm_num)
  refine ⟨⟨δ, ?_⟩, ?_⟩
  · rw [mem_integralClosure_iff]
    exact hint
  · simpa [pow_two] using hδ

 theorem gammaCore_closed'' : GammaCore := by
  intro d K _ _ hrank hdisc hclass hD hne
  have hev : Even d := Nat.not_odd_iff_even.mp hne
  obtain ⟨m, hm⟩ := four_dvd_of_fund_even hD hev
  have hdm : d / 4 = m := by omega
  obtain ⟨δ, hδ⟩ := QuadraticSqrt.exists_sq_eq_neg (K := K) (d := (d : ℤ)) hrank hdisc
  rw [hm] at hδ
  have hdsq : (δ * δ) / 4 = -((m : ℤ) : K) := by
    rw [hδ]
    push_cast
    ring
  have hdiv : (δ / 2) * (δ / 2) = -((m : ℤ) : K) := by
    calc
      (δ / 2) * (δ / 2) = (δ * δ) / 4 := by ring
      _ = -((m : ℤ) : K) := hdsq
  obtain ⟨β, hβ⟩ := integral_sqrt_neg_of_sq'' (δ / 2) hdiv
  refine ⟨β, ?_⟩
  apply RingOfIntegers.coe_injective (K := K)
  rw [hdm]
  norm_cast at hβ ⊢
  simpa only [pow_two] using hβ


/-- Genus theory (`d` prime or `d ≤ 8`), assembled from the proved odd case and the
norm-two ideal argument in the even case. -/
theorem genus_theory_even {d : ℕ}
    (hD : IsFundamentalDiscriminant (-(d : ℤ)))
    (hc : HasClassNumberOne d) : d.Prime ∨ d ≤ 8 := by
  rcases even_or_odd_nat d with hev | ho
  · exact Or.inr (evenBranch_of_GammaCore gammaCore_closed'' d hD hc
      (Nat.not_odd_iff_even.mpr hev))
  · have hmod : d % 4 = 3 := by
      rcases hD with ⟨-, -, hcase | hcase⟩
      · omega
      · exfalso
        obtain ⟨m, hm, -, -⟩ := hcase
        have h4Z : (4 : ℤ) ∣ (d : ℤ) := ⟨-m, by linarith⟩
        have h4N : 4 ∣ d := by exact_mod_cast h4Z
        obtain ⟨a, ha⟩ := h4N
        rcases ho with ⟨k, hk⟩
        omega
    exact Or.inl (prime_of_hasClassNumberOne_mod_four hmod hc)

end LandauSiegel.Theorem8_2
