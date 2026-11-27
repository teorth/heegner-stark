module

public import Mathlib
public import LandauSiegel.Theorem8_2.NormTwo
public import LandauSiegel.Theorem8_2.EvenCheck

@[expose] public section

namespace LandauSiegel
namespace Theorem8_2

open NumberField

variable {K : Type} [Field K] [NumberField K]

/-- `2` is not a unit in `𝓞K` for a quadratic number field. -/
theorem not_isUnit_two_ringOfIntegers (hrank : Module.finrank ℚ K = 2) :
    ¬ IsUnit (2 : NumberField.RingOfIntegers K) := by
  intro h
  have h2 : IsUnit ((Algebra.norm ℤ) (2 : NumberField.RingOfIntegers K)) := h.map _
  have hrankZ : Module.finrank ℤ (NumberField.RingOfIntegers K) = 2 := by
    rw [NumberField.RingOfIntegers.rank, hrank]
  have h3 : ((Algebra.norm ℤ) (2 : NumberField.RingOfIntegers K)) = 4 := by
    rw [show (2 : NumberField.RingOfIntegers K) = ((2 : ℕ) : NumberField.RingOfIntegers K)
      from by norm_num]
    rw [Algebra.norm_natCast, hrankZ]
    norm_num
  rw [h3] at h2
  have : ((4 : ℤ)) = 1 ∨ ((4 : ℤ)) = -1 := Int.isUnit_iff.mp h2
  omega

/-- **Norm `2` from an ideal of index two.**  If `m² ∈ (2)` and `2 ∈ (m,2)²`, then
`(m,2)² = (2)`; if `𝓞K` is a principal ideal ring, `(m,2) = (β)` and `(β²) = (2)`,
so `β² = 2u` for a unit `u` and hence `|N β| = 2`.  No index or lattice computation,
no unit classification. -/
theorem exists_norm_two_of_ideal (hrank : Module.finrank ℚ K = 2)
    (hpir : IsPrincipalIdealRing (NumberField.RingOfIntegers K))
    (m : NumberField.RingOfIntegers K)
    (hI2le : Ideal.span ({m, 2} : Set (NumberField.RingOfIntegers K)) ^ 2 ≤
      Ideal.span ({(2 : NumberField.RingOfIntegers K)} : Set _))
    (h2mem : (2 : NumberField.RingOfIntegers K) ∈
      Ideal.span ({m, 2} : Set (NumberField.RingOfIntegers K)) ^ 2) :
    ∃ β : NumberField.RingOfIntegers K, (Algebra.norm ℤ β).natAbs = 2 := by
  classical
  have hI2 : Ideal.span ({m, 2} : Set (NumberField.RingOfIntegers K)) ^ 2 =
      Ideal.span ({(2 : NumberField.RingOfIntegers K)} : Set _) := by
    refine le_antisymm hI2le ?_
    rw [Ideal.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact h2mem
  obtain ⟨β, hβ⟩ := hpir.principal (Ideal.span ({m, 2} : Set (NumberField.RingOfIntegers K)))
  have hβ' : Ideal.span ({β} : Set (NumberField.RingOfIntegers K)) =
      Ideal.span ({m, 2} : Set (NumberField.RingOfIntegers K)) := hβ.symm
  have hsq : Ideal.span ({β} : Set (NumberField.RingOfIntegers K)) ^ 2 =
      Ideal.span ({β * β} : Set (NumberField.RingOfIntegers K)) := by
    rw [pow_two, Ideal.span_singleton_mul_span_singleton]
  have hβ2 : Ideal.span ({β * β} : Set (NumberField.RingOfIntegers K)) =
      Ideal.span ({(2 : NumberField.RingOfIntegers K)} : Set _) := by
    rw [← hsq, hβ', hI2]
  rw [Ideal.span_singleton_eq_span_singleton] at hβ2
  -- `β * β` and `2` are associated
  have hNu : ∀ u : (NumberField.RingOfIntegers K)ˣ,
      ((Algebra.norm ℤ) (u : NumberField.RingOfIntegers K)) = 1 ∨
      ((Algebra.norm ℤ) (u : NumberField.RingOfIntegers K)) = -1 := by
    intro u
    have h1 : IsUnit ((Algebra.norm ℤ) (u : NumberField.RingOfIntegers K)) := u.isUnit.map _
    exact Int.isUnit_iff.mp h1
  have hrankZ : Module.finrank ℤ (NumberField.RingOfIntegers K) = 2 := by
    rw [NumberField.RingOfIntegers.rank, hrank]
  have hnorm2 : ((Algebra.norm ℤ) (2 : NumberField.RingOfIntegers K)) = 4 := by
    rw [show (2 : NumberField.RingOfIntegers K) = ((2 : ℕ) : NumberField.RingOfIntegers K)
      from by norm_num]
    rw [Algebra.norm_natCast, hrankZ]
    norm_num
  have hnormsq : ((Algebra.norm ℤ) β) ^ 2 = 4 := by
    obtain ⟨u, hu⟩ := hβ2
    have h1 : ((Algebra.norm ℤ) ((β * β) * (u : NumberField.RingOfIntegers K))) =
        ((Algebra.norm ℤ) (2 : NumberField.RingOfIntegers K)) := by rw [hu]
    rw [map_mul, map_mul, hnorm2] at h1
    rcases hNu u with h | h <;> rw [h] at h1 <;> nlinarith
  refine ⟨β, ?_⟩
  have hfac : ((Algebra.norm ℤ) β - 2) * ((Algebra.norm ℤ) β + 2) = 0 := by nlinarith
  rcases mul_eq_zero.mp hfac with h' | h'
  · have : (Algebra.norm ℤ) β = 2 := by linarith
    simp [this]
  · have : (Algebra.norm ℤ) β = -2 := by linarith
    simp [this]


end Theorem8_2
end LandauSiegel

namespace LandauSiegel
namespace Theorem8_2

open NumberField

variable {K : Type} [Field K] [NumberField K]

/-- Case `k ≡ 1 (mod 4)`: `(1+γ, 2)² = (2)` when `γ² = -k`. -/
theorem exists_norm_two_mod_one (hrank : Module.finrank ℚ K = 2)
    (hpir : IsPrincipalIdealRing (NumberField.RingOfIntegers K)) {k : ℕ} (hk : k % 4 = 1)
    (γ : NumberField.RingOfIntegers K) (hγ : γ * γ = -((k : ℤ) : NumberField.RingOfIntegers K)) :
    ∃ β : NumberField.RingOfIntegers K, (Algebra.norm ℤ β).natAbs = 2 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j : ℕ, k = 2 * j + 1 := by
    have h : Odd k := by rw [Nat.odd_iff]; omega
    exact h
  have hjZ : ((k : ℤ) : NumberField.RingOfIntegers K) =
      2 * ((j : ℤ) : NumberField.RingOfIntegers K) + 1 := by
    have h : (k : ℤ) = 2 * (j : ℤ) + 1 := by omega
    rw [h]; push_cast; ring
  have hm2 : (1 + γ) * (1 + γ) = 2 * (γ - ((j : ℤ) : NumberField.RingOfIntegers K)) := by
    linear_combination hγ - hjZ
  obtain ⟨t, ht⟩ : ∃ t : ℕ, k = 4 * t + 1 := ⟨k / 4, by have := Nat.div_add_mod k 4; omega⟩
  have haZ : ((k : ℤ) : NumberField.RingOfIntegers K) + 1 =
      4 * ((t : ℤ) : NumberField.RingOfIntegers K) + 2 := by
    have h : (k : ℤ) = 4 * (t : ℤ) + 1 := by omega
    have h2 : ((k : ℤ) : NumberField.RingOfIntegers K) =
        4 * ((t : ℤ) : NumberField.RingOfIntegers K) + 1 := by
      rw [h]; push_cast; ring
    linear_combination h2
  refine exists_norm_two_of_ideal hrank hpir (1 + γ) ?_ ?_
  · -- `(1+γ, 2)² ≤ (2)`
    rw [pow_two, Ideal.span_pair_mul_span_pair]
    refine Ideal.span_le.mpr ?_
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Ideal.mem_span_singleton.mpr
        ⟨γ - ((j : ℤ) : NumberField.RingOfIntegers K), hm2⟩
    · exact Ideal.mem_span_singleton.mpr ⟨1 + γ, by ring⟩
    · exact Ideal.mem_span_singleton.mpr ⟨1 + γ, rfl⟩
    · exact Ideal.mem_span_singleton.mpr ⟨2, by norm_num⟩
  · -- `2 ∈ (1+γ, 2)²`
    have hγ' : γ ^ 2 = -((k : ℤ) : NumberField.RingOfIntegers K) := by
      rw [pow_two]; exact hγ
    have hstep : 2 * (1 + γ) - (1 + γ) * (1 + γ) =
        ((k : ℤ) : NumberField.RingOfIntegers K) + 1 := by
      calc 2 * (1 + γ) - (1 + γ) * (1 + γ) = 1 - γ ^ 2 := by ring
        _ = ((k : ℤ) : NumberField.RingOfIntegers K) + 1 := by rw [hγ']; ring
    have hkey : (2 : NumberField.RingOfIntegers K) =
        2 * (1 + γ) - (1 + γ) * (1 + γ) - ((t : ℤ) : NumberField.RingOfIntegers K) * 4 := by
      rw [hstep, haZ]; ring
    have hAB : 2 * (1 + γ) - (1 + γ) * (1 + γ) ∈ Ideal.span
        ({(1 + γ) * (1 + γ), (1 + γ) * 2, 2 * (1 + γ), 2 * 2} :
          Set (NumberField.RingOfIntegers K)) :=
      Ideal.sub_mem _ (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    have hT4 : ((t : ℤ) : NumberField.RingOfIntegers K) * 4 ∈ Ideal.span
        ({(1 + γ) * (1 + γ), (1 + γ) * 2, 2 * (1 + γ), 2 * 2} :
          Set (NumberField.RingOfIntegers K)) := by
      rw [show ((4 : NumberField.RingOfIntegers K)) = 2 * 2 from by norm_num]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    have hmem : (2 : NumberField.RingOfIntegers K) ∈ Ideal.span
        ({(1 + γ) * (1 + γ), (1 + γ) * 2, 2 * (1 + γ), 2 * 2} :
          Set (NumberField.RingOfIntegers K)) := by
      have h := Ideal.sub_mem (Ideal.span
        ({(1 + γ) * (1 + γ), (1 + γ) * 2, 2 * (1 + γ), 2 * 2} :
          Set (NumberField.RingOfIntegers K))) hAB hT4
      rwa [show 2 * (1 + γ) - (1 + γ) * (1 + γ) -
        ((t : ℤ) : NumberField.RingOfIntegers K) * 4 =
        (2 : NumberField.RingOfIntegers K) from hkey.symm] at h
    rw [pow_two, Ideal.span_pair_mul_span_pair]
    exact hmem


end Theorem8_2
end LandauSiegel

namespace LandauSiegel
namespace Theorem8_2

open NumberField

variable {K : Type} [Field K] [NumberField K]

/-- Case `k ≡ 2 (mod 4)`: `(γ, 2)² = (2)` when `γ² = -k`. -/
theorem exists_norm_two_mod_two (hrank : Module.finrank ℚ K = 2)
    (hpir : IsPrincipalIdealRing (NumberField.RingOfIntegers K)) {k : ℕ} (hk : k % 4 = 2)
    (γ : NumberField.RingOfIntegers K) (hγ : γ * γ = -((k : ℤ) : NumberField.RingOfIntegers K)) :
    ∃ β : NumberField.RingOfIntegers K, (Algebra.norm ℤ β).natAbs = 2 := by
  classical
  obtain ⟨t, ht⟩ : ∃ t : ℕ, k = 4 * t + 2 := ⟨k / 4, by have := Nat.div_add_mod k 4; omega⟩
  have hkZ : ((k : ℤ) : NumberField.RingOfIntegers K) =
      4 * ((t : ℤ) : NumberField.RingOfIntegers K) + 2 := by
    have h : (k : ℤ) = 4 * (t : ℤ) + 2 := by omega
    rw [h]; push_cast; ring
  have hm2 : γ * γ = 2 * (-(2 * ((t : ℤ) : NumberField.RingOfIntegers K) + 1)) := by
    rw [hγ]; linear_combination -hkZ
  refine exists_norm_two_of_ideal hrank hpir γ ?_ ?_
  · -- `(γ, 2)² ≤ (2)`
    rw [pow_two, Ideal.span_pair_mul_span_pair]
    refine Ideal.span_le.mpr ?_
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Ideal.mem_span_singleton.mpr ⟨-(2 * ((t : ℤ) : NumberField.RingOfIntegers K) + 1), hm2⟩
    · exact Ideal.mem_span_singleton.mpr ⟨γ, by ring⟩
    · exact Ideal.mem_span_singleton.mpr ⟨γ, rfl⟩
    · exact Ideal.mem_span_singleton.mpr ⟨2, by norm_num⟩
  · -- `2 ∈ (γ, 2)²`
    have hγsq : ((k : ℤ) : NumberField.RingOfIntegers K) = -(γ * γ) := by
      rw [hγ]; ring
    have hkI : ((k : ℤ) : NumberField.RingOfIntegers K) ∈ Ideal.span
        ({γ * γ, γ * 2, 2 * γ, 2 * 2} : Set (NumberField.RingOfIntegers K)) := by
      rw [hγsq]
      exact neg_mem (Ideal.subset_span (by simp))
    have h4I : ((t : ℤ) : NumberField.RingOfIntegers K) * 4 ∈ Ideal.span
        ({γ * γ, γ * 2, 2 * γ, 2 * 2} : Set (NumberField.RingOfIntegers K)) := by
      rw [show ((4 : NumberField.RingOfIntegers K)) = 2 * 2 from by norm_num]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    have h2eq : (2 : NumberField.RingOfIntegers K) =
        ((k : ℤ) : NumberField.RingOfIntegers K) - ((t : ℤ) : NumberField.RingOfIntegers K) * 4 := by
      rw [hkZ]; ring
    have hmem : (2 : NumberField.RingOfIntegers K) ∈ Ideal.span
        ({γ * γ, γ * 2, 2 * γ, 2 * 2} : Set (NumberField.RingOfIntegers K)) := by
      have h := Ideal.sub_mem (Ideal.span ({γ * γ, γ * 2, 2 * γ, 2 * 2} :
        Set (NumberField.RingOfIntegers K))) hkI h4I
      rwa [show ((k : ℤ) : NumberField.RingOfIntegers K) -
        ((t : ℤ) : NumberField.RingOfIntegers K) * 4 =
        (2 : NumberField.RingOfIntegers K) from h2eq.symm] at h
    rw [pow_two, Ideal.span_pair_mul_span_pair]
    exact hmem


end Theorem8_2
end LandauSiegel

namespace LandauSiegel
namespace Theorem8_2

open NumberField

/-- The even-case norm statement, with the fundamental-discriminant hypothesis available
(as it is in `genus_theory`). -/
def NormTwoFundRealization : Prop :=
  ∀ (d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
    NumberField.discr K = -(d : ℤ) → NumberField.classNumber K = 1 →
    IsFundamentalDiscriminant (-(d : ℤ)) → ¬ Odd d →
      ∃ α : NumberField.RingOfIntegers K, (Algebra.norm ℤ α).natAbs = 2

/-- The even-case input, isolated: `√(-d/4) ∈ 𝓞K`.  This is the even analogue of the
`δ`-core (`δ² = -d` in `K`) and follows from it by `γ = δ/2`, integrality, and
`4 ∣ d`. -/
def GammaCore : Prop :=
  ∀ (d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
    NumberField.discr K = -(d : ℤ) → NumberField.classNumber K = 1 →
    IsFundamentalDiscriminant (-(d : ℤ)) → ¬ Odd d →
      ∃ γ : NumberField.RingOfIntegers K,
        γ * γ = -(((d / 4 : ℕ) : ℤ) : NumberField.RingOfIntegers K)

/-- **The even branch from a square root of `-d/4` in `𝓞K`.**  For even `d` with `-d`
fundamental, `d = 4k` and the ideal `(1+γ,2)` or `(γ,2)` has square `(2)`, so a
principal generator has norm `±2`. -/
theorem normTwoFundRealization_of_gammaCore
    (hγ : ∀ (d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
      NumberField.discr K = -(d : ℤ) → NumberField.classNumber K = 1 →
      IsFundamentalDiscriminant (-(d : ℤ)) → ¬ Odd d →
      ∃ γ : NumberField.RingOfIntegers K,
        γ * γ = -(((d / 4 : ℕ) : ℤ) : NumberField.RingOfIntegers K)) :
    NormTwoFundRealization := by
  intro d K _ _ hrank hdisc hclass hD hne
  have hev : Even d := Nat.not_odd_iff_even.mp hne
  have h4 : 4 ∣ d := four_dvd_of_fund_even hD hev
  set k : ℕ := d / 4 with hk
  have hd4k : d = 4 * k := by
    have := Nat.mul_div_cancel' h4
    omega
  obtain ⟨γ, hγsq⟩ := hγ d (K := K) hrank hdisc hclass hD hne
  rw [show d / 4 = k from rfl] at hγsq
  have hpir : IsPrincipalIdealRing (NumberField.RingOfIntegers K) :=
    (NumberField.classNumber_eq_one_iff).mp hclass
  -- `k % 4 = 1 ∨ k % 4 = 2`
  have hk41 : k % 4 = 1 ∨ k % 4 = 2 := by
    obtain ⟨-, -, hcase⟩ := hD
    rcases hcase with ⟨hmod, -⟩ | ⟨m, hm, hm4, -⟩
    · -- `4 ∣ d` contradicts `-d % 4 = 1`
      have hdz : (4 : ℤ) ∣ (d : ℤ) := by exact_mod_cast h4
      obtain ⟨c, hc⟩ := hdz
      omega
    · -- `-d = 4m` with `m % 4 ∈ {2,3}`, and `m = -k`
      have hdk : (d : ℤ) = 4 * (k : ℤ) := by
        have : d = 4 * k := hd4k
        exact_mod_cast this
      omega
  rcases hk41 with hk1 | hk2
  · exact exists_norm_two_mod_one hrank hpir hk1 γ hγsq
  · exact exists_norm_two_mod_two hrank hpir hk2 γ hγsq

/-- The even branch of `genus_theory` from `NormTwoFundRealization`: m5's identity
`4·N α = t² + d m²` turns `|N α| = 2` into `t² + d m² = ±8`, so `m ≠ 0` and `d ≤ 8`. -/
theorem evenBranch_of_norm_two_fund (h : NormTwoFundRealization) : EvenBranch := by
  intro d hD hc hne
  obtain ⟨K, hKfield, hKnum, hrank, hdisc, hclass⟩ := hc
  obtain ⟨α, hα⟩ := h d (K := K) hrank hdisc hclass hD hne
  have hsign : Algebra.norm ℤ α = 2 ∨ Algebra.norm ℤ α = -2 := by
    have h1 := Int.natAbs_eq_iff.mp hα
    omega
  obtain ⟨t, m, htm⟩ := LandauSiegel.RamifiedNorm.exists_four_norm_eq (K := K) hrank hdisc α
  rcases hsign with hs | hs
  · rw [hs] at htm
    have hm0 : m ≠ 0 := by
      rintro rfl
      have h8 : t ^ 2 = 8 := by linarith
      have hn : t.natAbs ^ 2 = 8 := by
        have := congrArg Int.natAbs h8
        simpa [Int.natAbs_pow] using this
      have hb : t.natAbs ≤ 3 := by nlinarith [hn]
      interval_cases t.natAbs <;> norm_num at hn
    have hdnn : (0 : ℤ) ≤ (d : ℤ) := by positivity
    have hm2 : (1 : ℤ) ≤ (m : ℤ) ^ 2 := by
      have habs : (1 : ℤ) ≤ |m| := Int.one_le_abs hm0
      nlinarith [habs, sq_abs m]
    nlinarith [mul_nonneg hdnn (sq_nonneg (m : ℤ))]
  · rw [hs] at htm
    have hdnn : (0 : ℤ) ≤ (d : ℤ) := by positivity
    nlinarith [sq_nonneg t, mul_nonneg hdnn (sq_nonneg (m : ℤ))]

/-- **The even branch of `genus_theory` from the `γ`-core.** -/
theorem evenBranch_of_gammaCore
    (hγ : ∀ (d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
      NumberField.discr K = -(d : ℤ) → NumberField.classNumber K = 1 →
      IsFundamentalDiscriminant (-(d : ℤ)) → ¬ Odd d →
      ∃ γ : NumberField.RingOfIntegers K,
        γ * γ = -(((d / 4 : ℕ) : ℤ) : NumberField.RingOfIntegers K)) :
    EvenBranch :=
  evenBranch_of_norm_two_fund (normTwoFundRealization_of_gammaCore hγ)

/-- **The even branch of `genus_theory` from `GammaCore`.** -/
theorem evenBranch_of_GammaCore (h : GammaCore) : EvenBranch :=
  evenBranch_of_gammaCore h


end Theorem8_2
end LandauSiegel
