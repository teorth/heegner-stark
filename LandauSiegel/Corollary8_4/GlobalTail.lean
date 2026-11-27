/- The global bound supplied by the retained parts of Mertens PR #41394. -/
module

public import LandauSiegel.Corollary8_4.Reduction
public import LandauSiegel.Corollary8_4.PrimeTail

@[expose] public section

open scoped BigOperators
open Finset

namespace LandauSiegel

/-- The sum of weights of prime powers above their underlying prime is globally at
most one.  (This is weaker than the tail bound used in Corollary 8.4.) -/
theorem TΛ_le_one (N : ℕ) : TΛ N ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hzero : ({0} : Finset ℕ).filter Nat.Prime = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro a ha
      simp only [Finset.mem_singleton] at ha
      subst a
      exact Nat.not_prime_zero
    change AΛ 0 - PΛ 0 ≤ 1
    rw [PΛ, primeSum, Finset.range_one, hzero, Finset.sum_empty]
    simp [AΛ]
  have hN1 : 1 ≤ N := hN
  have h := Cor84PR.sum_vonMangoldt_le_sum_prime_add_E₁
    (x := (N : ℝ)) (by exact_mod_cast hN1)
  rw [Nat.floor_natCast] at h
  have hp : primeSum (fun p => Real.log p / p) N
      = ∑ p ∈ Nat.primesLE N, Real.log p / p := by
    rw [primeSum, Nat.primesLE_eq_filter_range]
  rw [TΛ, AΛ, PΛ, hp]
  linarith [Cor84PR.E₁_le]


end LandauSiegel
