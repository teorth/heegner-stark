/-
Corollary 8.4 (`mxy-cor`) of
  Blomer--Green--Pascadi--Pratt--Silberman--Tao,
  "The log-product formula method and Landau--Siegel zeros".

**The prime-power tail input to Corollary 8.4**:

    `tail_bound (X Y : ℕ) (hX : 50 ≤ X) (hXY : X ≤ Y) : TΛ Y - TΛ X ≤ 0.45`

where `TΛ N = AΛ N - PΛ N = ∑_{d ≤ N} Λ d / d - ∑_{p ≤ N} log p / p`.

## Method

The paper bounds the tail by `1/4` directly with geometric prime-power sums.
Here we use instead the sharper global input supplied by the retained part of
Mathlib PR #41394 (already formalised in `LandauSiegel/Corollary8_4/PrimeTail`
and `.../GlobalTail`), namely

    `TΛ N ≤ E₁ ≤ 1`   for every `N`,   `E₁ = ∑_p log p / (p (p-1)) = 0.7553…`.

Combining this with an explicit *lower* bound for `TΛ` at the left endpoint —
the eight prime powers `4, 8, 9, 16, 25, 27, 32, 49` all lie below `50`, so

    `TΛ X ≥ TΛ 50 = log2(1/4+1/8+1/16+1/32) + log3(1/9+1/27) + log5/25 + log7/49 ≥ 0.58`

for `X ≥ 50` (the true value is `0.5917…`) — gives

    `TΛ Y - TΛ X ≤ 1 - 0.58 = 0.42 ≤ 0.45`.

Nothing else is used: no `sorry`, no new axioms, no `native_decide`.
-/
module

public import LandauSiegel.Corollary8_4.Reduction
public import LandauSiegel.Corollary8_4.GlobalTail

@[expose] public section

set_option maxHeartbeats 1000000

open scoped BigOperators
open Finset

namespace LandauSiegel

/-! ## 1. `TΛ` as a sum over the non-primes -/

/-- `PΛ N` written as a sum over `Ioc 0 N` restricted to the primes. -/
theorem PΛ_eq_sum_ite (N : ℕ) :
    PΛ N = ∑ d ∈ Ioc 0 N, (if d.Prime then ArithmeticFunction.vonMangoldt d / d else 0) := by
  rw [PΛ, primeSum, ← Nat.primesLE_eq_filter_range, Nat.primesLE_eq_filter_Ioc_zero,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun p _ => by
    by_cases h : p.Prime
    · simp [h, ArithmeticFunction.vonMangoldt_apply_prime h]
    · simp [h]

/-- `TΛ N` is the sum of `Λ d / d` over the *non-primes* `d ≤ N`; these are exactly the
prime powers of exponent at least two, weighted by `log p / p ^ k`. -/
theorem TΛ_eq_sum_not_prime (N : ℕ) :
    TΛ N = ∑ d ∈ Ioc 0 N, (if d.Prime then 0 else ArithmeticFunction.vonMangoldt d / d) := by
  rw [TΛ, AΛ, PΛ_eq_sum_ite, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun d _ => by split_ifs <;> ring

/-- `TΛ` is monotone. -/
theorem TΛ_mono {X Y : ℕ} (hXY : X ≤ Y) : TΛ X ≤ TΛ Y := by
  rw [TΛ_eq_sum_not_prime, TΛ_eq_sum_not_prime]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right hXY) ?_
  intro d _ _
  split_ifs with h
  · exact le_rfl
  · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)

/-! ## 2. Explicit lower bounds for the logarithm -/

theorem log_two_lower : (0.6931471803 : ℝ) ≤ Real.log 2 := Real.log_two_gt_d9.le

theorem log_three_lower : (1.0986122885 : ℝ) ≤ Real.log 3 := Real.log_three_gt_d9.le

theorem log_five_lower : (1.58 : ℝ) ≤ Real.log 5 := by
  have h1 : Real.log ((4:ℝ)/5) ≤ 4/5 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h2 : Real.log ((4:ℝ)/5) = 2 * Real.log 2 - Real.log 5 := by
    rw [show (4:ℝ)/5 = 4 * (1/5) by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      show (1:ℝ)/5 = 5⁻¹ by norm_num, Real.log_inv,
      show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    ring
  have h3 := Real.log_two_gt_d9
  linarith

theorem log_seven_lower : (1.86 : ℝ) ≤ Real.log 7 := by
  have h1 : Real.log ((5:ℝ)/7) ≤ 5/7 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h2 : Real.log ((5:ℝ)/7) = Real.log 5 - Real.log 7 :=
    Real.log_div (by norm_num) (by norm_num)
  have h3 := log_five_lower
  linarith

/-! ## 3. The eight prime powers below `50` -/

/-- The prime powers `d = p ^ k ≤ 50` with `k ≥ 2`: `4, 8, 9, 16, 25, 27, 32, 49`. -/
def ppFinset : Finset ℕ := {4, 8, 9, 16, 25, 27, 32, 49}

/-- The contribution of the eight prime powers, expanded. -/
theorem ppFinset_sum :
    (∑ d ∈ ppFinset,
        (if d.Prime then 0 else ArithmeticFunction.vonMangoldt d / (d : ℝ)))
      = Real.log 2 / 4 + (Real.log 2 / 8 + (Real.log 3 / 9 + (Real.log 2 / 16
        + (Real.log 5 / 25 + (Real.log 3 / 27 + (Real.log 2 / 32
          + Real.log 7 / 49)))))) := by
  have h4 : (if (4:ℕ).Prime then 0 else ArithmeticFunction.vonMangoldt 4 / (4:ℝ))
      = Real.log 2 / 4 := by
    rw [if_neg (by norm_num : ¬ (4:ℕ).Prime),
      show (4:ℕ) = 2^2 by norm_num,
      ArithmeticFunction.vonMangoldt_apply_pow (n := 2) (k := 2) (by norm_num),
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    norm_num
  have h8 : (if (8:ℕ).Prime then 0 else ArithmeticFunction.vonMangoldt 8 / (8:ℝ))
      = Real.log 2 / 8 := by
    rw [if_neg (by norm_num : ¬ (8:ℕ).Prime),
      show (8:ℕ) = 2^3 by norm_num,
      ArithmeticFunction.vonMangoldt_apply_pow (n := 2) (k := 3) (by norm_num),
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    norm_num
  have h9 : (if (9:ℕ).Prime then 0 else ArithmeticFunction.vonMangoldt 9 / (9:ℝ))
      = Real.log 3 / 9 := by
    rw [if_neg (by norm_num : ¬ (9:ℕ).Prime),
      show (9:ℕ) = 3^2 by norm_num,
      ArithmeticFunction.vonMangoldt_apply_pow (n := 3) (k := 2) (by norm_num),
      ArithmeticFunction.vonMangoldt_apply_prime (by norm_num : (3:ℕ).Prime)]
    norm_num
  have h16 : (if (16:ℕ).Prime then 0 else ArithmeticFunction.vonMangoldt 16 / (16:ℝ))
      = Real.log 2 / 16 := by
    rw [if_neg (by norm_num : ¬ (16:ℕ).Prime),
      show (16:ℕ) = 2^4 by norm_num,
      ArithmeticFunction.vonMangoldt_apply_pow (n := 2) (k := 4) (by norm_num),
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    norm_num
  have h25 : (if (25:ℕ).Prime then 0 else ArithmeticFunction.vonMangoldt 25 / (25:ℝ))
      = Real.log 5 / 25 := by
    rw [if_neg (by norm_num : ¬ (25:ℕ).Prime),
      show (25:ℕ) = 5^2 by norm_num,
      ArithmeticFunction.vonMangoldt_apply_pow (n := 5) (k := 2) (by norm_num),
      ArithmeticFunction.vonMangoldt_apply_prime (by norm_num : (5:ℕ).Prime)]
    norm_num
  have h27 : (if (27:ℕ).Prime then 0 else ArithmeticFunction.vonMangoldt 27 / (27:ℝ))
      = Real.log 3 / 27 := by
    rw [if_neg (by norm_num : ¬ (27:ℕ).Prime),
      show (27:ℕ) = 3^3 by norm_num,
      ArithmeticFunction.vonMangoldt_apply_pow (n := 3) (k := 3) (by norm_num),
      ArithmeticFunction.vonMangoldt_apply_prime (by norm_num : (3:ℕ).Prime)]
    norm_num
  have h32 : (if (32:ℕ).Prime then 0 else ArithmeticFunction.vonMangoldt 32 / (32:ℝ))
      = Real.log 2 / 32 := by
    rw [if_neg (by norm_num : ¬ (32:ℕ).Prime),
      show (32:ℕ) = 2^5 by norm_num,
      ArithmeticFunction.vonMangoldt_apply_pow (n := 2) (k := 5) (by norm_num),
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    norm_num
  have h49 : (if (49:ℕ).Prime then 0 else ArithmeticFunction.vonMangoldt 49 / (49:ℝ))
      = Real.log 7 / 49 := by
    rw [if_neg (by norm_num : ¬ (49:ℕ).Prime),
      show (49:ℕ) = 7^2 by norm_num,
      ArithmeticFunction.vonMangoldt_apply_pow (n := 7) (k := 2) (by norm_num),
      ArithmeticFunction.vonMangoldt_apply_prime (by norm_num : (7:ℕ).Prime)]
    norm_num
  have hsplit : (∑ d ∈ ppFinset,
      (if d.Prime then 0 else ArithmeticFunction.vonMangoldt d / (d : ℝ)))
      = (if (4:ℕ).Prime then 0 else ArithmeticFunction.vonMangoldt 4 / (4:ℝ))
        + ((if (8:ℕ).Prime then 0 else ArithmeticFunction.vonMangoldt 8 / (8:ℝ))
        + ((if (9:ℕ).Prime then 0 else ArithmeticFunction.vonMangoldt 9 / (9:ℝ))
        + ((if (16:ℕ).Prime then 0 else ArithmeticFunction.vonMangoldt 16 / (16:ℝ))
        + ((if (25:ℕ).Prime then 0 else ArithmeticFunction.vonMangoldt 25 / (25:ℝ))
        + ((if (27:ℕ).Prime then 0 else ArithmeticFunction.vonMangoldt 27 / (27:ℝ))
        + ((if (32:ℕ).Prime then 0 else ArithmeticFunction.vonMangoldt 32 / (32:ℝ))
        + (if (49:ℕ).Prime then 0 else ArithmeticFunction.vonMangoldt 49 / (49:ℝ)))))))) := by
    norm_num [ppFinset, Finset.sum_insert]
  rw [hsplit, h4, h8, h9, h16, h25, h27, h32, h49]

/-- The eight prime powers lie in `Ioc 0 50`. -/
theorem ppFinset_subset : ppFinset ⊆ Ioc 0 50 := by
  intro d hd
  simp only [ppFinset, mem_insert, mem_singleton] at hd
  simp only [mem_Ioc]
  omega

/-- Explicit lower bound: `0.58 ≤ TΛ 50` (the true value is `0.5917…`). -/
theorem TΛ_fifty_lower : (0.58 : ℝ) ≤ TΛ 50 := by
  have hle : (∑ d ∈ ppFinset,
      (if d.Prime then 0 else ArithmeticFunction.vonMangoldt d / (d:ℝ))) ≤ TΛ 50 := by
    rw [TΛ_eq_sum_not_prime]
    refine Finset.sum_le_sum_of_subset_of_nonneg ppFinset_subset ?_
    intro d _ _
    split_ifs with h
    · exact le_rfl
    · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  refine le_trans ?_ hle
  rw [ppFinset_sum]
  have h2 := log_two_lower
  have h3 := log_three_lower
  have h5 := log_five_lower
  have h7 := log_seven_lower
  nlinarith

/-- `0.58 ≤ TΛ X` for every `X ≥ 50`. -/
theorem TΛ_lower (X : ℕ) (hX : 50 ≤ X) : (0.58 : ℝ) ≤ TΛ X :=
  le_trans TΛ_fifty_lower (TΛ_mono hX)

/-! ## 4. The tail bound for Corollary 8.4 -/

/-- **Prime-power tail**: `TΛ Y - TΛ X ≤ 0.45` for `50 ≤ X ≤ Y`. -/
theorem tail_bound (X Y : ℕ) (hX : 50 ≤ X) (_hXY : X ≤ Y) : TΛ Y - TΛ X ≤ 0.45 := by
  have h1 : TΛ Y ≤ 1 := TΛ_le_one Y
  have h2 : (0.58 : ℝ) ≤ TΛ X := TΛ_lower X hX
  linarith


/-- The tail is in fact at most `0.42`. -/
theorem tail_bound_le_042 (X Y : ℕ) (hX : 50 ≤ X) (_hXY : X ≤ Y) : TΛ Y - TΛ X ≤ 0.42 := by
  have h1 : TΛ Y ≤ 1 := TΛ_le_one Y
  have h2 : (0.58 : ℝ) ≤ TΛ X := TΛ_lower X hX
  linarith

end LandauSiegel
