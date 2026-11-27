/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Irving, Pietro Monticone, Robby Sneiderman, Guiseppe Sorge, Terence Tao,
Yan Yablonovskiy, Yi Yuan

This file contains the part of the first Mertens theorem needed by
`LandauSiegel.Theorem5_2`, adapted from Mathlib PR #41394 at commit
`4d8a5a87c1b30ad9c7a6ce45a5c4aa6e07dd1ddc`:
https://github.com/leanprover-community/mathlib4/pull/41394

The source PR also develops abstract Mertens weights and the second and third
Mertens theorems.  Those are not needed here.  `sum_log_prime_div_sub_le` is
derived directly from `sum_prime_le`, avoiding the abstract-weight wrapper.
Its logarithmic-sum bound `Real.sum_log_le` (from Mathlib PR #43471) is now in Mathlib.
-/

module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace Mertens

open Nat hiding log log_pos
open Finset Real Chebyshev
open ArithmeticFunction hiding log
open scoped Nat.Prime

variable (N : ℕ)

/-- The von Mangoldt weight is `Λ n / n`. -/
noncomputable def vonMangoldtFun : ℕ → ℝ := fun n ↦ Λ n / n

/-- The prime weight is `log n / n` if `n` is prime and `0` otherwise. -/
noncomputable def primeFun : ℕ → ℝ := fun n ↦ if n.Prime then log n / n else 0

/-- The sum of the prime weight over `Ioc 0 N` unfolds to `∑ log p / p` over the primes `≤ N`. -/
private lemma sum_prime_eq' : ∑ n ∈ Ioc 0 N, primeFun n = ∑ p ∈ primesLE N, log p / p := by
  simp [primeFun, primesLE_eq_filter_Ioc_zero, sum_filter]

/-- The partial sum of the logarithm is equal to a weighted sum of the von Mangoldt function. -/
theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  simp_rw [← log_apply, ← vonMangoldt_mul_zeta, sum_Ioc_mul_zeta_eq_sum, ← floor_div_natCast]

lemma le_mul_sum_vonMangoldt {x : ℝ} (hx : 0 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n ≤ x * ∑ n ∈ Ioc 0 ⌊x⌋₊, vonMangoldtFun n := calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    simp [mul_sum, vonMangoldtFun]
    ring_nf
  _ ≥ _ := by
    grw [sum_log_eq_sum_mangoldt, floor_le]
    apply div_nonneg <;> linarith

/-- An upper bound for the weighted prime sum in terms of the Chebyshev function `θ`. -/
private lemma mul_sum_prime_le (x : ℝ) :
    x * ∑ n ∈ Ioc 0 ⌊x⌋₊, primeFun n ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, log n + θ x := calc
  _ = ∑ p ∈ primesLE ⌊x⌋₊, log p * (x / p) := by
    rw [sum_prime_eq', mul_sum]
    ring_nf
  _ ≤ ∑ p ∈ primesLE ⌊x⌋₊, log p * (⌊x / p⌋₊ + 1) := by
    gcongr
    exact lt_floor_add_one _ |>.le
  _ = ∑ p ∈ primesLE ⌊x⌋₊, log p * ⌊x / p⌋₊ + θ x := by
    simp [mul_add, sum_add_distrib, theta, primesLE_eq_filter_Ioc_zero]
  _ ≤ _ := by
    rw [sum_log_eq_sum_mangoldt, primesLE_eq_filter_Ioc_zero, sum_filter]
    gcongr
    split_ifs with hp
    · simp [vonMangoldt_apply_prime hp]
    positivity

/-- The partial sums of the prime weight grow at most like `log x`. -/
private lemma sum_prime_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, primeFun n ≤ log x + log 4 := by
  apply le_of_mul_le_mul_left _ (by linarith : 0 < x)
  grw [mul_sum_prime_le, theta_le_log4_mul_x (by linarith), sum_log_le' hx]
  simp [field]

/-- Mertens' first theorem, upper-bound form, from PR #41394. -/
theorem sum_log_prime_div_sub_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ p ∈ primesLE ⌊x⌋₊, log p / p - log x ≤ log 4 := by
  have h := sum_prime_le hx
  rw [sum_prime_eq'] at h
  linarith

end Mertens
