/-
Corollary 8.4 (`mxy-cor`) of
  Blomer--Green--Pascadi--Pratt--Silberman--Tao,
  "The log-product formula method and Landau--Siegel zeros".

Statement (source, near line 1547): for `50 ≤ x ≤ y` (not necessarily integers),
`m(x) - m(y) ≤ 2`, where `m(x) = ∑_{p ≤ x} log p / p - log x`.

Factorial and von Mangoldt estimates. The Chebyshev bound is supplied
at the final assembly, while the prime-power tail is controlled separately.
-/
module

public import LandauSiegel.Theorem5_2
public import LandauSiegel.Corollary8_4.LogSum

@[expose] public section

set_option maxHeartbeats 1000000

open scoped BigOperators
open Finset

namespace LandauSiegel

/-! ## 1. A lower bound for the logarithm of a factorial -/

/-- `N log N - N ≤ ∑_{n ≤ N} log n`, from `∫_1^N log = N log N - N + 1`. -/
theorem sum_log_ge (N : ℕ) (_hN : 1 ≤ N) :
    (N : ℝ) * Real.log N - N ≤ ∑ n ∈ Ioc 0 N, Real.log n :=
  Cor84LogSum.le_sum_log_nat N

/-! ## 2. Sharpened Mertens upper bound -/

/-- Multiplication form: for `x ≥ 1`, `x ∑_{p ≤ x} log p / p ≤ (∑_{n ≤ x} log n) + θ x`. -/
theorem mul_primeSum_le (x : ℝ) (hx : 1 ≤ x) :
    x * primeSum (fun p => Real.log p / p) ⌊x⌋₊ ≤
      (∑ n ∈ Ioc 0 ⌊x⌋₊, Real.log n) + Chebyshev.theta x := by
  have hx0 : (0 : ℝ) < x := by linarith
  set N := ⌊x⌋₊ with hN
  have hL : x * primeSum (fun p => Real.log p / p) N
      = ∑ p ∈ (Ioc 0 N).filter Nat.Prime, Real.log (p : ℝ) * (x / (p : ℝ)) := by
    rw [primeSum, ← Nat.primesLE_eq_filter_range, ← Nat.primesLE_eq_filter_Ioc_zero, mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp0 : (0 : ℝ) < (p : ℝ) := by
      have : 0 < p := (mem_filter.mp hp).2.pos
      exact_mod_cast this
    field_simp
  rw [hL]
  have hstep : ∑ p ∈ (Ioc 0 N).filter Nat.Prime, Real.log (p : ℝ) * (x / (p : ℝ))
      ≤ ∑ p ∈ (Ioc 0 N).filter Nat.Prime,
          Real.log (p : ℝ) * ((⌊x / (p : ℝ)⌋₊ : ℝ) + 1) := by
    apply Finset.sum_le_sum
    intro p hp
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    have hp0 : (0 : ℝ) < (p : ℝ) := by
      have : 0 < p := (mem_filter.mp hp).2.pos
      exact_mod_cast this
    apply mul_le_mul_of_nonneg_left _ hlog
    have := Nat.lt_floor_add_one (x / (p : ℝ))
    linarith
  refine le_trans hstep ?_
  have hsplit' : ∑ p ∈ (Ioc 0 N).filter Nat.Prime,
        Real.log (p : ℝ) * ((⌊x / (p : ℝ)⌋₊ : ℝ) + 1)
      = (∑ p ∈ (Ioc 0 N).filter Nat.Prime, Real.log (p : ℝ) * (⌊x / (p : ℝ)⌋₊ : ℝ))
        + ∑ p ∈ (Ioc 0 N).filter Nat.Prime, Real.log (p : ℝ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  rw [hsplit']
  have hsplit : ∑ p ∈ (Ioc 0 N).filter Nat.Prime, Real.log (p : ℝ) = Chebyshev.theta x := by
    rw [← Nat.primesLE_eq_filter_Ioc_zero, ← Chebyshev.theta_eq_sum_primesLE_log, hN,
      ← Chebyshev.theta_eq_theta_coe_floor]
  have hsub : ∑ p ∈ (Ioc 0 N).filter Nat.Prime, Real.log (p : ℝ) * (⌊x / (p : ℝ)⌋₊ : ℝ)
      ≤ ∑ n ∈ Ioc 0 N, Real.log (n : ℝ) := by
    have h1 : ∑ p ∈ (Ioc 0 N).filter Nat.Prime, Real.log (p : ℝ) * (⌊x / (p : ℝ)⌋₊ : ℝ)
        ≤ ∑ d ∈ Ioc 0 N,
            ArithmeticFunction.vonMangoldt d * (⌊x / (d : ℝ)⌋₊ : ℝ) := by
      rw [Finset.sum_congr rfl (g := fun p : ℕ =>
        ArithmeticFunction.vonMangoldt p * (⌊x / (p : ℝ)⌋₊ : ℝ)) ?_]
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun d _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
      · intro p hp
        rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2]
    have h2 : ∑ d ∈ Ioc 0 N,
        ArithmeticFunction.vonMangoldt d * (⌊x / (d : ℝ)⌋₊ : ℝ) = ∑ n ∈ Ioc 0 N, Real.log (n : ℝ) := by
      have hmain := Mertens.sum_log_eq_sum_mangoldt (x := x)
      rw [← hN] at hmain
      exact hmain.symm
    linarith
  rw [hsplit]
  linarith

/-- Sharpened Mertens upper bound:
`∑_{p ≤ x} log p/p - log x ≤ log 4 - 1 + (log x + 1)/x`. -/
theorem mertens_sharp {x : ℝ} (hx : 1 ≤ x) :
    primeSum (fun p => Real.log p / p) ⌊x⌋₊ ≤
      Real.log x - 1 + (Real.log x + 1) / x + Real.log 4 := by
  have h1 := mul_primeSum_le x hx
  have h2 : ∑ n ∈ Ioc 0 ⌊x⌋₊, Real.log n ≤ x * Real.log x - x + Real.log x + 1 :=
    Real.sum_log_le hx
  have h3 : Chebyshev.theta x ≤ Real.log 4 * x :=
    Chebyshev.theta_le_log4_mul_x (le_trans zero_le_one hx)
  have hx0 : (0 : ℝ) < x := by linarith
  have hxne : x ≠ 0 := ne_of_gt hx0
  have hkey : x * (Real.log x - 1 + (Real.log x + 1) / x + Real.log 4)
      = x * Real.log x - x + (Real.log x + 1) + x * Real.log 4 := by
    field_simp
  have : x * primeSum (fun p => Real.log p / p) ⌊x⌋₊
      ≤ x * (Real.log x - 1 + (Real.log x + 1) / x + Real.log 4) := by
    rw [hkey]; linarith
  exact le_of_mul_le_mul_left this hx0

/-! ## 3. The von Mangoldt sum `A(N) = ∑_{n ≤ N} Λ(n)/n` -/

/-- `A(N) = ∑_{n ≤ N} Λ(n)/n`. -/
noncomputable def AΛ (N : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d / d

/-- `P(N) = ∑_{p ≤ N} log p / p`, the prime sum (`LandauSiegel.primeSum`). -/
noncomputable def PΛ (N : ℕ) : ℝ := primeSum (fun p => Real.log p / p) N

/-- `T(N) = A(N) - P(N)`, the prime-power part `∑_{k ≥ 2} ∑_{p^k ≤ N} log p / p^k`. -/
noncomputable def TΛ (N : ℕ) : ℝ := AΛ N - PΛ N

theorem primeSum_le_AΛ (N : ℕ) : PΛ N ≤ AΛ N := by
  have h1 : PΛ N = ∑ p ∈ (Ioc 0 N).filter Nat.Prime, ArithmeticFunction.vonMangoldt p / p := by
    rw [PΛ, primeSum, ← Nat.primesLE_eq_filter_range, ← Nat.primesLE_eq_filter_Ioc_zero]
    exact Finset.sum_congr rfl fun p hp => by
      rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2]
  rw [h1, AΛ]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun d _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))

theorem TΛ_nonneg (N : ℕ) : 0 ≤ TΛ N := by
  rw [TΛ]; linarith [primeSum_le_AΛ N]

/-- Lower bound `log N - 1 ≤ A(N)`, from `log (N!) ≥ N log N - N`. -/
theorem AΛ_ge_log (N : ℕ) (hN : 1 ≤ N) : Real.log N - 1 ≤ AΛ N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h1 : ∑ n ∈ Ioc 0 N, Real.log (n : ℝ)
      ≤ (N : ℝ) * AΛ N := by
    have hmain := Mertens.sum_log_eq_sum_mangoldt (x := (N : ℝ))
    rw [Nat.floor_natCast] at hmain
    rw [hmain, AΛ, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    simp only [mem_Ioc] at hd
    have heq : (N : ℝ) * (ArithmeticFunction.vonMangoldt d / (d : ℝ))
        = ArithmeticFunction.vonMangoldt d * ((N : ℝ) / (d : ℝ)) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity))
      ArithmeticFunction.vonMangoldt_nonneg
  have h2 := sum_log_ge N hN
  have h3 : (N : ℝ) * Real.log N - N ≤ (N : ℝ) * AΛ N := le_trans h2 h1
  have h4 : (N : ℝ) * (Real.log N - 1) ≤ (N : ℝ) * AΛ N := by nlinarith [h3]
  have h5 := le_of_mul_le_mul_left h4 hNpos
  linarith

/-- Upper bound `A(N) ≤ log N - 1 + (log N + 1)/N + ψ(N)/N`, from the floor identity. -/
theorem AΛ_le (N : ℕ) (hN : 1 ≤ N) :
    AΛ N ≤ Real.log N - 1 + (Real.log N + 1) / N + Chebyshev.psi (N : ℝ) / N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hmain := Mertens.sum_log_eq_sum_mangoldt (x := (N : ℝ))
  rw [Nat.floor_natCast] at hmain
  have hstep : (N : ℝ) * AΛ N ≤ (∑ n ∈ Ioc 0 N, Real.log (n : ℝ)) + Chebyshev.psi (N : ℝ) := by
    have hexp : (N : ℝ) * AΛ N
        = ∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d * ((N : ℝ) / (d : ℝ)) := by
      rw [AΛ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by ring
    rw [hexp, hmain]
    calc ∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d * ((N : ℝ) / (d : ℝ))
        ≤ ∑ d ∈ Ioc 0 N,
            ArithmeticFunction.vonMangoldt d * ((⌊(N : ℝ) / (d : ℝ)⌋₊ : ℝ) + 1) := by
          apply Finset.sum_le_sum
          intro d hd
          simp only [mem_Ioc] at hd
          have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
          have : (N : ℝ) / (d : ℝ) ≤ (⌊(N : ℝ) / (d : ℝ)⌋₊ : ℝ) + 1 := by
            have := Nat.lt_floor_add_one ((N : ℝ) / (d : ℝ))
            linarith
          exact mul_le_mul_of_nonneg_left this ArithmeticFunction.vonMangoldt_nonneg
      _ = (∑ d ∈ Ioc 0 N,
            ArithmeticFunction.vonMangoldt d * (⌊(N : ℝ) / (d : ℝ)⌋₊ : ℝ))
          + ∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun d _ => by ring
      _ = _ + Chebyshev.psi (N : ℝ) := by
          congr 1
          rw [Chebyshev.psi_eq_psi_coe_floor]
          simp [Chebyshev.psi]
  have h2 : ∑ n ∈ Ioc 0 N, Real.log (n : ℝ) ≤ (N : ℝ) * Real.log N - N + Real.log N + 1 := by
    have := Real.sum_log_le (x := (N : ℝ)) (by exact_mod_cast hN)
    rwa [Nat.floor_natCast] at this
  have hkey : (N : ℝ) * (Real.log N - 1 + (Real.log N + 1) / N + Chebyshev.psi (N : ℝ) / N)
      = (N : ℝ) * Real.log N - N + (Real.log N + 1) + Chebyshev.psi (N : ℝ) := by
    field_simp
  refine le_of_mul_le_mul_left ?_ hNpos
  rw [hkey]
  linarith [hstep, h2]

/-- The bound `(log X + 1)/X ≤ 1/10` for `X ≥ 50`. -/
theorem log_add_one_div_le {X : ℕ} (hX : 50 ≤ X) :
    (Real.log X + 1) / X ≤ 1 / 10 := by
  have hXreal : (50 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  -- `log 50 ≤ 4`
  have hexp4 : (50 : ℝ) ≤ Real.exp 4 := by
    have h4 : Real.exp (4 : ℝ) = (Real.exp 1) ^ 4 := by
      rw [Real.exp_one_pow]; norm_num
    have h5 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have h6 : (50 : ℝ) ≤ (2.7182818283 : ℝ) ^ 4 := by norm_num
    rw [h4]
    have h7 : (2.7182818283 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := by gcongr
    exact le_trans h6 h7
  have hlog50 : Real.log 50 ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    exact hexp4
  -- `log X ≤ log 50 + (X - 50)/50`
  have hsplit : Real.log (X : ℝ) ≤ 4 + ((X : ℝ) - 50) / 50 := by
    have hmul : Real.log 50 + Real.log ((X : ℝ) / 50) = Real.log (X : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      field_simp
    have h2 : Real.log ((X : ℝ) / 50) ≤ (X : ℝ) / 50 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    linarith
  have h3 : (Real.log (X : ℝ) + 1) / (X : ℝ) ≤ ((4 : ℝ) + ((X : ℝ) - 50) / 50 + 1) / (X : ℝ) := by
    gcongr
  have h4 : ((4 : ℝ) + ((X : ℝ) - 50) / 50 + 1) / (X : ℝ) = 4 / (X : ℝ) + 1 / 50 := by
    field_simp; ring
  have h5 : 4 / (X : ℝ) ≤ 4 / 50 := by
    gcongr
  rw [h4] at h3
  linarith

theorem AΛ_le_of_psi_bound (H : ∀ X : ℕ, 50 ≤ X → Chebyshev.psi (X : ℝ) ≤ Real.log 4 * X)
    {X : ℕ} (hX : 50 ≤ X) :
    AΛ X ≤ Real.log X - 1 + (Real.log X + 1) / X + Real.log 4 := by
  have h1 := AΛ_le X (by omega)
  have h2 := H X hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have h3 : Chebyshev.psi (X : ℝ) / X ≤ Real.log 4 := by
    rw [div_le_iff₀ hXpos]; linarith
  linarith

end LandauSiegel
