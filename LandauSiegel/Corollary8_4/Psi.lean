/-
Copyright: none claimed. Elementary proof of Chebyshev's bound `ψ x ≤ x log 4`.

# Chebyshev's bound `ψ x ≤ (log 4) x`

We prove `Chebyshev.psi x ≤ Real.log 4 * x` for all `x ≥ 0`, with no explicit
numerical verification; the proof is Chebyshev's binomial-coefficient argument
combined with strong induction on the dyadic scale.

Main steps:

* `Cor84.lcmUpto_dvd_choose_mul`: for `k ≤ N ≤ 2k` we have
  `lcm(1..N) ∣ C(N,k) * lcm(1..k)`.  The `p`-adic valuation of the left side is
  the number of exponents `i` with `k < p^i ≤ N`; each such `p^i` produces a carry in
  the addition `k + (N-k) = N` (because `k < p^i` and `N-k ≤ k < p^i`), hence
  contributes to the multiplicity of `p` in `C(N,k)` (Kummer, in the form
  `Nat.factorization_choose`).
* Taking logarithms and using `ψ n = log (lcmUpto n)` gives
  `ψ N - ψ k ≤ log C(N,k)`.
* Together with `C(2m,m) ≤ 4^m` and `C(2m+1,m+1) ≤ 4^m`, strong induction on `n`
  with the step `k = ⌈n/2⌉` yields `ψ n ≤ n log 4`.
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

open Finset
open ArithmeticFunction hiding log

namespace Cor84

/-! ### Powers and `Nat.log` -/

/-- For `p > 1` and `i ≥ 1`, `p^i ≤ n` iff `i` does not exceed the `p`-adic logarithm of `n`. -/
lemma pow_le_iff_le_log {p n i : ℕ} (hp : 1 < p) (hi : 1 ≤ i) : p ^ i ≤ n ↔ i ≤ p.log n := by
  constructor
  · exact Nat.le_log_of_pow_le hp
  · intro h
    rcases eq_or_ne n 0 with rfl | hn
    · rw [Nat.log_zero_right] at h; omega
    · exact Nat.pow_le_of_le_log hn h

/-- The number of exponents `i ∈ [1,b)` with `p^i ≤ n` equals `Nat.log p n`, provided `b` is
larger than `Nat.log p n`. -/
lemma card_filter_pow_le {p n b : ℕ} (hp : p.Prime) (hb : p.log n < b) :
    #{i ∈ Ico 1 b | p ^ i ≤ n} = p.log n := by
  have hset : (Ico 1 b).filter (fun i => p ^ i ≤ n) = Icc 1 (p.log n) := by
    ext i
    simp only [mem_filter, mem_Ico, mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨h1, (pow_le_iff_le_log hp.one_lt h1).mp h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, lt_of_le_of_lt h2 hb⟩, (pow_le_iff_le_log hp.one_lt h1).mpr h2⟩
  rw [hset, Nat.card_Icc]
  omega

/-! ### Carries and binomial coefficients -/

/-- **Kummer step.**  If `k ≤ N ≤ 2k`, the number of exponents `i ≥ 1` with `k < p^i ≤ N` is at
most the multiplicity of the prime `p` in `N.choose k`. -/
lemma card_mid_le_factorization {p k N : ℕ} (hp : p.Prime) (hkN : k ≤ N) (hN : N ≤ 2 * k) :
    #{i ∈ Ico 1 (p.log N + 1) | k < p ^ i ∧ p ^ i ≤ N} ≤ (N.choose k).factorization p := by
  rw [Nat.factorization_choose hp hkN (Nat.lt_succ_self _)]
  apply Finset.card_le_card
  intro i hi
  rw [mem_filter] at hi ⊢
  rw [mem_Ico] at hi ⊢
  obtain ⟨⟨hi1, hib⟩, hki, hiN⟩ := hi
  refine ⟨⟨hi1, hib⟩, ?_⟩
  have h1 : k % p ^ i = k := Nat.mod_eq_of_lt hki
  have h2 : (N - k) % p ^ i = N - k := by
    apply Nat.mod_eq_of_lt
    have : N - k ≤ k := by omega
    omega
  rw [h1, h2, Nat.add_sub_of_le hkN]
  exact hiN

/-- Splitting the exponents by whether `p^i ≤ k`: the `p`-adic logarithm of `N` is at most the
`p`-adic logarithm of `k` plus the number of prime powers `p^i` in `(k,N]`. -/
lemma log_le_log_add_card_mid {p k N : ℕ} (hp : p.Prime) (hkN : k ≤ N) :
    p.log N ≤ p.log k + #{i ∈ Ico 1 (p.log N + 1) | k < p ^ i ∧ p ^ i ≤ N} := by
  have hmono : p.log k ≤ p.log N := Nat.log_mono_right hkN
  have hA : #{i ∈ Ico 1 (p.log N + 1) | p ^ i ≤ N} = p.log N :=
    card_filter_pow_le hp (Nat.lt_succ_self _)
  have hB : #{i ∈ Ico 1 (p.log N + 1) | p ^ i ≤ k} = p.log k :=
    card_filter_pow_le hp (by omega)
  have hEq : (Ico 1 (p.log N + 1)).filter (fun i => p ^ i ≤ N)
      = (Ico 1 (p.log N + 1)).filter (fun i => p ^ i ≤ k)
        ∪ (Ico 1 (p.log N + 1)).filter (fun i => k < p ^ i ∧ p ^ i ≤ N) := by
    rw [← Finset.filter_or]
    refine Finset.filter_congr ?_
    intro i _
    constructor
    · intro h
      rcases lt_or_ge k (p ^ i) with h' | h'
      · exact Or.inr ⟨h', h⟩
      · exact Or.inl h'
    · rintro (h | ⟨_, h⟩)
      · exact h.trans hkN
      · exact h
  calc p.log N = ((Ico 1 (p.log N + 1)).filter (fun i => p ^ i ≤ N)).card := hA.symm
    _ = _ := by rw [hEq]
    _ ≤ _ := Finset.card_union_le _ _
    _ = p.log k + _ := by rw [hB]

/-! ### Divisibility of `lcm(1..N)` -/

/-- **Chebyshev's divisibility.**  For `k ≤ N ≤ 2k`, `lcm(1..N)` divides `C(N,k) * lcm(1..k)`. -/
lemma lcmUpto_dvd_choose_mul {k N : ℕ} (hkN : k ≤ N) (hN : N ≤ 2 * k) :
    Nat.lcmUpto N ∣ N.choose k * Nat.lcmUpto k := by
  rw [← Nat.factorization_le_iff_dvd (Nat.lcmUpto_ne_zero N)
    (Nat.mul_ne_zero (Nat.choose_pos hkN).ne' (Nat.lcmUpto_ne_zero k))]
  intro p
  by_cases hp : p.Prime
  · have h1 : (N.choose k * Nat.lcmUpto k).factorization p
        = (N.choose k).factorization p + (Nat.lcmUpto k).factorization p := by
      rw [Nat.factorization_mul (Nat.choose_pos hkN).ne' (Nat.lcmUpto_ne_zero k),
        Finsupp.coe_add, Pi.add_apply]
    rw [h1, Nat.factorization_lcmUpto N hp, Nat.factorization_lcmUpto k hp]
    have h2 := card_mid_le_factorization hp hkN hN
    have h3 := log_le_log_add_card_mid hp hkN
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

/-- **Key estimate.**  For `k ≤ N ≤ 2k`, `ψ N - ψ k ≤ log (N.choose k)`. -/
lemma psi_sub_psi_le_log_choose {k N : ℕ} (hkN : k ≤ N) (hN : N ≤ 2 * k) :
    Chebyshev.psi (N : ℝ) - Chebyshev.psi (k : ℝ) ≤ Real.log ((N.choose k : ℕ) : ℝ) := by
  have hdvd : Nat.lcmUpto N ∣ N.choose k * Nat.lcmUpto k := lcmUpto_dvd_choose_mul hkN hN
  have hpos : (0 : ℝ) < (Nat.lcmUpto N : ℝ) := by exact_mod_cast Nat.lcmUpto_pos N
  have hCpos : (0 : ℝ) < ((N.choose k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos hkN
  have hlcmpos : (0 : ℝ) < (Nat.lcmUpto k : ℝ) := by exact_mod_cast Nat.lcmUpto_pos k
  have hle : (Nat.lcmUpto N : ℝ) ≤ ((N.choose k * Nat.lcmUpto k : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (Nat.choose_pos hkN) (Nat.lcmUpto_pos k)) hdvd
  have hlog := Real.log_le_log hpos hle
  rw [Nat.cast_mul, Real.log_mul hCpos.ne' hlcmpos.ne'] at hlog
  rw [Chebyshev.psi_eq_log_lcmUpto, Chebyshev.psi_eq_log_lcmUpto]
  linarith

/-! ### Two elementary binomial bounds -/

/-- Binomial coefficients increase up to the middle. -/
lemma choose_le_choose_succ {n k : ℕ} (h : k + 1 ≤ n - k) : n.choose k ≤ n.choose (k + 1) := by
  have h1 : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) := Nat.choose_succ_right_eq n k
  have h2 : n.choose k * (k + 1) ≤ n.choose (k + 1) * (k + 1) := by
    rw [h1]
    exact Nat.mul_le_mul_left _ h
  exact Nat.le_of_mul_le_mul_right h2 (Nat.succ_pos k)

/-- Binomial coefficients decrease after the middle. -/
lemma choose_succ_le_choose {n k : ℕ} (h : n - k ≤ k + 1) : n.choose (k + 1) ≤ n.choose k := by
  have h1 : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) := Nat.choose_succ_right_eq n k
  have h2 : n.choose k * (n - k) ≤ n.choose k * (k + 1) := Nat.mul_le_mul_left _ h
  have h3 : n.choose (k + 1) * (k + 1) ≤ n.choose k * (k + 1) := by
    rw [h1]; exact h2
  exact Nat.le_of_mul_le_mul_right h3 (Nat.succ_pos k)

/-- `C(2m+1,m) ≤ 4^m`. -/
lemma choose_odd_middle_le_four_pow (m : ℕ) : (2 * m + 1).choose m ≤ 4 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hPascal : (2 * (m + 1) + 1).choose (m + 1)
        = (2 * m + 2).choose m + (2 * m + 2).choose (m + 1) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by ring, Nat.choose_succ_succ]
    have hA : (2 * m + 2).choose (m + 1) = 2 * (2 * m + 1).choose m := by
      rw [show 2 * m + 2 = (2 * m + 1) + 1 by ring, Nat.choose_succ_succ, Nat.choose_symm_half m]
      ring
    have hB : (2 * m + 2).choose m ≤ 2 * (2 * m + 1).choose m := by
      have hsym : (2 * m + 2).choose m = (2 * m + 2).choose (m + 2) := by
        rw [← Nat.choose_symm (show m ≤ 2 * m + 2 by omega)]
        congr 1
        omega
      have hpascal : (2 * m + 2).choose (m + 2)
          = (2 * m + 1).choose (m + 1) + (2 * m + 1).choose (m + 2) := by
        rw [show 2 * m + 2 = (2 * m + 1) + 1 by ring,
          show m + 2 = (m + 1) + 1 by ring, Nat.choose_succ_succ]
      have hdec : (2 * m + 1).choose (m + 2) ≤ (2 * m + 1).choose (m + 1) :=
        choose_succ_le_choose (by show 2 * m + 1 - (m + 1) ≤ (m + 1) + 1; omega)
      have hhalf : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := Nat.choose_symm_half m
      rw [hsym, hpascal, hhalf]
      calc (2 * m + 1).choose m + (2 * m + 1).choose (m + 2)
          ≤ (2 * m + 1).choose m + (2 * m + 1).choose m :=
            Nat.add_le_add_left (hdec.trans hhalf.le) _
        _ = 2 * (2 * m + 1).choose m := by ring
    rw [hPascal, hA, pow_succ]
    omega

/-- `log C(2m,m) ≤ m log 4`. -/
lemma log_choose_even_le (m : ℕ) :
    Real.log (((2 * m).choose m : ℕ) : ℝ) ≤ m * Real.log 4 := by
  have h1 : (((2 * m).choose m : ℕ) : ℝ) ≤ (4 : ℝ) ^ m := by
    have h2 : (2 * m).choose m ≤ 4 ^ m := Nat.centralBinom_le_four_pow m
    exact_mod_cast h2
  have hpos : (0 : ℝ) < (((2 * m).choose m : ℕ) : ℝ) := by
    have := Nat.choose_pos (show m ≤ 2 * m by omega)
    exact_mod_cast this
  calc Real.log (((2 * m).choose m : ℕ) : ℝ) ≤ Real.log ((4 : ℝ) ^ m) :=
        Real.log_le_log hpos h1
    _ = m * Real.log 4 := Real.log_pow 4 m

/-- `log C(2m+1,m+1) ≤ m log 4`. -/
lemma log_choose_odd_le (m : ℕ) :
    Real.log (((2 * m + 1).choose (m + 1) : ℕ) : ℝ) ≤ m * Real.log 4 := by
  have heq : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := Nat.choose_symm_half m
  have h1 : (((2 * m + 1).choose (m + 1) : ℕ) : ℝ) ≤ (4 : ℝ) ^ m := by
    rw [heq]
    exact_mod_cast choose_odd_middle_le_four_pow m
  have hpos : (0 : ℝ) < (((2 * m + 1).choose (m + 1) : ℕ) : ℝ) := by
    have h2 : 0 < (2 * m + 1).choose (m + 1) := Nat.choose_pos (show m + 1 ≤ 2 * m + 1 by omega)
    exact_mod_cast h2
  calc Real.log (((2 * m + 1).choose (m + 1) : ℕ) : ℝ) ≤ Real.log ((4 : ℝ) ^ m) :=
        Real.log_le_log hpos h1
    _ = m * Real.log 4 := Real.log_pow 4 m

/-! ### The induction -/

/-- **Chebyshev's bound for natural arguments**: `ψ n ≤ n log 4`.

Strong induction on `n`, using the step `k = ⌈n/2⌉`:
`ψ n ≤ ψ k + log C(n,k)` with `C(n,k) ≤ 4^(n-k)`. -/
theorem psi_nat_le (n : ℕ) : Chebyshev.psi (n : ℝ) ≤ Real.log 4 * n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with hsmall | hbig
    · interval_cases n
      · simp
      · simp
        positivity
    · rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
      · -- n = 2m, step k = m
        subst hm
        have hsub := psi_sub_psi_le_log_choose (k := m) (N := m + m) (by omega) (by omega)
        have hlog := log_choose_even_le m
        have hih := ih m (by omega)
        have hlogC : Real.log (((m + m).choose m : ℕ) : ℝ) = Real.log (((2 * m).choose m : ℕ) : ℝ) := by
          rw [two_mul]
        rw [hlogC] at hsub
        have hcast : Real.log 4 * ((m + m : ℕ) : ℝ) = Real.log 4 * (m : ℝ) + m * Real.log 4 := by
          push_cast
          ring
        rw [hcast]
        linarith
      · -- n = 2m+1, step k = m+1
        subst hm
        have hsub := psi_sub_psi_le_log_choose (k := m + 1) (N := 2 * m + 1) (by omega) (by omega)
        have hlog := log_choose_odd_le m
        have hih := ih (m + 1) (by omega)
        have hcast : Real.log 4 * ((2 * m + 1 : ℕ) : ℝ) = Real.log 4 * ((m : ℝ) + 1) + m * Real.log 4 := by
          push_cast
          ring
        rw [hcast]
        push_cast at hsub hih ⊢
        linarith

/-- **Chebyshev's bound**: `ψ x ≤ x log 4` for all `x ≥ 0`. -/
theorem psi_le_log4_mul_x {x : ℝ} (hx : 0 ≤ x) : Chebyshev.psi x ≤ Real.log 4 * x := by
  rw [Chebyshev.psi_eq_psi_coe_floor]
  refine (psi_nat_le ⌊x⌋₊).trans ?_
  exact mul_le_mul_of_nonneg_left (Nat.floor_le hx) (Real.log_nonneg (by norm_num))

/-- Chebyshev's bound `ψ X ≤ X log 4` for every natural `X ≥ 50`
(no hypothesis beyond the stated one is used). -/
theorem psi_le_log4 {X : ℕ} (hX : 50 ≤ X) : Chebyshev.psi (X : ℝ) ≤ Real.log 4 * X := by
  have _ := hX
  exact psi_nat_le X

end Cor84
