/-
# Theorem 8.2 (`tenth`) of Blomer--Green--Pascadi--Pratt--Silberman--Tao

*The log-product formula method and Landau--Siegel zeros*, Section "No tenth
discriminant": if `-d` is a negative fundamental discriminant of class number one
then `d < 50000`.

The formalization follows the paper's proof:

* class number one forces `d` prime (Gauss genus theory,
  `genus_theory`);
* the partition of the primes `p ≤ N` into inert, split and the bad prime `d`
  gives `prime-id` (`primeSum_split_eq` below);
* Theorem 5.2 bounds the inert sum, Proposition 8.5 the split sum and Corollary
  8.4 the Mertens term, giving `left-opt-2` (`left_opt_two` below);
* with `N = ⌈exp(s/π)⌉` and `s = √d` this gives `F s ≥ -π/s (δ + δ²/4) > -1/10`
  (`F_ge_neg`), while `F` is decreasing on `[√50000, ∞)` (`F_le_Fzero`) and
  `F (√50000) < -1/10` (`F_zero_lt`), a contradiction.

All mathematical inputs are proved:

* `corollary_8_4` (`mxy-cor`) is assembled unconditionally in
  `LandauSiegel.Corollary8_4.Complete`;
* Proposition 8.5 (`split-prime-upper-alt`) is proved in
  `LandauSiegel.Prop85.Complete`.

No axioms beyond the standard foundational ones are introduced.
-/
module

public import LandauSiegel.Theorem5_2
public import LandauSiegel.Theorem8_2.Basic
public import LandauSiegel.Theorem8_2.GenusEven
public import LandauSiegel.Theorem8_2.Tail
public import LandauSiegel.Prop85.Complete
public import LandauSiegel.Corollary8_4.Complete

@[expose] public section

set_option maxHeartbeats 1000000

open scoped BigOperators
open Finset

namespace LandauSiegel
namespace Theorem8_2

open Theorem5_2

/-! ## Proposition 8.5 and the Mertens/sector argument -/

/-- **Corollary 8.4** (`mxy-cor`): `m(x) - m(y) ≤ 2` for `50 ≤ x ≤ y`.

This is proved in `LandauSiegel.Corollary8_4.Complete` from the exact Chebyshev
bound and the prime-power-tail estimate. -/
theorem corollary_8_4 {x y : ℝ} (hx : 50 ≤ x) (hxy : x ≤ y) :
    mfun x - mfun y ≤ 2 :=
  LandauSiegel.corollary_8_4_unconditional x y hx hxy

/-- **Proposition 8.5** (`split-prime-upper-alt`): for `d ≡ 3 (mod 4)` squarefree
with `d ≥ 163` and class number one, the split primes contribute at most
`π log²N / (4√d)`.

The hypotheses are those of the source verbatim, in particular `163 ≤ d`; the
only caller (`left_opt_two`, which has `50000 ≤ d`) supplies it by `omega`. -/
theorem proposition_8_5 {d : ℕ} (hd : 163 ≤ d) (hmod : d % 4 = 3) (hsq : Squarefree d)
    (hc : HasClassNumberOne d) (N : ℕ) :
    splitSum (-(d : ℤ)) N ≤ Real.pi * (Real.log (N : ℝ)) ^ 2 / (4 * Real.sqrt d) :=
  LandauSiegel.Prop85.proposition_8_5 hd hmod hsq hc N

/-- **Gauss genus theory** for negative fundamental discriminants: if `-d` is a
fundamental discriminant and `ℚ(√-d)` has class number one, then `d` is prime or
`d ≤ 8` (the exceptional discriminants `-4`, `-8`).

Genus theory gives `h(-d) ≥ 2^(r-1)` where `r` is the number of distinct prime
divisors of `d`, so `h = 1` forces `r = 1`, i.e. `d = 4`, `d = 8` or `d` prime. -/
theorem genus_theory {d : ℕ} (hD : IsFundamentalDiscriminant (-(d : ℤ)))
    (hc : HasClassNumberOne d) : d.Prime ∨ d ≤ 8 :=
  genus_theory_even hD hc

/-! ## The bad prime: `(D/p) = 0` only for `p = d` -/

/-- `-d` is odd when `d` is odd. -/
lemma not_even_neg_natCast {d : ℕ} (hdodd : Odd d) : ¬ Even (-(d : ℤ)) := by
  rintro ⟨k, hk⟩
  obtain ⟨m, hm⟩ := hdodd
  have hm' : (d : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
  omega

/-- At `p = 2`, the Kronecker symbol of `-d` is `±1` when `d` is odd. -/
lemma kroneckerPrime_neg_two {d : ℕ} (hdodd : Odd d) :
    kroneckerPrime (-(d : ℤ)) 2 = 1 ∨ kroneckerPrime (-(d : ℤ)) 2 = -1 := by
  have hne : ¬ Even (-(d : ℤ)) := not_even_neg_natCast hdodd
  rw [kroneckerPrime, if_pos rfl, if_neg hne]
  split <;> simp

/-- The Kronecker symbol of `-d` vanishes exactly at the bad prime `d`. -/
lemma kroneckerPrime_neg_prime_zero {d : ℕ} (hdodd : Odd d) (hdp : d.Prime) {p : ℕ}
    (hpp : p.Prime) : kroneckerPrime (-(d : ℤ)) p = 0 ↔ p = d := by
  rcases eq_or_ne p 2 with hp2 | hp2
  · subst hp2
    have hne : ¬ Even (-(d : ℤ)) := not_even_neg_natCast hdodd
    have hd2 : ¬ (2 = d) := by
      rintro rfl
      exact hne ⟨-1, by norm_num⟩
    rw [kroneckerPrime, if_pos rfl, if_neg hne]
    split <;> simp [hd2]
  · haveI : Fact p.Prime := ⟨hpp⟩
    rw [Theorem5_2.Frob.kroneckerPrime_eq_legendreSym hpp hp2, legendreSym.eq_zero_iff,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · intro h
      have h' : (p : ℤ) ∣ (d : ℤ) := (dvd_neg.mp h)
      have h'' : p ∣ d := by exact_mod_cast h'
      exact ((hdp.dvd_iff_eq hpp.ne_one).mp h'').symm
    · intro h
      subst h
      exact ⟨-1, by ring⟩

/-- For a prime `p ≠ d`, the Kronecker symbol of `-d` is `±1`. -/
lemma kroneckerPrime_neg_prime_ne_zero {d : ℕ} (hdodd : Odd d) (hdp : d.Prime) {p : ℕ}
    (hpp : p.Prime) (hpd : p ≠ d) :
    kroneckerPrime (-(d : ℤ)) p = 1 ∨ kroneckerPrime (-(d : ℤ)) p = -1 := by
  rcases eq_or_ne p 2 with hp2 | hp2
  · subst hp2; exact kroneckerPrime_neg_two hdodd
  · haveI : Fact p.Prime := ⟨hpp⟩
    have hz : kroneckerPrime (-(d : ℤ)) p ≠ 0 := by
      intro h0
      exact hpd ((kroneckerPrime_neg_prime_zero hdodd hdp hpp).mp h0)
    rw [Theorem5_2.Frob.kroneckerPrime_eq_legendreSym hpp hp2] at hz ⊢
    refine legendreSym.eq_one_or_neg_one p (a := -(d : ℤ)) ?_
    intro h0
    exact hz ((legendreSym.eq_zero_iff p (-(d : ℤ))).mpr h0)

/-- **`prime-id`**: the primes up to `N` split into inert, split and the bad prime
`d`, giving `inertSum + splitSum + log d / d = ∑_{p ≤ N} log p / p`. -/
theorem primeSum_split_eq {d : ℕ} (hdodd : Odd d) (hdp : d.Prime) {N : ℕ} (hdN : d ≤ N) :
    primeSum (fun p => Real.log p / p) N
      = inertSum (-(d : ℤ)) N + splitSum (-(d : ℤ)) N + Real.log d / d := by
  classical
  set S := (range (N + 1)).filter Nat.Prime with hS
  have hdS : d ∈ S := by
    simp only [hS, mem_filter, mem_range]
    exact ⟨Nat.lt_succ_of_le hdN, hdp⟩
  have key : ∀ p ∈ S, Real.log p / p
      = (if kroneckerPrime (-(d : ℤ)) p = -1 then Real.log p / p else 0)
        + ((if kroneckerPrime (-(d : ℤ)) p = 1 then Real.log p / p else 0)
        + (if p = d then Real.log p / p else 0)) := by
    intro p hp
    have hpp : p.Prime := (mem_filter.mp hp).2
    by_cases hpd : p = d
    · subst hpd
      have h0 : kroneckerPrime (-(p : ℤ)) p = 0 :=
        (kroneckerPrime_neg_prime_zero hdodd hdp hpp).mpr rfl
      simp [h0]
    · rcases kroneckerPrime_neg_prime_ne_zero hdodd hdp hpp hpd with h | h <;> simp [h, hpd]
  calc primeSum (fun p => Real.log p / p) N
      = ∑ p ∈ S, Real.log p / p := by rw [primeSum, hS]
    _ = ∑ p ∈ S, ((if kroneckerPrime (-(d : ℤ)) p = -1 then Real.log p / p else 0)
          + ((if kroneckerPrime (-(d : ℤ)) p = 1 then Real.log p / p else 0)
          + (if p = d then Real.log p / p else 0))) := sum_congr rfl key
    _ = (∑ p ∈ S, if kroneckerPrime (-(d : ℤ)) p = -1 then Real.log p / p else 0)
          + (∑ p ∈ S, if kroneckerPrime (-(d : ℤ)) p = 1 then Real.log p / p else 0)
          + (∑ p ∈ S, if p = d then Real.log p / p else 0) := by
        rw [sum_add_distrib, sum_add_distrib]
        abel
    _ = inertSum (-(d : ℤ)) N + splitSum (-(d : ℤ)) N + Real.log d / d := by
        have h1 : (∑ p ∈ S, if kroneckerPrime (-(d : ℤ)) p = -1 then Real.log p / p else 0)
            = inertSum (-(d : ℤ)) N := by rw [inertSum, primeSum, hS]
        have h2 : (∑ p ∈ S, if kroneckerPrime (-(d : ℤ)) p = 1 then Real.log p / p else 0)
            = splitSum (-(d : ℤ)) N := by rw [splitSum, primeSum, hS]
        have h3 : (∑ p ∈ S, if p = d then Real.log p / p else 0) = Real.log d / d := by
          rw [sum_ite_eq']
          simp [hdS]
        rw [h1, h2, h3]

/-! ## Step 1: `left-opt-2` -/

/-- The explicit form of `mainBound` (Theorem 5.2) at the imaginary quadratic
discriminant `-d`. -/
lemma mainBound_neg (d N : ℕ) :
    mainBound (-(d : ℤ)) N
      = 1 / 2 * Real.log (N : ℝ) + 1 / 2 * Real.log (Real.sqrt (d : ℝ))
        + Real.log (Real.log (N : ℝ)) + Real.log 13
        + Aparam (Real.log (N : ℝ)) + Bparam (Real.sqrt (d : ℝ)) (Real.log (N : ℝ))
        + mfun (13 * Real.log (N : ℝ) / 2) := by
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have habs : absD (-(d : ℤ)) = (d : ℝ) := by simp [absD]
  simp only [mainBound, explicitRemainder, habs, Real.log_sqrt hd0]
  ring

/-- `mfun` at a natural number. -/
lemma mfun_natCast (N : ℕ) :
    mfun (N : ℝ) = primeSum (fun p => Real.log p / p) N - Real.log (N : ℝ) := by
  simp [mfun]

/-- All primes above `10` satisfy `13t/2 ≤ exp t`. -/
lemma thirteen_mul_le_exp {t : ℝ} (ht : 10 ≤ t) : 13 * t / 2 ≤ Real.exp t := by
  have h0 : (0 : ℝ) ≤ t := by linarith
  have h1 : t ^ 3 / (Nat.factorial 3) ≤ Real.exp t := Real.pow_div_factorial_le_exp t h0 3
  have h2 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
  have h4 : (39 : ℝ) ≤ t ^ 2 := by nlinarith
  have h5 : 39 * t ≤ t ^ 3 := by nlinarith
  linarith

/-- `-d` is odd, squarefree with `d ≡ 3 (mod 4)` when `-d` is a fundamental
discriminant and `d ≥ 50000` is prime. -/
lemma fund_facts {d : ℕ} (hdp : d.Prime) (hd5 : 50000 ≤ d)
    (hD : IsFundamentalDiscriminant (-(d : ℤ))) : d % 4 = 3 ∧ Squarefree d := by
  obtain ⟨-, -, hcase⟩ := hD
  rcases hcase with ⟨hmod, hsq⟩ | ⟨m, hm, -, -⟩
  · have hmodZ : (d : ℤ) % 4 = 3 := by omega
    refine ⟨by omega, ?_⟩
    have h := (Int.squarefree_natAbs).mpr hsq
    simpa using h
  · exfalso
    have h4 : (4 : ℤ) ∣ (d : ℤ) := ⟨-m, by linarith⟩
    have h4n : (4 : ℕ) ∣ d := by exact_mod_cast h4
    obtain ⟨k, hk⟩ := h4n
    have h2n : (2 : ℕ) ∣ d := ⟨2 * k, by omega⟩
    have h2d : d = 2 := (hdp.dvd_iff_eq (by norm_num)).mp h2n
    omega

/-- **Equation `left-opt-2`**: combining `prime-id` with Theorem 5.2, Proposition
8.5 and Corollary 8.4. -/
theorem left_opt_two {d N : ℕ} (hd5 : 50000 ≤ d) (hD : IsFundamentalDiscriminant (-(d : ℤ)))
    (hc : HasClassNumberOne d) (hdN : d ≤ N) (ht10 : 10 ≤ Real.log (N : ℝ)) :
    -1 / 2 * Real.log (N : ℝ) + 1 / 2 * Real.log (Real.sqrt (d : ℝ))
        + Real.log (Real.log (N : ℝ))
        + Aparam (Real.log (N : ℝ)) + Bparam (Real.sqrt (d : ℝ)) (Real.log (N : ℝ))
        + 2 + Real.log 13 + Real.pi * (Real.log (N : ℝ)) ^ 2 / (4 * Real.sqrt (d : ℝ))
        + 2 * Real.log (Real.sqrt (d : ℝ)) / (Real.sqrt (d : ℝ)) ^ 2 ≥ 0 := by
  have hdp : d.Prime := by
    rcases genus_theory hD hc with h | h
    · exact h
    · omega
  obtain ⟨hmod, hsq⟩ := fund_facts hdp hd5 hD
  have hdodd : Odd d := by rw [Nat.odd_iff]; omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by
    have : (0 : ℕ) < d := by omega
    exact_mod_cast this
  have hN1 : 1 ≤ N := le_trans (by omega : 1 ≤ d) hdN
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : (0 : ℕ) < N := by omega
    exact_mod_cast this
  have hs0 : (0 : ℝ) < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdpos
  -- the fundamental discriminant bound of Theorem 5.2
  have habs : absD (-(d : ℤ)) = (d : ℝ) := by simp [absD]
  have hNd : Real.sqrt (absD (-(d : ℤ))) ≤ (N : ℝ) := by
    rw [habs]
    have h1 : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
      rw [Real.sqrt_le_self_iff]
      right
      have : (1 : ℕ) ≤ d := by omega
      exact_mod_cast this
    have h2 : (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hdN
    linarith
  -- Theorem 5.2
  have h52 : inertSum (-(d : ℤ)) N ≤
      1 / 2 * Real.log (N : ℝ) + 1 / 2 * Real.log (Real.sqrt (d : ℝ))
        + Real.log (Real.log (N : ℝ)) + Real.log 13
        + Aparam (Real.log (N : ℝ)) + Bparam (Real.sqrt (d : ℝ)) (Real.log (N : ℝ))
        + mfun (13 * Real.log (N : ℝ) / 2) := by
    have h := Theorem5_2.theorem_5_2 (D := -(d : ℤ)) hD hNd
    rwa [mainBound_neg] at h
  -- Proposition 8.5
  have h85 : splitSum (-(d : ℤ)) N ≤
      Real.pi * (Real.log (N : ℝ)) ^ 2 / (4 * Real.sqrt (d : ℝ)) := by
    have h := proposition_8_5 (by omega) hmod hsq hc N
    have h1 : ((d : ℕ) : ℝ) = (d : ℝ) := rfl
    rwa [h1] at h
  -- `prime-id` and the definition of `mfun`
  have hid : Real.log (N : ℝ) + mfun (N : ℝ)
      = inertSum (-(d : ℤ)) N + splitSum (-(d : ℤ)) N + Real.log (d : ℝ) / (d : ℝ) := by
    have h := primeSum_split_eq hdodd hdp hdN
    have h2 := mfun_natCast N
    linarith
  -- Corollary 8.4
  have h84 : mfun (13 * Real.log (N : ℝ) / 2) - mfun (N : ℝ) ≤ 2 := by
    have hx : (50 : ℝ) ≤ 13 * Real.log (N : ℝ) / 2 := by linarith
    have hxy : 13 * Real.log (N : ℝ) / 2 ≤ Real.exp (Real.log (N : ℝ)) :=
      thirteen_mul_le_exp ht10
    have h := corollary_8_4 hx hxy
    rwa [Real.exp_log hNpos] at h
  -- `log d / d = 2 log s / s²`
  have hlogd : Real.log (d : ℝ) / (d : ℝ)
      = 2 * Real.log (Real.sqrt (d : ℝ)) / (Real.sqrt (d : ℝ)) ^ 2 := by
    rw [Real.log_sqrt (le_of_lt hdpos), Real.sq_sqrt (le_of_lt hdpos)]
    ring
  linarith [h52, h85, hid, h84, hlogd]

/-! ## Step 2: the choice `N = ⌈exp(s/π)⌉` -/

/-- The choice `N := ⌈exp(√d/π)⌉` of the paper. -/
noncomputable def Nchoice (d : ℕ) : ℕ := ⌈Real.exp (Real.sqrt (d : ℝ) / Real.pi)⌉₊

/-- The final one-variable function `F` of the paper. -/
noncomputable def Ffun (s : ℝ) : ℝ :=
  -s / (4 * Real.pi) + 1 / 2 * Real.log s + Real.log (s / Real.pi)
    + Aparam (s / Real.pi) + Bparam s (s / Real.pi) + 2 + Real.log 13
    + 2 * Real.log s / s ^ 2

/-- `√d ≥ 223.6` once `d ≥ 50000`. -/
lemma sqrt_ge_223 {d : ℕ} (hd : 50000 ≤ d) : (223.6 : ℝ) ≤ Real.sqrt (d : ℝ) := by
  have h1 : ((223.6 : ℝ)) ^ 2 ≤ (d : ℝ) := by
    have h2 : (50000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  calc (223.6 : ℝ) = Real.sqrt ((223.6 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt h1

/-- `log d ≤ √d/π` for `d ≥ 50000`, i.e. `d ≤ exp(√d/π)`. -/
lemma log_le_sqrt_div_pi {d : ℕ} (hd : 50000 ≤ d) :
    Real.log (d : ℝ) ≤ Real.sqrt (d : ℝ) / Real.pi := by
  have hd5 : (50000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
  have hs0 : (0 : ℝ) < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdpos
  have hu0 : (0 : ℝ) < Real.sqrt (Real.sqrt (d : ℝ)) := Real.sqrt_pos.mpr hs0
  have hpi0 : (0 : ℝ) < Real.pi := Real.pi_pos
  have hs223 : (223 : ℝ) ≤ Real.sqrt (d : ℝ) := by
    have h : ((223 : ℝ)) ^ 2 ≤ (d : ℝ) := by nlinarith
    calc (223 : ℝ) = Real.sqrt ((223 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt h
  have ht14 : (14 : ℝ) ≤ Real.sqrt (Real.sqrt (d : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (le_of_lt hs0)]
    nlinarith
  have hpi315 : Real.pi < 3.15 := Real.pi_lt_d2
  have hsq : (Real.sqrt (Real.sqrt (d : ℝ))) ^ 2 = Real.sqrt (d : ℝ) :=
    Real.sq_sqrt (le_of_lt hs0)
  -- step 1: `log d ≤ 4 √√d`
  have hlogd : Real.log (d : ℝ) = 2 * Real.log (Real.sqrt (d : ℝ)) := by
    rw [Real.log_sqrt (le_of_lt hdpos)]; ring
  have hu_split : Real.log (Real.sqrt (d : ℝ))
      = 2 * Real.log (Real.sqrt (Real.sqrt (d : ℝ))) := by
    rw [Real.log_sqrt (le_of_lt hs0)]; ring
  have h3 : Real.log (Real.sqrt (Real.sqrt (d : ℝ))) ≤ Real.sqrt (Real.sqrt (d : ℝ)) := by
    have := Real.log_le_sub_one_of_pos hu0
    linarith
  -- step 2: `4 √√d ≤ √d/π`
  have hbound : 4 * Real.sqrt (Real.sqrt (d : ℝ)) ≤ Real.sqrt (d : ℝ) / Real.pi := by
    rw [le_div_iff₀ hpi0]
    nlinarith [ht14, hpi315, hsq]
  linarith

/-- `d ≤ Nchoice d` for `d ≥ 50000`. -/
lemma le_Nchoice {d : ℕ} (hd : 50000 ≤ d) : d ≤ Nchoice d := by
  have hdle : (d : ℝ) ≤ (Nchoice d : ℝ) := by
    have h1 : (d : ℝ) ≤ Real.exp (Real.sqrt (d : ℝ) / Real.pi) := by
      rw [← Real.log_le_iff_le_exp (by positivity)]
      exact log_le_sqrt_div_pi hd
    have h2 := Nat.le_ceil (Real.exp (Real.sqrt (d : ℝ) / Real.pi))
    have h3 : Real.exp (Real.sqrt (d : ℝ) / Real.pi) ≤ (Nchoice d : ℝ) := h2
    linarith
  exact_mod_cast hdle

/-- `log (Nchoice d) ≥ 10` for `d ≥ 50000`. -/
lemma log_Nchoice_ge_ten {d : ℕ} (hd : 50000 ≤ d) : 10 ≤ Real.log (Nchoice d : ℝ) := by
  have h1 : Real.sqrt (d : ℝ) / Real.pi ≤
      Real.log (Real.exp (Real.sqrt (d : ℝ) / Real.pi)) := (Real.log_exp _).symm.le
  have h2 : Real.exp (Real.sqrt (d : ℝ) / Real.pi) ≤ (Nchoice d : ℝ) :=
    Nat.le_ceil _
  have h3 : Real.log (Real.exp (Real.sqrt (d : ℝ) / Real.pi)) ≤ Real.log (Nchoice d : ℝ) :=
    Real.log_le_log (Real.exp_pos _) h2
  have h4 : (10 : ℝ) ≤ Real.sqrt (d : ℝ) / Real.pi := by
    have hs := sqrt_ge_223 hd
    have hpi := Real.pi_lt_d2
    have hpi0 := Real.pi_pos
    rw [le_div_iff₀ hpi0]
    nlinarith
  linarith

/-! ## Step 3: `F s > -1/10` -/

/-- `Ffun` and `tenthF` are the same function (they differ only by `-s/(4π)` vs `-(s/(4π))`). -/
lemma Ffun_eq_tenthF (s : ℝ) : Ffun s = tenthF s := by
  simp only [Ffun, tenthF, neg_div]

/-- **`Fs-def`**: `left-opt-2` with `N = ⌈exp(s/π)⌉` and `t = s/π + δ`, `0 ≤ δ < 1`,
gives `F s > -1/10` for `s ≥ √50000`. -/
theorem F_ge_neg {d : ℕ} (hd5 : 50000 ≤ d) (hD : IsFundamentalDiscriminant (-(d : ℤ)))
    (hc : HasClassNumberOne d) : Ffun (Real.sqrt (d : ℝ)) > -1 / 10 := by
  have hopt := left_opt_two hd5 hD hc (le_Nchoice hd5) (log_Nchoice_ge_ten hd5)
  have hd5' : (50000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd5
  have hs223 : (223 : ℝ) ≤ Real.sqrt (d : ℝ) := by
    have h : ((223 : ℝ)) ^ 2 ≤ (d : ℝ) := by nlinarith
    calc (223 : ℝ) = Real.sqrt ((223 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt h
  have hs50 : (50 : ℝ) ≤ Real.sqrt (d : ℝ) := by linarith
  have hexppos : (0 : ℝ) < Real.exp (Real.sqrt (d : ℝ) / Real.pi) := Real.exp_pos _
  have hst : Real.sqrt (d : ℝ) / Real.pi ≤ Real.log (Nchoice d : ℝ) := by
    have h1 : Real.exp (Real.sqrt (d : ℝ) / Real.pi) ≤ (Nchoice d : ℝ) := Nat.le_ceil _
    have h2 : Real.log (Real.exp (Real.sqrt (d : ℝ) / Real.pi)) ≤ Real.log (Nchoice d : ℝ) :=
      Real.log_le_log hexppos h1
    rwa [Real.log_exp] at h2
  have ht1 : Real.log (Nchoice d : ℝ) < Real.sqrt (d : ℝ) / Real.pi + 1 := by
    have h2 : (Nchoice d : ℝ) < Real.exp (Real.sqrt (d : ℝ) / Real.pi) + 1 :=
      Nat.ceil_lt_add_one (le_of_lt hexppos)
    have hNpos : (0 : ℝ) < (Nchoice d : ℝ) := lt_of_lt_of_le hexppos (Nat.le_ceil _)
    have hge1 : (1 : ℝ) ≤ Real.exp (Real.sqrt (d : ℝ) / Real.pi) :=
      Real.one_le_exp (by positivity)
    have h4 : Real.log (Nchoice d : ℝ)
        < Real.log (2 * Real.exp (Real.sqrt (d : ℝ) / Real.pi)) := by
      apply Real.log_lt_log hNpos
      linarith
    have h5 : Real.log (2 * Real.exp (Real.sqrt (d : ℝ) / Real.pi))
        = Real.log 2 + Real.sqrt (d : ℝ) / Real.pi := by
      rw [Real.log_mul (by norm_num) (ne_of_gt hexppos), Real.log_exp]
    have h6 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    linarith
  have hmain : 0 ≤ -(1 / 2) * Real.log (Nchoice d : ℝ)
      + (1 / 2) * Real.log (Real.sqrt (d : ℝ)) + Real.log (Real.log (Nchoice d : ℝ))
      + Aparam (Real.log (Nchoice d : ℝ)) + Bparam (Real.sqrt (d : ℝ)) (Real.log (Nchoice d : ℝ))
      + 2 + Real.log 13 + Real.pi * (Real.log (Nchoice d : ℝ)) ^ 2 / (4 * Real.sqrt (d : ℝ))
      + 2 * Real.log (Real.sqrt (d : ℝ)) / (Real.sqrt (d : ℝ)) ^ 2 := by
    linarith [hopt]
  rw [Ffun_eq_tenthF]
  exact tenthF_gt_neg_one_tenth' (s := Real.sqrt (d : ℝ))
    (t := Real.log (Nchoice d : ℝ)) hs50 hst ht1 hmain

/-! ## Step 4: `F` is decreasing on `[√50000, ∞)` -/

/-- `F` is nonincreasing on `[√50000, ∞)`. -/
theorem F_antitone {s : ℝ} (hs : Real.sqrt 50000 ≤ s) :
    Ffun s ≤ Ffun (Real.sqrt 50000) := by
  rw [Ffun_eq_tenthF, Ffun_eq_tenthF]
  exact tenthF_le_endpoint hs

/-- `F (√50000) < -1/10`. -/
theorem F_zero_lt : Ffun (Real.sqrt 50000) < -1 / 10 := by
  rw [Ffun_eq_tenthF]
  exact tenthF_endpoint_lt

/-! ## Theorem 8.2 -/

/-- **Theorem 8.2 (`tenth`)**: a negative fundamental discriminant of class number
one has `d < 50000`. -/
theorem tenth (d : ℕ) (hc : HasClassNumberOne d) (hD : IsFundamentalDiscriminant (-(d : ℤ))) :
    d < 50000 := by
  by_contra hcon
  push_neg at hcon
  have hge := F_ge_neg hcon hD hc
  have hle : Ffun (Real.sqrt (d : ℝ)) ≤ Ffun (Real.sqrt 50000) := by
    apply F_antitone
    exact Real.sqrt_le_sqrt (by exact_mod_cast hcon)
  have hlt := F_zero_lt
  linarith

end Theorem8_2
end LandauSiegel
