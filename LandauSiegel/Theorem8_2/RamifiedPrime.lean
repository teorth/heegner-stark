module

public import LandauSiegel.Theorem5_2

@[expose] public section

open scoped BigOperators

namespace LandauSiegel.Theorem8_2

/-- If every prime divisor of an odd squarefree `d ≡ 3 (mod 4)` admits a norm
representation by the principal form, then `d` is prime. This is the
class-number-free part of the ramified-prime alternative to genus theory. -/
theorem prime_of_ramified_representation {d : ℕ} (hdmod : d % 4 = 3) (hsq : Squarefree d)
    (hrep : ∀ p : ℕ, p.Prime → p ∣ d →
      ∃ u v : ℤ, (4 : ℤ) * (p : ℤ) = (2 * u + v) ^ 2 + (d : ℤ) * v ^ 2) :
    d.Prime := by
  by_contra hnot
  have hd2 : 2 ≤ d := by omega
  have hdpos : 0 < d := by omega
  have hd1 : d ≠ 1 := by omega
  let p := d.minFac
  have hp_prime : p.Prime := Nat.minFac_prime hd1
  have hpdvd : p ∣ d := Nat.minFac_dvd d
  have hp_ne : p ≠ d := by
    intro hp_eq
    apply hnot
    exact Nat.prime_def_minFac.mpr ⟨hd2, hp_eq⟩
  have hp_lt : p < d := lt_of_le_of_ne (Nat.minFac_le hdpos) hp_ne
  have hdvp_ne1 : d / p ≠ 1 := by
    intro hm
    have hdeq := Nat.mul_div_cancel' hpdvd
    rw [hm, mul_one] at hdeq
    exact hp_ne hdeq
  let q := (d / p).minFac
  have hq_prime : q.Prime := Nat.minFac_prime hdvp_ne1
  have hqdp : q ∣ d / p := Nat.minFac_dvd _
  have hqd : q ∣ d := dvd_trans hqdp (Nat.div_dvd_of_dvd hpdvd)
  have hpq_le : p ≤ q := Nat.minFac_le_of_dvd hq_prime.two_le hqd
  have hpq_ne : p ≠ q := by
    intro hpq
    have hp_div : p ∣ d / p := by
      rwa [← hpq] at hqdp
    have hp2d : p * p ∣ d := by
      rw [← Nat.mul_div_cancel' hpdvd]
      exact Nat.mul_dvd_mul_left p hp_div
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq p hp_prime) hp2d
  have hpq : p < q := lt_of_le_of_ne hpq_le hpq_ne
  have hd_not_2_dvd : ¬ 2 ∣ d := by
    intro h
    have hmod : d % 2 = 0 := Nat.mod_eq_zero_of_dvd h
    omega
  have hp2 : p ≠ 2 := by
    intro hp2
    rw [hp2] at hpdvd
    exact hd_not_2_dvd hpdvd
  have hq2 : q ≠ 2 := by
    intro hq2
    rw [hq2] at hqd
    exact hd_not_2_dvd hqd
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
  have hq_odd : Odd q := hq_prime.odd_of_ne_two hq2
  have hpq2 : p + 2 ≤ q := by
    rcases hp_odd with ⟨a, ha⟩
    rcases hq_odd with ⟨b, hb⟩
    omega
  have hp2le : 2 ≤ p := hp_prime.two_le
  have hp3 : 3 ≤ p := by omega
  have hq5 : 5 ≤ q := by omega
  have hmpos : 0 < d / p := Nat.div_pos (Nat.minFac_le hdpos) hp_prime.pos
  have hmq : q ≤ d / p := Nat.le_of_dvd hmpos hqdp
  have hdgt : 4 * p < d := by
    calc
      4 * p < p * 5 := by nlinarith [hp_prime.two_le]
      _ ≤ p * q := Nat.mul_le_mul_left p hq5
      _ ≤ p * (d / p) := Nat.mul_le_mul_left p hmq
      _ = d := Nat.mul_div_cancel' hpdvd
  obtain ⟨u, v, hnorm⟩ := hrep p hp_prime hpdvd
  by_cases hv : v = 0
  · subst hv
    have hp_sqZ : (p : ℤ) = u ^ 2 := by nlinarith [hnorm]
    have hp_sqN : p = u.natAbs ^ 2 := by
      have h := congrArg Int.natAbs hp_sqZ
      simpa using h
    have ha_dvd : u.natAbs * u.natAbs ∣ p := by
      rw [hp_sqN]
      simp [pow_two]
    have ha1 : u.natAbs = 1 := Nat.isUnit_iff.mp (hp_prime.squarefree _ ha_dvd)
    have hp1 : p = 1 := by rw [hp_sqN, ha1]; norm_num
    exact hp_prime.ne_one hp1
  · have hv1 : (1 : ℤ) ≤ v ^ 2 := by
      have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
      omega
    have hdnonnegZ : (0 : ℤ) ≤ (d : ℤ) := by positivity
    have hmulZ := mul_le_mul_of_nonneg_left hv1 hdnonnegZ
    have hdgtZ : (4 : ℤ) * (p : ℤ) < (d : ℤ) := by exact_mod_cast hdgt
    nlinarith [sq_nonneg (2 * u + v), hmulZ]

end LandauSiegel.Theorem8_2
