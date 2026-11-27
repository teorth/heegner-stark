/-
# Corollary 8.4 (`mxy-cor`)

The final assembly for `50 ≤ x ≤ y`.  The Chebyshev bound is in `Psi.lean`, and
the prime-power tail is in `Tail.lean`; both use only standard axioms.
-/
module

public import LandauSiegel.Corollary8_4.PsiInterface
public import LandauSiegel.Corollary8_4.Psi

@[expose] public section

namespace LandauSiegel

/-- **Corollary 8.4**, unconditionally: `m(x) - m(y) ≤ 2` for real `50 ≤ x ≤ y`. -/
theorem corollary_8_4_unconditional (x y : ℝ) (hx : 50 ≤ x) (hxy : x ≤ y) :
    mfun x - mfun y ≤ 2 :=
  mfun_sub_le_two_of_psi_bound (fun X _ => Cor84.psi_le_log4 (X := X) (by omega)) x y hx hxy

end LandauSiegel

namespace Cor84Mfun

/-- At natural numbers `mfun` is the prime sum minus the logarithm. -/
theorem mfun_natCast (N : ℕ) :
    LandauSiegel.mfun (N : ℝ)
      = LandauSiegel.primeSum (fun p => Real.log p / p) N - Real.log N := by
  simp [LandauSiegel.mfun]

end Cor84Mfun

/-- Corollary 8.4 applied at `m(13t/2) - m(e^t)` for `t ≥ 10`. -/
theorem Cor84Mfun.mfun_thirteen_t_sub_exp (t : ℝ) (ht : 10 ≤ t) :
    LandauSiegel.mfun (13 * t / 2) - LandauSiegel.mfun (Real.exp t) ≤ 2 := by
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have hexp_ge : 13 * t / 2 ≤ Real.exp t := by
    have h1 : t ^ 3 / 6 ≤ Real.exp t := by
      have h2 := Real.sum_le_exp_of_nonneg ht0 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h2
      norm_num at h2
      have h3 : (0 : ℝ) ≤ 1 + t + t ^ 2 / 2 := by nlinarith [ht0, mul_self_nonneg t]
      linarith
    have hsq : (39 : ℝ) ≤ t ^ 2 := by nlinarith
    have h2 : 13 * t / 2 ≤ t ^ 3 / 6 := by
      nlinarith [mul_nonneg ht0 (show (0 : ℝ) ≤ t ^ 2 - 39 by linarith)]
    linarith
  exact LandauSiegel.corollary_8_4_unconditional _ _ (by linarith) hexp_ge

