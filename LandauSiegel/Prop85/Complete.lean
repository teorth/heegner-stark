/-
# Lemma 8.5 (`split-prime-upper-alt`): the reduction to integration

The endpoint `prop85` below is the exact statement of Lemma 8.5 of
Blomer--Green--Pascadi--Pratt--Silberman--Tao for the project's `splitSum`.
-/
module

public import LandauSiegel.Prop85.AxisEstimate
public import LandauSiegel.Prop85.SplitRepresentation
public import LandauSiegel.Prop85.PolarBridge

@[expose] public section

open scoped BigOperators
open MeasureTheory

namespace LandauSiegel.Prop85

noncomputable section
variable {d : ℕ}

set_option maxHeartbeats 1000000

/-! ## The final inequality -/

lemma final_ineq (hd : 163 ≤ d) :
    16 + 96 / Lf d ≤ Real.pi * (Lf d - 2) * Real.sqrt (d:ℝ) := by
  have hL : (3.6:ℝ) ≤ Lf d := Lf_ge_36 hd
  have hL0 : (0:ℝ) < Lf d := by linarith
  have h64 : 96 / Lf d ≤ 96 / 3.6 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL
  have hpi : (3:ℝ) ≤ Real.pi := le_of_lt Real.pi_gt_three
  have hsq : (12.7:ℝ) ≤ Real.sqrt (d:ℝ) := by
    have h163 : (163:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
    have h1 : (12.7:ℝ) ^ 2 ≤ (163:ℝ) := by norm_num
    calc (12.7:ℝ) = Real.sqrt ((12.7:ℝ)^2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (d:ℝ) := Real.sqrt_le_sqrt (by linarith)
  have hL2 : (1.6:ℝ) ≤ Lf d - 2 := by linarith
  have hnum : (16:ℝ) + 96 / 3.6 ≤ (3:ℝ) * 1.6 * 12.7 := by norm_num
  have h1 : Real.pi * (Lf d - 2) ≥ 3 * 1.6 := by nlinarith
  have h2 : (3 * 1.6) * 12.7 ≤ (Real.pi * (Lf d - 2)) * Real.sqrt (d:ℝ) :=
    mul_le_mul h1 hsq (by norm_num) (by nlinarith)
  linarith

/-- The final algebra: the polar value plus the axis terms is at most the target. -/
lemma final_algebra (hd : 163 ≤ d) (N : ℕ) :
    (2 / Real.sqrt (d:ℝ)) * (Real.pi / 8 * ((Real.log (N:ℝ)) ^ 2 - (Lf d) ^ 2)
        + Real.pi * Lf d / 4) + (4 * Lf d + 24) / (d:ℝ)
      ≤ Real.pi * (Real.log (N:ℝ)) ^ 2 / (4 * Real.sqrt (d:ℝ)) := by
  have hd0 : (0:ℝ) < (d:ℝ) := by
    have : (0:ℕ) < d := by omega
    exact_mod_cast this
  have hsqd : (0:ℝ) < Real.sqrt (d:ℝ) := Real.sqrt_pos.mpr hd0
  have hL0 : (0:ℝ) < Lf d := by linarith [Lf_ge_36 hd]
  rw [← sub_nonneg]
  have key : Real.pi * (Real.log (N:ℝ)) ^ 2 / (4 * Real.sqrt (d:ℝ))
      - ((2 / Real.sqrt (d:ℝ)) * (Real.pi / 8 * ((Real.log (N:ℝ)) ^ 2 - (Lf d) ^ 2)
          + Real.pi * Lf d / 4) + (4 * Lf d + 24) / (d:ℝ))
      = (Real.pi * Lf d * (Lf d - 2) * (d:ℝ) - (16 * Lf d + 96) * Real.sqrt (d:ℝ))
        / (4 * (d:ℝ) * Real.sqrt (d:ℝ)) := by
    field_simp
    ring
  rw [key]
  apply div_nonneg _ (by positivity)
  have h5 := final_ineq hd
  have h4 : Real.sqrt (d:ℝ) * Real.sqrt (d:ℝ) = (d:ℝ) := Real.mul_self_sqrt hd0.le
  have h6 := mul_le_mul_of_nonneg_right h5 (le_of_lt hL0)
  have h7 := mul_le_mul_of_nonneg_right h6 (le_of_lt hsqd)
  have h8 : (16 + 96 / Lf d) * Lf d = 16 * Lf d + 96 := by
    field_simp
  rw [h8] at h7
  nlinarith [h7, h4]

/-! ## Splitting off the small-`N` case -/

lemma splitSum_eq_zero_of_small (hd : 163 ≤ d)
    (hrep : ∀ p : ℕ, p.Prime → kroneckerPrime (-(d:ℤ)) p = 1 →
      ∃ u v : ℤ, v ≠ 0 ∧ (pt d u v).1 ^ 2 + (pt d u v).2 ^ 2 = (p : ℝ))
    {N : ℕ} (hN : 4 * N < d) : LandauSiegel.Theorem8_2.splitSum (-(d:ℤ)) N = 0 := by
  classical
  rw [LandauSiegel.Theorem8_2.splitSum]
  show LandauSiegel.primeSum _ N = 0
  rw [LandauSiegel.primeSum]
  refine Finset.sum_eq_zero (fun p hp => ?_)
  obtain ⟨hpR, hpp⟩ := Finset.mem_filter.mp hp
  have hpN : p ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hpR)
  have hlt : (p:ℝ) < (d:ℝ)/4 := by
    have h1 : (4:ℝ) * (N:ℝ) < (d:ℝ) := by exact_mod_cast hN
    have h2 : (p:ℝ) ≤ (N:ℝ) := by exact_mod_cast hpN
    linarith
  rw [if_neg]
  intro hk
  obtain ⟨u, v, hv, hnorm⟩ := hrep p hpp hk
  have hge : (d:ℝ)/4 ≤ (p:ℝ) := by
    rw [← hnorm]
    exact pt_sq_ge_d4 (d := d) (u := u) (v := v) hv
  linarith

/-! ## The main theorem (Lemma 8.5), conditional on the split-prime representation -/

open LandauSiegel.Theorem8_2 in
/-- **Lemma 8.5** (`split-prime-upper-alt`), with the arithmetic input isolated. -/
theorem split_sum_bound (hd : 163 ≤ d) (hmod : d % 4 = 3) (hsq : Squarefree d)
    (hrep : ∀ p : ℕ, p.Prime → kroneckerPrime (-(d:ℤ)) p = 1 →
      ∃ u v : ℤ, v ≠ 0 ∧ (pt d u v).1 ^ 2 + (pt d u v).2 ^ 2 = (p : ℝ)) (N : ℕ) :
    splitSum (-(d:ℤ)) N ≤ Real.pi * (Real.log (N:ℝ)) ^ 2 / (4 * Real.sqrt (d:ℝ)) := by
  have hd0 : (0:ℝ) < (d:ℝ) := by
    have : (0:ℕ) < d := by omega
    exact_mod_cast this
  have hsqd : (0:ℝ) < Real.sqrt (d:ℝ) := Real.sqrt_pos.mpr hd0
  rcases lt_or_ge (4 * N) d with hsmall | hbig
  · rw [splitSum_eq_zero_of_small hd hrep hsmall]
    have h1 : (0:ℝ) ≤ (Real.log (N:ℝ)) ^ 2 := sq_nonneg _
    have h2 : (0:ℝ) < Real.pi := Real.pi_pos
    have h3 : (0:ℝ) < 4 * Real.sqrt (d:ℝ) := by linarith
    exact div_nonneg (mul_nonneg h2.le h1) h3.le
  · have hNd : (d:ℝ)/4 ≤ (N:ℝ) := by
      have : (d:ℝ) ≤ 4 * (N:ℝ) := by exact_mod_cast hbig
      linarith
    -- (1) split primes ↦ lattice points
    have h1 := splitSum_le_lattice_sum hd hmod hsq hrep N
    -- (2) lattice points ↦ rectangle integrals
    have h2 := lattice_sum_le_integral (d := d) hd (N := N) (latticeFinset d N)
      (fun p hp => (mem_box.mp (latticeFinset_subset_box hp)).2.1)
      (fun p hp => (Finset.mem_filter.mp hp).2.1)
      (fun p hp => (Finset.mem_filter.mp hp).2.2)
    -- (3) the polar integral
    have h3 := integral_Q_F hd hNd
    -- (4) the axis terms
    have h4 := axis_terms_le (d := d) hd N
    have hh := h2
    rw [h3] at hh
    have hsum : ∑ q ∈ latticeFinset d N, F d (pt d q.1 q.2)
        ≤ Real.pi * (Real.log (N:ℝ)) ^ 2 / (4 * Real.sqrt (d:ℝ)) := by
      linarith [hh, h4, final_algebra hd N]
    linarith

/-! ## The number-theoretic input: split primes have non-real representatives of norm `p` -/

/-- **Split-prime representation** (the principal-ideal input, direction A).  A rational
prime `p` with `(-d/p) = 1` splits in `𝒪_K`; with class number one the prime ideal above
`p` is principal, generated by an element of norm `p`, which is not real (a real element
has square norm). -/
theorem split_rep (hd : 163 ≤ d) (hmod : d % 4 = 3) (hsq : Squarefree d)
    (hc : LandauSiegel.Theorem8_2.HasClassNumberOne d) {p : ℕ} (hp : p.Prime)
    (hk : LandauSiegel.kroneckerPrime (-(d:ℤ)) p = 1) :
    ∃ u v : ℤ, v ≠ 0 ∧ (pt d u v).1 ^ 2 + (pt d u v).2 ^ 2 = (p : ℝ) :=
  splitRep_pt hd hmod hsq hc hp hk

/-! ## Lemma 8.5, exact form -/

open LandauSiegel.Theorem8_2 in
/-- **Lemma 8.5** (`split-prime-upper-alt`) of Blomer--Green--Pascadi--Pratt--Silberman--Tao,
in the exact form stated in the paper (and used as `proposition_8_5` in
`LandauSiegel.Theorem8_2`). -/
theorem proposition_8_5 {d : ℕ} (hd : 163 ≤ d) (hmod : d % 4 = 3) (hsq : Squarefree d)
    (hc : HasClassNumberOne d) (N : ℕ) :
    splitSum (-(d : ℤ)) N ≤ Real.pi * (Real.log (N : ℝ)) ^ 2 / (4 * Real.sqrt d) :=
  split_sum_bound hd hmod hsq (fun p hp hk => split_rep hd hmod hsq hc hp hk) N

/-- **Lemma 8.5**, in the form `LandauSiegel.Theorem8_2.proposition_8_5` used by
Theorem 8.2. -/
theorem proposition_8_5_project {d : ℕ} (hd : 163 ≤ d) (hmod : d % 4 = 3)
    (hsq : Squarefree d) (hc : LandauSiegel.Theorem8_2.HasClassNumberOne d) (N : ℕ) :
    LandauSiegel.Theorem8_2.splitSum (-(d : ℤ)) N ≤
      Real.pi * (Real.log (N : ℝ)) ^ 2 / (4 * Real.sqrt d) :=
  proposition_8_5 hd hmod hsq hc N


end

end LandauSiegel.Prop85

