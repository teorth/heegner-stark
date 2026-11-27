/-
# Theorem 8.2 (`tenth`): the endpoint computation `F s₀ < -1/10`

This file formalizes the final numerical step of Section *No tenth discriminant*
in Blomer--Green--Pascadi--Pratt--Silberman--Tao, `The log-product formula method
and Landau--Siegel zeros`: the evaluation of the function `F` of equation
`Fs-def` at `s₀ = √50000 = 100√5`.

The paper verifies `4 F(s₀) < -1` by six explicit rational bounds
```
 -s₀/π < -71,   6 log s₀ < 33,   8 + 4 log(13/π) < 14,
 4A(s₀/π) < 21, 4B(s₀, s₀/π) < 1,  8 log s₀ / s₀² < 1,
```
whose left-hand sides add up to `-1`.  Everything here is proved from
Mathlib's explicit constants (`Real.pi_lt_d6`, `Real.exp_one_gt_d9`,
`Real.log_two_lt_d9`); there is no `sorry`, no custom axiom and no
`native_decide`.
-/
module

public import LandauSiegel.Theorem5_2

@[expose] public section

open Real

namespace LandauSiegel

namespace Theorem8_2

/-! ### The function `F` of equation `Fs-def` -/

/-- Equation `Fs-def`: the function whose monotonicity and endpoint value give the
final contradiction.  It is built from the concrete parameters `Aparam`, `Bparam`
of `LandauSiegel.Theorem5_2`. -/
noncomputable def Fend (s : ℝ) : ℝ :=
  -(s / (4 * π)) + 1 / 2 * Real.log s + Real.log (s / π) +
    Theorem5_2.Aparam (s / π) + Theorem5_2.Bparam s (s / π) + 2 + Real.log 13 +
    2 * Real.log s / s ^ 2

/-- The pen-and-paper identity `4 F(s₀) = -s₀/π + 6 log s₀ + 8 + 4 log(13/π)
+ 4A(s₀/π) + 4B(s₀,s₀/π) + 8 log s₀/s₀²` used to evaluate `F` at `s₀`. -/
theorem four_mul_Fend {s : ℝ} (hs : 0 < s) :
    4 * Fend s =
      -(s / π) + 6 * Real.log s + 8 + 4 * Real.log (13 / π) +
        4 * Theorem5_2.Aparam (s / π) + 4 * Theorem5_2.Bparam s (s / π) +
          8 * Real.log s / s ^ 2 := by
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hpi : π ≠ 0 := ne_of_gt Real.pi_pos
  rw [Fend, Real.log_div hs0 hpi, Real.log_div (by norm_num) hpi]
  ring

/-! ### Elementary bounds on `s₀ = √50000` -/

theorem sqrt50000_gt : (223.5 : ℝ) < Real.sqrt 50000 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

theorem sqrt50000_lt : Real.sqrt 50000 < 224 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

theorem sqrt50000_pos : (0 : ℝ) < Real.sqrt 50000 := Real.sqrt_pos.mpr (by norm_num)

theorem sqrt50000_sq : Real.sqrt 50000 ^ 2 = (50000 : ℝ) := Real.sq_sqrt (by norm_num)

/-! ### Bounds on `t = s₀/π` -/

theorem t_gt_71 : 71 < Real.sqrt 50000 / π := by
  rw [lt_div_iff₀ Real.pi_pos]
  nlinarith [Real.pi_lt_d6, sqrt50000_gt]

theorem t_lt_75 : Real.sqrt 50000 / π < 75 := by
  rw [div_lt_iff₀ Real.pi_pos]
  nlinarith [sqrt50000_lt, Real.pi_gt_three]

theorem t_gt_ten : 10 < Real.sqrt 50000 / π := by
  linarith [t_gt_71]

/-! ### `exp t > 10^10` for `t ≥ 71`

This is the only input needed to make the exponential corrections in `A` and `B`
negligible; the paper uses `e^{-s₀/π} < 10^{-10}`. -/

set_option maxRecDepth 20000 in
theorem exp_gt_ten_pow_ten {t : ℝ} (ht : 71 ≤ t) : (10 : ℝ) ^ 10 < Real.exp t := by
  have h1 : Real.exp 71 ≤ Real.exp t := Real.exp_le_exp.mpr ht
  have h2 : Real.exp 71 = Real.exp 1 ^ 71 := by
    rw [Real.exp_one_pow]
    norm_num
  have h3 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h4 : (2.7 : ℝ) ^ 71 < Real.exp 1 ^ 71 :=
    pow_lt_pow_left₀ h3 (by norm_num) (by norm_num)
  have h5 : (10 : ℝ) ^ 10 < (2.7 : ℝ) ^ 71 := by norm_num
  linarith

theorem exp_t_gt : (10 : ℝ) ^ 10 < Real.exp (Real.sqrt 50000 / π) :=
  exp_gt_ten_pow_ten (le_of_lt t_gt_71)

/-! ### `log s₀ < 11/2`

The key point is `e^11 > 50000`. -/

theorem exp_eleven_gt : (50000 : ℝ) < Real.exp 11 := by
  have h2 : Real.exp 11 = Real.exp 1 ^ 11 := by
    rw [Real.exp_one_pow]
    norm_num
  have h3 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h4 : (2.7 : ℝ) ^ 11 < Real.exp 1 ^ 11 :=
    pow_lt_pow_left₀ h3 (by norm_num) (by norm_num)
  have h5 : (50000 : ℝ) < (2.7 : ℝ) ^ 11 := by norm_num
  linarith

theorem log50000_lt : Real.log 50000 < 11 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  exact exp_eleven_gt

theorem log_sqrt50000_lt : Real.log (Real.sqrt 50000) < 11 / 2 := by
  have h := Real.log_sqrt (show (0 : ℝ) ≤ 50000 by norm_num)
  linarith [log50000_lt]

theorem six_log_sqrt50000_lt : 6 * Real.log (Real.sqrt 50000) < 33 := by
  linarith [log_sqrt50000_lt]

/-! ### `log (13/π) < 3/2` -/

theorem exp_half_gt : (8 / 5 : ℝ) < Real.exp (1 / 2) := by
  have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]
    norm_num
  have hpos : (0 : ℝ) < Real.exp (1 / 2) := Real.exp_pos _
  have hsq' : (8 / 5 : ℝ) ^ 2 < Real.exp (1 / 2) ^ 2 := by
    rw [hsq]
    nlinarith [Real.exp_one_gt_d9]
  by_contra hle
  push Not at hle
  nlinarith [hsq', hpos, hle]

theorem exp_three_halves_gt : (4.32 : ℝ) < Real.exp (3 / 2) := by
  have hsplit : Real.exp (3 / 2) = Real.exp 1 * Real.exp (1 / 2) := by
    have h := Real.exp_add 1 (1 / 2)
    norm_num at h ⊢
    linarith [h]
  have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : (8 / 5 : ℝ) < Real.exp (1 / 2) := exp_half_gt
  have h3 : Real.exp 1 * (8 / 5) < Real.exp 1 * Real.exp (1 / 2) :=
    mul_lt_mul_of_pos_left h2 (by linarith)
  have h4 : (4.32 : ℝ) < Real.exp 1 * (8 / 5) := by nlinarith
  linarith

theorem log13pi_lt : Real.log (13 / π) < 3 / 2 := by
  rw [Real.log_lt_iff_lt_exp (by positivity)]
  rw [div_lt_iff₀ Real.pi_pos]
  nlinarith [exp_three_halves_gt, Real.pi_gt_d2]

theorem four_log13pi_add_eight_lt : 8 + 4 * Real.log (13 / π) < 14 := by
  linarith [log13pi_lt]

theorem log_four_lt : Real.log 4 < 1.39 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  linarith [Real.log_two_lt_d9]

theorem log_two_lt_seven_tenths : Real.log 2 < 7 / 10 := by
  linarith [Real.log_two_lt_d9]

theorem log_four_pos : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)

/-! ### The easy small term `8 log s₀ / s₀² < 1` -/

theorem eight_log_sqrt50000_sq_lt :
    8 * Real.log (Real.sqrt 50000) / Real.sqrt 50000 ^ 2 < 1 := by
  have hlog := log_sqrt50000_lt
  have hsq : (0 : ℝ) < Real.sqrt 50000 ^ 2 := by
    rw [sqrt50000_sq]; norm_num
  rw [sqrt50000_sq]
  have h8 : 8 * Real.log (Real.sqrt 50000) < 8 * 5.5 := by linarith
  linarith

/-! ### The `A` bound `A(s₀/π) < 21/4` -/

/-- On the whole interval `71 ≤ t ≤ 75` the correction `A(t)` is below `21/4`:
the two exponential corrections are `< 1/1000` because `exp t > 10^10`, and
`log 4 + 4/13 < 1.39 + 4/13 < 5.25/3`. -/
theorem Aparam_bound_of_mem {t : ℝ} (ht71 : 71 ≤ t) (ht75 : t ≤ 75) :
    Theorem5_2.Aparam t < 21 / 4 := by
  have hexp : (10 : ℝ) ^ 10 < Real.exp t := exp_gt_ten_pow_ten ht71
  have hu : (13 * t + 2) / (2 * Real.exp t) ≤ 1 / 1000 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hexp, ht75]
  have hv : (Real.log 4 + 5 * t) / (2 * Real.exp t) ≤ 1 / 1000 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hexp, ht75, log_four_lt]
  have hu0 : (0 : ℝ) ≤ (13 * t + 2) / (2 * Real.exp t) := by positivity
  have hbase : (0 : ℝ) ≤ 1 + (13 * t + 2) / (2 * Real.exp t) := by linarith
  have hsq : (1 + (13 * t + 2) / (2 * Real.exp t)) ^ 2 ≤ (1 + 1 / 1000) ^ 2 :=
    pow_le_pow_left₀ hbase (by linarith) 2
  have hsum : Real.log 4 + 4 / 13 + (Real.log 4 + 5 * t) / (2 * Real.exp t) ≤
      1.39 + 4 / 13 + 1 / 1000 := by linarith [log_four_lt, hv]
  have hv0 : (0 : ℝ) ≤ (Real.log 4 + 5 * t) / (2 * Real.exp t) := by positivity
  have hsum0 : (0 : ℝ) ≤ Real.log 4 + 4 / 13 + (Real.log 4 + 5 * t) / (2 * Real.exp t) := by
    have := log_four_pos; linarith
  rw [Theorem5_2.Aparam]
  have h3 : (0 : ℝ) ≤ 3 := by norm_num
  calc 3 * (1 + (13 * t + 2) / (2 * Real.exp t)) ^ 2 *
        (Real.log 4 + 4 / 13 + (Real.log 4 + 5 * t) / (2 * Real.exp t))
      ≤ 3 * ((1 + 1 / 1000) ^ 2) * (1.39 + 4 / 13 + 1 / 1000) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hsq h3) hsum hsum0
        positivity
    _ < 21 / 4 := by norm_num

theorem Aparam_bound :
    Theorem5_2.Aparam (Real.sqrt 50000 / π) < 21 / 4 :=
  Aparam_bound_of_mem (le_of_lt t_gt_71) (le_of_lt t_lt_75)

/-! ### The `B` bound `B(s₀, s₀/π) < 1/4` -/

/-- For `t ≥ 71` and `1 < s` with `log s < 11/2` the correction `B(s,t)` is below `1/4`. -/
theorem Bparam_bound_of_mem {s t : ℝ} (ht71 : 71 ≤ t)
    (hlog : Real.log s < 11 / 2) (hlogs : 0 < Real.log s) :
    Theorem5_2.Bparam s t < 1 / 4 := by
  have hexp : (10 : ℝ) ^ 10 < Real.exp t := exp_gt_ten_pow_ten ht71
  -- first factor
  have hf1 : 1 + 3 / Real.exp t ≤ 1.001 := by
    have h3 : 3 / Real.exp t ≤ 1.001 - 1 := by
      rw [div_le_iff₀ (Real.exp_pos t)]
      nlinarith [hexp]
    linarith
  -- second factor
  have hnum : 2 * Real.log s + 4 * Real.log 2 ≤ 13.8 := by
    linarith [hlog, log_two_lt_seven_tenths]
  have hfrac : (2 * Real.log s + 4 * Real.log 2) / (26 * t) ≤ 1 / 100 := by
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith
  have hsecond : 1 / 13 + (2 * Real.log s + 4 * Real.log 2) / (26 * t) ≤
      1 / 13 + 1 / 100 := by linarith
  have hsecondpos : (0 : ℝ) < 1 / 13 + (2 * Real.log s + 4 * Real.log 2) / (26 * t) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h : (0 : ℝ) ≤ (2 * Real.log s + 4 * Real.log 2) / (26 * t) :=
      div_nonneg (by linarith) (by linarith)
    linarith
  have hsecondnn : (0 : ℝ) ≤ 1 / 13 + (2 * Real.log s + 4 * Real.log 2) / (26 * t) :=
    le_of_lt hsecondpos
  rw [Theorem5_2.Bparam]
  calc (1 + 3 / Real.exp t) * (1 / 13 + (2 * Real.log s + 4 * Real.log 2) / (26 * t))
      ≤ 1.001 * (1 / 13 + 1 / 100) := by
        apply mul_le_mul hf1 hsecond hsecondnn
        norm_num
    _ < 1 / 4 := by norm_num

theorem Bparam_bound :
    Theorem5_2.Bparam (Real.sqrt 50000) (Real.sqrt 50000 / π) < 1 / 4 :=
  Bparam_bound_of_mem (le_of_lt t_gt_71) log_sqrt50000_lt
    (Real.log_pos (by linarith [sqrt50000_gt]))

/-! ### The endpoint value -/

/-- The paper's actual claim `4 F(s₀) < -1`: the six bounds
`-s₀/π < -71`, `6 log s₀ < 33`, `8 + 4 log(13/π) < 14`, `4A(s₀/π) < 21`,
`4B(s₀,s₀/π) < 1`, `8 log s₀/s₀² < 1` sum to `-1`. -/
theorem four_mul_Fend_sqrt50000_lt : 4 * Fend (Real.sqrt 50000) < -1 := by
  have hid := four_mul_Fend (s := Real.sqrt 50000) sqrt50000_pos
  have h1 : -(Real.sqrt 50000 / π) < -71 := by linarith [t_gt_71]
  have h2 : 6 * Real.log (Real.sqrt 50000) < 33 := six_log_sqrt50000_lt
  have h3 : 8 + 4 * Real.log (13 / π) < 14 := four_log13pi_add_eight_lt
  have h4 : 4 * Theorem5_2.Aparam (Real.sqrt 50000 / π) < 21 := by
    linarith [Aparam_bound]
  have h5 : 4 * Theorem5_2.Bparam (Real.sqrt 50000) (Real.sqrt 50000 / π) < 1 := by
    linarith [Bparam_bound]
  have h6 : 8 * Real.log (Real.sqrt 50000) / Real.sqrt 50000 ^ 2 < 1 :=
    eight_log_sqrt50000_sq_lt
  nlinarith [hid, h1, h2, h3, h4, h5, h6]

/-- **`F(s₀) < -1/4`**, the sharper form of the endpoint bound. -/
theorem Fend_sqrt50000_lt_quarter : Fend (Real.sqrt 50000) < -1 / 4 := by
  linarith [four_mul_Fend_sqrt50000_lt]

/-- **`F(s₀) < -1/10`** — the terminal numerical inequality of the proof of
Theorem 8.2, at `s₀ = √50000`. -/
theorem Fend_sqrt50000_lt : Fend (Real.sqrt 50000) < -1 / 10 := by
  linarith [four_mul_Fend_sqrt50000_lt]

/-! ### Bonus: the elementary slack in equation `Fs-def`

The display `Fs-def` also asserts that for `s ≥ 50` and `0 ≤ δ < 1` the remainder
term `-π/s (δ + δ²/4)` exceeds `-1/10`.  This is not needed for the endpoint
computation but belongs to the same display, so it is recorded here for whoever
assembles `Fs-def` into the final contradiction. -/

theorem delta_slack_gt {s δ : ℝ} (hs : 50 ≤ s) (h0 : 0 ≤ δ) (h1 : δ < 1) :
    -1 / 10 < -(π / s) * (δ + δ ^ 2 / 4) := by
  have hs0 : (0 : ℝ) < s := by linarith
  have hpi := Real.pi_pos
  have hu : δ + δ ^ 2 / 4 < 5 / 4 := by nlinarith
  have hu0 : 0 ≤ δ + δ ^ 2 / 4 := by nlinarith
  have hmain : π * (δ + δ ^ 2 / 4) / s < 1 / 10 := by
    rw [div_lt_iff₀ hs0]
    nlinarith [Real.pi_lt_d4, hu, hu0, hpi, hs]
  have heq : -(π / s) * (δ + δ ^ 2 / 4) = -(π * (δ + δ ^ 2 / 4) / s) := by
    field_simp
  rw [heq]
  linarith

end Theorem8_2

end LandauSiegel
