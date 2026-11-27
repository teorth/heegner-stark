module

public import LandauSiegel.Corollary8_4.Reduction

@[expose] public section

open scoped BigOperators
open Finset

namespace LandauSiegel

theorem mfun_sub_le_int_of (Hpsi : ∀ X : ℕ, 50 ≤ X → Chebyshev.psi (X : ℝ) ≤ Real.log 4 * X)
    (Htail : ∀ X Y : ℕ, 50 ≤ X → X ≤ Y → TΛ Y - TΛ X ≤ 0.45)
    (X Y : ℕ) (hX : 50 ≤ X) (hXY : X ≤ Y) :
    PΛ X - Real.log X - (PΛ Y - Real.log Y) ≤ 1.96 := by
  have hX1 : 1 ≤ X := by omega
  have hY1 : 1 ≤ Y := by omega
  have hA1 := AΛ_ge_log Y hY1
  have hA2 := AΛ_le_of_psi_bound Hpsi hX
  have ht := Htail X Y hX hXY
  have hl := log_add_one_div_le hX
  have hlog4 : Real.log 4 ≤ 1.387 := by
    have h : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h2 := Real.log_two_lt_d9
    rw [h]; linarith
  have e1 : PΛ X = AΛ X - TΛ X := by rw [TΛ]; ring
  have e2 : PΛ Y = AΛ Y - TΛ Y := by rw [TΛ]; ring
  rw [e1, e2]
  linarith

theorem mfun_sub_le_two_of (Hpsi : ∀ X : ℕ, 50 ≤ X → Chebyshev.psi (X : ℝ) ≤ Real.log 4 * X)
    (Htail : ∀ X Y : ℕ, 50 ≤ X → X ≤ Y → TΛ Y - TΛ X ≤ 0.45)
    (x y : ℝ) (hx : 50 ≤ x) (hxy : x ≤ y) : mfun x - mfun y ≤ 2 := by
  have hy : 50 ≤ y := le_trans hx hxy
  have hX : 50 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hY : 50 ≤ ⌊y⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hXY : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono hxy
  have hYpos : (0 : ℝ) < (⌊y⌋₊ : ℝ) := by
    have : 0 < ⌊y⌋₊ := by omega
    exact_mod_cast this
  have h1 := mfun_sub_le_int_of Hpsi Htail ⌊x⌋₊ ⌊y⌋₊ hX hXY
  have hmx : mfun x = PΛ ⌊x⌋₊ - Real.log x := rfl
  have hmy : mfun y = PΛ ⌊y⌋₊ - Real.log y := rfl
  have hlx : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x := by
    apply Real.log_le_log (by positivity)
    exact Nat.floor_le (by linarith)
  have hly : Real.log y - Real.log (⌊y⌋₊ : ℝ) ≤ 1 / 50 := by
    have hfl : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
    have hy1 : (1 : ℝ) ≤ (⌊y⌋₊ : ℝ) := by
      have : 1 ≤ ⌊y⌋₊ := by omega
      exact_mod_cast this
    have hY50 : (50 : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast hY
    have hq : y / (⌊y⌋₊ : ℝ) ≤ 1 + 1 / 50 := by
      rw [div_le_iff₀ hYpos]
      have h2 : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
      nlinarith
    have hlog : Real.log y - Real.log (⌊y⌋₊ : ℝ) = Real.log (y / (⌊y⌋₊ : ℝ)) := by
      rw [Real.log_div (by linarith) hYpos.ne']
    rw [hlog]
    calc Real.log (y / (⌊y⌋₊ : ℝ)) ≤ y / (⌊y⌋₊ : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (by apply div_pos <;> linarith)
      _ ≤ 1 / 50 := by linarith
  rw [hmx, hmy]
  linarith


end LandauSiegel
