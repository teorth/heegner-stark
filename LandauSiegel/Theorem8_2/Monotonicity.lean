/-
Monotonicity of the tenth-discriminant test function `F` of Section "No tenth discriminant"
of Blomer--Green--Pascadi--Pratt--Silberman--Tao.

TeX: F(s) := -s/(4π) + ½ log s + log(s/π) + A(s/π) + B(s, s/π) + 2 + log 13 + 2 log s / s².

This file proves `AntitoneOn F (Ici s0)`, `s0 = √50000`, which is task (3) of the
paper's derivative discussion (and completes tasks (1),(2),(3)).
-/
module

public import LandauSiegel.Theorem5_2

@[expose] public section

open scoped BigOperators

namespace LandauSiegel
namespace Theorem8_2

open LandauSiegel.Theorem5_2 (Aparam Bparam)

/-! ## Helper: monotonicity toolkit -/

/-- Antitone functions combine additively. -/
theorem antitoneOn_add {f g : ℝ → ℝ} {s : Set ℝ} (hf : AntitoneOn f s) (hg : AntitoneOn g s) :
    AntitoneOn (fun x => f x + g x) s := by
  intro x hx y hy hxy
  have h1 := hf hx hy hxy
  have h2 := hg hx hy hxy
  show f y + g y ≤ f x + g x
  linarith

/-- A nonnegative constant multiple of an antitone function is antitone. -/
theorem antitoneOn_const_mul {f : ℝ → ℝ} {s : Set ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : AntitoneOn f s) : AntitoneOn (fun x => c * f x) s := by
  intro x hx y hy hxy
  have h := hf hx hy hxy
  show c * f y ≤ c * f x
  exact mul_le_mul_of_nonneg_left h hc

/-- Adding a constant preserves antitonicity. -/
theorem antitoneOn_const_add {f : ℝ → ℝ} {s : Set ℝ} {c : ℝ} (hf : AntitoneOn f s) :
    AntitoneOn (fun x => c + f x) s := by
  intro x hx y hy hxy
  have h := hf hx hy hxy
  show c + f y ≤ c + f x
  linarith

/-- Product of two nonnegative antitone functions is antitone. -/
theorem antitoneOn_mul {f g : ℝ → ℝ} {s : Set ℝ} (hf : AntitoneOn f s) (hg : AntitoneOn g s)
    (hf0 : ∀ x ∈ s, 0 ≤ f x) (hg0 : ∀ x ∈ s, 0 ≤ g x) :
    AntitoneOn (fun x => f x * g x) s := by
  intro x hx y hy hxy
  have h1 := hf hx hy hxy
  have h2 := hg hx hy hxy
  show f y * g y ≤ f x * g x
  exact mul_le_mul h1 h2 (hg0 y hy) (hf0 x hx)

/-! ## Atom: `t ↦ (a + b t)/e^t` is antitone on `[1, ∞)` for `a, b > 0` -/

theorem antitoneOn_exp_neg : AntitoneOn (fun t : ℝ => Real.exp (-t)) (Set.Ici 1) := by
  intro x _ y _ hxy
  exact Real.exp_le_exp.mpr (by linarith)

theorem antitoneOn_t_mul_exp_neg : AntitoneOn (fun t : ℝ => t * Real.exp (-t)) (Set.Ici 1) := by
  intro x hx y hy hxy
  have hx1 : Real.exp 1 ≤ Real.exp x := Real.exp_le_exp.mpr hx
  have hy1 : Real.exp 1 ≤ Real.exp y := Real.exp_le_exp.mpr hy
  have hxy' : Real.exp x ≤ Real.exp y := Real.exp_le_exp.mpr hxy
  have key := Real.log_div_self_antitoneOn hx1 hy1 hxy'
  show y * Real.exp (-y) ≤ x * Real.exp (-x)
  simp only [Real.log_exp, Real.exp_neg, div_eq_mul_inv] at key ⊢
  exact key

theorem affine_div_exp_eq (a b t : ℝ) :
    (a + b * t) / Real.exp t = a * Real.exp (-t) + b * (t * Real.exp (-t)) := by
  rw [Real.exp_neg, div_eq_mul_inv]
  ring

theorem antitoneOn_affine_div_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    AntitoneOn (fun t : ℝ => (a + b * t) / Real.exp t) (Set.Ici 1) := by
  intro x hx y hy hxy
  have h1 : Real.exp (-y) ≤ Real.exp (-x) := antitoneOn_exp_neg hx hy hxy
  have h2 : y * Real.exp (-y) ≤ x * Real.exp (-x) := antitoneOn_t_mul_exp_neg hx hy hxy
  have ha' : (0 : ℝ) ≤ a := le_of_lt ha
  have hb' : (0 : ℝ) ≤ b := le_of_lt hb
  have key : a * Real.exp (-y) + b * (y * Real.exp (-y)) ≤
      a * Real.exp (-x) + b * (x * Real.exp (-x)) := by
    have h3 := mul_le_mul_of_nonneg_left h1 ha'
    have h4 := mul_le_mul_of_nonneg_left h2 hb'
    linarith
  show (a + b * y) / Real.exp y ≤ (a + b * x) / Real.exp x
  rw [affine_div_exp_eq, affine_div_exp_eq]
  exact key


/-! ## `Aparam` is antitone on `[1, ∞)` -/

/-- Normal form of `Aparam` as `3 u² v` with `u`, `v` built from `(a + b t)/e^t`. -/
theorem Aparam_eq (t : ℝ) :
    Aparam t = 3 * (1 + (1 / 2) * ((2 + 13 * t) / Real.exp t)) ^ 2 *
      (Real.log 4 + 4 / 13 + (1 / 2) * ((Real.log 4 + 5 * t) / Real.exp t)) := by
  unfold Aparam
  have hE : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  field_simp
  ring

theorem antitoneOn_Aparam_aux1 :
    AntitoneOn (fun t : ℝ => 1 + (1 / 2) * ((2 + 13 * t) / Real.exp t)) (Set.Ici 1) := by
  have hf : AntitoneOn (fun t : ℝ => (2 + 13 * t) / Real.exp t) (Set.Ici 1) :=
    antitoneOn_affine_div_exp (by norm_num) (by norm_num)
  exact antitoneOn_const_add (antitoneOn_const_mul (by norm_num) hf)

theorem antitoneOn_Aparam_aux2 :
    AntitoneOn (fun t : ℝ => Real.log 4 + 4 / 13 + (1 / 2) * ((Real.log 4 + 5 * t) / Real.exp t))
      (Set.Ici 1) := by
  have hf : AntitoneOn (fun t : ℝ => (Real.log 4 + 5 * t) / Real.exp t) (Set.Ici 1) :=
    antitoneOn_affine_div_exp (Real.log_pos (by norm_num : (1:ℝ) < 4)) (by norm_num)
  exact antitoneOn_const_add (antitoneOn_const_mul (by norm_num) hf)

theorem antitoneOn_Aparam : AntitoneOn Aparam (Set.Ici 1) := by
  intro x hx y hy hxy
  rw [Aparam_eq x, Aparam_eq y]
  set f : ℝ → ℝ := fun t => (2 + 13 * t) / Real.exp t with hf_def
  set g : ℝ → ℝ := fun t => (Real.log 4 + 5 * t) / Real.exp t with hg_def
  have hfanti : f y ≤ f x :=
    (antitoneOn_affine_div_exp (a := 2) (b := 13) (by norm_num) (by norm_num)) hx hy hxy
  have hganti : g y ≤ g x :=
    (antitoneOn_affine_div_exp (a := Real.log 4) (b := 5)
      (Real.log_pos (by norm_num : (1:ℝ) < 4)) (by norm_num)) hx hy hxy
  have hx1 : (1 : ℝ) ≤ x := hx
  have hy1 : (1 : ℝ) ≤ y := hy
  have hlog4 : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num : (1:ℝ) < 4)
  -- positivity of `f`, `g` on the range
  have hfx_pos : 0 < f x := by
    have h1 : (0 : ℝ) < Real.exp x := Real.exp_pos x
    have h2 : (0 : ℝ) < 2 + 13 * x := by linarith
    exact div_pos h2 h1
  have hfy_pos : 0 < f y := by
    have h1 : (0 : ℝ) < Real.exp y := Real.exp_pos y
    have h2 : (0 : ℝ) < 2 + 13 * y := by linarith
    exact div_pos h2 h1
  have hgx_pos : 0 < g x := by
    exact div_pos (by linarith) (Real.exp_pos x)
  have hgy_pos : 0 < g y := by
    exact div_pos (by linarith) (Real.exp_pos y)
  set ux : ℝ := 1 + (1 / 2) * f x with hux_def
  set uy : ℝ := 1 + (1 / 2) * f y with huy_def
  set vx : ℝ := Real.log 4 + 4 / 13 + (1 / 2) * g x with hvx_def
  set vy : ℝ := Real.log 4 + 4 / 13 + (1 / 2) * g y with hvy_def
  have huyx : uy ≤ ux := by rw [huy_def, hux_def]; linarith
  have hvyx : vy ≤ vx := by rw [hvy_def, hvx_def]; linarith
  have huy_pos : 0 < uy := by rw [huy_def]; linarith
  have hvy_pos : 0 < vy := by rw [hvy_def]; linarith
  have hsq : uy ^ 2 ≤ ux ^ 2 := pow_le_pow_left₀ (le_of_lt huy_pos) huyx 2
  show 3 * uy ^ 2 * vy ≤ 3 * ux ^ 2 * vx
  have step1 : (3 : ℝ) * uy ^ 2 ≤ 3 * ux ^ 2 := by linarith
  have step3 : 0 ≤ (3 : ℝ) * ux ^ 2 := by positivity
  exact mul_le_mul step1 hvyx (le_of_lt hvy_pos) step3

/-! ## Elementary bounds for `s₀ = √50000` -/

/-- The endpoint `s₀ = √50000` of the paper. -/
noncomputable def tenthS0 : ℝ := Real.sqrt 50000

theorem tenthS0_sq : tenthS0 ^ 2 = 50000 := by
  rw [tenthS0, Real.sq_sqrt (by norm_num)]

theorem le_tenthS0 : (223 : ℝ) ≤ tenthS0 := by
  have h : (223 : ℝ) ^ 2 ≤ (50000 : ℝ) := by norm_num
  calc (223 : ℝ) = Real.sqrt ((223 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ ≤ Real.sqrt 50000 := Real.sqrt_le_sqrt h
    _ = tenthS0 := rfl

theorem tenthS0_pos : 0 < tenthS0 := by
  have := le_tenthS0; linarith

theorem one_le_tenthS0 : (1 : ℝ) ≤ tenthS0 := by
  have := le_tenthS0; linarith

theorem six_pi_le_tenthS0 : 6 * Real.pi ≤ tenthS0 := by
  have h := Real.pi_lt_d2
  have := le_tenthS0
  linarith

theorem one_le_tenthS0_div_pi : (1 : ℝ) ≤ tenthS0 / Real.pi := by
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have h := le_tenthS0
  rw [le_div_iff₀ hpi0]
  linarith

theorem exp_one_le_tenthS0 : Real.exp 1 ≤ tenthS0 := by
  have h := Real.exp_one_lt_three
  have := le_tenthS0
  linarith

/-- Restriction of an antitone function to a smaller set. -/
theorem antitoneOn_mono {f : ℝ → ℝ} {s t : Set ℝ} (h : AntitoneOn f s) (hst : t ⊆ s) :
    AntitoneOn f t :=
  fun _ hx _ hy hxy => h (hst hx) (hst hy) hxy

theorem antitoneOn_one_div : AntitoneOn (fun s : ℝ => 1 / s) (Set.Ici 1) := by
  intro x hx y _ hxy
  have hx1 : (1 : ℝ) ≤ x := hx
  exact one_div_le_one_div_of_le (by linarith) hxy

theorem antitoneOn_log_div_self :
    AntitoneOn (fun s : ℝ => Real.log s / s) (Set.Ici (Real.exp 1)) :=
  Real.log_div_self_antitoneOn

/-- `log s / s + 2 log 2 / s` is antitone. -/
theorem antitoneOn_log_div_self_add :
    AntitoneOn (fun s : ℝ => Real.log s / s + 2 * Real.log 2 * (1 / s))
      (Set.Ici (Real.exp 1)) := by
  have h1 : AntitoneOn (fun s : ℝ => Real.log s / s) (Set.Ici (Real.exp 1)) :=
    antitoneOn_log_div_self
  have h2 : AntitoneOn (fun s : ℝ => 1 / s) (Set.Ici (Real.exp 1)) :=
    antitoneOn_mono antitoneOn_one_div (by
      intro s hs
      have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
      exact le_trans this hs)
  exact antitoneOn_add h1 (antitoneOn_const_mul (by positivity) h2)

/-- `2 log s / s²` is antitone on `[e, ∞)`. -/
theorem antitoneOn_two_log_div_sq :
    AntitoneOn (fun s : ℝ => 2 * Real.log s / s ^ 2) (Set.Ici (Real.exp 1)) := by
  have h1 : AntitoneOn (fun s : ℝ => Real.log s / s) (Set.Ici (Real.exp 1)) :=
    antitoneOn_log_div_self
  have h0 : ∀ s ∈ Set.Ici (Real.exp 1), 0 ≤ Real.log s / s := by
    intro s hs
    have hs1 : (1 : ℝ) ≤ s := le_trans (Real.one_le_exp (by norm_num)) hs
    have hs0 : 0 < s := by linarith
    exact div_nonneg (Real.log_nonneg hs1) (le_of_lt hs0)
  have h1' : ∀ s ∈ Set.Ici (Real.exp 1), 0 ≤ 1 / s := by
    intro s hs
    have hs1 : (1 : ℝ) ≤ s := le_trans (Real.one_le_exp (by norm_num)) hs
    positivity
  have h2 : AntitoneOn (fun s : ℝ => 1 / s) (Set.Ici (Real.exp 1)) :=
    antitoneOn_mono antitoneOn_one_div (by
      intro s hs
      have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
      exact le_trans this hs)
  have h3 : AntitoneOn (fun s : ℝ => Real.log s / s * (1 / s)) (Set.Ici (Real.exp 1)) :=
    antitoneOn_mul h1 h2 h0 h1'
  have h4 : AntitoneOn (fun s : ℝ => 2 * (Real.log s / s * (1 / s))) (Set.Ici (Real.exp 1)) :=
    antitoneOn_const_mul (by norm_num) h3
  refine antitoneOn_mono ?_ (fun s hs => hs)
  intro x hx y hy hxy
  have := h4 hx hy hxy
  show 2 * Real.log y / y ^ 2 ≤ 2 * Real.log x / x ^ 2
  calc 2 * Real.log y / y ^ 2 = 2 * (Real.log y / y * (1 / y)) := by field_simp
    _ ≤ 2 * (Real.log x / x * (1 / x)) := this
    _ = 2 * Real.log x / x ^ 2 := by field_simp

/-! ## `Bparam s (s/π)` is antitone for `s ≥ s₀` -/

theorem Bparam_eq {s : ℝ} (hs : s ≠ 0) :
    Bparam s (s / Real.pi) =
      (1 + 3 * Real.exp (-(s / Real.pi))) *
        (1 / 13 + (Real.pi / 13) * (Real.log s / s + 2 * Real.log 2 * (1 / s))) := by
  have h1 : (3 : ℝ) / Real.exp (s / Real.pi) = 3 * Real.exp (-(s / Real.pi)) := by
    rw [Real.exp_neg, div_eq_mul_inv]
  have h2 : (2 * Real.log s + 4 * Real.log 2) / (26 * (s / Real.pi)) =
      (Real.pi / 13) * (Real.log s / s + 2 * Real.log 2 * (1 / s)) := by
    rw [div_eq_iff (by positivity)]
    field_simp
    ring
  unfold Bparam
  rw [h1, h2]

theorem exp_neg_div_pi_antitone :
    AntitoneOn (fun s : ℝ => Real.exp (-(s / Real.pi))) Set.univ := by
  intro x _ y _ hxy
  apply Real.exp_le_exp.mpr
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hstep : x / Real.pi ≤ y / Real.pi := div_le_div_of_nonneg_right hxy (le_of_lt hpi)
  linarith

theorem antitoneOn_Bparam_diag :
    AntitoneOn (fun s : ℝ => Bparam s (s / Real.pi)) (Set.Ici tenthS0) := by
  intro x hx y hy hxy
  have hx1 : tenthS0 ≤ x := hx
  have hy1 : tenthS0 ≤ y := hy
  have hx0 : 0 < x := lt_of_lt_of_le tenthS0_pos hx1
  have hy0 : 0 < y := lt_of_lt_of_le tenthS0_pos hy1
  show Bparam y (y / Real.pi) ≤ Bparam x (x / Real.pi)
  rw [Bparam_eq (ne_of_gt hy0), Bparam_eq (ne_of_gt hx0)]
  have hf1 : Real.exp (-(y / Real.pi)) ≤ Real.exp (-(x / Real.pi)) :=
    exp_neg_div_pi_antitone (Set.mem_univ x) (Set.mem_univ y) hxy
  have hxe : Real.exp 1 ≤ x := le_trans exp_one_le_tenthS0 hx1
  have hye : Real.exp 1 ≤ y := le_trans exp_one_le_tenthS0 hy1
  have hf2 : Real.log y / y + 2 * Real.log 2 * (1 / y) ≤
      Real.log x / x + 2 * Real.log 2 * (1 / x) :=
    antitoneOn_log_div_self_add hxe hye hxy
  -- positivity
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hy1' : (1 : ℝ) ≤ y := by have := le_tenthS0; linarith
  have hx1' : (1 : ℝ) ≤ x := by have := le_tenthS0; linarith
  have hylog : 0 ≤ Real.log y / y :=
    div_nonneg (Real.log_nonneg hy1') (le_of_lt hy0)
  have hyinv : 0 ≤ 2 * Real.log 2 * (1 / y) := by
    have : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have h2pos : 0 < 1 / 13 + (Real.pi / 13) * (Real.log y / y + 2 * Real.log 2 * (1 / y)) := by
    have hnn : 0 ≤ (Real.pi / 13) * (Real.log y / y + 2 * Real.log 2 * (1 / y)) := by positivity
    linarith
  have h2x_nonneg :
      0 ≤ 1 / 13 + (Real.pi / 13) * (Real.log x / x + 2 * Real.log 2 * (1 / x)) := by
    have hxlog : 0 ≤ Real.log x / x :=
      div_nonneg (Real.log_nonneg hx1') (le_of_lt hx0)
    have hxinv : 0 ≤ 2 * Real.log 2 * (1 / x) := by
      have : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    have hnn : 0 ≤ (Real.pi / 13) * (Real.log x / x + 2 * Real.log 2 * (1 / x)) := by positivity
    linarith
  have h1le : 1 + 3 * Real.exp (-(y / Real.pi)) ≤ 1 + 3 * Real.exp (-(x / Real.pi)) := by
    have := mul_le_mul_of_nonneg_left hf1 (show (0 : ℝ) ≤ 3 by norm_num)
    linarith
  have h2le : 1 / 13 + (Real.pi / 13) * (Real.log y / y + 2 * Real.log 2 * (1 / y)) ≤
      1 / 13 + (Real.pi / 13) * (Real.log x / x + 2 * Real.log 2 * (1 / x)) := by
    have hnn : (0 : ℝ) ≤ Real.pi / 13 := by positivity
    have := mul_le_mul_of_nonneg_left hf2 hnn
    linarith
  have h1x_nonneg : 0 ≤ 1 + 3 * Real.exp (-(x / Real.pi)) := by positivity
  exact mul_le_mul h1le h2le (le_of_lt h2pos) h1x_nonneg

/-! ## The polynomial part of `F` -/

theorem antitoneOn_tenthPsi :
    AntitoneOn (fun s : ℝ => -(s / (4 * Real.pi)) + (1 / 2) * Real.log s +
      Real.log (s / Real.pi)) (Set.Ici tenthS0) := by
  intro x hx y hy hxy
  show -(y / (4 * Real.pi)) + (1 / 2) * Real.log y + Real.log (y / Real.pi) ≤
    -(x / (4 * Real.pi)) + (1 / 2) * Real.log x + Real.log (x / Real.pi)
  have hx1 : tenthS0 ≤ x := hx
  have hy1 : tenthS0 ≤ y := hy
  have hx0 : 0 < x := lt_of_lt_of_le tenthS0_pos hx1
  have hy0 : 0 < y := lt_of_lt_of_le tenthS0_pos hy1
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hlog : Real.log (y / Real.pi) - Real.log (x / Real.pi) = Real.log y - Real.log x := by
    rw [Real.log_div (ne_of_gt hy0) (ne_of_gt hpi),
      Real.log_div (ne_of_gt hx0) (ne_of_gt hpi)]
    ring
  have hstep1 : Real.log y - Real.log x ≤ (y - x) / x := by
    have h := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
    rw [Real.log_div (ne_of_gt hy0) (ne_of_gt hx0)] at h
    have heq : y / x - 1 = (y - x) / x := by field_simp
    linarith
  have hstep2 : ((3 : ℝ) / 2) / x ≤ 1 / (4 * Real.pi) := by
    rw [div_le_div_iff₀ hx0 (by positivity)]
    have := six_pi_le_tenthS0
    linarith
  have hxy' : (0 : ℝ) ≤ y - x := by linarith
  have hstep3 : ((3 : ℝ) / 2) * ((y - x) / x) ≤ (y - x) / (4 * Real.pi) := by
    have h := mul_le_mul_of_nonneg_right hstep2 hxy'
    calc ((3 : ℝ) / 2) * ((y - x) / x) = (((3 : ℝ) / 2) / x) * (y - x) := by field_simp
      _ ≤ (1 / (4 * Real.pi)) * (y - x) := h
      _ = (y - x) / (4 * Real.pi) := by field_simp
  have hmain : ((3 : ℝ) / 2) * (Real.log y - Real.log x) ≤ (y - x) / (4 * Real.pi) := by
    have h := mul_le_mul_of_nonneg_left hstep1 (show (0 : ℝ) ≤ 3 / 2 by norm_num)
    linarith
  have hsub : (y - x) / (4 * Real.pi) = y / (4 * Real.pi) - x / (4 * Real.pi) := by
    field_simp
  linarith

/-! ## The test function `F` -/

/-- `F(s) = -s/(4π) + ½ log s + log(s/π) + A(s/π) + B(s,s/π) + 2 + log 13 + 2 log s/s²`,
equation `Fs-def` of the source. -/
noncomputable def tenthF (s : ℝ) : ℝ :=
  -(s / (4 * Real.pi)) + (1 / 2) * Real.log s + Real.log (s / Real.pi) +
    Aparam (s / Real.pi) + Bparam s (s / Real.pi) + 2 + Real.log 13 +
      2 * Real.log s / s ^ 2

theorem tenthF_eq (s : ℝ) :
    tenthF s = (-(s / (4 * Real.pi)) + (1 / 2) * Real.log s + Real.log (s / Real.pi)) +
      Aparam (s / Real.pi) + Bparam s (s / Real.pi) + (2 + Real.log 13) +
        2 * Real.log s / s ^ 2 := by
  unfold tenthF
  ring

/-- **The derivative bound of the source**: `F` is antitone on `[√50000, ∞)`. -/
theorem tenthF_antitoneOn : AntitoneOn tenthF (Set.Ici tenthS0) := by
  intro x hx y hy hxy
  have hx1 : tenthS0 ≤ x := hx
  have hy1 : tenthS0 ≤ y := hy
  have hpi : (0 : ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
  have hpsi := antitoneOn_tenthPsi hx hy hxy
  have hA : Aparam (y / Real.pi) ≤ Aparam (x / Real.pi) := by
    refine antitoneOn_Aparam ?_ ?_ ?_
    · exact le_trans one_le_tenthS0_div_pi (div_le_div_of_nonneg_right hx1 hpi)
    · exact le_trans one_le_tenthS0_div_pi (div_le_div_of_nonneg_right hy1 hpi)
    · exact div_le_div_of_nonneg_right hxy hpi
  have hB := antitoneOn_Bparam_diag hx hy hxy
  have hT : 2 * Real.log y / y ^ 2 ≤ 2 * Real.log x / x ^ 2 := by
    have h := antitoneOn_two_log_div_sq (le_trans exp_one_le_tenthS0 hx1)
      (le_trans exp_one_le_tenthS0 hy1) hxy
    exact h
  rw [tenthF_eq x, tenthF_eq y]
  linarith

theorem tenthF_le_endpoint {s : ℝ} (hs : tenthS0 ≤ s) : tenthF s ≤ tenthF tenthS0 :=
  tenthF_antitoneOn (Set.mem_Ici.mpr (le_refl tenthS0)) (Set.mem_Ici.mpr hs) hs

/-- If the endpoint value is below `-1/10`, so is every value to its right. -/
theorem tenthF_lt_of_endpoint {s : ℝ} (h : tenthF tenthS0 < -1 / 10) (hs : tenthS0 ≤ s) :
    tenthF s < -1 / 10 :=
  lt_of_le_of_lt (tenthF_le_endpoint hs) h

/-! ## Consumption: equation `left-opt-2` forces `F(s) > -1/10`

This is the paper's chain
`0 ≤ left-opt-2 ≤ F(s) + π(δ + δ²/4)/s`, `δ = t - s/π ∈ [0,1)`, whence
`F(s) ≥ -π(δ + δ²/4)/s > -1/10` for `s ≥ 50`.

The two monotonicity transfers in the *second* argument (`A(t) ≤ A(s/π)` and
`B(s,t) ≤ B(s,s/π)`) are partly discharged here: `A` is handled from
`antitoneOn_Aparam`; the `B` transfer is taken as an explicit hypothesis so that the
statement can be instantiated by whoever proves it. -/

/-- `Bparam s ·` is antitone on `[s/π, ∞)` for `s ≥ 1`: this is the `B`-transfer
`B(s,t) ≤ B(s,s/π)` used in the source. -/
theorem Bparam_antitoneOn_snd {s : ℝ} (hs : 1 ≤ s) :
    AntitoneOn (fun t : ℝ => Bparam s t) (Set.Ici (s / Real.pi)) := by
  intro x hx y hy hxy
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hs0 : (0 : ℝ) < s := by linarith
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (by positivity) hx
  have hy0 : (0 : ℝ) < y := lt_of_lt_of_le (by positivity) hy
  show (1 + 3 / Real.exp y) * (1 / 13 + (2 * Real.log s + 4 * Real.log 2) / (26 * y)) ≤
    (1 + 3 / Real.exp x) * (1 / 13 + (2 * Real.log s + 4 * Real.log 2) / (26 * x))
  have hexp : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
  have hexp1 : 3 / Real.exp y ≤ 3 / Real.exp x := by
    have h1 : (3 : ℝ) / Real.exp y = 3 * Real.exp (-y) := by
      rw [Real.exp_neg, div_eq_mul_inv]
    have h2 : (3 : ℝ) / Real.exp x = 3 * Real.exp (-x) := by
      rw [Real.exp_neg, div_eq_mul_inv]
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hexp (by norm_num)
  have hc : (0 : ℝ) ≤ 2 * Real.log s + 4 * Real.log 2 := by
    have h1 : (0 : ℝ) ≤ Real.log s := Real.log_nonneg hs
    have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have hfrac : (2 * Real.log s + 4 * Real.log 2) / (26 * y) ≤
      (2 * Real.log s + 4 * Real.log 2) / (26 * x) := by
    have := div_le_div_of_nonneg_left hc (by linarith : (0 : ℝ) < 26 * x)
      (by linarith : 26 * x ≤ 26 * y)
    exact this
  have h1le : 1 + 3 / Real.exp y ≤ 1 + 3 / Real.exp x := by linarith
  have h2le : 1 / 13 + (2 * Real.log s + 4 * Real.log 2) / (26 * y) ≤
      1 / 13 + (2 * Real.log s + 4 * Real.log 2) / (26 * x) := by linarith
  have h2pos : 0 < 1 / 13 + (2 * Real.log s + 4 * Real.log 2) / (26 * y) := by
    have hnn : 0 ≤ (2 * Real.log s + 4 * Real.log 2) / (26 * y) :=
      div_nonneg hc (by linarith)
    linarith
  have h1x_nonneg : 0 ≤ 1 + 3 / Real.exp x := by positivity
  exact mul_le_mul h1le h2le (le_of_lt h2pos) h1x_nonneg

/-! ## The paper's `C(t)` step: Corollary 8.4 gives `C(t) ≤ 2 + log 13`

`C(t) := log 13 + m(13t/2) - m(e^t)`, and for `t ≥ 10` Corollary 8.4
(`m(x) - m(y) ≤ 2` for `50 ≤ x ≤ y`) applies with `x = 13t/2`, `y = e^t`.
The hypothesis `hcor` below is exactly Corollary 8.4, so this lemma consumes it
rather than assuming a bound. -/

/-- `13 t / 2 ≤ e^t` for `t ≥ 10`. -/
theorem thirteen_mul_div_two_le_exp {t : ℝ} (ht : 10 ≤ t) : 13 * t / 2 ≤ Real.exp t := by
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have h1 : t ^ 3 / 6 ≤ Real.exp t := by
    have h := Real.pow_div_factorial_le_exp (x := t) ht0 3
    norm_num at h
    exact h
  have h2 : 13 * t / 2 ≤ t ^ 3 / 6 := by nlinarith [sq_nonneg t, ht]
  linarith

/-- Equation `C-upper`: `C(t) ≤ 2 + log 13` for `t ≥ 10`, from Corollary 8.4. -/
theorem C_le_two_add_log13 {t : ℝ} (ht : 10 ≤ t)
    (hcor : ∀ x y : ℝ, 50 ≤ x → x ≤ y → mfun x - mfun y ≤ 2) :
    Real.log 13 + mfun (13 * t / 2) - mfun (Real.exp t) ≤ 2 + Real.log 13 := by
  have hx50 : (50 : ℝ) ≤ 13 * t / 2 := by linarith
  have hxy : 13 * t / 2 ≤ Real.exp t := thirteen_mul_div_two_le_exp ht
  have := hcor (13 * t / 2) (Real.exp t) hx50 hxy
  linarith

/-- Substituting `C-upper` into `left-opt` gives `left-opt-2`. -/
theorem left_opt_two_of_left_opt {s t C : ℝ} (hC : C ≤ 2 + Real.log 13)
    (h : 0 ≤ -(1 / 2) * t + (1 / 2) * Real.log s + Real.log t + Aparam t +
      Bparam s t + C + Real.pi * t ^ 2 / (4 * s) + 2 * Real.log s / s ^ 2) :
    0 ≤ -(1 / 2) * t + (1 / 2) * Real.log s + Real.log t + Aparam t + Bparam s t +
      2 + Real.log 13 + Real.pi * t ^ 2 / (4 * s) + 2 * Real.log s / s ^ 2 := by
  linarith

/-- Both paper steps at once: `left-opt` with `C = C(t)` closed by Corollary 8.4
yields `left-opt-2`. -/
theorem left_opt_two_of_left_opt_C {s t : ℝ} (ht : 10 ≤ t)
    (hcor : ∀ x y : ℝ, 50 ≤ x → x ≤ y → mfun x - mfun y ≤ 2)
    (h : 0 ≤ -(1 / 2) * t + (1 / 2) * Real.log s + Real.log t + Aparam t +
      Bparam s t + (Real.log 13 + mfun (13 * t / 2) - mfun (Real.exp t)) +
      Real.pi * t ^ 2 / (4 * s) + 2 * Real.log s / s ^ 2) :
    0 ≤ -(1 / 2) * t + (1 / 2) * Real.log s + Real.log t + Aparam t + Bparam s t +
      2 + Real.log 13 + Real.pi * t ^ 2 / (4 * s) + 2 * Real.log s / s ^ 2 :=
  left_opt_two_of_left_opt (C_le_two_add_log13 ht hcor) (by linarith)

/-- `Aparam t ≤ Aparam (s/π)` for `t ∈ [s/π, ∞)`, `s ≥ 50`. -/
theorem Aparam_le_Aparam_div_pi {s t : ℝ} (hs : 50 ≤ s) (hst : s / Real.pi ≤ t) :
    Aparam t ≤ Aparam (s / Real.pi) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hspos : 0 < s / Real.pi := by positivity
  have hs1 : (1 : ℝ) ≤ s / Real.pi := by
    rw [le_div_iff₀ hpi]
    nlinarith [Real.pi_lt_four]
  exact antitoneOn_Aparam (Set.mem_Ici.mpr hs1) (Set.mem_Ici.mpr (le_trans hs1 hst)) hst

/-- The numerical end of the paper's chain: `π(δ + δ²/4)/s < 1/10` for `0 ≤ δ < 1`, `s ≥ 50`. -/
theorem pi_delta_bound {s δ : ℝ} (hs : 50 ≤ s) (h0 : 0 ≤ δ) (h1 : δ < 1) :
    Real.pi * (δ + δ ^ 2 / 4) / s < 1 / 10 := by
  have hspos : (0 : ℝ) < s := by linarith
  have hb : δ + δ ^ 2 / 4 < 5 / 4 := by nlinarith
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have step1 : Real.pi * (δ + δ ^ 2 / 4) < 4 * (5 / 4) := by nlinarith
  have step2 : Real.pi * (δ + δ ^ 2 / 4) / s < (4 * (5 / 4)) / s := by
    rw [div_lt_div_iff_of_pos_right hspos]
    exact step1
  have step3 : (4 * (5 : ℝ) / 4) / s ≤ 1 / 10 := by
    rw [div_le_div_iff₀ hspos (by norm_num)]
    linarith
  linarith

/-- **Equation `left-opt-2` implies `F(s) > -1/10`.** -/
theorem tenthF_gt_neg_one_tenth {s t : ℝ} (hs : 50 ≤ s)
    (hst : s / Real.pi ≤ t) (ht1 : t < s / Real.pi + 1)
    (hB : Bparam s t ≤ Bparam s (s / Real.pi))
    (hmain : 0 ≤ -(1 / 2) * t + (1 / 2) * Real.log s + Real.log t + Aparam t +
      Bparam s t + 2 + Real.log 13 + Real.pi * t ^ 2 / (4 * s) +
      2 * Real.log s / s ^ 2) :
    -1 / 10 < tenthF s := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hspos : (0 : ℝ) < s := by linarith
  have hspi : (0 : ℝ) < s / Real.pi := by positivity
  set δ : ℝ := t - s / Real.pi with hδdef
  have hδ0 : 0 ≤ δ := by rw [hδdef]; linarith
  have hδ1 : δ < 1 := by rw [hδdef]; linarith
  have ht : t = s / Real.pi + δ := by rw [hδdef]; ring
  have htpos : (0 : ℝ) < t := by rw [ht]; positivity
  -- algebra: `-t/2 + πt²/(4s) = -s/(4π) + πδ²/(4s)`
  have hquad : -(1 / 2) * t + Real.pi * t ^ 2 / (4 * s) =
      -(s / (4 * Real.pi)) + Real.pi * δ ^ 2 / (4 * s) := by
    rw [ht]; field_simp; ring
  -- `log t ≤ log (s/π) + πδ/s`
  have hlogt : Real.log t ≤ Real.log (s / Real.pi) + Real.pi * δ / s := by
    have h := Real.log_le_sub_one_of_pos (div_pos htpos hspi)
    rw [Real.log_div (ne_of_gt htpos) (ne_of_gt hspi)] at h
    have heq : t / (s / Real.pi) - 1 = Real.pi * δ / s := by
      rw [hδdef]; field_simp
    linarith
  have hAt : Aparam t ≤ Aparam (s / Real.pi) := Aparam_le_Aparam_div_pi hs hst
  have hAs : Aparam (s / Real.pi) = Aparam (s / Real.pi) := rfl
  -- main inequality
  have key : -(Real.pi * δ ^ 2 / (4 * s)) + -(Real.pi * δ / s) ≤ tenthF s := by
    rw [tenthF_eq]
    linarith
  have hcomb : Real.pi * (δ + δ ^ 2 / 4) / s = Real.pi * δ ^ 2 / (4 * s) + Real.pi * δ / s := by
    field_simp; ring
  have hpos : Real.pi * (δ + δ ^ 2 / 4) / s < 1 / 10 := pi_delta_bound hs hδ0 hδ1
  linarith

/-- `left-opt-2` implies `F(s) > -1/10`, with the `B`-transfer discharged. -/
theorem tenthF_gt_neg_one_tenth' {s t : ℝ} (hs : 50 ≤ s)
    (hst : s / Real.pi ≤ t) (ht1 : t < s / Real.pi + 1)
    (hmain : 0 ≤ -(1 / 2) * t + (1 / 2) * Real.log s + Real.log t + Aparam t +
      Bparam s t + 2 + Real.log 13 + Real.pi * t ^ 2 / (4 * s) +
      2 * Real.log s / s ^ 2) :
    -1 / 10 < tenthF s := by
  have hB : Bparam s t ≤ Bparam s (s / Real.pi) :=
    Bparam_antitoneOn_snd (by linarith : (1 : ℝ) ≤ s)
      (Set.mem_Ici.mpr (le_refl (s / Real.pi))) (Set.mem_Ici.mpr hst) hst
  exact tenthF_gt_neg_one_tenth hs hst ht1 hB hmain

/-- Same, with only the endpoint value as remaining input. -/
theorem tenth_contradiction' {s t : ℝ} (hs : tenthS0 ≤ s)
    (hst : s / Real.pi ≤ t) (ht1 : t < s / Real.pi + 1)
    (hmain : 0 ≤ -(1 / 2) * t + (1 / 2) * Real.log s + Real.log t + Aparam t +
      Bparam s t + 2 + Real.log 13 + Real.pi * t ^ 2 / (4 * s) +
      2 * Real.log s / s ^ 2)
    (hend : tenthF tenthS0 < -1 / 10) : False := by
  have hs50 : (50 : ℝ) ≤ s := by have := le_tenthS0; linarith
  have hgt : -1 / 10 < tenthF s := tenthF_gt_neg_one_tenth' hs50 hst ht1 hmain
  have hlt : tenthF s < -1 / 10 := tenthF_lt_of_endpoint hend hs
  linarith

/-- **Final contradiction of Section "No tenth discriminant".**  Given the paper's
inequality `left-opt-2` at a point `(s,t)` with `s ≥ s₀`, `t ∈ [s/π, s/π+1)`, the
`B`-transfer, and the endpoint value `F(s₀) < -1/10`, we reach `False`. -/
theorem tenth_contradiction {s t : ℝ} (hs : tenthS0 ≤ s)
    (hst : s / Real.pi ≤ t) (ht1 : t < s / Real.pi + 1)
    (hB : Bparam s t ≤ Bparam s (s / Real.pi))
    (hmain : 0 ≤ -(1 / 2) * t + (1 / 2) * Real.log s + Real.log t + Aparam t +
      Bparam s t + 2 + Real.log 13 + Real.pi * t ^ 2 / (4 * s) +
      2 * Real.log s / s ^ 2)
    (hend : tenthF tenthS0 < -1 / 10) : False := by
  have hs50 : (50 : ℝ) ≤ s := by
    have := le_tenthS0
    linarith
  have hgt : -1 / 10 < tenthF s := tenthF_gt_neg_one_tenth hs50 hst ht1 hB hmain
  have hlt : tenthF s < -1 / 10 := tenthF_lt_of_endpoint hend hs
  linarith

end Theorem8_2
end LandauSiegel
