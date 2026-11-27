/-
# Lemma 8.5 (`split-prime-upper-alt`): the radial majorant and the lattice

Definitions and elementary analytic facts used by the
discrete reduction and by the rectangle bookkeeping of Lemma 8.5:
`f₀(t) = log t / t`, its truncation `frad d t = f₀ (max t (d/4))`, the plane
function `F d w = frad d (|w|²)`, the quarter disk `Q N`, the lattice point
`pt d u v = u + v·(1+√-d)/2` in real coordinates and its squared modulus.
-/
module

public import LandauSiegel.Theorem8_2.Basic

@[expose] public section

open scoped BigOperators
open MeasureTheory

namespace LandauSiegel.Prop85

noncomputable section

/-- `L = log (d/4)`, the abbreviation used in the source. -/
noncomputable def Lf (d : ℕ) : ℝ := Real.log ((d : ℝ) / 4)

/-- The truncated radial function, as a function of `t = |z|²`:
`frad d t = f₀ (max t (d/4))` with `f₀(t) = log t / t`. -/
noncomputable def frad (d : ℕ) (t : ℝ) : ℝ :=
  if t ≤ (d : ℝ) / 4 then Lf d / ((d : ℝ) / 4) else Real.log t / t

/-- The function `f` of the source, on the plane `ℝ × ℝ`. -/
noncomputable def F (d : ℕ) (w : ℝ × ℝ) : ℝ := frad d (w.1 ^ 2 + w.2 ^ 2)

/-- The quarter disk `Q = {Re z > 0, Im z > 0, |z|² ≤ N}`. -/
def Q (N : ℕ) : Set (ℝ × ℝ) := {w | 0 < w.1 ∧ 0 < w.2 ∧ w.1 ^ 2 + w.2 ^ 2 ≤ (N : ℝ)}

/-- The real coordinates of the lattice element `u + v·ω`, `ω = (1 + √-d)/2`. -/
noncomputable def pt (d : ℕ) (u v : ℤ) : ℝ × ℝ :=
  ((u : ℝ) + (v : ℝ) / 2, (v : ℝ) * Real.sqrt (d : ℝ) / 2)

variable {d : ℕ}

/-! ## Elementary facts about `frad` -/

lemma d4_pos (hd : 163 ≤ d) : (0 : ℝ) < (d : ℝ) / 4 := by
  have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  linarith

lemma exp_one_le_d4 (hd : 163 ≤ d) : Real.exp 1 ≤ (d : ℝ) / 4 := by
  have h1 : (163 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h2 : Real.exp 1 < 3 := Real.exp_one_lt_three
  linarith

/-- `log x / x` is nonincreasing on `[e, ∞)`. -/
lemma log_div_self_anti {x y : ℝ} (hx : Real.exp 1 ≤ x) (hy : Real.exp 1 ≤ y) (hxy : x ≤ y) :
    Real.log y / y ≤ Real.log x / x :=
  Real.log_div_self_antitoneOn hx hy hxy

/-- Below the threshold, `frad` is the constant `f₀(d/4)`. -/
lemma frad_eq_const {t : ℝ} (h : t ≤ (d : ℝ) / 4) : frad d t = Lf d / ((d : ℝ) / 4) :=
  if_pos h

/-- Above the threshold, `frad` is `log t / t` (the values agree at `t = d/4`). -/
lemma frad_eq_log {t : ℝ} (h : (d : ℝ) / 4 ≤ t) : frad d t = Real.log t / t := by
  rcases eq_or_lt_of_le h with heq | hlt
  · subst heq; simp only [frad, Lf, if_pos le_rfl]
  · simp only [frad, if_neg (not_le.mpr hlt)]

/-- `frad d` is nonincreasing on the positive reals. -/
theorem frad_antitone (hd : 163 ≤ d) : AntitoneOn (frad d) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hd4 : Real.exp 1 ≤ (d : ℝ) / 4 := exp_one_le_d4 hd
  have hx0 : (0 : ℝ) < x := hx
  have hy0 : (0 : ℝ) < y := lt_of_lt_of_le hx0 hxy
  by_cases hx4 : x ≤ (d : ℝ) / 4
  · rw [frad_eq_const hx4]
    by_cases hy4 : y ≤ (d : ℝ) / 4
    · rw [frad_eq_const hy4]
    · rw [frad_eq_log (lt_of_not_ge hy4).le]
      exact log_div_self_anti hd4 (le_trans hd4 (lt_of_not_ge hy4).le) (lt_of_not_ge hy4).le
  · rw [frad_eq_log (lt_of_not_ge hx4).le]
    have hy4 : ¬ y ≤ (d : ℝ) / 4 := fun h => hx4 (le_trans hxy h)
    rw [frad_eq_log (lt_of_not_ge hy4).le]
    exact log_div_self_anti (le_trans hd4 (lt_of_not_ge hx4).le)
      (le_trans hd4 (lt_of_not_ge hy4).le) hxy

lemma frad_pos (hd : 163 ≤ d) {t : ℝ} (ht : 0 < t) : 0 < frad d t := by
  have hd4 : (1 : ℝ) < (d : ℝ) / 4 := by
    have : (163 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  by_cases h : t ≤ (d : ℝ) / 4
  · rw [frad_eq_const h]
    exact div_pos (Real.log_pos hd4) (by linarith)
  · rw [frad_eq_log (lt_of_not_ge h).le]
    have h1 : (1 : ℝ) < t := lt_of_lt_of_le hd4 (lt_of_not_ge h).le
    exact div_pos (Real.log_pos h1) ht

lemma frad_upper (hd : 163 ≤ d) {t : ℝ} (_ht : 0 < t) :
    frad d t ≤ Lf d / ((d : ℝ) / 4) := by
  by_cases h : t ≤ (d : ℝ) / 4
  · rw [frad_eq_const h]
  · rw [frad_eq_log (lt_of_not_ge h).le]
    have h1 : Real.log t / t ≤ Real.log ((d : ℝ) / 4) / ((d : ℝ) / 4) :=
      log_div_self_anti (exp_one_le_d4 hd) (le_trans (exp_one_le_d4 hd) (lt_of_not_ge h).le)
        (lt_of_not_ge h).le
    rwa [← Lf] at h1

/-- The source's `f` is nonnegative and bounded by `f(r₀)` whenever `|w| ≠ 0`. -/
lemma F_bounds (hd : 163 ≤ d) {w : ℝ × ℝ} (h : 0 < w.1 ^ 2 + w.2 ^ 2) :
    0 ≤ F d w ∧ F d w ≤ Lf d / ((d : ℝ) / 4) :=
  ⟨(frad_pos hd h).le, frad_upper hd h⟩

/-- Bounds for `f` on the quarter disk. -/
lemma F_bounds_Q (hd : 163 ≤ d) {N : ℕ} {w : ℝ × ℝ} (hw : w ∈ Q N) :
    0 ≤ F d w ∧ F d w ≤ Lf d / ((d : ℝ) / 4) :=
  F_bounds hd (by have := hw.1; positivity)

/-- **Radial monotonicity**: if `w` lies coordinatewise below `z` in the first
quadrant, then `f z ≤ f w`. -/
lemma F_anti (hd : 163 ≤ d) {z w : ℝ × ℝ} (hz1 : 0 < z.1) (hz2 : 0 < z.2)
    (hw1 : 0 < w.1) (hw2 : 0 < w.2) (h1 : w.1 ≤ z.1) (h2 : w.2 ≤ z.2) :
    F d z ≤ F d w := by
  have hz : 0 < z.1 ^ 2 + z.2 ^ 2 := by positivity
  have hw : 0 < w.1 ^ 2 + w.2 ^ 2 := by positivity
  have hle : w.1 ^ 2 + w.2 ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 := by nlinarith
  exact frad_antitone hd hw hz hle

/-! ## The lattice point `u + v ω` and its norm -/

lemma pt_sq (d : ℕ) (u v : ℤ) :
    (pt d u v).1 ^ 2 + (pt d u v).2 ^ 2
      = (u : ℝ) ^ 2 + (u : ℝ) * (v : ℝ) + (((d : ℝ) + 1) / 4) * (v : ℝ) ^ 2 := by
  have hd0 : (0:ℝ) ≤ (d : ℝ) := by positivity
  have hsq : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt hd0
  simp only [pt]
  rw [div_pow, mul_pow, hsq]
  ring

lemma pt_im (d : ℕ) (u v : ℤ) : (pt d u v).2 = (v : ℝ) * Real.sqrt (d : ℝ) / 2 := rfl

lemma pt_re (d : ℕ) (u v : ℤ) : (pt d u v).1 = (u : ℝ) + (v : ℝ) / 2 := rfl

/-- The source's `|z| ≥ Im z ≥ r₀` for a non-real lattice point. -/
lemma pt_sq_ge_d4 {u v : ℤ} (hv : v ≠ 0) :
    (d : ℝ) / 4 ≤ (pt d u v).1 ^ 2 + (pt d u v).2 ^ 2 := by
  have hd0 : (0:ℝ) ≤ (d : ℝ) := by positivity
  have hv2 : (1 : ℝ) ≤ (v : ℝ) ^ 2 := by
    have h : (1 : ℤ) ≤ v ^ 2 := by
      rcases lt_or_gt_of_ne hv with h' | h'
      · nlinarith
      · nlinarith
    exact_mod_cast h
  rw [pt_sq]
  have key : (u:ℝ)^2 + (u:ℝ)*(v:ℝ) + (((d:ℝ)+1)/4)*(v:ℝ)^2
      = ((u:ℝ) + (v:ℝ)/2)^2 + ((d:ℝ)/4)*(v:ℝ)^2 := by ring
  rw [key]
  have h1 : (0:ℝ) ≤ ((u:ℝ) + (v:ℝ)/2)^2 := sq_nonneg _
  have h2 : (d:ℝ)/4 ≤ ((d:ℝ)/4)*(v:ℝ)^2 := by
    have := mul_le_mul_of_nonneg_left hv2 (by positivity : (0:ℝ) ≤ (d:ℝ)/4)
    simpa using this
  linarith
end

end LandauSiegel.Prop85
