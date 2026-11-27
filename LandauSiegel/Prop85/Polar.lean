module

public import Mathlib

@[expose] public section

open MeasureTheory Real Set
open scoped ENNReal BigOperators

noncomputable section

namespace LandauSiegel
namespace Theorem8_2
namespace Prop85

/-! ## The region `Q`, the radial integrand, and its truncation

Analytic core of Lemma 8.5 (`split-prime-upper-alt`):
the quarter disc `Q = {Re z > 0, Im z > 0, |z| ≤ R}` and the radially
non-increasing majorant `f` of `f₀(z) = log|z|²/|z|²`.
-/

/-- The quarter disc of radius `R`: `Q = {z : Re z > 0, Im z > 0, |z| ≤ R}`. -/
def quadrant (R : ℝ) : Set ℂ := {z | 0 < z.re ∧ 0 < z.im ∧ ‖z‖ ≤ R}

/-- The truncated integrand as a function of the radius: for `r ≤ r₀ = √d/2` it is
the constant `log r₀² / r₀² = log (d/4)/(d/4)`, and for `r ≥ r₀` it is
`log r² / r²`. -/
def fRad (d r : ℝ) : ℝ :=
  if r ≤ Real.sqrt d / 2 then Real.log (d / 4) / (d / 4) else Real.log (r ^ 2) / r ^ 2

/-- The majorant `f` of `f₀(z) = log |z|² / |z|²`, truncated below `r₀ = √d / 2`. -/
def fTrunc (d : ℝ) (z : ℂ) : ℝ := fRad d ‖z‖

lemma measurableSet_quadrant (R : ℝ) : MeasurableSet (quadrant R) := by
  have h1 : MeasurableSet {z : ℂ | 0 < z.re} :=
    measurableSet_lt measurable_const Complex.measurable_re
  have h2 : MeasurableSet {z : ℂ | 0 < z.im} :=
    measurableSet_lt measurable_const Complex.measurable_im
  have h3 : MeasurableSet {z : ℂ | ‖z‖ ≤ R} :=
    measurableSet_le continuous_norm.measurable measurable_const
  exact h1.inter (h2.inter h3)

/-- `Complex.polarCoord.symm (r, θ)` in rectangular coordinates. -/
lemma polar_symm_eq (r θ : ℝ) :
    Complex.polarCoord.symm (r, θ) = (r * Real.cos θ : ℝ) + (r * Real.sin θ : ℝ) * Complex.I := by
  rw [Complex.polarCoord_symm_apply, Complex.ofReal_mul, Complex.ofReal_mul]
  ring

lemma polar_symm_re (r θ : ℝ) : (Complex.polarCoord.symm (r, θ)).re = r * Real.cos θ := by
  rw [polar_symm_eq]
  simp [Complex.cos_ofReal_re]

lemma polar_symm_im (r θ : ℝ) : (Complex.polarCoord.symm (r, θ)).im = r * Real.sin θ := by
  rw [polar_symm_eq]
  simp [Complex.sin_ofReal_re]

lemma polar_symm_norm (r θ : ℝ) : ‖Complex.polarCoord.symm (r, θ)‖ = |r| :=
  Complex.norm_polarCoord_symm (r, θ)

lemma polar_symm_re' (p : ℝ × ℝ) : (Complex.polarCoord.symm p).re = p.1 * Real.cos p.2 := by
  obtain ⟨r, θ⟩ := p
  exact polar_symm_re r θ

lemma polar_symm_im' (p : ℝ × ℝ) : (Complex.polarCoord.symm p).im = p.1 * Real.sin p.2 := by
  obtain ⟨r, θ⟩ := p
  exact polar_symm_im r θ

lemma polar_symm_norm' (p : ℝ × ℝ) : ‖Complex.polarCoord.symm p‖ = |p.1| := by
  obtain ⟨r, θ⟩ := p
  exact polar_symm_norm r θ

/-- On the interval `(-π, π)`, the first quadrant in polar coordinates is `(0, π/2)`. -/
lemma polar_theta_iff {θ : ℝ} (hθ : θ ∈ Ioo (-π) π) :
    0 < Real.cos θ ∧ 0 < Real.sin θ ↔ θ ∈ Ioo (0:ℝ) (π/2) := by
  constructor
  · rintro ⟨hc, hs⟩
    refine ⟨?_, ?_⟩
    · by_contra hcon
      push Not at hcon
      have := Real.sin_nonpos_of_nonpos_of_neg_pi_le hcon (by linarith [hθ.1])
      linarith
    · by_contra hcon
      push Not at hcon
      have := Real.cos_nonpos_of_pi_div_two_le_of_le hcon (by linarith [hθ.2])
      linarith
  · rintro ⟨h1, h2⟩
    exact ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩,
      Real.sin_pos_of_mem_Ioo ⟨h1, by linarith [pi_pos]⟩⟩

/-- Set-integral of an indicator: `∫ x in t, s.indicator f = ∫ x in t ∩ s, f`. -/
lemma setIntegral_indicator_of_measurable {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {s t : Set X}
    (ht : MeasurableSet t) (hs : MeasurableSet s) (f : X → E) :
    ∫ x in t, s.indicator f x ∂μ = ∫ x in t ∩ s, f x ∂μ := by
  classical
  rw [← integral_indicator ht, ← integral_indicator (ht.inter hs)]
  congr with x
  by_cases hx : x ∈ t <;> by_cases hx2 : x ∈ s <;> simp [Set.indicator, hx, hx2]

/-- The complex polar-coordinate formula, phrased for the explicit target
`(0,∞) × (-π,π)`. -/
theorem polar_formula (g : ℂ → ℝ) :
    ∫ p in (Ioi (0:ℝ) ×ˢ Ioo (-π) π), p.1 * g (Complex.polarCoord.symm p) = ∫ z, g z := by
  simpa using Complex.integral_comp_polarCoord_symm g

/-- The pointwise reduction of the polar integrand. -/
lemma quadrant_indicator_polar {d R : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ Ioi (0:ℝ) ×ˢ Ioo (-π) π) :
    p.1 * (quadrant R).indicator (fTrunc d) (Complex.polarCoord.symm p)
      = (if p.1 ≤ R then p.1 * fRad d p.1 else 0)
        * (if p.2 ∈ Ioo (0:ℝ) (π/2) then (1:ℝ) else 0) := by
  classical
  have hr : 0 < p.1 := hp.1
  have hθ : p.2 ∈ Ioo (-π) π := hp.2
  have hmem : Complex.polarCoord.symm p ∈ quadrant R ↔
      (p.2 ∈ Ioo (0:ℝ) (π/2) ∧ p.1 ≤ R) := by
    rw [quadrant, mem_ofPred_eq, polar_symm_re', polar_symm_im', polar_symm_norm',
      abs_of_pos hr, mul_pos_iff_of_pos_left hr, mul_pos_iff_of_pos_left hr]
    exact ⟨fun h => ⟨(polar_theta_iff hθ).mp ⟨h.1, h.2.1⟩, h.2.2⟩,
      fun h => ⟨((polar_theta_iff hθ).mpr h.1).1, ((polar_theta_iff hθ).mpr h.1).2, h.2⟩⟩
  have hn : fTrunc d (Complex.polarCoord.symm p) = fRad d p.1 := by
    simp only [fTrunc, polar_symm_norm', abs_of_pos hr]
  rw [Set.indicator_apply]
  by_cases hQ : Complex.polarCoord.symm p ∈ quadrant R
  · rw [if_pos hQ, hn, if_pos (hmem.mp hQ).2, if_pos (hmem.mp hQ).1]
    ring
  · rw [if_neg hQ]
    have h1 : ¬ (p.2 ∈ Ioo (0:ℝ) (π/2) ∧ p.1 ≤ R) := fun h => hQ (hmem.mpr h)
    by_cases hR : p.1 ≤ R <;> by_cases hT : p.2 ∈ Ioo (0:ℝ) (π/2)
    · exact absurd ⟨hT, hR⟩ h1
    · rw [if_pos hR, if_neg hT]; ring
    · rw [if_neg hR, if_pos hT]; ring
    · rw [if_neg hR, if_neg hT]; ring

/-! ## The change of variables step -/

theorem quadrant_integral_eq_prod {d R : ℝ} :
    ∫ z in quadrant R, fTrunc d z
      = (∫ r in Ioi (0:ℝ), (if r ≤ R then r * fRad d r else 0))
        * (∫ θ in Ioo (-π) π, (if θ ∈ Ioo (0:ℝ) (π/2) then (1:ℝ) else 0)) := by
  rw [← integral_indicator (measurableSet_quadrant R)]
  rw [← polar_formula (fun z => (quadrant R).indicator (fTrunc d) z)]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    (fun p hp => quadrant_indicator_polar hp)]
  rw [← setIntegral_prod_mul]
  rw [Measure.volume_eq_prod ℝ ℝ]

/-- The angular integral is `π/2`. -/
theorem integral_theta :
    ∫ θ in Ioo (-π) π, (if θ ∈ Ioo (0:ℝ) (π/2) then (1:ℝ) else 0) = π / 2 := by
  classical
  have hfun : (fun θ : ℝ => if θ ∈ Ioo (0:ℝ) (π/2) then (1:ℝ) else 0)
      = (Ioo (0:ℝ) (π/2)).indicator (fun _ => (1:ℝ)) := by
    funext θ; by_cases h : θ ∈ Ioo (0:ℝ) (π/2) <;> simp [Set.indicator, h]
  have hset : Ioo (-π) π ∩ Ioo (0:ℝ) (π/2) = Ioo (0:ℝ) (π/2) := by
    ext x; simp only [mem_inter_iff, mem_Ioo]
    constructor
    · rintro ⟨-, h⟩; exact h
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by linarith [pi_pos], by linarith [pi_pos]⟩, h1, h2⟩
  rw [hfun, setIntegral_indicator_of_measurable measurableSet_Ioo measurableSet_Ioo, hset]
  simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter,
    smul_eq_mul, mul_one]
  rw [volume_real_Ioo_of_le (by linarith [pi_pos])]
  ring

/-! ## The radial integral -/

/-- For `r ≥ r₀`, the truncated integrand agrees with the untruncated `log r² / r²`
when multiplied by `r`. -/
lemma fRad_mul_eq {d r : ℝ} (hd : 0 ≤ d) (hr : Real.sqrt d / 2 ≤ r) :
    r * fRad d r = Real.log (r ^ 2) / r := by
  have hdsq : (Real.sqrt d / 2) ^ 2 = d / 4 := by
    rw [div_pow, Real.sq_sqrt hd]; norm_num
  by_cases h : r ≤ Real.sqrt d / 2
  · have hr' : r = Real.sqrt d / 2 := le_antisymm h hr
    subst hr'
    unfold fRad
    rw [if_pos h, hdsq]
    rcases eq_or_lt_of_le hd with h0 | h0
    · subst h0; norm_num
    · have hne : Real.sqrt d / 2 ≠ 0 := by positivity
      field_simp
      rw [Real.sq_sqrt h0.le]
      ring
  · have hlt : Real.sqrt d / 2 < r := lt_of_not_ge h
    have hnn : 0 ≤ Real.sqrt d / 2 := by positivity
    have hr0 : 0 < r := lt_of_le_of_lt hnn hlt
    unfold fRad
    rw [if_neg h]
    field_simp


/-- The radial factor: `∫_{r>0, r ≤ R} r f(r) dr` for `R ≥ r₀ = √d/2`. -/
theorem integral_radial {d R : ℝ} (hd : 4 ≤ d) (hR : Real.sqrt d / 2 ≤ R) :
    ∫ r in Ioi (0:ℝ), (if r ≤ R then r * fRad d r else 0)
      = Real.log (d / 4) / 2 + Real.log R ^ 2 - Real.log (d / 4) ^ 2 / 4 := by
  have hd0 : 0 < d := by linarith
  have hdnn : (0:ℝ) ≤ d := hd0.le
  set r0 := Real.sqrt d / 2 with hr0def
  have hr0 : 0 < r0 := by
    rw [hr0def]; have := Real.sqrt_pos.mpr hd0; positivity
  have hr0sq : r0 ^ 2 = d / 4 := by
    rw [hr0def, div_pow, Real.sq_sqrt hdnn]; norm_num
  have hR0 : 0 < R := lt_of_lt_of_le hr0 hR
  -- step 1: rewrite as an integral over `Ioc 0 R`
  have hstep1 : ∫ r in Ioi (0:ℝ), (if r ≤ R then r * fRad d r else 0)
      = ∫ r in Ioc (0:ℝ) R, r * fRad d r := by
    have hpt : ∀ r ∈ Ioi (0:ℝ), (if r ≤ R then r * fRad d r else 0)
        = (Iic R).indicator (fun r => r * fRad d r) r := by
      intro r _
      by_cases h : r ≤ R <;> simp [Set.indicator, h]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    rw [setIntegral_indicator_of_measurable measurableSet_Ioi measurableSet_Iic]
    rw [show Ioi (0:ℝ) ∩ Iic R = Ioc 0 R from by
      ext x; simp [Ioc, Ioi, Iic, and_assoc]]
  have hne0 : ∀ x : ℝ, r0 ≤ x → x ≠ 0 := by
    intro x hx
    exact ne_of_gt (by linarith)
  -- integrability of the two pieces
  have hInt1 : IntervalIntegrable (fun r : ℝ => r * fRad d r) volume 0 r0 := by
    have hcont : Continuous fun r : ℝ => r * (Real.log (d / 4) / (d / 4)) := by fun_prop
    refine IntervalIntegrable.congr ?_ (hcont.intervalIntegrable 0 r0)
    intro r hr
    show r * (Real.log (d / 4) / (d / 4)) = r * fRad d r
    rw [uIoc_of_le hr0.le] at hr
    unfold fRad
    rw [if_pos hr.2]
  have hInt2 : IntervalIntegrable (fun r : ℝ => r * fRad d r) volume r0 R := by
    have hcont : ContinuousOn (fun r : ℝ => 2 * Real.log r / r) (uIcc r0 R) := by
      apply ContinuousOn.div
      · exact ContinuousOn.mul continuousOn_const (Real.continuousOn_log.mono (by
          intro x hx; rw [uIcc_of_le hR] at hx; exact hne0 x hx.1))
      · exact continuousOn_id
      · intro x hx; rw [uIcc_of_le hR] at hx; exact hne0 x hx.1
    exact IntervalIntegrable.congr (by
      intro r hr
      show 2 * Real.log r / r = r * fRad d r
      rw [uIoc_of_le hR] at hr
      rw [fRad_mul_eq hdnn (by rw [← hr0def]; exact le_of_lt hr.1), Real.log_pow]
      norm_num) hcont.intervalIntegrable
  rw [hstep1, ← intervalIntegral.integral_of_le hR0.le,
    ← intervalIntegral.integral_add_adjacent_intervals (b := r0) hInt1 hInt2]
  -- first piece
  have h1val : ∫ r in (0:ℝ)..r0, r * fRad d r = Real.log (d / 4) / 2 := by
    have hcongr : EqOn (fun r : ℝ => r * fRad d r)
        (fun r : ℝ => r * (Real.log (d / 4) / (d / 4))) (uIcc 0 r0) := by
      intro r hr
      show r * fRad d r = r * (Real.log (d / 4) / (d / 4))
      rw [uIcc_of_le hr0.le] at hr
      unfold fRad
      rw [if_pos hr.2]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_mul_const,
      integral_id]
    rw [hr0sq]
    have hd4 : (0:ℝ) < d / 4 := by linarith
    field_simp
    ring
  -- second piece
  have h2val : ∫ r in r0..R, r * fRad d r
      = Real.log R ^ 2 - Real.log (d / 4) ^ 2 / 4 := by
    have hcongr : EqOn (fun r : ℝ => r * fRad d r)
        (fun r : ℝ => 2 * Real.log r / r) (uIcc r0 R) := by
      intro r hr
      show r * fRad d r = 2 * Real.log r / r
      rw [uIcc_of_le hR] at hr
      rw [fRad_mul_eq hdnn (by rw [← hr0def]; exact hr.1), Real.log_pow]
      norm_num
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ x ∈ uIcc r0 R,
        HasDerivAt (fun y : ℝ => (Real.log y) ^ 2) (2 * Real.log x / x) x := by
      intro x hx
      rw [uIcc_of_le hR] at hx
      have hx0 : x ≠ 0 := by linarith [hx.1]
      have h := (Real.hasDerivAt_log hx0).pow 2
      refine h.congr_deriv ?_
      rw [div_eq_mul_inv]; norm_num
    have hint2 : IntervalIntegrable (fun r : ℝ => 2 * Real.log r / r) volume r0 R := by
      have hcont : ContinuousOn (fun r : ℝ => 2 * Real.log r / r) (uIcc r0 R) := by
        apply ContinuousOn.div
        · exact ContinuousOn.mul continuousOn_const (Real.continuousOn_log.mono (by
            intro x hx; rw [uIcc_of_le hR] at hx; exact hne0 x hx.1))
        · exact continuousOn_id
        · intro x hx; rw [uIcc_of_le hR] at hx; exact hne0 x hx.1
      exact hcont.intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2]
    have hlogr0 : Real.log r0 = Real.log (d / 4) / 2 := by
      have h2 : Real.log (r0 ^ 2) = 2 * Real.log r0 := by
        rw [Real.log_pow]; norm_num
      rw [hr0sq] at h2
      linarith
    rw [hlogr0]
    ring
  rw [h1val, h2val]
  ring


/-- **The quarter-disc integral** `∫_Q f` for `R ≥ r₀`. -/
theorem integral_quadrant {d R : ℝ} (hd : 4 ≤ d) (hR : Real.sqrt d / 2 ≤ R) :
    ∫ z in quadrant R, fTrunc d z
      = Real.pi / 2 * (Real.log (d / 4) / 2 + Real.log R ^ 2 - Real.log (d / 4) ^ 2 / 4) := by
  rw [quadrant_integral_eq_prod, integral_radial hd hR, integral_theta]
  ring

/-- **The quarter-disc integral** with radius `√N`, for `N ≥ d/4`:
`∫_Q f = π/8 (log²N - L² + 2L)` with `L = log (d/4)`. -/
theorem integral_quadrant_sqrt {d N : ℝ} (hd : 4 ≤ d) (hN : d / 4 ≤ N) :
    ∫ z in quadrant (Real.sqrt N), fTrunc d z
      = Real.pi / 8 * ((Real.log N) ^ 2 - (Real.log (d / 4)) ^ 2 + 2 * Real.log (d / 4)) := by
  have hd0 : (0:ℝ) < d := by linarith
  have hN0 : (0:ℝ) ≤ N := by linarith
  have hd4 : (0:ℝ) ≤ d / 4 := by linarith
  have h1 : Real.sqrt (d / 4) = Real.sqrt d / 2 := by
    rw [Real.sqrt_div hd0.le 4]
    norm_num
  have hR : Real.sqrt d / 2 ≤ Real.sqrt N := by
    rw [← h1]
    exact Real.sqrt_le_sqrt hN
  rw [integral_quadrant hd hR, Real.log_sqrt hN0]
  ring

/-- The form used in the assembly: `(2/√d) ∫_Q f` in terms of `π log²N/(4√d)` and
the negative correction. -/
theorem two_div_sqrt_mul_integral {d N : ℝ} (hd : 4 ≤ d) (hN : d / 4 ≤ N) :
    2 / Real.sqrt d * (∫ z in quadrant (Real.sqrt N), fTrunc d z)
      = Real.pi * (Real.log N) ^ 2 / (4 * Real.sqrt d)
        - Real.pi * ((Real.log (d / 4)) ^ 2 - 2 * Real.log (d / 4)) / (4 * Real.sqrt d) := by
  have hd0 : (0:ℝ) < d := by linarith
  have hs : Real.sqrt d ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd0)
  rw [integral_quadrant_sqrt hd hN]
  field_simp
  ring

end Prop85
end Theorem8_2
end LandauSiegel
