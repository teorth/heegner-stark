/-
# Bridge to the polar evaluation

`Prop85.Polar` computes `∫_Q f` over the quarter disc in `ℂ`.  This file transports
that value to the `ℝ × ℝ` coordinates of this development (`Q N`, `F d`), using the
volume-preserving measurable equivalence `ℂ ≃ᵐ ℝ × ℝ`.
-/
module

public import LandauSiegel.Prop85.Polar
public import LandauSiegel.Prop85.Rectangles

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace LandauSiegel.Prop85

noncomputable section

/-- The quarter disc seen in `ℝ × ℝ` is `Q N`. -/
theorem image_equivRealProd_quadrant (N : ℕ) :
    Complex.measurableEquivRealProd ''
      LandauSiegel.Theorem8_2.Prop85.quadrant (Real.sqrt (N:ℝ)) = Q N := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hz
    rw [Complex.measurableEquivRealProd_apply]
    refine ⟨h1, h2, ?_⟩
    have hsq : Complex.normSq z = z.re * z.re + z.im * z.im := Complex.normSq_apply z
    have hsq2 : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
    have h4 : ‖z‖ ^ 2 ≤ (N:ℝ) := by
      have h5 : ‖z‖ ^ 2 ≤ (Real.sqrt (N:ℝ)) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg z) h3 2
      rwa [Real.sq_sqrt (by positivity : (0:ℝ) ≤ (N:ℝ))] at h5
    nlinarith [hsq, hsq2, h4]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨Complex.measurableEquivRealProd.symm w, ?_, Complex.measurableEquivRealProd.apply_symm_apply w⟩
    have hs : Complex.measurableEquivRealProd.symm w = ({ re := w.1, im := w.2 } : ℂ) :=
      Complex.measurableEquivRealProd_symm_apply w
    refine ⟨?_, ?_, ?_⟩
    · rw [hs]; simpa using h1
    · rw [hs]; simpa using h2
    · rw [hs]
      have hnorm : (‖({ re := w.1, im := w.2 } : ℂ)‖) ^ 2 = w.1 ^ 2 + w.2 ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      calc ‖({ re := w.1, im := w.2 } : ℂ)‖
          = Real.sqrt ((‖({ re := w.1, im := w.2 } : ℂ)‖) ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (N:ℝ) := by
            rw [hnorm]
            exact Real.sqrt_le_sqrt h3

/-- `F d` on `ℝ × ℝ` and m4's `fTrunc d` on `ℂ` agree under the coordinate equivalence. -/
lemma F_equivRealProd {d : ℕ} (z : ℂ) :
    F d (Complex.measurableEquivRealProd z)
      = LandauSiegel.Theorem8_2.Prop85.fTrunc (d:ℝ) z := by
  have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have key : ‖z‖ ≤ Real.sqrt (d:ℝ) / 2 ↔ ‖z‖ ^ 2 ≤ (d:ℝ) / 4 := by
    constructor
    · intro h
      have h1 : ‖z‖ ^ 2 ≤ (Real.sqrt (d:ℝ) / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) h 2
      have h2 : (Real.sqrt (d:ℝ) / 2) ^ 2 = (d:ℝ)/4 := by rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
      linarith [h1, h2]
    · intro h
      have h1 : Real.sqrt (‖z‖ ^ 2) ≤ Real.sqrt ((d:ℝ)/4) := Real.sqrt_le_sqrt h
      rw [Real.sqrt_sq (norm_nonneg z)] at h1
      have h2 : Real.sqrt ((d:ℝ)/4) = Real.sqrt (d:ℝ)/2 := by
        rw [Real.sqrt_div (by positivity : (0:ℝ) ≤ (d:ℝ))]
        norm_num
      linarith [h1, h2]
  show frad d ((Complex.measurableEquivRealProd z).1 ^ 2 + (Complex.measurableEquivRealProd z).2 ^ 2)
      = LandauSiegel.Theorem8_2.Prop85.fRad (d:ℝ) ‖z‖
  rw [Complex.measurableEquivRealProd_apply, hsq]
  simp only [LandauSiegel.Theorem8_2.Prop85.fRad, frad, Lf]
  by_cases hr : ‖z‖ ≤ Real.sqrt (d:ℝ) / 2
  · rw [if_pos hr, if_pos (key.mp hr)]
  · rw [if_neg hr, if_neg (fun h => hr (key.mpr h))]

/-- **The quarter-disc integral in this development's coordinates.** -/
theorem integral_Q_F {d : ℕ} (hd : 163 ≤ d) {N : ℕ} (hN : (d:ℝ)/4 ≤ (N:ℝ)) :
    ∫ w in Q N, F d w
      = Real.pi / 8 * ((Real.log (N:ℝ)) ^ 2 - (Lf d) ^ 2) + Real.pi * Lf d / 4 := by
  have hd4 : (4:ℝ) ≤ (d:ℝ) := by
    have h1 : (163:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
    linarith
  have hmain : ∫ w in Q N, F d w
      = ∫ z in LandauSiegel.Theorem8_2.Prop85.quadrant (Real.sqrt (N:ℝ)),
          LandauSiegel.Theorem8_2.Prop85.fTrunc (d:ℝ) z := by
    rw [← image_equivRealProd_quadrant (N := N)]
    rw [MeasureTheory.MeasurePreserving.setIntegral_image_emb
      Complex.volume_preserving_equiv_real_prod
      Complex.measurableEquivRealProd.measurableEmbedding (F d)]
    refine setIntegral_congr_fun (LandauSiegel.Theorem8_2.Prop85.measurableSet_quadrant _) ?_
    intro z _
    exact F_equivRealProd z
  rw [hmain, LandauSiegel.Theorem8_2.Prop85.integral_quadrant_sqrt hd4 hN]
  simp only [Lf]
  ring

end

end LandauSiegel.Prop85
