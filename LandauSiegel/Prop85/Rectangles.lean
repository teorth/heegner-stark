/-
# The rectangles `R_{z,h}`: volume, domination, disjointness and cover of `Q`
-/
module

public import LandauSiegel.Prop85.Discrete

@[expose] public section

open scoped BigOperators
open MeasureTheory

namespace LandauSiegel.Prop85

noncomputable section

/-- `r₀ = √d / 2`. -/
noncomputable def r0 (d : ℕ) : ℝ := Real.sqrt (d : ℝ) / 2

lemma r0_pos {d : ℕ} (hd : 0 < d) : 0 < r0 d := by
  have : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
  rw [r0]; positivity

lemma r0_nonneg (d : ℕ) : 0 ≤ r0 d := by rw [r0]; positivity

lemma pt_snd (d : ℕ) (u v : ℤ) : (pt d u v).2 = (v : ℝ) * r0 d := by
  simp only [pt, r0]; ring

lemma pt_fst (d : ℕ) (u v : ℤ) : (pt d u v).1 = (u : ℝ) + (v : ℝ) / 2 := rfl

/-- The rectangle `R_{z,h} = (Re z - h, Re z] × (Im z - r₀, Im z]`. -/
def Rrect (d : ℕ) (u v : ℤ) (h : ℝ) : Set (ℝ × ℝ) :=
  Set.Ioc ((pt d u v).1 - h) (pt d u v).1 ×ˢ
    Set.Ioc ((pt d u v).2 - r0 d) (pt d u v).2

lemma measurableSet_Rrect (d : ℕ) (u v : ℤ) (h : ℝ) : MeasurableSet (Rrect d u v h) :=
  measurableSet_Ioc.prod measurableSet_Ioc

lemma mem_Rrect {d : ℕ} {u v : ℤ} {h x y : ℝ} :
    (x, y) ∈ Rrect d u v h ↔
      (pt d u v).1 - h < x ∧ x ≤ (pt d u v).1 ∧
        (pt d u v).2 - r0 d < y ∧ y ≤ (pt d u v).2 := by
  simp only [Rrect, Set.mem_prod, Set.mem_Ioc]
  tauto

lemma volume_Rrect {h : ℝ} (hh : 0 ≤ h) (d : ℕ) (u v : ℤ) :
    (volume : Measure (ℝ × ℝ)) (Rrect d u v h) = ENNReal.ofReal (h * r0 d) := by
  rw [Rrect, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
    show (pt d u v).1 - ((pt d u v).1 - h) = h from by ring,
    show (pt d u v).2 - ((pt d u v).2 - r0 d) = r0 d from by ring]
  exact (ENNReal.ofReal_mul hh).symm

lemma measureReal_Rrect {h : ℝ} (hh : 0 ≤ h) (d : ℕ) (u v : ℤ) :
    (volume : Measure (ℝ × ℝ)).real (Rrect d u v h) = h * r0 d := by
  rw [measureReal_def, volume_Rrect hh d u v, ENNReal.toReal_ofReal]
  exact mul_nonneg hh (r0_nonneg d)

lemma volume_Rrect_lt_top {h : ℝ} (hh : 0 ≤ h) (d : ℕ) (u v : ℤ) :
    (volume : Measure (ℝ × ℝ)) (Rrect d u v h) < ⊤ := by
  rw [volume_Rrect hh d u v]; exact ENNReal.ofReal_lt_top

/-! ## Finiteness of `volume (Q N)` and integrability of `f` -/

lemma measurable_frad (d : ℕ) : Measurable (frad d) := by
  have h : frad d = fun t : ℝ =>
      if t ≤ (d:ℝ)/4 then Lf d / ((d:ℝ)/4) else Real.log t / t := rfl
  rw [h]
  exact Measurable.ite measurableSet_Iic measurable_const
    (Real.measurable_log.div measurable_id)

lemma measurable_F (d : ℕ) : Measurable (F d) := by
  have h : Measurable fun w : ℝ × ℝ => w.1 ^ 2 + w.2 ^ 2 := by fun_prop
  have h2 : Measurable fun w : ℝ × ℝ => frad d (w.1 ^ 2 + w.2 ^ 2) :=
    (measurable_frad d).comp h
  exact h2

lemma measurableSet_Q (N : ℕ) : MeasurableSet (Q N) := by
  rw [Q]
  measurability

lemma Q_subset_rect (N : ℕ) :
    Q N ⊆ Set.Ioc (0:ℝ) (Real.sqrt N) ×ˢ Set.Ioc (0:ℝ) (Real.sqrt N) := by
  rintro ⟨x, y⟩ ⟨hx, hy, hN⟩
  have hN0 : (0:ℝ) ≤ (N:ℝ) := by positivity
  refine ⟨⟨hx, ?_⟩, ⟨hy, ?_⟩⟩
  · exact Real.le_sqrt_of_sq_le (by nlinarith)
  · exact Real.le_sqrt_of_sq_le (by nlinarith)

lemma volume_Q_lt_top (N : ℕ) : (volume : Measure (ℝ × ℝ)) (Q N) < ⊤ := by
  have h1 : (volume : Measure (ℝ × ℝ)) (Q N)
      ≤ (volume : Measure (ℝ × ℝ))
        (Set.Ioc (0:ℝ) (Real.sqrt N) ×ˢ Set.Ioc (0:ℝ) (Real.sqrt N)) :=
    measure_mono (Q_subset_rect N)
  have h2 : (volume : Measure (ℝ × ℝ))
      (Set.Ioc (0:ℝ) (Real.sqrt N) ×ˢ Set.Ioc (0:ℝ) (Real.sqrt N))
      = ENNReal.ofReal (Real.sqrt N * Real.sqrt N) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc,
      show Real.sqrt (N:ℝ) - 0 = Real.sqrt N from by ring]
    exact (ENNReal.ofReal_mul (Real.sqrt_nonneg (N:ℝ))).symm
  rw [h2] at h1
  exact lt_of_le_of_lt h1 ENNReal.ofReal_lt_top

/-- `f` is integrable on the quarter disk `Q N`. -/
lemma integrableOn_F_Q (hd : 163 ≤ d) (N : ℕ) : IntegrableOn (F d) (Q N) := by
  refine IntegrableOn.of_bound (volume_Q_lt_top N) (measurable_F d).aestronglyMeasurable
    (Lf d / ((d : ℝ) / 4)) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Q N)] with w hw
  have hb := F_bounds_Q hd hw
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
  exact hb.2

/-! ## The rectangles lie in `Q`, and carry the value of `f` -/

lemma Rrect_subset_Q {N : ℕ} {u v : ℤ} {h : ℝ} (hd : 0 < d) (hv : 1 ≤ v)
    (hRe : 0 < (pt d u v).1) (hh : h ≤ (pt d u v).1)
    (hQ : (pt d u v).1 ^ 2 + (pt d u v).2 ^ 2 ≤ (N : ℝ)) : Rrect d u v h ⊆ Q N := by
  have hv1 : (1:ℝ) ≤ (v:ℝ) := by exact_mod_cast hv
  have him : 0 < (pt d u v).2 := by
    rw [pt_snd]; exact mul_pos (by linarith) (r0_pos hd)
  have hy0 : (0:ℝ) ≤ (pt d u v).2 - r0 d := by
    have h5 : (pt d u v).2 - r0 d = ((v : ℝ) - 1) * r0 d := by rw [pt_snd]; ring
    rw [h5]; exact mul_nonneg (by linarith) (r0_nonneg d)
  rintro ⟨x, y⟩ hxy
  rw [mem_Rrect] at hxy
  obtain ⟨h1, h2, h3, h4⟩ := hxy
  have hx0 : 0 < x := by linarith
  have hy0' : 0 < y := by linarith
  refine ⟨hx0, hy0', ?_⟩
  have hx2 : x ^ 2 ≤ (pt d u v).1 ^ 2 := by nlinarith
  have hy2 : y ^ 2 ≤ (pt d u v).2 ^ 2 := by nlinarith
  linarith

/-- The pointwise domination `f z ≤ (2/√d) ∫_{R_{z,h}} f` in the form `vol · f z ≤ ∫`. -/
lemma const_mul_le_integral_Rrect (hd : 163 ≤ d) {N : ℕ} {u v : ℤ} (hv : 1 ≤ v) {h : ℝ}
    (hh0 : 0 < h) (hRe : 0 < (pt d u v).1) (hle : h ≤ (pt d u v).1)
    (hQ : (pt d u v).1 ^ 2 + (pt d u v).2 ^ 2 ≤ (N : ℝ)) :
    h * r0 d * F d (pt d u v) ≤ ∫ w in Rrect d u v h, F d w := by
  have hv1 : (1:ℝ) ≤ (v:ℝ) := by exact_mod_cast hv
  have him : 0 < (pt d u v).2 := by
    rw [pt_snd]; exact mul_pos (by linarith) (r0_pos (by omega))
  have hy0 : (0:ℝ) ≤ (pt d u v).2 - r0 d := by
    have h5 : (pt d u v).2 - r0 d = ((v : ℝ) - 1) * r0 d := by rw [pt_snd]; ring
    rw [h5]; exact mul_nonneg (by linarith) (r0_nonneg d)
  have hmono : (∫ w in Rrect d u v h, (fun _ => F d (pt d u v)) w)
      ≤ ∫ w in Rrect d u v h, F d w := by
    refine setIntegral_mono_on (integrableOn_const (volume_Rrect_lt_top hh0.le d u v).ne)
      ((integrableOn_F_Q hd N).mono_set (Rrect_subset_Q (by omega) hv hRe hle hQ))
      (measurableSet_Rrect d u v h) ?_
    intro w hw
    rw [mem_Rrect] at hw
    obtain ⟨h1, h2, h3, h4⟩ := hw
    exact F_anti hd hRe him (by linarith) (by linarith) h2 h4
  calc h * r0 d * F d (pt d u v)
      = ∫ w in Rrect d u v h, (fun _ => F d (pt d u v)) w := by
        rw [setIntegral_const, measureReal_Rrect hh0.le, smul_eq_mul]
    _ ≤ ∫ w in Rrect d u v h, F d w := hmono

end

end LandauSiegel.Prop85
