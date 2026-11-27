/-
# Summing the rectangle bounds over the lattice points of `Q`
-/
module

public import LandauSiegel.Prop85.Rectangles

@[expose] public section

open scoped BigOperators
open MeasureTheory

namespace LandauSiegel.Prop85

noncomputable section

variable {d : ℕ}

/-- Sum of a term with the complement of a filter can be written as a filtered sum. -/
lemma sum_ite_neg {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] (f : ι → ℝ) :
    ∑ i ∈ s, (if p i then (0:ℝ) else f i) = ∑ i ∈ s.filter (fun i => ¬ p i), f i := by
  rw [Finset.sum_filter (p := fun i => ¬ p i) (f := f)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases h : p i <;> simp [h]

/-- `2 Re z` is an integer for lattice points. -/
lemma two_re_int (d : ℕ) (u v : ℤ) : ∃ n : ℤ, 2 * (pt d u v).1 = (n : ℝ) :=
  ⟨2 * u + v, by simp only [pt]; push_cast; ring⟩

/-- A lattice point in the open right half plane has `Re z = 1/2` or `Re z ≥ 1`. -/
lemma re_classify {u v : ℤ} (hpos : 0 < (pt d u v).1) :
    (pt d u v).1 = 1 / 2 ∨ 1 ≤ (pt d u v).1 := by
  obtain ⟨n, hn⟩ := two_re_int d u v
  rcases lt_or_ge (pt d u v).1 1 with h | h
  · left
    have h2 : 2 * (pt d u v).1 < 2 := by linarith
    have h3 : (0:ℝ) < 2 * (pt d u v).1 := by linarith
    have h4 : (0:ℤ) < n := by
      have h4' : (0:ℝ) < (n:ℝ) := by rw [← hn]; linarith
      exact_mod_cast h4'
    have h5 : n < 2 := by
      have h5' : (n:ℝ) < 2 := by rw [← hn]; linarith
      exact_mod_cast h5'
    have hn1 : n = 1 := by omega
    rw [hn1] at hn
    norm_num at hn
    linarith
  · right; exact h

/-- The width attached to `p`: full width for `Re z ≥ 1`, half width for `Re z = 1/2`. -/
def wid (d : ℕ) (p : ℤ × ℤ) : ℝ := if 1 ≤ (pt d p.1 p.2).1 then 1 else 1 / 2

/-- The rectangle attached to a lattice point. -/
def rectOf (d : ℕ) (p : ℤ × ℤ) : Set (ℝ × ℝ) := Rrect d p.1 p.2 (wid d p)

lemma wid_pos (d : ℕ) (p : ℤ × ℤ) : 0 < wid d p := by
  rw [wid]; split <;> norm_num

lemma wid_le_one (d : ℕ) (p : ℤ × ℤ) : wid d p ≤ 1 := by
  rw [wid]; split <;> norm_num

lemma wid_le_re {p : ℤ × ℤ} (hpos : 0 < (pt d p.1 p.2).1) : wid d p ≤ (pt d p.1 p.2).1 := by
  rw [wid]
  by_cases hc : 1 ≤ (pt d p.1 p.2).1
  · rw [if_pos hc]; exact hc
  · rw [if_neg hc]
    rcases re_classify hpos with h1 | h1
    · rw [h1]
    · exact absurd h1 hc

lemma measurableSet_rectOf (d : ℕ) (p : ℤ × ℤ) : MeasurableSet (rectOf d p) :=
  measurableSet_Rrect d p.1 p.2 (wid d p)

lemma rectOf_subset_Q {N : ℕ} {p : ℤ × ℤ} (hd : 0 < d) (hv : 1 ≤ p.2)
    (hpos : 0 < (pt d p.1 p.2).1)
    (hQ : (pt d p.1 p.2).1 ^ 2 + (pt d p.1 p.2).2 ^ 2 ≤ (N : ℝ)) :
    rectOf d p ⊆ Q N :=
  Rrect_subset_Q hd hv hpos (wid_le_re hpos) hQ

lemma integrableOn_rectOf (hd : 163 ≤ d) {N : ℕ} {p : ℤ × ℤ} (hv : 1 ≤ p.2)
    (hpos : 0 < (pt d p.1 p.2).1)
    (hQ : (pt d p.1 p.2).1 ^ 2 + (pt d p.1 p.2).2 ^ 2 ≤ (N : ℝ)) :
    IntegrableOn (F d) (rectOf d p) :=
  (integrableOn_F_Q hd N).mono_set (rectOf_subset_Q (by omega) hv hpos hQ)

/-- `f` at a lattice point is at most `f` at the corresponding axis point. -/
lemma F_le_axis (hd : 163 ≤ d) {p : ℤ × ℤ} (hv : 1 ≤ p.2) :
    F d (pt d p.1 p.2) ≤ frad d (((p.2 : ℝ) * r0 d) ^ 2) := by
  have hr : (0:ℝ) < r0 d := r0_pos (by omega)
  have hv1 : (1:ℝ) ≤ (p.2:ℝ) := by exact_mod_cast hv
  have him : 0 < (pt d p.1 p.2).2 := by
    rw [pt_snd]; exact mul_pos (by linarith) hr
  have hisq : (pt d p.1 p.2).2 ^ 2 = ((p.2:ℝ) * r0 d) ^ 2 := by rw [pt_snd]
  rw [← hisq]
  have h1 : 0 < (pt d p.1 p.2).2 ^ 2 := by positivity
  have h2 : 0 < (pt d p.1 p.2).1 ^ 2 + (pt d p.1 p.2).2 ^ 2 := by positivity
  have h3 : (pt d p.1 p.2).2 ^ 2 ≤ (pt d p.1 p.2).1 ^ 2 + (pt d p.1 p.2).2 ^ 2 := by
    nlinarith [sq_nonneg (pt d p.1 p.2).1]
  exact frad_antitone hd h1 h2 h3

/-- The pointwise bound: each term is dominated by the rectangle integral, with the
extra axis term in the half-width case. -/
lemma point_domination (hd : 163 ≤ d) {N : ℕ} {p : ℤ × ℤ} (hv : 1 ≤ p.2)
    (hpos : 0 < (pt d p.1 p.2).1)
    (hQ : (pt d p.1 p.2).1 ^ 2 + (pt d p.1 p.2).2 ^ 2 ≤ (N : ℝ)) :
    F d (pt d p.1 p.2) ≤ (2 / Real.sqrt (d:ℝ)) * (∫ w in rectOf d p, F d w)
      + (if 1 ≤ (pt d p.1 p.2).1 then 0 else (1 / 2) * frad d (((p.2 : ℝ) * r0 d) ^ 2)) := by
  have hbase := const_mul_le_integral_Rrect hd hv (wid_pos d p) hpos (wid_le_re hpos) hQ
  have hsq : (0:ℝ) < Real.sqrt (d:ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hcoef : (2 / Real.sqrt (d:ℝ)) * r0 d = 1 := by
    rw [r0]
    field_simp
  have hnn : (0:ℝ) ≤ 2 / Real.sqrt (d:ℝ) := le_of_lt (by positivity)
  have hkey : wid d p * F d (pt d p.1 p.2)
      ≤ (2 / Real.sqrt (d:ℝ)) * (∫ w in rectOf d p, F d w) := by
    have hstep : (2 / Real.sqrt (d:ℝ)) * (wid d p * r0 d * F d (pt d p.1 p.2))
        = wid d p * F d (pt d p.1 p.2) := by
      calc (2 / Real.sqrt (d:ℝ)) * (wid d p * r0 d * F d (pt d p.1 p.2))
          = ((2 / Real.sqrt (d:ℝ)) * r0 d) * (wid d p * F d (pt d p.1 p.2)) := by ring
        _ = 1 * (wid d p * F d (pt d p.1 p.2)) := by rw [hcoef]
        _ = wid d p * F d (pt d p.1 p.2) := by ring
    have hmono : (2 / Real.sqrt (d:ℝ)) * (wid d p * r0 d * F d (pt d p.1 p.2))
        ≤ (2 / Real.sqrt (d:ℝ)) * (∫ w in rectOf d p, F d w) :=
      mul_le_mul_of_nonneg_left hbase hnn
    rwa [hstep] at hmono
  by_cases hc : 1 ≤ (pt d p.1 p.2).1
  · rw [if_pos hc]
    have hwid1 : wid d p = 1 := if_pos hc
    rw [hwid1, one_mul] at hkey
    simpa using hkey
  · rw [if_neg hc]
    have hwid : wid d p = 1 / 2 := if_neg hc
    rw [hwid] at hkey
    have haxis := F_le_axis hd hv
    have h2 : (1/2) * F d (pt d p.1 p.2) ≤ (1/2) * frad d (((p.2 : ℝ) * r0 d) ^ 2) :=
      mul_le_mul_of_nonneg_left haxis (by norm_num)
    have heq : F d (pt d p.1 p.2) = 1/2 * F d (pt d p.1 p.2) + 1/2 * F d (pt d p.1 p.2) := by ring
    calc F d (pt d p.1 p.2) = 1/2 * F d (pt d p.1 p.2) + 1/2 * F d (pt d p.1 p.2) := heq
      _ ≤ (2 / Real.sqrt (d:ℝ)) * (∫ w in rectOf d p, F d w)
            + (1/2) * frad d (((p.2 : ℝ) * r0 d) ^ 2) := add_le_add hkey h2

/-- Rectangles of distinct lattice points are disjoint. -/
lemma disjoint_rectOf {d : ℕ} (hd : 0 < d) {p q : ℤ × ℤ} (hp : 1 ≤ p.2) (hq : 1 ≤ q.2)
    (hne : p ≠ q) : Disjoint (rectOf d p) (rectOf d q) := by
  have hr : (0:ℝ) < r0 d := r0_pos hd
  rw [Set.disjoint_left]
  rintro w hw1 hw2
  simp only [rectOf, Rrect, Set.mem_prod, Set.mem_Ioc] at hw1 hw2
  obtain ⟨⟨h1a, h1b⟩, hy1a, hy1b⟩ := hw1
  obtain ⟨⟨h2a, h2b⟩, hy2a, hy2b⟩ := hw2
  have hy1 : (pt d p.1 p.2).2 = (p.2 : ℝ) * r0 d := pt_snd d p.1 p.2
  have hy2 : (pt d q.1 q.2).2 = (q.2 : ℝ) * r0 d := pt_snd d q.1 q.2
  rcases eq_or_ne p.2 q.2 with hvv | hvv
  · -- same row: the `Re` coordinates differ by at least one
    have hu : p.1 ≠ q.1 := by
      intro h; exact hne (by ext <;> assumption)
    have hle1 : wid d p ≤ 1 := wid_le_one d p
    have hle2 : wid d q ≤ 1 := wid_le_one d q
    have hrep : (pt d p.1 p.2).1 = (p.1 : ℝ) + (p.2 : ℝ) / 2 := rfl
    have hreq : (pt d q.1 q.2).1 = (q.1 : ℝ) + (p.2 : ℝ) / 2 := by
      simp only [pt]
      rw [hvv]
    rw [hrep] at h1a h1b
    rw [hreq] at h2a h2b
    rcases lt_or_gt_of_ne hu with hlt | hlt
    · have hg : (1:ℝ) ≤ (q.1 : ℝ) - (p.1 : ℝ) := by
        have h' : p.1 + 1 ≤ q.1 := by omega
        have h2 : ((p.1 : ℝ) + 1) ≤ (q.1 : ℝ) := by exact_mod_cast h'
        linarith
      linarith
    · have hg : (1:ℝ) ≤ (p.1 : ℝ) - (q.1 : ℝ) := by
        have h' : q.1 + 1 ≤ p.1 := by omega
        have h2 : ((q.1 : ℝ) + 1) ≤ (p.1 : ℝ) := by exact_mod_cast h'
        linarith
      linarith
  · -- different rows: the vertical slabs are disjoint
    rw [hy1] at hy1a hy1b
    rw [hy2] at hy2a hy2b
    rcases lt_or_gt_of_ne hvv with hlt | hlt
    · have hg : (p.2 : ℝ) + 1 ≤ (q.2 : ℝ) := by
        have h' : p.2 + 1 ≤ q.2 := by omega
        exact_mod_cast h'
      nlinarith
    · have hg : (q.2 : ℝ) + 1 ≤ (p.2 : ℝ) := by
        have h' : q.2 + 1 ≤ p.2 := by omega
        exact_mod_cast h'
      nlinarith

/-- **The lattice sum is dominated by the integral over `Q` plus the axis terms.** -/
theorem lattice_sum_le_integral (hd : 163 ≤ d) {N : ℕ} (S : Finset (ℤ × ℤ))
    (hv : ∀ p ∈ S, 1 ≤ p.2) (hpos : ∀ p ∈ S, 0 < (pt d p.1 p.2).1)
    (hQ : ∀ p ∈ S, (pt d p.1 p.2).1 ^ 2 + (pt d p.1 p.2).2 ^ 2 ≤ (N : ℝ)) :
    ∑ p ∈ S, F d (pt d p.1 p.2) ≤ (2 / Real.sqrt (d:ℝ)) * (∫ w in Q N, F d w)
      + (1/2) * ∑ p ∈ S.filter (fun p => ¬ 1 ≤ (pt d p.1 p.2).1),
          frad d (((p.2 : ℝ) * r0 d) ^ 2) := by
  classical
  have hdisj : (↑S : Set (ℤ × ℤ)).Pairwise (fun p q => Disjoint (rectOf d p) (rectOf d q)) := by
    intro p hp q hq hne
    exact disjoint_rectOf (d := d) (lt_of_lt_of_le (by norm_num) hd) (hv p hp) (hv q hq) hne
  have hInt_sum : ∑ p ∈ S, (∫ w in rectOf d p, F d w)
      = ∫ w in ⋃ p ∈ S, rectOf d p, F d w := by
    rw [integral_biUnion_finset S (fun p _ => measurableSet_rectOf d p) hdisj
      (fun p hp => integrableOn_rectOf hd (hv p hp) (hpos p hp) (hQ p hp))]
  have hsubset : ⋃ p ∈ S, rectOf d p ⊆ Q N := by
    intro w hw
    simp only [Set.mem_iUnion] at hw
    obtain ⟨p, hpS, hwp⟩ := hw
    exact rectOf_subset_Q (by omega) (hv p hpS) (hpos p hpS) (hQ p hpS) hwp
  have hmono : (∫ w in ⋃ p ∈ S, rectOf d p, F d w) ≤ ∫ w in Q N, F d w := by
    refine setIntegral_mono_set (integrableOn_F_Q hd N) ?_ (Filter.Eventually.of_forall hsubset)
    filter_upwards [ae_restrict_mem (measurableSet_Q N)] with w hw
    exact (F_bounds_Q hd hw).1
  have hif : ∑ p ∈ S, (if 1 ≤ (pt d p.1 p.2).1 then (0:ℝ)
        else (1 / 2) * frad d (((p.2 : ℝ) * r0 d) ^ 2))
      = (1 / 2) * ∑ p ∈ S.filter (fun p => ¬ 1 ≤ (pt d p.1 p.2).1),
          frad d (((p.2 : ℝ) * r0 d) ^ 2) := by
    rw [sum_ite_neg, Finset.mul_sum]
  calc ∑ p ∈ S, F d (pt d p.1 p.2)
      ≤ ∑ p ∈ S, ((2 / Real.sqrt (d:ℝ)) * (∫ w in rectOf d p, F d w)
          + (if 1 ≤ (pt d p.1 p.2).1 then 0
              else (1 / 2) * frad d (((p.2 : ℝ) * r0 d) ^ 2))) :=
        Finset.sum_le_sum (fun p hp => point_domination hd (hv p hp) (hpos p hp) (hQ p hp))
    _ = (2 / Real.sqrt (d:ℝ)) * ∑ p ∈ S, (∫ w in rectOf d p, F d w)
          + ∑ p ∈ S, (if 1 ≤ (pt d p.1 p.2).1 then 0
              else (1 / 2) * frad d (((p.2 : ℝ) * r0 d) ^ 2)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (2 / Real.sqrt (d:ℝ)) * (∫ w in Q N, F d w)
          + (1 / 2) * ∑ p ∈ S.filter (fun p => ¬ 1 ≤ (pt d p.1 p.2).1),
              frad d (((p.2 : ℝ) * r0 d) ^ 2) := by
        have hstep : (2 / Real.sqrt (d:ℝ)) * ∑ p ∈ S, (∫ w in rectOf d p, F d w)
            ≤ (2 / Real.sqrt (d:ℝ)) * (∫ w in Q N, F d w) := by
          rw [hInt_sum]
          exact mul_le_mul_of_nonneg_left hmono (by positivity)
        rw [hif]
        exact add_le_add hstep le_rfl

end

end LandauSiegel.Prop85
