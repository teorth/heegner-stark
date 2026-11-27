/-
# The axis (orange) terms of Lemma 8.5
-/
module

public import LandauSiegel.Prop85.LatticeSums

@[expose] public section

open scoped BigOperators
open MeasureTheory

namespace LandauSiegel.Prop85

noncomputable section
variable {d : ℕ}

/-! ## `log (d/4) > 3.6` -/

lemma exp_36_lt_forty : Real.exp (3.6 : ℝ) < 40 := by
  have h3 : Real.exp (3.6 : ℝ) = Real.exp 3 * Real.exp (0.6 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  have he3 : Real.exp (3 : ℝ) < 20.09 := by
    rw [show (3:ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
    nlinarith [Real.exp_pos 1, Real.exp_one_lt_d9]
  have he06 : Real.exp (0.6 : ℝ) ≤ 1.95 := by
    have h : Real.exp (0.6 : ℝ) = Real.exp 1 / Real.exp (0.4 : ℝ) := by
      rw [eq_div_iff (ne_of_gt (Real.exp_pos _)), ← Real.exp_add]; norm_num
    rw [h, div_le_iff₀ (Real.exp_pos (0.4 : ℝ))]
    have h4 : (1.4:ℝ) ≤ Real.exp (0.4 : ℝ) := by
      have := Real.add_one_le_exp (0.4 : ℝ); linarith
    have h5 : Real.exp (1:ℝ) < 2.72 := by linarith [Real.exp_one_lt_d9]
    nlinarith
  rw [h3]
  nlinarith [Real.exp_pos (0.6:ℝ)]

lemma Lf_ge_36 (hd : 163 ≤ d) : (3.6 : ℝ) ≤ Lf d := by
  rw [Lf]
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h1 : Real.exp (3.6 : ℝ) < 40 := exp_36_lt_forty
  have h2 : (163:ℝ)/4 ≤ (d:ℝ)/4 := by
    have : (163:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
    linarith
  linarith

/-! ## `log x ≤ 2 √x` -/

lemma log_le_two_sqrt {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h0 : (0:ℝ) < x := by linarith
  have hpos : (0:ℝ) < Real.sqrt x := Real.sqrt_pos.mpr h0
  have h := Real.log_le_sub_one_of_pos hpos
  have hlog : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt h0.le]; ring
  have hs : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt h0.le
  rw [hlog]
  nlinarith [Real.sqrt_nonneg x]

/-! ## The `3/2`-telescoping -/

lemma sqrt_sub_sqrt {v : ℕ} (hv : 2 ≤ v) :
    Real.sqrt (v:ℝ) - Real.sqrt ((v:ℝ)-1)
      = 1/(Real.sqrt (v:ℝ) + Real.sqrt ((v:ℝ)-1)) := by
  have hv2 : (2:ℝ) ≤ (v:ℝ) := by exact_mod_cast hv
  have hv1 : (0:ℝ) < (v:ℝ) - 1 := by linarith
  have hv0 : (0:ℝ) < (v:ℝ) := by linarith
  have hs : Real.sqrt (v:ℝ) * Real.sqrt (v:ℝ) = (v:ℝ) := Real.mul_self_sqrt hv0.le
  have ht : Real.sqrt ((v:ℝ)-1) * Real.sqrt ((v:ℝ)-1) = (v:ℝ)-1 :=
    Real.mul_self_sqrt hv1.le
  have hs0 : (0:ℝ) < Real.sqrt (v:ℝ) := Real.sqrt_pos.mpr hv0
  have ht0 : (0:ℝ) < Real.sqrt ((v:ℝ)-1) := Real.sqrt_pos.mpr hv1
  have hkey : (Real.sqrt (v:ℝ) - Real.sqrt ((v:ℝ)-1))
      * (Real.sqrt (v:ℝ) + Real.sqrt ((v:ℝ)-1)) = 1 := by
    nlinarith [hs, ht]
  field_simp
  linarith [hkey]

lemma inv_mul_sqrt_le {v : ℕ} (hv : 2 ≤ v) :
    (1:ℝ)/((v:ℝ) * Real.sqrt (v:ℝ)) ≤ 2*(1/Real.sqrt ((v:ℝ)-1) - 1/Real.sqrt (v:ℝ)) := by
  have hv2 : (2:ℝ) ≤ (v:ℝ) := by exact_mod_cast hv
  have hv1 : (0:ℝ) < (v:ℝ) - 1 := by linarith
  have hv0 : (0:ℝ) < (v:ℝ) := by linarith
  have hs : Real.sqrt (v:ℝ) * Real.sqrt (v:ℝ) = (v:ℝ) := Real.mul_self_sqrt hv0.le
  have ht : Real.sqrt ((v:ℝ)-1) * Real.sqrt ((v:ℝ)-1) = (v:ℝ)-1 :=
    Real.mul_self_sqrt hv1.le
  have hs0 : (0:ℝ) < Real.sqrt (v:ℝ) := Real.sqrt_pos.mpr hv0
  have ht0 : (0:ℝ) < Real.sqrt ((v:ℝ)-1) := Real.sqrt_pos.mpr hv1
  have hst := sqrt_sub_sqrt hv
  -- key: t ≤ 2 v (s - t)
  have hkey : Real.sqrt ((v:ℝ)-1) ≤ 2*(v:ℝ)*(Real.sqrt (v:ℝ) - Real.sqrt ((v:ℝ)-1)) := by
    rw [hst, mul_one_div, le_div_iff₀ (by positivity)]
    nlinarith [hs, ht]
  have hR : 2*(1/Real.sqrt ((v:ℝ)-1) - 1/Real.sqrt (v:ℝ))
      = 2*(Real.sqrt (v:ℝ) - Real.sqrt ((v:ℝ)-1))
        / (Real.sqrt ((v:ℝ)-1) * Real.sqrt (v:ℝ)) := by
    field_simp
  rw [hR, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [hkey, hs, ht, hs0, ht0]

/-! ## Sums over `ℕ` -/

lemma sum_range_inv_sq_aux (M : ℕ) :
    ∑ k ∈ Finset.range (M+1), (1:ℝ)/((k:ℝ)+1)^2 ≤ 2 - 1/((M:ℝ)+1) := by
  induction M with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : (1:ℝ)/((n:ℝ)+1+1)^2 ≤ 1/((n:ℝ)+1) - 1/((n:ℝ)+1+1) := by
      have he : 1/((n:ℝ)+1) - 1/((n:ℝ)+1+1) = 1/(((n:ℝ)+1)*((n:ℝ)+1+1)) := by
        field_simp
        ring
      rw [he, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast
    linarith

lemma telescope_sqrt (M : ℕ) :
    ∑ k ∈ Finset.range M, ((1:ℝ)/Real.sqrt ((k:ℝ)+1) - 1/Real.sqrt ((k:ℝ)+2))
      = 1 - 1/Real.sqrt ((M:ℝ)+1) := by
  induction M with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- `∑ 1/v² ≤ 2` over a finite set of positive integers. -/
lemma sum_inv_sq_le {V : Finset ℕ} (hV : ∀ v ∈ V, 1 ≤ v) :
    ∑ v ∈ V, (1:ℝ)/(v:ℝ)^2 ≤ 2 := by
  rcases Finset.eq_empty_or_nonempty V with he | hne
  · rw [he]; simp
  · obtain ⟨v0, hv0⟩ := hne
    set M := V.sup id with hM
    have hsub : V ⊆ Finset.range (M+1) := by
      intro v hv
      rw [Finset.mem_range]
      have h1 : v ≤ M := by rw [hM]; exact Finset.le_sup (f := id) hv
      omega
    have hstep : ∑ v ∈ V, (1:ℝ)/(v:ℝ)^2 ≤ ∑ v ∈ Finset.range (M+1), (1:ℝ)/(v:ℝ)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity)
    have h0 : ∑ v ∈ Finset.range (M+1), (1:ℝ)/(v:ℝ)^2
        = ∑ k ∈ Finset.range M, (1:ℝ)/((k:ℝ)+1)^2 := by
      rw [Finset.sum_range_succ']
      norm_num
    rw [h0] at hstep
    have h2 := sum_range_inv_sq_aux M
    rw [Finset.sum_range_succ] at h2
    have h4 : (0:ℝ) ≤ 1/((M:ℝ)+1)^2 := by positivity
    have h5 : (0:ℝ) ≤ 1/((M:ℝ)+1) := by positivity
    have h6 : ∑ k ∈ Finset.range M, (1:ℝ)/((k:ℝ)+1)^2 ≤ 2 := by linarith
    linarith

/-- The range form of the `3/2` series bound. -/
lemma sum_inv_mul_sqrt_range : ∀ M : ℕ, 1 ≤ M →
    ∑ k ∈ Finset.range M, (1:ℝ)/(((k:ℝ)+1) * Real.sqrt ((k:ℝ)+1))
      ≤ 1 + 2*(1 - 1/Real.sqrt (M:ℝ)) := by
  intro M
  induction M with
  | zero => intro h; omega
  | succ n ih =>
    intro hn
    rcases Nat.eq_or_lt_of_le hn with heq | hlt
    · have hn0 : n = 0 := by omega
      subst hn0
      simp
    · have hn1 : 1 ≤ n := by omega
      rw [Finset.sum_range_succ]
      have h1 := ih hn1
      have h2 := inv_mul_sqrt_le (v := n+1) (by omega)
      have h3 : ((n:ℝ)+1) ≠ 0 := by positivity
      have h4 : Real.sqrt ((n:ℝ)+1) ≠ 0 := by positivity
      have hcast : (((n+1 : ℕ)):ℝ) = (n:ℝ)+1 := by push_cast; ring
      rw [hcast]
      have h5 : (1:ℝ)/(((n:ℝ)+1) * Real.sqrt ((n:ℝ)+1))
          ≤ 2*(1/Real.sqrt ((n:ℝ)+1-1) - 1/Real.sqrt ((n:ℝ)+1)) := by
        have := h2
        rwa [hcast] at this
      have h6 : ((n:ℝ)+1-1) = (n:ℝ) := by ring
      rw [h6] at h5
      linarith

/-- A finite set of positive integers: `∑ 1/(v√v) ≤ 3`. -/
lemma sum_inv_mul_sqrt_le {V : Finset ℕ} (hV : ∀ v ∈ V, 1 ≤ v) :
    ∑ v ∈ V, (1:ℝ)/((v:ℝ) * Real.sqrt (v:ℝ)) ≤ 3 := by
  rcases Finset.eq_empty_or_nonempty V with he | hne
  · rw [he]; simp
  · obtain ⟨v0, hv0⟩ := hne
    set M := V.sup id with hM
    have hM1 : 1 ≤ M := by
      have h1 : 1 ≤ v0 := hV v0 hv0
      have h2 : v0 ≤ M := by rw [hM]; exact Finset.le_sup (f := id) hv0
      omega
    have hsub : V ⊆ Finset.range (M+1) := by
      intro v hv
      rw [Finset.mem_range]
      have h1 : v ≤ M := by rw [hM]; exact Finset.le_sup (f := id) hv
      omega
    have hstep : ∑ v ∈ V, (1:ℝ)/((v:ℝ) * Real.sqrt (v:ℝ))
        ≤ ∑ v ∈ Finset.range (M+1), (1:ℝ)/((v:ℝ) * Real.sqrt (v:ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity)
    have h0 : ∑ v ∈ Finset.range (M+1), (1:ℝ)/((v:ℝ) * Real.sqrt (v:ℝ))
        = ∑ k ∈ Finset.range M, (1:ℝ)/(((k:ℝ)+1) * Real.sqrt ((k:ℝ)+1)) := by
      rw [Finset.sum_range_succ']
      norm_num
    rw [h0] at hstep
    have h2 := sum_inv_mul_sqrt_range M hM1
    have h3 : (0:ℝ) < Real.sqrt (M:ℝ) := by positivity
    have h4 : 1/Real.sqrt (M:ℝ) ≥ 0 := by positivity
    linarith


/-- `∑ log v / v² ≤ 6` over a finite set of positive integers. -/
lemma sum_log_inv_sq_le {V : Finset ℕ} (hV : ∀ v ∈ V, 1 ≤ v) :
    ∑ v ∈ V, Real.log (v:ℝ)/(v:ℝ)^2 ≤ 6 := by
  have h1 : ∑ v ∈ V, Real.log (v:ℝ)/(v:ℝ)^2
      ≤ ∑ v ∈ V, 2/((v:ℝ) * Real.sqrt (v:ℝ)) := by
    refine Finset.sum_le_sum (fun v hv => ?_)
    have hv1 : (1:ℝ) ≤ (v:ℝ) := by exact_mod_cast hV v hv
    have hv0 : (0:ℝ) < (v:ℝ) := by linarith
    have hs : Real.sqrt (v:ℝ) * Real.sqrt (v:ℝ) = (v:ℝ) := Real.mul_self_sqrt hv0.le
    have he : 2/((v:ℝ) * Real.sqrt (v:ℝ)) = 2*Real.sqrt (v:ℝ)/(v:ℝ)^2 := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      nlinarith [hs]
    rw [he, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [log_le_two_sqrt hv1, sq_nonneg (v:ℝ)]
  have h2 : ∑ v ∈ V, 2/((v:ℝ) * Real.sqrt (v:ℝ))
      = 2 * ∑ v ∈ V, 1/((v:ℝ) * Real.sqrt (v:ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun v _ => by rw [mul_one_div])
  have h3 := sum_inv_mul_sqrt_le hV
  rw [h2] at h1
  linarith

/-- The value of `f` at the axis point `i v √d / 2`, for `v ≥ 1`. -/
lemma frad_axis_eq (d : ℕ) (hd : 0 < d) {v : ℤ} (hv : 1 ≤ v) :
    frad d (((v:ℝ) * r0 d) ^ 2)
      = 4 * (Lf d + 2 * Real.log (v:ℝ)) / ((v:ℝ)^2 * (d:ℝ)) := by
  have hd0 : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
  have hv1 : (1:ℝ) ≤ (v:ℝ) := by exact_mod_cast hv
  have hv0 : (0:ℝ) < (v:ℝ) := by linarith
  have hvsq : ((v:ℝ) * r0 d)^2 = (v:ℝ)^2 * ((d:ℝ)/4) := by
    rw [r0, mul_pow, div_pow, Real.sq_sqrt hd0.le]
    ring
  have ht : (d:ℝ)/4 ≤ (v:ℝ)^2 * ((d:ℝ)/4) := by
    have h1 : (1:ℝ) ≤ (v:ℝ)^2 := by nlinarith
    nlinarith
  rw [hvsq, frad_eq_log ht, Real.log_mul (by positivity) (by linarith), Real.log_pow,
    ← Lf]
  field_simp
  ring

/-- Distinct orange points have distinct imaginary parts. -/
lemma orange_inj {p q : ℤ × ℤ} (hp : 0 < (pt d p.1 p.2).1) (hp2 : ¬ 1 ≤ (pt d p.1 p.2).1)
    (hq : 0 < (pt d q.1 q.2).1) (hq2 : ¬ 1 ≤ (pt d q.1 q.2).1) (h : p.2 = q.2) : p = q := by
  have h1 : (pt d p.1 p.2).1 = 1/2 := by
    rcases re_classify hp with h | h
    · exact h
    · exact absurd h hp2
  have h2 : (pt d q.1 q.2).1 = 1/2 := by
    rcases re_classify hq with h' | h'
    · exact h'
    · exact absurd h' hq2
  have hp1 : 2 * ((p.1 : ℝ) + (p.2 : ℝ)/2) = 1 := by
    rw [← pt_fst, h1]; norm_num
  have hq1 : 2 * ((q.1 : ℝ) + (q.2 : ℝ)/2) = 1 := by
    rw [← pt_fst, h2]; norm_num
  have hZ : 2 * p.1 + p.2 = 1 := by exact_mod_cast (by linarith : (2:ℝ) * p.1 + p.2 = 1)
  have hZ' : 2 * q.1 + q.2 = 1 := by exact_mod_cast (by linarith : (2:ℝ) * q.1 + q.2 = 1)
  have : p.1 = q.1 := by omega
  exact Prod.ext this h

/-- **The axis terms**: `(1/2)∑ f(b√-d/2) ≤ (4L+24)/d`. -/
theorem axis_terms_le (hd : 163 ≤ d) (N : ℕ) :
    (1/2) * ∑ p ∈ (latticeFinset d N).filter (fun p => ¬ 1 ≤ (pt d p.1 p.2).1),
        frad d (((p.2 : ℝ) * r0 d) ^ 2) ≤ (4 * Lf d + 24) / (d:ℝ) := by
  classical
  have hd0 : (0:ℝ) < (d:ℝ) := by
    have : (0:ℕ) < d := by omega
    exact_mod_cast this
  set O := (latticeFinset d N).filter (fun p => ¬ 1 ≤ (pt d p.1 p.2).1) with hO
  -- each term in closed form, and positive imaginary parts
  have hv1 : ∀ p ∈ O, 1 ≤ p.2 := by
    intro p hp
    exact (mem_box.mp (latticeFinset_subset_box (Finset.mem_filter.mp hp).1)).2.1
  have hpos : ∀ p ∈ O, 0 < (pt d p.1 p.2).1 := by
    intro p hp
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
  have hneg : ∀ p ∈ O, ¬ 1 ≤ (pt d p.1 p.2).1 := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  have hinj : ∀ p ∈ O, ∀ q ∈ O, (p.2).toNat = (q.2).toNat → p = q := by
    intro p hp q hq he
    have h1 : 1 ≤ p.2 := hv1 p hp
    have h2 : 1 ≤ q.2 := hv1 q hq
    have h3 : p.2 = q.2 := by
      have := congrArg (fun n : ℕ => (n:ℤ)) he
      push_cast at this
      rw [Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ p.2),
        Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ q.2)] at this
      exact this
    exact orange_inj (hpos p hp) (hneg p hp) (hpos q hq) (hneg q hq) h3
  set V := O.image (fun p => (p.2).toNat) with hV
  have hVpos : ∀ v ∈ V, 1 ≤ v := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    have h1 : 1 ≤ p.2 := hv1 p hp
    have h2 : (1:ℤ) ≤ p.2 := h1
    have := Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ p.2) ▸ h1
    omega
  -- rewrite the sum as a sum over `V`
  have hsum : ∑ p ∈ O, frad d (((p.2 : ℝ) * r0 d) ^ 2)
      = ∑ v ∈ V, 4 * (Lf d + 2 * Real.log (v:ℝ)) / ((v:ℝ)^2 * (d:ℝ)) := by
    rw [hV, Finset.sum_image hinj]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [frad_axis_eq d (by omega) (hv1 p hp)]
    have h1 : 1 ≤ p.2 := hv1 p hp
    have hcast : (((p.2).toNat : ℕ) : ℝ) = (p.2 : ℝ) := by
      have h2 : (((p.2).toNat : ℕ) : ℤ) = p.2 := Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ p.2)
      calc (((p.2).toNat : ℕ) : ℝ) = ((((p.2).toNat : ℕ) : ℤ) : ℝ) := by push_cast; ring
        _ = ((p.2 : ℤ) : ℝ) := by rw [h2]
    rw [hcast]
  have hsplit : ∑ v ∈ V, 4 * (Lf d + 2 * Real.log (v:ℝ)) / ((v:ℝ)^2 * (d:ℝ))
      = (4/(d:ℝ)) * (Lf d * ∑ v ∈ V, 1/(v:ℝ)^2
          + 2 * ∑ v ∈ V, Real.log (v:ℝ)/(v:ℝ)^2) := by
    have h1 : ∀ v ∈ V, 4 * (Lf d + 2 * Real.log (v:ℝ)) / ((v:ℝ)^2 * (d:ℝ))
        = (4/(d:ℝ)) * (Lf d * (1/(v:ℝ)^2) + 2 * (Real.log (v:ℝ)/(v:ℝ)^2)) := by
      intro v hv
      have hv1' : (1:ℝ) ≤ (v:ℝ) := by exact_mod_cast hVpos v hv
      have hv0 : (0:ℝ) < (v:ℝ) := by linarith
      field_simp
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsum, hsplit]
  have hA := sum_inv_sq_le hVpos
  have hB := sum_log_inv_sq_le hVpos
  have hL : (0:ℝ) ≤ Lf d := by linarith [Lf_ge_36 hd]
  have hd4 : (0:ℝ) < 4/(d:ℝ) := by positivity
  have key : Lf d * ∑ v ∈ V, 1/(v:ℝ)^2 + 2 * ∑ v ∈ V, Real.log (v:ℝ)/(v:ℝ)^2
      ≤ Lf d * 2 + 12 := by
    have h1 : Lf d * ∑ v ∈ V, 1/(v:ℝ)^2 ≤ Lf d * 2 :=
      mul_le_mul_of_nonneg_left hA hL
    have h2 : (2:ℝ) * ∑ v ∈ V, Real.log (v:ℝ)/(v:ℝ)^2 ≤ 2 * 6 :=
      mul_le_mul_of_nonneg_left hB (by norm_num)
    linarith
  have step : (4/(d:ℝ)) * (Lf d * ∑ v ∈ V, 1/(v:ℝ)^2
        + 2 * ∑ v ∈ V, Real.log (v:ℝ)/(v:ℝ)^2)
      ≤ (4/(d:ℝ)) * (Lf d * 2 + 12) := mul_le_mul_of_nonneg_left key hd4.le
  have eq1 : (1/2) * ((4/(d:ℝ)) * (Lf d * 2 + 12)) = (4 * Lf d + 24)/(d:ℝ) := by
    field_simp
    ring
  linarith [step, eq1]

end

end LandauSiegel.Prop85
