/-
# From split primes to lattice points: `splitSum ≤ ∑_{Q ∩ 𝒪_K} f`
-/
module

public import LandauSiegel.Prop85.RectangleSums

@[expose] public section

open scoped BigOperators
open MeasureTheory

namespace LandauSiegel.Prop85

noncomputable section

open LandauSiegel.Theorem8_2 in
/-- The Jacobi symbol at a prime divisor of `d` vanishes. -/
lemma jacobiSym_neg_eq_zero_of_dvd {d p : ℕ} (hp : p.Prime) (hpd : p ∣ d) :
    jacobiSym (-(d:ℤ)) p = 0 := by
  rw [jacobiSym.eq_zero_iff]
  refine ⟨hp.ne_zero, ?_⟩
  intro h1
  have hA : (-(d:ℤ)).natAbs = d := by simp
  have hB : (((p:ℕ):ℤ)).natAbs = p := by simp
  have hg : (-(d:ℤ)).gcd ((p:ℕ):ℤ) = p := by
    rw [Int.gcd_eq_natAbs, hA, hB, Nat.gcd_eq_right hpd]
  rw [hg] at h1
  exact hp.ne_one h1

open LandauSiegel.Theorem8_2 in
/-- `kroneckerPrime` vanishes at a prime divisor `p ≠ 2` of `d`. -/
lemma kroneckerPrime_neg_eq_zero_of_dvd {d p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpd : p ∣ d) :
    kroneckerPrime (-(d:ℤ)) p = 0 := by
  rw [kroneckerPrime, if_neg hp2]
  exact jacobiSym_neg_eq_zero_of_dvd hp hpd

variable {d : ℕ}

set_option maxHeartbeats 1000000

/-- For a non-real lattice point, `f` is the untruncated `log p / p`, `p = |z|²`. -/
lemma F_pt {u v : ℤ} (hv : v ≠ 0) :
    F d (pt d u v) = Real.log ((pt d u v).1 ^ 2 + (pt d u v).2 ^ 2)
      / ((pt d u v).1 ^ 2 + (pt d u v).2 ^ 2) := by
  have hge : (d:ℝ)/4 ≤ (pt d u v).1 ^ 2 + (pt d u v).2 ^ 2 :=
    pt_sq_ge_d4 (d := d) (u := u) (v := v) hv
  simp only [F]
  exact frad_eq_log hge

lemma sqrt_le_self_nat {N : ℕ} (hN : 1 ≤ N) : Real.sqrt (N:ℝ) ≤ (N:ℝ) := by
  have h1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  calc Real.sqrt (N:ℝ) ≤ Real.sqrt ((N:ℝ)^2) := Real.sqrt_le_sqrt (by nlinarith)
  _ = (N:ℝ) := Real.sqrt_sq (by linarith)

/-! ## The lattice point set -/

/-- A box of `ℤ²` large enough to contain all lattice points of `Q` with `v ≥ 1`. -/
def box (N : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(2 * (N : ℤ) + 2)) (2 * (N : ℤ) + 2)).product
    (Finset.Icc (1 : ℤ) (2 * (N : ℤ) + 2))

/-- The lattice points of the quarter disk, `Q ∩ 𝒪_K`. -/
def latticeFinset (d N : ℕ) : Finset (ℤ × ℤ) :=
  (box N).filter (fun p => 0 < (pt d p.1 p.2).1 ∧
    (pt d p.1 p.2).1 ^ 2 + (pt d p.1 p.2).2 ^ 2 ≤ (N : ℝ))

lemma mem_box {N : ℕ} {u v : ℤ} :
    (u, v) ∈ box N ↔ (-(2 * (N : ℤ) + 2) ≤ u ∧ u ≤ 2 * (N : ℤ) + 2) ∧
      (1 ≤ v ∧ v ≤ 2 * (N : ℤ) + 2) := by
  simp [box, and_assoc]

lemma mem_latticeFinset {N : ℕ} {u v : ℤ} (hb : (u, v) ∈ box N)
    (h1 : 0 < (pt d u v).1)
    (h2 : (pt d u v).1 ^ 2 + (pt d u v).2 ^ 2 ≤ (N : ℝ)) :
    (u, v) ∈ latticeFinset d N :=
  Finset.mem_filter.mpr ⟨hb, h1, h2⟩

lemma latticeFinset_subset_box {N : ℕ} : latticeFinset d N ⊆ box N :=
  Finset.filter_subset _ _

/-- `√d ≥ 12` for `d ≥ 163`. -/
lemma sqrt_ge_twelve (hd : 163 ≤ d) : (12:ℝ) ≤ Real.sqrt (d:ℝ) := by
  have h : (144:ℝ) ≤ (d:ℝ) := by
    have : (163:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
    linarith
  calc (12:ℝ) = Real.sqrt (12 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
  _ = Real.sqrt 144 := by norm_num
  _ ≤ Real.sqrt (d:ℝ) := Real.sqrt_le_sqrt h

/-- Every lattice point of `Q` with `v ≥ 1` lies in the box. -/
lemma mem_box_of (hd : 163 ≤ d) {N : ℕ} (hN : 1 ≤ N) {u v : ℤ} (hv : 1 ≤ v)
    (hQ : (pt d u v).1 ^ 2 + (pt d u v).2 ^ 2 ≤ (N : ℝ)) : (u, v) ∈ box N := by
  rw [mem_box]
  have hr : (6:ℝ) ≤ r0 d := by
    rw [r0]
    have := sqrt_ge_twelve hd
    linarith
  have hN0 : (0:ℝ) ≤ (N:ℝ) := by positivity
  -- bounds on the coordinates
  have him : (pt d u v).2 = (v:ℝ) * r0 d := pt_snd d u v
  have hIm2 : ((v:ℝ) * r0 d) ^ 2 ≤ (N:ℝ) := by
    rw [← him]
    nlinarith [sq_nonneg (pt d u v).1]
  have hsqrtN : (0:ℝ) ≤ Real.sqrt (N:ℝ) := Real.sqrt_nonneg _
  have hvnn : (0:ℝ) ≤ (v:ℝ) := by
    have h1 : (1:ℝ) ≤ (v:ℝ) := by exact_mod_cast hv
    linarith
  have hv6 : (v:ℝ) * 6 ≤ Real.sqrt (N:ℝ) := by
    have h1 : ((v:ℝ) * r0 d) ≤ Real.sqrt (N:ℝ) := by
      have h := Real.sqrt_le_sqrt hIm2
      rwa [Real.sqrt_sq (by positivity : (0:ℝ) ≤ (v:ℝ) * r0 d)] at h
    nlinarith
  have hvN : (v:ℝ) ≤ (N:ℝ) := by
    have h2 := sqrt_le_self_nat hN
    nlinarith
  have hRe : |(pt d u v).1| ≤ Real.sqrt (N:ℝ) := by
    rw [← Real.sqrt_sq (abs_nonneg _)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_abs (pt d u v).1])
  have hu : |(u:ℝ)| ≤ 2 * (N:ℝ) := by
    have h1 : (u:ℝ) = (pt d u v).1 - (v:ℝ) / 2 := by rw [pt_fst]; ring
    calc |(u:ℝ)| = |(pt d u v).1 - (v:ℝ) / 2| := by rw [h1]
      _ ≤ |(pt d u v).1| + |(v:ℝ) / 2| := abs_sub _ _
      _ ≤ Real.sqrt (N:ℝ) + (N:ℝ) := by
          have : |(v:ℝ) / 2| ≤ (N:ℝ) := by
            rw [abs_div]
            rw [abs_of_nonneg hvnn]
            simp only [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
            linarith
          linarith
      _ ≤ 2 * (N:ℝ) := by
          have h2 := sqrt_le_self_nat hN
          linarith
  rw [abs_le] at hu
  constructor
  · constructor
    · have h1 : (-(2 * (N:ℤ) + 2) : ℤ) ≤ -(2 * (N:ℤ)) := by omega
      have h2 : (-(2 * (N:ℤ)) : ℤ) ≤ u := by
        have : (-(2 * (N:ℝ)) : ℝ) ≤ (u:ℝ) := hu.1
        exact_mod_cast this
      omega
    · have h2 : (u:ℤ) ≤ 2 * (N:ℤ) := by
        have : (u:ℝ) ≤ 2 * (N:ℝ) := hu.2
        exact_mod_cast this
      omega
  · constructor
    · exact hv
    · have h2 : (v:ℤ) ≤ (N:ℤ) := by exact_mod_cast hvN
      omega

/-! ## Conjugation and sign reversal of lattice points -/

lemma conj_pt (d : ℕ) (u v : ℤ) :
    pt d (u + v) (-v) = ((pt d u v).1, -(pt d u v).2) := by
  simp only [pt]
  refine Prod.ext ?_ ?_ <;> push_cast <;> ring

lemma neg_pt (d : ℕ) (u v : ℤ) :
    pt d (-u) (-v) = (-(pt d u v).1, -(pt d u v).2) := by
  simp only [pt]
  refine Prod.ext ?_ ?_ <;> push_cast <;> ring

/-- `z ↦ -z̄` in coordinates: it reverses the real part and keeps the imaginary part. -/
lemma flip_pt (d : ℕ) (u v : ℤ) :
    pt d (-(u + v)) v = (-(pt d u v).1, (pt d u v).2) := by
  simp only [pt]
  refine Prod.ext ?_ ?_ <;> push_cast <;> ring

lemma norm_conj_pt (d : ℕ) (u v : ℤ) :
    (pt d (u + v) (-v)).1 ^ 2 + (pt d (u + v) (-v)).2 ^ 2
      = (pt d u v).1 ^ 2 + (pt d u v).2 ^ 2 := by
  rw [conj_pt]; ring

lemma norm_neg_pt (d : ℕ) (u v : ℤ) :
    (pt d (-u) (-v)).1 ^ 2 + (pt d (-u) (-v)).2 ^ 2
      = (pt d u v).1 ^ 2 + (pt d u v).2 ^ 2 := by
  rw [neg_pt]; ring

/-! ## Non-real lattice points of prime norm are off the imaginary axis -/

lemma re_ne_zero_of_norm_prime (hd : 163 ≤ d) (hmod : d % 4 = 3) (hsq : Squarefree d)
    {p : ℕ} (hp : p.Prime) (hk : kroneckerPrime (-(d:ℤ)) p = 1) {u v : ℤ} (hv : v ≠ 0)
    (hnorm : (pt d u v).1 ^ 2 + (pt d u v).2 ^ 2 = (p : ℝ)) : (pt d u v).1 ≠ 0 := by
  intro h0
  have hdodd : Odd d := by rw [Nat.odd_iff]; omega
  have hr : (0:ℝ) < r0 d := r0_pos (by omega)
  have him : (pt d u v).2 = (v:ℝ) * r0 d := pt_snd d u v
  have hp_eq : (p:ℝ) = ((v:ℝ) * r0 d) ^ 2 := by
    rw [← hnorm, h0, him]; ring
  have h4 : (4:ℝ) * (p:ℝ) = (v:ℝ) ^ 2 * (d:ℝ) := by
    have hsq : (Real.sqrt (d:ℝ)) ^ 2 = (d:ℝ) := Real.sq_sqrt (by positivity)
    rw [hp_eq, r0]
    nlinarith [hsq]
  have h4Z : (4:ℤ) * (p:ℤ) = v ^ 2 * (d:ℤ) := by
    have h := h4
    push_cast at h ⊢
    exact_mod_cast h
  have hdvd : (d:ℕ) ∣ 4 * p := by
    have hZ : ((d:ℤ)) ∣ ((4 * p : ℕ) : ℤ) := by
      refine ⟨v ^ 2, ?_⟩
      push_cast
      linarith [h4Z]
    exact Int.natCast_dvd_natCast.mp hZ
  by_cases hpd : p ∣ d
  · rcases eq_or_ne p 2 with hp2 | hp2
    · subst hp2
      exact (Nat.not_even_iff_odd.mpr hdodd) (even_iff_two_dvd.mpr hpd)
    · have hzero := kroneckerPrime_neg_eq_zero_of_dvd hp hp2 hpd
      rw [hzero] at hk
      norm_num at hk
  · have hcop : Nat.Coprime d p := ((hp.coprime_iff_not_dvd.mpr hpd)).symm
    have hd4 : d ∣ 4 := Nat.Coprime.dvd_of_dvd_mul_right hcop hdvd
    have : d ≤ 4 := Nat.le_of_dvd (by norm_num) hd4
    omega

/-- A non-real lattice element of prime norm has a conjugate/sign representative in the
first quadrant. -/
lemma quadrant_rep (hd : 163 ≤ d) (hmod : d % 4 = 3) (hsq : Squarefree d) {p : ℕ}
    (hp : p.Prime) (hk : kroneckerPrime (-(d:ℤ)) p = 1) {u v : ℤ} (hv : v ≠ 0)
    (hnorm : (pt d u v).1 ^ 2 + (pt d u v).2 ^ 2 = (p : ℝ)) :
    ∃ u' v' : ℤ, 1 ≤ v' ∧ 0 < (pt d u' v').1 ∧
      (pt d u' v').1 ^ 2 + (pt d u' v').2 ^ 2 = (p : ℝ) := by
  -- step 1: make `v` positive
  obtain ⟨u₁, v₁, hv₁, hnorm₁⟩ : ∃ u₁ v₁ : ℤ, 1 ≤ v₁ ∧
      (pt d u₁ v₁).1 ^ 2 + (pt d u₁ v₁).2 ^ 2 = (p:ℝ) := by
    rcases lt_or_gt_of_ne hv with hneg | hpos
    · exact ⟨u + v, -v, by omega, by rw [norm_conj_pt]; exact hnorm⟩
    · exact ⟨u, v, by omega, hnorm⟩
  -- step 2: make the real part positive
  rcases lt_trichotomy (pt d u₁ v₁).1 0 with hlt | heq | hgt
  · refine ⟨-(u₁ + v₁), v₁, hv₁, ?_, ?_⟩
    · rw [flip_pt]; simp; linarith
    · rw [flip_pt]; ring_nf; rw [hnorm₁]
  · exfalso
    exact re_ne_zero_of_norm_prime hd hmod hsq hp hk (by omega) hnorm₁ heq
  · exact ⟨u₁, v₁, hv₁, hgt, hnorm₁⟩

/-! ## The lattice points of `Q` lie in `Q` -/

lemma latticeFinset_mem_Q (hd : 0 < d) {N : ℕ} {q : ℤ × ℤ} (hq : q ∈ latticeFinset d N) :
    pt d q.1 q.2 ∈ Q N := by
  obtain ⟨hb, h1, h2⟩ := Finset.mem_filter.mp hq
  have hv : 1 ≤ q.2 := (mem_box.mp hb).2.1
  have hv1 : (1:ℝ) ≤ (q.2:ℝ) := by exact_mod_cast hv
  have hr : (0:ℝ) < r0 d := r0_pos hd
  have him : 0 < (pt d q.1 q.2).2 := by
    rw [pt_snd]; exact mul_pos (by linarith) hr
  exact ⟨h1, him, h2⟩

/-! ## `splitSum ≤ ∑_{Q ∩ 𝒪_K} f` -/

open LandauSiegel.Theorem8_2 in
/-- **From split primes to lattice points.**  Every split prime `p ≤ N` contributes a
non-real lattice element of norm `p`, whose conjugate/sign lies in the first quadrant;
distinct primes give distinct points. -/
theorem splitSum_le_lattice_sum (hd : 163 ≤ d) (hmod : d % 4 = 3) (hsq : Squarefree d)
    (hrep : ∀ p : ℕ, p.Prime → kroneckerPrime (-(d:ℤ)) p = 1 →
      ∃ u v : ℤ, v ≠ 0 ∧ (pt d u v).1 ^ 2 + (pt d u v).2 ^ 2 = (p : ℝ)) (N : ℕ) :
    splitSum (-(d:ℤ)) N ≤ ∑ q ∈ latticeFinset d N, F d (pt d q.1 q.2) := by
  classical
  set B : Finset ℕ := ((Finset.range (N + 1)).filter Nat.Prime).filter
    (fun p => kroneckerPrime (-(d:ℤ)) p = 1) with hB
  have hex : ∀ p : ℕ, p ∈ B → ∃ q : ℤ × ℤ, q ∈ latticeFinset d N ∧
      (pt d q.1 q.2).1 ^ 2 + (pt d q.1 q.2).2 ^ 2 = (p:ℝ) := by
    intro p hpB
    rw [hB] at hpB
    obtain ⟨hpN, hk⟩ := Finset.mem_filter.mp hpB
    obtain ⟨hpR, hpp⟩ := Finset.mem_filter.mp hpN
    have hpN' : p ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hpR)
    obtain ⟨u, v, hv, hnorm⟩ := hrep p hpp hk
    obtain ⟨u', v', hv', hre', hnorm'⟩ := quadrant_rep hd hmod hsq hpp hk hv hnorm
    have hp2 : 2 ≤ p := hpp.two_le
    have hpN'' : (p:ℝ) ≤ (N:ℝ) := by exact_mod_cast hpN'
    refine ⟨(u', v'), ?_, hnorm'⟩
    refine mem_latticeFinset (mem_box_of hd (by omega) hv' ?_) hre' ?_
    · rw [hnorm']; exact hpN''
    · rw [hnorm']; exact hpN''
  set q : ℕ → ℤ × ℤ := fun p => if h : p ∈ B then Classical.choose (hex p h) else (0, 1) with hq
  have hqmem : ∀ p ∈ B, q p ∈ latticeFinset d N := by
    intro p hp
    have h : q p = Classical.choose (hex p hp) := by rw [hq]; simp only [dif_pos hp]
    rw [h]
    exact (Classical.choose_spec (hex p hp)).1
  have hqnorm : ∀ p ∈ B, (pt d (q p).1 (q p).2).1 ^ 2 + (pt d (q p).1 (q p).2).2 ^ 2
      = (p:ℝ) := by
    intro p hp
    have h : q p = Classical.choose (hex p hp) := by rw [hq]; simp only [dif_pos hp]
    rw [h]
    exact (Classical.choose_spec (hex p hp)).2
  have hqF : ∀ p ∈ B, F d (pt d (q p).1 (q p).2) = Real.log p / p := by
    intro p hp
    have hv : (q p).2 ≠ 0 := by
      have hb := latticeFinset_subset_box (hqmem p hp)
      have h1 : 1 ≤ (q p).2 := (mem_box.mp hb).2.1
      omega
    rw [F_pt hv, hqnorm p hp]
  have hqinj : ∀ p ∈ B, ∀ p' ∈ B, q p = q p' → p = p' := by
    intro p hp p' hp' he
    have h1 := hqnorm p hp
    have h2 := hqnorm p' hp'
    rw [he] at h1
    have h3 : (p:ℝ) = (p':ℝ) := by rw [← h1, ← h2]
    exact_mod_cast h3
  have hsum : splitSum (-(d:ℤ)) N = ∑ p ∈ B, Real.log p / p := by
    rw [hB, splitSum, primeSum, ← Finset.sum_filter]
  calc splitSum (-(d:ℤ)) N = ∑ p ∈ B, Real.log p / p := hsum
    _ = ∑ p ∈ B, F d (pt d (q p).1 (q p).2) :=
        Finset.sum_congr rfl (fun p hp => (hqF p hp).symm)
    _ = ∑ r ∈ B.image q, F d (pt d r.1 r.2) :=
        (Finset.sum_image (s := B) (g := q) (f := fun r : ℤ × ℤ => F d (pt d r.1 r.2))
          (fun p hp p' hp' he => hqinj p hp p' hp' he)).symm
    _ ≤ ∑ r ∈ latticeFinset d N, F d (pt d r.1 r.2) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro r hr
          obtain ⟨p, hpB, rfl⟩ := Finset.mem_image.mp hr
          exact hqmem p hpB
        · intro r hr _
          exact (F_bounds_Q hd (latticeFinset_mem_Q (by omega) hr)).1

end

end LandauSiegel.Prop85


