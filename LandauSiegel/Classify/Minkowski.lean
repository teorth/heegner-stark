/-
# Small-prime inertness implies class number one (Minkowski half)

For an imaginary quadratic number field `K` with `discr K = -d`, `0 < d ≤ 163`, the
Minkowski bound of Mathlib (`NumberField.exists_ideal_in_class_of_norm_le`) reads
`M K = (2 / π) √d < 9`.  Hence every ideal class has an integral representative of
norm `≤ 8`; since `f = inertiaDeg ≤ 2` in degree two, a prime ideal of norm `≤ 8`
lies above `2, 3, 5, 7`.  If `(p)` is a *maximal* ideal of `𝓞 K` for each such `p`
(i.e. `p` is inert), then every prime above `p` **is** `(p)` and is principal, so
every ideal is principal and `classNumber K = 1`.

Nothing here is quadratic-specific beyond `nrComplexPlaces K = 1`.
-/
module

public import Mathlib

@[expose] public section

open NumberField Module

namespace LandauSiegel.Theorem8_2.Inert

open scoped Classical in
/-- The Minkowski bound `M K` of `NumberField.exists_ideal_in_class_of_norm_le`,
written out with the same expression Mathlib uses. -/
noncomputable def mink (K : Type*) [Field K] [NumberField K] : ℝ :=
  (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K *
    (↑(Module.finrank ℚ K).factorial / ↑(Module.finrank ℚ K) ^ Module.finrank ℚ K *
      √|↑(NumberField.discr K)|)

variable {K : Type*} [Field K] [NumberField K]

/-- A negative discriminant forces exactly one complex place in degree two. -/
theorem nrComplexPlaces_eq_one {d : ℕ} (hfin : Module.finrank ℚ K = 2)
    (hdisc : NumberField.discr K = -(d : ℤ)) (hd : 0 < d) :
    InfinitePlace.nrComplexPlaces K = 1 := by
  have hneg : NumberField.discr K < 0 := by rw [hdisc]; omega
  have hsign : (NumberField.discr K).sign = -1 := Int.sign_eq_neg_one_of_neg hneg
  rw [NumberField.sign_discr] at hsign
  have hodd : Odd (InfinitePlace.nrComplexPlaces K) := by
    rcases Nat.even_or_odd (InfinitePlace.nrComplexPlaces K) with h | h
    · rw [h.neg_one_pow] at hsign; exact absurd hsign (by norm_num)
    · exact h
  have hrank := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [hfin] at hrank
  obtain ⟨k, hk⟩ := hodd
  omega

/-- The Minkowski bound of an imaginary quadratic field of discriminant `-d`. -/
theorem mink_eq {d : ℕ} (hfin : Module.finrank ℚ K = 2)
    (hdisc : NumberField.discr K = -(d : ℤ)) (hd : 0 < d) :
    mink K = (2 / Real.pi) * Real.sqrt (d : ℝ) := by
  have hr := nrComplexPlaces_eq_one (K := K) hfin hdisc hd
  have habs : |(NumberField.discr K : ℝ)| = (d : ℝ) := by
    rw [hdisc]; simp
  simp only [mink, hr, hfin, habs, pow_one, Nat.factorial]
  norm_num
  ring

/-- If `√d < 3B/2` then the Minkowski bound is `< B`. -/
theorem mink_lt {d B : ℕ} (hfin : Module.finrank ℚ K = 2)
    (hdisc : NumberField.discr K = -(d : ℤ)) (hd : 0 < d)
    (hB : Real.sqrt (d : ℝ) < 3 * (B : ℝ) / 2) : mink K < (B : ℝ) := by
  rw [mink_eq hfin hdisc hd]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have h1 : 2 / Real.pi < 2 / 3 := by
    rw [div_lt_div_iff_of_pos_left (by norm_num) (by linarith) (by norm_num)]
    exact hpi
  have h0 : 0 < Real.sqrt (d : ℝ) := by
    rw [Real.sqrt_pos]; exact_mod_cast hd
  calc (2 / Real.pi) * Real.sqrt (d : ℝ) < (2 / 3) * Real.sqrt (d : ℝ) := by
        exact mul_lt_mul_of_pos_right h1 h0
    _ < (2 / 3) * (3 * (B : ℝ) / 2) := by
        have : (0:ℝ) < 2/3 := by norm_num
        exact mul_lt_mul_of_pos_left hB this
    _ = (B : ℝ) := by ring

/-- **Every class has a representative of norm `≤ 8`** (from `M K < 9`). -/
theorem exists_rep_absNorm_le_eight {d : ℕ} (hfin : Module.finrank ℚ K = 2)
    (hdisc : NumberField.discr K = -(d : ℤ)) (hd : 0 < d) (hd163 : d ≤ 163) :
    ⌊mink K⌋₊ ≤ 8 := by
  have hsqrt : Real.sqrt (d : ℝ) < 13 := by
    rw [Real.sqrt_lt' (by norm_num)]
    have : (d : ℝ) ≤ 163 := by exact_mod_cast hd163
    norm_num
    linarith
  have hlt : mink K < 9 := by
    refine mink_lt (K := K) hfin hdisc hd (B := 9) ?_
    norm_num
    linarith
  have h0 : 0 ≤ mink K := by
    rw [mink_eq hfin hdisc hd]
    positivity
  have := (Nat.floor_lt h0 (n := 9)).mpr hlt
  omega

end LandauSiegel.Theorem8_2.Inert

namespace LandauSiegel.Theorem8_2.Inert

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
/-- `(p)` is principal, as an ideal of the ring of integers. -/
theorem isPrincipal_span_prime (p : ℕ) :
    Submodule.IsPrincipal (Ideal.span {(p : NumberField.RingOfIntegers K)}) :=
  ⟨(p : NumberField.RingOfIntegers K), Ideal.submodule_span_eq.symm⟩

/-- If `(p)` is *maximal* in `𝓞 K`, every prime of `𝓞 K` above `p` equals `(p)`. -/
theorem eq_span_of_mem_primesOver {p : ℕ}
    (hmax : (Ideal.span {(p : NumberField.RingOfIntegers K)}).IsMaximal)
    {P : Ideal (NumberField.RingOfIntegers K)}
    (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver (NumberField.RingOfIntegers K)) :
    P = Ideal.span {(p : NumberField.RingOfIntegers K)} := by
  have hle : Ideal.span {(p : NumberField.RingOfIntegers K)} ≤ P := by
    have h1 := Ideal.map_comap_le (f := algebraMap ℤ (NumberField.RingOfIntegers K)) (K := P)
    rw [← Ideal.under_def, ← hP.2.over] at h1
    rwa [Ideal.map_span, Set.image_singleton, map_natCast] at h1
  exact (hmax.eq_of_le hP.1.ne_top hle).symm

/-- **The Minkowski + inertness criterion.**  If every class has an integral
representative of norm `≤ ⌊M K⌋₊` (Mathlib: `NumberField.exists_ideal_in_class_of_norm_le`)
and every rational prime `p ≤ B` generates a maximal ideal of `𝓞 K`, then `𝓞 K` is a PID. -/
theorem isPrincipalIdealRing_of_inert {B : ℕ} (hB : ⌊mink K⌋₊ ≤ B)
    (hinert : ∀ p : ℕ, p.Prime → p ≤ B →
      (Ideal.span {(p : NumberField.RingOfIntegers K)}).IsMaximal) :
    IsPrincipalIdealRing (NumberField.RingOfIntegers K) := by
  refine RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_pow_le_of_mem_primesOver_of_mem_Icc ?_
  intro p hp hpp P hP hle
  have hpB : p ≤ B := le_trans (Finset.mem_Icc.mp hp).2 hB
  rw [eq_span_of_mem_primesOver (hinert p hpp hpB) hP]
  exact isPrincipal_span_prime p

/-- **`classNumber K = 1` from small-prime inertness.** -/
theorem classNumber_eq_one_of_inert {B : ℕ} (hB : ⌊mink K⌋₊ ≤ B)
    (hinert : ∀ p : ℕ, p.Prime → p ≤ B →
      (Ideal.span {(p : NumberField.RingOfIntegers K)}).IsMaximal) :
    NumberField.classNumber K = 1 :=
  NumberField.classNumber_eq_one_iff.mpr (isPrincipalIdealRing_of_inert hB hinert)

/-- The same with the uniform bound `B = 8` for `d ≤ 163`. -/
theorem classNumber_eq_one_of_inert_eight {d : ℕ} (hfin : Module.finrank ℚ K = 2)
    (hdisc : NumberField.discr K = -(d : ℤ)) (hd : 0 < d) (hd163 : d ≤ 163)
    (hinert : ∀ p : ℕ, p.Prime → p ≤ 8 →
      (Ideal.span {(p : NumberField.RingOfIntegers K)}).IsMaximal) :
    NumberField.classNumber K = 1 :=
  classNumber_eq_one_of_inert
    (exists_rep_absNorm_le_eight hfin hdisc hd hd163) hinert

end LandauSiegel.Theorem8_2.Inert
