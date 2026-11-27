/-
# Small primes are inert in `ℤ[(1+√-d)/2]`, hence `classNumber = 1`

For `d ≡ 3 (mod 4)` the order `R d = ℤ[ω]`, `ω = (1+√-d)/2`, has the coordinate model
`mk d u v = u + v ω`, `ω² = ω - c`, `4c = d+1`, and conjugation `mk d u v ↦ mk d (u+v) (-v)`.
We prove

* `(p : R d) ∣ mk d u v ↔ p ∣ u ∧ p ∣ v` (`mk_dvd_iff`);
* if the norm form `u² + uv + c v²` is anisotropic mod `p`, then `(p)` is a **maximal**
  ideal of `R d`: for `x = u + vω` with `x ∉ (p)` the norm `N = u²+uv+cv²` is a unit
  mod `p`, so `x · (s·x̄) ≡ 1 (mod p)` by Bézout, i.e. `(p) + (x) = ⊤`
  (`isMaximal_span_of_aniso`);
* `(p)` maximal is preserved by ring isomorphisms (`isMaximal_span_map_equiv`).

Instantiating the anisotropy certificate (a finite `decide` over `ZMod p`) at the primes
`2, 3, 5, 7` that are inert for `d = 11, 19, 43, 67, 163`, transporting along
`orderEquiv : R d ≃+* 𝓞 K`, and applying `Minkowski.classNumber_eq_one_of_inert`, gives
`classNumber K = 1` for every imaginary quadratic `K` with `discr K = -d`
(`classNumber_eq_one_*` at the end of the file).

No `sorry`, no custom axioms, no `native_decide`.
-/
module

public import Mathlib
public import LandauSiegel.Theorem8_2.OrderIso
public import LandauSiegel.Classify.Minkowski

@[expose] public section

open NumberField

set_option linter.style.haveILetI false

namespace LandauSiegel.Theorem8_2.Inert

open LandauSiegel.Theorem8_2.SplitPrime

/-! ## Membership in `(p)` in coordinates -/

/-- `(p : R d) * mk d s t = mk d (p*s) (p*t)`. -/
theorem mk_nat_mul {d : ℕ} (hd : d % 4 = 3) (p : ℕ) (s t : ℤ) :
    (p : R d) * mk d s t = mk d ((p : ℤ) * s) ((p : ℤ) * t) := by
  rw [← mk_natCast (d := d) (p := p), mk_mul_apply hd]
  norm_num

/-- Membership in the ideal `(p)` of `R d`, in coordinates. -/
theorem mk_dvd_iff {d : ℕ} (hd : d % 4 = 3) (hd0 : 0 < d) (p : ℕ) (u v : ℤ) :
    (p : R d) ∣ mk d u v ↔ ((p : ℤ) ∣ u ∧ (p : ℤ) ∣ v) := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨s, t, hst⟩ := R_coord hd y
    have hy' : y = mk d s t := Subtype.ext (by rw [mk_coe]; exact hst)
    rw [hy', mk_nat_mul hd] at hy
    obtain ⟨h1, h2⟩ := mk_inj hd0 hy
    exact ⟨⟨s, h1⟩, ⟨t, h2⟩⟩
  · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    exact ⟨mk d s t, by rw [mk_nat_mul hd, hs, ht]⟩

/-! ## Anisotropy of the norm form modulo `p` -/

/-- If the norm form of `R d` is anisotropic mod `p`, then `p ∣ quad d u v` forces
`p ∣ u` and `p ∣ v`. -/
theorem aniso_of_zmod {p : ℕ} (hp : p.Prime) {c : ℤ}
    (h : ∀ x y : ZMod p, x * x + x * y + (c : ZMod p) * y * y = 0 → x = 0 ∧ y = 0) :
    ∀ u v : ℤ, (p : ℤ) ∣ (u * u + u * v + c * v * v) → ((p : ℤ) ∣ u ∧ (p : ℤ) ∣ v) := by
  intro u v huv
  haveI : Fact p.Prime := ⟨hp⟩
  have hz : (((u * u + u * v + c * v * v : ℤ)) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr huv
  push_cast at hz
  obtain ⟨h1, h2⟩ := h (u : ZMod p) (v : ZMod p) hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp h1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp h2⟩

/-- `u² + uv + cv²` with `c` odd is anisotropic mod `2`. -/
theorem aniso_two (c : ℤ) (hc : (c : ZMod 2) = 1) :
    ∀ u v : ℤ, (2 : ℤ) ∣ (u * u + u * v + c * v * v) → ((2 : ℤ) ∣ u ∧ (2 : ℤ) ∣ v) := by
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  refine aniso_of_zmod (by norm_num) ?_
  rw [hc]
  decide

/-- `u² + uv + cv²` with `c ≡ 2 (mod 3)` is anisotropic mod `3`. -/
theorem aniso_three (c : ℤ) (hc : (c : ZMod 3) = 2) :
    ∀ u v : ℤ, (3 : ℤ) ∣ (u * u + u * v + c * v * v) → ((3 : ℤ) ∣ u ∧ (3 : ℤ) ∣ v) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  refine aniso_of_zmod (by norm_num) ?_
  rw [hc]
  decide

/-- `u² + uv + cv²` with `c ≡ 1 (mod 5)` is anisotropic mod `5`. -/
theorem aniso_five_one (c : ℤ) (hc : (c : ZMod 5) = 1) :
    ∀ u v : ℤ, (5 : ℤ) ∣ (u * u + u * v + c * v * v) → ((5 : ℤ) ∣ u ∧ (5 : ℤ) ∣ v) := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine aniso_of_zmod (by norm_num) ?_
  rw [hc]
  decide

/-- `u² + uv + cv²` with `c ≡ 2 (mod 5)` is anisotropic mod `5`. -/
theorem aniso_five_two (c : ℤ) (hc : (c : ZMod 5) = 2) :
    ∀ u v : ℤ, (5 : ℤ) ∣ (u * u + u * v + c * v * v) → ((5 : ℤ) ∣ u ∧ (5 : ℤ) ∣ v) := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine aniso_of_zmod (by norm_num) ?_
  rw [hc]
  decide

/-- `u² + uv + cv²` with `c ≡ 6 (mod 7)` is anisotropic mod `7`. -/
theorem aniso_seven (c : ℤ) (hc : (c : ZMod 7) = 6) :
    ∀ u v : ℤ, (7 : ℤ) ∣ (u * u + u * v + c * v * v) → ((7 : ℤ) ∣ u ∧ (7 : ℤ) ∣ v) := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  refine aniso_of_zmod (by norm_num) ?_
  rw [hc]
  decide

/-! ## `(p)` is maximal when the norm form is anisotropic mod `p` -/

/-- **Anisotropy gives maximality.**  If the norm form `u² + uv + m v²` of `R d` has no
nontrivial zero mod `p`, then the ideal `(p)` of `R d` is maximal: for `x = u + vω ∉ (p)`
the integer `N = u² + uv + m v²` is coprime to `p`, so `sN ≡ 1 (mod p)` and
`x · (s x̄) = sN ≡ 1`, i.e. `(p) + (x) = ⊤`. -/
theorem isMaximal_span_of_aniso {d p : ℕ} (hd : d % 4 = 3) (hd0 : 0 < d) (hp : p.Prime)
    (haniso : ∀ u v : ℤ, (p : ℤ) ∣ (u * u + u * v + mZ d * v * v) →
      ((p : ℤ) ∣ u ∧ (p : ℤ) ∣ v)) :
    (Ideal.span {(p : R d)}).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  constructor
  · intro h1
    rw [Ideal.mem_span_singleton] at h1
    have h1' : (p : R d) ∣ mk d 1 0 := by rw [mk_one]; exact h1
    obtain ⟨h1u, -⟩ := (mk_dvd_iff hd hd0 p 1 0).mp h1'
    have hp1 : p ∣ 1 := by exact_mod_cast h1u
    exact hp.not_dvd_one hp1
  · intro J x hJ hxnot hxmem
    obtain ⟨u, v, huv⟩ := R_coord hd x
    have hx : x = mk d u v := Subtype.ext (by rw [mk_coe]; exact huv)
    have hxn : ¬ ((p : ℤ) ∣ u ∧ (p : ℤ) ∣ v) := by
      rintro h
      exact hxnot (by rw [hx, Ideal.mem_span_singleton]; exact (mk_dvd_iff hd hd0 p u v).mpr h)
    have hN : ¬ (p : ℤ) ∣ (u * u + u * v + mZ d * v * v) := fun h => hxn (haniso u v h)
    have hcop : IsCoprime (u * u + u * v + mZ d * v * v) (p : ℤ) := by
      have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      exact ((hp'.coprime_iff_not_dvd).mpr hN).symm
    obtain ⟨s, t, hst⟩ :
        ∃ s t : ℤ, s * (u * u + u * v + mZ d * v * v) + t * (p : ℤ) = 1 := hcop
    have hconj : mk d (s * (u + v)) (s * (-v)) = (s : R d) * mk d (u + v) (-v) := by
      rw [← mk_intCast (d := d) (n := s), mk_mul_apply hd]
      norm_num
    have hmul : x * mk d (s * (u + v)) (s * (-v))
        = ((s * (u * u + u * v + mZ d * v * v) : ℤ) : R d) := by
      rw [hx, hconj, ← mul_assoc, mul_comm (mk d u v) (s : R d), mul_assoc,
        mul_conj_coord hd, ← Int.cast_mul]
    have hone : ((s * (u * u + u * v + mZ d * v * v) : ℤ) : R d) + (t : R d) * (p : R d)
        = 1 := by
      have hcast : (((s * (u * u + u * v + mZ d * v * v) : ℤ) : R d) + (t : R d) * (p : R d))
          = (((s * (u * u + u * v + mZ d * v * v) + t * (p : ℤ) : ℤ)) : R d) := by
        push_cast
        ring
      rw [hcast, hst]
      simp
    have hpJ : (p : R d) ∈ J := hJ (Ideal.subset_span (Set.mem_singleton _))
    have hmem : x * mk d (s * (u + v)) (s * (-v)) + (t : R d) * (p : R d) ∈ J :=
      J.add_mem (Ideal.mul_mem_right _ J hxmem) (Ideal.mul_mem_left J (t : R d) hpJ)
    rw [hmul, hone] at hmem
    exact hmem

/-! ## Transport to `𝓞 K` -/

/-- Maximality of `(p)` transfers across a ring isomorphism. -/
theorem isMaximal_span_map_equiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (p : ℕ) (h : (Ideal.span {(p : R)}).IsMaximal) :
    (Ideal.span {(p : S)}).IsMaximal := by
  have hmap : Ideal.map (e : R →+* S) (Ideal.span {(p : R)}) = Ideal.span {(p : S)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  rw [← hmap]
  rw [Ideal.isMaximal_iff] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · intro hc
    obtain ⟨x, hxI, hx⟩ := (Ideal.mem_map_iff_of_surjective (e : R →+* S) e.surjective).mp hc
    refine h1 ?_
    have hxe : (e : R →+* S) x = (e : R →+* S) 1 := by rw [hx]; exact (map_one e).symm
    have hx1 : x = 1 := e.injective hxe
    rwa [hx1] at hxI
  · intro J x hIJ hxJ hxmem
    have hle : Ideal.span {(p : R)} ≤ Ideal.comap (e : R →+* S) J := by
      intro y hy
      rw [Ideal.mem_comap]
      exact hIJ (Ideal.mem_map_of_mem (e : R →+* S) hy)
    have hx' : e.symm x ∉ Ideal.span {(p : R)} := by
      intro hmem
      have h2' : x ∈ Ideal.map (e : R →+* S) (Ideal.span {(p : R)}) := by
        simpa using Ideal.mem_map_of_mem (e : R →+* S) hmem
      exact hxJ h2'
    have hxmem' : e.symm x ∈ Ideal.comap (e : R →+* S) J := by
      rw [Ideal.mem_comap]
      simpa using hxmem
    have h1' := h2 _ _ hle hx' hxmem'
    rw [Ideal.mem_comap] at h1'
    simpa using h1'

/-- **Inertness in `R d` gives inertness in `𝓞 K`** for any degree-two number field of
discriminant `-d`, via `orderEquiv : R d ≃+* 𝓞 K`. -/
theorem isMaximal_span_ringOfIntegers {d : ℕ} (hmod : d % 4 = 3) (hpos : 0 < d)
    (hsq : Squarefree (d : ℤ)) {K : Type*} [Field K] [NumberField K]
    (hfin : Module.finrank ℚ K = 2) (hdisc : NumberField.discr K = -(d : ℤ))
    {p : ℕ} (hp : (Ideal.span {(p : R d)}).IsMaximal) :
    (Ideal.span {(p : NumberField.RingOfIntegers K)}).IsMaximal := by
  obtain ⟨δ, hδ2⟩ := QuadraticSqrt.exists_sq_eq_neg (K := K) hfin hdisc
  have hδ2' : δ * δ = algebraMap ℚ K (-(d : ℚ)) := by rw [hδ2]; push_cast; ring
  obtain ⟨ω, hω, hωsq⟩ := exists_omega_ring (K := K) hmod hpos hδ2'
  exact isMaximal_span_map_equiv (orderEquiv (K := K) hmod hpos hsq hfin hδ2' hω hωsq) p hp

/-- `⌊M K⌋₊ ≤ B` when `√d < 3(B+1)/2`. -/
theorem floor_mink_le {K : Type*} [Field K] [NumberField K]
    {d B : ℕ} (hfin : Module.finrank ℚ K = 2)
    (hdisc : NumberField.discr K = -(d : ℤ)) (hd : 0 < d)
    (hB : Real.sqrt (d : ℝ) < 3 * ((B : ℝ) + 1) / 2) : ⌊mink K⌋₊ ≤ B := by
  have h0 : 0 ≤ mink K := by rw [mink_eq hfin hdisc hd]; positivity
  have hlt : mink K < ((B + 1 : ℕ) : ℝ) := by
    have h := mink_lt (K := K) hfin hdisc hd (B := B + 1) (by simpa using hB)
    simpa using h
  have h2 := (Nat.floor_lt h0 (n := B + 1)).mpr hlt
  omega

/-! ## The certificates: `p = 2, 3, 5, 7` are inert for `d = 11, 19, 43, 67, 163`

All five `d` satisfy `d ≡ 3 (mod 4)`, so `mZ d = (d+1)/4` and `4c = d+1`; the norm form
`u² + uv + cv²` is anisotropic mod `p` exactly when `-d` is not a square mod `p`. -/

theorem isMaximal_R_11 (p : ℕ) (hp : p.Prime) (hp2 : p ≤ 2) :
    (Ideal.span {(p : R 11)}).IsMaximal := by
  have h2 : 2 ≤ p := hp.two_le
  interval_cases p
  exact isMaximal_span_of_aniso (d := 11) (p := 2) (by norm_num) (by norm_num) (by norm_num)
    (aniso_two (mZ 11) (by decide))

theorem isMaximal_R_19 (p : ℕ) (hp : p.Prime) (hp2 : p ≤ 2) :
    (Ideal.span {(p : R 19)}).IsMaximal := by
  have h2 : 2 ≤ p := hp.two_le
  interval_cases p
  exact isMaximal_span_of_aniso (d := 19) (p := 2) (by norm_num) (by norm_num) (by norm_num)
    (aniso_two (mZ 19) (by decide))

theorem isMaximal_R_43 (p : ℕ) (hp : p.Prime) (hp4 : p ≤ 4) :
    (Ideal.span {(p : R 43)}).IsMaximal := by
  have h2 : 2 ≤ p := hp.two_le
  interval_cases p
  · exact isMaximal_span_of_aniso (d := 43) (p := 2) (by norm_num) (by norm_num) (by norm_num)
      (aniso_two (mZ 43) (by decide))
  · exact isMaximal_span_of_aniso (d := 43) (p := 3) (by norm_num) (by norm_num) (by norm_num)
      (aniso_three (mZ 43) (by decide))
  · exact absurd hp (by decide)

theorem isMaximal_R_67 (p : ℕ) (hp : p.Prime) (hp5 : p ≤ 5) :
    (Ideal.span {(p : R 67)}).IsMaximal := by
  have h2 : 2 ≤ p := hp.two_le
  interval_cases p
  · exact isMaximal_span_of_aniso (d := 67) (p := 2) (by norm_num) (by norm_num) (by norm_num)
      (aniso_two (mZ 67) (by decide))
  · exact isMaximal_span_of_aniso (d := 67) (p := 3) (by norm_num) (by norm_num) (by norm_num)
      (aniso_three (mZ 67) (by decide))
  · exact absurd hp (by decide)
  · exact isMaximal_span_of_aniso (d := 67) (p := 5) (by norm_num) (by norm_num) (by norm_num)
      (aniso_five_two (mZ 67) (by decide))

theorem isMaximal_R_163 (p : ℕ) (hp : p.Prime) (hp8 : p ≤ 8) :
    (Ideal.span {(p : R 163)}).IsMaximal := by
  have h2 : 2 ≤ p := hp.two_le
  interval_cases p
  · exact isMaximal_span_of_aniso (d := 163) (p := 2) (by norm_num) (by norm_num) (by norm_num)
      (aniso_two (mZ 163) (by decide))
  · exact isMaximal_span_of_aniso (d := 163) (p := 3) (by norm_num) (by norm_num) (by norm_num)
      (aniso_three (mZ 163) (by decide))
  · exact absurd hp (by decide)
  · exact isMaximal_span_of_aniso (d := 163) (p := 5) (by norm_num) (by norm_num) (by norm_num)
      (aniso_five_one (mZ 163) (by decide))
  · exact absurd hp (by decide)
  · exact isMaximal_span_of_aniso (d := 163) (p := 7) (by norm_num) (by norm_num) (by norm_num)
      (aniso_seven (mZ 163) (by decide))
  · exact absurd hp (by decide)

/-- **`classNumber K = 1` for `discr K = -11`.** -/
theorem classNumber_eq_one_11 {K : Type*} [Field K] [NumberField K]
    (hfin : Module.finrank ℚ K = 2) (hdisc : NumberField.discr K = -(11 : ℤ)) :
    NumberField.classNumber K = 1 := by
  refine classNumber_eq_one_of_inert (K := K) (B := 2) ?_ ?_
  · refine floor_mink_le (K := K) (d := 11) (B := 2) hfin hdisc (by norm_num) ?_
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  · intro p hp hpB
    exact isMaximal_span_ringOfIntegers (K := K) (d := 11) (by norm_num) (by norm_num)
      (by norm_num) hfin hdisc (isMaximal_R_11 p hp hpB)

/-- **`classNumber K = 1` for `discr K = -19`.** -/
theorem classNumber_eq_one_19 {K : Type*} [Field K] [NumberField K]
    (hfin : Module.finrank ℚ K = 2) (hdisc : NumberField.discr K = -(19 : ℤ)) :
    NumberField.classNumber K = 1 := by
  refine classNumber_eq_one_of_inert (K := K) (B := 2) ?_ ?_
  · refine floor_mink_le (K := K) (d := 19) (B := 2) hfin hdisc (by norm_num) ?_
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  · intro p hp hpB
    exact isMaximal_span_ringOfIntegers (K := K) (d := 19) (by norm_num) (by norm_num)
      (by norm_num) hfin hdisc (isMaximal_R_19 p hp hpB)

/-- **`classNumber K = 1` for `discr K = -43`.** -/
theorem classNumber_eq_one_43 {K : Type*} [Field K] [NumberField K]
    (hfin : Module.finrank ℚ K = 2) (hdisc : NumberField.discr K = -(43 : ℤ)) :
    NumberField.classNumber K = 1 := by
  refine classNumber_eq_one_of_inert (K := K) (B := 4) ?_ ?_
  · refine floor_mink_le (K := K) (d := 43) (B := 4) hfin hdisc (by norm_num) ?_
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  · intro p hp hpB
    exact isMaximal_span_ringOfIntegers (K := K) (d := 43) (by norm_num) (by norm_num)
      (by norm_num) hfin hdisc (isMaximal_R_43 p hp hpB)

/-- **`classNumber K = 1` for `discr K = -67`.** -/
theorem classNumber_eq_one_67 {K : Type*} [Field K] [NumberField K]
    (hfin : Module.finrank ℚ K = 2) (hdisc : NumberField.discr K = -(67 : ℤ)) :
    NumberField.classNumber K = 1 := by
  refine classNumber_eq_one_of_inert (K := K) (B := 5) ?_ ?_
  · refine floor_mink_le (K := K) (d := 67) (B := 5) hfin hdisc (by norm_num) ?_
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  · intro p hp hpB
    exact isMaximal_span_ringOfIntegers (K := K) (d := 67) (by norm_num) (by norm_num)
      (by norm_num) hfin hdisc (isMaximal_R_67 p hp hpB)

/-- **`classNumber K = 1` for `discr K = -163`.** -/
theorem classNumber_eq_one_163 {K : Type*} [Field K] [NumberField K]
    (hfin : Module.finrank ℚ K = 2) (hdisc : NumberField.discr K = -(163 : ℤ)) :
    NumberField.classNumber K = 1 := by
  refine classNumber_eq_one_of_inert (K := K) (B := 8) ?_ ?_
  · refine floor_mink_le (K := K) (d := 163) (B := 8) hfin hdisc (by norm_num) ?_
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  · intro p hp hpB
    exact isMaximal_span_ringOfIntegers (K := K) (d := 163) (by norm_num) (by norm_num)
      (by norm_num) hfin hdisc (isMaximal_R_163 p hp hpB)

/-- **`classNumber K = 1` for `discr K = -3`.**  The Minkowski bound is `⌊M K⌋₊ = 1` here,
so no inertness input is needed: the criterion's quantifier ranges over `p ∈ 1`. -/
theorem classNumber_eq_one_3 {K : Type*} [Field K] [NumberField K]
    (hfin : Module.finrank ℚ K = 2) (hdisc : NumberField.discr K = -(3 : ℤ)) :
    NumberField.classNumber K = 1 := by
  refine classNumber_eq_one_of_inert (K := K) (B := 1) ?_ ?_
  · refine floor_mink_le (K := K) (d := 3) (B := 1) hfin hdisc (by norm_num) ?_
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  · intro p hp hpB
    exfalso
    have h2 := hp.two_le
    omega

/-- **`classNumber K = 1` for `discr K = -4`.**  The Minkowski bound is `⌊M K⌋₊ = 1` here,
so no inertness input is needed: the criterion's quantifier ranges over `p ∈ 1`. -/
theorem classNumber_eq_one_4 {K : Type*} [Field K] [NumberField K]
    (hfin : Module.finrank ℚ K = 2) (hdisc : NumberField.discr K = -(4 : ℤ)) :
    NumberField.classNumber K = 1 := by
  refine classNumber_eq_one_of_inert (K := K) (B := 1) ?_ ?_
  · refine floor_mink_le (K := K) (d := 4) (B := 1) hfin hdisc (by norm_num) ?_
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  · intro p hp hpB
    exfalso
    have h2 := hp.two_le
    omega

/-- **`classNumber K = 1` for `discr K = -7`.**  The Minkowski bound is `⌊M K⌋₊ = 1` here,
so no inertness input is needed: the criterion's quantifier ranges over `p ∈ 1`. -/
theorem classNumber_eq_one_7 {K : Type*} [Field K] [NumberField K]
    (hfin : Module.finrank ℚ K = 2) (hdisc : NumberField.discr K = -(7 : ℤ)) :
    NumberField.classNumber K = 1 := by
  refine classNumber_eq_one_of_inert (K := K) (B := 1) ?_ ?_
  · refine floor_mink_le (K := K) (d := 7) (B := 1) hfin hdisc (by norm_num) ?_
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  · intro p hp hpB
    exfalso
    have h2 := hp.two_le
    omega

/-- **`classNumber K = 1` for `discr K = -8`.**  The Minkowski bound is `⌊M K⌋₊ = 1` here,
so no inertness input is needed: the criterion's quantifier ranges over `p ∈ 1`. -/
theorem classNumber_eq_one_8 {K : Type*} [Field K] [NumberField K]
    (hfin : Module.finrank ℚ K = 2) (hdisc : NumberField.discr K = -(8 : ℤ)) :
    NumberField.classNumber K = 1 := by
  refine classNumber_eq_one_of_inert (K := K) (B := 1) ?_ ?_
  · refine floor_mink_le (K := K) (d := 8) (B := 1) hfin hdisc (by norm_num) ?_
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  · intro p hp hpB
    exfalso
    have h2 := hp.two_le
    omega

end LandauSiegel.Theorem8_2.Inert
