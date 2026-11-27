/-
# `𝓞_K = ℤ[(1+√-d)/2]`: the order identification

For a degree-two number field `K` with `NumberField.discr K = -(d:ℤ)`, `d ≡ 3 (mod 4)`
and `d` squarefree we build a ring isomorphism
`R d ≃+* 𝓞 K`, where `R d = ℤ[(1+√-d)/2] ⊆ ℂ` is the explicit order of
`LandauSiegel.Theorem8_2.QuadraticAlgebra`.

Ingredients:

* `QuadraticSqrt.exists_sq_eq_neg`: a degree-two number field of discriminant `-d`
  contains `δ` with `δ² = -d`.
* `QuadraticSqrt.exists_coords_half` (from Tau Ceti's description of the ring of integers of a
  quadratic field): every `x ∈ 𝓞 K` is `a + b ω` with `a b : ℤ`, `ω = (1+δ)/2`.
* New here: the resulting ring isomorphism.
-/
module

public import LandauSiegel.Theorem8_2.QuadraticSqrt
public import LandauSiegel.Theorem8_2.RingOfIntegers
public import LandauSiegel.Theorem8_2.QuadraticAlgebra

@[expose] public section

set_option maxHeartbeats 2000000

namespace LandauSiegel
namespace Theorem8_2
namespace SplitPrime

open Theorem5_2 Polynomial

variable {K : Type*} [Field K] [NumberField K]

/-! ## The element `ω = (1 + δ)/2 ∈ 𝓞 K` -/

section Omega

variable {d : ℕ}

/-- `m = (d+1)/4` as an integer. -/
def mI (d : ℕ) : ℤ := ((d + 1) / 4 : ℕ)

lemma four_mI {d : ℕ} (hmod : d % 4 = 3) : 4 * mI d = (d : ℤ) + 1 := by
  have h : 4 * ((d + 1) / 4) = d + 1 := Nat.mul_div_cancel' (by omega : 4 ∣ d + 1)
  have h' : ((4 * ((d + 1) / 4) : ℕ) : ℤ) = ((d + 1 : ℕ) : ℤ) := by rw [h]
  simp only [mI]
  push_cast at h' ⊢
  linarith

lemma mI_eq_mZ {d : ℕ} (hmod : d % 4 = 3) : mI d = mZ d := by
  have h4 : 4 * mI d = (d : ℤ) + 1 := four_mI hmod
  have h4' : 4 * mZ d = (d : ℤ) + 1 := mZ_spec hmod
  linarith

/-- `ω = (1+δ)/2` lies in `𝓞 K` and satisfies `ω² = ω - m`. -/
theorem exists_omega_ring (hmod : d % 4 = 3) (hd : 0 < d) {δ : K}
    (hδ2 : δ * δ = algebraMap ℚ K (-(d : ℚ))) :
    ∃ ω : NumberField.RingOfIntegers K,
      algebraMap (NumberField.RingOfIntegers K) K ω = (1 + δ) / 2 ∧
      ω * ω = ω - algebraMap ℤ (NumberField.RingOfIntegers K) (mI d) := by
  classical
  set w : K := (1 + δ) / 2 with hwdef
  set k : ℚ := (mI d : ℚ) with hkdef
  have hk4 : (4 : ℚ) * k = (d : ℚ) + 1 := by
    have h := four_mI hmod
    have h' : ((4 : ℤ) * mI d : ℤ) = ((d : ℤ) + 1) := h
    have h'' : (4 : ℚ) * (mI d : ℚ) = (d : ℚ) + 1 := by exact_mod_cast h'
    rw [hkdef]; exact h''
  have hz' : δ * δ = -algebraMap ℚ K (d : ℚ) := by rw [hδ2, map_neg]
  have hk4K : (4 : K) * algebraMap ℚ K k = algebraMap ℚ K ((d : ℚ) + 1) := by
    rw [← map_ofNat (algebraMap ℚ K) 4, ← map_mul, hk4]
  have hk4K' : 4 * algebraMap ℚ K k = algebraMap ℚ K (d : ℚ) + 1 := by
    rw [hk4K, map_add, map_one]
  have hkc : (k : K) = algebraMap ℚ K k := by simp
  have hw : w ^ 2 - w + algebraMap ℚ K k = 0 := by
    rw [hwdef]
    field_simp
    norm_num
    rw [hkc]
    linear_combination hz' + hk4K'
  have hkwit : algebraMap ℤ K (mI d) = algebraMap ℚ K k := by
    rw [hkdef]
    simp
  have hint : IsIntegral ℤ w := by
    refine ⟨X ^ 2 - X + C (mI d), ?_, ?_⟩
    · have h2 : (X ^ 2 - X : ℤ[X]).Monic :=
        (monic_X_pow 2).sub_of_left (by rw [degree_X, degree_X_pow]; norm_num)
      refine h2.add_of_left ?_
      rw [degree_sub_eq_left_of_degree_lt (by rw [degree_X, degree_X_pow]; norm_num),
        degree_X_pow]
      exact lt_of_le_of_lt degree_C_le (by norm_num)
    · simp only [eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
      rw [hkwit]
      exact hw
  obtain ⟨ω, hω⟩ := (IsIntegralClosure.isIntegral_iff (A := NumberField.RingOfIntegers K)).mp hint
  have hωval : algebraMap (NumberField.RingOfIntegers K) K ω = (1 + δ) / 2 := hω
  refine ⟨ω, hωval, ?_⟩
  apply IsIntegralClosure.algebraMap_injective (NumberField.RingOfIntegers K) ℤ K
  rw [map_sub, map_mul, hω, ← IsScalarTower.algebraMap_apply ℤ (NumberField.RingOfIntegers K) K (mI d),
    hkwit]
  linear_combination hw

end Omega

/-! ## Integral coordinates in `ℤ[ω]`: every element of `𝓞 K` is `a + bω` -/

/-- **The coordinate statement**: every element of `𝓞 K` is `a + b ω` with `a b : ℤ`,
where `ω = (1+δ)/2`. This is the standard description `𝓞 K = ℤ[(1+√-d)/2]` for
`d ≡ 3 (mod 4)` squarefree, taken from Tau Ceti via `QuadraticSqrt.exists_coords_half`. -/
theorem exists_coords_omega {d : ℕ} (hmod : d % 4 = 3) (hd : 0 < d)
    (hsq : Squarefree (d : ℤ)) (hfin : Module.finrank ℚ K = 2) {δ : K}
    (hδ2 : δ * δ = algebraMap ℚ K (-(d : ℚ))) {ω : NumberField.RingOfIntegers K}
    (hω : algebraMap (NumberField.RingOfIntegers K) K ω = (1 + δ) / 2)
    (x : NumberField.RingOfIntegers K) :
    ∃ a b : ℤ, x = algebraMap ℤ (NumberField.RingOfIntegers K) a
      + algebraMap ℤ (NumberField.RingOfIntegers K) b * ω :=
  QuadraticSqrt.exists_coords_half hfin hd hsq hmod hδ2 hω x


/-! ## The ring isomorphism `R d ≃+* 𝓞 K` -/

section Iso

variable {d : ℕ}

/-- Coordinates of an element of `R d` in the basis `(1, ω)`. -/
noncomputable def coordsOf (hmod : d % 4 = 3) (z : R d) : ℤ × ℤ :=
  ⟨(R_coord hmod z).choose, ((R_coord hmod z).choose_spec).choose⟩

lemma coordsOf_spec (hmod : d % 4 = 3) (z : R d) :
    (z : ℂ) = ((coordsOf hmod z).1 : ℂ) + ((coordsOf hmod z).2 : ℂ) * om d :=
  ((R_coord hmod z).choose_spec).choose_spec

lemma coordsOf_mk (hmod : d % 4 = 3) (hdpos : 0 < d) (u v : ℤ) :
    coordsOf hmod (mk d u v) = (u, v) := by
  have h := coordsOf_spec hmod (mk d u v)
  have h2 : mk d u v = mk d (coordsOf hmod (mk d u v)).1 (coordsOf hmod (mk d u v)).2 :=
    Subtype.ext h
  obtain ⟨h1, h2'⟩ := mk_inj hdpos h2
  exact Prod.ext h1.symm h2'.symm

/-- The coordinate map `R d → 𝓞 K`: `a + bω ↦ a + b ω_K`. -/
noncomputable def toROI (hmod : d % 4 = 3) {ω : NumberField.RingOfIntegers K} :
    R d → NumberField.RingOfIntegers K :=
  fun z => algebraMap ℤ (NumberField.RingOfIntegers K) (coordsOf hmod z).1
    + algebraMap ℤ (NumberField.RingOfIntegers K) (coordsOf hmod z).2 * ω

lemma toROI_mk (hmod : d % 4 = 3) (hdpos : 0 < d) {ω : NumberField.RingOfIntegers K} (u v : ℤ) :
    toROI (K := K) hmod (ω := ω) (mk d u v)
      = algebraMap ℤ (NumberField.RingOfIntegers K) u
        + algebraMap ℤ (NumberField.RingOfIntegers K) v * ω := by
  simp only [toROI, coordsOf_mk hmod hdpos]

lemma toROI_zero (hmod : d % 4 = 3) (hdpos : 0 < d) {ω : NumberField.RingOfIntegers K} :
    toROI (K := K) hmod (ω := ω) 0 = 0 := by
  rw [← mk_zero d, toROI_mk hmod hdpos]
  simp

lemma toROI_one (hmod : d % 4 = 3) (hdpos : 0 < d) {ω : NumberField.RingOfIntegers K} :
    toROI (K := K) hmod (ω := ω) 1 = 1 := by
  rw [← mk_one d, toROI_mk hmod hdpos]
  simp

lemma toROI_add (hmod : d % 4 = 3) (hdpos : 0 < d) {ω : NumberField.RingOfIntegers K}
    (x y : R d) :
    toROI (K := K) hmod (ω := ω) (x + y)
      = toROI (K := K) hmod (ω := ω) x + toROI (K := K) hmod (ω := ω) y := by
  obtain ⟨u, v, hx⟩ := R_coord hmod x
  obtain ⟨u', v', hy⟩ := R_coord hmod y
  have hx' : x = mk d u v := Subtype.ext hx
  have hy' : y = mk d u' v' := Subtype.ext hy
  rw [hx', hy', mk_add, toROI_mk hmod hdpos, toROI_mk hmod hdpos, toROI_mk hmod hdpos,
    map_add, map_add]
  push_cast
  ring

lemma toROI_mul (hmod : d % 4 = 3) (hdpos : 0 < d) {ω : NumberField.RingOfIntegers K}
    (hωsq : ω * ω = ω - algebraMap ℤ (NumberField.RingOfIntegers K) (mI d)) (x y : R d) :
    toROI (K := K) hmod (ω := ω) (x * y)
      = toROI (K := K) hmod (ω := ω) x * toROI (K := K) hmod (ω := ω) y := by
  obtain ⟨u, v, hx⟩ := R_coord hmod x
  obtain ⟨u', v', hy⟩ := R_coord hmod y
  have hx' : x = mk d u v := Subtype.ext hx
  have hy' : y = mk d u' v' := Subtype.ext hy
  rw [hx', hy', mk_mul hmod, toROI_mk hmod hdpos, toROI_mk hmod hdpos, toROI_mk hmod hdpos]
  have hω' : ω * ω - ω + algebraMap ℤ (NumberField.RingOfIntegers K) (mI d) = 0 := by
    rw [hωsq]; ring
  rw [mI_eq_mZ hmod] at hω'
  push_cast
  linear_combination (-(algebraMap ℤ (NumberField.RingOfIntegers K) v
    * algebraMap ℤ (NumberField.RingOfIntegers K) v')) * hω'

/-- The ring hom `R d →+* 𝓞 K`, `ω ↦ ω_K`. -/
noncomputable def toROIHom (hmod : d % 4 = 3) (hdpos : 0 < d)
    {ω : NumberField.RingOfIntegers K}
    (hωsq : ω * ω = ω - algebraMap ℤ (NumberField.RingOfIntegers K) (mI d)) :
    R d →+* NumberField.RingOfIntegers K where
  toFun := toROI hmod (ω := ω)
  map_one' := toROI_one hmod hdpos
  map_mul' := toROI_mul hmod hdpos hωsq
  map_zero' := toROI_zero hmod hdpos
  map_add' := toROI_add hmod hdpos

/-- `(1, ω_K)` is `ℚ`-linearly independent: coefficients are unique. -/
lemma omega_coords_unique (hfin : Module.finrank ℚ K = 2) {d : ℕ} (hd : 0 < d) {δ : K}
    (hδ2 : δ * δ = algebraMap ℚ K (-(d : ℚ))) {ω : NumberField.RingOfIntegers K}
    (hω : algebraMap (NumberField.RingOfIntegers K) K ω = (1 + δ) / 2)
    {a b a' b' : ℚ}
    (h : algebraMap ℚ K a + algebraMap ℚ K b * δ = algebraMap ℚ K a' + algebraMap ℚ K b' * δ) :
    a = a' ∧ b = b' := by
  have hδ : δ ∉ Set.range (algebraMap ℚ K) :=
    QuadraticSqrt.notMem_of_sq_eq_neg (by exact_mod_cast hd : (0:ℤ) < (d:ℤ)) hδ2
  have h1 : algebraMap ℚ K (a - a') + algebraMap ℚ K (b - b') * δ = 0 := by
    rw [map_sub, map_sub]
    linear_combination h
  have hb : b - b' = 0 := by
    by_contra hne
    have hbK : algebraMap ℚ K (b - b') ≠ 0 := by
      intro h
      exact hne ((algebraMap ℚ K).injective (by simpa using h))
    have hbK'' : (algebraMap ℚ K b - algebraMap ℚ K b') ≠ 0 := by
      rw [← map_sub]; exact hbK
    have hδexpr : δ = algebraMap ℚ K (-((a - a') / (b - b'))) := by
      rw [map_neg, map_div₀, map_sub, map_sub, ← neg_div]
      rw [eq_div_iff hbK'']
      have h' := h1
      rw [map_sub, map_sub] at h'
      rw [mul_comm, eq_neg_iff_add_eq_zero]
      simpa only [add_comm] using h'
    exact hδ ⟨_, hδexpr.symm⟩
  have ha : a - a' = 0 := by
    have h : algebraMap ℚ K (a - a') = 0 := by
      rw [hb] at h1
      simpa using h1
    exact (algebraMap ℚ K).injective (by simpa using h)
  exact ⟨sub_eq_zero.mp ha, sub_eq_zero.mp hb⟩

/-- The coordinate map is injective. -/
lemma toROI_injective (hmod : d % 4 = 3) (hdpos : 0 < d) (hfin : Module.finrank ℚ K = 2)
    {δ : K} (hδ2 : δ * δ = algebraMap ℚ K (-(d : ℚ))) {ω : NumberField.RingOfIntegers K}
    (hω : algebraMap (NumberField.RingOfIntegers K) K ω = (1 + δ) / 2) :
    Function.Injective (toROI (K := K) hmod (ω := ω)) := by
  intro x y hxy
  obtain ⟨u, v, hx⟩ := R_coord hmod x
  obtain ⟨u', v', hy⟩ := R_coord hmod y
  have hx' : x = mk d u v := Subtype.ext hx
  have hy' : y = mk d u' v' := Subtype.ext hy
  rw [hx', hy', toROI_mk hmod hdpos, toROI_mk hmod hdpos] at hxy
  have hK : ((u : K) + (v : K) * ((1 + δ) / 2)) = ((u' : K) + (v' : K) * ((1 + δ) / 2)) := by
    have h := congrArg (algebraMap (NumberField.RingOfIntegers K) K) hxy
    simp only [map_add, map_mul, hω] at h
    rw [← IsScalarTower.algebraMap_apply ℤ (NumberField.RingOfIntegers K) K,
      ← IsScalarTower.algebraMap_apply ℤ (NumberField.RingOfIntegers K) K,
      ← IsScalarTower.algebraMap_apply ℤ (NumberField.RingOfIntegers K) K,
      ← IsScalarTower.algebraMap_apply ℤ (NumberField.RingOfIntegers K) K] at h
    simpa using h
  -- turn into the `(1, δ)` coordinates and apply uniqueness
  have h2 : algebraMap ℚ K ((2 * u + v : ℤ) : ℚ) + algebraMap ℚ K ((v : ℤ) : ℚ) * δ
      = algebraMap ℚ K ((2 * u' + v' : ℤ) : ℚ) + algebraMap ℚ K ((v' : ℤ) : ℚ) * δ := by
    have hL : ((2 : K) * ((u : K) + (v : K) * ((1 + δ) / 2)))
        = algebraMap ℚ K ((2 * u + v : ℤ) : ℚ) + algebraMap ℚ K ((v : ℤ) : ℚ) * δ := by
      rw [show algebraMap ℚ K ((2 * u + v : ℤ) : ℚ) = ((2 * u + v : ℤ) : K) from
          map_intCast _ _,
        show algebraMap ℚ K ((v : ℤ) : ℚ) = ((v : ℤ) : K) from map_intCast _ _]
      push_cast
      ring
    have hR : ((2 : K) * ((u' : K) + (v' : K) * ((1 + δ) / 2)))
        = algebraMap ℚ K ((2 * u' + v' : ℤ) : ℚ) + algebraMap ℚ K ((v' : ℤ) : ℚ) * δ := by
      rw [show algebraMap ℚ K ((2 * u' + v' : ℤ) : ℚ) = ((2 * u' + v' : ℤ) : K) from
          map_intCast _ _,
        show algebraMap ℚ K ((v' : ℤ) : ℚ) = ((v' : ℤ) : K) from map_intCast _ _]
      push_cast
      ring
    rw [← hL, ← hR, hK]
  obtain ⟨h1, h2'⟩ := omega_coords_unique hfin hdpos hδ2 hω h2
  have hv : v = v' := by
    have : (v : ℚ) = (v' : ℚ) := h2'
    exact_mod_cast this
  have hu : u = u' := by
    have h3 : ((2 * u + v : ℤ) : ℚ) = ((2 * u' + v' : ℤ) : ℚ) := h1
    push_cast at h3
    have : (u : ℚ) = (u' : ℚ) := by
      rw [show (v : ℚ) = (v' : ℚ) from by exact_mod_cast hv] at h3
      linarith
    exact_mod_cast this
  rw [hx', hy', hu, hv]

/-- The coordinate map is surjective. -/
lemma toROI_surjective (hmod : d % 4 = 3) (hdpos : 0 < d) (hsq : Squarefree (d : ℤ))
    (hfin : Module.finrank ℚ K = 2) {δ : K} (hδ2 : δ * δ = algebraMap ℚ K (-(d : ℚ)))
    {ω : NumberField.RingOfIntegers K}
    (hω : algebraMap (NumberField.RingOfIntegers K) K ω = (1 + δ) / 2) :
    Function.Surjective (toROI (K := K) hmod (ω := ω)) := by
  intro x
  obtain ⟨a, b, hab⟩ := exists_coords_omega hmod hdpos hsq hfin hδ2 hω x
  exact ⟨mk d a b, by rw [toROI_mk hmod hdpos]; exact hab.symm⟩

/-- **The order identification** `R d ≃+* 𝓞 K`. -/
noncomputable def orderEquiv (hmod : d % 4 = 3) (hdpos : 0 < d) (hsq : Squarefree (d : ℤ))
    (hfin : Module.finrank ℚ K = 2) {δ : K} (hδ2 : δ * δ = algebraMap ℚ K (-(d : ℚ)))
    {ω : NumberField.RingOfIntegers K}
    (hω : algebraMap (NumberField.RingOfIntegers K) K ω = (1 + δ) / 2)
    (hωsq : ω * ω = ω - algebraMap ℤ (NumberField.RingOfIntegers K) (mI d)) :
    R d ≃+* NumberField.RingOfIntegers K :=
  RingEquiv.ofBijective (toROIHom hmod hdpos hωsq)
    ⟨toROI_injective hmod hdpos hfin hδ2 hω, toROI_surjective hmod hdpos hsq hfin hδ2 hω⟩

/-! ## Consequences: the split-prime representation from `HasClassNumberOne` -/

/-- **`R d` is a principal ideal ring** for a class-number-one quadratic field of
discriminant `-d`, `d ≡ 3 (mod 4)`, `d` squarefree. -/
theorem isPrincipalIdealRing_R {d : ℕ} (hmod : d % 4 = 3) (hd : 0 < d)
    (hsq : Squarefree (d : ℤ)) {K : Type*} [Field K] [NumberField K]
    (hfin : Module.finrank ℚ K = 2) (hdisc : NumberField.discr K = -(d : ℤ))
    (hclass : NumberField.classNumber K = 1) : IsPrincipalIdealRing (R d) := by
  obtain ⟨δ, hδ2⟩ := QuadraticSqrt.exists_sq_eq_neg (K := K) hfin hdisc
  have hδ2' : δ * δ = algebraMap ℚ K (-(d : ℚ)) := by
    rw [hδ2]; push_cast; ring
  obtain ⟨ω, hω, hωsq⟩ := exists_omega_ring (K := K) hmod hd hδ2'
  exact isPrincipalIdealRing_of_ringEquiv
    (orderEquiv (K := K) hmod hd hsq hfin hδ2' hω hωsq)
    (NumberField.classNumber_eq_one_iff.mp hclass)

/-- **Every split prime is the norm of a first-quadrant lattice point**: the
representation input `SplitRep d` is now unconditional. -/
theorem splitRep_of_hasClassNumberOne {d : ℕ} (hd163 : 163 ≤ d) (hmod : d % 4 = 3)
    (hsq : Squarefree d) (hc : HasClassNumberOne d) : SplitRep d := by
  obtain ⟨K, hF, hNF, hfin, hdisc, hclass⟩ := hc
  letI : Field K := hF
  letI : NumberField K := hNF
  have hd : 0 < d := by omega
  have hsqZ : Squarefree (d : ℤ) := by
    rw [← Int.squarefree_natAbs]
    simpa using hsq
  exact splitRep_of_pid hmod (by omega)
    (isPrincipalIdealRing_R hmod hd hsqZ hfin hdisc hclass)

/-- **Lemma 8.5 in the regime `N < r₀²` (`4N < d`), unconditionally.** -/
theorem splitSum_le_of_four_mul_lt_unconditional {d N : ℕ} (hd163 : 163 ≤ d)
    (hmod : d % 4 = 3) (hsq : Squarefree d) (hc : HasClassNumberOne d)
    (hN : 4 * N < d) :
    splitSum (-(d : ℤ)) N ≤ Real.pi * (Real.log (N : ℝ)) ^ 2 / (4 * Real.sqrt d) :=
  splitSum_le_of_four_mul_lt_of_rep hd163 hmod
    (splitRep_of_hasClassNumberOne hd163 hmod hsq hc) hN

/-- `2` is not split, unconditionally (no `p = 2` convention patch). -/
theorem kroneckerPrime_two_ne_one_unconditional {d : ℕ} (hd163 : 163 ≤ d)
    (hmod : d % 4 = 3) (hsq : Squarefree d) (hc : HasClassNumberOne d) :
    kroneckerPrime (-(d : ℤ)) 2 ≠ 1 :=
  kroneckerPrime_two_ne_one_of_rep hd163 hmod
    (splitRep_of_hasClassNumberOne hd163 hmod hsq hc)

/-- The quarter-disc placement, unconditionally. -/
theorem split_mem_quarterDisc_unconditional {d N : ℕ} (hd163 : 163 ≤ d)
    (hmod : d % 4 = 3) (hsq : Squarefree d) (hc : HasClassNumberOne d)
    {p : ℕ} (hp : p.Prime) (hk : kroneckerPrime (-(d : ℤ)) p = 1) (hpN : p ≤ N) :
    ∃ z : R d, 0 < ((z : ℂ)).re ∧ 0 < ((z : ℂ)).im ∧
      Complex.normSq ((z : ℂ)) = (p : ℝ) ∧ Complex.normSq ((z : ℂ)) ≤ (N : ℝ) :=
  split_mem_quarterDisc hmod (by omega)
    (splitRep_of_hasClassNumberOne hd163 hmod hsq hc) hp hk hpN


/-- **The geometry interface, unconditionally**: for every split prime `p` there is a
first-quadrant lattice point of norm `p`, and `p > d/4`. -/
theorem split_prime_first_quadrant_point_unconditional {d : ℕ} (hd163 : 163 ≤ d)
    (hmod : d % 4 = 3) (hsq : Squarefree d) (hc : HasClassNumberOne d) {p : ℕ}
    (hp : p.Prime) (hk : kroneckerPrime (-(d : ℤ)) p = 1) :
    ∃ a b : ℤ, 0 < b ∧ 0 < (a : ℝ) + (b : ℝ) / 2 ∧
      ((a : ℝ) + (b : ℝ) / 2) ^ 2 + (d : ℝ) * (b : ℝ) ^ 2 / 4 = (p : ℝ) ∧
      (d : ℝ) < 4 * (p : ℝ) := by
  obtain ⟨K, hF, hNF, hfin, hdisc, hclass⟩ := hc
  letI : Field K := hF
  letI : NumberField K := hNF
  have hd : 0 < d := by omega
  have hsqZ : Squarefree (d : ℤ) := by
    rw [← Int.squarefree_natAbs]
    simpa using hsq
  exact split_prime_first_quadrant_point hmod (by omega)
    (isPrincipalIdealRing_R hmod hd hsqZ hfin hdisc hclass) hp hk


end Iso
end SplitPrime
end Theorem8_2
end LandauSiegel
