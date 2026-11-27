module

public import Mathlib
public import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers
public import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension

@[expose] public section

/-!
# The ring of integers of `ℚ(√-d)`, from Tau Ceti

Let `K` be a quadratic number field containing `δ` with `δ² = -d`, where `d > 0` is squarefree.
The standard description of `𝓞 K` is taken from Tau Ceti
(`TauCeti/NumberTheory/NumberField/Quadratic/RingOfIntegers.lean`):

* `d ≡ 3 (mod 4)`: `𝓞 K = ℤ[ω]` with `ω = (1 + δ)/2`, and `discr K = -d`
  (`NumberField.adjoin_halfGen_eq_top_of_mod_four_eq_one`,
  `NumberField.discr_eq_of_squarefree_of_mod_four_eq_one`);
* `d ≡ 1, 2 (mod 4)`: `𝓞 K = ℤ[δ]`, and `discr K = -4d`
  (`NumberField.adjoin_gen_eq_top_of_mod_four_ne_one`,
  `NumberField.discr_eq_four_mul_of_mod_four_ne_one`).

Tau Ceti states these for an algebraic integer `θ` with `minpoly ℤ θ = X² - C D` and
`Algebra.adjoin ℚ {θ} = ⊤`, with `𝓞 K` described as `Algebra.adjoin ℤ {·} = ⊤`. This file supplies
the two translations: `exists_gen` packages `δ` in that form (following Tau Ceti's
`NumberField.exists_gen_of_sq_eq_intCast`, but recording that the generator *is* `δ`), and
`exists_coords_of_adjoin_eq_top` turns `ℤ[ω] = 𝓞 K` into integer coordinates `x = a + b ω`.
-/

namespace QuadraticSqrt

open Polynomial Module NumberField
open scoped NumberField

/-- Squarefreeness is invariant under negation in `ℤ`. -/
theorem squarefree_neg_int {n : ℤ} (h : Squarefree n) : Squarefree (-n) :=
  Int.squarefree_natAbs.mp (by rw [Int.natAbs_neg]; exact Int.squarefree_natAbs.mpr h)

variable {K : Type*} [Field K] [NumberField K]

/-- A square root of a negative rational is irrational. -/
theorem notMem_of_sq_eq_neg {d : ℤ} (hd : 0 < d) {δ : K}
    (hδ2 : δ * δ = algebraMap ℚ K (-(d : ℚ))) :
    δ ∉ Set.range (algebraMap ℚ K) := by
  rintro ⟨q, hq⟩
  rw [← hq, ← map_mul] at hδ2
  have hq2 : q ^ 2 = -(d : ℚ) := by
    have h := (algebraMap ℚ K).injective hδ2
    rwa [← sq] at h
  have h0 : (0 : ℚ) ≤ q ^ 2 := sq_nonneg q
  have h1 : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  linarith

/-- **`δ` as a Tau Ceti generator.** If `[K : ℚ] = 2` and `δ² = -d` with `d > 0`, then `δ` is an
algebraic integer `θ` with `minpoly ℤ θ = X² - C (-d)` generating `K` over `ℚ`. -/
theorem exists_gen (hfin : finrank ℚ K = 2) {d : ℕ} (hd : 0 < d) {δ : K}
    (hδ2 : δ * δ = algebraMap ℚ K (-(d : ℚ))) :
    ∃ θ : 𝓞 K, (θ : K) = δ ∧ minpoly ℤ θ = X ^ 2 - C (-(d : ℤ)) ∧
      Algebra.adjoin ℚ {(θ : K)} = ⊤ := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hfin⟩
  have hδQ : δ ∉ Set.range (algebraMap ℚ K) :=
    notMem_of_sq_eq_neg (d := (d : ℤ)) (by exact_mod_cast hd) (by rw [hδ2]; push_cast; rfl)
  have hpz : aeval δ (X ^ 2 - C (-(d : ℤ))) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, sq, hδ2]
    simp
  have hint : IsIntegral ℤ δ := ⟨_, monic_X_pow_sub_C _ two_ne_zero, hpz⟩
  refine ⟨⟨δ, hint⟩, RingOfIntegers.map_mk δ hint, ?_, ?_⟩
  · set θ : 𝓞 K := ⟨δ, hint⟩
    have hθ : IsIntegral ℤ θ := RingOfIntegers.isIntegral θ
    have hpθ : aeval θ (X ^ 2 - C (-(d : ℤ))) = 0 :=
      FaithfulSMul.algebraMap_injective (𝓞 K) K <| by
        rw [← aeval_algebraMap_apply, map_zero]
        exact hpz
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hθ)
      (monic_X_pow_sub_C _ two_ne_zero) (minpoly.isIntegrallyClosed_dvd hθ hpθ) ?_).symm
    have hrat := minpoly.isIntegrallyClosed_eq_field_fractions ℚ K hθ
    have hpos := minpoly.natDegree_pos (hint.tower_top (A := ℚ))
    have hne : (minpoly ℚ δ).natDegree ≠ 1 := fun h => hδQ (minpoly.natDegree_eq_one_iff.mp h)
    have hθz : algebraMap (𝓞 K) K θ = δ := RingOfIntegers.map_mk δ hint
    rw [natDegree_X_pow_sub_C, ← (minpoly.monic hθ).natDegree_map (algebraMap ℤ ℚ), ← hrat, hθz]
    omega
  · change Algebra.adjoin ℚ {δ} = ⊤
    rw [eq_top_iff]
    intro w _
    obtain ⟨p, q, rfl⟩ :=
      Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul ℚ K hδQ w
    exact add_mem (Subalgebra.algebraMap_mem _ q)
      (mul_mem (Subalgebra.algebraMap_mem _ p) (Algebra.self_mem_adjoin_singleton ℚ δ))

/-- **Coordinates from a quadratic generator.** If `ω² = s ω + t` and `ℤ[ω]` is the whole ring,
every element is `a + b ω` with `a b : ℤ`. -/
theorem exists_coords_of_adjoin_eq_top {R : Type*} [CommRing R] {ω : R} {s t : ℤ}
    (hsq : ω * ω = (s : R) * ω + (t : R)) (htop : Algebra.adjoin ℤ {ω} = (⊤ : Subalgebra ℤ R))
    (x : R) : ∃ a b : ℤ, x = (a : R) + (b : R) * ω := by
  have hx : x ∈ Algebra.adjoin ℤ {ω} := htop ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rw [Set.mem_singleton_iff.mp hy]
    exact ⟨0, 1, by simp⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, b, rfl⟩ := hy
    obtain ⟨a', b', rfl⟩ := hz
    exact ⟨a + a', b + b', by push_cast; ring⟩
  | mul y z _ _ hy hz =>
    obtain ⟨a, b, rfl⟩ := hy
    obtain ⟨a', b', rfl⟩ := hz
    refine ⟨a * a' + b * b' * t, a * b' + a' * b + b * b' * s, ?_⟩
    push_cast
    linear_combination ((b : R) * b') * hsq

variable {d : ℕ}

/-- **`𝓞 K = ℤ[(1+δ)/2]` for `d ≡ 3 (mod 4)`**, in coordinates: if `ω ∈ 𝓞 K` is `(1 + δ)/2`, every
`x ∈ 𝓞 K` is `a + b ω`. -/
theorem exists_coords_half (hfin : finrank ℚ K = 2) (hd : 0 < d) (hsq : Squarefree (d : ℤ))
    (hmod : d % 4 = 3) {δ : K} (hδ2 : δ * δ = algebraMap ℚ K (-(d : ℚ))) {ω : 𝓞 K}
    (hω : algebraMap (𝓞 K) K ω = (1 + δ) / 2) (x : 𝓞 K) :
    ∃ a b : ℤ, x = algebraMap ℤ (𝓞 K) a + algebraMap ℤ (𝓞 K) b * ω := by
  obtain ⟨θ, hθ, hmin, hgen⟩ := exists_gen hfin hd hδ2
  have hd4 : (-(d : ℤ)) % 4 = 1 := by omega
  have hsf : Squarefree (-(d : ℤ)) := (squarefree_neg_int hsq)
  have hωeq : NumberField.halfGen hmin hd4 = ω := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    change ((NumberField.halfGen hmin hd4 : 𝓞 K) : K) = _
    rw [NumberField.coe_halfGen, hω, hθ]
  have htop := NumberField.adjoin_halfGen_eq_top_of_mod_four_eq_one hmin hgen hsf hd4
  rw [hωeq] at htop
  -- `ω² = ω - (d + 1)/4`
  have hωsq : ω * ω = ((1 : ℤ) : 𝓞 K) * ω + ((-(((d : ℤ) + 1) / 4) : ℤ) : 𝓞 K) := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    have h4 : (4 : ℤ) * (((d : ℤ) + 1) / 4) = (d : ℤ) + 1 := by omega
    have h4K : (4 : K) * ((((d : ℤ) + 1) / 4 : ℤ) : K) = (d : K) + 1 := by exact_mod_cast h4
    have hδ2' : δ * δ = -(d : K) := by rw [hδ2]; simp
    simp only [map_mul, map_add, map_neg, map_intCast, hω, Int.cast_one, one_mul, Int.cast_neg]
    linear_combination hδ2' / 4 + h4K / 4
  obtain ⟨a, b, hab⟩ := exists_coords_of_adjoin_eq_top hωsq htop x
  exact ⟨a, b, by simpa [eq_intCast] using hab⟩

/-- **`𝓞 K = ℤ[δ]` for `d ≡ 1, 2 (mod 4)`**, in coordinates: if `θ ∈ 𝓞 K` is `δ`, every `x ∈ 𝓞 K`
is `a + b θ`. -/
theorem exists_coords_gen (hfin : finrank ℚ K = 2) (hd : 0 < d) (hsq : Squarefree (d : ℤ))
    (hmod : (d : ℤ) % 4 = 1 ∨ (d : ℤ) % 4 = 2) {δ : K}
    (hδ2 : δ * δ = algebraMap ℚ K (-(d : ℚ))) {θZ : 𝓞 K} (hθZ : (θZ : K) = δ) (x : 𝓞 K) :
    ∃ a b : ℤ, x = algebraMap ℤ (𝓞 K) a + algebraMap ℤ (𝓞 K) b * θZ := by
  obtain ⟨θ, hθ, hmin, hgen⟩ := exists_gen hfin hd hδ2
  have hθeq : θ = θZ := FaithfulSMul.algebraMap_injective (𝓞 K) K (by
    change (θ : K) = (θZ : K)
    rw [hθ, hθZ])
  subst hθeq
  have hd4 : (-(d : ℤ)) % 4 ≠ 1 := by omega
  have htop := NumberField.adjoin_gen_eq_top_of_mod_four_ne_one hmin hgen (squarefree_neg_int hsq) hd4
  have hθsq : θ * θ = ((0 : ℤ) : 𝓞 K) * θ + ((-(d : ℤ) : ℤ) : 𝓞 K) := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    have hδ2' : δ * δ = -(d : K) := by rw [hδ2]; simp
    simp only [map_mul, Int.cast_zero, zero_mul, zero_add, Int.cast_neg,
      Int.cast_natCast, map_neg, map_natCast]
    change (θ : K) * (θ : K) = _
    rw [hθ, hδ2']
  obtain ⟨a, b, hab⟩ := exists_coords_of_adjoin_eq_top hθsq htop x
  exact ⟨a, b, by simpa [eq_intCast] using hab⟩

/-- **The discriminant for `d ≡ 3 (mod 4)`**: `discr K = -d`. -/
theorem discr_eq_neg_of_mod_four_eq_three (hfin : finrank ℚ K = 2) (hd : 0 < d)
    (hsq : Squarefree (d : ℤ)) (hmod : d % 4 = 3) {δ : K}
    (hδ2 : δ * δ = algebraMap ℚ K (-(d : ℚ))) : NumberField.discr K = -(d : ℤ) := by
  obtain ⟨θ, -, hmin, hgen⟩ := exists_gen hfin hd hδ2
  exact NumberField.discr_eq_of_squarefree_of_mod_four_eq_one hmin hgen (squarefree_neg_int hsq) (by omega)

/-- **The discriminant for `d ≡ 1, 2 (mod 4)`**: `discr K = -4d`. -/
theorem discr_eq_neg_four_mul (hfin : finrank ℚ K = 2) (hd : 0 < d) (hsq : Squarefree (d : ℤ))
    (hmod : (d : ℤ) % 4 = 1 ∨ (d : ℤ) % 4 = 2) {δ : K}
    (hδ2 : δ * δ = algebraMap ℚ K (-(d : ℚ))) : NumberField.discr K = -(4 * (d : ℤ)) := by
  obtain ⟨θ, -, hmin, hgen⟩ := exists_gen hfin hd hδ2
  rw [NumberField.discr_eq_four_mul_of_mod_four_ne_one hmin hgen (squarefree_neg_int hsq) (by omega)]
  ring

end QuadraticSqrt
