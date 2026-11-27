/-
# Split-prime algebra for Lemma 8.5 (`split-prime-upper-alt`)

Given `d % 4 = 3`, `d ≥ 163`, `Squarefree d` and a split prime `p`
(`kroneckerPrime (-d) p = 1`), the source's proof produces a lattice point
`z = a + b ω` (`ω = (1+√-d)/2`) with `|z|² = p` and `Re z, Im z > 0`, by taking a
generator of the ideal `(p, ω - r)` (principal since the class number is one).

This file proves the **algebraic core** of that step in the explicit order
`R d = ℤ[ω] ⊂ ℂ`:

* `exists_congruence_root` : split `p` ⟹ `∃ r : ℤ, p ∣ r² - r + m`, `m = (d+1)/4`
  (Legendre symbol at odd `p`, the project's `p = 2` Kronecker convention at `2`).
* `norm_eq_prime_of_span` : if the ideal `(p, ω - r)` is principal (with generator
  `α`), then `N α = p`.  The proof only uses multiplicativity of the norm, its
  integrality and uniqueness of the coordinates `(1, ω)`; no index theory.
* `exists_first_quadrant` : from an element of norm `p` one gets `a b : ℤ` with
  `b > 0`, `2a+b > 0` and `a² + ab + m b² = p` (conjugation and sign).
* `quad_gt_fourth` : such a point has `p > r₀² = d/4`.
* `kroneckerPrime_two_ne_one` : hence `2` is **not** split for `d ≥ 163` once the
  order is a principal ideal ring, which removes the `p = 2` case by arithmetic
  rather than by convention.
* `splitSum_le_of_four_mul_lt` (`_of_rep`, `_of_hasClassNumberOne`): Lemma 8.5 is
  proved in the regime `N < r₀²` (`4N < d`), where the split sum is empty.
* `split_mem_quarterDisc` : a split prime `p ≤ N` gives a lattice point of the
  quarter-disc `Q`.

SELF-CONTAINEDNESS.  The module imports only `LandauSiegel.Theorem5_2`; it develops the API of
the order `ℤ[ω] ⊆ ℂ` (`om`, `mZ`, `R`, `mk`, `N`, ...) and restates `splitSum`,
`HasClassNumberOne` and `not_even_neg_natCast` from `LandauSiegel.Theorem8_2` /
`...Theorem8_2.Basic` with the same definitions.

REMAINING CLASSICAL INPUT for this direction: the identification
`R d ≃+* 𝓞 K` for a number field `K` with `finrank ℚ K = 2`,
`NumberField.discr K = -d` (classical: `O(ℚ(√-d)) = ℤ[(1+√-d)/2]`).  Everything
else in direction (A) is proved here; see `split_norm_first_quadrant_of_classNumber`
and `split_prime_first_quadrant_point_of_hasClassNumberOne`.

BUILD: `export LEAN_PATH=<repo>:$LEAN_PATH; lean -o SplitPrimeAlgebra.olean SplitPrimeAlgebra.lean`.
No `sorry`, no custom axiom, no `native_decide`.
-/
module

public import LandauSiegel.Theorem5_2

@[expose] public section


namespace LandauSiegel
namespace Theorem8_2
namespace SplitPrime

/-! ### The order `ℤ[ω]`

`splitSum`, `HasClassNumberOne` and `not_even_neg_natCast` below have the same definitions as
in `LandauSiegel.Theorem8_2` (and `...Theorem8_2.Basic`); they are restated here so that this
module only depends on `LandauSiegel.Theorem5_2`. -/

/-- The split-prime partial sum `∑_{p ≤ N, (D/p) = 1} log p / p`. -/
noncomputable def splitSum (D : ℤ) (N : ℕ) : ℝ :=
  primeSum (fun p => if kroneckerPrime D p = 1 then Real.log p / p else 0) N

/-- `ℚ(√-d)` has class number one, phrased via Mathlib's ideal class group. -/
def HasClassNumberOne (d : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K),
    Module.finrank ℚ K = 2 ∧ NumberField.discr K = -(d : ℤ) ∧
      NumberField.classNumber K = 1

/-- `-d` is odd when `d` is odd. -/
lemma not_even_neg_natCast {d : ℕ} (hdodd : Odd d) : ¬ Even (-(d : ℤ)) := by
  rintro ⟨k, hk⟩
  obtain ⟨m, hm⟩ := hdodd
  have hm' : (d : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
  omega

open Theorem5_2

noncomputable def om (d : ℕ) : ℂ := (1/2 : ℝ) + ((Real.sqrt (d:ℝ))/2 : ℝ) * Complex.I

def mZ (d : ℕ) : ℤ := ((d:ℤ) + 1) / 4

lemma mZ_spec {d : ℕ} (hd : d % 4 = 3) : 4 * mZ d = (d:ℤ) + 1 := by
  unfold mZ; omega

lemma om_re (d : ℕ) : (om d).re = 1/2 := by simp [om]
lemma om_im (d : ℕ) : (om d).im = Real.sqrt (d:ℝ) / 2 := by simp [om]

lemma mZ_cast_real {d : ℕ} (hd : d % 4 = 3) : (4:ℝ) * (mZ d : ℝ) = (d:ℝ) + 1 := by
  have h : ((4:ℤ) * mZ d : ℤ) = ((d:ℤ)+1) := mZ_spec hd
  have h' : ((4:ℤ) * mZ d : ℝ) = ((d:ℤ)+1 : ℝ) := by exact_mod_cast h
  push_cast at h' ⊢
  linarith

lemma om_sq {d : ℕ} (hd : d % 4 = 3) : om d * om d = om d - (mZ d : ℂ) := by
  have h4 : (4:ℝ) * (mZ d : ℝ) = (d:ℝ) + 1 := mZ_cast_real hd
  have hd0 : (0:ℝ) ≤ (d:ℝ) := by positivity
  apply Complex.ext
  · rw [Complex.mul_re, om_re, om_im, Complex.sub_re, om_re]
    have hre : ((mZ d : ℂ)).re = (mZ d : ℝ) := by simp
    rw [hre]
    nlinarith [Real.mul_self_sqrt hd0]
  · rw [Complex.mul_im, om_re, om_im, Complex.sub_im, om_im]
    have him : ((mZ d : ℂ)).im = 0 := by simp
    rw [him]; ring

/-- The multiplication formula in coordinates. -/
lemma mul_form {d : ℕ} (hd : d % 4 = 3) (u v u' v' : ℤ) :
    ((u:ℂ) + (v:ℂ)*om d) * ((u':ℂ) + (v':ℂ)*om d) =
      (((u*u' - mZ d*v*v' : ℤ)):ℂ) + (((u*v'+v*u'+v*v' : ℤ)):ℂ) * om d := by
  have hsq := om_sq hd
  push_cast
  linear_combination (((v:ℂ)) * ((v':ℂ))) * hsq

/-- The coordinate model of `ℤ[ω]`. -/
noncomputable def coordSub {d : ℕ} (hd : d % 4 = 3) : Subalgebra ℤ ℂ where
  carrier := {z | ∃ u v : ℤ, z = (u:ℂ) + (v:ℂ) * om d}
  add_mem' := by
    rintro a b ⟨u,v,rfl⟩ ⟨u',v',rfl⟩
    exact ⟨u+u', v+v', by push_cast; ring⟩
  mul_mem' := by
    rintro a b ⟨u,v,rfl⟩ ⟨u',v',rfl⟩
    exact ⟨u*u' - mZ d*v*v', u*v'+v*u'+v*v', mul_form hd u v u' v'⟩
  zero_mem' := ⟨0, 0, by push_cast; ring⟩
  one_mem' := ⟨1, 0, by push_cast; ring⟩
  algebraMap_mem' := by
    intro r
    exact ⟨r, 0, by simp⟩

lemma om_mem_coordSub {d : ℕ} (hd : d % 4 = 3) : om d ∈ coordSub hd :=
  ⟨0, 1, by push_cast; ring⟩

lemma adjoin_le_coordSub {d : ℕ} (hd : d % 4 = 3) :
    Algebra.adjoin ℤ ({om d} : Set ℂ) ≤ coordSub hd :=
  Algebra.adjoin_le_iff.mpr (by rintro x rfl; exact om_mem_coordSub hd)

/-- The quadratic order `ℤ[ω]` as a subalgebra of `ℂ`. -/
noncomputable def R (d : ℕ) : Subalgebra ℤ ℂ := Algebra.adjoin ℤ ({om d} : Set ℂ)

/-- Every element of `R d` is of the form `u + v ω`. -/
theorem R_coord {d : ℕ} (hd : d % 4 = 3) (x : R d) :
    ∃ u v : ℤ, (x:ℂ) = (u:ℂ) + (v:ℂ) * om d :=
  adjoin_le_coordSub hd x.2

/-- The element `u + v ω` of `R d`. -/
noncomputable def mk (d : ℕ) (u v : ℤ) : R d :=
  ⟨(u:ℂ) + (v:ℂ) * om d,
    add_mem (Subalgebra.algebraMap_mem _ u)
      (mul_mem (Subalgebra.algebraMap_mem _ v) (Algebra.subset_adjoin rfl))⟩

@[simp] lemma mk_coe (d : ℕ) (u v : ℤ) : ((mk d u v : R d) : ℂ) = (u:ℂ) + (v:ℂ) * om d := rfl

lemma mk_add (d : ℕ) (u v u' v' : ℤ) :
    mk d u v + mk d u' v' = mk d (u+u') (v+v') := by
  apply Subtype.ext
  show ((u:ℂ) + (v:ℂ) * om d) + ((u':ℂ) + (v':ℂ) * om d)
      = ((u+u':ℤ):ℂ) + ((v+v':ℤ):ℂ) * om d
  push_cast; ring

lemma mk_mul {d : ℕ} (hd : d % 4 = 3) (u v u' v' : ℤ) :
    mk d u v * mk d u' v' = mk d (u*u' - mZ d*v*v') (u*v'+v*u'+v*v') := by
  apply Subtype.ext
  show ((u:ℂ) + (v:ℂ) * om d) * ((u':ℂ) + (v':ℂ) * om d)
      = ((u*u' - mZ d*v*v':ℤ):ℂ) + ((u*v'+v*u'+v*v':ℤ):ℂ) * om d
  exact mul_form hd u v u' v'

lemma mk_one (d : ℕ) : mk d 1 0 = 1 := by
  apply Subtype.ext; simp [mk_coe]

lemma mk_zero (d : ℕ) : mk d 0 0 = 0 := by
  apply Subtype.ext; simp [mk_coe]


variable {d : ℕ}

lemma mk_neg (d : ℕ) (u v : ℤ) : - mk d u v = mk d (-u) (-v) := by
  apply Subtype.ext
  show -((u:ℂ) + (v:ℂ) * om d) = ((-u:ℤ):ℂ) + ((-v:ℤ):ℂ) * om d
  push_cast; ring


lemma mk_intCast (d : ℕ) (n : ℤ) : mk d n 0 = (n : R d) := by
  apply Subtype.ext
  show ((n:ℂ) + ((0:ℤ):ℂ) * om d) = ((n : R d) : ℂ)
  simp

lemma mk_natCast (d p : ℕ) : mk d p 0 = (p : R d) := by
  apply Subtype.ext
  show ((p:ℂ) + ((0:ℤ):ℂ) * om d) = ((p : R d) : ℂ)
  simp

/-- The norm `N(z) = z \bar z = |z|²`. -/
noncomputable def N (d : ℕ) (x : R d) : ℝ := Complex.normSq (x : ℂ)

lemma N_mul (d : ℕ) (x y : R d) : N d (x * y) = N d x * N d y := by
  show Complex.normSq ((x * y : R d) : ℂ) = Complex.normSq (x:ℂ) * Complex.normSq (y:ℂ)
  rw [← Complex.normSq.map_mul]
  rfl

lemma N_one (d : ℕ) : N d 1 = 1 := by
  show Complex.normSq ((1 : R d) : ℂ) = 1
  simp

lemma N_nonneg (d : ℕ) (x : R d) : 0 ≤ N d x := Complex.normSq_nonneg _

lemma N_eq_zero (d : ℕ) (x : R d) : N d x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hz : ((x:ℂ)) = 0 := by
      by_contra hx
      have := Complex.normSq_pos.mpr hx
      exact absurd h (ne_of_gt this)
    exact Subtype.ext hz
  · rintro rfl; exact Complex.normSq_zero

lemma N_mk {d : ℕ} (hd : d % 4 = 3) (u v : ℤ) :
    N d (mk d u v) = ((u*u + u*v + mZ d*v*v : ℤ) : ℝ) := by
  have h4 : (4:ℝ) * (mZ d : ℝ) = (d:ℝ) + 1 := mZ_cast_real hd
  have hd0 : (0:ℝ) ≤ (d:ℝ) := by positivity
  have hsq : Real.sqrt (d:ℝ) * Real.sqrt (d:ℝ) = (d:ℝ) := Real.mul_self_sqrt hd0
  show Complex.normSq (((u:ℂ) + (v:ℂ) * om d)) = _
  rw [Complex.normSq_apply]
  have hre : ((u:ℂ) + (v:ℂ) * om d).re = (u:ℝ) + (v:ℝ) * (1/2) := by
    rw [Complex.add_re, Complex.mul_re, om_re]
    have h1 : ((u:ℂ)).re = (u:ℝ) := by simp
    have h2 : ((u:ℂ)).im = 0 := by simp
    have h3 : ((v:ℂ)).re = (v:ℝ) := by simp
    have h4' : ((v:ℂ)).im = 0 := by simp
    simp only [h1, h3, h4']; ring
  have him : ((u:ℂ) + (v:ℂ) * om d).im = (v:ℝ) * (Real.sqrt (d:ℝ) / 2) := by
    rw [Complex.add_im, Complex.mul_im, om_im]
    have h1 : ((u:ℂ)).re = (u:ℝ) := by simp
    have h2 : ((u:ℂ)).im = 0 := by simp
    have h3 : ((v:ℂ)).re = (v:ℝ) := by simp
    have h4' : ((v:ℂ)).im = 0 := by simp
    simp only [h2, h3, h4']; ring
  rw [hre, him]
  push_cast
  linear_combination ((v:ℝ)^2/4) * hsq - ((v:ℝ)^2/4) * h4


variable {d : ℕ}

lemma N_natCast (d p : ℕ) : N d (p : R d) = (p:ℝ)^2 := by
  show Complex.normSq ((p : R d) : ℂ) = (p:ℝ)^2
  have h : ((p : R d) : ℂ) = ((p:ℝ):ℂ) := by push_cast; simp
  rw [h, Complex.normSq_ofReal]
  ring

/-- Every element of the order has integral norm. -/
lemma N_int {d : ℕ} (hd : d % 4 = 3) (x : R d) : ∃ n : ℤ, N d x = (n:ℝ) := by
  obtain ⟨u, v, huv⟩ := R_coord hd x
  refine ⟨u*u + u*v + mZ d*v*v, ?_⟩
  rw [show N d x = N d (mk d u v) from by
    rw [N, N, show ((mk d u v : R d) : ℂ) = (x:ℂ) from by rw [mk_coe, ← huv]]]
  exact N_mk hd u v

/-- A unit of `R d` has norm `1`. -/
lemma N_eq_one_of_mul_eq_one {d : ℕ} (hd : d % 4 = 3) {x y : R d} (h : x * y = 1) :
    N d x = 1 := by
  obtain ⟨nx, hx⟩ := N_int hd x
  obtain ⟨ny, hy⟩ := N_int hd y
  have hprod : N d x * N d y = 1 := by rw [← N_mul, h, N_one]
  rw [hx, hy] at hprod
  have hZ : nx * ny = 1 := by exact_mod_cast hprod
  have hnx0 : (0:ℤ) ≤ nx := by
    have h0 := N_nonneg d x
    rw [hx] at h0
    exact_mod_cast h0
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hZ with h1 | h1
  · rw [hx, h1]; norm_num
  · omega


variable {d : ℕ}

/-- `t = 2ω - 1 = √-d` as an element of the order. -/
noncomputable def tR (d : ℕ) : R d := mk d (-1) 2

lemma tR_sq {d : ℕ} (hd : d % 4 = 3) : tR d * tR d = -((d : R d)) := by
  have h1 : ((-1) * (-1) - mZ d * 2 * 2 : ℤ) = -((d:ℤ)) := by
    have := mZ_spec hd; omega
  have h2 : ((-1) * 2 + 2 * (-1) + 2 * 2 : ℤ) = 0 := by norm_num
  rw [tR, mk_mul hd, h1, h2, mk_intCast]
  push_cast
  ring

/-- Principality of ideals transfers across a ring isomorphism. -/
theorem isPrincipalIdealRing_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (hS : IsPrincipalIdealRing S) : IsPrincipalIdealRing R := by
  refine ⟨fun I => ?_⟩
  obtain ⟨a, ha⟩ := hS.principal (Ideal.map (e : R →+* S) I)
  refine ⟨e.symm a, ?_⟩
  have h1 : Ideal.map (e.symm : S →+* R) (Ideal.map (e : R →+* S) I) = I := by
    rw [Ideal.map_map]
    simp
  have h2 : Ideal.map (e.symm : S →+* R) (Ideal.span ({a} : Set S))
      = Ideal.span ({e.symm a} : Set R) := by
    rw [Ideal.map_span]
    simp
  rw [ha, h2] at h1
  exact h1.symm

set_option maxHeartbeats 1000000
/-! ## Coordinates in `R d` -/

lemma re_mk {d : ℕ} (u v : ℤ) : ((mk d u v : R d) : ℂ).re = (u : ℝ) + (v : ℝ) * (1 / 2) := by
  rw [mk_coe, Complex.add_re, Complex.mul_re, om_re]
  simp

lemma im_mk {d : ℕ} (u v : ℤ) : ((mk d u v : R d) : ℂ).im = (v : ℝ) * (Real.sqrt (d : ℝ) / 2) := by
  rw [mk_coe, Complex.add_im, Complex.mul_im, om_im]
  simp

/-- Coordinates in the basis `(1, ω)` are unique. -/
lemma mk_inj {d : ℕ} (hd : 0 < d) {u v u' v' : ℤ}
    (h : mk d u v = mk d u' v') : u = u' ∧ v = v' := by
  have hs : (0 : ℝ) < Real.sqrt (d : ℝ) / 2 := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    positivity
  have him : (v : ℝ) * (Real.sqrt (d : ℝ) / 2) = (v' : ℝ) * (Real.sqrt (d : ℝ) / 2) := by
    have h' := congrArg (fun z : R d => ((z : ℂ)).im) h
    simpa only [im_mk] using h'
  have hv : v = v' := by
    have h2 : (v : ℝ) = (v' : ℝ) := mul_right_cancel₀ (ne_of_gt hs) him
    exact_mod_cast h2
  have hre : (u : ℝ) + (v : ℝ) * (1 / 2) = (u' : ℝ) + (v' : ℝ) * (1 / 2) := by
    have h' := congrArg (fun z : R d => ((z : ℂ)).re) h
    simpa only [re_mk] using h'
  have hu : u = u' := by
    have h3 : (u : ℝ) = (u' : ℝ) := by rw [hv] at hre; linarith
    exact_mod_cast h3
  exact ⟨hu, hv⟩

/-- `mk d u v = mk d u' v'` as an iff, for `d > 0`. -/
lemma mk_eq_iff {d : ℕ} (hd : 0 < d) {u v u' v' : ℤ} :
    mk d u v = mk d u' v' ↔ u = u' ∧ v = v' := by
  constructor
  · exact mk_inj hd
  · rintro ⟨rfl, rfl⟩; rfl

/-- The multiplication rule in coordinates. -/
lemma mk_mul_apply {d : ℕ} (hd : d % 4 = 3) (u v u' v' : ℤ) :
    mk d u v * mk d u' v' = mk d (u * u' - mZ d * v * v') (u * v' + v * u' + v * v') :=
  mk_mul hd u v u' v'

/-- `x * conj(x) = N x`, where `conj (u + vω) = (u+v) - vω`. -/
lemma mul_conj_coord {d : ℕ} (hd : d % 4 = 3) (u v : ℤ) :
    mk d u v * mk d (u + v) (-v) = ((u * u + u * v + mZ d * v * v : ℤ) : R d) := by
  rw [mk_mul_apply hd]
  have h1 : u * (u + v) - mZ d * v * (-v) = (u * u + u * v + mZ d * v * v : ℤ) := by ring
  have h2 : u * (-v) + v * (u + v) + v * (-v) = (0 : ℤ) := by ring
  rw [h1, h2, mk_intCast]

/-- The real quadratic form of an element with coordinates `(u,v)`. -/
lemma form_eq {d : ℕ} (hmod : d % 4 = 3) (u v : ℤ) :
    ((u : ℝ) + (v : ℝ) / 2) ^ 2 + (d : ℝ) * (v : ℝ) ^ 2 / 4
      = ((u * u + u * v + mZ d * v * v : ℤ) : ℝ) := by
  have h4 : (4 : ℝ) * (mZ d : ℝ) = (d : ℝ) + 1 := mZ_cast_real hmod
  push_cast
  nlinarith [h4]


/-! ## The two elementary ring computations -/

/-- `(p : R d) ≠ 0`. -/
lemma natCast_ne_zero {d : ℕ} {p : ℕ} (hp : p ≠ 0) : (p : R d) ≠ 0 := by
  intro h
  have h' : ((p : R d) : ℂ) = 0 := by rw [h]; simp
  have h2 : ((p : R d) : ℂ) = (p : ℂ) := by push_cast; simp
  rw [h2] at h'
  exact hp (Nat.cast_eq_zero.mp h')

/-- The integer quadratic form of an element with coordinates `(a,b)`, from its norm. -/
lemma int_form_of_N {d : ℕ} (hmod : d % 4 = 3) {x : R d} {a b : ℤ} (hx : x = mk d a b) {n : ℤ}
    (hN : N d x = (n : ℝ)) : (a * a + a * b + mZ d * b * b : ℤ) = n := by
  have h1 : SplitPrime.N d (mk d a b) = ((a * a + a * b + mZ d * b * b : ℤ) : ℝ) := N_mk hmod a b
  rw [← hx, hN] at h1
  exact_mod_cast h1.symm

/-- If the form of `(a,b)` is `1`, then `mk d a b` is a unit, with explicit inverse. -/
lemma mul_conj_eq_one {d : ℕ} (hmod : d % 4 = 3) {x : R d} {a b : ℤ} (hx : x = mk d a b)
    (h : (a * a + a * b + mZ d * b * b : ℤ) = 1) : x * mk d (a + b) (-b) = 1 := by
  rw [hx, mul_conj_coord hmod, h]
  simp

/-- The coordinate form of `x * (p : R d) + y * (ω - r)`. -/
lemma mul_pair {d : ℕ} (hd : d % 4 = 3) (u v f g : ℤ) (p : ℕ) (r : ℤ) :
    mk d u v * (p : R d) + mk d f g * mk d (-r) 1
      = mk d (u * (p : ℤ) - f * r - mZ d * g) (v * (p : ℤ) + f - g * r + g) := by
  rw [← mk_natCast (d := d) (p := p), mk_mul_apply hd, mk_mul_apply hd, mk_add]
  congr 1 <;> ring

/-- `p | r² - r + m` prevents `1` from lying in the ideal `(p, ω - r)`. -/
lemma not_one_mem_span {d : ℕ} (hmod : d % 4 = 3) (hdpos : 0 < d) {p : ℕ} (hp2 : 2 ≤ p)
    {r : ℤ} (hr : (p : ℤ) ∣ r ^ 2 - r + mZ d) :
    (1 : R d) ∉ Ideal.span ({(p : R d), mk d (-r) 1} : Set (R d)) := by
  intro h1
  obtain ⟨x, y, hxy⟩ := Ideal.mem_span_pair.mp h1
  obtain ⟨u, v, hx⟩ := R_coord hmod x
  obtain ⟨f, g, hy⟩ := R_coord hmod y
  have hx' : x = mk d u v := Subtype.ext hx
  have hy' : y = mk d f g := Subtype.ext hy
  rw [hx', hy'] at hxy
  have heq : mk d 1 0 = mk d (u * (p : ℤ) - f * r - mZ d * g)
      (v * (p : ℤ) + f - g * r + g) :=
    (mk_one d).trans (hxy.symm.trans (mul_pair hmod u v f g p r))
  obtain ⟨h1eq, h2eq⟩ := (mk_eq_iff hdpos).mp heq
  obtain ⟨s, hs⟩ := hr
  have hf : f = g * r - g - v * (p : ℤ) := by linarith [h2eq]
  have hcomb : (1 : ℤ) = (p : ℤ) * (u + v * r) - g * (r ^ 2 - r + mZ d) := by
    rw [hf] at h1eq
    linarith [h1eq]
  have hkey : (p : ℤ) * (u + v * r - g * s) = 1 := by
    rw [hs] at hcomb
    linarith [hcomb]
  have hdvd : (p : ℤ) ∣ 1 := ⟨u + v * r - g * s, hkey.symm⟩
  have hnat : p ∣ 1 := by
    have h := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa using h
  have hp1 : p = 1 := Nat.dvd_one.mp hnat
  omega

/-! ## The norm of a generator of `(p, ω - r)` is `p` -/

theorem norm_eq_prime_of_span {d : ℕ} (hmod : d % 4 = 3) (hdpos : 0 < d)
    {p : ℕ} (hp : p.Prime) {r : ℤ} (hr : (p : ℤ) ∣ r ^ 2 - r + mZ d)
    {α : R d}
    (hα : Ideal.span ({(p : R d), mk d (-r) 1} : Set (R d)) = Ideal.span ({α} : Set (R d))) :
    N d α = (p : ℝ) := by
  classical
  have hP : (p : R d) ∈ Ideal.span ({(p : R d), mk d (-r) 1} : Set (R d)) :=
    Ideal.subset_span (by simp)
  have hW : mk d (-r) 1 ∈ Ideal.span ({(p : R d), mk d (-r) 1} : Set (R d)) :=
    Ideal.subset_span (by simp)
  obtain ⟨β, hβ⟩ : α ∣ (p : R d) := by
    rw [hα] at hP
    exact Ideal.mem_span_singleton.mp hP
  obtain ⟨γ, hγ⟩ : α ∣ mk d (-r) 1 := by
    rw [hα] at hW
    exact Ideal.mem_span_singleton.mp hW
  obtain ⟨na, hna⟩ := N_int hmod α
  obtain ⟨nb, hnb⟩ := N_int hmod β
  have hna0 : 0 ≤ na := by
    have h := N_nonneg d α; rw [hna] at h; exact_mod_cast h
  have hmul : N d α * N d β = (p : ℝ) ^ 2 := by
    rw [← N_mul, ← hβ, N_natCast]
  rw [hna, hnb] at hmul
  have hmulZ : na * nb = (p : ℤ) ^ 2 := by
    have h : (na : ℝ) * (nb : ℝ) = ((p : ℤ) : ℝ) ^ 2 := by push_cast at hmul ⊢; exact hmul
    exact_mod_cast h
  have hdvd : na ∣ (p : ℤ) ^ 2 := ⟨nb, hmulZ.symm⟩
  have hdvdN : na.natAbs ∣ p ^ 2 := by
    have h := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa using h
  obtain ⟨k, hk2, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvdN
  have hna_eq : na = (p : ℤ) ^ k := by
    rw [(Int.natAbs_of_nonneg hna0).symm, hk, Nat.cast_pow]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with hk0 | hk1 | hk2'
  · -- `na = 1`: then `α` is a unit, so `1 ∈ (α)`, which is impossible
    have hna1 : na = 1 := by rw [hna_eq, hk0]; norm_num
    have hN1 : N d α = ((1 : ℤ) : ℝ) := by rw [hna, hna1]
    obtain ⟨a, b, hab⟩ := R_coord hmod α
    have hαmk : α = mk d a b := Subtype.ext hab
    have hform : (a * a + a * b + mZ d * b * b : ℤ) = 1 := int_form_of_N hmod hαmk hN1
    have hunit : α * mk d (a + b) (-b) = 1 := mul_conj_eq_one hmod hαmk hform
    have hmem1 : (1 : R d) ∈ Ideal.span ({(p : R d), mk d (-r) 1} : Set (R d)) := by
      rw [hα, ← hunit]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self α)
    exact absurd hmem1 (not_one_mem_span hmod hdpos hp.two_le hr)
  · -- `na = p`
    rw [hna, hna_eq, hk1]
    push_cast
    ring
  · -- `na = p²`: then `β` is a unit and `(α) = (p)`, so `ω - r ∈ (p)`, impossible
    have hna2 : na = (p : ℤ) ^ 2 := by rw [hna_eq, hk2']
    have hp0 : (p : ℤ) ≠ 0 := by
      have h := hp.ne_zero; exact_mod_cast h
    have hnb1 : nb = 1 := by
      have h2 : (p : ℤ) ^ 2 * nb = (p : ℤ) ^ 2 * 1 := by
        rw [mul_one, ← hna2]; exact hmulZ.trans hna2.symm
      exact mul_left_cancel₀ (pow_ne_zero 2 hp0) h2
    obtain ⟨c, e, hce⟩ := R_coord hmod β
    have hβmk : β = mk d c e := Subtype.ext hce
    have hNβ1 : N d β = ((1 : ℤ) : ℝ) := by rw [hnb, hnb1]
    have hform : (c * c + c * e + mZ d * e * e : ℤ) = 1 := int_form_of_N hmod hβmk hNβ1
    have hunit : β * mk d (c + e) (-e) = 1 := mul_conj_eq_one hmod hβmk hform
    have hαeq : (p : R d) * mk d (c + e) (-e) = α := by
      rw [hβ, mul_assoc, hunit, mul_one]
    obtain ⟨f', g', hfg⟩ := R_coord hmod γ
    have hγmk : γ = mk d f' g' := Subtype.ext hfg
    have hWeq : mk d (-r) 1 = (p : R d) * (mk d (c + e) (-e) * γ) := by
      rw [hγ, hαeq.symm, mul_assoc]
    rw [hγmk] at hWeq
    rw [mk_mul_apply hmod] at hWeq
    rw [← mk_natCast (d := d) (p := p)] at hWeq
    rw [mk_mul_apply hmod] at hWeq
    obtain ⟨-, hsecond⟩ := (mk_eq_iff hdpos).mp hWeq
    have hdvd : (p : ℤ) ∣ 1 := by
      refine ⟨(c + e) * g' + -e * f' + -e * g', ?_⟩
      have h := hsecond
      simpa only [zero_mul, add_zero] using h
    have hnat : p ∣ 1 := by
      have h := Int.natAbs_dvd_natAbs.mpr hdvd
      simpa using h
    have hp1 : p = 1 := Nat.dvd_one.mp hnat
    have hp2 : 2 ≤ p := hp.two_le
    exact absurd hp1 (by omega)

/-! ## From the Kronecker symbol to the congruence `p ∣ r² - r + m` -/

/-- At `p = 2`: the project's Kronecker convention says `(-d / 2) = 1` only when
`-d ≡ 1 (mod 8)`, i.e. `d ≡ 7 (mod 8)`, in which case `m = (d+1)/4` is even and
`r = 0` is the required root. -/
lemma exists_congruence_root_two {d : ℕ} (hmod : d % 4 = 3)
    (hk : kroneckerPrime (-(d : ℤ)) 2 = 1) :
    ∃ r : ℤ, (2 : ℤ) ∣ r ^ 2 - r + mZ d := by
  refine ⟨0, ?_⟩
  have hdodd : Odd d := by rw [Nat.odd_iff]; omega
  have hne : ¬ Even (-(d : ℤ)) := not_even_neg_natCast hdodd
  have h4 := mZ_spec hmod
  rw [kroneckerPrime, if_pos rfl, if_neg hne] at hk
  by_cases h8 : ((-(d : ℤ)) % 8 = 1 ∨ (-(d : ℤ)) % 8 = 7)
  · rcases h8 with h8 | h8
    · have hd8 : (d : ℤ) % 8 = 7 := by omega
      have h2 : (2 : ℤ) ∣ mZ d := by omega
      simpa using h2
    · have hd8 : (d : ℤ) % 4 = 1 := by omega
      have hd4 : (d : ℤ) % 4 = 3 := by omega
      omega
  · rw [if_neg h8] at hk
    exact absurd hk (by norm_num)

/-- At an odd prime: `(-d / p) = 1` gives a square root of `-d` mod `p`, whence a
root of `x² - x + m` mod `p`. -/
lemma exists_congruence_root_odd {d : ℕ} (hmod : d % 4 = 3) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hk : kroneckerPrime (-(d : ℤ)) p = 1) :
    ∃ r : ℤ, (p : ℤ) ∣ r ^ 2 - r + mZ d := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hleg : legendreSym p (-(d : ℤ)) = 1 := by
    rw [← Theorem5_2.Frob.kroneckerPrime_eq_legendreSym hp hp2]
    exact hk
  have hne : ((((-(d : ℤ)) : ℤ)) : ZMod p) ≠ 0 := by
    intro h0
    have hz : legendreSym p (-(d : ℤ)) = 0 :=
      (legendreSym.eq_zero_iff p (-(d : ℤ))).mpr h0
    rw [hleg] at hz
    exact one_ne_zero hz
  obtain ⟨s, hs⟩ := (legendreSym.eq_one_iff p hne).mp hleg
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have h2z : (((2 : ℤ)) : ZMod p) = 0 := by push_cast; exact h
    have hdvd : (p : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h2z
    have h1 : p ∣ 2 := by exact_mod_cast hdvd
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h1
    have hge : 2 ≤ p := hp.two_le
    exact hp2 (by omega)
  have h4ne : (4 : ZMod p) ≠ 0 := by
    intro h
    have h22 : (2 : ZMod p) * 2 = 0 := by rw [← h]; norm_num
    exact h2ne ((mul_eq_zero.mp h22).resolve_right h2ne)
  set r0 : ZMod p := (s + 1) / 2 with hr0
  have h2 : (2 : ZMod p) * r0 = s + 1 := by
    rw [hr0, mul_comm]
    exact div_mul_cancel₀ (s + 1) h2ne
  have h4m : (4 : ZMod p) * ((mZ d : ℤ) : ZMod p) = ((d : ℕ) : ZMod p) + 1 := by
    have h := mZ_spec hmod
    have h' : ((4 * mZ d : ℤ) : ZMod p) = (((d : ℤ) + 1 : ℤ) : ZMod p) := by rw [h]
    push_cast at h'
    exact h'
  have hzero : r0 ^ 2 - r0 + ((mZ d : ℤ) : ZMod p) = 0 := by
    have h4 : (4 : ZMod p) * (r0 ^ 2 - r0 + ((mZ d : ℤ) : ZMod p)) = 0 := by
      have hstep : (4 : ZMod p) * (r0 ^ 2 - r0 + ((mZ d : ℤ) : ZMod p))
          = s * s + ((d : ℕ) : ZMod p) := by
        rw [show (4 : ZMod p) * (r0 ^ 2 - r0 + ((mZ d : ℤ) : ZMod p))
            = ((2 : ZMod p) * r0) ^ 2 - 2 * ((2 : ZMod p) * r0)
              + 4 * ((mZ d : ℤ) : ZMod p) from by ring]
        rw [h2, h4m]
        ring
      rw [hstep]
      push_cast at hs
      rw [← hs]
      ring
    exact (mul_eq_zero.mp h4).resolve_left h4ne
  refine ⟨(r0.val : ℤ), ?_⟩
  have hrval : ((r0.val : ℕ) : ZMod p) = r0 := ZMod.natCast_zmod_val r0
  have hcast : ((((r0.val : ℤ) : ℤ) ^ 2 - ((r0.val : ℤ)) + mZ d : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [hrval, hzero]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcast

/-- **The congruence**: a split prime `p` is a root of `x² - x + m` modulo `p`,
i.e. the ideal `(p, ω - r)` is a proper ideal of index `p`. -/
theorem exists_congruence_root {d : ℕ} (hmod : d % 4 = 3) {p : ℕ} (hp : p.Prime)
    (hk : kroneckerPrime (-(d : ℤ)) p = 1) :
    ∃ r : ℤ, (p : ℤ) ∣ r ^ 2 - r + mZ d := by
  rcases eq_or_ne p 2 with hp2 | hp2
  · subst hp2; exact exists_congruence_root_two hmod hk
  · exact exists_congruence_root_odd hmod hp hp2 hk

/-! ## The quadratic form and the first-quadrant normalisation -/

/-- The quadratic form `Q(a,b) = a² + ab + m b²` of `a + bω`. -/
def quad (d : ℕ) (a b : ℤ) : ℤ := a * a + a * b + mZ d * b * b

lemma quad_eq_N {d : ℕ} (hmod : d % 4 = 3) (a b : ℤ) :
    SplitPrime.N d (mk d a b) = ((quad d a b : ℤ) : ℝ) := N_mk hmod a b

lemma quad_neg (d : ℕ) (a b : ℤ) : quad d (-a) (-b) = quad d a b := by
  simp only [quad]; ring

/-- Conjugation `a + bω ↦ (a+b) - bω` preserves the form. -/
lemma quad_conj (d : ℕ) (a b : ℤ) : quad d (a + b) (-b) = quad d a b := by
  simp only [quad]; ring

/-- `-(conj (a + bω)) = -(a+b) + bω` preserves the form. -/
lemma quad_conj_neg (d : ℕ) (a b : ℤ) : quad d (-(a + b)) b = quad d a b := by
  simp only [quad]; ring

/-- `4 Q(a,b) = (2a+b)² + d b²`. -/
lemma four_quad {d : ℕ} (hmod : d % 4 = 3) (a b : ℤ) :
    4 * quad d a b = (2 * a + b) ^ 2 + (d : ℤ) * b ^ 2 := by
  have h4 := mZ_spec hmod
  simp only [quad]
  linear_combination (b ^ 2) * h4

/-- Given a nonzero `b` and nonzero `2a+b`, an element with the same form and with
`b > 0`, `2a+b > 0` exists (sign reversal and conjugation). -/
lemma exists_pos_form (d : ℕ) {p : ℕ} {a b : ℤ} (hb : b ≠ 0) (hre : 2 * a + b ≠ 0)
    (hQ : quad d a b = (p : ℤ)) :
    ∃ a' b' : ℤ, 0 < b' ∧ 0 < 2 * a' + b' ∧ quad d a' b' = (p : ℤ) := by
  rcases lt_or_gt_of_ne hb with hbneg | hbpos
  · rcases lt_or_gt_of_ne hre with hreneg | hrepos
    · exact ⟨-a, -b, by omega, by omega, by rw [quad_neg, hQ]⟩
    · exact ⟨a + b, -b, by omega, by omega, by rw [quad_conj, hQ]⟩
  · rcases lt_or_gt_of_ne hre with hreneg | hrepos
    · exact ⟨-(a + b), b, by omega, by omega, by rw [quad_conj_neg, hQ]⟩
    · exact ⟨a, b, hbpos, hrepos, hQ⟩

/-- **First-quadrant normalisation**: an element of norm `p` with `p ≠ d` can be
chosen with `Im > 0` and `Re > 0`, i.e. `b > 0` and `2a + b > 0`. -/
theorem exists_first_quadrant {d : ℕ} (hmod : d % 4 = 3) (hd4 : 4 ≤ d)
    {p : ℕ} (hp : p.Prime) (hpd : p ≠ d) {a b : ℤ} (hQ : quad d a b = (p : ℤ)) :
    ∃ a' b' : ℤ, 0 < b' ∧ 0 < 2 * a' + b' ∧ quad d a' b' = (p : ℤ) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hb : b ≠ 0 := by
    intro hb0
    have ha2 : a * a = (p : ℤ) := by
      rw [hb0] at hQ
      simpa only [quad, mul_zero, add_zero] using hQ
    have hnat : a.natAbs * a.natAbs = p := by
      have h : (a * a).natAbs = p := by rw [ha2]; simp
      rwa [Int.natAbs_mul] at h
    have hdvd : a.natAbs ∣ p := ⟨a.natAbs, hnat.symm⟩
    rcases hp.eq_one_or_self_of_dvd a.natAbs hdvd with h1 | h1
    · rw [h1] at hnat; simp at hnat; omega
    · rw [h1] at hnat; nlinarith [hp.two_le]
  have hre : 2 * a + b ≠ 0 := by
    intro h0
    have h4 := mZ_spec hmod
    have hQ' : quad d a b = (a * a) * (d : ℤ) := by
      have hb' : b = -2 * a := by omega
      rw [hb']
      simp only [quad]
      linear_combination (a * a) * h4
    have hp_eq : (a * a) * (d : ℤ) = (p : ℤ) := by rw [← hQ', hQ]
    have hdvdZ : (d : ℤ) ∣ (p : ℤ) := ⟨a * a, by rw [← hp_eq]; ring⟩
    have hdvd : d ∣ p := by exact_mod_cast hdvdZ
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h1
    · omega
    · exact hpd h1.symm
  exact exists_pos_form d hb hre hQ

/-- **The norm bound**: a first-quadrant representative of a split prime `p` has
`p > r₀² = d/4`. -/
theorem quad_gt_fourth {d : ℕ} (hmod : d % 4 = 3) (hd4 : 4 ≤ d) {p : ℕ} {a b : ℤ}
    (hb : 0 < b) (hs : 0 < 2 * a + b) (hQ : quad d a b = (p : ℤ)) :
    (d : ℝ) < 4 * (p : ℝ) := by
  have h4 := four_quad hmod a b
  rw [hQ] at h4
  have hb1 : (1 : ℤ) ≤ b := by omega
  have hs1 : (1 : ℤ) ≤ 2 * a + b := by omega
  have hd1 : (1 : ℤ) ≤ (d : ℤ) := by
    have : (1 : ℕ) ≤ d := by omega
    exact_mod_cast this
  have hb2 : (1 : ℤ) ≤ b ^ 2 := by nlinarith
  have h1 : (1 : ℤ) ≤ (2 * a + b) ^ 2 := by
    nlinarith [sq_nonneg (2 * a + b), sq_nonneg (2 * a + b - 1)]
  have h2 : (d : ℤ) ≤ (d : ℤ) * b ^ 2 := by
    have hd0 : (0 : ℤ) ≤ (d : ℤ) := by omega
    have := mul_le_mul_of_nonneg_left hb2 hd0
    simpa using this
  have hstrict : (d : ℤ) < 4 * (p : ℤ) := by nlinarith [h4]
  exact_mod_cast hstrict

/-! ## The packaged split-prime input -/

/-- The split symbol at the bad prime is `0`: `p = d` is never split. -/
lemma kroneckerPrime_self {d : ℕ} (hd4 : 4 ≤ d) (hmod : d % 4 = 3) :
    kroneckerPrime (-(d : ℤ)) d = 0 := by
  have hd2 : d ≠ 2 := by omega
  rw [kroneckerPrime, if_neg hd2, jacobiSym.eq_zero_iff]
  constructor
  · omega
  · intro h1
    have hgd : ((-(d : ℤ)).gcd d) = d := by
      simp [Int.gcd]
    rw [hgd] at h1
    omega

/-- **Split prime ⟹ first-quadrant lattice point**, from principality of the
single ideal `(p, ω - r)`. -/
theorem split_norm_first_quadrant {d : ℕ} (hmod : d % 4 = 3) (hd4 : 4 ≤ d)
    {p : ℕ} (hp : p.Prime) (hpd : p ≠ d) (hk : kroneckerPrime (-(d : ℤ)) p = 1)
    (hprinc : ∀ r : ℤ, (p : ℤ) ∣ r ^ 2 - r + mZ d →
      ∃ α : R d, Ideal.span ({(p : R d), mk d (-r) 1} : Set (R d)) = Ideal.span ({α})) :
    ∃ a b : ℤ, 0 < b ∧ 0 < 2 * a + b ∧ quad d a b = (p : ℤ) := by
  obtain ⟨r, hr⟩ := exists_congruence_root hmod hp hk
  obtain ⟨α, hα⟩ := hprinc r hr
  have hdpos : 0 < d := by omega
  have hN := norm_eq_prime_of_span hmod hdpos hp hr hα
  have hN' : N d α = ((p : ℤ) : ℝ) := by push_cast; exact hN
  obtain ⟨a, b, hab⟩ := R_coord hmod α
  have hαmk : α = mk d a b := Subtype.ext hab
  have hQ : quad d a b = (p : ℤ) := by
    have h := int_form_of_N hmod hαmk hN'
    simpa only [quad] using h
  exact exists_first_quadrant hmod hd4 hp hpd hQ

/-- **Split prime ⟹ first-quadrant lattice point** for a principal ideal ring `R d`. -/
theorem split_norm_first_quadrant_of_pid {d : ℕ} (hmod : d % 4 = 3) (hd4 : 4 ≤ d)
    (hpid : IsPrincipalIdealRing (R d)) {p : ℕ} (hp : p.Prime)
    (hk : kroneckerPrime (-(d : ℤ)) p = 1) :
    ∃ a b : ℤ, 0 < b ∧ 0 < 2 * a + b ∧ quad d a b = (p : ℤ) := by
  have hpd : p ≠ d := by
    intro h
    subst h
    rw [kroneckerPrime_self hd4 hmod] at hk
    exact absurd hk (by norm_num)
  refine split_norm_first_quadrant hmod hd4 hp hpd hk (fun r _ => ?_)
  obtain ⟨α, hα⟩ := hpid.principal (Ideal.span ({(p : R d), mk d (-r) 1} : Set (R d)))
  exact ⟨α, hα⟩

/-- A split prime exceeds `r₀² = d/4`. -/
theorem split_gt_fourth {d : ℕ} (hmod : d % 4 = 3) (hd4 : 4 ≤ d)
    (hpid : IsPrincipalIdealRing (R d)) {p : ℕ} (hp : p.Prime)
    (hk : kroneckerPrime (-(d : ℤ)) p = 1) : (d : ℝ) < 4 * (p : ℝ) := by
  obtain ⟨a, b, hb, hs, hQ⟩ := split_norm_first_quadrant_of_pid hmod hd4 hpid hp hk
  exact quad_gt_fourth hmod hd4 hb hs hQ

/-- **`2` is not split** once `d ≥ 163` and `R d` is a principal ideal ring.  This
removes the `p = 2` case of the project's Kronecker convention by arithmetic. -/
theorem kroneckerPrime_two_ne_one {d : ℕ} (hd163 : 163 ≤ d) (hmod : d % 4 = 3)
    (hpid : IsPrincipalIdealRing (R d)) : kroneckerPrime (-(d : ℤ)) 2 ≠ 1 := by
  intro hk
  have h4 := split_gt_fourth hmod (by omega) hpid (by norm_num : Nat.Prime 2) hk
  have h163 : (163 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd163
  norm_num at h4
  linarith

/-- **The interface consumed by the geometry**: for a split prime `p` there are
`a b : ℤ` with `b > 0`, `Re = a + b/2 > 0` and `|a + bω|² = p`, and `p > d/4`. -/
theorem split_prime_first_quadrant_point {d : ℕ} (hmod : d % 4 = 3) (hd4 : 4 ≤ d)
    (hpid : IsPrincipalIdealRing (R d)) {p : ℕ} (hp : p.Prime)
    (hk : kroneckerPrime (-(d : ℤ)) p = 1) :
    ∃ a b : ℤ, 0 < b ∧ 0 < (a : ℝ) + (b : ℝ) / 2 ∧
      ((a : ℝ) + (b : ℝ) / 2) ^ 2 + (d : ℝ) * (b : ℝ) ^ 2 / 4 = (p : ℝ) ∧
      (d : ℝ) < 4 * (p : ℝ) := by
  obtain ⟨a, b, hb, hs, hQ⟩ := split_norm_first_quadrant_of_pid hmod hd4 hpid hp hk
  have hQ' : ((a : ℝ) + (b : ℝ) / 2) ^ 2 + (d : ℝ) * (b : ℝ) ^ 2 / 4 = (p : ℝ) := by
    rw [form_eq hmod a b]
    simp only [quad] at hQ
    rw [hQ]
    push_cast
    ring
  refine ⟨a, b, hb, ?_, hQ', quad_gt_fourth hmod hd4 hb hs hQ⟩
  have hs' : (0 : ℝ) < ((2 * a + b : ℤ) : ℝ) := by exact_mod_cast hs
  push_cast at hs'
  linarith

/-- Split prime ⟹ first-quadrant lattice point, from `classNumber K = 1` and an
identification `R d ≃+* 𝓞 K` (the only classical input not proved here). -/
theorem split_norm_first_quadrant_of_classNumber {d : ℕ} (hmod : d % 4 = 3) (hd4 : 4 ≤ d)
    {K : Type*} [Field K] [NumberField K] (hK : NumberField.classNumber K = 1)
    (e : R d ≃+* NumberField.RingOfIntegers K) {p : ℕ} (hp : p.Prime)
    (hk : kroneckerPrime (-(d : ℤ)) p = 1) :
    ∃ a b : ℤ, 0 < b ∧ 0 < 2 * a + b ∧ quad d a b = (p : ℤ) :=
  split_norm_first_quadrant_of_pid hmod hd4
    (isPrincipalIdealRing_of_ringEquiv e ((NumberField.classNumber_eq_one_iff).mp hK)) hp hk


/-! ## The small-`N` regime: `splitSum` vanishes for `4N < d`

Any split prime satisfies `d < 4p`, so no prime below `r₀² = d/4` is split.  In
particular the `p = 2` term never occurs (`kroneckerPrime_two_ne_one`), and the
`N < r₀²` case of Lemma 8.5 is the empty sum.
-/

/-- For `4N < d` the split sum is empty. -/
theorem splitSum_eq_zero_of_four_mul_lt {d : ℕ} (hd163 : 163 ≤ d) (hmod : d % 4 = 3)
    (hpid : IsPrincipalIdealRing (R d)) {N : ℕ} (hN : 4 * N < d) :
    splitSum (-(d : ℤ)) N = 0 := by
  rw [splitSum, primeSum, Finset.sum_eq_zero]
  intro p hp
  obtain ⟨hpN, hpp⟩ := Finset.mem_filter.mp hp
  rw [Finset.mem_range] at hpN
  by_cases hk : kroneckerPrime (-(d : ℤ)) p = 1
  · exfalso
    have h4 := split_gt_fourth hmod (by omega) hpid hpp hk
    have hpN' : (p : ℝ) ≤ (N : ℝ) := by
      have : p ≤ N := by omega
      exact_mod_cast this
    have hdR : (d : ℝ) > 4 * (N : ℝ) := by
      have : (4 * N : ℕ) < d := hN
      exact_mod_cast this
    nlinarith [h4]
  · simp [hk]

/-- **Lemma 8.5 in the regime `4N < d`** (i.e. `N < r₀²`), modulo principality of
`R d`: both sides are trivial, the left one because the sum is empty. -/
theorem splitSum_le_of_four_mul_lt {d N : ℕ} (hd163 : 163 ≤ d) (hmod : d % 4 = 3)
    (hpid : IsPrincipalIdealRing (R d)) (hN : 4 * N < d) :
    splitSum (-(d : ℤ)) N ≤ Real.pi * (Real.log (N : ℝ)) ^ 2 / (4 * Real.sqrt d) := by
  rw [splitSum_eq_zero_of_four_mul_lt hd163 hmod hpid hN]
  have h0 : (0 : ℝ) ≤ Real.pi * (Real.log (N : ℝ)) ^ 2 / (4 * Real.sqrt d) := by
    have := Real.pi_pos
    have : (0 : ℝ) ≤ Real.sqrt d := Real.sqrt_nonneg d
    positivity
  linarith


/-! ## Versions taking the split-prime representation as the single named input -/

/-- The minimal named input: every split prime is the norm of a first-quadrant
element of `ℤ[ω]`.  This is the input that the lattice/geometry
development uses. -/
def SplitRep (d : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → kroneckerPrime (-(d : ℤ)) p = 1 →
    ∃ a b : ℤ, 0 < b ∧ 0 < 2 * a + b ∧ quad d a b = (p : ℤ)

/-- A principal ideal ring satisfies the split-prime representation. -/
theorem splitRep_of_pid {d : ℕ} (hmod : d % 4 = 3) (hd4 : 4 ≤ d)
    (hpid : IsPrincipalIdealRing (R d)) : SplitRep d :=
  fun p hp hk => split_norm_first_quadrant_of_pid hmod hd4 hpid hp hk

/-- Split primes exceed `d/4`, from the representation alone. -/
theorem split_gt_fourth_of_rep {d : ℕ} (hmod : d % 4 = 3) (hd4 : 4 ≤ d)
    (hrep : SplitRep d) {p : ℕ} (hp : p.Prime)
    (hk : kroneckerPrime (-(d : ℤ)) p = 1) : (d : ℝ) < 4 * (p : ℝ) := by
  obtain ⟨a, b, hb, hs, hQ⟩ := hrep p hp hk
  exact quad_gt_fourth hmod hd4 hb hs hQ

/-- `2` is not split, from the representation alone. -/
theorem kroneckerPrime_two_ne_one_of_rep {d : ℕ} (hd163 : 163 ≤ d) (hmod : d % 4 = 3)
    (hrep : SplitRep d) : kroneckerPrime (-(d : ℤ)) 2 ≠ 1 := by
  intro hk
  have h4 := split_gt_fourth_of_rep hmod (by omega) hrep (by norm_num : Nat.Prime 2) hk
  have h163 : (163 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd163
  norm_num at h4
  linarith

/-- The empty split sum below `r₀² = d/4`, from the representation alone. -/
theorem splitSum_eq_zero_of_four_mul_lt_of_rep {d : ℕ} (hd163 : 163 ≤ d)
    (hmod : d % 4 = 3) (hrep : SplitRep d) {N : ℕ} (hN : 4 * N < d) :
    splitSum (-(d : ℤ)) N = 0 := by
  rw [splitSum, primeSum, Finset.sum_eq_zero]
  intro p hp
  obtain ⟨hpN, hpp⟩ := Finset.mem_filter.mp hp
  rw [Finset.mem_range] at hpN
  by_cases hk : kroneckerPrime (-(d : ℤ)) p = 1
  · exfalso
    have h4 := split_gt_fourth_of_rep hmod (by omega) hrep hpp hk
    have hpN' : (p : ℝ) ≤ (N : ℝ) := by
      have : p ≤ N := by omega
      exact_mod_cast this
    have hdR : (d : ℝ) > 4 * (N : ℝ) := by
      have : (4 * N : ℕ) < d := hN
      exact_mod_cast this
    nlinarith [h4]
  · simp [hk]

/-- **Lemma 8.5 for `N < r₀²`**, modulo only the split-prime representation. -/
theorem splitSum_le_of_four_mul_lt_of_rep {d N : ℕ} (hd163 : 163 ≤ d) (hmod : d % 4 = 3)
    (hrep : SplitRep d) (hN : 4 * N < d) :
    splitSum (-(d : ℤ)) N ≤ Real.pi * (Real.log (N : ℝ)) ^ 2 / (4 * Real.sqrt d) := by
  rw [splitSum_eq_zero_of_four_mul_lt_of_rep hd163 hmod hrep hN]
  have h0 : (0 : ℝ) ≤ Real.pi * (Real.log (N : ℝ)) ^ 2 / (4 * Real.sqrt d) := by
    have := Real.pi_pos
    have : (0 : ℝ) ≤ Real.sqrt d := Real.sqrt_nonneg d
    positivity
  linarith

/-- **Lemma 8.5 for `N < r₀²`** from `HasClassNumberOne` plus the (classical,
isolated) identification `R d ≃+* 𝓞 K`. -/
theorem splitSum_le_of_four_mul_lt_of_hasClassNumberOne {d N : ℕ} (hd163 : 163 ≤ d)
    (hmod : d % 4 = 3) (hc : HasClassNumberOne d)
    (hbr : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
      NumberField.discr K = -(d : ℤ) → Nonempty (R d ≃+* NumberField.RingOfIntegers K))
    (hN : 4 * N < d) :
    splitSum (-(d : ℤ)) N ≤ Real.pi * (Real.log (N : ℝ)) ^ 2 / (4 * Real.sqrt d) := by
  obtain ⟨K, hF, hNF, hfin, hdisc, hcl⟩ := hc
  letI : Field K := hF
  letI : NumberField K := hNF
  obtain ⟨e⟩ := hbr K hfin hdisc
  exact splitSum_le_of_four_mul_lt hd163 hmod
    (isPrincipalIdealRing_of_ringEquiv e ((NumberField.classNumber_eq_one_iff).mp hcl)) hN


/-! ## Placement in the quarter-disc `Q` -/

/-- **A split prime `p ≤ N` gives a lattice point of the quarter-disc**
`Q = {Re > 0, Im > 0, |z| ≤ √N}` in `𝓞_K = ℤ[ω]` with `|z|² = p`. -/
theorem split_mem_quarterDisc {d N : ℕ} (hmod : d % 4 = 3) (hd4 : 4 ≤ d)
    (hrep : SplitRep d) {p : ℕ} (hp : p.Prime) (hk : kroneckerPrime (-(d : ℤ)) p = 1)
    (hpN : p ≤ N) :
    ∃ z : R d, 0 < ((z : ℂ)).re ∧ 0 < ((z : ℂ)).im ∧
      Complex.normSq ((z : ℂ)) = (p : ℝ) ∧ Complex.normSq ((z : ℂ)) ≤ (N : ℝ) := by
  obtain ⟨a, b, hb, hs, hQ⟩ := hrep p hp hk
  have hd0 : (0 : ℝ) < (d : ℝ) := by
    have : (0 : ℕ) < d := by omega
    exact_mod_cast this
  have h2 : SplitPrime.N d (mk d a b) = (p : ℝ) := by
    rw [quad_eq_N hmod a b, hQ]
    push_cast
    ring
  refine ⟨mk d a b, ?_, ?_, h2, ?_⟩
  · rw [re_mk]
    have h3 : (0 : ℝ) < ((2 * a + b : ℤ) : ℝ) := by exact_mod_cast hs
    push_cast at h3
    linarith
  · rw [im_mk]
    have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have h3 : (0 : ℝ) < Real.sqrt (d : ℝ) / 2 := by positivity
    positivity
  · rw [show Complex.normSq ((mk d a b : R d) : ℂ) = SplitPrime.N d (mk d a b) from rfl, h2]
    exact_mod_cast hpN


/-- **The geometry interface from the paper's own hypotheses**: `163 ≤ d`,
`d % 4 = 3`, squarefree, class number one — plus the isolated classical input
`R d ≃+* 𝓞 K` — produce the first-quadrant lattice point of norm `p` for every
split prime `p`. -/
theorem split_prime_first_quadrant_point_of_hasClassNumberOne {d : ℕ} (hmod : d % 4 = 3)
    (hd4 : 4 ≤ d) (hc : HasClassNumberOne d)
    (hbr : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
      NumberField.discr K = -(d : ℤ) → Nonempty (R d ≃+* NumberField.RingOfIntegers K))
    {p : ℕ} (hp : p.Prime) (hk : kroneckerPrime (-(d : ℤ)) p = 1) :
    ∃ a b : ℤ, 0 < b ∧ 0 < (a : ℝ) + (b : ℝ) / 2 ∧
      ((a : ℝ) + (b : ℝ) / 2) ^ 2 + (d : ℝ) * (b : ℝ) ^ 2 / 4 = (p : ℝ) ∧
      (d : ℝ) < 4 * (p : ℝ) := by
  obtain ⟨K, hF, hNF, hfin, hdisc, hcl⟩ := hc
  letI : Field K := hF
  letI : NumberField K := hNF
  obtain ⟨e⟩ := hbr K hfin hdisc
  exact split_prime_first_quadrant_point hmod hd4
    (isPrincipalIdealRing_of_ringEquiv e ((NumberField.classNumber_eq_one_iff).mp hcl)) hp hk


/-! ## Geometry dictionary for the lattice points `a + bω`

The grid facts used by the rectangle bookkeeping: the imaginary part is an integer
multiple of `r₀ = √d/2`, and the real part is half an integer whose parity is that
of `b` (so `Re z ∈ ℤ` exactly when `b` is even; the source's "orange" points are
those with `b` odd). -/

lemma re_eq_half (d : ℕ) (a b : ℤ) : ((mk d a b : R d) : ℂ).re = ((2 * a + b : ℤ) : ℝ) / 2 := by
  rw [re_mk]; push_cast; ring

lemma im_eq_mul_r0 (d : ℕ) (a b : ℤ) :
    ((mk d a b : R d) : ℂ).im = (b : ℝ) * (Real.sqrt (d : ℝ) / 2) := im_mk a b

/-- `Im z ≥ r₀ = √d/2` for a lattice point with positive `b`. -/
lemma im_ge_r0 {d : ℕ} {a b : ℤ} (hb : 0 < b) :
    Real.sqrt (d : ℝ) / 2 ≤ ((mk d a b : R d) : ℂ).im := by
  rw [im_eq_mul_r0]
  have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have h0 : (0 : ℝ) ≤ Real.sqrt (d : ℝ) / 2 := by positivity
  nlinarith

/-- The real part lies in `ℤ` exactly at even `b`: `2a+b` has the parity of `b`. -/
lemma two_a_add_b_mod_two (a b : ℤ) : (2 * a + b) % 2 = b % 2 := by omega

/-- The norm of `a + bω` as a real number. -/
lemma normSq_eq_quad {d : ℕ} (hmod : d % 4 = 3) (a b : ℤ) :
    Complex.normSq ((mk d a b : R d) : ℂ) = ((quad d a b : ℤ) : ℝ) := quad_eq_N hmod a b


/-! ## The truncation is inert on lattice points

The truncated majorant `f` of the source differs from `f₀(z) = log|z|²/|z|²` only on
`|z| ≤ r₀`.  Every first-quadrant lattice point `z = a + bω` has `Im z = b r₀ ≥ r₀`,
hence `|z| ≥ r₀`: on `Q ∩ ℤ[ω]` the truncation never activates.  Consequently the
summand for a split prime `p = |z|²` is exactly `f₀(z) = log p / p`. -/

/-- `|z| ≥ r₀ = √d/2` for a lattice point with positive imaginary part. -/
theorem r0_le_norm {d : ℕ} {a b : ℤ} (hb : 0 < b) :
    Real.sqrt (d : ℝ) / 2 ≤ Real.sqrt (Complex.normSq ((mk d a b : R d) : ℂ)) := by
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have h0 : (0 : ℝ) ≤ Real.sqrt (d : ℝ) / 2 := by positivity
  rw [Real.le_sqrt h0 (Complex.normSq_nonneg _)]
  rw [div_pow, Real.sq_sqrt (by positivity), Complex.normSq_apply, im_mk]
  have hbs : Real.sqrt (d : ℝ) / 2 ≤ (b : ℝ) * (Real.sqrt (d : ℝ) / 2) := by nlinarith
  have him : (Real.sqrt (d : ℝ) / 2) ^ 2 ≤ ((b : ℝ) * (Real.sqrt (d : ℝ) / 2)) ^ 2 := by
    have hmm := mul_self_le_mul_self h0 hbs
    calc (Real.sqrt (d : ℝ) / 2) ^ 2
        = (Real.sqrt (d : ℝ) / 2) * (Real.sqrt (d : ℝ) / 2) := by ring
      _ ≤ ((b : ℝ) * (Real.sqrt (d : ℝ) / 2)) * ((b : ℝ) * (Real.sqrt (d : ℝ) / 2)) := hmm
      _ = ((b : ℝ) * (Real.sqrt (d : ℝ) / 2)) ^ 2 := by ring
  have hd : (Real.sqrt (d : ℝ) / 2) ^ 2 = (d : ℝ) / 2 ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
  nlinarith [him, hd, sq_nonneg ((mk d a b : R d) : ℂ).re]

/-- For a lattice point of norm `p` the summand `log p / p` is `f₀` evaluated there. -/
theorem log_div_eq_f0 {d : ℕ} (hmod : d % 4 = 3) {p : ℕ} (hp : 0 < p) {a b : ℤ}
    (hQ : quad d a b = (p : ℤ)) :
    Real.log (p : ℝ) / (p : ℝ)
      = Real.log (Complex.normSq ((mk d a b : R d) : ℂ)) / Complex.normSq ((mk d a b : R d) : ℂ) := by
  have h : Complex.normSq ((mk d a b : R d) : ℂ) = (p : ℝ) := by
    have h1 : Complex.normSq ((mk d a b : R d) : ℂ) = ((quad d a b : ℤ) : ℝ) := quad_eq_N hmod a b
    rw [hQ] at h1
    simpa using h1
  rw [h]


end SplitPrime
end Theorem8_2
end LandauSiegel
