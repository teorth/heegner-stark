/-
# The norm-form route to the odd case of Theorem 8.2

Setup: `K` is a number field of degree 2 with `discr K = -(d : ℤ)` and `𝓞 K` a PID.
For every `α : 𝓞 K` this file derives, purely from the discriminant of the order
`ℤ[α] ⊆ 𝓞 K`, an integer identity `4 * N α = t ^ 2 + d * m ^ 2`, where
`t = Algebra.trace ℤ (𝓞 K) α`.  No identification of `𝓞 K` with `ℤ[(1+√-d)/2]` is used.
-/
module

public import Mathlib

@[expose] public section

open NumberField Module

namespace LandauSiegel.RamifiedNorm

variable {K : Type*} [Field K] [NumberField K]

/-- For `2 × 2` matrices: `tr (A * A) = tr A ^ 2 - 2 det A`. -/
lemma trace_sq_mat2 {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    (A * A).trace = A.trace ^ 2 - 2 * A.det := by
  simp [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- `finrank ℤ (𝓞 K) = 2` when `finrank ℚ K = 2`. -/
lemma finrank_int_ringOfIntegers (h : finrank ℚ K = 2) : finrank ℤ (𝓞 K) = 2 := by
  rw [← IsFractionRing.finrank_eq ℤ ℚ (𝓞 K) K, h]

/-- A `ℤ`-basis of `𝓞 K` indexed by `Fin 2`. -/
noncomputable def intBasis (h : finrank ℚ K = 2) : Basis (Fin 2) ℤ (𝓞 K) :=
  (NumberField.RingOfIntegers.basis K).reindex
    (Fintype.equivFinOfCardEq (by
      rw [← Module.finrank_eq_card_chooseBasisIndex, finrank_int_ringOfIntegers h]))

/-- Trace of `1` in `𝓞 K`. -/
lemma trace_one (h : finrank ℚ K = 2) : Algebra.trace ℤ (𝓞 K) (1 : 𝓞 K) = 2 := by
  have h1 : (1 : 𝓞 K) = algebraMap ℤ (𝓞 K) 1 := by simp
  rw [h1, Algebra.trace_algebraMap, finrank_int_ringOfIntegers h]
  simp

/-- The trace of `α ^ 2` in terms of trace and norm of `α`, via Cayley–Hamilton. -/
lemma trace_sq (h : finrank ℚ K = 2) (α : 𝓞 K) :
    Algebra.trace ℤ (𝓞 K) (α * α) =
      (Algebra.trace ℤ (𝓞 K) α) ^ 2 - 2 * Algebra.norm ℤ α := by
  classical
  set b := intBasis h
  set A : Matrix (Fin 2) (Fin 2) ℤ := Algebra.leftMulMatrix b α with hA
  have hmul : Algebra.leftMulMatrix b (α * α) = A * A := by
    rw [hA]; exact map_mul _ _ _
  rw [Algebra.trace_eq_matrix_trace b (α * α), hmul, trace_sq_mat2,
    Algebra.trace_eq_matrix_trace b α, Algebra.norm_eq_matrix_det b α]

/-- **The discriminant computation.**  For any `α` in the ring of integers of a quadratic
number field with `discr K = -(d : ℤ)`, `4 * N α` is `t ^ 2 + d * m ^ 2` with
`t = Tr α` and `m` the index of the order `ℤ[1, α]` inside `𝓞 K`. -/
theorem exists_four_norm_eq {d : ℕ} (hrank : finrank ℚ K = 2)
    (hdisc : NumberField.discr K = -(d : ℤ)) (α : 𝓞 K) :
    ∃ t m : ℤ, 4 * Algebra.norm ℤ α = t ^ 2 + (d : ℤ) * m ^ 2 := by
  classical
  set b := intBasis hrank
  set t := Algebra.trace ℤ (𝓞 K) α with ht
  set n := Algebra.norm ℤ α with hn
  -- discriminant of the pair `(1, α)`
  have hpair : Algebra.discr ℤ ![1, α] = t ^ 2 - 4 * n := by
    rw [Algebra.discr_def, Matrix.det_fin_two]
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val',
      Matrix.cons_val_fin_one, one_mul, mul_one]
    rw [trace_one hrank, trace_sq hrank α, ← ht, ← hn]
    ring
  -- change of basis matrix
  set P : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of (fun i j => b.repr (![1, α] i) j) with hPdef
  have hPvec : ![1, α] = (P.map (algebraMap ℤ (𝓞 K))).mulVec ⇑b := by
    funext i
    rw [← b.sum_repr (![1, α] i)]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hPdef, Matrix.of_apply,
      Algebra.smul_def]
  have hdiscr : Algebra.discr ℤ ![1, α] = P.det ^ 2 * (-(d : ℤ)) := by
    rw [hPvec, Algebra.discr_of_matrix_mulVec, NumberField.discr_eq_discr K b, hdisc]
  refine ⟨t, P.det, ?_⟩
  rw [hpair] at hdiscr
  linear_combination -hdiscr

/-- **Rigidity.**  A prime `p < d` dividing `d` admits no integer solution of
`4 p = t ^ 2 + d m ^ 2`. -/
theorem no_rep_of_dvd {d p : ℕ} (hp : p.Prime) (hpd : p ∣ d) (hodd : Odd d) (hgt : 1 < d / p)
    {t m : ℤ} (h : 4 * (p : ℤ) = t ^ 2 + (d : ℤ) * m ^ 2) : False := by
  have hdvd : (p : ℤ) * ((d / p : ℕ) : ℤ) = (d : ℤ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hpd]
  have hp2 : p ≠ 2 := by
    intro h2
    have h2d : 2 ∣ d := h2 ▸ hpd
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2d)
  have hp3 : (3 : ℤ) ≤ (p : ℤ) := by
    have h2 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
    omega
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hprime : Prime (p : ℤ) := by
    rw [Int.prime_iff_natAbs_prime]; simpa using hp
  -- `p ∣ t`
  have hpt : (p : ℤ) ∣ t := by
    have hdvd2 : (p : ℤ) ∣ (d : ℤ) * m ^ 2 := by
      refine ⟨((d / p : ℕ) : ℤ) * m ^ 2, ?_⟩
      rw [← hdvd]; ring
    have ht2 : t ^ 2 = 4 * (p : ℤ) - (d : ℤ) * m ^ 2 := by linarith [h]
    have : (p : ℤ) ∣ t ^ 2 := by
      rw [ht2]
      exact dvd_sub (dvd_mul_left _ _) hdvd2
    exact hprime.dvd_of_dvd_pow this
  -- `p = 2` would follow from `m = 0`
  have h4_of : ∀ s : ℤ, t = (p : ℤ) * s →
      (4 : ℤ) = (p : ℤ) * s ^ 2 + ((d / p : ℕ) : ℤ) * m ^ 2 := by
    intro s hs
    have h' : 4 * (p : ℤ) = ((p : ℤ) * s) ^ 2 + (d : ℤ) * m ^ 2 := by rw [← hs]; exact h
    have h2 : (4 : ℤ) * (p : ℤ) = (p : ℤ) * ((p : ℤ) * s ^ 2 + ((d / p : ℕ) : ℤ) * m ^ 2) := by
      rw [h', ← hdvd]; ring
    rw [mul_comm (4 : ℤ)] at h2
    exact mul_left_cancel₀ hp0 h2
  obtain ⟨s, hs⟩ := hpt
  have h4 := h4_of s hs
  -- case `m = 0`: `p ∣ 4`, impossible
  have hm0 : m = 0 → False := by
    intro hm
    subst hm
    norm_num at h4
    have hpdv : p ∣ 4 := by
      have : (p : ℤ) ∣ 4 := ⟨s ^ 2, by linarith [h4]⟩
      exact_mod_cast this
    have h2 : p ∣ 2 := by
      apply hp.dvd_of_dvd_pow (n := 2)
      simpa using hpdv
    have := Nat.le_of_dvd (by norm_num) h2
    omega
  have hq2 : (2 : ℤ) ≤ ((d / p : ℕ) : ℤ) := by
    have : 2 ≤ d / p := by omega
    exact_mod_cast this
  have hkey : ((d / p : ℕ) : ℤ) = 4 → False := by
    intro hq
    have hq4 : d / p = 4 := by exact_mod_cast hq
    have hd4 : d = 4 * p := by rw [← Nat.mul_div_cancel' hpd, hq4]; ring
    exact (Nat.not_even_iff_odd.mpr hodd) ⟨2 * p, by rw [hd4]; ring⟩
  -- `m ≠ 0`: `p s² ≤ 2`, so `s = 0`, then `q m² = 4` forces `m² = 1` and `q = 4`
  have hmne : m ≠ 0 := by
    rintro rfl
    exact hm0 rfl
  have hm2pos : (1 : ℤ) ≤ m ^ 2 := by
    rcases lt_or_gt_of_ne hmne with h | h
    · nlinarith [h]
    · nlinarith [h]
  have hqmul : (2 : ℤ) * m ^ 2 ≤ ((d / p : ℕ) : ℤ) * m ^ 2 :=
    mul_le_mul_of_nonneg_right hq2 (sq_nonneg m)
  have h2m : (2 : ℤ) ≤ (2 : ℤ) * m ^ 2 := by linarith [hm2pos]
  have h2qm : (2 : ℤ) ≤ ((d / p : ℕ) : ℤ) * m ^ 2 := le_trans h2m hqmul
  have hle : (p : ℤ) * s ^ 2 ≤ 2 := by linarith [h4, h2qm]
  have hs2 : s ^ 2 = 0 := by
    rcases eq_or_ne s 0 with h | h
    · simp [h]
    · exfalso
      have h1 : (1 : ℤ) ≤ s ^ 2 := by
        rcases lt_or_gt_of_ne h with h' | h'
        · nlinarith [h']
        · nlinarith [h']
      nlinarith [hle, hp3, h1]
  have hs0 : s = 0 := by simpa using hs2
  have h4' : (4 : ℤ) = ((d / p : ℕ) : ℤ) * m ^ 2 := by rw [hs0] at h4; simpa using h4
  have hm2le : m ^ 2 ≤ 2 := by nlinarith [h4', hq2, hm2pos]
  have hm : m = -1 ∨ m = 1 := by
    have h1 : -2 < m := by nlinarith [sq_nonneg m]
    have h2 : m < 2 := by nlinarith [sq_nonneg m]
    omega
  rcases hm with rfl | rfl
  · have : ((d / p : ℕ) : ℤ) = 4 := by nlinarith [h4']
    exact hkey this
  · have : ((d / p : ℕ) : ℤ) = 4 := by nlinarith [h4']
    exact hkey this

/-- **Trace form is degenerate at `p ∣ discr K`.**  Some `x : 𝓞 K` has `p ∣ N x` but
`x ∉ (p)`.  Concretely `x` is a lift of a nonzero kernel vector of the trace form
reduced modulo `p`; then `Tr x` and `Tr (x * x)` are both divisible by `p`, and
`2 * N x = (Tr x) ^ 2 - Tr (x * x)`. -/
theorem exists_norm_dvd {d p : ℕ} (hp : p.Prime) (hpd : p ∣ d) (hp2 : p ≠ 2)
    (hrank : finrank ℚ K = 2) (hdisc : NumberField.discr K = -(d : ℤ)) :
    ∃ x : 𝓞 K, (p : ℤ) ∣ Algebra.norm ℤ x ∧ x ∉ Ideal.span {(p : 𝓞 K)} ∧
      ∀ y : 𝓞 K, (p : ℤ) ∣ Algebra.trace ℤ (𝓞 K) (x * y) := by
  classical
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2' : (2 : ℤ) < (p : ℤ) := by
    have h2 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
    exact_mod_cast h2
  have hprime : Prime (p : ℤ) := by
    rw [Int.prime_iff_natAbs_prime]; simpa using hp
  set b := intBasis hrank with hb
  set G : Matrix (Fin 2) (Fin 2) ℤ := Algebra.traceMatrix ℤ (fun i => b i) with hG
  have hGdet : G.det = -(d : ℤ) := by
    rw [hG, ← Algebra.discr_def ℤ (fun i => b i), NumberField.discr_eq_discr K b, hdisc]
  -- reduce modulo `p`; the trace form becomes singular
  set Gp : Matrix (Fin 2) (Fin 2) (ZMod p) := G.map (Int.castRingHom (ZMod p)) with hGp
  have hd0 : (((d : ℤ)) : ZMod p) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast hpd
  have hGpdet : Gp.det = 0 := by
    have h1 : Gp 0 0 = ((G 0 0 : ℤ) : ZMod p) := by rw [hGp]; simp
    have h2 : Gp 0 1 = ((G 0 1 : ℤ) : ZMod p) := by rw [hGp]; simp
    have h3 : Gp 1 0 = ((G 1 0 : ℤ) : ZMod p) := by rw [hGp]; simp
    have h4 : Gp 1 1 = ((G 1 1 : ℤ) : ZMod p) := by rw [hGp]; simp
    rw [Matrix.det_fin_two, h1, h2, h3, h4, ← Int.cast_mul, ← Int.cast_mul, ← Int.cast_sub,
      ← Matrix.det_fin_two, hGdet, Int.cast_neg, hd0, neg_zero]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hGpdet
  have hv' : ∀ i : Fin 2, Gp i 0 * v 0 + Gp i 1 * v 1 = 0 := by
    intro i
    have h := congrFun hv i
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  -- lift `v` to integer coordinates
  set w : Fin 2 → ℤ := fun i => ((v i).val : ℤ) with hw
  have hwv : ∀ i, ((w i : ℤ) : ZMod p) = v i := by
    intro i; rw [hw]; simp [ZMod.natCast_zmod_val]
  set x : 𝓞 K := w 0 • b 0 + w 1 • b 1 with hx
  -- `p` divides all `Tr (b i * x)`
  have hkey : ∀ i : Fin 2, (p : ℤ) ∣ (G i 0 * w 0 + G i 1 * w 1) := by
    intro i
    have hcast : (((G i 0 * w 0 + G i 1 * w 1 : ℤ)) : ZMod p) = 0 := by
      rw [← hv' i]
      push_cast
      rw [hwv 0, hwv 1]
      have e0 : ((G i 0 : ℤ) : ZMod p) = Gp i 0 := by rw [hGp]; simp
      have e1 : ((G i 1 : ℤ) : ZMod p) = Gp i 1 := by rw [hGp]; simp
      rw [e0, e1]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcast
  have hbil : ∀ i : Fin 2, Algebra.trace ℤ (𝓞 K) (b i * x) = G i 0 * w 0 + G i 1 * w 1 := by
    intro i
    have hxi : b i * x = w 0 • (b i * b 0) + w 1 • (b i * b 1) := by
      rw [hx, mul_add, mul_smul_comm, mul_smul_comm]
    rw [hxi, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hG,
      Algebra.traceMatrix_apply, Algebra.traceForm_apply, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply]
    ring
  have hTr : ∀ i : Fin 2, (p : ℤ) ∣ Algebra.trace ℤ (𝓞 K) (b i * x) := by
    intro i; rw [hbil i]; exact hkey i
  -- hence `p ∣ Tr x` and `p ∣ Tr (x * x)`
  have hTrx : (p : ℤ) ∣ Algebra.trace ℤ (𝓞 K) x := by
    have h1 : (1 : 𝓞 K) = b.repr 1 0 • b 0 + b.repr 1 1 • b 1 := by
      conv_lhs => rw [← b.sum_repr (1 : 𝓞 K)]
      rw [Fin.sum_univ_two]
    have hxx : x = (b.repr 1 0) • (b 0 * x) + (b.repr 1 1) • (b 1 * x) := by
      conv_lhs => rw [show x = 1 * x from (one_mul x).symm, h1]
      rw [add_mul, smul_mul_assoc, smul_mul_assoc]
    rw [hxx, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact dvd_add (dvd_mul_of_dvd_right (hTr 0) _) (dvd_mul_of_dvd_right (hTr 1) _)
  have hTrx2 : (p : ℤ) ∣ Algebra.trace ℤ (𝓞 K) (x * x) := by
    have hxx : x * x = w 0 • (b 0 * x) + w 1 • (b 1 * x) := by
      rw [hx, add_mul, smul_mul_assoc, smul_mul_assoc]
    rw [hxx, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact dvd_add (dvd_mul_of_dvd_right (hTr 0) _) (dvd_mul_of_dvd_right (hTr 1) _)
  -- the same divisibility for an arbitrary second factor
  have hsc : ∀ (c : ℤ) (z : 𝓞 K),
      Algebra.trace ℤ (𝓞 K) ((c : 𝓞 K) * z) = c * Algebra.trace ℤ (𝓞 K) z := by
    intro c z
    rw [show ((c : 𝓞 K) * z) = c • z from (zsmul_eq_mul z c).symm, map_smul, smul_eq_mul]
  have hTrall : ∀ y : 𝓞 K, (p : ℤ) ∣ Algebra.trace ℤ (𝓞 K) (x * y) := by
    intro y
    set A : ℤ := (b.repr y) 0 with hA
    set B : ℤ := (b.repr y) 1 with hB
    have hy : y = (A : 𝓞 K) * b 0 + (B : 𝓞 K) * b 1 := by
      conv_lhs => rw [← b.sum_repr y]
      rw [Fin.sum_univ_two, zsmul_eq_mul, zsmul_eq_mul, hA, hB]
    have hxy : x * y = (A : 𝓞 K) * (x * b 0) + (B : 𝓞 K) * (x * b 1) := by
      rw [hy, mul_add]
      ring
    have e0 : Algebra.trace ℤ (𝓞 K) (x * b 0) = Algebra.trace ℤ (𝓞 K) (b 0 * x) := by
      rw [mul_comm]
    have e1 : Algebra.trace ℤ (𝓞 K) (x * b 1) = Algebra.trace ℤ (𝓞 K) (b 1 * x) := by
      rw [mul_comm]
    rw [hxy, map_add, hsc, hsc, e0, e1]
    exact dvd_add (dvd_mul_of_dvd_right (hTr 0) A) (dvd_mul_of_dvd_right (hTr 1) B)
  -- `2 * N x` is divisible by `p`, and `p` is odd
  have h2N : (p : ℤ) ∣ 2 * Algebra.norm ℤ x := by
    have h := trace_sq hrank x
    have heq : 2 * Algebra.norm ℤ x
        = (Algebra.trace ℤ (𝓞 K) x) ^ 2 - Algebra.trace ℤ (𝓞 K) (x * x) := by
      rw [h]; ring
    rw [heq]
    exact dvd_sub (by simpa [pow_two] using dvd_mul_of_dvd_right hTrx _) hTrx2
  have hnorm : (p : ℤ) ∣ Algebra.norm ℤ x := by
    rcases (Prime.dvd_mul hprime).mp h2N with h | h
    · exact absurd h (by
        intro h2dvd
        have : (p : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) h2dvd
        omega)
    · exact h
  refine ⟨x, hnorm, ?_, hTrall⟩
  -- `x ∉ (p)`
  intro hmem
  rw [Ideal.mem_span_singleton] at hmem
  obtain ⟨y, hy⟩ := hmem
  have hcoord : ∀ i : Fin 2, (b.repr x) i = w i := by
    intro i
    have hx' : x = w 0 • b 0 + w 1 • b 1 := hx
    simp only [hx', map_add, map_smul, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, b.repr_self]
    fin_cases i <;> simp
  have hpy : ∀ i : Fin 2, (p : ℤ) ∣ (b.repr x) i := by
    intro i
    have hy' : b.repr x = (p : ℤ) • b.repr y := by
      conv_lhs => rw [hy]
      have hc : ((p : 𝓞 K)) = (((p : ℤ)) : 𝓞 K) := by push_cast; ring
      rw [hc, ← zsmul_eq_mul, map_smul]
    rw [hy']
    exact ⟨(b.repr y) i, by simp⟩
  apply hv0
  funext i
  have h1 : ((w i : ℤ) : ZMod p) = 0 := by
    obtain ⟨c, hc⟩ := hpy i
    rw [hcoord i] at hc
    rw [hc]; simp
  rw [← hwv i]
  exact h1

/-- **Principality extracts a norm-`p` element.**  If `u ∉ (p)` but `Tr (u * y)` is always
divisible by `p`, then in a PID ring of integers some element has norm `p`. -/
theorem exists_norm_eq_of_pir {d p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 0 < d)
    (hrank : finrank ℚ K = 2) (hdisc : NumberField.discr K = -(d : ℤ))
    [IsPrincipalIdealRing (𝓞 K)] (u : 𝓞 K)
    (hu_not : u ∉ Ideal.span {(p : 𝓞 K)})
    (htr : ∀ y : 𝓞 K, (p : ℤ) ∣ Algebra.trace ℤ (𝓞 K) (u * y)) :
    ∃ α : 𝓞 K, Algebra.norm ℤ α = (p : ℤ) := by
  classical
  have hp2' : (2 : ℤ) < (p : ℤ) := by
    have h2 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
    exact_mod_cast h2
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  set I := Ideal.span ({(p : 𝓞 K), u} : Set (𝓞 K)) with hI
  obtain ⟨α, hα⟩ := IsPrincipalIdealRing.principal I
  have hp_mem : (p : 𝓞 K) ∈ I := Ideal.subset_span (by simp)
  have hu_mem : u ∈ I := Ideal.subset_span (by simp)
  rw [hα] at hp_mem hu_mem
  have hpα : α ∣ (p : 𝓞 K) := Ideal.mem_span_singleton.mp hp_mem
  have huα : α ∣ u := Ideal.mem_span_singleton.mp hu_mem
  obtain ⟨β, hβ⟩ := hpα
  obtain ⟨γ, hγ⟩ := huα
  have hNp : Algebra.norm ℤ ((p : 𝓞 K)) = (p : ℤ) ^ 2 := by
    rw [Algebra.norm_natCast, finrank_int_ringOfIntegers hrank]
  have hprod : Algebra.norm ℤ α * Algebra.norm ℤ β = (p : ℤ) ^ 2 := by
    rw [← map_mul, ← hβ, hNp]
  have hnatabs : (Algebra.norm ℤ α).natAbs * (Algebra.norm ℤ β).natAbs = p ^ 2 := by
    have h := congrArg Int.natAbs hprod
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h
  obtain ⟨k, hk_le, hk⟩ := (Nat.dvd_prime_pow hp).mp ⟨(Algebra.norm ℤ β).natAbs, hnatabs.symm⟩
  -- `Tr (u * b) = 2 - p * Tr a` can never be divisible by `p`
  have hno_unit : (Algebra.norm ℤ α).natAbs = 1 → False := by
    intro h1
    have htop : I = ⊤ := by
      have : Ideal.absNorm I = 1 := by
        rw [hα, Ideal.absNorm_span_singleton, h1]
      exact Ideal.absNorm_eq_one_iff.mp this
    have h1mem : (1 : 𝓞 K) ∈ I := by rw [htop]; exact trivial
    rw [Ideal.mem_span_pair] at h1mem
    obtain ⟨a, b, hab⟩ := h1mem
    have hpa : (p : 𝓞 K) * a = (p : ℤ) • a := by
      rw [zsmul_eq_mul]; push_cast; ring
    have hb1 : u * b = 1 - (p : 𝓞 K) * a := by rw [mul_comm u b, ← hab]; ring
    have htrace : Algebra.trace ℤ (𝓞 K) (u * b)
        = 2 - (p : ℤ) * Algebra.trace ℤ (𝓞 K) a := by
      rw [hb1, map_sub, hpa, map_smul, smul_eq_mul, trace_one hrank]
    have hdvd : (p : ℤ) ∣ 2 := by
      have h1' := htr b
      rw [htrace] at h1'
      have h2 : (p : ℤ) ∣ (p : ℤ) * Algebra.trace ℤ (𝓞 K) a := dvd_mul_right _ _
      have := dvd_add h1' h2
      simpa using this
    have : (p : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) hdvd
    omega
  rcases eq_or_ne k 0 with hk0 | hk0
  · -- `|N α| = 1`
    exact (hno_unit (by rw [hk, hk0]; norm_num)).elim
  rcases eq_or_ne k 2 with hk2 | hk2
  · -- `|N α| = p ^ 2`, so `|N β| = 1` and `u ∈ (p)`
    exfalso
    have hB : (Algebra.norm ℤ β).natAbs = 1 := by
      have h2 : (Algebra.norm ℤ α).natAbs = p ^ 2 := by rw [hk, hk2]
      rw [h2] at hnatabs
      have : p ^ 2 * (Algebra.norm ℤ β).natAbs = p ^ 2 * 1 := by rw [mul_one]; exact hnatabs
      exact Nat.mul_left_cancel (Nat.pos_of_ne_zero (pow_ne_zero 2 hp.ne_zero)) this
    have htop : Ideal.span {(β : 𝓞 K)} = ⊤ := by
      refine Ideal.absNorm_eq_one_iff.mp ?_
      rw [Ideal.absNorm_span_singleton, hB]
    have hdvd1 : β ∣ (1 : 𝓞 K) := by
      rw [← Ideal.mem_span_singleton, htop]; exact trivial
    obtain ⟨δ, hδ⟩ := hdvd1
    have hαp : α = (p : 𝓞 K) * δ := by
      calc α = α * 1 := (mul_one α).symm
        _ = α * (β * δ) := by rw [hδ]
        _ = (α * β) * δ := by ring
        _ = (p : 𝓞 K) * δ := by rw [← hβ]
    refine hu_not ?_
    rw [Ideal.mem_span_singleton]
    exact ⟨δ * γ, by rw [hγ, hαp]; ring⟩
  · -- `|N α| = p`
    rw [show k = 1 by omega] at hk
    rw [pow_one] at hk
    rcases (Int.natAbs_eq_iff.mp hk) with h | h
    · exact ⟨α, h⟩
    · exfalso
      obtain ⟨t, m, htm⟩ := exists_four_norm_eq hrank hdisc α
      rw [h] at htm
      have hnn : (0 : ℤ) ≤ t ^ 2 + (d : ℤ) * m ^ 2 := by positivity
      nlinarith [hp_pos]

/-- **The odd case of Theorem 8.2, abstract form.**  An odd `d ≥ 2` admitting a quadratic
field of discriminant `-d` with trivial class group is prime. -/
theorem prime_of_hasClassNumberOne {d : ℕ} (hd2 : 2 ≤ d) (hodd : Odd d)
    (h : ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Module.finrank ℚ K = 2 ∧ NumberField.discr K = -(d : ℤ) ∧
        NumberField.classNumber K = 1) :
    d.Prime := by
  obtain ⟨K, hfield, hnf, hrank, hdisc, hclass⟩ := h
  letI := hfield
  letI := hnf
  haveI : IsPrincipalIdealRing (𝓞 K) := NumberField.classNumber_eq_one_iff.mp hclass
  by_contra hnot
  have hd1 : d ≠ 1 := by omega
  have hdpos : 0 < d := by omega
  let p := d.minFac
  have hp : p.Prime := Nat.minFac_prime hd1
  have hpd : p ∣ d := Nat.minFac_dvd d
  have hp_ne : p ≠ d := by
    intro hp_eq
    exact hnot (Nat.prime_def_minFac.mpr ⟨hd2, hp_eq⟩)
  have hp_lt : p < d := lt_of_le_of_ne (Nat.minFac_le hdpos) hp_ne
  have hgt : 1 < d / p := by
    have h1 : d / p ≠ 1 := by
      intro hm
      have hdeq := Nat.mul_div_cancel' hpd
      rw [hm, mul_one] at hdeq
      exact hp_ne hdeq
    have h2 : 0 < d / p := Nat.div_pos (Nat.minFac_le hdpos) hp.pos
    omega
  have hp2 : p ≠ 2 := by
    intro h2
    have h2d : 2 ∣ d := h2 ▸ hpd
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2d)
  obtain ⟨u, -, hu_not, hutr⟩ := exists_norm_dvd (K := K) hp hpd hp2 hrank hdisc
  obtain ⟨α, hα⟩ := exists_norm_eq_of_pir (K := K) hp hp2 hdpos hrank hdisc u hu_not hutr
  obtain ⟨t, m, htm⟩ := exists_four_norm_eq hrank hdisc α
  rw [hα] at htm
  exact no_rep_of_dvd hp hpd hodd hgt htm

end LandauSiegel.RamifiedNorm