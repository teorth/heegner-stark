/-
Wronskian bounds used in Lemma 5.4 (`wronk`) and its strengthened form.

It constructs a staggered basis, proves nonvanishing of its Wronskian via a
generalized Vandermonde determinant, derives the local one-column cofactor
estimate, and concludes both exact statements required by the paper.
-/
module

public import Mathlib

@[expose] public section

/-! ## Source component: Main -/

open scoped BigOperators

namespace LS

variable {k : Type*} [Field k]

/-! ## Derivatives lower the order of vanishing -/

theorem derivative_X_sub_C_pow (z : k) (m : ℕ) :
    Polynomial.derivative ((Polynomial.X - Polynomial.C z) ^ m) =
      Polynomial.C (m : k) * (Polynomial.X - Polynomial.C z) ^ (m - 1) := by
  rw [Polynomial.derivative_pow, Polynomial.derivative_X_sub_C, mul_one]

/-- Iterated derivatives decrease the order of vanishing at `z` by at most their order. -/
theorem pow_sub_dvd_iterate_derivative (z : k) :
    ∀ (l m : ℕ), l ≤ m → ∀ f : Polynomial k,
      (Polynomial.X - Polynomial.C z) ^ m ∣ f →
      (Polynomial.X - Polynomial.C z) ^ (m - l) ∣ (Polynomial.derivative^[l]) f := by
  intro l
  induction l with
  | zero =>
    intro m _ f hf
    simpa using hf
  | succ l ih =>
    intro m hm f hf
    obtain ⟨g, rfl⟩ := hf
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hder : Polynomial.derivative ((Polynomial.X - Polynomial.C z) ^ (m' + 1) * g) =
        (Polynomial.X - Polynomial.C z) ^ m' *
          (Polynomial.C ((m' + 1 : ℕ) : k) * g +
            (Polynomial.X - Polynomial.C z) * Polynomial.derivative g) := by
      rw [Polynomial.derivative_mul, derivative_X_sub_C_pow, Nat.add_sub_cancel, pow_succ]
      ring
    have hd : (Polynomial.X - Polynomial.C z) ^ m' ∣
        Polynomial.derivative ((Polynomial.X - Polynomial.C z) ^ (m' + 1) * g) := by
      rw [hder]
      exact dvd_mul_right _ _
    have key := ih m' (by omega)
      (Polynomial.derivative ((Polynomial.X - Polynomial.C z) ^ (m' + 1) * g)) hd
    have hsub : m' + 1 - (l + 1) = m' - l := by omega
    rw [hsub, Function.iterate_succ_apply]
    exact key

/-! ## The Wronskian and the one-row vanishing order -/

/-- The Wronskian `W = det (d^l g_j)_{j,l<L}`. -/
noncomputable def wron {L : ℕ} (g : Fin L → Polynomial k) : Polynomial k :=
  (Matrix.of fun (j l : Fin L) => (Polynomial.derivative^[l.val]) (g j)).det

/-- **One-row (cofactor) vanishing order.**  If only the `J`-th member of the family vanishes to
order `e` at `z`, the Wronskian vanishes to order at least `e - (L-1)`: expanding the
determinant, each of the `L!` terms contains exactly one derivative of `g J`, of order at most
`L-1`.  This is strictly stronger than the "all rows" version. -/
theorem pow_sub_dvd_wron {L : ℕ} (g : Fin L → Polynomial k) (J : Fin L) {z : k} {e : ℕ}
    (h : (Polynomial.X - Polynomial.C z) ^ e ∣ g J) :
    (Polynomial.X - Polynomial.C z) ^ (e - (L - 1)) ∣ wron g := by
  classical
  rw [wron, Matrix.det_apply']
  simp only [Matrix.of_apply]
  refine Finset.dvd_sum (fun σ _ => ?_)
  set l0 := σ.symm J with hl0
  have hσ : σ l0 = J := by simp [hl0]
  by_cases hcase : l0.val ≤ e
  · have hfac : (Polynomial.X - Polynomial.C z) ^ (e - l0.val) ∣
        (Polynomial.derivative^[l0.val]) (g J) :=
      pow_sub_dvd_iterate_derivative z l0.val e hcase (g J) h
    have hstep : e - (L - 1) ≤ e - l0.val :=
      Nat.sub_le_sub_left (by have := l0.isLt; omega) e
    have hφ : (Polynomial.X - Polynomial.C z) ^ (e - (L - 1)) ∣
        (Polynomial.derivative^[l0.val]) (g J) :=
      (pow_dvd_pow _ hstep).trans hfac
    have hsplit : ∏ i : Fin L, (Polynomial.derivative^[i.val]) (g (σ i))
        = (Polynomial.derivative^[l0.val]) (g J) *
          ∏ i ∈ Finset.univ.erase l0, (Polynomial.derivative^[i.val]) (g (σ i)) := by
      rw [← Finset.prod_erase_mul Finset.univ
        (fun i => (Polynomial.derivative^[i.val]) (g (σ i))) (Finset.mem_univ l0)]
      simp only [hσ]
      ring
    rw [hsplit]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hφ _) _
  · simp only [not_le] at hcase
    have h0 : e - (L - 1) = 0 := by have := l0.isLt; omega
    simp [h0]

/-- **Pointwise root-multiplicity bound** for the Wronskian of a family whose `J`-th member is
`f` (typically: a basis of `V` containing `f_i`). -/
theorem le_rootMultiplicity_wron {L : ℕ} (g : Fin L → Polynomial k) (J : Fin L) {z : k}
    (hw : wron g ≠ 0) :
    Polynomial.rootMultiplicity z (g J) - (L - 1) ≤ Polynomial.rootMultiplicity z (wron g) := by
  refine (Polynomial.le_rootMultiplicity_iff hw).mpr ?_
  exact pow_sub_dvd_wron g J (Polynomial.pow_rootMultiplicity_dvd (g J) z)

/-- A nonzero constant factor does not change the root multiplicity. -/
theorem rootMultiplicity_C_mul (z : k) {a : k} (ha : a ≠ 0) (p : Polynomial k) :
    Polynomial.rootMultiplicity z (Polynomial.C a * p) = Polynomial.rootMultiplicity z p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr ha) hp),
      Polynomial.rootMultiplicity_C, zero_add]


/-! ## Change of basis: replacing one member by a linear combination -/

/-- If `f = ∑ l, c l • g l`, then replacing the `j0`-th member of the family by `f` multiplies the
Wronskian by the nonzero constant `c j0` (all other terms of the row expansion have two equal
rows). -/
theorem wron_update_smul {L : ℕ} (g : Fin L → Polynomial k) (j0 : Fin L) (c : Fin L → k)
    (f : Polynomial k) (hf : ∑ l, c l • g l = f) :
    wron (Function.update g j0 f) = Polynomial.C (c j0) * wron g := by
  classical
  set M : Matrix (Fin L) (Fin L) (Polynomial k) :=
    Matrix.of fun (j l : Fin L) => (Polynomial.derivative^[l.val]) (g j) with hM
  have hrowf : (fun l : Fin L => (Polynomial.derivative^[l.val]) f)
      = ∑ l, Polynomial.C (c l) •
          (fun k : Fin L => (Polynomial.derivative^[k.val]) (g l)) := by
    funext k
    rw [Finset.sum_apply, ← hf, Polynomial.iterate_derivative_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Polynomial.iterate_derivative_smul, Polynomial.smul_eq_C_mul, Pi.smul_apply,
      smul_eq_mul]
  have hmat : wron (Function.update g j0 f)
      = (M.updateRow j0 (fun l : Fin L => (Polynomial.derivative^[l.val]) f)).det := by
    rw [wron]
    congr 1
    ext j l
    simp only [Matrix.of_apply, Matrix.updateRow_apply, hM]
    by_cases hj : j = j0
    · subst hj; simp
    · simp [Function.update, hj]
  have key : ∀ s : Finset (Fin L),
      (M.updateRow j0 (∑ l ∈ s, Polynomial.C (c l) •
        (fun k : Fin L => (Polynomial.derivative^[k.val]) (g l)))).det
      = ∑ l ∈ s, Polynomial.C (c l) *
        (M.updateRow j0 (fun k : Fin L => (Polynomial.derivative^[k.val]) (g l))).det := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty,
        show (0 : Fin L → Polynomial k) = (0 : Polynomial k) • (fun _ => (1 : Polynomial k)) by
          simp,
        Matrix.det_updateRow_smul]
      simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
        Finset.sum_insert ha, ih]
  have hself : M.updateRow j0 (fun k : Fin L => (Polynomial.derivative^[k.val]) (g j0)) = M := by
    ext j l
    rw [Matrix.updateRow_apply]
    by_cases hj : j = j0
    · subst hj; simp [hM]
    · simp [hj, hM]
  rw [hmat, hrowf, key Finset.univ, Finset.sum_eq_single j0]
  · rw [hself]
    simp only [wron, hM]
  · intro l _ hl
    have h1 : (M.updateRow j0 (fun k : Fin L => (Polynomial.derivative^[k.val]) (g l))) j0
        = (M.updateRow j0 (fun k : Fin L => (Polynomial.derivative^[k.val]) (g l))) l := by
      rw [Matrix.updateRow_self, Matrix.updateRow_ne hl]
      rfl
    have h0 := Matrix.det_zero_of_row_eq (i := j0) (j := l) hl.symm h1
    rw [h0, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ j0) h

/-- **Pointwise valuation bound relative to a spanning family.**  If `wron g ≠ 0` and
`f ∈ span (range g)`, then the Wronskian of `g` vanishes at `z` to order at least
`ord_z f - (L-1)`. -/
theorem le_rootMultiplicity_wron_of_mem {L : ℕ} (g : Fin L → Polynomial k) {z : k}
    (hg : wron g ≠ 0) {f : Polynomial k}
    (hfm : f ∈ Submodule.span k (Set.range g)) (hf0 : f ≠ 0) :
    Polynomial.rootMultiplicity z f - (L - 1) ≤ Polynomial.rootMultiplicity z (wron g) := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := k) (M := Polynomial k)
    (v := g)).mp hfm
  have hex : ∃ j0, c j0 ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hf0 (by rw [← hc]; simp [h])
  obtain ⟨j0, hj0⟩ := hex
  have hupd : wron (Function.update g j0 f) = Polynomial.C (c j0) * wron g :=
    wron_update_smul g j0 c f hc
  have hne : wron (Function.update g j0 f) ≠ 0 := by
    rw [hupd]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hj0) hg
  have h1 : Polynomial.rootMultiplicity z (Function.update g j0 f j0) - (L - 1)
      ≤ Polynomial.rootMultiplicity z (wron (Function.update g j0 f)) :=
    le_rootMultiplicity_wron _ j0 hne
  rw [Function.update_self] at h1
  calc Polynomial.rootMultiplicity z f - (L - 1)
      ≤ Polynomial.rootMultiplicity z (wron (Function.update g j0 f)) := h1
    _ = Polynomial.rootMultiplicity z (Polynomial.C (c j0) * wron g) := by rw [hupd]
    _ = Polynomial.rootMultiplicity z (wron g) := rootMultiplicity_C_mul z hj0 _
/-! ## Assembly: the printed bound from a Wronskian with a pointwise valuation estimate -/

/-- Pure arithmetic core of Lemma 5.4.

`e i` are the orders, `μ i ≥ e i - (r-1)` are the vanishing orders of the Wronskian `W` at `z i`,
`N ≥ ∑ μ i` is `natDegree W`, and `N + r*(r-1) ≤ r*d` is the degree bound `deg W ≤ r*d - r*(r-1)`
in additive form (which is automatically satisfied only when `r ≤ d+1`). -/
theorem pos_part_sum_le {m r N d : ℕ} (hr : 1 ≤ r) (e μ : Fin m → ℕ)
    (hsum : (∑ i, μ i) ≤ N) (hpoint : ∀ i, e i - (r - 1) ≤ μ i)
    (hN : N + r * (r - 1) ≤ r * d) :
    (∑ i, max ((e i : ℤ) - (r : ℤ) + 1) 0) ≤ (r : ℤ) * ((d : ℤ) - (r : ℤ) + 1) := by
  have hr1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by
    omega
  have h1 : ∀ i : Fin m, max ((e i : ℤ) - (r : ℤ) + 1) 0 = ((e i - (r - 1) : ℕ) : ℤ) := by
    intro i
    by_cases h : r - 1 ≤ e i
    · have hx : ((e i - (r - 1) : ℕ) : ℤ) = (e i : ℤ) - (r : ℤ) + 1 := by
        rw [Nat.cast_sub h, hr1]; ring
      rw [hx, max_eq_left]
      have h2 : ((r - 1 : ℕ) : ℤ) ≤ (e i : ℤ) := by exact_mod_cast h
      omega
    · have hlt : e i < r - 1 := Nat.lt_of_not_le h
      have hc : e i - (r - 1) = 0 := Nat.sub_eq_zero_of_le (le_of_lt hlt)
      rw [hc, Nat.cast_zero, max_eq_right]
      have h2 : (e i : ℤ) < ((r - 1 : ℕ) : ℤ) := by exact_mod_cast hlt
      omega
  calc ∑ i, max ((e i : ℤ) - (r : ℤ) + 1) 0
      = ∑ i, ((e i - (r - 1) : ℕ) : ℤ) := by simp only [h1]
    _ ≤ ∑ i, ((μ i : ℕ) : ℤ) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        exact_mod_cast hpoint i
    _ = ((∑ i, μ i : ℕ) : ℤ) := by push_cast; ring
    _ ≤ (N : ℤ) := by exact_mod_cast hsum
    _ ≤ (r : ℤ) * ((d : ℤ) - (r : ℤ) + 1) := by
        have h2 : (N : ℤ) + ((r * (r - 1) : ℕ) : ℤ) ≤ ((r * d : ℕ) : ℤ) := by
          exact_mod_cast hN
        have h3 : ((r * (r - 1) : ℕ) : ℤ) = (r : ℤ) * ((r : ℤ) - 1) := by
          push_cast [hr1]; ring
        rw [h3] at h2
        push_cast at h2 ⊢
        linarith

/-- The linear span of a finite family of univariate polynomials (as in the target file). -/
noncomputable def polySpan {k : Type*} [Field k] {m : ℕ}
    (f : Fin m → Polynomial k) : Submodule k (Polynomial k) :=
  Submodule.span k (Set.range f)

/-- The span of a finite family is finite-dimensional. -/
theorem finite_polySpan {k : Type*} [Field k] {m : ℕ} (f : Fin m → Polynomial k) :
    Module.Finite k ↥(polySpan f) := by
  classical
  have h : (Submodule.span k (↑(Finset.univ.image f) : Set (Polynomial k))) = polySpan f := by
    rw [polySpan]
    congr 1
    ext x
    simp
  exact h ▸ inferInstance

/-- Sum of root multiplicities at distinct points is at most the degree. -/
theorem sum_rootMultiplicity_le_natDegree {k : Type*} [Field k] {ι : Type*} [Fintype ι]
    (p : Polynomial k) {z : ι → k} (hz : Function.Injective z) :
    ∑ i, Polynomial.rootMultiplicity (z i) p ≤ p.natDegree := by
  classical
  rcases eq_or_ne p 0 with rfl | hp
  · simp [Polynomial.rootMultiplicity_zero]
  have hcop : ∀ i j : ι, i ≠ j →
      IsCoprime ((Polynomial.X - Polynomial.C (z i)) ^ Polynomial.rootMultiplicity (z i) p)
        ((Polynomial.X - Polynomial.C (z j)) ^ Polynomial.rootMultiplicity (z j) p) := by
    intro i j hij
    have hsub : z i - z j ≠ 0 := sub_ne_zero.mpr (fun h => hij (hz h))
    have hunit : IsUnit (z i - z j) := by simpa [isUnit_iff_ne_zero] using hsub
    exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub hunit).pow_left.pow_right
  have key : ∀ s : Finset ι,
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (z i)) ^ Polynomial.rootMultiplicity (z i) p) ∣ p := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hc : IsCoprime ((Polynomial.X - Polynomial.C (z a)) ^ Polynomial.rootMultiplicity (z a) p)
          (∏ i ∈ s, (Polynomial.X - Polynomial.C (z i)) ^ Polynomial.rootMultiplicity (z i) p) :=
        IsCoprime.prod_right (fun i hi => hcop a i (fun h => ha (h ▸ hi)))
      exact hc.mul_dvd (Polynomial.pow_rootMultiplicity_dvd p (z a)) ih
  have hdeg : (∏ i, (Polynomial.X - Polynomial.C (z i)) ^
        Polynomial.rootMultiplicity (z i) p).natDegree
      = ∑ i, Polynomial.rootMultiplicity (z i) p := by
    rw [Polynomial.natDegree_prod (s := Finset.univ)
      (f := fun i => (Polynomial.X - Polynomial.C (z i)) ^ Polynomial.rootMultiplicity (z i) p)
      (fun i _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero (z i)))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Polynomial.Monic.natDegree_pow (Polynomial.monic_X_sub_C (z i)),
      Polynomial.natDegree_X_sub_C, mul_one]
  calc ∑ i, Polynomial.rootMultiplicity (z i) p
      = (∏ i, (Polynomial.X - Polynomial.C (z i)) ^
          Polynomial.rootMultiplicity (z i) p).natDegree := hdeg.symm
    _ ≤ p.natDegree := Polynomial.natDegree_le_of_dvd (key Finset.univ) hp


/-- **Lemma 5.4 from a Wronskian bound.**  If a family `g` of `r = dim V` polynomials has Wronskian
`W` with `deg W + r*(r-1) ≤ r*d` (i.e. `deg W ≤ r*d - r*(r-1)`) and if `W` vanishes at `z i` to
order at least `ord_{z_i}(f i) - (r-1)`, then the printed positive-part bound holds. -/
theorem lemma_5_4_of_wron {k : Type*} [Field k] [CharZero k] {m d : ℕ}
    (f : Fin m → Polynomial k) (z : Fin m → k)
    (hf : ∀ i, f i ≠ 0) (hz : Function.Injective z)
    (g : Fin (Module.finrank k (polySpan f)) → Polynomial k)
    (hdegW : (wron g).natDegree +
        Module.finrank k (polySpan f) * (Module.finrank k (polySpan f) - 1) ≤
      Module.finrank k (polySpan f) * d)
    (hpoint : ∀ i : Fin m, Polynomial.rootMultiplicity (z i) (f i) -
        (Module.finrank k (polySpan f) - 1) ≤ Polynomial.rootMultiplicity (z i) (wron g)) :
    (∑ i : Fin m, max ((Polynomial.rootMultiplicity (z i) (f i) : ℤ) -
        (Module.finrank k (polySpan f) : ℤ) + 1) 0) ≤
      (Module.finrank k (polySpan f) : ℤ) *
        ((d : ℤ) - (Module.finrank k (polySpan f) : ℤ) + 1) := by
  rcases Nat.eq_zero_or_pos (Module.finrank k (polySpan f)) with hr0 | hr
  · have hm0 : m = 0 := by
      rcases Nat.eq_zero_or_pos m with h | h
      · exact h
      · exfalso
        haveI := finite_polySpan f
        have hpos : 0 < Module.finrank k ↥(polySpan f) := by
          rw [Module.finrank_pos_iff_exists_ne_zero]
          exact ⟨⟨f ⟨0, h⟩, Submodule.subset_span ⟨⟨0, h⟩, rfl⟩⟩,
            fun hc => hf ⟨0, h⟩ (congrArg Subtype.val hc)⟩
        omega
    subst hm0
    simp [hr0]
  · exact pos_part_sum_le hr (fun i => Polynomial.rootMultiplicity (z i) (f i))
      (fun i => Polynomial.rootMultiplicity (z i) (wron g))
      (sum_rootMultiplicity_le_natDegree (wron g) hz) hpoint hdegW

/-- Arithmetic: the positive-part bound implies the unshifted strong bound, in `ℤ`, with no case
distinction. -/
theorem strong_arith {m d : ℕ} (r : ℤ) (e : Fin m → ℤ)
    (h : (∑ i, max (e i - r + 1) 0) ≤ r * ((d : ℤ) - r + 1)) :
    (∑ i, e i) ≤ r * (d : ℤ) + (r - 1) * ((m : ℤ) - r) := by
  have h1 : ∀ i : Fin m, e i ≤ max (e i - r + 1) 0 + (r - 1) := by
    intro i
    have := le_max_left (e i - r + 1) 0
    linarith
  calc ∑ i, e i ≤ ∑ i, (max (e i - r + 1) 0 + (r - 1)) := Finset.sum_le_sum (fun i _ => h1 i)
    _ = (∑ i, max (e i - r + 1) 0) + (m : ℤ) * (r - 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
    _ ≤ r * ((d : ℤ) - r + 1) + (m : ℤ) * (r - 1) := by linarith
    _ = r * (d : ℤ) + (r - 1) * ((m : ℤ) - r) := by ring

/-- **The strengthened Wronskian form**, from the same Wronskian inputs. -/
theorem lemma_5_4_strong_of_wron {k : Type*} [Field k] [CharZero k] {m d : ℕ}
    (f : Fin m → Polynomial k) (z : Fin m → k)
    (hf : ∀ i, f i ≠ 0) (hz : Function.Injective z)
    (g : Fin (Module.finrank k (polySpan f)) → Polynomial k)
    (hdegW : (wron g).natDegree +
        Module.finrank k (polySpan f) * (Module.finrank k (polySpan f) - 1) ≤
      Module.finrank k (polySpan f) * d)
    (hpoint : ∀ i : Fin m, Polynomial.rootMultiplicity (z i) (f i) -
        (Module.finrank k (polySpan f) - 1) ≤ Polynomial.rootMultiplicity (z i) (wron g)) :
    (∑ i : Fin m, (Polynomial.rootMultiplicity (z i) (f i) : ℤ)) ≤
      (Module.finrank k (polySpan f) : ℤ) * (d : ℤ) +
        ((Module.finrank k (polySpan f) : ℤ) - 1) *
          ((m : ℤ) - (Module.finrank k (polySpan f) : ℤ)) :=
  strong_arith _ _ (lemma_5_4_of_wron f z hf hz g hdegW hpoint)
/-! ## The two target theorems, reduced to one Wronskian input -/

/-- **Lemma 5.4 (`wronk`) modulo its Wronskian input.**  If `g : Fin r → k[X]` spans `V = polySpan f`
(`r = dim V`), has nonzero Wronskian, and `deg W + r*(r-1) ≤ r*d`, then the printed
positive-part bound holds for every `f : Fin m → k[X]` of degree `≤ d` and every injective `z`. -/
theorem lemma_5_4_of_spanning {k : Type*} [Field k] [CharZero k] {m d : ℕ}
    (f : Fin m → Polynomial k) (z : Fin m → k)
    (hf : ∀ i, f i ≠ 0) (hdeg : ∀ i, (f i).natDegree ≤ d) (hz : Function.Injective z)
    (g : Fin (Module.finrank k (polySpan f)) → Polynomial k)
    (hspan : ∀ i : Fin m, f i ∈ Submodule.span k (Set.range g))
    (hg : wron g ≠ 0)
    (hdegW : (wron g).natDegree + Module.finrank k (polySpan f) *
      (Module.finrank k (polySpan f) - 1) ≤ Module.finrank k (polySpan f) * d) :
    (∑ i : Fin m, max ((Polynomial.rootMultiplicity (z i) (f i) : ℤ) -
        (Module.finrank k (polySpan f) : ℤ) + 1) 0) ≤
      (Module.finrank k (polySpan f) : ℤ) *
        ((d : ℤ) - (Module.finrank k (polySpan f) : ℤ) + 1) :=
  lemma_5_4_of_wron f z hf hz g hdegW
    (fun i => le_rootMultiplicity_wron_of_mem g hg (hspan i) (hf i))

/-- **The strengthened unshifted form**, same Wronskian input. -/
theorem lemma_5_4_strong_of_spanning {k : Type*} [Field k] [CharZero k] {m d : ℕ}
    (f : Fin m → Polynomial k) (z : Fin m → k)
    (hf : ∀ i, f i ≠ 0) (hdeg : ∀ i, (f i).natDegree ≤ d) (hz : Function.Injective z)
    (g : Fin (Module.finrank k (polySpan f)) → Polynomial k)
    (hspan : ∀ i : Fin m, f i ∈ Submodule.span k (Set.range g))
    (hg : wron g ≠ 0)
    (hdegW : (wron g).natDegree + Module.finrank k (polySpan f) *
      (Module.finrank k (polySpan f) - 1) ≤ Module.finrank k (polySpan f) * d) :
    (∑ i : Fin m, (Polynomial.rootMultiplicity (z i) (f i) : ℤ)) ≤
      (Module.finrank k (polySpan f) : ℤ) * (d : ℤ) +
        ((Module.finrank k (polySpan f) : ℤ) - 1) *
          ((m : ℤ) - (Module.finrank k (polySpan f) : ℤ)) :=
  lemma_5_4_strong_of_wron f z hf hz g hdegW
    (fun i => le_rootMultiplicity_wron_of_mem g hg (hspan i) (hf i))

end LS


/-! ## Source component: WronkCore -/

/-
Wronskian core lemmas for Lemma 5.4 (`wronk`) of
Blomer--Green--Pascadi--Pratt--Silberman--Tao, "The log-product formula method
and Landau--Siegel zeros".

This file isolates the parts of the argument that do not depend on the
staggered-degree basis construction:

* the Wronskian matrix / determinant of a finite family of polynomials;
* iterated derivatives do not increase the order of vanishing;
* the `τ`-adic divisibility bound for the Wronskian of a family whose members
  are individually divisible by prescribed powers of `τ = X - z`
  (the "min over permutations of the sum of entry valuations" argument);
* invariance of the Wronskian under change of basis, up to `det`;
* the degree bound `natDegree W ≤ ∑ j, deg g_j - ∑ l : Fin r, l` for a family
  with distinct degrees;
* the root-multiplicity sum bound `∑ i, ord_{z_i}(W) ≤ natDegree W`;
* the final arithmetic: positive-part bound ⟹ unshifted strong bound.
-/

open scoped BigOperators
open Finset

namespace Wronk

variable {k : Type*} [Field k]

/-! ### The Wronskian matrix and determinant -/

/-- The Wronskian matrix of a finite family of polynomials: row `l` holds the
`l`-th derivatives of all members of the family. -/
noncomputable def wmat {r : ℕ} (g : Fin r → Polynomial k) :
    Matrix (Fin r) (Fin r) (Polynomial k) :=
  fun l j => (Polynomial.derivative^[l.val]) (g j)

/-- The Wronskian of a finite family of polynomials. -/
noncomputable def wron {r : ℕ} (g : Fin r → Polynomial k) : Polynomial k :=
  (wmat g).det

@[simp] theorem wmat_apply {r : ℕ} (g : Fin r → Polynomial k) (l j : Fin r) :
    wmat g l j = (Polynomial.derivative^[l.val]) (g j) := rfl

/-- Leibniz expansion of the Wronskian determinant. -/
theorem wron_eq_sum {r : ℕ} (g : Fin r → Polynomial k) :
    wron g = ∑ σ : Equiv.Perm (Fin r),
      (Equiv.Perm.sign σ : ℤˣ) • ∏ i, (Polynomial.derivative^[(σ i).val]) (g i) := by
  rw [wron, Matrix.det_apply]
  rfl

/-! ### Iterated derivatives and order of vanishing -/

/-- The derivative of `(X - z)^n` as a factored polynomial (valid for `n = 0`). -/
theorem derivative_X_sub_C_pow (z : k) (n : ℕ) :
    Polynomial.derivative ((Polynomial.X - Polynomial.C z) ^ n) =
      Polynomial.C (n : k) * (Polynomial.X - Polynomial.C z) ^ (n - 1) := by
  rw [Polynomial.derivative_pow, Polynomial.derivative_X_sub_C, mul_one]

/-- Iterated derivatives decrease the order of vanishing at `z` by at most their order. -/
theorem pow_sub_dvd_iterate_derivative (z : k) :
    ∀ (l n : ℕ), l ≤ n → ∀ f : Polynomial k,
      (Polynomial.X - Polynomial.C z) ^ n ∣ f →
      (Polynomial.X - Polynomial.C z) ^ (n - l) ∣ (Polynomial.derivative^[l]) f := by
  intro l
  induction l with
  | zero =>
    intro n _ f hf
    simpa using hf
  | succ l ih =>
    intro n hn f hf
    obtain ⟨q, rfl⟩ := hf
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hd : (Polynomial.X - Polynomial.C z) ^ n' ∣
        Polynomial.derivative ((Polynomial.X - Polynomial.C z) ^ (n' + 1) * q) := by
      have hder : Polynomial.derivative ((Polynomial.X - Polynomial.C z) ^ (n' + 1) * q) =
          (Polynomial.X - Polynomial.C z) ^ n' *
            (Polynomial.C ((n' + 1 : ℕ) : k) * q +
              (Polynomial.X - Polynomial.C z) * Polynomial.derivative q) := by
        rw [Polynomial.derivative_mul, derivative_X_sub_C_pow, Nat.add_sub_cancel, pow_succ]
        ring
      rw [hder]
      exact dvd_mul_right _ _
    have key := ih n' (by omega)
      (Polynomial.derivative ((Polynomial.X - Polynomial.C z) ^ (n' + 1) * q)) hd
    have hsub : n' + 1 - (l + 1) = n' - l := by omega
    rw [hsub, Function.iterate_succ_apply]
    exact key

/-! ### Divisibility of determinants from entrywise divisibility -/

/-- A product of divisors divides the product. -/
theorem prod_dvd_prod_pow {ι : Type*} (s : Finset ι) (τ : Polynomial k)
    (a : ι → ℕ) (p : ι → Polynomial k) (h : ∀ i ∈ s, τ ^ (a i) ∣ p i) :
    τ ^ (∑ i ∈ s, a i) ∣ ∏ i ∈ s, p i := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ h

/-- Multiplying by the sign of a permutation preserves divisibility. -/
theorem units_smul_dvd {u : ℤˣ} {a b : Polynomial k} (h : a ∣ b) : a ∣ u • b := by
  rw [Units.smul_def]
  simp only [zsmul_eq_mul]
  exact h.mul_left _

/-- **Determinant divisibility from entrywise divisibility.**  If the `(l, j)`
entry of `M` is divisible by `τ ^ (a l j)` and every permutation sums to at
least `K`, then `τ ^ K` divides the determinant. -/
theorem det_dvd_of_entry {r : ℕ} (τ : Polynomial k) (K : ℕ)
    (M : Matrix (Fin r) (Fin r) (Polynomial k)) (a : Fin r → Fin r → ℕ)
    (h : ∀ l j, τ ^ (a l j) ∣ M l j)
    (hK : ∀ σ : Equiv.Perm (Fin r), K ≤ ∑ i, a (σ i) i) :
    τ ^ K ∣ M.det := by
  rw [Matrix.det_apply]
  refine Finset.dvd_sum fun σ _ => ?_
  have h1 : τ ^ (∑ i, a (σ i) i) ∣ ∏ i, M (σ i) i :=
    prod_dvd_prod_pow Finset.univ τ (fun i => a (σ i) i) (fun i => M (σ i) i)
      (fun i _ => h (σ i) i)
  exact units_smul_dvd ((pow_dvd_pow τ (hK σ)).trans h1)

/-- `∑ a - ∑ b ≤ ∑ (a - b)` for natural numbers. -/
theorem sum_sub_le_sum_sub {ι : Type*} (s : Finset ι) (a b : ι → ℕ) :
    (∑ i ∈ s, a i) - (∑ i ∈ s, b i) ≤ ∑ i ∈ s, (a i - b i) := by
  have h : ∑ i ∈ s, a i ≤ ∑ i ∈ s, b i + ∑ i ∈ s, (a i - b i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by omega
  omega

/-! ### The `τ`-adic divisibility bound for the Wronskian

If the `j`-th member of a family of `r` polynomials is divisible by
`(X - z)^{N j}`, then the Wronskian is divisible by
`(X - z)^{∑ j, N j - ∑ l : Fin r, l}`. -/
theorem pow_dvd_wron {r : ℕ} (z : k) (N : Fin r → ℕ) (g : Fin r → Polynomial k)
    (h : ∀ j, (Polynomial.X - Polynomial.C z) ^ (N j) ∣ g j) :
    (Polynomial.X - Polynomial.C z) ^ ((∑ j, N j) - ∑ l : Fin r, l.val) ∣ wron g := by
  set τ := Polynomial.X - Polynomial.C z with hτ
  have hentry : ∀ (l j : Fin r), τ ^ (N j - l.val) ∣ (Polynomial.derivative^[l.val]) (g j) := by
    intro l j
    by_cases hl : l.val ≤ N j
    · exact pow_sub_dvd_iterate_derivative z l.val (N j) hl (g j) (h j)
    · have h0 : N j - l.val = 0 := by omega
      simp [h0]
  have hK : ∀ σ : Equiv.Perm (Fin r),
      (∑ j, N j) - ∑ l : Fin r, l.val ≤ ∑ i, (N i - (σ i).val) := by
    intro σ
    have h2 : ∑ i : Fin r, (σ i).val = ∑ l : Fin r, l.val :=
      Equiv.sum_comp σ (fun j : Fin r => j.val)
    calc (∑ j, N j) - ∑ l : Fin r, l.val
        = (∑ i : Fin r, N i) - (∑ i : Fin r, (σ i).val) := by rw [h2]
      _ ≤ ∑ i : Fin r, (N i - (σ i).val) :=
          sum_sub_le_sum_sub Finset.univ (fun i => N i) (fun i => (σ i).val)
  exact det_dvd_of_entry τ _ (wmat g) (fun l j => N j - l.val) hentry hK

/-! ### Behaviour under a change of basis -/

/-- Iterated derivatives are linear. -/
theorem iterate_derivative_sum {r : ℕ} (A : Matrix (Fin r) (Fin r) k)
    (g : Fin r → Polynomial k) (l : ℕ) (i : Fin r) :
    (Polynomial.derivative^[l]) (∑ j, A i j • g j) =
      ∑ j, A i j • (Polynomial.derivative^[l]) (g j) := by
  induction l generalizing i with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [Polynomial.derivative_sum, Polynomial.derivative_smul,
      Function.iterate_succ_apply']


/-! ### Non-increasing degree of iterated derivatives -/

theorem natDegree_iterate_derivative_le (l : ℕ) (p : Polynomial k) :
    ((Polynomial.derivative^[l]) p).natDegree ≤ p.natDegree - l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    refine (Polynomial.natDegree_derivative_le _).trans ?_
    omega

/-! ### The degree bound for the Wronskian

`natDegree W ≤ ∑ j, deg g_j - ∑ l : Fin r, l`: each permutation term is a
product of `r` derivatives, of which the `l`-th carries at most `deg - l`. -/

theorem sum_tsub_eq {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℕ)
    (h : ∀ i ∈ s, b i ≤ a i) :
    ∑ i ∈ s, (a i - b i) = (∑ i ∈ s, a i) - ∑ i ∈ s, b i := by
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx,
      ih (fun i hi => h i (by simp [hi]))]
    have hxle : b x ≤ a x := h x (by simp)
    have hsum_le : ∑ i ∈ s, b i ≤ ∑ i ∈ s, a i :=
      Finset.sum_le_sum fun i hi => h i (by simp [hi])
    omega

theorem natDegree_wron_le {r : ℕ} (g : Fin r → Polynomial k) :
    (wron g).natDegree ≤ (∑ j, (g j).natDegree) - ∑ l : Fin r, l.val := by
  rw [wron, Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine le_trans (Polynomial.natDegree_smul_le _ _) ?_
  by_cases hcase : ∃ i, (g i).natDegree < (σ i).val
  · obtain ⟨i, hi⟩ := hcase
    have hzero : (Polynomial.derivative^[(σ i).val]) (g i) = 0 :=
      Polynomial.iterate_derivative_eq_zero hi
    have h0 : ∏ i, (Polynomial.derivative^[(σ i).val]) (g i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hzero
    simp [h0]
  · push_neg at hcase
    have hbound : (∏ i, (Polynomial.derivative^[(σ i).val]) (g i)).natDegree
        ≤ ∑ i, ((g i).natDegree - (σ i).val) :=
      (Polynomial.natDegree_prod_le Finset.univ _).trans
        (Finset.sum_le_sum fun i _ => natDegree_iterate_derivative_le _ _)
    have hsum : ∑ i : Fin r, ((g i).natDegree - (σ i).val)
        = (∑ i : Fin r, (g i).natDegree) - ∑ i : Fin r, (σ i).val :=
      sum_tsub_eq Finset.univ _ _ (fun i _ => hcase i)
    have hperm : ∑ i : Fin r, (σ i).val = ∑ l : Fin r, l.val :=
      Equiv.sum_comp σ (fun j : Fin r => j.val)
    rw [hsum, hperm] at hbound
    exact hbound

/-! ### Change of basis -/

theorem wmat_comp {r : ℕ} (A : Matrix (Fin r) (Fin r) k) (g : Fin r → Polynomial k) :
    wmat (fun i => ∑ j, A i j • g j) = wmat g * (A.map Polynomial.C).transpose := by
  refine Matrix.ext fun l i => ?_
  rw [wmat_apply, iterate_derivative_sum, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Matrix.transpose_apply, Matrix.map_apply, Polynomial.smul_eq_C_mul, mul_comm]
    rfl

/-- The Wronskian is multiplied by the determinant under a change of basis. -/
theorem wron_comp {r : ℕ} (A : Matrix (Fin r) (Fin r) k) (g : Fin r → Polynomial k) :
    wron (fun i => ∑ j, A i j • g j) = Polynomial.C A.det * wron g := by
  have h : wron (fun i => ∑ j, A i j • g j) = (wmat g).det * (A.map Polynomial.C).transpose.det := by
    rw [wron, wmat_comp, Matrix.det_mul]
  have hmap : (A.map Polynomial.C).det = Polynomial.C A.det :=
    (RingHom.map_det (Polynomial.C : k →+* Polynomial k) A).symm
  rw [h, Matrix.det_transpose, hmap, wron, mul_comm]

/-! ### Sums of root multiplicities are bounded by the degree -/

/-- If `W` is divisible by each `(X - z i) ^ (m i)` at pairwise distinct points,
then `∑ i, m i ≤ natDegree W`. -/
theorem sum_le_natDegree_of_dvd {n : ℕ} (z : Fin n → k) (hz : Function.Injective z)
    (m : Fin n → ℕ) (W : Polynomial k) (hW : W ≠ 0)
    (h : ∀ i, (Polynomial.X - Polynomial.C (z i)) ^ (m i) ∣ W) :
    ∑ i, m i ≤ W.natDegree := by
  classical
  have hfac : ∀ i, (Polynomial.X - Polynomial.C (z i)) ^ (m i) ≠ 0 := fun i =>
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  -- pairwise coprime factors give a product dividing `W`
  have hcop : ∀ i j : Fin n, i ≠ j → IsCoprime ((Polynomial.X - Polynomial.C (z i)) ^ (m i))
      ((Polynomial.X - Polynomial.C (z j)) ^ (m j)) := by
    intro i j hij
    refine (Polynomial.isCoprime_X_sub_C_of_isUnit_sub ?_).pow
    exact (sub_ne_zero_of_ne (fun hh => hij (hz hh))).isUnit
  have hdvd : ∀ s : Finset (Fin n),
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (z i)) ^ (m i)) ∣ W := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.prod_insert hx]
      refine IsCoprime.mul_dvd ?_ (h x) ih
      refine IsCoprime.prod_right fun i hi => hcop x i (fun hh => hx (hh ▸ hi))
  have hprod := hdvd Finset.univ
  have hdeg : (∏ i, (Polynomial.X - Polynomial.C (z i)) ^ (m i)).natDegree = ∑ i, m i := by
    rw [Polynomial.natDegree_prod (s := Finset.univ)
      (f := fun i => (Polynomial.X - Polynomial.C (z i)) ^ (m i)) (fun i _ => hfac i)]
    simp [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
  rw [← hdeg]
  exact Polynomial.natDegree_le_of_dvd hprod hW

/-! ### Final arithmetic: positive-part bound ⟹ unshifted strong bound -/

/-- The positive-part bound implies the unshifted strong bound, using
`x = min x (r - 1) + max (x - r + 1) 0` and `∑ i, min (m i) (r - 1) ≤ m (r - 1)`. -/
theorem strong_of_pos {m d r : ℕ} (mm : Fin m → ℕ)
    (hA : (∑ i, max ((mm i : ℤ) - (r : ℤ) + 1) 0) ≤
      (r : ℤ) * ((d : ℤ) - (r : ℤ) + 1)) :
    (∑ i, (mm i : ℤ)) ≤ (r : ℤ) * (d : ℤ) + ((r : ℤ) - 1) * ((m : ℤ) - (r : ℤ)) := by
  have key : ∀ x : ℤ, x = min x ((r : ℤ) - 1) + max (x - ((r : ℤ) - 1)) 0 := by
    intro x
    omega
  have hsplit : (∑ i, (mm i : ℤ))
      = (∑ i, min (mm i : ℤ) ((r : ℤ) - 1)) + ∑ i, max ((mm i : ℤ) - ((r : ℤ) - 1)) 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => key _
  have hmin : (∑ i, min (mm i : ℤ) ((r : ℤ) - 1)) ≤ (m : ℤ) * ((r : ℤ) - 1) := by
    have : (∑ _i : Fin m, ((r : ℤ) - 1)) = (m : ℤ) * ((r : ℤ) - 1) := by
      simp [Finset.sum_const]
      ring
    rw [← this]
    exact Finset.sum_le_sum fun i _ => min_le_right _ _
  have hshift : (∑ i, max ((mm i : ℤ) - ((r : ℤ) - 1)) 0) = (∑ i, max ((mm i : ℤ) - (r : ℤ) + 1) 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    ring_nf
  have heq : (m : ℤ) * ((r : ℤ) - 1) + (r : ℤ) * ((d : ℤ) - (r : ℤ) + 1)
      = (r : ℤ) * (d : ℤ) + ((r : ℤ) - 1) * ((m : ℤ) - (r : ℤ)) := by
    ring
  rw [hsplit, hshift]
  linarith [hmin, hA, heq]

/-! ### Assembly: Wronskian data ⟹ both bounds of Lemma 5.4

The remaining inputs of the Wronskian route, isolated here:

* `W ≠ 0` (nonvanishing over a characteristic-zero field);
* `natDegree W ≤ r * (d + 1 - r)` (`= r * d - r * (r - 1)`), where `r = dim V`;
* for each `i`, `(X - z i) ^ (m i - (r - 1))` divides `W`, where `m i` is the
  order of vanishing of `f i` at `z i` (a truncated subtraction, so the
  exponent is `(m i - r + 1)₊`).

From these both the printed positive-part bound and the unshifted strong bound
follow; all the arithmetic is exact, no slack is lost. -/

theorem pos_bound_of_wron {m d r : ℕ} (mm : Fin m → ℕ) (z : Fin m → k)
    (hz : Function.Injective z) (hr1 : 1 ≤ r) (hrd : r ≤ d + 1) (W : Polynomial k) (hW : W ≠ 0)
    (hdeg : W.natDegree ≤ r * (d + 1 - r))
    (hdiv : ∀ i, (Polynomial.X - Polynomial.C (z i)) ^ (mm i - (r - 1)) ∣ W) :
    (∑ i, max ((mm i : ℤ) - (r : ℤ) + 1) 0) ≤ (r : ℤ) * ((d : ℤ) - (r : ℤ) + 1) := by
  have hsum : ∑ i, (mm i - (r - 1)) ≤ W.natDegree :=
    sum_le_natDegree_of_dvd z hz (fun i => mm i - (r - 1)) W hW hdiv
  have hle : ((∑ i, (mm i - (r - 1)) : ℕ) : ℤ) ≤ (W.natDegree : ℤ) := by exact_mod_cast hsum
  have hdeg' : (W.natDegree : ℤ) ≤ (r : ℤ) * ((d : ℤ) - (r : ℤ) + 1) := by
    have : ((r * (d + 1 - r) : ℕ) : ℤ) = (r : ℤ) * ((d : ℤ) - (r : ℤ) + 1) := by
      have h1 : ((d + 1 - r : ℕ) : ℤ) = (d : ℤ) + 1 - (r : ℤ) := by
        push_cast [hrd]
        omega
      push_cast
      rw [h1]
      ring
    exact le_trans (by exact_mod_cast hdeg) this.le
  have hcast : ((∑ i, (mm i - (r - 1)) : ℕ) : ℤ)
      = ∑ i, max ((mm i : ℤ) - (r : ℤ) + 1) 0 := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hr1' : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by
      push_cast [hr1]; ring
    by_cases h : r - 1 ≤ mm i
    · have hcast1 : ((mm i - (r - 1) : ℕ) : ℤ) = (mm i : ℤ) - ((r - 1 : ℕ) : ℤ) :=
        Nat.cast_sub h
      rw [hcast1, hr1']
      have hge : (0 : ℤ) ≤ (mm i : ℤ) - (r : ℤ) + 1 := by
        have h2 : ((r - 1 : ℕ) : ℤ) ≤ (mm i : ℤ) := by exact_mod_cast h
        rw [hr1'] at h2
        linarith
      rw [max_eq_left hge]
      ring
    · have h0 : mm i - (r - 1) = 0 := by omega
      rw [h0]
      have hlt : (mm i : ℤ) < ((r : ℤ) - 1) := by
        have h' : mm i < r - 1 := by omega
        have h2 : (mm i : ℤ) < ((r - 1 : ℕ) : ℤ) := by exact_mod_cast h'
        rw [hr1'] at h2
        linarith
      rw [max_eq_right (by linarith : (mm i : ℤ) - (r : ℤ) + 1 ≤ 0)]
      simp
  rw [← hcast]
  exact le_trans hle hdeg'

/-- **Both bounds of Lemma 5.4 from Wronskian data.** -/
theorem both_bounds_of_wron {m d r : ℕ} (mm : Fin m → ℕ) (z : Fin m → k)
    (hz : Function.Injective z) (hr1 : 1 ≤ r) (hrd : r ≤ d + 1) (W : Polynomial k) (hW : W ≠ 0)
    (hdeg : W.natDegree ≤ r * (d + 1 - r))
    (hdiv : ∀ i, (Polynomial.X - Polynomial.C (z i)) ^ (mm i - (r - 1)) ∣ W) :
    ((∑ i, max ((mm i : ℤ) - (r : ℤ) + 1) 0) ≤ (r : ℤ) * ((d : ℤ) - (r : ℤ) + 1)) ∧
      ((∑ i, (mm i : ℤ)) ≤ (r : ℤ) * (d : ℤ) + ((r : ℤ) - 1) * ((m : ℤ) - (r : ℤ))) := by
  refine ⟨pos_bound_of_wron mm z hz hr1 hrd W hW hdeg hdiv, ?_⟩
  exact strong_of_pos mm (pos_bound_of_wron mm z hz hr1 hrd W hW hdeg hdiv)

/-- With `mm i` the order of vanishing of `f i` at `z i`, the divisibility
hypothesis of `pos_bound_of_wron` is the truncated-subtraction form of
`(rootMultiplicity (z i) (f i) - r + 1)₊`. -/
theorem pos_bound_of_wron_rootMultiplicity {m d r : ℕ} (f : Fin m → Polynomial k)
    (z : Fin m → k) (hz : Function.Injective z) (hr1 : 1 ≤ r) (hrd : r ≤ d + 1) (W : Polynomial k)
    (hW : W ≠ 0) (hdeg : W.natDegree ≤ r * (d + 1 - r))
    (hdiv : ∀ i, (Polynomial.X - Polynomial.C (z i)) ^
      (Polynomial.rootMultiplicity (z i) (f i) - (r - 1)) ∣ W) :
    (∑ i, max ((Polynomial.rootMultiplicity (z i) (f i) : ℤ) - (r : ℤ) + 1) 0) ≤
        (r : ℤ) * ((d : ℤ) - (r : ℤ) + 1) ∧
      (∑ i, (Polynomial.rootMultiplicity (z i) (f i) : ℤ)) ≤
        (r : ℤ) * (d : ℤ) + ((r : ℤ) - 1) * ((m : ℤ) - (r : ℤ)) :=
  both_bounds_of_wron (fun i => Polynomial.rootMultiplicity (z i) (f i)) z hz hr1 hrd W hW hdeg hdiv

end Wronk


/-! ## Source component: Vand -/

open scoped BigOperators

namespace LS

variable {k : Type*} [Field k]

/-! ## Coefficient of a product at the top degree -/

theorem coeff_mul_of_natDegree_le {p q : Polynomial k} {a b : ℕ}
    (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_single (a, b) ?_ ?_
  · rintro ⟨x1, x2⟩ hx hne
    have hx' : x1 + x2 = a + b := by simpa using hx
    rcases lt_trichotomy x1 a with h | h | h
    · have hz : q.coeff x2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hz, mul_zero]
    · exact absurd (by simp [h, show x2 = b by omega]) hne
    · have hz : p.coeff x1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hz, zero_mul]
  · intro h
    exact absurd (by simp) h

theorem coeff_prod_eq {ι : Type*} (s : Finset ι) (f : ι → Polynomial k) (a : ι → ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ a i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, a i) = ∏ i ∈ s, (f i).coeff (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hx' : (f x).natDegree ≤ a x := h x (Finset.mem_insert_self x s)
    have hs' : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, a i :=
      (Polynomial.natDegree_prod_le s f).trans
        (Finset.sum_le_sum fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert hx, Finset.sum_insert hx, Finset.prod_insert hx,
      coeff_mul_of_natDegree_le hx' hs', ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

/-! ## The top coefficient of a determinant -/

theorem coeff_det_eq {r : ℕ} (A : Matrix (Fin r) (Fin r) (Polynomial k)) (n : Fin r → ℕ)
    (hn : ∀ j, j.val ≤ n j) (h0 : ∀ l j, n j < l.val → A l j = 0)
    (h : ∀ l j, (A l j).natDegree ≤ n j - l.val) :
    (A.det).coeff ((∑ j, n j) - (∑ l : Fin r, (l.val : ℕ))) =
      (Matrix.of fun l j => (A l j).coeff (n j - l.val)).det := by
  classical
  set N : ℕ := (∑ j, n j) - (∑ l : Fin r, (l.val : ℕ)) with hN
  have hL : (A.det).coeff N
      = ∑ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ • (∏ i, A i (σ i)).coeff N := by
    rw [← Matrix.det_transpose, Matrix.det_apply, ← Polynomial.lcoeff_apply, map_sum]
    exact Finset.sum_congr rfl fun σ _ => Polynomial.coeff_smul _ _ _
  have hR : (Matrix.of fun l j => (A l j).coeff (n j - l.val)).det
      = ∑ σ : Equiv.Perm (Fin r),
          Equiv.Perm.sign σ • ∏ i, (A i (σ i)).coeff (n (σ i) - i.val) := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ => by simp [Matrix.transpose_apply]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hcase : ∀ l : Fin r, l.val ≤ n (σ l)
  · have hsum : (∑ l : Fin r, (n (σ l) - l.val)) = N := by
      rw [hN, Finset.sum_tsub_distrib (s := Finset.univ) (f := fun l : Fin r => n (σ l))
        (g := fun l : Fin r => l.val) (fun l _ => hcase l), Equiv.sum_comp]
    rw [← hsum,
      coeff_prod_eq Finset.univ (fun i => A i (σ i)) (fun i => n (σ i) - i.val)
        (fun i _ => h i (σ i))]
  · simp only [not_forall, not_le] at hcase
    obtain ⟨l, hl⟩ := hcase
    have hz1 : (∏ i, A i (σ i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ l) (h0 l (σ l) hl)
    have hz2 : (∏ i, (A i (σ i)).coeff (n (σ i) - i.val)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ l) (by
        rw [h0 l (σ l) hl, Polynomial.coeff_zero])
    simp [hz1, hz2]

theorem coeff_sum_univ {ι : Type*} [Fintype ι] (f : ι → Polynomial k) (n : ℕ) :
    (∑ i, f i).coeff n = ∑ i, (f i).coeff n := by
  have h := map_sum (Polynomial.lcoeff k n) f Finset.univ
  simpa [Polynomial.lcoeff_apply] using h

/-! ## Falling factorials and the generalized Vandermonde determinant -/

/-- `∏_{i<l} (X - i)`, whose value at `N` is the falling factorial `N (N-1) … (N-l+1)`. -/
noncomputable def fallPoly (l : ℕ) : Polynomial k :=
  ∏ i ∈ Finset.range l, (Polynomial.X - Polynomial.C ((i : ℕ) : k))

theorem fallPoly_monic (l : ℕ) : (fallPoly (k := k) l).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _

theorem fallPoly_natDegree (l : ℕ) : (fallPoly (k := k) l).natDegree = l := by
  induction l with
  | zero => simp [fallPoly]
  | succ m ih =>
    have h : fallPoly (k := k) (m + 1)
        = fallPoly (k := k) m * (Polynomial.X - Polynomial.C ((m : ℕ) : k)) := by
      simp [fallPoly, Finset.prod_range_succ]
    rw [h, Polynomial.natDegree_mul (fallPoly_monic m).ne_zero (Polynomial.monic_X_sub_C _).ne_zero,
      ih, Polynomial.natDegree_X_sub_C]

theorem eval_fallPoly (N l : ℕ) :
    (fallPoly (k := k) l).eval ((N : ℕ) : k) = (((N.descFactorial l : ℕ)) : k) := by
  by_cases h : l ≤ N
  · rw [fallPoly, Polynomial.eval_prod, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have hi' : i < l := Finset.mem_range.mp hi
    have hle : i ≤ N := by omega
    have hstep : (Polynomial.eval ((N : ℕ) : k)
        (Polynomial.X - Polynomial.C ((i : ℕ) : k))) = ((N : k) - ((i : k))) := by
      simp
    rw [hstep, Nat.cast_sub hle]
  · have hN : N < l := by omega
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hN, Nat.cast_zero, fallPoly, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (i := N) (Finset.mem_range.mpr hN) (by simp)

/-- **Generalized Vandermonde determinant**: for `CharZero k` and injective `n`, the matrix of
falling factorials `((n j)_l)` is invertible. -/
theorem det_descFactorial_ne_zero [CharZero k] {r : ℕ} {n : Fin r → ℕ}
    (hn : Function.Injective n) :
    (Matrix.of fun (l j : Fin r) => ((((n j).descFactorial l.val : ℕ)) : k)).det ≠ 0 := by
  classical
  rcases Nat.eq_zero_or_pos r with h0 | hpos
  · subst h0
    rw [Matrix.det_fin_zero]
    exact one_ne_zero
  intro hdet
  have hdetT : (Matrix.of fun (j l : Fin r) => ((((n j).descFactorial l.val : ℕ)) : k)).det = 0 := by
    rw [← Matrix.det_transpose]
    exact hdet
  obtain ⟨v, hvne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  set Q : Polynomial k := ∑ l : Fin r, v l • fallPoly (k := k) l.val with hQ
  have hQeval : ∀ j : Fin r, Q.eval (((n j : ℕ)) : k) = 0 := by
    intro j
    have hj := congrFun hv j
    simp only [Pi.zero_apply, Matrix.mulVec, dotProduct] at hj
    rw [hQ, Polynomial.eval_finsetSum]
    have h2 : (∑ l : Fin r, v l * ((((n j).descFactorial l.val : ℕ)) : k)) = 0 := by
      rw [← hj]
      exact Finset.sum_congr rfl (fun l _ => mul_comm _ _)
    refine Eq.trans (Finset.sum_congr rfl (fun l _ => ?_)) h2
    rw [Polynomial.eval_smul, eval_fallPoly, smul_eq_mul]
  have hQdeg : Q.natDegree < r := by
    rw [hQ]
    refine lt_of_le_of_lt
      (Polynomial.natDegree_sum_le_of_forall_le (n := r - 1) _ _ ?_) (by omega)
    intro l _
    refine le_trans (Polynomial.natDegree_smul_le _ _) ?_
    rw [fallPoly_natDegree]
    exact Nat.le_pred_of_lt l.isLt
  have hQzero : Q = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q ?_ hQeval ?_
    · intro a b hab
      have hcast : ((n a : ℕ) : k) = ((n b : ℕ) : k) := hab
      exact hn (Nat.cast_injective hcast)
    · simpa using hQdeg
  have hvzero : v = 0 := by
    by_contra hne
    obtain ⟨l₀, hl₀mem, hl₀max⟩ := Finset.exists_max_image
      (Finset.univ.filter (fun l : Fin r => v l ≠ 0)) (fun l : Fin r => l.val) (by
        obtain ⟨l, hl⟩ : ∃ l : Fin r, v l ≠ 0 := Function.ne_iff.mp hne
        exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩⟩)
    have hv₀ : v l₀ ≠ 0 := (Finset.mem_filter.mp hl₀mem).2
    have hcoeff : Q.coeff l₀.val = v l₀ := by
      rw [hQ, coeff_sum_univ]
      rw [Finset.sum_eq_single l₀]
      · rw [Polynomial.coeff_smul, smul_eq_mul]
        have h1 : (fallPoly (k := k) l₀.val).coeff l₀.val = 1 := by
          have hd : (fallPoly (k := k) l₀.val).natDegree = l₀.val := fallPoly_natDegree _
          nth_rewrite 2 [← hd]
          rw [Polynomial.coeff_natDegree, (fallPoly_monic l₀.val).leadingCoeff]
        rw [h1, mul_one]
      · intro l _ hl
        by_cases hvl : v l = 0
        · rw [hvl, zero_smul, Polynomial.coeff_zero]
        · have hle : l.val ≤ l₀.val :=
            hl₀max l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hvl⟩)
          have hlt : l.val < l₀.val := lt_of_le_of_ne hle (fun h => hl (Fin.ext h))
          have h0 : (fallPoly (k := k) l.val).coeff l₀.val = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [fallPoly_natDegree]; exact hlt)
          rw [Polynomial.coeff_smul, smul_eq_mul, h0, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ l₀) h
    rw [hQzero] at hcoeff
    simp only [Polynomial.coeff_zero] at hcoeff
    exact hv₀ hcoeff.symm
  exact hvne hvzero

/-! ## The top coefficient of an iterated derivative -/

theorem coeff_iterate_derivative_natDegree (p : Polynomial k) :
    ∀ l : ℕ, l ≤ p.natDegree →
      (Polynomial.derivative^[l] p).coeff (p.natDegree - l)
        = p.leadingCoeff * (((p.natDegree.descFactorial l : ℕ)) : k)
  | 0, _ => by
      rw [Function.iterate_zero, id]
      simp [Polynomial.coeff_natDegree]
  | (l + 1), hl => by
      have hl' : l ≤ p.natDegree := by omega
      have hrec := coeff_iterate_derivative_natDegree p l hl'
      have hstep : (Polynomial.derivative^[l + 1]) p
          = Polynomial.derivative ((Polynomial.derivative^[l]) p) := by
        rw [Function.iterate_succ_apply']
      have h2 : p.natDegree - (l + 1) = p.natDegree - l - 1 := by omega
      have h3 : p.natDegree - l - 1 + 1 = p.natDegree - l := by omega
      rw [hstep, h2, Polynomial.coeff_derivative, h3, hrec, Nat.descFactorial_succ]
      rw [← h3]
      push_cast
      ring

/-! ## Nonvanishing of the Wronskian of a staircase family -/

/-- **The Wronskian of a family with distinct, staggered degrees is nonzero.**

Every term of the determinant expansion has degree at most `∑ n j - ∑ l`; the coefficient of
`X^(∑ n j - ∑ l)` is the determinant of the matrix of top coefficients, which is the generalized
Vandermonde `((n j)_l)` times `∏ j, leadingCoeff (g j)`, hence nonzero in characteristic zero. -/
theorem wron_ne_zero_of_staircase [CharZero k] {r : ℕ} (g : Fin r → Polynomial k)
    (hne : ∀ j, g j ≠ 0)
    (hinj : Function.Injective fun j : Fin r => (g j).natDegree)
    (hmono : ∀ j : Fin r, (j : ℕ) ≤ (g j).natDegree) :
    wron g ≠ 0 := by
  classical
  have hbridge : wron g = (Matrix.of fun (l j : Fin r) =>
      (Polynomial.derivative^[l.val]) (g j)).det := by
    unfold wron
    rw [← Matrix.det_transpose]
    congr 1
  rw [hbridge]
  set n : Fin r → ℕ := fun j => (g j).natDegree with hn
  have h0 : ∀ l j : Fin r, n j < l.val → (Polynomial.derivative^[l.val]) (g j) = 0 := by
    intro l j hl
    exact Polynomial.iterate_derivative_eq_zero hl
  have hdeg : ∀ l j : Fin r,
      ((Matrix.of fun (l j : Fin r) => (Polynomial.derivative^[l.val]) (g j)) l j).natDegree
        ≤ n j - l.val := by
    intro l j
    exact Wronk.natDegree_iterate_derivative_le l.val (g j)
  have hcoeff := coeff_det_eq (Matrix.of fun (l j : Fin r) =>
    (Polynomial.derivative^[l.val]) (g j)) n hmono h0 hdeg
  have hdet_ne : (Matrix.of fun (l j : Fin r) =>
      ((Polynomial.derivative^[l.val]) (g j)).coeff (n j - l.val)).det ≠ 0 := by
    have hmat : (Matrix.of fun (l j : Fin r) =>
          ((Polynomial.derivative^[l.val]) (g j)).coeff (n j - l.val))
        = (Matrix.of fun (l j : Fin r) => ((((n j).descFactorial l.val : ℕ)) : k)) *
          Matrix.diagonal (fun j : Fin r => (g j).leadingCoeff) := by
      ext l j
      rw [Matrix.mul_diagonal]
      simp only [Matrix.of_apply]
      by_cases hl : l.val ≤ n j
      · have h1 : ((Polynomial.derivative^[l.val]) (g j)).coeff (n j - l.val)
            = (g j).leadingCoeff * ((((n j).descFactorial l.val : ℕ)) : k) :=
          coeff_iterate_derivative_natDegree (g j) l.val hl
        rw [h1]
        ring
      · have hlt : n j < l.val := by omega
        have h2 : ((Polynomial.derivative^[l.val]) (g j)).coeff (n j - l.val) = 0 := by
          rw [h0 l j hlt]
          exact Polynomial.coeff_zero _
        rw [h2, Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, zero_mul]
    rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (det_descFactorial_ne_zero hinj)
      (Finset.prod_ne_zero_iff.mpr (fun j _ => Polynomial.leadingCoeff_ne_zero.mpr (hne j)))
  intro hz
  rw [hz, Polynomial.coeff_zero] at hcoeff
  simp only [Matrix.of_apply] at hcoeff
  exact hdet_ne hcoeff.symm

end LS


/-! ## Source component: Final -/

open scoped BigOperators

namespace LS

/-- The two Wronskian conventions (rows = functions vs rows = derivative orders) agree. -/
theorem wron_eq_wronk {k : Type*} [Field k] {r : ℕ} (g : Fin r → Polynomial k) :
    wron g = Wronk.wron g := by
  unfold wron Wronk.wron Wronk.wmat
  rw [← Matrix.det_transpose]
  congr 1

/-- **Degree bookkeeping for a staircase family.**  If the `j`-th member has degree at most
`d - (r-1-j)` and at least `j` (so the degrees are the `r` largest slots `d, d-1, …, d-r+1`), then
`deg W + r*(r-1) ≤ r*d`, i.e. `deg W ≤ r*d - r*(r-1)`. -/
theorem natDegree_wron_add_le_of_staircase {k : Type*} [Field k] {r d : ℕ}
    (g : Fin r → Polynomial k)
    (hdeg : ∀ j, (g j).natDegree ≤ d - (r - 1 - (j : ℕ)))
    (hmono : ∀ j : Fin r, (j : ℕ) ≤ (g j).natDegree) :
    (wron g).natDegree + r * (r - 1) ≤ r * d := by
  classical
  have hrd : r ≤ d + 1 := by
    rcases Nat.eq_zero_or_pos r with h | h
    · omega
    · obtain ⟨k, hk⟩ : ∃ k : Fin r, (k : ℕ) = r - 1 := ⟨⟨r - 1, by omega⟩, rfl⟩
      have h1 := hdeg k
      have h2 := hmono k
      rw [hk] at h1 h2
      simp only [Nat.sub_self, Nat.sub_zero] at h1
      omega
  have hS_le : (∑ j : Fin r, (j : ℕ)) ≤ ∑ j : Fin r, (g j).natDegree :=
    Finset.sum_le_sum (fun j _ => hmono j)
  have hrev : (∑ j : Fin r, (r - 1 - (j : ℕ))) = ∑ j : Fin r, (j : ℕ) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => r - 1 - i) r,
      Fin.sum_univ_eq_sum_range (fun i => i) r]
    exact Finset.sum_range_reflect (fun i => i) r
  have hsum_le : (∑ j : Fin r, (g j).natDegree) ≤ r * d - ∑ j : Fin r, (j : ℕ) := by
    refine le_trans (Finset.sum_le_sum (fun j _ => hdeg j)) ?_
    rw [Finset.sum_tsub_distrib (s := Finset.univ) (f := fun _ : Fin r => d)
      (g := fun j : Fin r => (r - 1 - (j : ℕ))) (fun j _ => by omega), hrev,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have htwo : (∑ j : Fin r, (j : ℕ)) + ∑ j : Fin r, (j : ℕ) = r * (r - 1) := by
    have hsplit : (∑ j : Fin r, (j : ℕ)) + ∑ j : Fin r, (j : ℕ)
        = ∑ j : Fin r, ((j : ℕ) + (r - 1 - (j : ℕ))) := by
      rw [Finset.sum_add_distrib, hrev]
    rw [hsplit]
    have hconst : ∀ j : Fin r, ((j : ℕ) + (r - 1 - (j : ℕ))) = (r - 1) := by
      intro j; have := j.isLt; omega
    rw [Finset.sum_congr rfl (fun j _ => hconst j), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hbridge := wron_eq_wronk (k := k) g
  rw [hbridge]
  have h1 := Wronk.natDegree_wron_le g
  omega

/-- **The staircase gives exactly the degree hypothesis of the assembly.** -/
theorem hdegW_of_staircase {k : Type*} [Field k] {r d : ℕ} (g : Fin r → Polynomial k)
    (hdeg : ∀ j, (g j).natDegree ≤ d - (r - 1 - (j : ℕ)))
    (hmono : ∀ j : Fin r, (j : ℕ) ≤ (g j).natDegree) :
    (wron g).natDegree + r * (r - 1) ≤ r * d :=
  natDegree_wron_add_le_of_staircase g hdeg hmono

/-- **Lemma 5.4 reduced to the nonvanishing of the Wronskian of a staircase family.**

`g` is the staircase basis of `V = polySpan f` (`span (range g) = V`, degrees strictly staggered:
`(g j).natDegree ≤ d - (r-1-j)` and `j ≤ (g j).natDegree`).  Then every hypothesis of
`lemma_5_4_of_spanning` is available except `wron g ≠ 0`, which is the only remaining gap. -/
theorem lemma_5_4_of_staircase {k : Type*} [Field k] [CharZero k] {m d : ℕ}
    (f : Fin m → Polynomial k) (z : Fin m → k)
    (hf : ∀ i, f i ≠ 0) (hdeg : ∀ i, (f i).natDegree ≤ d) (hz : Function.Injective z)
    (g : Fin (Module.finrank k (polySpan f)) → Polynomial k)
    (hspan : ∀ i : Fin m, f i ∈ Submodule.span k (Set.range g))
    (hstair : ∀ j : Fin (Module.finrank k (polySpan f)),
      (g j).natDegree ≤ d - (Module.finrank k (polySpan f) - 1 - (j : ℕ)))
    (hmono : ∀ j : Fin (Module.finrank k (polySpan f)), (j : ℕ) ≤ (g j).natDegree)
    (hWne : wron g ≠ 0) :
    (∑ i : Fin m, max ((Polynomial.rootMultiplicity (z i) (f i) : ℤ) -
        (Module.finrank k (polySpan f) : ℤ) + 1) 0) ≤
      (Module.finrank k (polySpan f) : ℤ) *
        ((d : ℤ) - (Module.finrank k (polySpan f) : ℤ) + 1) :=
  lemma_5_4_of_spanning f z hf hdeg hz g hspan hWne
    (hdegW_of_staircase g hstair hmono)

/-- Same data, unshifted strong form. -/
theorem lemma_5_4_strong_of_staircase {k : Type*} [Field k] [CharZero k] {m d : ℕ}
    (f : Fin m → Polynomial k) (z : Fin m → k)
    (hf : ∀ i, f i ≠ 0) (hdeg : ∀ i, (f i).natDegree ≤ d) (hz : Function.Injective z)
    (g : Fin (Module.finrank k (polySpan f)) → Polynomial k)
    (hspan : ∀ i : Fin m, f i ∈ Submodule.span k (Set.range g))
    (hstair : ∀ j : Fin (Module.finrank k (polySpan f)),
      (g j).natDegree ≤ d - (Module.finrank k (polySpan f) - 1 - (j : ℕ)))
    (hmono : ∀ j : Fin (Module.finrank k (polySpan f)), (j : ℕ) ≤ (g j).natDegree)
    (hWne : wron g ≠ 0) :
    (∑ i : Fin m, (Polynomial.rootMultiplicity (z i) (f i) : ℤ)) ≤
      (Module.finrank k (polySpan f) : ℤ) * (d : ℤ) +
        ((Module.finrank k (polySpan f) : ℤ) - 1) *
          ((m : ℤ) - (Module.finrank k (polySpan f) : ℤ)) :=
  lemma_5_4_strong_of_spanning f z hf hdeg hz g hspan hWne
    (hdegW_of_staircase g hstair hmono)

end LS


/-! ## Source component: Dep -/

open scoped BigOperators

namespace LS

/-- **Lemma 5.4 (`wronk`) from a staircase family.**  No nonvanishing hypothesis: the Wronskian of
a family with distinct staggered degrees is nonzero in characteristic zero
(`wron_ne_zero_of_staircase`). -/
theorem lemma_5_4_of_staircase' {k : Type*} [Field k] [CharZero k] {m d : ℕ}
    (f : Fin m → Polynomial k) (z : Fin m → k)
    (hf : ∀ i, f i ≠ 0) (hdeg : ∀ i, (f i).natDegree ≤ d) (hz : Function.Injective z)
    (g : Fin (Module.finrank k (polySpan f)) → Polynomial k)
    (hspan : ∀ i : Fin m, f i ∈ Submodule.span k (Set.range g))
    (hne : ∀ j, g j ≠ 0)
    (hinj : Function.Injective fun j : Fin (Module.finrank k (polySpan f)) => (g j).natDegree)
    (hstair : ∀ j : Fin (Module.finrank k (polySpan f)),
      (g j).natDegree ≤ d - (Module.finrank k (polySpan f) - 1 - (j : ℕ)))
    (hmono : ∀ j : Fin (Module.finrank k (polySpan f)), (j : ℕ) ≤ (g j).natDegree) :
    (∑ i : Fin m, max ((Polynomial.rootMultiplicity (z i) (f i) : ℤ) -
        (Module.finrank k (polySpan f) : ℤ) + 1) 0) ≤
      (Module.finrank k (polySpan f) : ℤ) *
        ((d : ℤ) - (Module.finrank k (polySpan f) : ℤ) + 1) :=
  lemma_5_4_of_staircase f z hf hdeg hz g hspan hstair hmono
    (wron_ne_zero_of_staircase g hne hinj hmono)

/-- The same, unshifted strong form. -/
theorem lemma_5_4_strong_of_staircase' {k : Type*} [Field k] [CharZero k] {m d : ℕ}
    (f : Fin m → Polynomial k) (z : Fin m → k)
    (hf : ∀ i, f i ≠ 0) (hdeg : ∀ i, (f i).natDegree ≤ d) (hz : Function.Injective z)
    (g : Fin (Module.finrank k (polySpan f)) → Polynomial k)
    (hspan : ∀ i : Fin m, f i ∈ Submodule.span k (Set.range g))
    (hne : ∀ j, g j ≠ 0)
    (hinj : Function.Injective fun j : Fin (Module.finrank k (polySpan f)) => (g j).natDegree)
    (hstair : ∀ j : Fin (Module.finrank k (polySpan f)),
      (g j).natDegree ≤ d - (Module.finrank k (polySpan f) - 1 - (j : ℕ)))
    (hmono : ∀ j : Fin (Module.finrank k (polySpan f)), (j : ℕ) ≤ (g j).natDegree) :
    (∑ i : Fin m, (Polynomial.rootMultiplicity (z i) (f i) : ℤ)) ≤
      (Module.finrank k (polySpan f) : ℤ) * (d : ℤ) +
        ((Module.finrank k (polySpan f) : ℤ) - 1) *
          ((m : ℤ) - (Module.finrank k (polySpan f) : ℤ)) :=
  lemma_5_4_strong_of_staircase f z hf hdeg hz g hspan hstair hmono
    (wron_ne_zero_of_staircase g hne hinj hmono)

end LS


/-! ## Source component: Stair2 -/

open scoped BigOperators

namespace LS

variable {k : Type*} [Field k]

theorem coeff_sum_finset {ι : Type*} (s : Finset ι) (f : ι → Polynomial k) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  have h := map_sum (Polynomial.lcoeff k n) f s
  simpa [Polynomial.lcoeff_apply] using h

/-- **Staircase basis.** -/
theorem exists_staggered (V : Submodule k (Polynomial k)) [FiniteDimensional k V] (d : ℕ)
    (hdeg : ∀ p ∈ V, p.natDegree ≤ d) :
    ∃ g : Fin (Module.finrank k V) → Polynomial k,
      Submodule.span k (Set.range g) = V ∧
      (∀ j, g j ≠ 0) ∧
      Function.Injective (fun j : Fin (Module.finrank k V) => (g j).natDegree) ∧
      (∀ j : Fin (Module.finrank k V), (j : ℕ) ≤ (g j).natDegree) ∧
      (∀ j : Fin (Module.finrank k V),
        (g j).natDegree ≤ d - (Module.finrank k V - 1 - (j : ℕ))) := by
  classical
  set T : Finset ℕ := (Finset.range (d + 1)).filter (fun n => ∃ p ∈ V, p ≠ 0 ∧ p.natDegree = n)
    with hT
  set P : ℕ → Polynomial k := fun n =>
    if h : ∃ p ∈ V, p ≠ 0 ∧ p.natDegree = n then Classical.choose h else 0 with hP
  have hPspec : ∀ n, (∃ p ∈ V, p ≠ 0 ∧ p.natDegree = n) →
      P n ∈ V ∧ P n ≠ 0 ∧ (P n).natDegree = n := by
    intro n h
    have h1 : P n = Classical.choose h := by simp only [hP]; rw [dif_pos h]
    rw [h1]
    exact Classical.choose_spec h
  have hmemT : ∀ p ∈ V, p ≠ 0 → p.natDegree ∈ T := by
    intro p hp hp0
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := hdeg p hp; omega), p, hp, hp0, rfl⟩
  set e := T.orderEmbOfFin (rfl : T.card = T.card) with he
  have hemem : ∀ j : Fin T.card, (e j : ℕ) ∈ T := fun j => Finset.orderEmbOfFin_mem T rfl j
  set G : Fin T.card → Polynomial k := fun j => P (e j) with hG
  have hGspec : ∀ j : Fin T.card, G j ∈ V ∧ G j ≠ 0 ∧ (G j).natDegree = (e j : ℕ) := fun j =>
    hPspec (e j) (Finset.mem_filter.mp (hemem j)).2
  have hrange : ∀ n ∈ T, ∃ j : Fin T.card, (e j : ℕ) = n := by
    intro n hn
    have h2 : n ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact hn
    obtain ⟨j, hj⟩ := h2
    exact ⟨j, hj⟩
  -- monotonicity/degree bounds for `e`
  set φ : ℕ → ℕ := fun m => if h : m < T.card then (e ⟨m, h⟩ : ℕ) else 0 with hφ
  have hφj : ∀ m (hm : m < T.card), φ m = (e ⟨m, hm⟩ : ℕ) := by
    intro m hm
    rw [hφ]
    simp only [dif_pos hm]
  have hmono_e : ∀ j : Fin T.card, (j : ℕ) ≤ (e j : ℕ) := by
    intro j
    have himg : ((Finset.range ((j : ℕ) + 1))).image φ ⊆ Finset.range ((e j : ℕ) + 1) := by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_range] at hm ⊢
      rw [hφj m (by omega)]
      have hm' : m ≤ (j : ℕ) := by omega
      have hle : ((⟨m, by omega⟩ : Fin T.card)) ≤ j := by
        simp only [Fin.le_def]
        exact hm'
      have h1 := e.monotone hle
      omega
    have hc : (((Finset.range ((j : ℕ) + 1))).image φ).card = (j : ℕ) + 1 := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_range] at ha hb
        simp only [hφj a (by omega), hφj b (by omega)] at hab
        have h2 : (⟨a, by omega⟩ : Fin T.card) = ⟨b, by omega⟩ := e.injective hab
        simpa using congrArg Fin.val h2
    have h2 := Finset.card_le_card himg
    rw [hc, Finset.card_range] at h2
    omega
  have hdeg_le : ∀ j : Fin T.card, (e j : ℕ) ≤ d - (T.card - 1 - (j : ℕ)) := by
    intro j
    have hjT : (e j : ℕ) ∈ T := hemem j
    have hjd : (e j : ℕ) ≤ d := by
      have h3 := Finset.mem_range.mp (Finset.mem_filter.mp hjT).1
      omega
    have himg : (((Finset.range T.card).filter (fun m => (j : ℕ) < m)).image φ) ⊆
        Finset.Icc ((e j : ℕ) + 1) d := by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hm1, hm2⟩ := Finset.mem_filter.mp hm
      have hmlt : m < T.card := Finset.mem_range.mp hm1
      rw [hφj m hmlt]
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · have hm' : (j : ℕ) < m := hm2
        have hlt : j < (⟨m, by omega⟩ : Fin T.card) := by
          simp only [Fin.lt_def]
          exact hm'
        have h1 := e.strictMono hlt
        omega
      · have h3 := Finset.mem_range.mp (Finset.mem_filter.mp (hemem ⟨m, hmlt⟩)).1
        omega
    have hc : ((((Finset.range T.card).filter (fun m => (j : ℕ) < m)).image φ)).card
        = T.card - 1 - (j : ℕ) := by
      have hA : ((Finset.range T.card).filter (fun m => (j : ℕ) < m))
          = Finset.Ico ((j : ℕ) + 1) T.card := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [Finset.card_image_of_injOn, hA, Nat.card_Ico]
      · omega
      · intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
        simp only [hφj a (by omega), hφj b (by omega)] at hab
        have h2 : (⟨a, by omega⟩ : Fin T.card) = ⟨b, by omega⟩ := e.injective hab
        simpa using congrArg Fin.val h2
    have h2 := Finset.card_le_card himg
    rw [hc, Nat.card_Icc] at h2
    omega
  -- linear independence
  have hLI : LinearIndependent k G := by
    refine linearIndependent_iff'.mpr ?_
    intro s a ha i0 hi0s
    by_contra hi0a
    have hne : ({i ∈ s | a i ≠ 0} : Finset (Fin T.card)).Nonempty :=
      ⟨i0, Finset.mem_filter.mpr ⟨hi0s, hi0a⟩⟩
    obtain ⟨i1, hi1mem, hi1max⟩ :=
      Finset.exists_max_image {i ∈ s | a i ≠ 0} (fun i : Fin T.card => (e i : ℕ)) hne
    have hi1s : i1 ∈ s := (Finset.mem_filter.mp hi1mem).1
    have hi1a : a i1 ≠ 0 := (Finset.mem_filter.mp hi1mem).2
    have hcoeff : (∑ i ∈ s, a i • G i).coeff (e i1 : ℕ) = a i1 * (G i1).coeff (e i1 : ℕ) := by
      rw [coeff_sum_finset, Finset.sum_eq_single i1]
      · rw [Polynomial.coeff_smul, smul_eq_mul]
      · intro i his hne'
        rw [Polynomial.coeff_smul, smul_eq_mul]
        by_cases hai : a i = 0
        · rw [hai, zero_mul]
        · have hmem : i ∈ {j ∈ s | a j ≠ 0} := Finset.mem_filter.mpr ⟨his, hai⟩
          have hle := hi1max i hmem
          have hlt : (e i : ℕ) < (e i1 : ℕ) := lt_of_le_of_ne hle (fun h => hne' (e.injective h))
          have h0 : (G i).coeff (e i1 : ℕ) = 0 := by
            refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
            rw [(hGspec i).2.2]
            exact hlt
          rw [h0, mul_zero]
      · intro h
        exact absurd hi1s h
    have hlc : (G i1).coeff (e i1 : ℕ) ≠ 0 := by
      have hd : (G i1).natDegree = (e i1 : ℕ) := (hGspec i1).2.2
      rw [← hd, Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr (hGspec i1).2.1
    have h5 : (∑ i ∈ s, a i • G i).coeff (e i1 : ℕ) = 0 := by rw [ha, Polynomial.coeff_zero]
    rw [hcoeff] at h5
    exact mul_ne_zero hi1a hlc h5
  -- the span
  have hspan_eq : Submodule.span k (Set.range G) = V := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro p ⟨j, rfl⟩
      exact (hGspec j).1
    · intro q hq
      have hmain : ∀ n : ℕ, ∀ p ∈ V, p.natDegree ≤ n → p ∈ Submodule.span k (Set.range G) := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          intro p hp hpn
          rcases eq_or_ne p 0 with rfl | hp0
          · exact Submodule.zero_mem _
          · obtain ⟨j, hj⟩ := hrange p.natDegree (hmemT p hp hp0)
            have hgjdeg : (G j).natDegree = p.natDegree := by rw [(hGspec j).2.2, hj]
            have hcoeffj : (G j).coeff p.natDegree ≠ 0 := by
              rw [← hgjdeg, Polynomial.coeff_natDegree]
              exact Polynomial.leadingCoeff_ne_zero.mpr (hGspec j).2.1
            set c : k := p.coeff p.natDegree / (G j).coeff p.natDegree with hc
            have hcoeff0 : (p - c • G j).coeff p.natDegree = 0 := by
              rw [Polynomial.coeff_sub, Polynomial.coeff_smul, smul_eq_mul, hc,
                div_mul_cancel₀ _ hcoeffj, sub_self]
            have hp'V : p - c • G j ∈ V :=
              Submodule.sub_mem V hp (Submodule.smul_mem V c (hGspec j).1)
            rcases eq_or_ne (p - c • G j) 0 with hzero | hne'
            · have hpc : p = c • G j := by
                rw [← sub_eq_zero]
                exact hzero
              rw [hpc]
              exact Submodule.smul_mem _ c (Submodule.subset_span ⟨j, rfl⟩)
            · have hle : (p - c • G j).natDegree ≤ p.natDegree := by
                refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
                refine max_le le_rfl ?_
                rw [Polynomial.smul_eq_C_mul]
                by_cases hc0 : c = 0
                · simp [hc0]
                · rw [Polynomial.natDegree_C_mul hc0, hgjdeg]
              have hne2 : (p - c • G j).natDegree ≠ p.natDegree := by
                intro h3
                have h4 : (p - c • G j).coeff (p - c • G j).natDegree ≠ 0 := by
                  rw [Polynomial.coeff_natDegree]
                  exact Polynomial.leadingCoeff_ne_zero.mpr hne'
                rw [h3, hcoeff0] at h4
                exact h4 rfl
              have hlt : (p - c • G j).natDegree < n := by omega
              have hih := ih (p - c • G j).natDegree hlt (p - c • G j) hp'V le_rfl
              have heq : p = (p - c • G j) + c • G j := by abel
              rw [heq]
              exact Submodule.add_mem _ hih (Submodule.smul_mem _ c (Submodule.subset_span ⟨j, rfl⟩))
      exact hmain q.natDegree q hq le_rfl
  -- cardinality
  have hcard : T.card = Module.finrank k V := by
    have h1 : Module.finrank k (Submodule.span k (Set.range G)) = T.card := by
      simpa using finrank_span_eq_card hLI
    rw [hspan_eq] at h1
    exact h1.symm
  refine ⟨fun j => G (Fin.cast hcard.symm j), ?_, ?_, ?_, ?_, ?_⟩
  · have hrange' : Set.range (fun j : Fin (Module.finrank k V) => G (Fin.cast hcard.symm j))
        = Set.range G := by
      ext x
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨Fin.cast hcard j, by simp⟩
    rw [hrange']
    exact hspan_eq
  · intro j
    exact (hGspec _).2.1
  · intro i j hij
    have h3 : (e (Fin.cast hcard.symm i) : ℕ) = (e (Fin.cast hcard.symm j) : ℕ) := by
      rw [← (hGspec (Fin.cast hcard.symm i)).2.2, ← (hGspec (Fin.cast hcard.symm j)).2.2]
      exact hij
    have h4 : Fin.cast hcard.symm i = Fin.cast hcard.symm j := e.injective h3
    exact Fin.cast_injective hcard.symm h4
  · intro j
    have h1 := hmono_e (Fin.cast hcard.symm j)
    have h2 := (hGspec (Fin.cast hcard.symm j)).2.2
    simp only [Fin.val_cast] at h1
    rw [h2]
    exact h1
  · intro j
    have h1 := hdeg_le (Fin.cast hcard.symm j)
    have h2 := (hGspec (Fin.cast hcard.symm j)).2.2
    rw [h2]
    simpa [hcard, Fin.val_cast] using h1

end LS


/-! ## Source component: Complete -/

open scoped BigOperators

namespace LS

/-- Every element of `polySpan f` has degree at most `d`. -/
theorem natDegree_le_of_mem_polySpan {k : Type*} [Field k] {m d : ℕ} {f : Fin m → Polynomial k}
    (hdeg : ∀ i, (f i).natDegree ≤ d) {g : Polynomial k} (hg : g ∈ polySpan f) :
    g.natDegree ≤ d := by
  classical
  induction hg using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hdeg i
  | zero => simp
  | add x y _ _ hx hy => exact le_trans (Polynomial.natDegree_add_le x y) (max_le hx hy)
  | smul a x _ hx => exact le_trans (Polynomial.natDegree_smul_le a x) hx

/-- **Lemma 5.4 (`wronk`), first bound**, exactly as stated in
`LandauSiegel/Theorem5_2.lean`. -/
theorem lemma_5_4 {k : Type*} [Field k] [CharZero k] {m d : ℕ}
    (f : Fin m → Polynomial k) (z : Fin m → k)
    (hf : ∀ i, f i ≠ 0) (hdeg : ∀ i, (f i).natDegree ≤ d)
    (hz : Function.Injective z) :
    (∑ i : Fin m, max ((Polynomial.rootMultiplicity (z i) (f i) : ℤ) -
        (Module.finrank k (polySpan f) : ℤ) + 1) 0) ≤
      (Module.finrank k (polySpan f) : ℤ) *
        ((d : ℤ) - (Module.finrank k (polySpan f) : ℤ) + 1) := by
  haveI : FiniteDimensional k ↥(polySpan f) := finite_polySpan f
  obtain ⟨g, hspan, hne, hinj, hmono, hstair⟩ :=
    exists_staggered (polySpan f) d (fun p hp => natDegree_le_of_mem_polySpan hdeg hp)
  exact lemma_5_4_of_staircase' f z hf hdeg hz g
    (fun i => by rw [hspan]; exact Submodule.subset_span ⟨i, rfl⟩) hne hinj hstair hmono

/-- **Lemma 5.4 (`wronk`), strengthened unshifted form**, exactly as stated in
`LandauSiegel/Theorem5_2.lean`. -/
theorem lemma_5_4_strong {k : Type*} [Field k] [CharZero k] {m d : ℕ}
    (f : Fin m → Polynomial k) (z : Fin m → k)
    (hf : ∀ i, f i ≠ 0) (hdeg : ∀ i, (f i).natDegree ≤ d)
    (hz : Function.Injective z) :
    (∑ i : Fin m, (Polynomial.rootMultiplicity (z i) (f i) : ℤ)) ≤
      (Module.finrank k (polySpan f) : ℤ) * (d : ℤ) +
        ((Module.finrank k (polySpan f) : ℤ) - 1) *
          ((m : ℤ) - (Module.finrank k (polySpan f) : ℤ)) := by
  haveI : FiniteDimensional k ↥(polySpan f) := finite_polySpan f
  obtain ⟨g, hspan, hne, hinj, hmono, hstair⟩ :=
    exists_staggered (polySpan f) d (fun p hp => natDegree_le_of_mem_polySpan hdeg hp)
  exact lemma_5_4_strong_of_staircase' f z hf hdeg hz g
    (fun i => by rw [hspan]; exact Submodule.subset_span ⟨i, rfl⟩) hne hinj hstair hmono

end LS
