/-
Copyright (c) 2025.  All rights reserved.
Released under Apache 2.0 license.

# The lattice-counting layer of Lemma 5.3 (`lattice`) of
  Blomer–Green–Pascadi–Pratt–Silberman–Tao, "The log-product formula method and
  Landau–Siegel zeros", §5 (`sec3-no-siegel`).

This file is *only* the combinatorial/geometry-of-numbers layer of Lemma 5.3.
It contains no number-field, no $L$-function and no Wronskian material, so it can
be used in the proof of Theorem 5.2 (`thm:landau`) with no
extra hypotheses.

## Setting of the paper

The paper fixes a fundamental discriminant `D`, a natural number `N ≥ |D|^{1/2}`,
a real `p₀ ≥ 1` and an integer `L ≥ 1`, and considers the *discrete triangle*

  Ω := { (r,s) ∈ ℤ_+² : r + p₀ s < N }        (eq. `Omega-def`),

enumerated arbitrarily as `(r_j, s_j)`, `j = 1,…,J`, where `J := |Ω|`.

Lemma 5.3 (`lattice`) asserts

  N²/(2p₀) ≤ J ≤ (N+p₀+1)²/(2p₀)                                     (j-bound)
  ∑_{j=1}^J (r_j + 1/2) ≥ N³/(6p₀)                                   (rj-bound)
  ∑_{j=1}^J (s_j - 1/2) ≤ N³/(6p₀²) + N²/(2p₀²)                      (sj-bound)

## Encoding decisions (see `AUDIT.md` for the evidence)

* `ℤ_+ = ℕ` here, i.e. `0 ∈ ℤ_+`.  This is forced: with the other reading
  (`r, s ≥ 1`) the first and second bounds of Lemma 5.3 are *false* — e.g.
  `N = 2, p₀ = 1` gives `J = 1 < 2 = N²/(2p₀)` (numerically verified, and
  recorded in `AUDIT.md`).  `Omega` below is therefore the correct encoding.
* `Omega` is cut out of the finite box `range N ×ˢ range N`; the truncation is
  faithful as soon as `1 ≤ p₀` (hypothesis `hp0` below), because then
  `r + p₀ s < N` already forces `r < N` and `s < N`.  Use `mem_Omega`.
* `p₀` is a real number (the paper sets `p₀ = C₀ log N`, `C₀ = 13/2`), `N` is a
  natural number, and all cardinalities are `ℕ`-valued but compared in `ℝ`;
  the coercion is made explicit.
* The paper's sums `∑_{j=1}^J` are order-independent, so they are encoded as
  `Finset.sum` over `Omega`; no enumeration of `Ω` is needed anywhere.
-/

module

public import Mathlib

@[expose] public section

namespace LandauSiegel.Lattice

open Finset

/-! ### The discrete triangle `Ω` -/

/-- The discrete triangle `Ω = {(r,s) ∈ ℤ_+² : r + p₀ s < N}` of eq.
`Omega-def`, as a finite set of pairs of natural numbers.  `ℤ_+` is read as `ℕ`
(i.e. `0` included), which is the only reading consistent with Lemma 5.3. -/
noncomputable def Omega (N : ℕ) (p0 : ℝ) : Finset (ℕ × ℕ) :=
  (range N ×ˢ range N).filter fun p => (p.1 : ℝ) + p0 * (p.2 : ℝ) < (N : ℝ)

@[simp] lemma mem_Omega_iff {N : ℕ} {p0 : ℝ} {p : ℕ × ℕ} :
    p ∈ Omega N p0 ↔ p.1 < N ∧ p.2 < N ∧ (p.1 : ℝ) + p0 * (p.2 : ℝ) < (N : ℝ) := by
  simp only [Omega, mem_filter, mem_product, mem_range, and_assoc]

/-- Unfolding membership without the box truncation: this is the paper's
`Ω`, for `p₀ ≥ 1`. -/
lemma mem_Omega {N : ℕ} {p0 : ℝ} (hp0 : 1 ≤ p0) (p : ℕ × ℕ) :
    p ∈ Omega N p0 ↔ (p.1 : ℝ) + p0 * (p.2 : ℝ) < (N : ℝ) := by
  rw [mem_Omega_iff]
  constructor
  · intro h; exact h.2.2
  · intro h
    have h0 : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
    have h1 : (p.2 : ℝ) ≤ p0 * (p.2 : ℝ) := by nlinarith
    have hr : (p.1 : ℝ) < (N : ℝ) := by linarith
    have hs : (p.2 : ℝ) < (N : ℝ) := by linarith
    exact ⟨by exact_mod_cast hr, by exact_mod_cast hs, h⟩

/-- `Ω` is a "staircase": it is closed under decreasing both coordinates.  This
is the property used in the paper's picture (`fig:omega`) and is what makes the
column counts monotonically decreasing. -/
lemma Omega_downward {N : ℕ} {p0 : ℝ} (hp0 : 1 ≤ p0) {p q : ℕ × ℕ}
    (hp : p ∈ Omega N p0) (h1 : q.1 ≤ p.1) (h2 : q.2 ≤ p.2) : q ∈ Omega N p0 := by
  rw [mem_Omega hp0] at hp ⊢
  have : (q.1 : ℝ) + p0 * (q.2 : ℝ) ≤ (p.1 : ℝ) + p0 * (p.2 : ℝ) := by
    have : (q.1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast h1
    have : (q.2 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast h2
    nlinarith [Nat.cast_nonneg (α := ℝ) q.1, Nat.cast_nonneg (α := ℝ) q.2]
  linarith

/-! ### Column counts

For a fixed second coordinate `s`, the number of `r` with `(r,s) ∈ Ω` is
`⌈N - p₀ s⌉₊`.  This is the single combinatorial input for all of Lemma 5.3.
-/

/-- The number of `r ∈ ℤ_+` with `r + p₀ s < N`, i.e. `⌈N - p₀ s⌉₊`. -/
noncomputable def colCard (N : ℕ) (p0 : ℝ) (s : ℕ) : ℕ := ⌈(N : ℝ) - p0 * (s : ℝ)⌉₊

lemma colCard_eq_zero {N s : ℕ} {p0 : ℝ} (h : (N : ℝ) ≤ p0 * (s : ℝ)) :
    colCard N p0 s = 0 := by
  rw [colCard, Nat.ceil_eq_zero]; linarith

/-- The `s`-th column of `Ω` really is `{0, …, colCard s - 1}`. -/
lemma filter_col_eq_colCard {N s : ℕ} {p0 : ℝ} (hp0 : 1 ≤ p0) (_hs : s < N) :
    (Finset.filter (fun r : ℕ => (r : ℝ) + p0 * (s : ℝ) < (N : ℝ)) (range N))
      = range (colCard N p0 s) := by
  ext r
  rw [mem_filter, mem_range, mem_range]
  constructor
  · rintro ⟨-, h⟩
    exact Nat.lt_ceil.mpr (by linarith)
  · intro h
    have h1 : (r : ℝ) < (N : ℝ) - p0 * (s : ℝ) := Nat.lt_ceil.mp h
    have hc : colCard N p0 s ≤ N := by
      rw [colCard, Nat.ceil_le]
      nlinarith [Nat.cast_nonneg (α := ℝ) s, hp0]
    refine ⟨lt_of_lt_of_le ?_ hc, by linarith⟩
    exact_mod_cast h

/-! ### The counting quantities `J`, `∑ (r_j + 1/2)`, `∑ (s_j - 1/2)` -/

/-- `J = |Ω|`. -/
noncomputable def J (N : ℕ) (p0 : ℝ) : ℕ := (Omega N p0).card

/-- `∑_{j=1}^J (r_j + 1/2)`. -/
noncomputable def rSum (N : ℕ) (p0 : ℝ) : ℝ :=
  ∑ p ∈ Omega N p0, ((p.1 : ℝ) + 1 / 2)

/-- `∑_{j=1}^J (s_j - 1/2)`. -/
noncomputable def sSum (N : ℕ) (p0 : ℝ) : ℝ :=
  ∑ p ∈ Omega N p0, ((p.2 : ℝ) - 1 / 2)

/-! ### Decomposition into columns -/

/-- `J = ∑_{s<N} colCard s`. -/
theorem J_eq_sum_colCard {N : ℕ} {p0 : ℝ} (hp0 : 1 ≤ p0) :
    J N p0 = ∑ s ∈ range N, colCard N p0 s := by
  rw [J, Omega, card_eq_sum_ones, sum_filter, sum_product, Finset.sum_comm]
  refine sum_congr rfl fun s hs => ?_
  dsimp only
  rw [← card_filter, filter_col_eq_colCard hp0 (mem_range.mp hs)]
  simp

/-- A single column: `∑_{r < c} (r + 1/2) = c²/2`. -/
lemma sum_col_r (c : ℕ) :
    ∑ r ∈ range c, ((r : ℝ) + 1 / 2) = (c : ℝ) ^ 2 / 2 := by
  induction c with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- A single column: `∑_{r < c} (s - 1/2) = c * (s - 1/2)`. -/
lemma sum_col_s (c s : ℕ) :
    ∑ _r ∈ range c, ((s : ℝ) - 1 / 2) = (c : ℝ) * ((s : ℝ) - 1 / 2) := by
  simp [sum_const, nsmul_eq_mul, mul_sub]

/-- `∑_{j} (r_j + 1/2) = ∑_{s<N} (colCard s)²/2`. -/
theorem rSum_eq {N : ℕ} {p0 : ℝ} (hp0 : 1 ≤ p0) :
    rSum N p0 = ∑ s ∈ range N, (colCard N p0 s : ℝ) ^ 2 / 2 := by
  rw [rSum, Omega, sum_filter, sum_product, Finset.sum_comm]
  refine sum_congr rfl fun s hs => ?_
  dsimp only
  rw [← sum_filter, filter_col_eq_colCard hp0 (mem_range.mp hs), sum_col_r]

/-- `∑_{j} (s_j - 1/2) = ∑_{s<N} (s - 1/2) * colCard s`. -/
theorem sSum_eq {N : ℕ} {p0 : ℝ} (hp0 : 1 ≤ p0) :
    sSum N p0 = ∑ s ∈ range N, ((s : ℝ) - 1 / 2) * (colCard N p0 s : ℝ) := by
  rw [sSum, Omega, sum_filter, sum_product, Finset.sum_comm]
  refine sum_congr rfl fun s hs => ?_
  dsimp only
  rw [← sum_filter, filter_col_eq_colCard hp0 (mem_range.mp hs), sum_col_s, mul_comm]

/-! ### Degree consequences for the monomials `P_j(z,w) = z^{r_j} w^{s_j}` -/

/-- For `(r,s) ∈ Ω`, the total degree satisfies `r + s < N`, so that
`P_j(z,w) = z^{r_j} w^{s_j}` has total degree `< N` (paper, just after
`Omega-def`).  Uses `p₀ ≥ 1`. -/
lemma fst_add_snd_lt {N : ℕ} {p0 : ℝ} (hp0 : 1 ≤ p0) {p : ℕ × ℕ}
    (hp : p ∈ Omega N p0) : (p.1 : ℝ) + (p.2 : ℝ) < (N : ℝ) := by
  have h := (mem_Omega hp0 p).mp hp
  have h2 : (p.2 : ℝ) ≤ p0 * (p.2 : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) p.2]
  linarith

/-- For `(r,s) ∈ Ω`, `p₀ * s < N`, so that `P_j` has `w`-degree `< N/p₀`. -/
lemma p0_mul_snd_lt {N : ℕ} {p0 : ℝ} (hp0 : 1 ≤ p0) {p : ℕ × ℕ}
    (hp : p ∈ Omega N p0) : p0 * (p.2 : ℝ) < (N : ℝ) := by
  have h := (mem_Omega hp0 p).mp hp
  have : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
  linarith

/-! ### The number `M` of non-empty columns and the scalar core of Lemma 5.3 -/

section ScalarCore

variable {N : ℕ} {p0 : ℝ}

lemma sum_range_id_real (n : ℕ) :
    ∑ i ∈ range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_range_sq_real (n : ℕ) :
    ∑ i ∈ range n, (i : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

/-- `M := ⌈N/p₀⌉₊`, the number of non-empty columns of `Ω` (those `s` with
`p₀ s < N`). -/
noncomputable def M (N : ℕ) (p0 : ℝ) : ℕ := ⌈(N : ℝ) / p0⌉₊

/-- `N ≤ p₀ M`. -/
lemma le_p0_mul_M (hp0 : 0 < p0) : (N : ℝ) ≤ p0 * (M N p0 : ℝ) := by
  have h : (N : ℝ) / p0 ≤ (M N p0 : ℝ) := Nat.le_ceil _
  rw [div_le_iff₀ hp0] at h
  linarith

/-- `p₀ M < N + p₀`. -/
lemma p0_mul_M_lt (hp0 : 0 < p0) : p0 * (M N p0 : ℝ) < (N : ℝ) + p0 := by
  have h : (M N p0 : ℝ) < (N : ℝ) / p0 + 1 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (N : ℝ) / p0 by positivity)
    simpa [M] using this
  have h' := mul_lt_mul_of_pos_left h hp0
  have h2 : p0 * ((N : ℝ) / p0 + 1) = (N : ℝ) + p0 := by
    field_simp
  linarith

/-- `M ≤ N` when `p₀ ≥ 1`, so the columns of `Ω` are among the rows of the
ambient box. -/
lemma M_le_N (hp0 : 1 ≤ p0) : M N p0 ≤ N := by
  rw [M, Nat.ceil_le]
  rw [div_le_iff₀ (by linarith)]
  nlinarith [Nat.cast_nonneg (α := ℝ) N]

/-- Columns `s ≥ M` of `Ω` are empty. -/
lemma colCard_eq_zero_of_M_le (hp0 : 1 ≤ p0) {s : ℕ} (hs : M N p0 ≤ s) :
    colCard N p0 s = 0 := by
  apply colCard_eq_zero
  have h1 := le_p0_mul_M (N := N) (p0 := p0) (by linarith : (0:ℝ) < p0)
  have hc : (M N p0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have h2 : p0 * (M N p0 : ℝ) ≤ p0 * (s : ℝ) := by nlinarith
  linarith

/-- `p₀ s ≤ N` for the non-empty columns, i.e. `N - p₀ s ≥ 0` there. -/
lemma p0_mul_lt_of_lt_M (hp0 : 0 < p0) {s : ℕ} (hs : s < M N p0) :
    p0 * (s : ℝ) < (N : ℝ) := by
  have h := p0_mul_M_lt (N := N) (p0 := p0) hp0
  have : (s : ℝ) ≤ (M N p0 : ℝ) - 1 := by
    have : s + 1 ≤ M N p0 := hs
    have : (s : ℝ) + 1 ≤ (M N p0 : ℝ) := by exact_mod_cast this
    linarith
  nlinarith

/-- Arithmetic core of `j-bound` (lower half): if `N ≤ p₀ M < N + p₀` then
`M N - p₀ M(M-1)/2 ≥ N²/(2p₀)`.  (Indeed the difference is `A(p₀-A)/(2p₀)`
with `A = p₀M - N ∈ [0,p₀)`.) -/
lemma j_lower_core (hp0 : 1 ≤ p0) (h1 : (N : ℝ) ≤ p0 * (M N p0 : ℝ))
    (h2 : p0 * (M N p0 : ℝ) < (N : ℝ) + p0) :
    (N : ℝ) ^ 2 / (2 * p0) ≤
      (M N p0 : ℝ) * (N : ℝ) - p0 * ((M N p0 : ℝ) * ((M N p0 : ℝ) - 1) / 2) := by
  have hp : (0 : ℝ) < p0 := by linarith
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * p0)]
  nlinarith [h1, h2, mul_nonneg (mul_nonneg (le_of_lt (show (0:ℝ) < p0 by linarith)) (le_refl (0:ℝ))) le_rfl]

/-- Arithmetic core of `j-bound` (upper half). -/
lemma j_upper_core (hp0 : 1 ≤ p0) (h1 : (N : ℝ) ≤ p0 * (M N p0 : ℝ))
    (h2 : p0 * (M N p0 : ℝ) < (N : ℝ) + p0) :
    (M N p0 : ℝ) * ((N : ℝ) + 1) -
        p0 * ((M N p0 : ℝ) * ((M N p0 : ℝ) - 1) / 2) ≤
      ((N : ℝ) + p0 + 1) ^ 2 / (2 * p0) := by
  have hp : (0 : ℝ) < p0 := by linarith
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * p0)]
  nlinarith [h1, h2]

/-- Arithmetic core of `rj-bound`: the exact column sum of `(N - p₀ s)²`
dominates `N³/(3p₀)`.  (Reduction: `colCard ≥ N - p₀ s ≥ 0`, so
`colCard²/2 ≥ (N-p₀s)²/2`.)  Numerically verified; the certificate is
`3p₀ ∑_{s<M}(N-p₀s)² - N³ = (2A³ - 3A²p₀ + A p₀² + 3N²p₀ + N p₀²)/2` with
`A = p₀M - N ∈ [0, p₀)`, and `|A(2A-p₀)(A-p₀)| ≤ p₀³`. -/
lemma rSum_core (hp0 : 1 ≤ p0) (_hN : 1 ≤ N)
    (h1 : (N : ℝ) ≤ p0 * (M N p0 : ℝ)) (h2 : p0 * (M N p0 : ℝ) < (N : ℝ) + p0) :
    (N : ℝ) ^ 3 / (6 * p0) ≤
      ∑ s ∈ range (M N p0), ((N : ℝ) - p0 * (s : ℝ)) ^ 2 / 2 := by
  have hp : (0 : ℝ) < p0 := by linarith
  have hsq : ∑ s ∈ range (M N p0), ((N : ℝ) - p0 * (s : ℝ)) ^ 2
      = (M N p0 : ℝ) * (N : ℝ) ^ 2 - 2 * (N : ℝ) * p0 * ((M N p0 : ℝ) * ((M N p0 : ℝ) - 1) / 2)
        + p0 ^ 2 * ((M N p0 : ℝ) * ((M N p0 : ℝ) - 1) * (2 * (M N p0 : ℝ) - 1) / 6) := by
    have : ∀ s : ℕ, ((N : ℝ) - p0 * (s : ℝ)) ^ 2
        = (N : ℝ) ^ 2 - 2 * (N : ℝ) * p0 * (s : ℝ) + p0 ^ 2 * (s : ℝ) ^ 2 := fun s => by ring
    simp only [this]
    rw [sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum,
      ← mul_sum, sum_range_id_real, sum_range_sq_real]
  rw [← Finset.sum_div, hsq, div_le_iff₀ (by positivity : (0:ℝ) < 6 * p0)]
  let A : ℝ := p0 * (M N p0 : ℝ) - (N : ℝ)
  have hA0 : 0 ≤ A := by dsimp [A]; linarith
  have hAp : A < p0 := by dsimp [A]; linarith
  by_cases hpn : p0 ≤ (N : ℝ)
  · have hs : p0 ^ 2 ≤ (N : ℝ) ^ 2 :=
      (sq_le_sq₀ hp.le (hp.le.trans hpn)).2 hpn
    have hpcube : p0 ^ 3 ≤ (N : ℝ) ^ 2 * p0 := calc
      p0 ^ 3 = p0 * p0 ^ 2 := by ring
      _ ≤ p0 * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hs hp.le
      _ = (N : ℝ) ^ 2 * p0 := by ring
    have hAA : |A| ≤ p0 := by rw [abs_of_nonneg hA0]; linarith
    have hA2 : |2 * A - p0| ≤ p0 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hAm : |A - p0| ≤ p0 := abs_le.mpr ⟨by linarith, by linarith⟩
    have habs : |A * (2 * A - p0) * (A - p0)| ≤ p0 ^ 3 := by
      rw [abs_mul, abs_mul]
      calc
        |A| * |2 * A - p0| * |A - p0| ≤ p0 * p0 * p0 := by
          exact mul_le_mul
            (mul_le_mul hAA hA2 (abs_nonneg _) (by positivity))
            hAm (abs_nonneg _) (by positivity)
        _ = p0 ^ 3 := by ring
    have hB := (abs_le.mp habs).1
    have hcert :
        3 * p0 * ((M N p0 : ℝ) * (N : ℝ) ^ 2 -
          2 * (N : ℝ) * p0 * ((M N p0 : ℝ) * ((M N p0 : ℝ) - 1) / 2) +
          p0 ^ 2 * ((M N p0 : ℝ) * ((M N p0 : ℝ) - 1) *
            (2 * (M N p0 : ℝ) - 1) / 6)) - (N : ℝ) ^ 3 =
          (2 * A ^ 3 - 3 * A ^ 2 * p0 + A * p0 ^ 2 +
            3 * (N : ℝ) ^ 2 * p0 + (N : ℝ) * p0 ^ 2) / 2 := by
      dsimp [A]
      ring
    nlinarith [sq_nonneg ((N : ℝ) * p0)]
  · have hnp : (N : ℝ) < p0 := lt_of_not_ge hpn
    have hMpos : 0 < M N p0 := by
      by_contra h
      have hzero : M N p0 = 0 := by omega
      rw [hzero] at h1
      norm_num at h1
      have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      linarith
    have hlt : p0 * (M N p0 : ℝ) < p0 * 2 := by nlinarith
    have hMltR : (M N p0 : ℝ) < 2 := lt_of_mul_lt_mul_left hlt hp.le
    have hMlt : M N p0 < 2 := by exact_mod_cast hMltR
    have hM1 : M N p0 = 1 := by omega
    rw [hM1]
    norm_num
    have hsquare : 0 ≤ (N : ℝ) ^ 2 * (p0 - (N : ℝ)) :=
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hnp.le)
    nlinarith [mul_nonneg (sq_nonneg ((N : ℝ))) hp.le]

/-- Arithmetic core of `sj-bound`: the exact column sum of `(s - 1/2)(N+1-p₀s)`
over the non-empty columns `1 ≤ s < M`.  (Reduction: `colCard ≤ N+1-p₀ s` and
`s - 1/2 ≥ 0` for `s ≥ 1`; the `s = 0` term is `≤ 0` and is dropped.) -/
lemma sSum_core (hp0 : 1 ≤ p0) (_hN : 1 ≤ N)
    (h1 : (N : ℝ) ≤ p0 * (M N p0 : ℝ)) (h2 : p0 * (M N p0 : ℝ) < (N : ℝ) + p0) :
    ∑ s ∈ Finset.Ico 1 (M N p0), ((s : ℝ) - 1 / 2) * ((N : ℝ) + 1 - p0 * (s : ℝ))
      ≤ (N : ℝ) ^ 3 / (6 * p0 ^ 2) + (N : ℝ) ^ 2 / (2 * p0 ^ 2) := by
  have hp : (0 : ℝ) < p0 := by linarith
  have hn : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hMpos : 0 < M N p0 := by
    by_contra h
    have hzero : M N p0 = 0 := by omega
    rw [hzero] at h1
    norm_num at h1
    linarith
  by_cases hM1 : M N p0 = 1
  · rw [hM1]
    simp only [Finset.Ico_self, Finset.sum_empty]
    positivity
  · have hM2 : 2 ≤ M N p0 := by omega
    have hMnat : 1 ≤ M N p0 := by omega
    have hpn : p0 ≤ (N : ℝ) := by
      by_contra h
      have hnp : (N : ℝ) < p0 := lt_of_not_ge h
      have hlt : p0 * (M N p0 : ℝ) < p0 * 2 := by nlinarith
      have hMltR : (M N p0 : ℝ) < 2 := lt_of_mul_lt_mul_left hlt hp.le
      have hMlt : M N p0 < 2 := by exact_mod_cast hMltR
      omega
    have hsum (c : ℝ) :
        ∑ s ∈ Finset.Ico 1 (M N p0), ((s : ℝ) - 1 / 2) * (c - p0 * (s : ℝ)) =
          ((M N p0 : ℝ) - 1) ^ 2 / 2 * c -
            p0 * ((M N p0 : ℝ) * ((M N p0 : ℝ) - 1) *
              (4 * (M N p0 : ℝ) - 5) / 12) := by
      have hterm : ∀ s : ℕ, ((s : ℝ) - 1 / 2) * (c - p0 * (s : ℝ)) =
          (c + p0 / 2) * (s : ℝ) - p0 * (s : ℝ) ^ 2 - c / 2 := fun s => by ring
      simp only [sum_Ico_eq_sub _ hMnat, hterm, sum_sub_distrib, ← mul_sum,
        sum_const, card_range, nsmul_eq_mul, sum_range_id_real, sum_range_sq_real]
      push_cast
      ring
    have hE0 := hsum (N : ℝ)
    have hE := hsum ((N : ℝ) + 1)
    let A : ℝ := p0 * (M N p0 : ℝ) - (N : ℝ)
    have hA0 : 0 ≤ A := by dsimp [A]; linarith
    have hfac : 0 ≤ 6 * A ^ 2 - 6 * A * p0 + 3 * (N : ℝ) * p0 + 2 * p0 ^ 2 := by
      nlinarith [sq_nonneg (2 * A - p0), mul_nonneg hn.le hp.le, sq_nonneg p0]
    have hpos1 : 0 ≤ A * (2 * A - p0) ^ 2 := mul_nonneg hA0 (sq_nonneg _)
    have hpos2 : 0 ≤ p0 * (p0 - A) ^ 2 := mul_nonneg hp.le (sq_nonneg _)
    have hpos3 : 0 ≤ ((N : ℝ) - p0) *
        (6 * A ^ 2 - 6 * A * p0 + 3 * (N : ℝ) * p0 + 2 * p0 ^ 2) :=
      mul_nonneg (sub_nonneg.mpr hpn) hfac
    have hcert :
        (N : ℝ) ^ 3 - 6 * p0 ^ 2 *
          (((M N p0 : ℝ) - 1) ^ 2 / 2 * (N : ℝ) -
            p0 * ((M N p0 : ℝ) * ((M N p0 : ℝ) - 1) *
              (4 * (M N p0 : ℝ) - 5) / 12)) =
          (p0 ^ 3 + A * (2 * A - p0) ^ 2 + p0 * (p0 - A) ^ 2 +
            ((N : ℝ) - p0) *
              (6 * A ^ 2 - 6 * A * p0 + 3 * (N : ℝ) * p0 + 2 * p0 ^ 2)) / 2 := by
      dsimp [A]
      ring
    have hmain :
        ((M N p0 : ℝ) - 1) ^ 2 / 2 * (N : ℝ) -
            p0 * ((M N p0 : ℝ) * ((M N p0 : ℝ) - 1) *
              (4 * (M N p0 : ℝ) - 5) / 12) ≤ (N : ℝ) ^ 3 / (6 * p0 ^ 2) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 6 * p0 ^ 2)]
      nlinarith [pow_pos hp 3]
    have hMUpper : p0 * ((M N p0 : ℝ) - 1) < (N : ℝ) := by nlinarith
    have hmnonneg : 0 ≤ (M N p0 : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (M N p0 : ℝ) := by exact_mod_cast hMnat
      linarith
    have hsquare : (p0 * ((M N p0 : ℝ) - 1)) * (p0 * ((M N p0 : ℝ) - 1)) ≤
        (N : ℝ) * (N : ℝ) :=
      mul_self_le_mul_self (mul_nonneg hp.le hmnonneg) hMUpper.le
    have hcor : ((M N p0 : ℝ) - 1) ^ 2 / 2 ≤ (N : ℝ) ^ 2 / (2 * p0 ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity : (0 : ℝ) < 2 * p0 ^ 2)]
      nlinarith
    calc
      ∑ s ∈ Finset.Ico 1 (M N p0), ((s : ℝ) - 1 / 2) * ((N : ℝ) + 1 - p0 * (s : ℝ)) =
          (((M N p0 : ℝ) - 1) ^ 2 / 2 * (N : ℝ) -
            p0 * ((M N p0 : ℝ) * ((M N p0 : ℝ) - 1) *
              (4 * (M N p0 : ℝ) - 5) / 12)) + ((M N p0 : ℝ) - 1) ^ 2 / 2 := by
        rw [hE]
        ring
      _ ≤ (N : ℝ) ^ 3 / (6 * p0 ^ 2) + (N : ℝ) ^ 2 / (2 * p0 ^ 2) :=
        add_le_add hmain hcor

end ScalarCore

/-! ### Lemma 5.3 itself -/

/-- Lemma 5.3 (`lattice`), first estimate (`j-bound`):
`N²/(2p₀) ≤ J ≤ (N+p₀+1)²/(2p₀)`.

The paper states it without hypotheses on `N` and `p₀`; we add `1 ≤ N` (always
true in §5, where `N ≥ |D|^{1/2}` and `|D| ≥ 3`) and `1 ≤ p₀` (stated in §5:
"We let `p₀ ≥ 1` be a real number").  Both hypotheses are needed for the
*proof* used here; the statements themselves are true for `0 < p₀` and `N ≥ 1`. -/
theorem j_bound {N : ℕ} {p0 : ℝ} (hN : 1 ≤ N) (hp0 : 1 ≤ p0) :
    (N : ℝ) ^ 2 / (2 * p0) ≤ (J N p0 : ℝ) ∧
      (J N p0 : ℝ) ≤ ((N : ℝ) + p0 + 1) ^ 2 / (2 * p0) := by
  have hp : (0 : ℝ) < p0 := by linarith
  have h1 := le_p0_mul_M (N := N) (p0 := p0) hp
  have h2 := p0_mul_M_lt (N := N) (p0 := p0) hp
  -- all columns beyond `M` are empty
  have hsplit : J N p0 = ∑ s ∈ range (M N p0), colCard N p0 s := by
    rw [J_eq_sum_colCard hp0]
    refine (sum_subset ?_ ?_).symm
    · exact range_subset_range.mpr (M_le_N hp0)
    · intro x hx hxn
      rw [mem_range] at hx hxn
      exact colCard_eq_zero_of_M_le hp0 (by omega)
  have hclosed : ∀ c : ℝ,
      ∑ s ∈ range (M N p0), (c - p0 * (s : ℝ))
        = (M N p0 : ℝ) * c - p0 * ((M N p0 : ℝ) * ((M N p0 : ℝ) - 1) / 2) := by
    intro c
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, sum_range_id_real]
  constructor
  · rw [hsplit]
    have hle : ∑ s ∈ range (M N p0), ((N : ℝ) - p0 * (s : ℝ))
        ≤ ∑ s ∈ range (M N p0), (colCard N p0 s : ℝ) :=
      sum_le_sum fun s _ => Nat.le_ceil _
    rw [hclosed] at hle
    push_cast
    linarith [j_lower_core (N := N) (p0 := p0) hp0 h1 h2]
  · rw [hsplit]
    have hle : ∑ s ∈ range (M N p0), (colCard N p0 s : ℝ)
        ≤ ∑ s ∈ range (M N p0), (((N : ℝ) + 1) - p0 * (s : ℝ)) := by
      refine sum_le_sum fun s hs => ?_
      have hsM : s < M N p0 := mem_range.mp hs
      have hge : (0 : ℝ) ≤ (N : ℝ) - p0 * (s : ℝ) := by
        linarith [p0_mul_lt_of_lt_M (N := N) (p0 := p0) hp hsM]
      have hlt := Nat.ceil_lt_add_one hge
      have : (colCard N p0 s : ℝ) < (N : ℝ) - p0 * (s : ℝ) + 1 := hlt
      linarith
    rw [hclosed] at hle
    push_cast
    linarith [j_upper_core (N := N) (p0 := p0) hp0 h1 h2]

/-- Lemma 5.3 (`lattice`), second estimate (`rj-bound`):
`∑_{j=1}^J (r_j + 1/2) ≥ N³/(6p₀)`. -/
theorem rSum_bound {N : ℕ} {p0 : ℝ} (hN : 1 ≤ N) (hp0 : 1 ≤ p0) :
    (N : ℝ) ^ 3 / (6 * p0) ≤ rSum N p0 := by
  have hp : (0 : ℝ) < p0 := by linarith
  rw [rSum_eq hp0]
  -- discard the empty columns `s ≥ M`
  have hsplit : ∑ s ∈ range N, (colCard N p0 s : ℝ) ^ 2 / 2
      = ∑ s ∈ range (M N p0), (colCard N p0 s : ℝ) ^ 2 / 2 := by
    refine (sum_subset ?_ ?_).symm
    · exact range_subset_range.mpr (M_le_N hp0)
    · intro x hx hxn
      rw [mem_range] at hx hxn
      rw [colCard_eq_zero_of_M_le hp0 (by omega)]
      norm_num
  rw [hsplit]
  refine le_trans (rSum_core (N := N) (p0 := p0) hp0 hN
    (le_p0_mul_M (N := N) (p0 := p0) hp) (p0_mul_M_lt (N := N) (p0 := p0) hp)) ?_
  refine sum_le_sum fun s hs => ?_
  have hsM : s < M N p0 := mem_range.mp hs
  have hge : (0 : ℝ) ≤ (N : ℝ) - p0 * (s : ℝ) := by
    linarith [p0_mul_lt_of_lt_M (N := N) (p0 := p0) hp hsM]
  have hc : (N : ℝ) - p0 * (s : ℝ) ≤ (colCard N p0 s : ℝ) := Nat.le_ceil _
  have : ((N : ℝ) - p0 * (s : ℝ)) ^ 2 ≤ (colCard N p0 s : ℝ) ^ 2 := by nlinarith
  linarith

/-- Lemma 5.3 (`lattice`), third estimate (`sj-bound`):
`∑_{j=1}^J (s_j - 1/2) ≤ N³/(6p₀²) + N²/(2p₀²)`. -/
theorem sSum_bound {N : ℕ} {p0 : ℝ} (hN : 1 ≤ N) (hp0 : 1 ≤ p0) :
    sSum N p0 ≤ (N : ℝ) ^ 3 / (6 * p0 ^ 2) + (N : ℝ) ^ 2 / (2 * p0 ^ 2) := by
  have hp : (0 : ℝ) < p0 := by linarith
  have h1 := le_p0_mul_M (N := N) (p0 := p0) hp
  have h2 := p0_mul_M_lt (N := N) (p0 := p0) hp
  have hMpos : 0 < M N p0 := by
    by_contra h
    have hzero : M N p0 = 0 := by omega
    rw [hzero] at h1
    norm_num at h1
    have hn : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    linarith
  rw [sSum_eq hp0]
  have hsplit : ∑ s ∈ range N, ((s : ℝ) - 1 / 2) * (colCard N p0 s : ℝ) =
      ∑ s ∈ range (M N p0), ((s : ℝ) - 1 / 2) * (colCard N p0 s : ℝ) := by
    refine (sum_subset ?_ ?_).symm
    · exact range_subset_range.mpr (M_le_N hp0)
    · intro x hx hxn
      rw [mem_range] at hx hxn
      rw [colCard_eq_zero_of_M_le hp0 (by omega)]
      simp
  rw [hsplit]
  have hrange : range (M N p0) = insert 0 (Finset.Ico 1 (M N p0)) := by
    ext s
    simp only [mem_range, mem_insert, mem_Ico]
    omega
  rw [hrange, sum_insert (by simp)]
  calc
    (((0 : ℕ) : ℝ) - 1 / 2) * (colCard N p0 0 : ℝ) +
        ∑ s ∈ Finset.Ico 1 (M N p0), ((s : ℝ) - 1 / 2) * (colCard N p0 s : ℝ) ≤
        ∑ s ∈ Finset.Ico 1 (M N p0), ((s : ℝ) - 1 / 2) * (colCard N p0 s : ℝ) := by
      have hz : (((0 : ℕ) : ℝ) - 1 / 2) * (colCard N p0 0 : ℝ) ≤ 0 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (colCard N p0 0)]
      linarith
    _ ≤ ∑ s ∈ Finset.Ico 1 (M N p0),
          ((s : ℝ) - 1 / 2) * ((N : ℝ) + 1 - p0 * (s : ℝ)) := by
      refine sum_le_sum fun s hs => ?_
      have hs1 : 1 ≤ s := (mem_Ico.mp hs).1
      have hsM : s < M N p0 := (mem_Ico.mp hs).2
      have hs1R : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
      have hfactor : 0 ≤ (s : ℝ) - 1 / 2 := by linarith
      have hge : 0 ≤ (N : ℝ) - p0 * (s : ℝ) := by
        linarith [p0_mul_lt_of_lt_M (N := N) (p0 := p0) hp hsM]
      have hlt := Nat.ceil_lt_add_one hge
      have hc : (colCard N p0 s : ℝ) ≤ (N : ℝ) + 1 - p0 * (s : ℝ) := by
        dsimp only [colCard]
        linarith
      exact mul_le_mul_of_nonneg_left hc hfactor
    _ ≤ (N : ℝ) ^ 3 / (6 * p0 ^ 2) + (N : ℝ) ^ 2 / (2 * p0 ^ 2) :=
      sSum_core hp0 hN h1 h2

/-- Lemma 5.3 (`lattice`) in the shape in which the paper states it. -/
theorem lemma_lattice {N : ℕ} {p0 : ℝ} (hN : 1 ≤ N) (hp0 : 1 ≤ p0) :
    (N : ℝ) ^ 2 / (2 * p0) ≤ (J N p0 : ℝ) ∧
      (J N p0 : ℝ) ≤ ((N : ℝ) + p0 + 1) ^ 2 / (2 * p0) ∧
      (N : ℝ) ^ 3 / (6 * p0) ≤ rSum N p0 ∧
      sSum N p0 ≤ (N : ℝ) ^ 3 / (6 * p0 ^ 2) + (N : ℝ) ^ 2 / (2 * p0 ^ 2) :=
  ⟨(j_bound hN hp0).1, (j_bound hN hp0).2, rSum_bound hN hp0, sSum_bound hN hp0⟩

end LandauSiegel.Lattice
