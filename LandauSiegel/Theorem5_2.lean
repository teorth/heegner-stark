/-
Theorem 5.2 of

  Blomer--Green--Pascadi--Pratt--Silberman--Tao,
  "The log-product formula method and Landau--Siegel zeros".

The TeX source calls Theorem 5.2 `siegel-explicit`.  The immediately preceding
`thm:landau` is Theorem 5.1, while `lattice`, `wronk`, and `m-no-vanish` are
Lemma 5.3, Lemma 5.4, and Proposition 5.5 respectively.

All prerequisite lemmas and both headline theorems are proved without `sorry`;
definitions are given in full.  No axioms are introduced.
The alternate (resultant) approach to non-vanishing is omitted.

Main proof dependency graph:

* `zbound` feeds `archimedean`;
* `archimedean`, `padic_divisibility`, and `proposition_5_5`, together with the
  Chebyshev/Mertens inputs and the log-product formula, feed `jmix`;
* `lemma_5_3` and `jmix` feed `siegel_char_est`;
* the ceiling-parameter lemmas and `auxiliaryBound_le_mainBound` specialize
  `siegel_char_est` to `theorem_5_2`;
* `lemma_5_4_strong` is the Wronskian input intended for `proposition_5_5`.
-/

module

public import Mathlib
public import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
public import LandauSiegel.Wronk
public import LandauSiegel.Mertens
public import LandauSiegel.Lattice

@[expose] public section

set_option maxHeartbeats 2000000

open scoped BigOperators
open Finset


namespace LandauSiegel

/-! ## Basic arithmetic notation -/

/-- The absolute value of a fundamental discriminant, as a real number. -/
def absD (D : ℤ) : ℝ := |(D : ℝ)|

/-- The elementary definition of a fundamental discriminant used in the paper.
The remainder `%` on `ℤ` is Euclidean, so `(-3) % 4 = 1`. -/
def IsFundamentalDiscriminant (D : ℤ) : Prop :=
  D ≠ 0 ∧ D ≠ 1 ∧
    ((D % 4 = 1 ∧ Squarefree D) ∨
      ∃ m : ℤ, D = 4 * m ∧ (m % 4 = 2 ∨ m % 4 = 3) ∧ Squarefree m)

/-- Fundamental discriminants have absolute value at least three. -/
theorem three_le_absD {D : ℤ} (hD : IsFundamentalDiscriminant D) : 3 ≤ absD D := by
  obtain ⟨h0, h1, hcase⟩ := hD
  have h3 : (3 : ℤ) ≤ |D| := by
    by_contra hcon
    have h2 : |D| ≤ 2 := by omega
    have hmem : D = -2 ∨ D = -1 ∨ D = 0 ∨ D = 1 ∨ D = 2 := by
      have h' := abs_le.mp h2
      omega
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · rcases hcase with ⟨h, -⟩ | ⟨m, hm, -, -⟩
      · norm_num at h
      · omega
    · rcases hcase with ⟨h, -⟩ | ⟨m, hm, -, -⟩
      · norm_num at h
      · omega
    · exact h0 rfl
    · exact h1 rfl
    · rcases hcase with ⟨h, -⟩ | ⟨m, hm, -, -⟩
      · norm_num at h
      · omega
  calc (3 : ℝ) ≤ ((|D| : ℤ) : ℝ) := by exact_mod_cast h3
    _ = absD D := by simp [absD]

/-- The Kronecker symbol `(D / p)` at a prime `p`.  Away from `p = 2`,
Mathlib's Jacobi symbol is the Legendre symbol.  The separate branch at two is
necessary: `jacobiSym D 2` is `1` for every odd `D`, whereas the Kronecker
symbol is `-1` when `D ≡ 3,5 (mod 8)`. -/
def kroneckerPrime (D : ℤ) (p : ℕ) : ℤ :=
  if p = 2 then
    (if Even D then 0 else if D % 8 = 1 ∨ D % 8 = 7 then 1 else -1)
  else jacobiSym D p

/-- A finite sum over the primes at most `N`. -/
noncomputable def primeSum (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ p ∈ (range (N + 1)).filter Nat.Prime, f p

/-- `∑_{p ≤ N, (D/p) = -1} log p / p`. -/
noncomputable def inertSum (D : ℤ) (N : ℕ) : ℝ :=
  primeSum (fun p ↦ if kroneckerPrime D p = -1 then Real.log p / p else 0) N

/-- The same inert-prime sum with the additional restriction `p₀ ≤ p`. -/
noncomputable def inertSumGe (D : ℤ) (p₀ : ℝ) (N : ℕ) : ℝ :=
  ∑ p ∈ ((range (N + 1)).filter Nat.Prime).filter (fun p : ℕ ↦ p₀ ≤ (p : ℝ)),
    if kroneckerPrime D p = -1 then Real.log p / p else 0

/-- The error function `m(x) = ∑_{p ≤ x} log p / p - log x`. -/
noncomputable def mfun (x : ℝ) : ℝ :=
  primeSum (fun p ↦ Real.log p / p) ⌊x⌋₊ - Real.log x

/-! ### Earlier inputs used in Section 5 -/

/-- Chebyshev's upper estimate, `cheby-thm`, in the form used below. -/
theorem chebyshev_theta (N : ℕ) :
    primeSum (fun p ↦ Real.log p) N ≤ (N : ℝ) * Real.log 4 := by
  have h : primeSum (fun p => Real.log p) N = Chebyshev.theta (N : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_range, primeSum]
  rw [h]
  calc Chebyshev.theta (N : ℝ) ≤ Real.log 4 * (N : ℝ) :=
        Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N)
    _ = (N : ℝ) * Real.log 4 := by ring

/-- The upper Mertens estimate, `mertens-upper`. -/
theorem mertens_upper {N : ℕ} (hN : 1 ≤ N) :
    primeSum (fun p ↦ Real.log p / p) N ≤ Real.log (4 * (N : ℝ)) := by
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h := Mertens.sum_log_prime_div_sub_le hNR
  simp only [Nat.floor_natCast] at h
  calc
    primeSum (fun p ↦ Real.log p / p) N
        = ∑ p ∈ Nat.primesLE N, Real.log p / p := by
          rw [primeSum, ← Nat.primesLE_eq_filter_range]
    _ ≤ Real.log (N : ℝ) + Real.log 4 := by linarith
    _ = Real.log (4 * (N : ℝ)) := by
      rw [Real.log_mul (by norm_num) hNpos.ne']
      ring

/-- Nonnegativity of `log x + m(x)`, used to restore the primes below `p₀`. -/
theorem mfun_add_log_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ Real.log x + mfun x := by
  have h : 0 ≤ primeSum (fun p => Real.log p / p) ⌊x⌋₊ := by
    refine Finset.sum_nonneg fun p hp => ?_
    rw [Finset.mem_filter, Finset.mem_range] at hp
    have h2 : (2 : ℕ) ≤ p := hp.2.two_le
    have h1 : (1 : ℝ) ≤ (p : ℝ) := by
      have : (1 : ℕ) ≤ p := le_trans (by norm_num) h2
      exact_mod_cast this
    exact div_nonneg (Real.log_nonneg h1) (by positivity)
  simp only [mfun]
  linarith

/-- Upper Mertens bound for `mfun`: `m(x) = ∑_{p ≤ x} log p / p - log x` is at
most `log 4`.  This is the sharp form of `mertens-upper` needed to handle the
term `log p₀ + mfun p₀` in `siegel-char-est`. -/
theorem mfun_le_log4 {x : ℝ} (hx : 1 ≤ x) : mfun x ≤ Real.log 4 := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hfloor : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hm := mertens_upper (N := ⌊x⌋₊) hfloor
  have hfl : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le (le_of_lt hxpos)
  have hstep : primeSum (fun p => Real.log p / p) ⌊x⌋₊ ≤ Real.log (4 * x) := by
    refine le_trans hm (Real.log_le_log (by positivity) ?_)
    nlinarith
  have hlog : Real.log (4 * x) - Real.log x = Real.log 4 := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hxpos)]
    ring
  simp only [mfun]
  linarith

/-- Removing the restriction `p₀ ≤ p` costs at most `log p₀ + m(p₀)`, the sum of
`log p / p` over the primes below `p₀`.  This is the bridge needed to pass from
equation `jmix` (which involves `inertSumGe`) to equation `siegel-char-est`
(which involves `inertSum` and carries the term `log p₀ + mfun p₀`). -/
theorem inertSum_le_inertSumGe_add {D : ℤ} {N : ℕ} {p₀ : ℝ} :
    inertSum D N ≤ inertSumGe D p₀ N + (mfun p₀ + Real.log p₀) := by
  classical
  set s := (range (N + 1)).filter Nat.Prime with hs
  have hi : inertSum D N = ∑ p ∈ s, (if kroneckerPrime D p = -1 then Real.log p / p else 0) := by
    simp only [inertSum, primeSum, hs]
  have hge : inertSumGe D p₀ N
      = ∑ p ∈ s.filter (fun p : ℕ => p₀ ≤ (p : ℝ)),
          (if kroneckerPrime D p = -1 then Real.log p / p else 0) := by
    simp only [inertSumGe, hs]
  have hsplit := Finset.sum_filter_add_sum_filter_not s (fun p : ℕ => p₀ ≤ (p : ℝ))
    (f := fun p => if kroneckerPrime D p = -1 then Real.log p / p else 0)
  have hB : ∑ p ∈ s.filter (fun p : ℕ => ¬ (p₀ ≤ (p : ℝ))),
        (if kroneckerPrime D p = -1 then Real.log p / p else 0)
      ≤ primeSum (fun p => Real.log p / p) ⌊p₀⌋₊ := by
    have h1 : ∑ p ∈ s.filter (fun p : ℕ => ¬ (p₀ ≤ (p : ℝ))),
          (if kroneckerPrime D p = -1 then Real.log p / p else 0)
        ≤ ∑ p ∈ s.filter (fun p : ℕ => ¬ (p₀ ≤ (p : ℝ))), Real.log p / p := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpp : p.Prime := by
        rw [Finset.mem_filter, hs, Finset.mem_filter] at hp
        exact hp.1.2
      split_ifs with h
      · exact le_rfl
      · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpp.one_le)) (by positivity)
    refine le_trans h1 ?_
    have hsub : s.filter (fun p : ℕ => ¬ (p₀ ≤ (p : ℝ)))
        ⊆ (range (⌊p₀⌋₊ + 1)).filter Nat.Prime := by
      intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨hps, hlt⟩ := hp
      rw [Finset.mem_filter] at hps
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, hps.2⟩
      have hple : (p : ℝ) ≤ p₀ := by
        have : (p : ℝ) < p₀ := not_le.mp hlt
        linarith
      have := Nat.le_floor hple
      omega
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
    intro p hp _
    rw [Finset.mem_filter] at hp
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp.2.one_le)) (by positivity)
  have hB2 : primeSum (fun p => Real.log p / p) ⌊p₀⌋₊ = mfun p₀ + Real.log p₀ := by
    simp only [mfun, primeSum]
    ring
  rw [hi, hge]
  linarith [hsplit, hB, hB2]

/-- The log-product formula, in the finite-upper-bound form used in the proof. -/
theorem log_product_prime_sum_le {M : ℤ} (hM : M ≠ 0) (N : ℕ) :
    (∑ p ∈ (range (N + 1)).filter Nat.Prime,
      (padicValNat p M.natAbs : ℝ) * Real.log p) ≤ Real.log |(M : ℝ)| := by
  set s := (range (N + 1)).filter Nat.Prime with hs
  have hcast : ((M.natAbs : ℕ) : ℝ) = |(M : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hfac : ∀ p ∈ s, (padicValNat p M.natAbs : ℝ) = (M.natAbs.factorization p : ℝ) := by
    intro p hp
    rw [Nat.factorization_def _ (Finset.mem_filter.mp hp).2, Nat.padicValNat_def]
  have hstep0 : ∑ p ∈ s, (padicValNat p M.natAbs : ℝ) * Real.log p
      = ∑ p ∈ s, (M.natAbs.factorization p : ℝ) * Real.log p :=
    Finset.sum_congr rfl fun p hp => by rw [hfac p hp]
  have hstep1 : ∑ p ∈ s, (M.natAbs.factorization p : ℝ) * Real.log p
      = ∑ p ∈ s ∩ M.natAbs.factorization.support,
          (M.natAbs.factorization p : ℝ) * Real.log p := by
    refine (Finset.sum_subset (Finset.inter_subset_left) ?_).symm
    intro x hx hxnot
    have hx0 : M.natAbs.factorization x = 0 := by
      by_contra h
      exact hxnot (Finset.mem_inter.mpr ⟨hx, Finsupp.mem_support_iff.mpr h⟩)
    rw [hx0]
    simp
  rw [hstep0, hstep1]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_right) ?_) ?_
  · intro p hp hpnot
    have hpp : p.Prime := by
      rw [Nat.support_factorization] at hp
      exact Nat.prime_of_mem_primeFactors hp
    have h1 : (0 : ℝ) ≤ (M.natAbs.factorization p : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_le)
    positivity
  · rw [← hcast, Real.log_nat_eq_sum_factorization, Finsupp.sum]

/-! ## Lemma 5.3: the discrete triangle -/

/-- Equation `Omega-def`, with `ℤ_+` interpreted as `ℕ` (zero included).
When `p₀ ≥ 1`, the defining inequality already implies both coordinates are
less than `N`, so truncation to the displayed finite box is harmless. -/
noncomputable def Omega (N : ℕ) (p₀ : ℝ) : Finset (ℕ × ℕ) :=
  (range N ×ˢ range N).filter
    (fun q : ℕ × ℕ ↦ (q.1 : ℝ) + p₀ * (q.2 : ℝ) < (N : ℝ))

/-- The cardinality called `J` in the paper. -/
noncomputable def J (N : ℕ) (p₀ : ℝ) : ℕ := (Omega N p₀).card

/-- `∑_j r_j`. -/
noncomputable def rBareSum (N : ℕ) (p₀ : ℝ) : ℝ :=
  ∑ q ∈ Omega N p₀, (q.1 : ℝ)

/-- `∑_j (r_j + 1/2)`. -/
noncomputable def rSum (N : ℕ) (p₀ : ℝ) : ℝ :=
  ∑ q ∈ Omega N p₀, ((q.1 : ℝ) + 1 / 2)

/-- `∑_j (s_j - 1/2)`. -/
noncomputable def sSum (N : ℕ) (p₀ : ℝ) : ℝ :=
  ∑ q ∈ Omega N p₀, ((q.2 : ℝ) - 1 / 2)

/-- Membership in `Omega` in its finite-box presentation. -/
theorem mem_Omega_iff {N : ℕ} {p₀ : ℝ} {q : ℕ × ℕ} :
    q ∈ Omega N p₀ ↔
      q.1 < N ∧ q.2 < N ∧ (q.1 : ℝ) + p₀ * (q.2 : ℝ) < (N : ℝ) := by
  simp [Omega, and_assoc]

/-- Monomials indexed by `Omega` have total degree less than `N`. -/
theorem Omega_mem_totalDegree {N : ℕ} {p₀ : ℝ} (hp₀ : 1 ≤ p₀)
    {q : ℕ × ℕ} (hq : q ∈ Omega N p₀) : q.1 + q.2 < N := by
  rw [mem_Omega_iff] at hq
  obtain ⟨h1, h2, h3⟩ := hq
  have hq2 : (q.2 : ℝ) ≤ p₀ * (q.2 : ℝ) := by
    have h0 : (0 : ℝ) ≤ (q.2 : ℝ) := by positivity
    nlinarith
  have : ((q.1 + q.2 : ℕ) : ℝ) < (N : ℝ) := by push_cast; linarith
  exact_mod_cast this

/-- The `w`-degree condition `p₀ s < N` for `(r,s) ∈ Omega`. -/
theorem Omega_mem_wDegree {N : ℕ} {p₀ : ℝ} (hp₀ : 0 < p₀)
    {q : ℕ × ℕ} (hq : q ∈ Omega N p₀) : p₀ * (q.2 : ℝ) < N := by
  rw [mem_Omega_iff] at hq
  have h1 : (0 : ℝ) ≤ (q.1 : ℝ) := by positivity
  linarith [hq.2.2]

/-- **Lemma 5.3 (`lattice`)**: equations `j-bound`, `rj-bound`, and
`sj-bound`.  The paper's standing assumptions `N ≥ 1` and `p₀ ≥ 1` are
included explicitly. -/
theorem lemma_5_3 {N : ℕ} (hN : 1 ≤ N) {p₀ : ℝ} (hp₀ : 1 ≤ p₀) :
    (N : ℝ) ^ 2 / (2 * p₀) ≤ (J N p₀ : ℝ) ∧
      (J N p₀ : ℝ) ≤ ((N : ℝ) + p₀ + 1) ^ 2 / (2 * p₀) ∧
      (N : ℝ) ^ 3 / (6 * p₀) ≤ rSum N p₀ ∧
      sSum N p₀ ≤ (N : ℝ) ^ 3 / (6 * p₀ ^ 2) + (N : ℝ) ^ 2 / (2 * p₀ ^ 2) := by
  exact Lattice.lemma_lattice hN hp₀

/-! ## Lemma 5.4: the Wronskian bounds -/

/-- The linear span of a finite family of univariate polynomials. -/
noncomputable def polySpan {k : Type*} [Field k] {m : ℕ}
    (f : Fin m → Polynomial k) : Submodule k (Polynomial k) :=
  Submodule.span k (Set.range f)

/-- **Lemma 5.4 (`wronk`), first bound**.  Positive parts are written with
`max _ 0`, and the right-hand side is in `ℤ` to avoid truncated natural-number
subtraction. -/
theorem lemma_5_4 {k : Type*} [Field k] [CharZero k] {m d : ℕ}
    (f : Fin m → Polynomial k) (z : Fin m → k)
    (hf : ∀ i, f i ≠ 0) (hdeg : ∀ i, (f i).natDegree ≤ d)
    (hz : Function.Injective z) :
    (∑ i : Fin m, max ((Polynomial.rootMultiplicity (z i) (f i) : ℤ) -
        (Module.finrank k (polySpan f) : ℤ) + 1) 0) ≤
      (Module.finrank k (polySpan f) : ℤ) *
        ((d : ℤ) - (Module.finrank k (polySpan f) : ℤ) + 1) := by
  exact LS.lemma_5_4 f z hf hdeg hz

/-- **Strengthened Wronskian form from the editorial note at `wronk`**.
With `r = dim V`, this is the unshifted bound
`∑ ord ≤ r*d + (r-1)*(m-r)`.  Proposition 5.5 uses this stronger form: the
printed simplified bound alone does not yield the required contradiction at
the endpoint `L = 2N/p₀`. -/
theorem lemma_5_4_strong {k : Type*} [Field k] [CharZero k] {m d : ℕ}
    (f : Fin m → Polynomial k) (z : Fin m → k)
    (hf : ∀ i, f i ≠ 0) (hdeg : ∀ i, (f i).natDegree ≤ d)
    (hz : Function.Injective z) :
    (∑ i : Fin m, (Polynomial.rootMultiplicity (z i) (f i) : ℤ)) ≤
      (Module.finrank k (polySpan f) : ℤ) * (d : ℤ) +
        ((Module.finrank k (polySpan f) : ℤ) - 1) *
          ((m : ℤ) - (Module.finrank k (polySpan f) : ℤ)) := by
  exact LS.lemma_5_4_strong f z hf hdeg hz

/-! ## The integral Gram determinant -/

/-- The size `|x| + |y| √|D|` used to enumerate `x + y √D`. -/
noncomputable def sizeO (D : ℤ) (A : ℤ√D) : ℝ :=
  |(A.re : ℝ)| + |(A.im : ℝ)| * Real.sqrt (absD D)

/-- `|D|` as an integer, used in the integral Gram pairing. -/
def absDInt (D : ℤ) : ℤ := (D.natAbs : ℤ)

/-- The derivative `∂_z^ℓ (z^r w^s)` evaluated at `(A, star A)`, with
`w = star A`.  `Nat.descFactorial` supplies the derivative coefficient also
when `ℓ > r`, where it is zero. -/
noncomputable def coeffO (D : ℤ) (r s ℓ : ℕ) (A : ℤ√D) : ℤ√D :=
  ((r.descFactorial ℓ : ℕ) : ℤ√D) * A ^ (r - ℓ) * (star A) ^ s

/-- The integral pairing which computes the Hermitian pairing of the two
embeddings.  It is `Tr(A B)` for positive `D` and `Tr(A σB)` for negative `D`;
in both cases its value is `2 * (re A * re B + |D| * im A * im B)`. -/
def tracePair (D : ℤ) (A B : ℤ√D) : ℤ :=
  2 * (A.re * B.re + absDInt D * A.im * B.im)

/-- The integral Hermitian Gram matrix of the derivative-evaluation vectors. -/
noncomputable def gramMatrix (D : ℤ) (N L : ℕ) (Ω : Finset (ℕ × ℕ))
    (Z : Fin N → ℤ√D) : Matrix ↥Ω ↥Ω ℤ :=
  Matrix.of fun j j' ↦ ∑ k : Fin L × Fin N,
    tracePair D (coeffO D j.1.1 j.1.2 k.1 (Z k.2))
      (coeffO D j'.1.1 j'.1.2 k.1 (Z k.2))

/-- The paper's integer `M = |v₁ ∧ ⋯ ∧ v_J|²`, expressed as a Gram determinant. -/
noncomputable def bigM (D : ℤ) (N L : ℕ) (Ω : Finset (ℕ × ℕ))
    (Z : Fin N → ℤ√D) : ℤ :=
  (gramMatrix D N L Ω Z).det

/-- The chosen complex embedding of `ℤ[√D]`: real for positive `D`, and the
upper-half-plane embedding for negative `D`. -/
noncomputable def embC (D : ℤ) (A : ℤ√D) : ℂ :=
  if 0 ≤ D then
    (((A.re : ℝ) + (A.im : ℝ) * Real.sqrt (absD D) : ℝ) : ℂ)
  else
    (A.re : ℂ) + (A.im : ℂ) * ((Real.sqrt (absD D) : ℝ) * Complex.I)

/-- The two coordinates of `ι(∂_z^ℓ P_j(z_i,w_i))`, followed by all `ℓ,i`.
The last `Fin 2` coordinate selects the embedding and its conjugate. -/
noncomputable def vVecC (D : ℤ) (N L : ℕ) (Ω : Finset (ℕ × ℕ))
    (Z : Fin N → ℤ√D) (j : ↥Ω) (k : Fin L × Fin N × Fin 2) : ℂ :=
  if k.2.2 = 0 then
    embC D (coeffO D j.1.1 j.1.2 k.1 (Z k.2.1))
  else
    embC D (star (coeffO D j.1.1 j.1.2 k.1 (Z k.2.1)))

/-- The complex Hermitian Gram matrix of the vectors `vVecC`. -/
noncomputable def gramC (D : ℤ) (N L : ℕ) (Ω : Finset (ℕ × ℕ))
    (Z : Fin N → ℤ√D) : Matrix ↥Ω ↥Ω ℂ :=
  Matrix.of fun j j' ↦ ∑ k,
    vVecC D N L Ω Z j k * starRingEnd ℂ (vVecC D N L Ω Z j' k)

/-- The integral definition of `bigM` agrees with the complex Gram determinant. -/
theorem bigM_eq_det_gramC {D : ℤ} (hD : IsFundamentalDiscriminant D)
    (N L : ℕ) (Ω : Finset (ℕ × ℕ)) (Z : Fin N → ℤ√D) :
    (bigM D N L Ω Z : ℂ) = (gramC D N L Ω Z).det := by
  -- `hD` is not needed: the identity holds for every integer `D`
  obtain ⟨-, -⟩ := hD
  have hs : Real.sqrt (absD D) * Real.sqrt (absD D) = absD D :=
    Real.mul_self_sqrt (abs_nonneg _)
  have hcast : ((absDInt D : ℤ) : ℝ) = absD D := by
    simp [absDInt, absD, Nat.cast_natAbs]
  -- the integral trace pairing, read in `ℂ`, is the sum of the two embedded products
  have hmul : ∀ A B : ℤ√D,
      ((tracePair D A B : ℤ) : ℂ) =
        embC D A * starRingEnd ℂ (embC D B) +
          embC D (star A) * starRingEnd ℂ (embC D (star B)) := by
    intro A B
    by_cases h : 0 ≤ D
    · apply Complex.ext
      · simp [embC, if_pos h, Zsqrtd.re_star, Zsqrtd.im_star, tracePair, hcast]
        linear_combination (-(2 * (A.im : ℝ) * (B.im : ℝ))) * hs
      · simp [embC, if_pos h, Zsqrtd.re_star, Zsqrtd.im_star, tracePair, hcast]
    · apply Complex.ext
      · simp [embC, if_neg h, Zsqrtd.re_star, Zsqrtd.im_star, tracePair, hcast]
        linear_combination (-(2 * (A.im : ℝ) * (B.im : ℝ))) * hs
      · simp [embC, if_neg h, Zsqrtd.re_star, Zsqrtd.im_star, tracePair, hcast]
        ring
  -- collapse the sign sum inside the Gram entries
  have hstep : ∀ (j j' : ↥Ω),
      (∑ k : Fin L × Fin N, ((tracePair D (coeffO D j.1.1 j.1.2 k.1 (Z k.2))
        (coeffO D j'.1.1 j'.1.2 k.1 (Z k.2)) : ℤ) : ℂ))
      = ∑ k : Fin L × Fin N × Fin 2,
          vVecC D N L Ω Z j k * starRingEnd ℂ (vVecC D N L Ω Z j' k) := by
    intro j j'
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fin.sum_univ_two]
    have h0 : vVecC D N L Ω Z j (a, b, 0) =
        embC D (coeffO D j.1.1 j.1.2 a (Z b)) := by simp [vVecC]
    have h0' : vVecC D N L Ω Z j' (a, b, 0) =
        embC D (coeffO D j'.1.1 j'.1.2 a (Z b)) := by simp [vVecC]
    have h1 : vVecC D N L Ω Z j (a, b, 1) =
        embC D (star (coeffO D j.1.1 j.1.2 a (Z b))) := by simp [vVecC]
    have h1' : vVecC D N L Ω Z j' (a, b, 1) =
        embC D (star (coeffO D j'.1.1 j'.1.2 a (Z b))) := by simp [vVecC]
    rw [h0, h0', h1, h1']
    exact hmul _ _
  have hmat : (gramMatrix D N L Ω Z).map (Int.castRingHom ℂ) = gramC D N L Ω Z := by
    ext j j'
    simp only [Matrix.map_apply, gramMatrix, gramC, Matrix.of_apply, Int.coe_castRingHom]
    push_cast
    exact hstep j j'
  show ((gramMatrix D N L Ω Z).det : ℂ) = (gramC D N L Ω Z).det
  rw [show ((gramMatrix D N L Ω Z).det : ℂ)
      = (Int.castRingHom ℂ) (gramMatrix D N L Ω Z).det from rfl]
  rw [RingHom.map_det]
  rw [show (Int.castRingHom ℂ).mapMatrix (gramMatrix D N L Ω Z)
      = (gramMatrix D N L Ω Z).map (Int.castRingHom ℂ) from rfl, hmat]

/-! ## The proof of Theorem 5.2: parameters and local subclaims -/

namespace Theorem5_2

/-- The common bound in equation `zbound`. -/
noncomputable def evalBound (D : ℤ) (N : ℕ) : ℝ :=
  2 * Real.sqrt (N : ℝ) * (absD D) ^ ((1 : ℝ) / 4)

/-- The evaluation points and their conjugates satisfy `zbound`. -/
def SmallEvaluations (D : ℤ) {N : ℕ} (Z : Fin N → ℤ√D) : Prop :=
  ∀ i, ‖embC D (Z i)‖ ≤ evalBound D N ∧
    ‖embC D (star (Z i))‖ ≤ evalBound D N

section Parameters

/-! Parameters and hypotheses of Theorem 5.2, made available throughout this
section.  Additional parameters of its proof (`p₀`, `L`, and the evaluation
points `Z`) are declared here as well. -/
variable (D : ℤ) (N L : ℕ) (p₀ : ℝ)
variable (hD : IsFundamentalDiscriminant D)
variable (hND : Real.sqrt (absD D) ≤ (N : ℝ))
variable (hp₀ : 1 ≤ p₀)
variable (hL : 1 ≤ L)
variable (hL_lower : 2 * (N : ℝ) / p₀ ≤ (L : ℝ))
variable (Ω : Finset (ℕ × ℕ))
variable (Z : Fin N → ℤ√D)
variable (hZ : Function.Injective Z)
variable (hZb : SmallEvaluations D Z)

/-- The discriminant bound implies the uniform lower bound `N ≥ 2`. -/
theorem two_le_N (hD : IsFundamentalDiscriminant D)
    (hND : Real.sqrt (absD D) ≤ (N : ℝ)) : 2 ≤ N := by
  have h3 : 3 ≤ absD D := three_le_absD hD
  have hs : Real.sqrt 3 ≤ (N : ℝ) := le_trans (Real.sqrt_le_sqrt h3) hND
  have h1 : (1 : ℝ) < (N : ℝ) := by
    have h13 : (1 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  have h1' : 1 < N := by exact_mod_cast h1
  omega

/-- The counting input behind `zbound`: at least `N` elements of the order lie
in the displayed size ball. -/
theorem exists_small_set (hD : IsFundamentalDiscriminant D) (hN : 1 ≤ N) :
    ∃ S : Finset (ℤ√D), S.card = N ∧
      ∀ A ∈ S, sizeO D A ≤ evalBound D N := by
  -- The grid `{x + y√D : 0 ≤ x ≤ M, 0 ≤ y ≤ K}` with `M ≈ √N |D|^{1/4}` and
  -- `K ≈ √N / |D|^{1/4}` has at least `N` points, and each of them has
  -- `sizeO ≤ √N |D|^{1/4} + √N |D|^{1/4} = evalBound`.
  have hDpos : 0 < absD D := by
    have h3 := three_le_absD hD
    linarith
  set r : ℝ := (absD D) ^ ((1 : ℝ) / 4) with hr
  have hrpos : 0 < r := Real.rpow_pos_of_pos hDpos _
  have hrr : r * r = Real.sqrt (absD D) := by
    have key : absD D ^ ((1 : ℝ) / 4) * absD D ^ ((1 : ℝ) / 4) = absD D ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hDpos]
      norm_num
    rw [hr, key, ← Real.sqrt_eq_rpow]
  set M : ℕ := ⌊Real.sqrt (N : ℝ) * r⌋₊ with hM
  set K : ℕ := ⌊Real.sqrt (N : ℝ) / r⌋₊ with hK
  set f : ℕ × ℕ → ℤ√D := fun p => (⟨((p.1 : ℤ)), ((p.2 : ℤ))⟩ : ℤ√D) with hf
  have hfinj : Function.Injective f := by
    intro p q hpq
    have h1 : ((p.1 : ℤ)) = ((q.1 : ℤ)) := by
      have := congrArg Zsqrtd.re hpq
      simpa [hf] using this
    have h2 : ((p.2 : ℤ)) = ((q.2 : ℤ)) := by
      have := congrArg Zsqrtd.im hpq
      simpa [hf] using this
    have h1' : p.1 = q.1 := by exact_mod_cast h1
    have h2' : p.2 = q.2 := by exact_mod_cast h2
    exact Prod.ext h1' h2'
  set T : Finset (ℤ√D) := ((Finset.range (M + 1)) ×ˢ (Finset.range (K + 1))).image f with hT
  have hTcard : T.card = (M + 1) * (K + 1) := by
    rw [hT, Finset.card_image_of_injective _ hfinj, Finset.card_product, Finset.card_range,
      Finset.card_range]
  have hMle : Real.sqrt (N : ℝ) * r ≤ (M : ℝ) + 1 := by
    have h := Nat.lt_floor_add_one (Real.sqrt (N : ℝ) * r)
    have h2 : Real.sqrt (N : ℝ) * r < (M : ℝ) + 1 := by rw [hM]; exact h
    linarith
  have hKle : Real.sqrt (N : ℝ) / r ≤ (K : ℝ) + 1 := by
    have h := Nat.lt_floor_add_one (Real.sqrt (N : ℝ) / r)
    have h2 : Real.sqrt (N : ℝ) / r < (K : ℝ) + 1 := by rw [hK]; exact h
    linarith
  have hNle : N ≤ (M + 1) * (K + 1) := by
    have hprod : (N : ℝ) ≤ ((M + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) := by
      have hsq : (N : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg N)]
      have hsplit : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)
          = (Real.sqrt (N : ℝ) * r) * (Real.sqrt (N : ℝ) / r) := by
        field_simp
      rw [hsq, hsplit]
      refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
      · rw [show ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 by push_cast; ring]; exact hMle
      · rw [show ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 by push_cast; ring]; exact hKle
    exact_mod_cast hprod
  obtain ⟨S, hST, hScard⟩ :=
    Finset.exists_subset_card_eq (s := T) (n := N) (by rw [hTcard]; exact hNle)
  refine ⟨S, hScard, ?_⟩
  intro A hA
  have hAT : A ∈ T := hST hA
  rw [hT, Finset.mem_image] at hAT
  obtain ⟨p, hp, rfl⟩ := hAT
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
  have hp1 : p.1 ≤ M := Nat.lt_succ_iff.mp hp.1
  have hp2 : p.2 ≤ K := Nat.lt_succ_iff.mp hp.2
  have hsize : sizeO D (f p) ≤ (M : ℝ) + (K : ℝ) * Real.sqrt (absD D) := by
    have hre : (f p).re = (p.1 : ℤ) := rfl
    have him : (f p).im = (p.2 : ℤ) := rfl
    rw [sizeO, hre, him]
    have h1 : |((((p.1 : ℤ)) : ℝ))| = (p.1 : ℝ) := by
      rw [abs_of_nonneg (by positivity)]
      push_cast
      ring
    have h2 : |((((p.2 : ℤ)) : ℝ))| = (p.2 : ℝ) := by
      rw [abs_of_nonneg (by positivity)]
      push_cast
      ring
    rw [h1, h2]
    have hp1' : (p.1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hp1
    have hp2' : (p.2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hp2
    have hs : (0 : ℝ) ≤ Real.sqrt (absD D) := Real.sqrt_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hp2' hs]
  have hMcast : ((M : ℝ)) = ((⌊Real.sqrt (N : ℝ) * r⌋₊ : ℕ) : ℝ) := by rw [hM]
  have hKcast : ((K : ℝ)) = ((⌊Real.sqrt (N : ℝ) / r⌋₊ : ℕ) : ℝ) := by rw [hK]
  have hMle' : (M : ℝ) ≤ Real.sqrt (N : ℝ) * r := by
    rw [hMcast]
    exact Nat.floor_le (by positivity)
  have hKle' : (K : ℝ) ≤ Real.sqrt (N : ℝ) / r := by
    rw [hKcast]
    exact Nat.floor_le (by positivity)
  have hfinal : (Real.sqrt (N : ℝ) * r) + (Real.sqrt (N : ℝ) / r) * Real.sqrt (absD D)
      = 2 * Real.sqrt (N : ℝ) * r := by
    rw [← hrr]
    field_simp
    ring
  calc sizeO D (f p) ≤ (M : ℝ) + (K : ℝ) * Real.sqrt (absD D) := hsize
    _ ≤ Real.sqrt (N : ℝ) * r + (Real.sqrt (N : ℝ) / r) * Real.sqrt (absD D) := by
        linarith [mul_le_mul_of_nonneg_right hKle' (Real.sqrt_nonneg (absD D))]
    _ = 2 * Real.sqrt (N : ℝ) * r := hfinal
    _ = evalBound D N := by simp [evalBound, hr]

/-- A sorted initial segment of the order has the size bound from `zbound`.
`hmin` says that every unselected element is at least as large as every
selected element. -/
theorem zbound_size (hD : IsFundamentalDiscriminant D) (hN : 1 ≤ N)
    (hZ : Function.Injective Z)
    (hmin : ∀ (i : Fin N) (A : ℤ√D), (∀ i', A ≠ Z i') → sizeO D (Z i) ≤ sizeO D A) :
    ∀ i, sizeO D (Z i) ≤ evalBound D N := by
  -- `N` points of the ball are available.  Either one of them is outside the
  -- image of `Z`, in which case minimality gives the bound for every point of
  -- the image at once; or the image of `Z` contains the ball, and then the two
  -- sets have the same cardinality `N`, so `Z` is a permutation of the ball.
  obtain ⟨S, hScard, hSsize⟩ := exists_small_set D N hD hN
  set U : Finset (ℤ√D) := Finset.univ.image Z with hU
  have hUcard : U.card = N := by
    rw [hU, Finset.card_image_of_injective _ hZ, Finset.card_univ, Fintype.card_fin]
  have hmemU : ∀ i : Fin N, Z i ∈ U := fun i => by
    rw [hU]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  by_cases hSsub : S ⊆ U
  · have hSU : S = U := Finset.eq_of_subset_of_card_le hSsub (by rw [hUcard, hScard])
    intro i
    exact hSsize (Z i) (by rw [hSU]; exact hmemU i)
  · obtain ⟨A, hAS, hAU⟩ := Finset.not_subset.mp hSsub
    intro i
    have hAi : ∀ i' : Fin N, A ≠ Z i' := by
      intro i' hEq
      exact hAU (hEq ▸ hmemU i')
    exact le_trans (hmin i A hAi) (hSsize A hAS)

/-- **Equation `zbound`** for both embeddings of the evaluation points. -/
theorem zbound (hD : IsFundamentalDiscriminant D) (hN : 1 ≤ N)
    (hZ : Function.Injective Z)
    (hmin : ∀ (i : Fin N) (A : ℤ√D), (∀ i', A ≠ Z i') → sizeO D (Z i) ≤ sizeO D A) :
    SmallEvaluations D Z := by
  -- `norm_embC_le_sizeO` and `sizeO_star` are proved at the end of the file, after
  -- this point; the two facts are recorded here in the form needed below.
  have hnorm : ∀ A : ℤ√D, ‖embC D A‖ ≤ sizeO D A := by
    intro A
    rw [embC]
    split_ifs with hD0
    · have hs : 0 ≤ Real.sqrt (absD D) := Real.sqrt_nonneg _
      rw [Complex.norm_real, Real.norm_eq_abs, sizeO]
      calc |(A.re : ℝ) + (A.im : ℝ) * Real.sqrt (absD D)|
          ≤ |(A.re : ℝ)| + |(A.im : ℝ) * Real.sqrt (absD D)| := abs_add_le _ _
        _ = |(A.re : ℝ)| + |(A.im : ℝ)| * Real.sqrt (absD D) := by
            rw [abs_mul, abs_of_nonneg hs]
    · have hs : 0 ≤ Real.sqrt (absD D) := Real.sqrt_nonneg _
      rw [sizeO]
      refine le_trans (norm_add_le _ _) ?_
      simp [Complex.norm_intCast, abs_of_nonneg hs]
  have hstar : ∀ A : ℤ√D, sizeO D (star A) = sizeO D A := fun A => by
    simp [sizeO, Zsqrtd.re_star, Zsqrtd.im_star]
  intro i
  have hmem : sizeO D (Z i) ≤ evalBound D N := zbound_size D N Z hD hN hZ hmin i
  refine ⟨le_trans (hnorm _) hmem, le_trans (hnorm _) ?_⟩
  rw [hstar]
  exact hmem


section ArchimedeanInfrastructure

noncomputable def vLp (j : ↥Ω) : EuclideanSpace ℂ (Fin L × Fin N × Fin 2) :=
  WithLp.toLp 2 (vVecC D N L Ω Z j)

lemma ofLp_vLp (j : ↥Ω) : (vLp D N L Ω Z j).ofLp = vVecC D N L Ω Z j := rfl

/-- `gram 𝕜 v` is conjugate-linear in its first slot, so the entry `(j, j')` of `gramC`
is `⟪v_{j'}, v_j⟫`. -/
lemma inner_vLp (j j' : ↥Ω) :
    inner ℂ (vLp D N L Ω Z j') (vLp D N L Ω Z j)
      = ∑ k, vVecC D N L Ω Z j k * starRingEnd ℂ (vVecC D N L Ω Z j' k) := by
  rw [PiLp.inner_apply]
  simp [RCLike.inner_apply, ofLp_vLp]

/-- `gramC` is the transpose of the Mathlib Gram matrix of the row vectors. -/
theorem gramC_eq_transpose_gram :
    gramC D N L Ω Z = (Matrix.gram ℂ (vLp D N L Ω Z)).transpose := by
  ext j j'
  simp [gramC, Matrix.gram_apply, inner_vLp]

/-- Hadamard, nonnegativity half: the real part of the `gramC` determinant is nonnegative. -/
theorem re_det_gramC_nonneg : 0 ≤ (gramC D N L Ω Z).det.re := by
  rw [gramC_eq_transpose_gram, Matrix.det_transpose]
  exact Matrix.re_det_gram_nonneg (𝕜 := ℂ) (vLp D N L Ω Z)

/-- Hadamard, upper half: the real part of the `gramC` determinant is at most the product
of the squared norms of the row vectors. -/
theorem re_det_gramC_le_prod :
    (gramC D N L Ω Z).det.re ≤ ∏ j, ‖vLp D N L Ω Z j‖ ^ 2 := by
  rw [gramC_eq_transpose_gram, Matrix.det_transpose]
  exact Matrix.re_det_gram_le_prod_norm_sq (𝕜 := ℂ) (vLp D N L Ω Z)

/-- The squared Euclidean norm of a row vector, coordinate by coordinate. -/
theorem norm_sq_vLp (j : ↥Ω) :
    ‖vLp D N L Ω Z j‖ ^ 2 = ∑ k, ‖vVecC D N L Ω Z j k‖ ^ 2 := by
  rw [vLp, PiLp.norm_sq_eq_of_L2]

/-- `bigM`, read in `ℝ`, is the real part of the `gramC` determinant. -/
theorem bigM_re_eq (hD : IsFundamentalDiscriminant D) :
    (bigM D N L Ω Z : ℝ) = (gramC D N L Ω Z).det.re := by
  have h := congrArg Complex.re (bigM_eq_det_gramC hD N L Ω Z)
  simpa using h

/-- Hence `|bigM|` is that real part, which is nonnegative. -/
theorem abs_bigM_eq_det_re (hD : IsFundamentalDiscriminant D) :
    |(bigM D N L Ω Z : ℝ)| = (gramC D N L Ω Z).det.re := by
  rw [bigM_re_eq D N L Ω Z hD, abs_of_nonneg (re_det_gramC_nonneg D N L Ω Z)]


namespace RowBound

/-! ## `embC` is a ring homomorphism -/

noncomputable def embCHom (D : ℤ) : ℤ√D →+* ℂ :=
  if hD : 0 ≤ D then
    Zsqrtd.lift ⟨(((Real.sqrt (absD D) : ℝ)) : ℂ), by
      have h0 : 0 ≤ absD D := abs_nonneg _
      have h : Real.sqrt (absD D) * Real.sqrt (absD D) = (D : ℝ) := by
        rw [Real.mul_self_sqrt h0, absD, abs_of_nonneg]
        exact_mod_cast hD
      have h' := congrArg ((↑) : ℝ → ℂ) h
      simpa using h'⟩
  else
    Zsqrtd.lift ⟨(Real.sqrt (absD D) : ℂ) * Complex.I, by
      have hlt : (D : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hD
      have habs : ((D : ℝ)) = -(absD D) := by
        rw [absD, abs_of_neg hlt]; ring
      have h0 : 0 ≤ absD D := abs_nonneg _
      have hsq : (Real.sqrt (absD D) : ℂ) * (Real.sqrt (absD D) : ℂ) = ((absD D : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt h0]
      have hI : Complex.I * Complex.I = (-1 : ℂ) := Complex.I_mul_I
      calc (Real.sqrt (absD D) : ℂ) * Complex.I * ((Real.sqrt (absD D) : ℂ) * Complex.I)
          = ((Real.sqrt (absD D) : ℂ) * (Real.sqrt (absD D) : ℂ)) * (Complex.I * Complex.I) := by
            ring
        _ = -(((absD D : ℝ)) : ℂ) := by rw [hsq, hI]; ring
        _ = (((D : ℝ)) : ℂ) := by rw [habs]; push_cast; ring
        _ = ((D : ℤ) : ℂ) := by push_cast; ring⟩

theorem embCHom_apply (D : ℤ) (A : ℤ√D) :
    embCHom D A = (A.re : ℂ) + (A.im : ℂ) *
      (if 0 ≤ D then ((Real.sqrt (absD D) : ℝ) : ℂ)
       else (Real.sqrt (absD D) : ℂ) * Complex.I) := by
  by_cases h : 0 ≤ D
  · simp only [embCHom, dif_pos h, if_pos h, Zsqrtd.lift_apply_apply]
    try push_cast
    try ring
  · simp only [embCHom, dif_neg h, if_neg h, Zsqrtd.lift_apply_apply]
    try ring

theorem embC_eq (D : ℤ) (A : ℤ√D) : embC D A = embCHom D A := by
  rw [embCHom_apply]
  by_cases h : 0 ≤ D
  · rw [embC, if_pos h, if_pos h]; try push_cast; try ring
  · rw [embC, if_neg h, if_neg h]; try ring

theorem embC_mul (D : ℤ) (A B : ℤ√D) :
    embC D (A * B) = embC D A * embC D B := by
  rw [embC_eq, embC_eq, embC_eq, map_mul]

theorem embC_pow (D : ℤ) (A : ℤ√D) (n : ℕ) : embC D (A ^ n) = embC D A ^ n := by
  rw [embC_eq, embC_eq, map_pow]

theorem embC_natCast (D : ℤ) (n : ℕ) : embC D (n : ℤ√D) = (n : ℂ) := by
  rw [embC_eq, map_natCast]

/-! ## The per-coordinate factorial bound -/

theorem norm_embC_coeffO_le {D : ℤ} {x : ℝ} (hx : 1 ≤ x) {A B : ℤ√D}
    (hA : ‖embC D A‖ ≤ x) (hB : ‖embC D B‖ ≤ x) (c u v : ℕ) :
    ‖embC D ((c : ℤ√D) * A ^ u * B ^ v)‖ ≤ (c : ℝ) * x ^ (u + v) := by
  rw [embC_mul, embC_mul, embC_pow, embC_pow, embC_natCast]
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
  have h1 : ‖embC D A‖ ^ u ≤ x ^ u := pow_le_pow_left₀ (norm_nonneg _) hA u
  have h2 : ‖embC D B‖ ^ v ≤ x ^ v := pow_le_pow_left₀ (norm_nonneg _) hB v
  have hc : (0:ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  calc (c : ℝ) * ‖embC D A‖ ^ u * ‖embC D B‖ ^ v
      ≤ (c : ℝ) * x ^ u * x ^ v := by gcongr
    _ = (c : ℝ) * x ^ (u + v) := by rw [pow_add]; ring

/-- `star` of `coeffO` swaps the roles of `A` and `star A`. -/
theorem star_coeffO {D : ℤ} (r s ℓ : ℕ) (A : ℤ√D) :
    star (coeffO D r s ℓ A) =
      ((r.descFactorial ℓ : ℕ) : ℤ√D) * (star A) ^ (r - ℓ) * A ^ s := by
  simp only [coeffO, star_mul, star_pow, star_natCast, star_star]
  ring

theorem one_le_evalBound {D : ℤ} {N : ℕ} (hD : D ≠ 0) (hN : 1 ≤ N) :
    1 ≤ Theorem5_2.evalBound D N := by
  have hN' : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
  have h1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hs : (1:ℝ) ≤ Real.sqrt (N:ℝ) := Real.one_le_sqrt.2 h1
  have hD1 : (1:ℝ) ≤ absD D := by
    rw [absD, ← Int.cast_abs]
    have h : (1:ℤ) ≤ |D| := Int.one_le_abs hD
    exact_mod_cast h
  have hr : (1:ℝ) ≤ (absD D) ^ ((1:ℝ)/4) := Real.one_le_rpow hD1 (by norm_num)
  have hp : 1 ≤ Real.sqrt (N:ℝ) * (absD D) ^ ((1:ℝ)/4) := by
    have h0 : (0:ℝ) ≤ 1 := by norm_num
    simpa using mul_le_mul hs hr h0 (le_trans h0 hs)
  unfold Theorem5_2.evalBound
  nlinarith

/-- **Per-coordinate factorial bound.**  With `r + s < N` the falling factorial
`r.descFactorial ℓ` is at most `N^(L-1)`, and each of the `2NL` coordinates of the
row `vVecC j` is at most `N^(L-1) * x^(r+s)`. -/
theorem norm_vVecC_le {D : ℤ} {N L : ℕ} {Ω : Finset (ℕ × ℕ)} {Z : Fin N → ℤ√D}
    (hD : D ≠ 0) (hN : 1 ≤ N) (hL : 1 ≤ L)
    (hZb : Theorem5_2.SmallEvaluations D Z)
    (hdeg : ∀ q ∈ Ω, q.1 + q.2 < N) (j : ↥Ω) (k : Fin L × Fin N × Fin 2) :
    ‖vVecC D N L Ω Z j k‖
      ≤ (N:ℝ) ^ (L - 1) * (Theorem5_2.evalBound D N) ^ (j.1.1 + j.1.2) := by
  set x := Theorem5_2.evalBound D N with hx
  have hx1 : 1 ≤ x := one_le_evalBound hD hN
  have hA : ‖embC D (Z k.2.1)‖ ≤ x := (hZb k.2.1).1
  have hB : ‖embC D (star (Z k.2.1))‖ ≤ x := (hZb k.2.1).2
  have hrN : j.1.1 < N := by
    have := hdeg j.1 j.2; omega
  have hdesc : ((j.1.1.descFactorial k.1.val : ℕ) : ℝ) ≤ (N:ℝ) ^ (L - 1) := by
    have h1 : (j.1.1.descFactorial k.1.val : ℝ) ≤ (j.1.1 : ℝ) ^ (k.1.val : ℕ) := by
      exact_mod_cast Nat.descFactorial_le_pow j.1.1 k.1.val
    have h2 : (j.1.1 : ℝ) ^ (k.1.val : ℕ) ≤ (N:ℝ) ^ (k.1.val : ℕ) := by
      have : (j.1.1 : ℝ) ≤ (N:ℝ) := by exact_mod_cast le_of_lt hrN
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) this _
    have h3 : (N:ℝ) ^ (k.1.val : ℕ) ≤ (N:ℝ) ^ (L - 1) := by
      have hkN : (k.1.val : ℕ) ≤ L - 1 := by
        have := k.1.2; omega
      exact pow_le_pow_right₀ (by exact_mod_cast hN) hkN
    linarith
  have hpow : x ^ (j.1.1 - (k.1.val : ℕ) + j.1.2) ≤ x ^ (j.1.1 + j.1.2) := by
    by_cases h : (k.1.val : ℕ) ≤ j.1.1
    · exact pow_le_pow_right₀ hx1 (by omega)
    · rw [Nat.sub_eq_zero_of_le (le_of_lt (Nat.not_le.1 h)), Nat.zero_add]
      exact pow_le_pow_right₀ hx1 (by omega)
  have hmain : ‖vVecC D N L Ω Z j k‖
      ≤ ((j.1.1.descFactorial k.1.val : ℕ) : ℝ) * x ^ (j.1.1 - (k.1.val : ℕ) + j.1.2) := by
    unfold vVecC
    split_ifs with hk
    · exact norm_embC_coeffO_le hx1 hA hB _ _ _
    · rw [star_coeffO]
      exact norm_embC_coeffO_le hx1 hB hA _ _ _
  calc ‖vVecC D N L Ω Z j k‖
      ≤ ((j.1.1.descFactorial k.1.val : ℕ) : ℝ) * x ^ (j.1.1 - (k.1.val : ℕ) + j.1.2) := hmain
    _ ≤ (N:ℝ) ^ (L - 1) * x ^ (j.1.1 + j.1.2) := by
        have h0 : (0:ℝ) ≤ x ^ (j.1.1 - (k.1.val : ℕ) + j.1.2) := pow_nonneg (le_trans zero_le_one hx1) _
        nlinarith [hdesc, hpow, pow_nonneg (le_trans zero_le_one hx1) (j.1.1 + j.1.2)]

end RowBound

/-- The evaluation bound is at least one. -/
lemma one_le_evalBound {D : ℤ} (hD : IsFundamentalDiscriminant D) {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ evalBound D N := by
  have hs : 1 ≤ Real.sqrt (N : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hN
  have hd : 1 ≤ (absD D) ^ ((1 : ℝ) / 4) := by
    apply Real.one_le_rpow
    · linarith [three_le_absD hD]
    · norm_num
  have hp : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  have hprod : 1 ≤ Real.sqrt (N : ℝ) * (absD D) ^ ((1 : ℝ) / 4) := by
    have h := mul_le_mul hs hd (by positivity) hp
    simpa using h
  rw [evalBound]
  nlinarith

/-- Every coordinate of the derivative-evaluation vectors obeys the paper's
power bound, assuming that every exponent has total degree less than `N`. -/
theorem norm_vVecC_le {D : ℤ} (hD : IsFundamentalDiscriminant D)
    {N L : ℕ} (hN : 1 ≤ N) (Ω : Finset (ℕ × ℕ)) (Z : Fin N → ℤ√D)
    (hZb : SmallEvaluations D Z) (hΩ : ∀ q ∈ Ω, q.1 + q.2 < N)
    (j : ↥Ω) (k : Fin L × Fin N × Fin 2) :
    ‖vVecC D N L Ω Z j k‖ ≤
      (N : ℝ) ^ L * (evalBound D N) ^ (j.1.1 + j.1.2) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hB : (1 : ℝ) ≤ evalBound D N := one_le_evalBound hD hN
  have hr : j.1.1 < N := by
    have h := hΩ j.1 j.2
    omega
  have hdescNat : j.1.1.descFactorial k.1.val ≤ N ^ k.1.val := by
    calc j.1.1.descFactorial k.1.val ≤ j.1.1 ^ k.1.val := Nat.descFactorial_le_pow _ _
      _ ≤ N ^ k.1.val := Nat.pow_le_pow_left (Nat.le_of_lt hr) _
  have hdesc : (j.1.1.descFactorial k.1.val : ℝ) ≤ (N : ℝ) ^ k.1.val := by
    exact_mod_cast hdescNat
  have hNL : (N : ℝ) ^ k.1.val ≤ (N : ℝ) ^ L := by
    exact pow_le_pow_right₀ hN1 (Nat.le_of_lt k.1.isLt)
  have hexp : j.1.1 - k.1.val + j.1.2 ≤ j.1.1 + j.1.2 := by omega
  have hpow : (evalBound D N) ^ (j.1.1 - k.1.val + j.1.2) ≤
      (evalBound D N) ^ (j.1.1 + j.1.2) := by
    exact pow_le_pow_right₀ hB hexp
  rw [vVecC]
  split_ifs with hε
  · apply le_trans (b := (j.1.1.descFactorial k.1.val : ℝ) *
        (evalBound D N) ^ (j.1.1 - k.1.val + j.1.2)) ?_ ?_
    · exact RowBound.norm_embC_coeffO_le hB (hZb k.2.1).1 (hZb k.2.1).2
        (j.1.1.descFactorial k.1.val) (j.1.1 - k.1.val) j.1.2
    · exact (mul_le_mul hdesc hpow (by positivity) (by positivity)).trans
        (mul_le_mul_of_nonneg_right hNL (by positivity))
  · simp only [coeffO, star_mul, star_pow, star_natCast, star_star]
    apply le_trans (b := (j.1.1.descFactorial k.1.val : ℝ) *
        (evalBound D N) ^ (j.1.1 - k.1.val + j.1.2)) ?_ ?_
    · simpa only [RowBound.embC_mul, RowBound.embC_pow, RowBound.embC_natCast,
        norm_mul, norm_pow, Complex.norm_natCast, mul_comm, mul_left_comm, mul_assoc] using
        (RowBound.norm_embC_coeffO_le hB (hZb k.2.1).2 (hZb k.2.1).1
          (j.1.1.descFactorial k.1.val) (j.1.1 - k.1.val) j.1.2)
    · exact (mul_le_mul hdesc hpow (by positivity) (by positivity)).trans
        (mul_le_mul_of_nonneg_right hNL (by positivity))


/-- The squared Euclidean row norm obeys the paper's `(2NL)`-times-square
bound. -/
theorem norm_sq_vLp_le {D : ℤ} (hD : IsFundamentalDiscriminant D)
    {N L : ℕ} (hN : 1 ≤ N) (Ω : Finset (ℕ × ℕ)) (Z : Fin N → ℤ√D)
    (hZb : SmallEvaluations D Z) (hΩ : ∀ q ∈ Ω, q.1 + q.2 < N)
    (j : ↥Ω) :
    ‖vLp D N L Ω Z j‖ ^ 2 ≤
      (2 * (N : ℝ) * (L : ℝ)) *
        ((N : ℝ) ^ L * (evalBound D N) ^ (j.1.1 + j.1.2)) ^ 2 := by
  rw [norm_sq_vLp]
  calc ∑ k : Fin L × Fin N × Fin 2, ‖vVecC D N L Ω Z j k‖ ^ 2
      ≤ ∑ _k : Fin L × Fin N × Fin 2,
          ((N : ℝ) ^ L * (evalBound D N) ^ (j.1.1 + j.1.2)) ^ 2 := by
        apply Finset.sum_le_sum
        intro k hk
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_vVecC_le hD hN Ω Z hZb hΩ j k) 2
    _ = (2 * (N : ℝ) * (L : ℝ)) *
          ((N : ℝ) ^ L * (evalBound D N) ^ (j.1.1 + j.1.2)) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
        ring


end ArchimedeanInfrastructure

/-- **Equation `archimedean`**, the Hadamard upper bound for `log |M|` on
monomials of total degree less than `N`.  The total-degree restriction is
necessary and is automatic for the paper's actual `Omega N p₀`. -/
theorem archimedean {D : ℤ} (hD : IsFundamentalDiscriminant D)
    {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) (Ω : Finset (ℕ × ℕ)) (Z : Fin N → ℤ√D)
    (hZb : SmallEvaluations D Z) (hΩ : ∀ q ∈ Ω, q.1 + q.2 < N) :
    Real.log |(bigM D N L Ω Z : ℝ)| ≤
      (Ω.card : ℝ) * Real.log (2 * (N : ℝ) * (L : ℝ)) +
        2 * (L : ℝ) * (Ω.card : ℝ) * Real.log (N : ℝ) +
        ∑ q : ↥Ω, (((q.1.1 + q.1.2 : ℕ) : ℝ)) *
          (Real.log (4 * (N : ℝ)) + 1 / 2 * Real.log (absD D)) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hDpos : (0 : ℝ) < absD D := lt_of_lt_of_le (by norm_num) (three_le_absD hD)
  have hBpos : (0 : ℝ) < evalBound D N := lt_of_lt_of_le zero_lt_one (one_le_evalBound hD hN)
  have hprod : |(bigM D N L Ω Z : ℝ)| ≤ ∏ j : ↥Ω,
      (2 * (N : ℝ) * (L : ℝ)) *
        ((N : ℝ) ^ L * (evalBound D N) ^ (j.1.1 + j.1.2)) ^ 2 := by
    rw [abs_bigM_eq_det_re D N L Ω Z hD]
    calc (gramC D N L Ω Z).det.re ≤ ∏ j, ‖vLp D N L Ω Z j‖ ^ 2 :=
        re_det_gramC_le_prod D N L Ω Z
      _ ≤ ∏ j : ↥Ω, (2 * (N : ℝ) * (L : ℝ)) *
          ((N : ℝ) ^ L * (evalBound D N) ^ (j.1.1 + j.1.2)) ^ 2 := by
        refine Finset.prod_le_prod₀ (fun j hj => pow_nonneg (norm_nonneg _) 2) ?_
        intro j hj
        exact norm_sq_vLp_le hD hN Ω Z hZb hΩ j
  have hlogB : 2 * Real.log (evalBound D N) =
      Real.log (4 * (N : ℝ)) + 1 / 2 * Real.log (absD D) := by
    have hsNpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hNpos
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have h : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h, Real.log_pow]; norm_num
    rw [evalBound, Real.log_mul (mul_ne_zero (by norm_num) hsNpos.ne')
      (ne_of_gt (Real.rpow_pos_of_pos hDpos _)),
      Real.log_mul (by norm_num) hsNpos.ne', Real.log_sqrt hNpos.le,
      Real.log_rpow hDpos, Real.log_mul (by norm_num) hNpos.ne', hlog4]
    ring
  have hlogc (j : ↥Ω) : Real.log ((2 * (N : ℝ) * (L : ℝ)) *
        ((N : ℝ) ^ L * (evalBound D N) ^ (j.1.1 + j.1.2)) ^ 2) =
      Real.log (2 * (N : ℝ) * (L : ℝ)) +
        2 * (L : ℝ) * Real.log (N : ℝ) +
        (((j.1.1 + j.1.2 : ℕ) : ℝ)) *
          (Real.log (4 * (N : ℝ)) + 1 / 2 * Real.log (absD D)) := by
    have hfirst : 0 < 2 * (N : ℝ) * (L : ℝ) := by positivity
    have hsecond : 0 < ((N : ℝ) ^ L * (evalBound D N) ^ (j.1.1 + j.1.2)) ^ 2 := by
      positivity
    rw [Real.log_mul hfirst.ne' hsecond.ne', Real.log_pow]
    have hin : Real.log ((N : ℝ) ^ L * (evalBound D N) ^ (j.1.1 + j.1.2)) =
        (L : ℝ) * Real.log (N : ℝ) + (j.1.1 + j.1.2 : ℕ) * Real.log (evalBound D N) := by
      rw [Real.log_mul (pow_ne_zero _ hNpos.ne') (pow_ne_zero _ hBpos.ne'),
        Real.log_pow, Real.log_pow]
    rw [hin]
    push_cast
    rw [← hlogB]
    ring
  have hlogtwo : 0 ≤ Real.log (2 * (N : ℝ) * (L : ℝ)) := by
    have hNL : (1 : ℝ) ≤ (N : ℝ) * (L : ℝ) := by
      have h := mul_le_mul hN1 hL1 (by norm_num : (0 : ℝ) ≤ 1) hNpos.le
      simpa using h
    have htwo : (1 : ℝ) ≤ 2 * ((N : ℝ) * (L : ℝ)) := by nlinarith
    simpa [mul_assoc] using (Real.log_nonneg htwo)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hlogD : 0 ≤ Real.log (4 * (N : ℝ)) + 1 / 2 * Real.log (absD D) := by
    have h4N : 0 ≤ Real.log (4 * (N : ℝ)) := by
      apply Real.log_nonneg
      nlinarith
    have habs : 0 ≤ Real.log (absD D) := by
      apply Real.log_nonneg
      linarith [three_le_absD hD]
    nlinarith
  have hRHS : 0 ≤ (Ω.card : ℝ) * Real.log (2 * (N : ℝ) * (L : ℝ)) +
        2 * (L : ℝ) * (Ω.card : ℝ) * Real.log (N : ℝ) +
        ∑ q : ↥Ω, (((q.1.1 + q.1.2 : ℕ) : ℝ)) *
          (Real.log (4 * (N : ℝ)) + 1 / 2 * Real.log (absD D)) := by
    apply add_nonneg
    · exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hlogtwo) (by positivity)
    · exact Finset.sum_nonneg fun q hq => by positivity
  by_cases hM : bigM D N L Ω Z = 0
  · rw [hM]
    simpa using hRHS
  · have hMpos : 0 < |(bigM D N L Ω Z : ℝ)| := abs_pos.mpr (by exact_mod_cast hM)
    calc Real.log |(bigM D N L Ω Z : ℝ)|
        ≤ Real.log (∏ j : ↥Ω, (2 * (N : ℝ) * (L : ℝ)) *
          ((N : ℝ) ^ L * (evalBound D N) ^ (j.1.1 + j.1.2)) ^ 2) :=
          Real.log_le_log hMpos hprod
      _ = ∑ j : ↥Ω, Real.log ((2 * (N : ℝ) * (L : ℝ)) *
          ((N : ℝ) ^ L * (evalBound D N) ^ (j.1.1 + j.1.2)) ^ 2) := by
        apply Real.log_prod
        intro j hj
        have hfirst : 0 < 2 * (N : ℝ) * (L : ℝ) := by positivity
        have hsecond : 0 < ((N : ℝ) ^ L * (evalBound D N) ^ (j.1.1 + j.1.2)) ^ 2 := by
          positivity
        exact (mul_pos hfirst hsecond).ne'
      _ = ∑ q : ↥Ω, (Real.log (2 * (N : ℝ) * (L : ℝ)) +
          2 * (L : ℝ) * Real.log (N : ℝ) +
          (((q.1.1 + q.1.2 : ℕ) : ℝ)) *
            (Real.log (4 * (N : ℝ)) + 1 / 2 * Real.log (absD D))) := by
        exact Finset.sum_congr rfl fun q hq => hlogc q
      _ = (Ω.card : ℝ) * Real.log (2 * (N : ℝ) * (L : ℝ)) +
          2 * (L : ℝ) * (Ω.card : ℝ) * Real.log (N : ℝ) +
          ∑ q : ↥Ω, (((q.1.1 + q.1.2 : ℕ) : ℝ)) *
            (Real.log (4 * (N : ℝ)) + 1 / 2 * Real.log (absD D)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          Finset.univ_eq_attach, Finset.card_attach]
        ring

/-! ### Peer-library proof of the inert-Frobenius input

The block below proves `frobenius_inert` (previously a `sorry`) together with the derivative-level
consequence used by the `p`-adic step and the Leibniz rule for `coeffO`.  It is inserted in front
of the statement it discharges; everything is proved, no new `sorry` and no new axiom is
introduced. -/

open Polynomial

namespace Frob

variable {D : ℤ} {p : ℕ}

/-! ## 1. The Kronecker symbol at an odd prime is the Legendre symbol -/

lemma kroneckerPrime_eq_legendreSym (hp : p.Prime) (hp2 : p ≠ 2) :
    kroneckerPrime D p = @legendreSym p ⟨hp⟩ D := by
  rw [kroneckerPrime, if_neg hp2]
  exact (@jacobiSym.legendreSym.to_jacobiSym p ⟨hp⟩ D).symm

/-- **Euler's criterion in integral form**: at an odd prime `p` with `(D|p) = -1`,
`p` divides `D ^ (p / 2) + 1`. -/
theorem dvd_pow_div_two_add_one (hp : p.Prime) (hp2 : p ≠ 2)
    (hDp : kroneckerPrime D p = -1) : (p : ℤ) ∣ D ^ (p / 2) + 1 := by
  have hleg : @legendreSym p ⟨hp⟩ D = -1 := by
    rw [← kroneckerPrime_eq_legendreSym hp hp2]; exact hDp
  have hE : (D : ZMod p) ^ (p / 2) = -1 := by
    rw [← @legendreSym.eq_pow p ⟨hp⟩ D, hleg]; norm_num
  have h0 : ((D ^ (p / 2) + 1 : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [hE]; ring
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0


/-! ## 2. The model `(ℤ/p)[T]/(T² - D)` of `ℤ[√D]/pℤ[√D]` -/

/-- `(ℤ/p)[T]/(T² - D)`, the model of `ℤ[√D]/pℤ[√D]`. -/
abbrev QuadAlg (p : ℕ) (D : ℤ) : Type :=
  (ZMod p)[X] ⧸ Ideal.span ({X ^ 2 - C (D : ZMod p)} : Set ((ZMod p)[X]))

/-- The class of `√D` in `(ℤ/p)[T]/(T² - D)`. -/
noncomputable def QuadAlg.sqrt (p : ℕ) (D : ℤ) : QuadAlg p D :=
  Ideal.Quotient.mk _ (X : (ZMod p)[X])

/-- The class of `x + y √D` in `(ℤ/p)[T]/(T² - D)`. -/
noncomputable def QuadAlg.mk (p : ℕ) (D : ℤ) (x y : ℤ) : QuadAlg p D :=
  Ideal.Quotient.mk _ (C (x : ZMod p) + C (y : ZMod p) * X)

/-- The integral cast in `QuadAlg p D` is the class of the constant polynomial. -/
theorem intCast_eq_mk_C (p : ℕ) (D : ℤ) (x : ℤ) :
    ((x : ℤ) : QuadAlg p D) =
      Ideal.Quotient.mk (Ideal.span ({X ^ 2 - C (D : ZMod p)} : Set ((ZMod p)[X])))
        (C (x : ZMod p)) := by
  simpa only [← Polynomial.C_eq_intCast] using
    (map_intCast (Ideal.Quotient.mk
      (Ideal.span ({X ^ 2 - C (D : ZMod p)} : Set ((ZMod p)[X])))) x).symm

theorem sq_sqrt (p : ℕ) (D : ℤ) :
    QuadAlg.sqrt p D * QuadAlg.sqrt p D = ((D : ℤ) : QuadAlg p D) := by
  have hX : QuadAlg.sqrt p D * QuadAlg.sqrt p D =
      Ideal.Quotient.mk _ ((X : (ZMod p)[X]) ^ 2) := by
    rw [QuadAlg.sqrt, ← map_mul, ← pow_two]
  rw [hX]
  have hcast := intCast_eq_mk_C p D D
  refine (show Ideal.Quotient.mk _ ((X : (ZMod p)[X]) ^ 2)
      = Ideal.Quotient.mk _ (C (D : ZMod p)) from ?_).trans hcast
  rw [Ideal.Quotient.eq]
  exact Ideal.subset_span (by simp)

/-- Auxiliary identity `a ^ (2k+1) + a = a ((a^2)^k + 1)`. -/
theorem pow_odd_add_self {R : Type*} [CommRing R] (a : R) (k : ℕ) :
    a ^ (2 * k + 1) + a = a * ((a ^ 2) ^ k + 1) := by
  rw [pow_succ', pow_mul]
  ring

/-- `T ^ 2 - D` divides `T ^ p + T` over `ℤ/p` when `D ^ (p/2) = -1`: the
arithmetic content of the inert case. -/
theorem dvd_X_pow_add_X (hp : p.Prime) (hp2 : p ≠ 2)
    (hD : (D : ZMod p) ^ (p / 2) = -1) :
    (X ^ 2 - C (D : ZMod p)) ∣ (X ^ p + X : (ZMod p)[X]) := by
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
  have hXp : (X : (ZMod p)[X]) ^ p = X ^ (2 * k + 1) := by rw [hk]
  have hk1 : k = (p - 1) / 2 := by omega
  have hCk : C ((D : ZMod p) ^ k) = (-1 : (ZMod p)[X]) := by
    rw [hk1]
    have hpk : p / 2 = (p - 1) / 2 := by omega
    rw [← hpk, hD]
    simp
  have hsub' : (X ^ 2 - C (D : ZMod p)) ∣ (X ^ 2) ^ k - (C (D : ZMod p)) ^ k :=
    sub_dvd_pow_sub_pow (X ^ 2) (C (D : ZMod p)) k
  have hsub : (X ^ 2 - C (D : ZMod p)) ∣ (X ^ 2) ^ k - C ((D : ZMod p) ^ k) := by
    simpa only [map_pow] using hsub'
  have h1 : (X : (ZMod p)[X]) ^ p + X = X ^ (2 * k + 1) + X := by rw [hXp]
  have h2 : (X : (ZMod p)[X]) ^ (2 * k + 1) + X = X * ((X ^ 2) ^ k + 1) :=
    pow_odd_add_self _ k
  have h3 : X * ((X ^ 2) ^ k + 1) = X * ((X ^ 2) ^ k - C ((D : ZMod p) ^ k)) := by
    rw [hCk]; ring
  rw [h1.trans (h2.trans h3)]
  exact dvd_mul_of_dvd_right hsub X

/-- **Frobenius in `ℤ[√D]/pℤ[√D]`, inert case**: `z ^ p = σ z`. -/
theorem quad_frobenius (hp : p.Prime) (hp2 : p ≠ 2)
    (hD : (D : ZMod p) ^ (p / 2) = -1) (x y : ℤ) :
    (QuadAlg.mk p D x y) ^ p = QuadAlg.mk p D x (-y) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hdiv : (X ^ 2 - C (D : ZMod p)) ∣ (X ^ p + X : (ZMod p)[X]) :=
    dvd_X_pow_add_X hp hp2 hD
  have hFD : (C (x : ZMod p) + C (y : ZMod p) * X : (ZMod p)[X]) ^ p =
      C (x : ZMod p) + C (y : ZMod p) * X ^ p := by
    rw [add_pow_char, mul_pow, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card]
  have hsub : (X ^ 2 - C (D : ZMod p)) ∣
      ((C (x : ZMod p) + C (y : ZMod p) * X) ^ p -
        (C (x : ZMod p) - C (y : ZMod p) * X)) := by
    rw [hFD]
    have : (C (x : ZMod p) + C (y : ZMod p) * X ^ p) -
        (C (x : ZMod p) - C (y : ZMod p) * X) = C (y : ZMod p) * (X ^ p + X) := by ring
    rw [this]
    exact dvd_mul_of_dvd_right hdiv _
  have hmk : (QuadAlg.mk p D x y) ^ p = Ideal.Quotient.mk
      (Ideal.span ({X ^ 2 - C (D : ZMod p)} : Set ((ZMod p)[X])))
      ((C (x : ZMod p) + C (y : ZMod p) * X) ^ p) := by
    rw [QuadAlg.mk, ← map_pow]
  have hR : QuadAlg.mk p D x (-y) = Ideal.Quotient.mk
      (Ideal.span ({X ^ 2 - C (D : ZMod p)} : Set ((ZMod p)[X])))
      (C (x : ZMod p) - C (y : ZMod p) * X) := by
    rw [QuadAlg.mk, Int.cast_neg, map_neg, neg_mul]
    congr 1
    ring
  rw [hmk, hR]
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hsub)


/-! ## 3. The kernel of `ℤ√D → QuadAlg p D` is `p ℤ√D` -/

/-- A polynomial of `T`-degree at most one divisible by the monic `T² - D` vanishes. -/
theorem eq_zero_of_dvd_of_natDegree_le_one (hp : p.Prime) {f : (ZMod p)[X]}
    (hdiv : (X ^ 2 - C (D : ZMod p)) ∣ f) (hdeg : f.natDegree ≤ 1) : f = 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  by_contra hne
  have h2 : (X ^ 2 - C (D : ZMod p)).natDegree ≤ f.natDegree :=
    Polynomial.natDegree_le_of_dvd hdiv hne
  rw [Polynomial.natDegree_X_pow_sub_C] at h2
  omega

/-- `x + y √D` vanishes in `(ℤ/p)[T]/(T² - D)` iff both coordinates vanish mod `p`. -/
theorem mk_eq_zero_iff (hp : p.Prime) {a b : ℤ} :
    QuadAlg.mk p D a b = (0 : QuadAlg p D) ↔
      ((a : ZMod p) = 0 ∧ (b : ZMod p) = 0) := by
  haveI : Fact p.Prime := ⟨hp⟩
  constructor
  · intro h
    have hmem : (C (a : ZMod p) + C (b : ZMod p) * X : (ZMod p)[X]) ∈
        Ideal.span ({X ^ 2 - C (D : ZMod p)} : Set ((ZMod p)[X])) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      exact h
    rw [Ideal.mem_span_singleton] at hmem
    have hdeg : (C (a : ZMod p) + C (b : ZMod p) * X : (ZMod p)[X]).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · simp
      · calc (C (b : ZMod p) * X : (ZMod p)[X]).natDegree
            ≤ (C (b : ZMod p)).natDegree + (X : (ZMod p)[X]).natDegree :=
              Polynomial.natDegree_mul_le
          _ = 1 := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
    have hf : (C (a : ZMod p) + C (b : ZMod p) * X : (ZMod p)[X]) = 0 :=
      eq_zero_of_dvd_of_natDegree_le_one hp hmem hdeg
    constructor
    · have h0 := congrArg (fun f : (ZMod p)[X] => f.coeff 0) hf
      simpa using h0
    · have h1 := congrArg (fun f : (ZMod p)[X] => f.coeff 1) hf
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, if_pos rfl, mul_one,
        Polynomial.coeff_C, if_neg (by norm_num : (1 : ℕ) ≠ 0), zero_add] at h1
      simpa using h1
  · rintro ⟨ha, hb⟩
    rw [QuadAlg.mk, ha, hb]
    simp


/-! ## 4. The reduction map and the integral divisibility -/

/-- The reduction homomorphism `ℤ√D →+* (ℤ/p)[T]/(T² - D)`; it sends `√D` to the class of `T`. -/
noncomputable def redHom (p : ℕ) (D : ℤ) : ℤ√D →+* QuadAlg p D :=
  Zsqrtd.lift ⟨QuadAlg.sqrt p D, sq_sqrt p D⟩

theorem redHom_apply (p : ℕ) (D : ℤ) (x y : ℤ) :
    redHom p D ⟨x, y⟩ = (x : QuadAlg p D) + (y : QuadAlg p D) * QuadAlg.sqrt p D := rfl

/-- The reduction map is `⟨x, y⟩ ↦ x + y T`. -/
theorem redHom_mk (p : ℕ) (D : ℤ) (x y : ℤ) :
    redHom p D ⟨x, y⟩ = QuadAlg.mk p D x y := by
  rw [redHom_apply, QuadAlg.mk, map_add, map_mul, QuadAlg.sqrt,
    ← intCast_eq_mk_C p D x, ← intCast_eq_mk_C p D y]

/-- Euler's criterion at an inert odd prime, in `ZMod p` form. -/
theorem zmod_pow_div_two_eq_neg_one (hp : p.Prime) (hp2 : p ≠ 2)
    (hDp : kroneckerPrime D p = -1) : (D : ZMod p) ^ (p / 2) = -1 := by
  have hleg : @legendreSym p ⟨hp⟩ D = -1 := by
    rw [← kroneckerPrime_eq_legendreSym hp hp2]; exact hDp
  rw [← @legendreSym.eq_pow p ⟨hp⟩ D, hleg]
  norm_num

/-- An element of `ℤ√D` whose reduction modulo `p` vanishes has both coordinates
divisible by `p`. -/
theorem dvd_coords_of_redHom_eq_zero (hp : p.Prime) {z : ℤ√D}
    (hz : redHom p D z = 0) : (p : ℤ) ∣ z.re ∧ (p : ℤ) ∣ z.im := by
  obtain ⟨x, y⟩ := z
  rw [redHom_mk] at hz
  obtain ⟨hx, hy⟩ := (mk_eq_zero_iff hp).mp hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx,
    (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy⟩

/-- **The inert-Frobenius divisibility, integral form**: for an odd prime `p` with
`(D|p) = -1`, `p` divides `A ^ p - star A` in `ℤ√D` for every `A`. -/
theorem frobenius_inert_proof (hD : IsFundamentalDiscriminant D) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hDp : kroneckerPrime D p = -1) (A : ℤ√D) :
    (p : ℤ√D) ∣ A ^ p - star A := by
  have hE := zmod_pow_div_two_eq_neg_one (D := D) hp hp2 hDp
  obtain ⟨a, b⟩ := A
  have hquad : QuadAlg.mk p D a b ^ p = QuadAlg.mk p D a (-b) := quad_frobenius hp hp2 hE a b
  have hred : redHom p D ((⟨a, b⟩ : ℤ√D) ^ p - star ⟨a, b⟩) = 0 := by
    rw [map_sub, map_pow, redHom_mk, hquad, Zsqrtd.star_mk, redHom_mk, sub_self]
  have hcoords := dvd_coords_of_redHom_eq_zero (D := D) hp hred
  rw [show ((p : ℤ√D)) = ((p : ℤ) : ℤ√D) from by push_cast; rfl, Zsqrtd.intCast_dvd]
  exact hcoords


/-! ## 5. The consequence consumed by the `p`-adic (determinant) step

The determinant step uses that every derivative of `z ^ p - w` at the point
`(A, star A) = (z_i, σ z_i)` is divisible by `p` (in the notation of
`Theorem5_2.lean`, `p` divides the `ℓ`-th `coeffO` of the difference of the two
monomials `z ^ p` and `w`).  This is the form in which the inert Frobenius
enters the construction of the modified rows `T_j = z ^ (r mod p)
(z ^ p - w) ^ (r / p) w ^ s`. -/

/-- `p` divides the falling factorial `p.descFactorial ℓ` for `ℓ ≥ 1`. -/
theorem dvd_descFactorial_self {p : ℕ} (hp : p.Prime) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    p ∣ p.descFactorial ℓ := by
  rw [Nat.descFactorial_eq_prod_range]
  have h := Finset.dvd_prod_of_mem (fun i => p - i) (Finset.mem_range.mpr hℓ)
  simpa using h

/-- **The `p`-adic input of the determinant step**: every derivative order `ℓ` of
`z ^ p - w` at `(A, star A)` lies in `p · ℤ√D`. -/
theorem dvd_coeffO_sub (hD : IsFundamentalDiscriminant D) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hDp : kroneckerPrime D p = -1)
    (ℓ : ℕ) (A : ℤ√D) :
    (p : ℤ√D) ∣ coeffO D p 0 ℓ A - coeffO D 0 1 ℓ A := by
  rcases Nat.eq_zero_or_pos ℓ with hℓ | hℓ
  · subst hℓ
    have h1 : coeffO D p 0 0 A = A ^ p := by simp [coeffO]
    have h2 : coeffO D 0 1 0 A = star A := by simp [coeffO]
    rw [h1, h2]
    exact frobenius_inert_proof hD hp hp2 hDp A
  · obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
    have h2 : coeffO D 0 1 (k + 1) A = 0 := by
      simp [coeffO]
    obtain ⟨m, hm⟩ := dvd_descFactorial_self hp (Nat.succ_pos k)
    have h1 : (p : ℤ√D) ∣ coeffO D p 0 (k + 1) A := by
      refine ⟨(m : ℤ√D) * A ^ (p - (k + 1)), ?_⟩
      have hcast : ((p.descFactorial (k + 1) : ℕ) : ℤ√D) =
          (p : ℤ√D) * (m : ℤ√D) := by
        rw [hm]; push_cast; ring
      rw [coeffO, hcast, pow_zero, mul_one]
      ring
    rw [h2, sub_zero]
    exact h1

/-- Powers of the derivative values of `z ^ p - w` are divisible by the
corresponding power of `p` (the exact form needed for `(z ^ p - w) ^ (r / p)`). -/
theorem pow_dvd_coeffO_sub_pow (hD : IsFundamentalDiscriminant D) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hDp : kroneckerPrime D p = -1)
    (ℓ n : ℕ) (A : ℤ√D) :
    (p : ℤ√D) ^ n ∣ (coeffO D p 0 ℓ A - coeffO D 0 1 ℓ A) ^ n :=
  pow_dvd_pow_of_dvd (dvd_coeffO_sub hD hp hp2 hDp ℓ A) n


/-! ## 6. The Leibniz rule for `coeffO` (formal tool for the modified-row step)

`coeffO D r s ℓ A` is the `ℓ`-th ordinary `z`-derivative of `z ^ r * w ^ s` at `(A, star A)`.
Read through Mathlib's iterated Leibniz rule `Polynomial.iterate_derivative_mul`, this gives a
binomial convolution formula, which is the formal step any product argument for the modified
rows `z ^ (r mod p) (z ^ p - w) ^ (r / p) w ^ s` needs. -/

/-- `coeffO` is the evaluation of the `ℓ`-th ordinary derivative of the monomial. -/
theorem coeffO_eq_eval (D : ℤ) (r s ℓ : ℕ) (A : ℤ√D) :
    coeffO D r s ℓ A =
      (Polynomial.derivative^[ℓ] ((X : (ℤ√D)[X]) ^ r * C ((star A) ^ s))).eval A := by
  rw [mul_comm, Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_X_pow_eq_smul,
    Polynomial.smul_eq_C_mul, coeffO]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring


/-- **Leibniz rule for `coeffO`**: the `ℓ`-th `z`-jet of a product of two monomials
is the binomial convolution of the jets of the factors (Mathlib's iterated Leibniz
rule `Polynomial.iterate_derivative_mul`, read through `coeffO_eq_eval`). -/
theorem coeffO_add (D : ℤ) (r r' s s' ℓ : ℕ) (A : ℤ√D) :
    coeffO D (r + r') (s + s') ℓ A =
      ∑ k ∈ Finset.range (ℓ + 1),
        ((ℓ.choose k : ℕ) : ℤ√D) * coeffO D r s (ℓ - k) A * coeffO D r' s' k A := by
  have hfac : ((X : (ℤ√D)[X]) ^ (r + r') * C ((star A) ^ (s + s')))
      = ((X : (ℤ√D)[X]) ^ r * C ((star A) ^ s)) *
        (X ^ r' * C ((star A) ^ s')) := by
    rw [pow_add, pow_add, map_mul]; ring
  rw [coeffO_eq_eval, hfac, Polynomial.iterate_derivative_mul, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_mul,
    ← coeffO_eq_eval, ← coeffO_eq_eval]
  ring


/-! ## 7. The split case: the other half of the paper's Lemma `legendre-frobenius`

Theorem 5.2 only uses the inert case; this section is included so that the file covers
the whole lemma (`(D|p) = 1` gives `z ^ p = z` modulo `p`). -/

/-- `T² - D` divides `T^p - T` over `ℤ/p` when `D^(p/2) = 1` (split prime). -/
theorem dvd_X_pow_sub_X (hp : p.Prime) (hp2 : p ≠ 2)
    (hD : (D : ZMod p) ^ (p / 2) = 1) :
    (X ^ 2 - C (D : ZMod p)) ∣ (X ^ p - X : (ZMod p)[X]) := by
  obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega⟩
  have hk' : k = p / 2 := by omega
  have hsub' : (X ^ 2 - C (D : ZMod p)) ∣ (X ^ 2) ^ k - (C (D : ZMod p)) ^ k :=
    sub_dvd_pow_sub_pow (X ^ 2) (C (D : ZMod p)) k
  have hsub : (X ^ 2 - C (D : ZMod p)) ∣ (X ^ 2) ^ k - 1 := by
    have hCk : C ((D : ZMod p) ^ k) = (1 : (ZMod p)[X]) := by
      rw [hk', hD]; simp
    rw [← hCk]
    simpa only [map_pow] using hsub'
  have hXp : ((X : (ZMod p)[X]) ^ p - X) = X * ((X ^ 2) ^ k - 1) := by
    have h1 : (X : (ZMod p)[X]) ^ p = X ^ (2 * k + 1) := by rw [hk]
    rw [h1, pow_succ', pow_mul]; ring
  rw [hXp]
  exact dvd_mul_of_dvd_right hsub X

/-- **Frobenius in `ℤ[√D]/pℤ[√D]`, split case**: `z ^ p = z`. -/
theorem quad_frobenius_split (hp : p.Prime) (hp2 : p ≠ 2)
    (hD : (D : ZMod p) ^ (p / 2) = 1) (x y : ℤ) :
    (QuadAlg.mk p D x y) ^ p = QuadAlg.mk p D x y := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hdiv := dvd_X_pow_sub_X hp hp2 hD
  have hFD : (C (x : ZMod p) + C (y : ZMod p) * X : (ZMod p)[X]) ^ p =
      C (x : ZMod p) + C (y : ZMod p) * X ^ p := by
    rw [add_pow_char, mul_pow, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card]
  have hsub : (X ^ 2 - C (D : ZMod p)) ∣
      ((C (x : ZMod p) + C (y : ZMod p) * X) ^ p -
        (C (x : ZMod p) + C (y : ZMod p) * X)) := by
    rw [hFD]
    have : (C (x : ZMod p) + C (y : ZMod p) * X ^ p) -
        (C (x : ZMod p) + C (y : ZMod p) * X) = C (y : ZMod p) * (X ^ p - X) := by ring
    rw [this]
    exact dvd_mul_of_dvd_right hdiv _
  rw [show (QuadAlg.mk p D x y) ^ p =
      Ideal.Quotient.mk (Ideal.span ({X ^ 2 - C (D : ZMod p)} : Set ((ZMod p)[X])))
        ((C (x : ZMod p) + C (y : ZMod p) * X) ^ p) from by rw [QuadAlg.mk, ← map_pow],
    show QuadAlg.mk p D x y =
      Ideal.Quotient.mk (Ideal.span ({X ^ 2 - C (D : ZMod p)} : Set ((ZMod p)[X])))
        (C (x : ZMod p) + C (y : ZMod p) * X) from rfl]
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hsub)

/-- **Split case of the paper's Lemma `legendre-frobenius`, integral form**: for an odd prime `p`
with `(D|p) = 1`, `p` divides `A ^ p - A` in `ℤ√D` for every `A`.  (Not needed by Theorem 5.2,
which only uses the inert case; included so that the file covers the whole lemma.) -/
theorem frobenius_split_proof (hD : IsFundamentalDiscriminant D) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hDp : kroneckerPrime D p = 1) (A : ℤ√D) :
    (p : ℤ√D) ∣ A ^ p - A := by
  have hE : (D : ZMod p) ^ (p / 2) = 1 := by
    have hleg : @legendreSym p ⟨hp⟩ D = 1 := by
      rw [← kroneckerPrime_eq_legendreSym hp hp2]; exact hDp
    rw [← @legendreSym.eq_pow p ⟨hp⟩ D, hleg]
    norm_num
  obtain ⟨a, b⟩ := A
  have hquad := quad_frobenius_split hp hp2 hE a b
  have hred : redHom p D ((⟨a, b⟩ : ℤ√D) ^ p - ⟨a, b⟩) = 0 := by
    rw [map_sub, map_pow, redHom_mk, hquad, sub_self]
  have hcoords := dvd_coords_of_redHom_eq_zero (D := D) hp hred
  rw [show ((p : ℤ√D)) = ((p : ℤ) : ℤ√D) from by push_cast; rfl, Zsqrtd.intCast_dvd]
  exact hcoords


end Frob

/-- The inert case of `legendre-frobenius`, used for every odd prime in the
`p`-adic step. -/
theorem frobenius_inert (hD : IsFundamentalDiscriminant D)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hDp : kroneckerPrime D p = -1)
    (A : ℤ√D) : (p : ℤ√D) ∣ A ^ p - star A :=
  Frob.frobenius_inert_proof hD hp hp2 hDp A

namespace PadicM7

/-! ## 1. Determinant divisibility from row-wise valuations -/

theorem pow_sum_eq_prod_pow {ι : Type*} (s : Finset ι) (b : ℤ) (f : ι → ℕ) :
    b ^ (∑ i ∈ s, f i) = ∏ i ∈ s, b ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, pow_add, ih]

/-- If every entry `M i j` is divisible by `p^(a i + a j)`, then `det M` is divisible by
`p^(2 * ∑ i, a i)`. -/
theorem det_dvd_of_pow_dvd_entries {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (p : ℕ) (a : ι → ℕ)
    (h : ∀ i j, (p : ℤ) ^ (a i + a j) ∣ M i j) :
    (p : ℤ) ^ (2 * ∑ i, a i) ∣ M.det := by
  classical
  rw [Matrix.det_apply']
  refine Finset.dvd_sum fun σ _ => ?_
  have hprod : (p : ℤ) ^ (∑ i, (a (σ i) + a i)) ∣ ∏ i, M (σ i) i := by
    rw [pow_sum_eq_prod_pow]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => h (σ i) i
  have hsum : (∑ i, (a (σ i) + a i)) = 2 * ∑ i, a i := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp σ a]; ring
  rw [hsum] at hprod
  exact dvd_mul_of_dvd_right hprod _

/-! ## 2. The modified-exponent expansion -/

/-- **Expansion of a monomial in the modified monomials.**
`z^(a+p n) w^s = ∑_{m ≤ n} C(n,m) z^a (z^p - w)^m w^(s+n-m)`, an identity in any
commutative ring. -/
theorem monomial_eq_sum_modified {R : Type*} [CommRing R] (x c : R) (p a n s : ℕ) :
    x ^ (a + p * n) * c ^ s =
      ∑ m ∈ range (n + 1),
        (n.choose m : R) * (x ^ a * (x ^ p - c) ^ m * c ^ (s + n - m)) := by
  have hx : x ^ (a + p * n) = x ^ a * (x ^ p) ^ n := by rw [pow_add, pow_mul]
  rw [hx, ← sub_add_cancel (x ^ p) c, add_pow, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmn : m ≤ n := by simpa using hm
  rw [show s + n - m = n - m + s by omega, pow_add]
  ring

/-! ## 3. Closure of `Omega` under the substitutions of the expansion -/

/-- **Closure of `Omega` under `(r,s) ↦ (r-p, s+1)`**, in the form actually needed: the
monomials `z^(a+pm) w^(s+n-m)` occurring in the expansion of the `(r,s)`-th modified row
all lie in `Omega`, provided `p₀ ≤ p`.  This is where the hypothesis `p₀ ≤ p` of
`padic_divisibility` is used. -/
theorem Omega_expansion_mem {N : ℕ} {p₀ : ℝ} (hp₀ : 1 ≤ p₀) {p : ℕ} (hp : 1 ≤ p)
    (hp₀p : p₀ ≤ (p : ℝ)) {r s : ℕ} (hrs : (r, s) ∈ Omega N p₀) {m : ℕ}
    (hm : m ≤ r / p) : (r % p + p * m, s + r / p - m) ∈ Omega N p₀ := by
  obtain ⟨hrN, hsN, hmain⟩ := mem_Omega_iff.mp hrs
  have hp0 : (0:ℝ) < (p:ℝ) := by exact_mod_cast hp
  have hp₀0 : (0:ℝ) < p₀ := lt_of_lt_of_le (by norm_num) hp₀
  have hn : r / p ≤ r := Nat.div_le_self r p
  have hcast : ((r % p + p * m : ℕ) : ℝ) + p₀ * ((s + r / p - m : ℕ) : ℝ)
      = ((r : ℝ) + p₀ * (s : ℝ)) - (((r / p : ℕ) : ℝ) - (m : ℝ)) * ((p : ℝ) - p₀) := by
    have hdiv : ((r % p : ℕ) : ℝ) + (p : ℝ) * ((r / p : ℕ) : ℝ) = (r : ℝ) := by
      have h : r % p + p * (r / p) = r := Nat.mod_add_div r p
      exact_mod_cast h
    have hsm : ((s + r / p - m : ℕ) : ℝ) = (s : ℝ) + ((r / p : ℕ) : ℝ) - (m : ℝ) := by
      rw [Nat.cast_sub (by omega : m ≤ s + r / p), Nat.cast_add]
    rw [hsm]
    push_cast
    nlinarith [hdiv]
  have hnonneg : 0 ≤ (((r / p : ℕ) : ℝ) - (m : ℝ)) * ((p : ℝ) - p₀) := by
    have h1 : (m : ℝ) ≤ ((r / p : ℕ) : ℝ) := by exact_mod_cast hm
    have h2 : p₀ ≤ (p : ℝ) := hp₀p
    nlinarith
  have hle : ((r % p + p * m : ℕ) : ℝ) + p₀ * ((s + r / p - m : ℕ) : ℝ)
      < (N : ℝ) := by
    rw [hcast]; linarith
  have hab : ((r % p + p * m : ℕ) : ℝ) ≤
      ((r % p + p * m : ℕ) : ℝ) + p₀ * ((s + r / p - m : ℕ) : ℝ) := by
    have : 0 ≤ p₀ * ((s + r / p - m : ℕ) : ℝ) := by positivity
    linarith
  have hsb : ((s + r / p - m : ℕ) : ℝ) ≤
      ((r % p + p * m : ℕ) : ℝ) + p₀ * ((s + r / p - m : ℕ) : ℝ) := by
    have h1 : (0:ℝ) ≤ ((r % p + p * m : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : ((s + r / p - m : ℕ) : ℝ) ≤ p₀ * ((s + r / p - m : ℕ) : ℝ) := by
      have h3 : (0:ℝ) ≤ ((s + r / p - m : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    linarith
  rw [mem_Omega_iff]
  refine ⟨by exact_mod_cast lt_of_le_of_lt hab hle, by exact_mod_cast lt_of_le_of_lt hsb hle, hle⟩

/-! ## 4. Derivative divisibility for the modified monomials -/

section Derivative

variable {R : Type*} [CommRing R]

/-- For `1 ≤ j`, the prime `p` divides the `j`-th derivative of `X^p - C c`. -/
theorem C_dvd_iterate_derivative_X_pow_sub_C (c : R) {p j : ℕ} (hj : 1 ≤ j) :
    (Polynomial.C (p : R)) ∣
      Polynomial.derivative^[j] ((Polynomial.X : R[X]) ^ p - Polynomial.C c) := by
  have hjc : 0 < j := Nat.lt_of_lt_of_le Nat.zero_lt_one hj
  rw [Polynomial.iterate_derivative_sub, Polynomial.iterate_derivative_X_pow_eq_C_mul,
    Polynomial.iterate_derivative_C hjc, sub_zero]
  have hdvd : p ∣ p.descFactorial j := by
    rw [Nat.descFactorial_eq_prod_range]
    simpa using (Finset.dvd_prod_of_mem (fun i => p - i) (s := Finset.range j) (a := 0)
      (Finset.mem_range.mpr (by omega)))
  obtain ⟨k, hk⟩ := hdvd
  rw [hk]
  refine ⟨Polynomial.C (k : R) * Polynomial.X ^ (p - j), ?_⟩
  rw [Nat.cast_mul, Polynomial.C_mul, mul_assoc]

/-- **Core `p`-adic input.**  If `p ∣ A^p - c` in a commutative ring `R`, then `p^n`
divides the `k`-th derivative at `A` of `(X^p - c)^n`, for every `k`. -/
theorem dvd_eval_iterate_derivative_pow (A c : R) (p : ℕ)
    (hp : (p : R) ∣ A ^ p - c) :
    ∀ n k : ℕ, (p : R) ^ n ∣
      Polynomial.eval A (Polynomial.derivative^[k]
        (((Polynomial.X : R[X]) ^ p - Polynomial.C c) ^ n)) := by
  intro n
  induction n with
  | zero => intro k; simp
  | succ n ih =>
    intro k
    set g : R[X] := (Polynomial.X : R[X]) ^ p - Polynomial.C c with hg
    have hgn : g ^ (n + 1) = g ^ n * g := pow_succ g n
    have hkey : ∀ x y : R, (p : R) ^ n ∣ x → (p : R) ∣ y → (p : R) ^ (n + 1) ∣ x * y := by
      intro x y hx hy
      obtain ⟨x', rfl⟩ := hx
      obtain ⟨y', rfl⟩ := hy
      refine ⟨x' * y', ?_⟩
      rw [pow_succ]
      ring
    rw [hgn, Polynomial.iterate_derivative_mul, Polynomial.eval_finsetSum]
    refine Finset.dvd_sum fun j hj => ?_
    have hval : Polynomial.eval A
        ((k.choose j) • (Polynomial.derivative^[k - j] (g ^ n) * Polynomial.derivative^[j] g))
        = (k.choose j : R) * (Polynomial.eval A (Polynomial.derivative^[k - j] (g ^ n))
            * Polynomial.eval A (Polynomial.derivative^[j] g)) := by
      simp only [nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_natCast]
    rw [hval]
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · subst hj0
      rw [Nat.sub_zero, Function.iterate_zero_apply]
      have hgA : Polynomial.eval A g = A ^ p - c := by simp [hg]
      obtain ⟨u, hu⟩ := ih (k := k)
      have hy : (p : R) ∣ Polynomial.eval A g := by rw [hgA]; exact hp
      obtain ⟨y', hy'⟩ := hy
      rw [hu, hy']
      refine ⟨(k.choose 0 : R) * (u * y'), ?_⟩
      rw [pow_succ]
      ring
    · have hpdvd : (Polynomial.C (p : R)) ∣ Polynomial.derivative^[j] g := by
        rw [hg]; exact C_dvd_iterate_derivative_X_pow_sub_C c hjpos
      obtain ⟨Q, hQ⟩ := hpdvd
      have hy : (p : R) ∣ Polynomial.eval A (Polynomial.derivative^[j] g) := by
        rw [hQ, Polynomial.eval_mul, Polynomial.eval_C]
        exact dvd_mul_right _ _
      obtain ⟨u, hu⟩ := ih (k := k - j)
      obtain ⟨y', hy'⟩ := hkey (Polynomial.eval A (Polynomial.derivative^[k - j] (g ^ n)))
        (Polynomial.eval A (Polynomial.derivative^[j] g)) ⟨u, hu⟩ hy
      refine ⟨(k.choose j : R) * y', ?_⟩
      rw [hy']; ring

/-- **Divisibility of every derivative of a modified monomial.**
`p^n ∣ ∂_z^ℓ [ z^a (z^p - w)^n w^s ]` at `z = A`, `w = c`, given `p ∣ A^p - c`. -/
theorem dvd_eval_iterate_derivative_T (A c : R) (p : ℕ) (hp : (p : R) ∣ A ^ p - c)
    (a n s ℓ : ℕ) :
    (p : R) ^ n ∣ Polynomial.eval A (Polynomial.derivative^[ℓ]
      (((Polynomial.X : R[X]) ^ a * ((Polynomial.X : R[X]) ^ p - Polynomial.C c) ^ n)
        * Polynomial.C (c ^ s))) := by
  have hpoly : (Polynomial.X : R[X]) ^ a * ((Polynomial.X : R[X]) ^ p - Polynomial.C c) ^ n
        * Polynomial.C (c ^ s)
      = (Polynomial.C (c ^ s) * (Polynomial.X : R[X]) ^ a)
        * ((Polynomial.X : R[X]) ^ p - Polynomial.C c) ^ n := by ring
  rw [hpoly, Polynomial.iterate_derivative_mul, Polynomial.eval_finsetSum]
  refine Finset.dvd_sum fun j hj => ?_
  have hval : Polynomial.eval A
      ((ℓ.choose j) • (Polynomial.derivative^[ℓ - j] (Polynomial.C (c ^ s) * (Polynomial.X : R[X]) ^ a)
        * Polynomial.derivative^[j] (((Polynomial.X : R[X]) ^ p - Polynomial.C c) ^ n)))
      = (ℓ.choose j : R) * (Polynomial.eval A (Polynomial.derivative^[ℓ - j]
          (Polynomial.C (c ^ s) * (Polynomial.X : R[X]) ^ a))
        * Polynomial.eval A (Polynomial.derivative^[j]
          (((Polynomial.X : R[X]) ^ p - Polynomial.C c) ^ n))) := by
    simp only [nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_natCast]
  rw [hval]
  obtain ⟨z, hz⟩ := dvd_eval_iterate_derivative_pow A c p hp n j
  refine ⟨(ℓ.choose j : R) * (Polynomial.eval A (Polynomial.derivative^[ℓ - j]
    (Polynomial.C (c ^ s) * (Polynomial.X : R[X]) ^ a)) * z), ?_⟩
  rw [hz]
  ring

/-- **Evaluation of the derivative of a monomial.**  Identifies `coeffO` with the
derivative of `z^r w^s` evaluated at `(A, star A)`. -/
theorem eval_iterate_derivative_X_pow_mul_C (A c : R) (r s ℓ : ℕ) :
    Polynomial.eval A (Polynomial.derivative^[ℓ]
        ((Polynomial.X : R[X]) ^ r * Polynomial.C (c ^ s)))
      = ((r.descFactorial ℓ : ℕ) : R) * A ^ (r - ℓ) * c ^ s := by
  rw [mul_comm ((Polynomial.X : R[X]) ^ r) (Polynomial.C (c ^ s)),
    Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_X_pow_eq_C_mul]
  simp [mul_assoc, mul_comm]

end Derivative

/-! ## 5. The modified rows `Tcoeff` -/

/-- The modified monomial `z^(r%p) (z^p - w)^(r/p) w^s`, with `w` specialised to the
conjugate of the evaluation point. -/
noncomputable def Tpoly (D : ℤ) (p r s : ℕ) (c : ℤ√D) : (ℤ√D)[X] :=
  (Polynomial.X : (ℤ√D)[X]) ^ (r % p)
    * ((Polynomial.X : (ℤ√D)[X]) ^ p - Polynomial.C c) ^ (r / p)
    * Polynomial.C (c ^ s)

/-- `∂_z^ℓ` of the modified monomial at `z = A`, `w = star A`. -/
noncomputable def Tcoeff (D : ℤ) (p r s ℓ : ℕ) (A : ℤ√D) : ℤ√D :=
  Polynomial.eval A (Polynomial.derivative^[ℓ] (Tpoly D p r s (star A)))

/-- `coeffO` is the derivative of the monomial polynomial. -/
theorem coeffO_eq_eval (D : ℤ) (r s ℓ : ℕ) (A : ℤ√D) :
    coeffO D r s ℓ A = Polynomial.eval A (Polynomial.derivative^[ℓ]
      ((Polynomial.X : (ℤ√D)[X]) ^ r * Polynomial.C ((star A) ^ s))) :=
  (eval_iterate_derivative_X_pow_mul_C A (star A) r s ℓ).symm

/-- `Tcoeff` at the index `(a + p m, s)` is the derivative of the `m`-th modified
monomial, for `a < p`. -/
theorem Tcoeff_add_mul (D : ℤ) {p a m s ℓ : ℕ} (ha : a < p) (A : ℤ√D) :
    Tcoeff D p (a + p * m) s ℓ A = Polynomial.eval A (Polynomial.derivative^[ℓ]
      (((Polynomial.X : (ℤ√D)[X]) ^ a
        * ((Polynomial.X : (ℤ√D)[X]) ^ p - Polynomial.C (star A)) ^ m)
        * Polynomial.C ((star A) ^ s))) := by
  have hp : 0 < p := lt_of_le_of_lt (Nat.zero_le a) ha
  have h1 : (a + p * m) % p = a := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have h2 : (a + p * m) / p = m := by
    rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt ha, Nat.zero_add]
  simp only [Tcoeff, Tpoly, h1, h2]

/-- The derivative of a modified monomial is divisible by `p^(r/p)`, given Frobenius
`p ∣ A^p - star A`. -/
theorem dvd_Tcoeff (D : ℤ) (p : ℕ) {A : ℤ√D} (hp : (p : ℤ√D) ∣ A ^ p - star A)
    (r s ℓ : ℕ) :
    (p : ℤ√D) ^ (r / p) ∣ Tcoeff D p r s ℓ A :=
  dvd_eval_iterate_derivative_T A (star A) p hp (r % p) (r / p) s ℓ

/-- **The original coefficient row is an integral combination of the modified rows**,
with the expansion coefficients `C(n,m)` of `(z^p - w + w)^n`. -/
theorem coeffO_eq_sum_Tcoeff (D : ℤ) (p a n s ℓ : ℕ) (ha : a < p) (A : ℤ√D) :
    coeffO D (a + p * n) s ℓ A
      = ∑ m ∈ range (n + 1),
          ((n.choose m : ℤ) : ℤ√D) * Tcoeff D p (a + p * m) (s + n - m) ℓ A := by
  have hT : ∀ m, Tcoeff D p (a + p * m) (s + n - m) ℓ A = Polynomial.eval A
      (Polynomial.derivative^[ℓ] (((Polynomial.X : (ℤ√D)[X]) ^ a
        * ((Polynomial.X : (ℤ√D)[X]) ^ p - Polynomial.C (star A)) ^ m)
        * Polynomial.C ((star A) ^ (s + n - m)))) := fun m =>
    Tcoeff_add_mul D ha A
  rw [coeffO_eq_eval]
  simp only [hT]
  have hexp := monomial_eq_sum_modified (x := (Polynomial.X : (ℤ√D)[X]))
    (c := (Polynomial.C (star A) : (ℤ√D)[X])) p a n s
  simp only [← Polynomial.C_pow] at hexp
  conv_lhs => rw [hexp]
  rw [Polynomial.iterate_derivative_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Polynomial.iterate_derivative_natCast_mul, Polynomial.eval_mul, Polynomial.eval_natCast]
  norm_cast

/-! ## 6. Bilinearity of the trace pairing -/

theorem tracePair_add_left (D : ℤ) (A B C : ℤ√D) :
    tracePair D (A + B) C = tracePair D A C + tracePair D B C := by
  simp only [tracePair, Zsqrtd.re_add, Zsqrtd.im_add]; ring

theorem tracePair_add_right (D : ℤ) (A B C : ℤ√D) :
    tracePair D A (B + C) = tracePair D A B + tracePair D A C := by
  simp only [tracePair, Zsqrtd.re_add, Zsqrtd.im_add]; ring

theorem tracePair_int_mul_left (D : ℤ) (m : ℤ) (A B : ℤ√D) :
    tracePair D ((m : ℤ√D) * A) B = m * tracePair D A B := by
  simp only [tracePair, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]
  ring

theorem tracePair_int_mul_right (D : ℤ) (m : ℤ) (A B : ℤ√D) :
    tracePair D A ((m : ℤ√D) * B) = m * tracePair D A B := by
  simp only [tracePair, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]
  ring

theorem tracePair_sum_left (D : ℤ) {ι : Type*} (s : Finset ι) (f : ι → ℤ√D) (B : ℤ√D) :
    tracePair D (∑ i ∈ s, f i) B = ∑ i ∈ s, tracePair D (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tracePair]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tracePair_add_left D, ih]

theorem tracePair_sum_right (D : ℤ) {ι : Type*} (s : Finset ι) (f : ι → ℤ√D) (A : ℤ√D) :
    tracePair D A (∑ i ∈ s, f i) = ∑ i ∈ s, tracePair D A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tracePair]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tracePair_add_right D, ih]

/-- **Bilinearity over `ℤ`-linear combinations.**  This is the `Finset` bookkeeping needed
by `gramOf_transfer`. -/
theorem tracePair_sum_sum (D : ℤ) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : ι → ℤ) (d : κ → ℤ) (X : ι → ℤ√D) (Y : κ → ℤ√D) :
    tracePair D (∑ i, ((c i : ℤ) : ℤ√D) * X i) (∑ j, ((d j : ℤ) : ℤ√D) * Y j)
      = ∑ i, ∑ j, c i * d j * tracePair D (X i) (Y j) := by
  classical
  rw [tracePair_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tracePair_sum_right]
  exact Finset.sum_congr rfl fun j _ => by
    rw [tracePair_int_mul_left, tracePair_int_mul_right]; ring

/-- A product of elements divisible by `p^m` and `p^n` has trace pairing divisible by
`p^(m+n)`. -/
theorem tracePair_dvd (D : ℤ) {p : ℕ} {m n : ℕ} (A B : ℤ√D)
    (hA : (p : ℤ√D) ^ m ∣ A) (hB : (p : ℤ√D) ^ n ∣ B) :
    (p : ℤ) ^ (m + n) ∣ tracePair D A B := by
  have h1 : ((p : ℤ√D) ^ m) = (((p : ℤ) ^ m : ℤ) : ℤ√D) := by push_cast; ring
  have h2 : ((p : ℤ√D) ^ n) = (((p : ℤ) ^ n : ℤ) : ℤ√D) := by push_cast; ring
  rw [h1] at hA
  rw [h2] at hB
  obtain ⟨x, rfl⟩ := hA
  obtain ⟨y, rfl⟩ := hB
  rw [tracePair_int_mul_left D ((p : ℤ) ^ m) x, tracePair_int_mul_right D ((p : ℤ) ^ n)]
  refine ⟨tracePair D x y, ?_⟩
  rw [pow_add]; ring

/-! ## 7. Gram matrices of row families and their transfer -/

/-- The Gram matrix of two row families `U`, `V` under the trace pairing. -/
noncomputable def gramOf {ι κ : Type*} [Fintype κ] (D : ℤ) (U V : ι → κ → ℤ√D) :
    Matrix ι ι ℤ :=
  Matrix.of fun j j' => ∑ k, tracePair D (U j k) (V j' k)

/-- The original coefficient row family. -/
noncomputable def rowV (D : ℤ) (L : ℕ) {N : ℕ} {Ω : Finset (ℕ × ℕ)} (Z : Fin N → ℤ√D)
    (j : ↥Ω) (k : Fin L × Fin N) : ℤ√D := coeffO D j.1.1 j.1.2 k.1 (Z k.2)

/-- The modified coefficient row family. -/
noncomputable def rowW (D : ℤ) (p : ℕ) (L : ℕ) {N : ℕ} {Ω : Finset (ℕ × ℕ)}
    (Z : Fin N → ℤ√D) (j : ↥Ω) (k : Fin L × Fin N) : ℤ√D :=
  Tcoeff D p j.1.1 j.1.2 k.1 (Z k.2)

theorem gramMatrix_eq_gramOf (D : ℤ) (N L : ℕ) (Ω : Finset (ℕ × ℕ)) (Z : Fin N → ℤ√D) :
    gramMatrix D N L Ω Z = gramOf D (rowV D L Z) (rowV D L Z) := rfl

/-- **Transfer of the Gram matrix along a `ℤ`-linear relation of the rows.**
The mathematics is exactly `tracePair_sum_sum`. -/
theorem gramOf_transfer {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {D : ℤ}
    (U V : ι → κ → ℤ√D) (Am : Matrix ι ι ℤ)
    (hV : ∀ j k, U j k = ∑ j', ((Am j j' : ℤ) : ℤ√D) * V j' k) :
    gramOf D U U = Am * gramOf D V V * Matrix.transpose Am := by
  classical
  ext j j'
  have hU : ∀ k, U j k = ∑ i, ((Am j i : ℤ) : ℤ√D) * V i k := fun k => hV j k
  have hU' : ∀ k, U j' k = ∑ i, ((Am j' i : ℤ) : ℤ√D) * V i k := fun k => hV j' k
  have hL : gramOf D U U j j'
      = ∑ i, ∑ i', (Am j i * Am j' i') * (∑ k, tracePair D (V i k) (V i' k)) := by
    simp only [gramOf, Matrix.of_apply]
    calc ∑ k, tracePair D (U j k) (U j' k)
        = ∑ k, ∑ i, ∑ i', Am j i * Am j' i' * tracePair D (V i k) (V i' k) :=
          Finset.sum_congr rfl fun k _ => by rw [hU k, hU' k, tracePair_sum_sum]
      _ = ∑ i, ∑ i', (Am j i * Am j' i') * (∑ k, tracePair D (V i k) (V i' k)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i' _ => (Finset.mul_sum ..).symm
  have hR : (Am * gramOf D V V * Matrix.transpose Am : Matrix ι ι ℤ) j j'
      = ∑ i, ∑ i', (Am j i * Am j' i') * (∑ k, tracePair D (V i k) (V i' k)) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, gramOf,
      Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun i' _ => ?_
    ring
  rw [hL, hR]

/-! ## 8. The row relation `rowV = transMat · rowW` -/

/-- The integer matrix expressing the original coefficient rows in terms of the modified
ones: `rowV j = ∑ m C(r/p, m) · rowW ⟨(r%p + p m, s + r/p - m)⟩`. -/
noncomputable def transMat (p : ℕ) (Ω : Finset (ℕ × ℕ)) : Matrix ↥Ω ↥Ω ℤ :=
  Matrix.of fun j j' =>
    ∑ m ∈ range (j.1.1 / p + 1),
      if j'.1 = (j.1.1 % p + p * m, j.1.2 + j.1.1 / p - m) then (j.1.1 / p).choose m else 0

/-- **The third named gap of the modified-row route**: `coeffO_eq_sum_Tcoeff` regrouped as
the matrix product `rowV = transMat · rowW` over `Ω`.  `Omega_expansion_mem` is what makes
the sum run over `↥Ω`. -/
theorem rowV_eq_transMat_mul_rowW (D : ℤ) {N L : ℕ} {p₀ : ℝ} {p : ℕ}
    (hp : 1 ≤ p) (hp₀ : 1 ≤ p₀) (hp₀p : p₀ ≤ (p : ℝ)) (Z : Fin N → ℤ√D)
    (j : ↥(Omega N p₀)) (k : Fin L × Fin N) :
    rowV D L Z j k
      = ∑ j' : ↥(Omega N p₀),
          ((transMat p (Omega N p₀) j j' : ℤ) : ℤ√D) * rowW D p L Z j' k := by
  obtain ⟨⟨r, s⟩, hrs⟩ := j
  have hp0 : 0 < p := lt_of_lt_of_le Nat.zero_lt_one hp
  -- the expansion of the original coefficient row
  have hexp : rowV D L Z ⟨(r, s), hrs⟩ k
      = ∑ m ∈ range (r / p + 1),
          (((r / p).choose m : ℤ) : ℤ√D) *
            Tcoeff D p (r % p + p * m) (s + r / p - m) k.1 (Z k.2) := by
    have h := coeffO_eq_sum_Tcoeff D p (r % p) (r / p) s k.1 (Nat.mod_lt r hp0) (Z k.2)
    rw [Nat.mod_add_div] at h
    simpa only [rowV] using h
  -- every expansion index stays inside `Omega`
  have hmem : ∀ m ∈ range (r / p + 1), (r % p + p * m, s + r / p - m) ∈ Omega N p₀ := by
    intro m hm
    refine Omega_expansion_mem hp₀ hp hp₀p hrs ?_
    simp only [mem_range] at hm
    omega
  -- the uncast matrix entry, pushed through the integral cast
  have h1 : ∀ j' : ↥(Omega N p₀),
      ((transMat p (Omega N p₀) ⟨(r, s), hrs⟩ j' : ℤ) : ℤ√D)
        = ∑ m ∈ range (r / p + 1),
            (((if j'.1 = (r % p + p * m, s + r / p - m) then (r / p).choose m else 0 : ℤ))
              : ℤ√D) := by
    intro j'
    simp only [transMat, Matrix.of_apply]
    rw [Int.cast_sum]
  -- the inner single-term extraction
  have hstep : ∀ m ∈ range (r / p + 1),
      (∑ j' : ↥(Omega N p₀),
          ((((if j'.1 = (r % p + p * m, s + r / p - m) then (r / p).choose m else 0 : ℤ))
              : ℤ√D)) * Tcoeff D p j'.1.1 j'.1.2 k.1 (Z k.2))
        = ((r / p).choose m : ℤ√D) *
            Tcoeff D p (r % p + p * m) (s + r / p - m) k.1 (Z k.2) := by
    intro m hm
    rw [Fintype.sum_eq_single (a := (⟨(r % p + p * m, s + r / p - m), hmem m hm⟩ :
      ↥(Omega N p₀)))
      (f := fun b : ↥(Omega N p₀) =>
        ((((if b.1 = (r % p + p * m, s + r / p - m) then (r / p).choose m else 0 : ℤ))
          : ℤ√D)) * Tcoeff D p b.1.1 b.1.2 k.1 (Z k.2))]
    · simp
    · intro b hb
      have h1' : ¬ b.1 = (r % p + p * m, s + r / p - m) := fun h => hb (Subtype.ext h)
      rw [if_neg h1', Int.cast_zero]
      simp
  have hR : (∑ j' : ↥(Omega N p₀),
          ((transMat p (Omega N p₀) ⟨(r, s), hrs⟩ j' : ℤ) : ℤ√D) * rowW D p L Z j' k)
      = ∑ m ∈ range (r / p + 1),
          (((r / p).choose m : ℤ) : ℤ√D) *
            Tcoeff D p (r % p + p * m) (s + r / p - m) k.1 (Z k.2) := by
    calc ∑ j' : ↥(Omega N p₀),
            ((transMat p (Omega N p₀) ⟨(r, s), hrs⟩ j' : ℤ) : ℤ√D) * rowW D p L Z j' k
        = ∑ j' : ↥(Omega N p₀), ∑ m ∈ range (r / p + 1),
            ((((if j'.1 = (r % p + p * m, s + r / p - m) then (r / p).choose m else 0 : ℤ))
              : ℤ√D)) * Tcoeff D p j'.1.1 j'.1.2 k.1 (Z k.2) := by
          refine Finset.sum_congr rfl fun j' _ => ?_
          rw [h1 j', Finset.sum_mul]
          rfl
      _ = ∑ m ∈ range (r / p + 1), ∑ j' : ↥(Omega N p₀),
            ((((if j'.1 = (r % p + p * m, s + r / p - m) then (r / p).choose m else 0 : ℤ))
              : ℤ√D)) * Tcoeff D p j'.1.1 j'.1.2 k.1 (Z k.2) :=
          Finset.sum_comm
      _ = ∑ m ∈ range (r / p + 1),
            (((r / p).choose m : ℤ) : ℤ√D) *
              Tcoeff D p (r % p + p * m) (s + r / p - m) k.1 (Z k.2) :=
          Finset.sum_congr rfl hstep
  rw [hexp, hR]

/-! ## 9. `padic_divisibility` -/

/-- **`padic_divisibility`**, proved.  This is the exact statement of
`LandauSiegel.Theorem5_2.padic_divisibility` with the same hypotheses; the only external
input is `frobenius_inert`, which is already proved in the top-level file. -/
theorem padic_divisibility_m7 {D : ℤ} (hD : IsFundamentalDiscriminant D)
    {N L : ℕ} {p₀ : ℝ} (hp₀ : 1 ≤ p₀) (Z : Fin N → ℤ√D)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp₀p : p₀ ≤ (p : ℝ))
    (hDp : kroneckerPrime D p = -1) :
    (p : ℤ) ^ (2 * ∑ q : ↥(Omega N p₀), q.1.1 / p) ∣
      bigM D N L (Omega N p₀) Z := by
  classical
  have hp1 : 1 ≤ p := hp.one_le
  -- `bigM` is the Gram determinant of the original rows
  have hbig : bigM D N L (Omega N p₀) Z
      = (gramOf D (rowV D L Z) (rowV D L Z)).det := rfl
  -- the transfer `G_V = A · G_W · Aᵀ`
  have htr : gramOf D (rowV D L Z) (rowV D L Z)
      = transMat p (Omega N p₀) * gramOf D (rowW D p L Z) (rowW D p L Z)
        * Matrix.transpose (transMat p (Omega N p₀)) :=
    gramOf_transfer (rowV D L Z) (rowW D p L Z) (transMat p (Omega N p₀))
      (fun j k => rowV_eq_transMat_mul_rowW D hp1 hp₀ hp₀p Z j k)
  -- every entry of the modified Gram matrix carries the full row valuation
  have hW : ∀ j j' : ↥(Omega N p₀),
      (p : ℤ) ^ (j.1.1 / p + j'.1.1 / p) ∣
        gramOf D (rowW D p L Z) (rowW D p L Z) j j' := by
    intro j j'
    simp only [gramOf, Matrix.of_apply]
    exact Finset.dvd_sum fun k _ => tracePair_dvd D _ _
      (dvd_Tcoeff D p (frobenius_inert D hD hp hp2 hDp (Z k.2)) j.1.1 j.1.2 k.1)
      (dvd_Tcoeff D p (frobenius_inert D hD hp hp2 hDp (Z k.2)) j'.1.1 j'.1.2 k.1)
  -- hence `p^(2∑⌊r/p⌋)` divides the modified Gram determinant
  have hdetW : (p : ℤ) ^ (2 * ∑ q : ↥(Omega N p₀), q.1.1 / p) ∣
      (gramOf D (rowW D p L Z) (rowW D p L Z)).det :=
    det_dvd_of_pow_dvd_entries _ p (fun q : ↥(Omega N p₀) => q.1.1 / p) hW
  -- and the transfer multiplies by `(det A)^2`, an integer
  rw [hbig, htr, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  obtain ⟨e, he⟩ := hdetW
  refine ⟨(transMat p (Omega N p₀)).det * e * (transMat p (Omega N p₀)).det, ?_⟩
  rw [he]; ring

end PadicM7

/-- The `p`-adic divisibility underlying `v_p(M) ≥ 2 ∑_j ⌊r_j/p⌋`.
We use the full set `Omega`, since the proof also needs closure of the exponent
set under the substitutions `(r,s) ↦ (r-p,s+1)`. -/
theorem padic_divisibility (hD : IsFundamentalDiscriminant D)
    (hp₀ : 1 ≤ p₀) (Z : Fin N → ℤ√D)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp₀p : p₀ ≤ (p : ℝ))
    (hDp : kroneckerPrime D p = -1) :
    (p : ℤ) ^ (2 * ∑ q : ↥(Omega N p₀), q.1.1 / p) ∣
      bigM D N L (Omega N p₀) Z := by
  exact PadicM7.padic_divisibility_m7 hD hp₀ Z hp hp2 hp₀p hDp

section Prop55Aux

open Polynomial
open scoped BigOperators

/-! ## Auxiliary material for Proposition 5.5 (content-free route) -/

namespace MonomialSupport

/-- Scalar multiplication of polynomials is multiplication by the constant. -/
lemma smul_eq_C_mul' {R : Type*} [CommSemiring R] (a : R) (p : Polynomial R) :
    a • p = Polynomial.C a * p := by
  rw [Algebra.smul_def, Polynomial.C_eq_algebraMap]

/-- Scalar multiplication by `ℂ` on `ℂ[w][z]` is multiplication by a double constant. -/
lemma smul_eq_C_C_mul (a : ℂ) (F : Polynomial (Polynomial ℂ)) :
    a • F = Polynomial.C (Polynomial.C a) * F := by
  rw [Algebra.smul_def]
  simp

/-- The monomial `z^j * w^k` in `ℂ[w][z]`: outer variable `w`, inner variable `z`. -/
noncomputable def mon (j k : ℕ) : Polynomial (Polynomial ℂ) := Polynomial.monomial k (Polynomial.X ^ j)

lemma coeff_mon (j k k' : ℕ) : (mon j k).coeff k' = if k = k' then Polynomial.X ^ j else 0 := by
  simp [mon, Polynomial.coeff_monomial, Finsupp.single_apply]

lemma natDegree_mon (j k : ℕ) : (mon j k).natDegree ≤ k :=
  Polynomial.natDegree_monomial_le (Polynomial.X ^ j) (m := k)

lemma coeff_mon_natDegree (j k k' : ℕ) : ((mon j k).coeff k').natDegree ≤ j := by
  rw [coeff_mon]
  split_ifs
  · simp
  · simp

/-- Bivariate coefficient: the coefficient of `z^j w^k`. -/
noncomputable def bicoeff (F : Polynomial (Polynomial ℂ)) (j k : ℕ) : ℂ := (F.coeff k).coeff j

lemma bicoeff_mon_self (j k : ℕ) : bicoeff (mon j k) j k = 1 := by
  rw [bicoeff, coeff_mon, if_pos rfl, Polynomial.coeff_X_pow, if_pos rfl]

lemma bicoeff_mon_ne {j k j' k' : ℕ} (h : j' ≠ j ∨ k' ≠ k) : bicoeff (mon j k) j' k' = 0 := by
  rcases h with h | h
  · rw [bicoeff, coeff_mon]
    by_cases hc : k = k'
    · rw [if_pos hc, Polynomial.coeff_X_pow, if_neg h]
    · rw [if_neg hc, Polynomial.coeff_zero]
  · rw [bicoeff, coeff_mon, if_neg (Ne.symm h), Polynomial.coeff_zero]

lemma mon_injective : Function.Injective (fun q : ℕ × ℕ => mon q.1 q.2) := by
  rintro ⟨j, k⟩ ⟨j', k'⟩ h
  have h' : mon j k = mon j' k' := h
  by_cases hj : j = j'
  · subst hj
    by_cases hk : k = k'
    · subst hk; rfl
    · exfalso
      have h1 : bicoeff (mon j k) j k' = bicoeff (mon j k') j k' := by rw [h']
      rw [bicoeff_mon_ne (Or.inr (Ne.symm hk)), bicoeff_mon_self] at h1
      exact zero_ne_one h1
  · exfalso
    have h1 : bicoeff (mon j k) j' k' = bicoeff (mon j' k') j' k' := by rw [h']
    rw [bicoeff_mon_ne (Or.inl (Ne.symm hj)), bicoeff_mon_self] at h1
    exact zero_ne_one h1

lemma bicoeff_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial (Polynomial ℂ)) (j k : ℕ) :
    bicoeff (∑ i ∈ s, f i) j k = ∑ i ∈ s, bicoeff (f i) j k := by
  simp only [bicoeff, Polynomial.finsetSum_coeff]

lemma bicoeff_smul (a : ℂ) (F : Polynomial (Polynomial ℂ)) (j k : ℕ) :
    bicoeff (a • F) j k = a * bicoeff F j k := by
  rw [smul_eq_C_C_mul, bicoeff, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  rfl

end MonomialSupport

open MonomialSupport

/-- The bivariate polynomial attached to a coefficient family on `Ω`,
with monomials `z^j w^k`, `(j,k) ∈ Ω`. -/
noncomputable def OmegaPoly (Ω : Finset (ℕ × ℕ)) (c : ↥Ω → ℂ) : Polynomial (Polynomial ℂ) :=
  ∑ q : ↥Ω, c q • mon q.1.1 q.1.2

lemma bicoeff_OmegaPoly (Ω : Finset (ℕ × ℕ)) (c : ↥Ω → ℂ) (j k : ℕ) :
    bicoeff (OmegaPoly Ω c) j k
      = ∑ q : ↥Ω, c q * bicoeff (mon q.1.1 q.1.2) j k := by
  simp only [OmegaPoly, bicoeff_sum, bicoeff_smul]

lemma bicoeff_OmegaPoly_mem {Ω : Finset (ℕ × ℕ)} {c : ↥Ω → ℂ} {q : ℕ × ℕ} (hq : q ∈ Ω) :
    bicoeff (OmegaPoly Ω c) q.1 q.2 = c ⟨q, hq⟩ := by
  have hne : ∀ b : ↥Ω, b ≠ (⟨q, hq⟩ : ↥Ω) → q.1 ≠ b.1.1 ∨ q.2 ≠ b.1.2 := by
    intro b hb
    by_contra hc
    push Not at hc
    exact hb (Subtype.ext (Prod.ext hc.1.symm hc.2.symm))
  have key : ∑ b : ↥Ω, c b * bicoeff (mon b.1.1 b.1.2) q.1 q.2
      = c ⟨q, hq⟩ * bicoeff (mon q.1 q.2) q.1 q.2 := by
    refine Finset.sum_eq_single (a := (⟨q, hq⟩ : ↥Ω)) ?_ ?_
    · intro b _ hb
      rw [bicoeff_mon_ne (hne b hb), mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [bicoeff_OmegaPoly, key, bicoeff_mon_self, mul_one]

theorem OmegaPoly_ne_zero {Ω : Finset (ℕ × ℕ)} {c : ↥Ω → ℂ} (h : ∃ q, c q ≠ 0) :
    OmegaPoly Ω c ≠ 0 := by
  obtain ⟨q, hq⟩ := h
  intro hzero
  have h1 : bicoeff (OmegaPoly Ω c) q.1.1 q.1.2 = c q := bicoeff_OmegaPoly_mem q.2
  rw [hzero] at h1
  simp only [bicoeff, Polynomial.coeff_zero] at h1
  exact hq h1.symm

theorem natDegree_OmegaPoly_le {Ω : Finset (ℕ × ℕ)} {N : ℕ} {c : ↥Ω → ℂ}
    (hΩ : ∀ q ∈ Ω, q.1 + q.2 < N) :
    (OmegaPoly Ω c).natDegree ≤ N - 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le (s := Finset.univ)
    (f := fun q : ↥Ω => c q • mon q.1.1 q.1.2) ?_
  intro q _
  refine le_trans (Polynomial.natDegree_smul_le (c q) (mon q.1.1 q.1.2)) ?_
  exact le_trans (natDegree_mon q.1.1 q.1.2) (by have := hΩ q.1 q.2; omega)

theorem coeff_natDegree_OmegaPoly_le {Ω : Finset (ℕ × ℕ)} {N : ℕ} {c : ↥Ω → ℂ}
    (hΩ : ∀ q ∈ Ω, q.1 + q.2 < N) (k : ℕ) :
    ((OmegaPoly Ω c).coeff k).natDegree ≤ N - 1 := by
  rw [OmegaPoly, Polynomial.finsetSum_coeff]
  refine Polynomial.natDegree_sum_le_of_forall_le (s := Finset.univ) _ ?_
  intro q _
  rw [smul_eq_C_C_mul, Polynomial.coeff_C_mul]
  refine le_trans (Polynomial.natDegree_C_mul_le (c q) ((mon q.1.1 q.1.2).coeff k)) ?_
  exact le_trans (coeff_mon_natDegree q.1.1 q.1.2 k) (by have := hΩ q.1 q.2; omega)

/-! ## Linear dependence from a vanishing Gram determinant -/

section Dependence

/-- A vanishing `gramC` determinant produces a nonzero coefficient family killing
every derivative-evaluation coordinate. -/
theorem exists_coeffs_of_gramC_det_zero {D : ℤ} {N L : ℕ} {Ω : Finset (ℕ × ℕ)}
    {Z : Fin N → ℤ√D} (hdet : (gramC D N L Ω Z).det = 0) :
    ∃ c : ↥Ω → ℂ, (∃ q, c q ≠ 0) ∧
      ∀ k : Fin L × Fin N × Fin 2, ∑ j : ↥Ω, c j * vVecC D N L Ω Z j k = 0 := by
  have hgram : (Matrix.gram ℂ (Theorem5_2.vLp D N L Ω Z)).det = 0 := by
    have h := Theorem5_2.gramC_eq_transpose_gram D N L Ω Z
    rw [h, Matrix.det_transpose] at hdet
    exact hdet
  have hli : ¬ LinearIndependent ℂ (Theorem5_2.vLp D N L Ω Z) := by
    intro hlin
    have hne := (Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℂ)
      (v := Theorem5_2.vLp D N L Ω Z)).mpr hlin
    exact hne hgram
  obtain ⟨g, hsum, i0, hi0⟩ := Fintype.not_linearIndependent_iff.mp hli
  refine ⟨g, ⟨i0, hi0⟩, fun k => ?_⟩
  have h := congrArg (fun w => w.ofLp k) hsum
  simpa [Theorem5_2.ofLp_vLp, Pi.smul_apply, smul_eq_mul] using h

end Dependence

namespace MonomialSupport

/-- Substituting the outer variable `w` by the constant `w₀` (coefficients live in `ℂ[z]`). -/
noncomputable def wHom (w₀ : ℂ) : Polynomial (Polynomial ℂ) →+* Polynomial ℂ :=
  Polynomial.eval₂RingHom (RingHom.id _) (Polynomial.C w₀)

noncomputable def wEval (F : Polynomial (Polynomial ℂ)) (w₀ : ℂ) : Polynomial ℂ := wHom w₀ F

lemma wEval_eq_eval (F : Polynomial (Polynomial ℂ)) (w₀ : ℂ) :
    wEval F w₀ = F.eval (Polynomial.C w₀) := rfl

lemma wEval_mon (j k : ℕ) (w₀ : ℂ) :
    wEval (mon j k) w₀ = (Polynomial.C w₀) ^ k * Polynomial.X ^ j := by
  simp [wEval, wHom, mon, Polynomial.eval₂_monomial, mul_comm]

lemma wEval_X_sub (a w₀ : ℂ) :
    wEval (Polynomial.X - Polynomial.C (Polynomial.C a)) w₀ = Polynomial.C (w₀ - a) := by
  simp only [wEval, wHom, map_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, RingHom.id_apply]
  simp [Polynomial.C_sub]

lemma wEval_C (p : Polynomial ℂ) (w₀ : ℂ) : wEval (Polynomial.C p) w₀ = p := by
  simp [wEval, wHom]

lemma wEval_mul (F G : Polynomial (Polynomial ℂ)) (w₀ : ℂ) :
    wEval (F * G) w₀ = wEval F w₀ * wEval G w₀ := map_mul _ _ _

lemma wEval_X_sub_ne_zero (a : ℂ) (w₀ : ℂ) (h : w₀ ≠ a) :
    wEval (Polynomial.X - Polynomial.C (Polynomial.C a)) w₀ ≠ 0 := by
  rw [wEval_X_sub, Polynomial.C_ne_zero, sub_ne_zero]
  exact h

/-- The number of parameters `w i` at which the `w`-substitution of a nonzero `F` vanishes
is at most the outer degree of `F`. -/
theorem card_bad_le_natDegree (F : Polynomial (Polynomial ℂ)) {N : ℕ} (w : Fin N → ℂ)
    (hw : Function.Injective w) (hF : F ≠ 0) :
    (Finset.univ.filter (fun i => wEval F (w i) = 0)).card ≤ F.natDegree := by
  suffices H : ∀ n : ℕ, ∀ F : Polynomial (Polynomial ℂ), F ≠ 0 → F.natDegree ≤ n →
      (Finset.univ.filter (fun i => wEval F (w i) = 0)).card ≤ F.natDegree from
    H _ F hF le_rfl
  intro n
  induction n with
  | zero =>
      intro F hF hdeg
      obtain hp := Polynomial.eq_C_of_natDegree_le_zero (le_of_eq (Nat.le_zero.mp hdeg) :
        F.natDegree ≤ 0)
      rw [hp] at hF ⊢
      have hpp : F.coeff 0 ≠ 0 := by simpa [Polynomial.C_eq_zero] using hF
      have hempty : (Finset.univ.filter (fun i => wEval (Polynomial.C (F.coeff 0)) (w i) = 0))
          = ∅ := by
        apply Finset.filter_false_of_mem
        intro i _
        rw [wEval_C]
        exact hpp
      rw [hempty, Finset.card_empty, Polynomial.natDegree_C]
  | succ n ih =>
      intro F hF hdeg
      by_cases hS : (Finset.univ.filter (fun i => wEval F (w i) = 0)).Nonempty
      · obtain ⟨i0, hi0⟩ := hS
        have hi0' : wEval F (w i0) = 0 := (Finset.mem_filter.mp hi0).2
        have hdvd : (Polynomial.X - Polynomial.C (Polynomial.C (w i0))) ∣ F := by
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, ← wEval_eq_eval]
          exact hi0'
        obtain ⟨G, hG⟩ := hdvd
        have hG0 : G ≠ 0 := by
          rintro rfl
          rw [mul_zero] at hG
          exact hF hG
        have hdegG : G.natDegree ≤ n := by
          have hfac : (Polynomial.X - Polynomial.C (Polynomial.C (w i0))).natDegree = 1 :=
            Polynomial.natDegree_X_sub_C _
          have hone : (Polynomial.X - Polynomial.C (Polynomial.C (w i0))) ≠ 0 :=
            Polynomial.X_sub_C_ne_zero _
          have hmul : F.natDegree
              = (Polynomial.X - Polynomial.C (Polynomial.C (w i0))).natDegree + G.natDegree := by
            rw [hG, Polynomial.natDegree_mul hone hG0]
          omega
        have hsub : (Finset.univ.filter (fun i => wEval F (w i) = 0))
            ⊆ insert i0 (Finset.univ.filter (fun i => wEval G (w i) = 0)) := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          by_cases hii : i = i0
          · subst hii; exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert.mpr (Or.inr ?_)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hfac : wEval F (w i) = Polynomial.C (w i - w i0) * wEval G (w i) := by
              rw [hG, wEval_mul, wEval_X_sub]
            rw [hfac] at hi
            rcases mul_eq_zero.mp hi with h1 | h1
            · exfalso
              rw [Polynomial.C_eq_zero, sub_eq_zero] at h1
              exact hii (hw h1)
            · exact h1
        calc (Finset.univ.filter (fun i => wEval F (w i) = 0)).card
            ≤ (insert i0 (Finset.univ.filter (fun i => wEval G (w i) = 0))).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.univ.filter (fun i => wEval G (w i) = 0)).card + 1 :=
              Finset.card_insert_le _ _
          _ ≤ G.natDegree + 1 := by
              have := ih G hG0 hdegG
              omega
          _ = F.natDegree := by
              have hfac : (Polynomial.X - Polynomial.C (Polynomial.C (w i0))).natDegree = 1 :=
                Polynomial.natDegree_X_sub_C _
              have hone : (Polynomial.X - Polynomial.C (Polynomial.C (w i0))) ≠ 0 :=
                Polynomial.X_sub_C_ne_zero _
              rw [hG, Polynomial.natDegree_mul hone hG0, hfac]
              omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
        exact Nat.zero_le _


/-- The `ℓ`-th `z`-derivative of `F`, evaluated at `z = z₀` after substituting `w = w₀`. -/
noncomputable def zDeriv (F : Polynomial (Polynomial ℂ)) (ℓ : ℕ) (z₀ w₀ : ℂ) : ℂ :=
  (((Polynomial.derivative^[ℓ]) (wEval F w₀))).eval z₀

lemma wEval_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial (Polynomial ℂ)) (w₀ : ℂ) :
    wEval (∑ i ∈ s, f i) w₀ = ∑ i ∈ s, wEval (f i) w₀ := map_sum (wHom w₀) _ _

lemma wEval_smul (a : ℂ) (F : Polynomial (Polynomial ℂ)) (w₀ : ℂ) :
    wEval (a • F) w₀ = Polynomial.C a * wEval F w₀ := by
  rw [smul_eq_C_C_mul, wEval_mul]
  congr 1
  simpa using wEval_C (Polynomial.C a) w₀

lemma zDeriv_mon (j k ℓ : ℕ) (z₀ w₀ : ℂ) :
    zDeriv (mon j k) ℓ z₀ w₀
      = ((Nat.descFactorial j ℓ : ℕ) : ℂ) * z₀ ^ (j - ℓ) * w₀ ^ k := by
  rw [zDeriv, wEval_mon, ← Polynomial.C_pow]
  rw [Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_X_pow_eq_C_mul]
  simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    mul_assoc, mul_comm, mul_left_comm]

lemma zDeriv_OmegaPoly (Ω : Finset (ℕ × ℕ)) (c : ↥Ω → ℂ) (ℓ : ℕ) (z₀ w₀ : ℂ) :
    zDeriv (OmegaPoly Ω c) ℓ z₀ w₀
      = ∑ q : ↥Ω, c q * (((Nat.descFactorial q.1.1 ℓ : ℕ) : ℂ) * z₀ ^ (q.1.1 - ℓ)
          * w₀ ^ q.1.2) := by
  have hw : wEval (OmegaPoly Ω c) w₀
      = ∑ q : ↥Ω, Polynomial.C (c q) * ((Polynomial.C w₀) ^ q.1.2 * Polynomial.X ^ q.1.1) := by
    rw [OmegaPoly, wEval_sum]
    exact Finset.sum_congr rfl fun q _ => by rw [wEval_smul, wEval_mon]
  rw [zDeriv, hw, Polynomial.iterate_derivative_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Polynomial.iterate_derivative_C_mul, ← Polynomial.C_pow,
    Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_X_pow_eq_C_mul]
  simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    mul_assoc, mul_comm, mul_left_comm]


section Bridge

variable {D : ℤ} {N L : ℕ} {Ω : Finset (ℕ × ℕ)} {Z : Fin N → ℤ√D}

/-- The derivative-evaluation coordinate of a monomial, read in `ℂ`. -/
lemma vVecC_eq (q : ↥Ω) (ℓ : Fin L) (i : Fin N) :
    vVecC D N L Ω Z q (ℓ, i, 0)
      = ((Nat.descFactorial q.1.1 (ℓ : ℕ) : ℕ) : ℂ) * (embC D (Z i)) ^ (q.1.1 - (ℓ : ℕ))
        * (embC D (star (Z i))) ^ q.1.2 := by
  simp only [vVecC, coeffO, Fin.isValue, if_pos, coeffO]
  rw [Theorem5_2.RowBound.embC_mul, Theorem5_2.RowBound.embC_mul,
    Theorem5_2.RowBound.embC_pow, Theorem5_2.RowBound.embC_pow,
    Theorem5_2.RowBound.embC_natCast]

/-- The `ℓ`-th `z`-derivative of `OmegaPoly Ω c` at the `i`-th evaluation point vanishes. -/
theorem zDeriv_OmegaPoly_eq_zero {c : ↥Ω → ℂ}
    (hrel : ∀ k : Fin L × Fin N × Fin 2, ∑ j : ↥Ω, c j * vVecC D N L Ω Z j k = 0)
    (ℓ : Fin L) (i : Fin N) :
    zDeriv (OmegaPoly Ω c) (ℓ : ℕ) (embC D (Z i)) (embC D (star (Z i))) = 0 := by
  rw [zDeriv_OmegaPoly]
  have h := hrel (ℓ, i, 0)
  refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) h
  rw [vVecC_eq]

/-- The vanishing order of the univariate `f_i` at `z_i` is at least `L`. -/
theorem le_rootMultiplicity {c : ↥Ω → ℂ}
    (hrel : ∀ k : Fin L × Fin N × Fin 2, ∑ j : ↥Ω, c j * vVecC D N L Ω Z j k = 0)
    (i : Fin N) (hLpos : 1 ≤ L) (hne : wEval (OmegaPoly Ω c) (embC D (star (Z i))) ≠ 0) :
    L ≤ (wEval (OmegaPoly Ω c) (embC D (star (Z i)))).rootMultiplicity (embC D (Z i)) := by
  have hmain := Polynomial.lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors
    (p := wEval (OmegaPoly Ω c) (embC D (star (Z i)))) (t := embC D (Z i)) (n := L - 1)
    hne ?_ ?_
  · omega
  · intro m hm
    rw [Polynomial.IsRoot]
    have h := zDeriv_OmegaPoly_eq_zero (L := L) (c := c) hrel ⟨m, by omega⟩ i
    simpa [zDeriv] using h
  · have hfac : ((L - 1).factorial : ℂ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (L - 1)
    exact mem_nonZeroDivisors_of_ne_zero hfac

/-- The degree bound: each `f_i` has degree at most `N - 1`. -/
theorem natDegree_wEval_OmegaPoly_le {c : ↥Ω → ℂ} (hΩ : ∀ q ∈ Ω, q.1 + q.2 < N)
    (w₀ : ℂ) : (wEval (OmegaPoly Ω c) w₀).natDegree ≤ N - 1 := by
  have hw : wEval (OmegaPoly Ω c) w₀
      = ∑ q : ↥Ω, Polynomial.C (c q) * ((Polynomial.C w₀) ^ q.1.2 * Polynomial.X ^ q.1.1) := by
    rw [OmegaPoly, wEval_sum]
    exact Finset.sum_congr rfl fun q _ => by rw [wEval_smul, wEval_mon]
  rw [hw]
  refine Polynomial.natDegree_sum_le_of_forall_le (s := Finset.univ) _ ?_
  intro q _
  refine le_trans (Polynomial.natDegree_mul_le) ?_
  have h2 : ((Polynomial.C w₀) ^ q.1.2 * Polynomial.X ^ q.1.1).natDegree ≤ q.1.1 := by
    rw [← Polynomial.C_pow]
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    rw [Polynomial.natDegree_X_pow]
  have h1 : (Polynomial.C (c q)).natDegree = 0 := Polynomial.natDegree_C _
  have := hΩ q.1 q.2
  omega


lemma wEval_X_pow (k : ℕ) (w₀ : ℂ) :
    wEval ((Polynomial.X : Polynomial (Polynomial ℂ)) ^ k) w₀ = (Polynomial.C w₀) ^ k := by
  simp [wEval, wHom]

set_option maxHeartbeats 1000000 in
/-- `wEval F w₀` is a linear combination of the coefficients of `F`. -/
theorem wEval_mem_span_coeff (F : Polynomial (Polynomial ℂ)) (w₀ : ℂ) :
    wEval F w₀ ∈ Submodule.span ℂ
      (↑((Finset.range (F.natDegree + 1)).image (fun k => F.coeff k)) :
        Set (Polynomial ℂ)) := by
  set T : Finset (Polynomial ℂ) := (Finset.range (F.natDegree + 1)).image (fun k => F.coeff k)
    with hT
  have hgoal : Submodule.span ℂ
      (↑((Finset.range (F.natDegree + 1)).image (fun k => F.coeff k)) : Set (Polynomial ℂ))
      = Submodule.span ℂ (↑T : Set (Polynomial ℂ)) := by rw [hT]
  rw [hgoal]
  have hsum : wEval F w₀ = ∑ k ∈ F.support, (w₀ ^ k) • F.coeff k := by
    have hF : F = ∑ k ∈ F.support, Polynomial.C (F.coeff k) * Polynomial.X ^ k :=
      F.as_sum_support_C_mul_X_pow
    conv_lhs => rw [hF]
    rw [wEval_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [wEval_mul, wEval_C, wEval_X_pow, smul_eq_C_mul', ← Polynomial.C_pow, mul_comm]
  rw [hsum]
  refine Submodule.sum_mem (p := Submodule.span ℂ (↑T : Set (Polynomial ℂ)))
    (f := fun k => (w₀ ^ k) • F.coeff k) ?_
  intro k hk
  exact Submodule.smul_mem (Submodule.span ℂ (↑T : Set (Polynomial ℂ)))
    (w₀ ^ k) (by
    by_cases hle : k ≤ F.natDegree
    · have hk' : k ∈ Finset.range (F.natDegree + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
      have hmem : F.coeff k ∈ T := by
        rw [hT]
        exact Finset.mem_image.mpr ⟨k, hk', rfl⟩
      exact Submodule.subset_span (Finset.mem_coe.mpr hmem)
    · have hzero : F.coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_le hle)
      rw [hzero]
      exact Submodule.zero_mem _)

set_option maxHeartbeats 1000000 in
/-- The span dimension of the `f_i = F(·, w i)` is at most `1 + natDegree F`. -/
theorem finrank_polySpan_wEval_le {m : ℕ} (F : Polynomial (Polynomial ℂ)) (w : Fin m → ℂ)
    (f : Fin m → Polynomial ℂ) (hf : ∀ i, f i = wEval F (w i)) :
    Module.finrank ℂ (polySpan f) ≤ F.natDegree + 1 := by
  set T : Finset (Polynomial ℂ) := (Finset.range (F.natDegree + 1)).image (fun k => F.coeff k)
    with hT
  have hle : polySpan f ≤ Submodule.span ℂ (↑T : Set (Polynomial ℂ)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    rw [hf i]
    exact wEval_mem_span_coeff F (w i)
  have : Module.Finite ℂ ↥(Submodule.span ℂ (↑T : Set (Polynomial ℂ))) :=
    Module.Finite.span_of_finite ℂ (Finset.finite_toSet T)
  have h1 : Module.finrank ℂ (polySpan f)
      ≤ Module.finrank ℂ ↥(Submodule.span ℂ (↑T : Set (Polynomial ℂ))) :=
    Submodule.finrank_mono hle
  have h2 : Module.finrank ℂ ↥(Submodule.span ℂ (↑T : Set (Polynomial ℂ))) ≤ T.card :=
    finrank_span_finset_le_card T
  have h3 : T.card ≤ F.natDegree + 1 := by
    rw [hT]
    exact le_trans Finset.card_image_le (by simp)
  omega

end Bridge


/-- Gap A: the `w`-degree of `OmegaPoly Ω c` (when nonzero) satisfies `p₀ * D < N`. -/
theorem wdeg_OmegaPoly_lt {D : ℤ} {N : ℕ} {p₀ : ℝ} (hp₀ : 0 < p₀) {c : ↥(Omega N p₀) → ℂ}
    (hc : ∃ q, c q ≠ 0) :
    p₀ * ((OmegaPoly (Omega N p₀) c).natDegree : ℝ) < (N : ℝ) := by
  set F := OmegaPoly (Omega N p₀) c with hF
  have hFne : F ≠ 0 := OmegaPoly_ne_zero hc
  have hcoeff : F.coeff F.natDegree ≠ 0 := by
    rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff]
    exact Polynomial.leadingCoeff_ne_zero.mpr hFne
  by_contra hcon
  push Not at hcon
  -- every monomial of `w`-degree `F.natDegree` has zero coefficient
  have hzero : ∀ q : ↥(Omega N p₀), q.1.2 = F.natDegree → c q = 0 := by
    intro q hq
    by_contra hcq
    have hmem : q.1 ∈ Omega N p₀ := q.2
    have := Omega_mem_wDegree (N := N) (p₀ := p₀) hp₀ (q := q.1) hmem
    rw [hq] at this
    exact absurd this (not_lt.mpr hcon)
  have hcoeffk : ∀ k : ℕ, F.coeff k = ∑ q : ↥(Omega N p₀),
      (if q.1.2 = k then c q • Polynomial.X ^ q.1.1 else 0) := by
    intro k
    rw [hF, OmegaPoly, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [smul_eq_C_C_mul, Polynomial.coeff_C_mul, MonomialSupport.coeff_mon]
    split_ifs with hk
    · exact (smul_eq_C_mul' _ _).symm
    · simp
  have hsum0 : F.coeff F.natDegree = 0 := by
    rw [hcoeffk F.natDegree]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hk : q.1.2 = F.natDegree
    · rw [if_pos hk, hzero q hk, zero_smul]
    · rw [if_neg hk]
  exact hcoeff hsum0

end MonomialSupport

namespace Theorem5_2

/-! ### A fundamental discriminant is not an integer square -/

theorem fundamentalDiscriminant_ne_sq {D : ℤ} (hD : IsFundamentalDiscriminant D) :
    ∀ n : ℤ, D ≠ n * n := by
  obtain ⟨-, hD1, hcases⟩ := hD
  intro n hn
  rcases hcases with ⟨-, hSq⟩ | ⟨m, hm, hm4, hmSq⟩
  · -- `D` is squarefree: `n * n ∣ D` forces `n` to be a unit, so `D = 1`
    have hdvd : n * n ∣ D := ⟨1, by rw [hn, mul_one]⟩
    have hu : IsUnit n := hSq n hdvd
    rw [Int.isUnit_iff] at hu
    rcases hu with h | h
    · exact hD1 (by rw [hn, h]; norm_num)
    · exact hD1 (by rw [hn, h]; norm_num)
  · -- `D = 4m` with `m` squarefree: `n` is even, `m` is then a square, so `m = 1`,
    -- contradicting `m % 4 = 2 ∨ m % 4 = 3`
    have h2 : (2 : ℤ) ∣ n := by
      have hdvd : (2 : ℤ) ∣ n ^ 2 := by
        have hnn : (2 : ℤ) ∣ n * n := ⟨2 * m, by rw [← hn, hm]; ring⟩
        simpa [pow_two] using hnn
      exact Int.prime_two.dvd_of_dvd_pow hdvd
    obtain ⟨j, hj⟩ := h2
    have hnn : D = 4 * (j * j) := by
      rw [hn, hj]
      ring
    have hmj : m = j * j := by
      have h4 : 4 * (j * j) = 4 * m := by rw [← hnn, hm]
      linarith
    have hdvdm : j * j ∣ m := ⟨1, by rw [hmj, mul_one]⟩
    have hu : IsUnit j := hmSq j hdvdm
    rw [Int.isUnit_iff] at hu
    rcases hu with h | h
    · rw [h] at hmj
      rw [hmj] at hm4
      norm_num at hm4
    · rw [h] at hmj
      rw [hmj] at hm4
      norm_num at hm4

/-! ### Reading off the real and imaginary parts in the imaginary-quadratic case -/

theorem embC_re_of_neg {D : ℤ} (hD : ¬ 0 ≤ D) (A : ℤ√D) :
    (embC D A).re = (A.re : ℝ) := by
  rw [embC, if_neg hD]
  simp

theorem embC_im_of_neg {D : ℤ} (hD : ¬ 0 ≤ D) (A : ℤ√D) :
    (embC D A).im = (A.im : ℝ) * Real.sqrt (absD D) := by
  rw [embC, if_neg hD]
  simp

/-! ### Injectivity of `embC` -/

theorem embC_injective {D : ℤ} (hD : IsFundamentalDiscriminant D) :
    Function.Injective (embC D) := by
  intro A B hAB
  have hnsq := fundamentalDiscriminant_ne_sq hD
  rcases le_or_gt 0 D with hD0 | hDneg
  · -- `D ≥ 0`: compare the real images under `Zsqrtd.toReal`
    have habs : absD D = (D : ℝ) := by
      rw [absD, abs_of_nonneg]
      exact_mod_cast hD0
    have h : Zsqrtd.toReal hD0 A = Zsqrtd.toReal hD0 B := by
      rw [Zsqrtd.toReal_apply, Zsqrtd.toReal_apply]
      have h' := congrArg Complex.re hAB
      simp only [embC, if_pos hD0, Complex.ofReal_re] at h'
      rwa [habs] at h'
    exact Zsqrtd.toReal_injective hD0 hnsq h
  · -- `D < 0`: the embedding is `A ↦ A.re + A.im * (√|D| · I)`, so read off the
    -- real and imaginary parts
    have hDnot : ¬ 0 ≤ D := not_le.2 hDneg
    have habs : (0 : ℝ) < absD D := by
      have h1 : absD D = -((D : ℝ)) := by
        rw [absD, abs_of_neg]
        exact_mod_cast hDneg
      rw [h1]
      have h2 : (D : ℝ) < 0 := by exact_mod_cast hDneg
      linarith
    have hs : Real.sqrt (absD D) ≠ 0 := (Real.sqrt_pos.2 habs).ne'
    have hre : A.re = B.re := by
      have h' := congrArg Complex.re hAB
      rw [embC_re_of_neg hDnot, embC_re_of_neg hDnot] at h'
      exact_mod_cast h'
    have him : A.im = B.im := by
      have h' := congrArg Complex.im hAB
      rw [embC_im_of_neg hDnot, embC_im_of_neg hDnot] at h'
      have h'' : (A.im : ℝ) = (B.im : ℝ) := mul_right_cancel₀ hs h'
      exact_mod_cast h''
    exact Zsqrtd.ext hre him

/-- Injectivity of the conjugate family of evaluation points. -/
theorem embC_star_injective {D : ℤ} (hD : IsFundamentalDiscriminant D) :
    Function.Injective (fun A : ℤ√D => embC D (star A)) := by
  intro A B hAB
  have h : star A = star B := embC_injective hD hAB
  simpa using h

/-- Distinguishing the two families: a point of the first family equals a point
of the conjugate family only for the same index. -/
theorem embC_comp_injective {D : ℤ} (hD : IsFundamentalDiscriminant D) {N : ℕ}
    {Z : Fin N → ℤ√D} (hZ : Function.Injective Z) :
    Function.Injective (fun i : Fin N => embC D (Z i)) :=
  fun _ _ h => hZ (embC_injective hD h)

/-- Injectivity of the conjugate family of evaluation points attached to an
injective `Z`: this is the `Function.Injective z` hypothesis for the Wronskian
lemma in the conjugate variable. -/
theorem embC_star_comp_injective {D : ℤ} (hD : IsFundamentalDiscriminant D) {N : ℕ}
    {Z : Fin N → ℤ√D} (hZ : Function.Injective Z) :
    Function.Injective (fun i : Fin N => embC D (star (Z i))) :=
  fun _ _ h => hZ (embC_star_injective hD h)

end Theorem5_2

/-- The content-free endgame, real form.  `D` is the `w`-degree of a nonzero
bivariate `F` supported in the cone, `m` the number of evaluation points where
`F(·,w_i) ≠ 0` (so `m ≥ N - D`), `r` the span dimension of those `m` univariate
polynomials (so `r ≤ D+1`), each of degree `≤ N-1` and vanishing to order `≥ L`. -/
theorem endgame_real {N L m D r : ℕ} {p₀ : ℝ}
    (hp : 1 ≤ p₀) (hN : 1 ≤ N) (hD : p₀ * (D : ℝ) < (N : ℝ))
    (hL : 2 * (N : ℝ) / p₀ ≤ (L : ℝ))
    (hm : (N : ℝ) - (D : ℝ) ≤ (m : ℝ)) (hmN : (m : ℝ) ≤ (N : ℝ))
    (hr : (r : ℝ) ≤ (D : ℝ) + 1) (hrm : (r : ℝ) ≤ (m : ℝ)) (hr1 : 1 ≤ r) :
    (r : ℝ) * ((N : ℝ) - 1) + ((r : ℝ) - 1) * ((m : ℝ) - (r : ℝ)) < (m : ℝ) * (L : ℝ) := by
  have hp0 : (0 : ℝ) < p₀ := lt_of_lt_of_le zero_lt_one hp
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hDR : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  -- `D < N`
  have hDN : (D : ℝ) < (N : ℝ) := by
    have h1 : (D : ℝ) ≤ p₀ * (D : ℝ) := by nlinarith
    linarith
  -- `2D < L`, hence `2D + 1 ≤ L`
  have h2D : 2 * (D : ℝ) < (L : ℝ) := by
    have h1 : 2 * (D : ℝ) < 2 * (N : ℝ) / p₀ := by
      rw [lt_div_iff₀ hp0]
      nlinarith
    linarith
  have hLge : 2 * (D : ℝ) + 1 ≤ (L : ℝ) := by
    have hlt : 2 * D < L := by
      have hcast : ((2 * D : ℕ) : ℝ) < (L : ℝ) := by push_cast; linarith
      exact_mod_cast hcast
    have hle : 2 * D + 1 ≤ L := by omega
    have : ((2 * D + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hle
    simpa using this
  -- the goal is equivalent to the multiplicative form
  have hmain : (r : ℝ) * ((N : ℝ) - (r : ℝ)) < (m : ℝ) * ((L : ℝ) - (r : ℝ) + 1) := by
    by_cases hcase : 2 * D + 2 ≤ N
    · -- Case A: `2D + 2 ≤ N`
      have hcaseR : (2 * (D : ℝ) + 2) ≤ (N : ℝ) := by exact_mod_cast hcase
      have hkey : (r : ℝ) * ((N : ℝ) - (r : ℝ)) + ((D : ℝ) + 1)
          ≤ ((N : ℝ) - (D : ℝ)) * (2 * (D : ℝ) + 2 - (r : ℝ)) := by
        have hfac : ((N : ℝ) - (D : ℝ)) * (2 * (D : ℝ) + 2 - (r : ℝ))
            - ((r : ℝ) * ((N : ℝ) - (r : ℝ)) + ((D : ℝ) + 1))
            = (((D : ℝ) + 1) - (r : ℝ)) * (2 * (N : ℝ) - 2 * (D : ℝ) - 1 - (r : ℝ)) := by
          ring
        have h1 : (0 : ℝ) ≤ ((D : ℝ) + 1) - (r : ℝ) := by linarith
        have h2 : (0 : ℝ) ≤ 2 * (N : ℝ) - 2 * (D : ℝ) - 1 - (r : ℝ) := by
          nlinarith
        nlinarith [mul_nonneg h1 h2]
      have hstep1 : ((N : ℝ) - (D : ℝ)) * (2 * (D : ℝ) + 2 - (r : ℝ))
          ≤ (m : ℝ) * (2 * (D : ℝ) + 2 - (r : ℝ)) := by
        apply mul_le_mul_of_nonneg_right hm
        linarith
      have hstep2 : (m : ℝ) * (2 * (D : ℝ) + 2 - (r : ℝ))
          ≤ (m : ℝ) * ((L : ℝ) - (r : ℝ) + 1) := by
        apply mul_le_mul_of_nonneg_left _ hm0
        linarith
      linarith
    · -- Case B: `N < 2D + 2`
      have hcaseR : ((N : ℝ)) < 2 * (D : ℝ) + 2 := by
        have : ((2 * D + 2 : ℕ) : ℝ) > (N : ℝ) := by
          have hlt : N < 2 * D + 2 := by omega
          exact_mod_cast hlt
        simpa using this
      -- `L ≥ N`
      have hLN : (N : ℝ) ≤ (L : ℝ) := by
        have hprod : p₀ * ((N : ℝ) - 1) < 2 * (N : ℝ) := by
          have hNI : N ≤ 2 * D + 1 := by omega
          have h2D' : ((N : ℝ) - 1) ≤ 2 * (D : ℝ) := by
            have : (N : ℝ) ≤ 2 * (D : ℝ) + 1 := by exact_mod_cast hNI
            linarith
          have h1 : p₀ * ((N : ℝ) - 1) ≤ p₀ * (2 * (D : ℝ)) :=
            mul_le_mul_of_nonneg_left h2D' (le_of_lt hp0)
          nlinarith
        have hlt : ((N : ℝ) - 1) < (L : ℝ) := by
          rcases Nat.eq_zero_or_pos N with hzero | hpos
          · omega
          · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hpos
            by_contra hcon
            push Not at hcon
            have h2 : p₀ * (L : ℝ) ≤ p₀ * ((N : ℝ) - 1) :=
              mul_le_mul_of_nonneg_left hcon (le_of_lt hp0)
            have h3 : 2 * (N : ℝ) ≤ p₀ * (L : ℝ) := by
              have h4 := hL
              rw [div_le_iff₀ hp0] at h4
              linarith
            linarith
        have hcast : ((N - 1 : ℕ) : ℝ) < (L : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ N)]
          push_cast
          linarith
        have hlt2 : N - 1 < L := by exact_mod_cast hcast
        have : N ≤ L := by omega
        exact_mod_cast this
      have hstep1 : (m : ℝ) * ((L : ℝ) - (r : ℝ) + 1) ≥ (m : ℝ) * ((N : ℝ) - (r : ℝ) + 1) := by
        have : ((N : ℝ) - (r : ℝ) + 1) ≤ ((L : ℝ) - (r : ℝ) + 1) := by linarith
        exact mul_le_mul_of_nonneg_left this hm0
      have hstep2 : (m : ℝ) * ((N : ℝ) - (r : ℝ) + 1) ≥ (r : ℝ) * ((N : ℝ) - (r : ℝ) + 1) := by
        have hNr : (0 : ℝ) ≤ (N : ℝ) - (r : ℝ) + 1 := by linarith
        exact mul_le_mul_of_nonneg_right hrm hNr
      have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      have hstep3 : (r : ℝ) * ((N : ℝ) - (r : ℝ) + 1) > (r : ℝ) * ((N : ℝ) - (r : ℝ)) := by
        nlinarith
      linarith
  nlinarith [hmain]

/-- The content-free endgame in the `ℤ` form produced by `lemma_5_4_strong`. -/
theorem endgame_int {N L m D r : ℕ} {p₀ : ℝ}
    (hp : 1 ≤ p₀) (hN : 1 ≤ N) (hD : p₀ * (D : ℝ) < (N : ℝ))
    (hL : 2 * (N : ℝ) / p₀ ≤ (L : ℝ))
    (hm : N - D ≤ m) (hmN : m ≤ N) (hr : r ≤ D + 1) (hrm : r ≤ m) (hr1 : 1 ≤ r) :
    (r : ℤ) * ((N : ℤ) - 1) + ((r : ℤ) - 1) * ((m : ℤ) - (r : ℤ)) < (m : ℤ) * (L : ℤ) := by
  have hDle : D ≤ N := by
    have hp0 : (0 : ℝ) < p₀ := lt_of_lt_of_le zero_lt_one hp
    have hDR : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
    have : (D : ℝ) ≤ p₀ * (D : ℝ) := by nlinarith
    have : (D : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast le_of_lt this
  have hmR : (N : ℝ) - (D : ℝ) ≤ (m : ℝ) := by
    have h1 : ((N - D : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rwa [Nat.cast_sub hDle] at h1
  have hmNR : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
  have hrR : (r : ℝ) ≤ (D : ℝ) + 1 := by
    have : ((r : ℕ) : ℝ) ≤ ((D + 1 : ℕ) : ℝ) := by exact_mod_cast hr
    simpa using this
  have hrmR : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hrm
  have hreal := endgame_real hp hN hD hL hmR hmNR hrR hrmR hr1
  have hcast : (((r : ℤ) * ((N : ℤ) - 1) + ((r : ℤ) - 1) * ((m : ℤ) - (r : ℤ)) : ℤ) : ℝ)
      < (((m : ℤ) * (L : ℤ) : ℤ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hcast

end Prop55Aux

/-- **Proposition 5.5 (`m-no-vanish`)**.  Both standing assumptions on `L`
are explicit: `L ≥ 1` and `L ≥ 2N/p₀`.  The intended proof consumes
`lemma_5_4_strong`, rather than attempting the endpoint argument from
`lemma_5_4_simplified` alone.

For the endpoint repair, put `n = N - deg Q`, `m = |I|`, `r = dim V`,
`A = ⌈n/p₀⌉`, and `B = ⌈2n/p₀⌉`.  The strong bound gives
`L*m ≤ r*(n-1) + (r-1)*(m-r)`.  Its slack is smallest at `m = n`, `r = A`;
since `L` is an integer, the resulting gap is at least
`n*(B - 2*A + 1) + A^2`.  But `B ∈ {2*A - 1, 2*A}`, so this gap is positive.
No strengthening of `L ≥ 2N/p₀`, and no exceptional small-`N` range, is needed. -/
theorem proposition_5_5 (hD : IsFundamentalDiscriminant D) (hN : 1 ≤ N)
    (hp₀ : 1 ≤ p₀) (hL : 1 ≤ L)
    (hL_lower : 2 * (N : ℝ) / p₀ ≤ (L : ℝ))
    (Z : Fin N → ℤ√D) (hZ : Function.Injective Z) :
    bigM D N L (Omega N p₀) Z ≠ 0 := by
  classical
  intro hzero
  have hp₀pos : (0 : ℝ) < p₀ := lt_of_lt_of_le zero_lt_one hp₀
  -- Step 1: vanishing of `bigM` kills the Gram determinant.
  have hdet : (gramC D N L (Omega N p₀) Z).det = 0 := by
    have h := bigM_eq_det_gramC hD N L (Omega N p₀) Z
    rw [hzero] at h
    simpa using h.symm
  -- Step 2: a nonzero coefficient family annihilating every coordinate.
  obtain ⟨c, hcne, hrel⟩ := exists_coeffs_of_gramC_det_zero hdet
  -- Step 3: the bivariate polynomial and its degree bounds.
  let F : Polynomial (Polynomial ℂ) := OmegaPoly (Omega N p₀) c
  have hFne : F ≠ 0 := OmegaPoly_ne_zero hcne
  have hΩtot : ∀ q ∈ Omega N p₀, q.1 + q.2 < N := fun q hq => Omega_mem_totalDegree hp₀ hq
  have hDlt : p₀ * (F.natDegree : ℝ) < (N : ℝ) :=
    MonomialSupport.wdeg_OmegaPoly_lt (D := D) hp₀pos hcne
  -- Step 4: the conjugate evaluation points and the at most `natDegree F` bad ones.
  let w : Fin N → ℂ := fun i => embC D (star (Z i))
  have hw_inj : Function.Injective w := Theorem5_2.embC_star_comp_injective hD hZ
  let bad : Finset (Fin N) := Finset.univ.filter (fun i => MonomialSupport.wEval F (w i) = 0)
  have hbad : bad.card ≤ F.natDegree :=
    MonomialSupport.card_bad_le_natDegree F w hw_inj hFne
  -- Step 5: the good subset, reindexed by `Fin m`.
  let G := {i : Fin N // MonomialSupport.wEval F (w i) ≠ 0}
  let m := Fintype.card G
  have hsum_raw : (Finset.univ.filter (fun i : Fin N => MonomialSupport.wEval F (w i) = 0)).card
      + Fintype.card {i : Fin N // MonomialSupport.wEval F (w i) ≠ 0} = N := by
    have hcard : Fintype.card {i : Fin N // MonomialSupport.wEval F (w i) ≠ 0}
        = (Finset.univ.filter (fun i : Fin N => MonomialSupport.wEval F (w i) ≠ 0)).card :=
      Fintype.card_subtype _
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin N)))
      (p := fun i => MonomialSupport.wEval F (w i) = 0)
    rw [hcard]
    simpa using hsplit
  have hmcard : m = N - bad.card := by
    have h := hsum_raw
    dsimp only [m, G, bad] at h ⊢
    omega
  have hm_le : N - F.natDegree ≤ m := by
    have h := Nat.sub_le_sub_left hbad N
    omega
  have hmN : m ≤ N := by omega
  have hm1 : 1 ≤ m := by
    have h1 : F.natDegree < N := by
      have : (F.natDegree : ℝ) ≤ p₀ * (F.natDegree : ℝ) := by
        nlinarith
      have h2 : (F.natDegree : ℝ) < (N : ℝ) := by linarith
      exact_mod_cast h2
    omega
  -- Step 6: the univariate family.
  let e : G ≃ Fin m := Fintype.equivFin G
  let w' : Fin m → ℂ := fun t => w (e.symm t).1
  let f : Fin m → Polynomial ℂ := fun t => MonomialSupport.wEval F (w' t)
  let z : Fin m → ℂ := fun t => embC D (Z (e.symm t).1)
  have hf : ∀ t, f t ≠ 0 := fun t => (e.symm t).2
  have hz : Function.Injective z := by
    intro s t hst
    have h1 : (e.symm s).1 = (e.symm t).1 := Theorem5_2.embC_comp_injective hD hZ hst
    exact e.symm.injective (Subtype.ext h1)
  have hdeg : ∀ t, (f t).natDegree ≤ N - 1 := fun t =>
    MonomialSupport.natDegree_wEval_OmegaPoly_le hΩtot (w' t)
  have hmult : ∀ t, L ≤ Polynomial.rootMultiplicity (z t) (f t) := fun t =>
    MonomialSupport.le_rootMultiplicity hrel (e.symm t).1 hL (e.symm t).2
  -- Step 7: the strong Wronskian bound against the forced vanishing orders.
  let r : ℕ := Module.finrank ℂ (polySpan f)
  have hstrong : (∑ t : Fin m, (Polynomial.rootMultiplicity (z t) (f t) : ℤ))
      ≤ (r : ℤ) * ((N : ℤ) - 1) + ((r : ℤ) - 1) * ((m : ℤ) - (r : ℤ)) := by
    have h := lemma_5_4_strong (k := ℂ) (m := m) (d := N - 1) f z hf hdeg hz
    have hcast : (((N - 1 : ℕ)) : ℤ) = (N : ℤ) - 1 := by
      have h1 : 1 ≤ N := hN
      omega
    simpa [r, hcast] using h
  have hlower : (m : ℤ) * (L : ℤ)
      ≤ ∑ t : Fin m, (Polynomial.rootMultiplicity (z t) (f t) : ℤ) := by
    have h1 : ∑ t : Fin m, (L : ℤ)
        ≤ ∑ t : Fin m, (Polynomial.rootMultiplicity (z t) (f t) : ℤ) := by
      refine Finset.sum_le_sum fun t _ => ?_
      exact_mod_cast hmult t
    simpa using h1
  have hrle : r ≤ m := by
    have h : Set.finrank ℂ (Set.range f) ≤ m := by
      simpa using finrank_range_le_card (R := ℂ) f
    exact h
  have hrspan : r ≤ F.natDegree + 1 :=
    MonomialSupport.finrank_polySpan_wEval_le F w' f (fun t => rfl)
  have hr1 : 1 ≤ r := by
    obtain ⟨t⟩ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    have hne : f t ≠ 0 := hf t
    have : Module.Finite ℂ (polySpan f) :=
      Module.Finite.span_of_finite ℂ (Set.finite_range f)
    have hle : Submodule.span ℂ {f t} ≤ polySpan f := by
      refine Submodule.span_le.mpr ?_
      rintro _ rfl
      exact Submodule.subset_span ⟨t, rfl⟩
    have hone : Module.finrank ℂ (Submodule.span ℂ {f t}) = 1 := finrank_span_singleton hne
    have hmono : Module.finrank ℂ (Submodule.span ℂ {f t}) ≤ Module.finrank ℂ (polySpan f) :=
      Submodule.finrank_mono hle
    omega
  -- Step 8: the integer endgame.
  have hend : (r : ℤ) * ((N : ℤ) - 1) + ((r : ℤ) - 1) * ((m : ℤ) - (r : ℤ)) < (m : ℤ) * (L : ℤ) :=
    endgame_int (p₀ := p₀) hp₀ hN hDlt hL_lower hm_le hmN hrspan hrle hr1
  omega

section JmixReduction

/-! ## Reduction of `jmix` to three named inputs

The paper's derivation of `jmix` from the Archimedean bound, the `p`-adic
divisibility, Chebyshev's estimate and Mertens' upper bound is carried out here.
The only inputs that are not already proved in `LandauSiegel.Theorem5_2` are
* `bigM ≠ 0` (Proposition 5.5),
* the `p`-adic divisibility, and
* Mertens' upper bound.
They appear as explicit hypotheses of `jmix_of_inputs`. -/

/-- `⌊n/m⌋ ≥ n/m - 1` for natural numbers, read in `ℝ`. -/
lemma nat_div_cast_sub_one_le (n m : ℕ) : (n : ℝ) / m - 1 ≤ (n / m : ℕ) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · simp [hm]
  · have hcast : ((n / m : ℕ) : ℝ) * (m : ℝ) + ((n % m : ℕ) : ℝ) = (n : ℝ) := by
      have h := Nat.div_add_mod n m
      have := congrArg (fun x : ℕ => (x : ℝ)) h
      push_cast at this
      linarith
    have h2 : ((n % m : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast Nat.mod_lt n hm
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hkey : (n : ℝ) / (m : ℝ) ≤ ((n / m : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hmpos]
      nlinarith [hcast, h2]
    linarith

/-- The primes `p ≤ N` that are inert in `ℚ(√D)` and satisfy `p₀ ≤ p`. -/
noncomputable def inertPrimes (D : ℤ) (N : ℕ) (p₀ : ℝ) : Finset ℕ :=
  (((range (N + 1)).filter Nat.Prime).filter (fun p : ℕ => p₀ ≤ (p : ℝ))).filter
    (fun p : ℕ => kroneckerPrime D p = -1)

lemma mem_inertPrimes {D : ℤ} {N : ℕ} {p₀ : ℝ} {p : ℕ} :
    p ∈ inertPrimes D N p₀ ↔
      p ≤ N ∧ p.Prime ∧ p₀ ≤ (p : ℝ) ∧ kroneckerPrime D p = -1 := by
  simp [inertPrimes, and_assoc]

theorem inertSumGe_eq_sum_inertPrimes (D : ℤ) (N : ℕ) (p₀ : ℝ) :
    inertSumGe D p₀ N = ∑ p ∈ inertPrimes D N p₀, Real.log p / p := by
  unfold inertSumGe inertPrimes
  conv_rhs => rw [Finset.sum_filter]

/-- `p ^ k ∣ M` with `M ≠ 0` forces `k ≤ v_p(M)`. -/
lemma le_padicValNat_of_dvd {p k : ℕ} (hp : p.Prime) {M : ℤ} (hM : M ≠ 0)
    (h : (p : ℤ) ^ k ∣ M) : k ≤ padicValNat p M.natAbs := by
  have hnat : M.natAbs ≠ 0 := by simpa [Int.natAbs_eq_zero] using hM
  have hdvd : p ^ k ∣ M.natAbs := by
    rw [← Int.natCast_dvd]
    push_cast
    exact h
  rw [Nat.padicValNat_def]
  exact (padicValNat_dvd_iff_le_of_ne_one hp.ne_one hnat).mp hdvd

/-- **Lower bound for `log |M|`** from the `p`-adic divisibility, the
log-product formula and Chebyshev's estimate. -/
theorem log_abs_bigM_ge {D : ℤ} {N L : ℕ} {p₀ : ℝ} (hp₀ : 2 < p₀) (hN : 1 ≤ N)
    (Z : Fin N → ℤ√D) (hM : bigM D N L (Omega N p₀) Z ≠ 0)
    (hpadic : ∀ (p : ℕ), p.Prime → p ≠ 2 → p₀ ≤ (p : ℝ) →
      kroneckerPrime D p = -1 →
      (p : ℤ) ^ (2 * ∑ q : ↥(Omega N p₀), q.1.1 / p) ∣ bigM D N L (Omega N p₀) Z) :
    2 * rBareSum N p₀ * inertSumGe D p₀ N - 2 * (J N p₀ : ℝ) * ((N : ℝ) * Real.log 4)
      ≤ Real.log |(bigM D N L (Omega N p₀) Z : ℝ)| := by
  set M := bigM D N L (Omega N p₀) Z with hMdef
  have hM' : M ≠ 0 := hM
  have hmem : ∀ p ∈ inertPrimes D N p₀,
      p ≤ N ∧ p.Prime ∧ p₀ ≤ (p : ℝ) ∧ kroneckerPrime D p = -1 :=
    fun p hp => mem_inertPrimes.mp hp
  have hsub : inertPrimes D N p₀ ⊆ (range (N + 1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨h1, h2, -, -⟩ := hmem p hp
    simp [Nat.lt_succ_iff, h2, h1]
  -- (1) the log-product lower bound, restricted to the inert primes
  have hlog1 : ∑ p ∈ inertPrimes D N p₀,
      ((2 * ∑ q : ↥(Omega N p₀), q.1.1 / p : ℕ) : ℝ) * Real.log p
        ≤ Real.log |(M : ℝ)| := by
    refine le_trans (le_trans (Finset.sum_le_sum ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)) (log_product_prime_sum_le hM' N)
    · intro p hp
      obtain ⟨-, hpp, hp0, hkr⟩ := hmem p hp
      have hp2 : p ≠ 2 := by
        have : (2 : ℝ) < (p : ℝ) := lt_of_lt_of_le hp₀ hp0
        intro h; rw [h] at this; norm_num at this
      have hk : 2 * ∑ q : ↥(Omega N p₀), q.1.1 / p ≤ padicValNat p M.natAbs :=
        le_padicValNat_of_dvd hpp hM' (hpadic p hpp hp2 hp0 hkr)
      have hcast : ((2 * ∑ q : ↥(Omega N p₀), q.1.1 / p : ℕ) : ℝ)
          ≤ (padicValNat p M.natAbs : ℝ) := by exact_mod_cast hk
      have hlogp : (0 : ℝ) ≤ Real.log p :=
        Real.log_nonneg (by exact_mod_cast hpp.one_le)
      exact mul_le_mul_of_nonneg_right hcast hlogp
    · intro p hp _
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2
      have h1 : (0 : ℝ) ≤ (padicValNat p M.natAbs : ℝ) := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_le)
      exact mul_nonneg h1 h2
  -- (2) the floor inequality
  have hK : ∀ p ∈ inertPrimes D N p₀,
      rBareSum N p₀ / p - (J N p₀ : ℝ)
        ≤ ((∑ q : ↥(Omega N p₀), q.1.1 / p : ℕ) : ℝ) := by
    intro p hp
    have hpp : p.Prime := (hmem p hp).2.1
    have hp0 : p ≠ 0 := hpp.ne_zero
    have h1 : ∑ q : ↥(Omega N p₀), ((q.1.1 : ℝ) / p - 1)
        ≤ ((∑ q : ↥(Omega N p₀), q.1.1 / p : ℕ) : ℝ) := by
      calc ∑ q : ↥(Omega N p₀), ((q.1.1 : ℝ) / p - 1)
          ≤ ∑ q : ↥(Omega N p₀), ((q.1.1 / p : ℕ) : ℝ) :=
            Finset.sum_le_sum (fun q _ => nat_div_cast_sub_one_le _ _)
        _ = ((∑ q : ↥(Omega N p₀), q.1.1 / p : ℕ) : ℝ) := by push_cast; ring
    have hs : ∑ q : ↥(Omega N p₀), (q.1.1 : ℝ) = rBareSum N p₀ := by
      rw [rBareSum]
      exact Finset.sum_coe_sort (s := Omega N p₀) (f := fun q : ℕ × ℕ => (q.1 : ℝ))
    have hc : ∑ _q : ↥(Omega N p₀), (1 : ℝ) = (J N p₀ : ℝ) := by simp [J]
    have hdiv : ∑ q : ↥(Omega N p₀), ((q.1.1 : ℝ) / p) = rBareSum N p₀ / p := by
      rw [← Finset.sum_div, hs]
    have h2 : ∑ q : ↥(Omega N p₀), ((q.1.1 : ℝ) / p - 1)
        = rBareSum N p₀ / p - (J N p₀ : ℝ) := by
      rw [Finset.sum_sub_distrib, hdiv, hc]
    linarith [h1, h2]
  have hfloor : rBareSum N p₀ * (∑ p ∈ inertPrimes D N p₀, Real.log p / p)
      - (J N p₀ : ℝ) * (∑ p ∈ inertPrimes D N p₀, Real.log p)
      ≤ ∑ p ∈ inertPrimes D N p₀,
          ((∑ q : ↥(Omega N p₀), q.1.1 / p : ℕ) : ℝ) * Real.log p := by
    have hstep : ∑ p ∈ inertPrimes D N p₀,
        (rBareSum N p₀ / p - (J N p₀ : ℝ)) * Real.log p
        ≤ ∑ p ∈ inertPrimes D N p₀,
          ((∑ q : ↥(Omega N p₀), q.1.1 / p : ℕ) : ℝ) * Real.log p := by
      refine Finset.sum_le_sum (fun p hp => ?_)
      have hpp : p.Prime := (hmem p hp).2.1
      have hlogp : (0 : ℝ) ≤ Real.log p :=
        Real.log_nonneg (by exact_mod_cast hpp.one_le)
      exact mul_le_mul_of_nonneg_right (hK p hp) hlogp
    have hsplit : ∑ p ∈ inertPrimes D N p₀,
        (rBareSum N p₀ / p - (J N p₀ : ℝ)) * Real.log p
        = rBareSum N p₀ * (∑ p ∈ inertPrimes D N p₀, Real.log p / p)
          - (J N p₀ : ℝ) * (∑ p ∈ inertPrimes D N p₀, Real.log p) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun p hp => ?_)
      have hpp : p.Prime := (hmem p hp).2.1
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.ne_zero
      field_simp
    rwa [hsplit] at hstep
  -- (3) Chebyshev's upper estimate
  have hTle : ∑ p ∈ inertPrimes D N p₀, Real.log p ≤ (N : ℝ) * Real.log 4 := by
    have h1 : ∑ p ∈ inertPrimes D N p₀, Real.log p
        ≤ ∑ p ∈ (range (N + 1)).filter Nat.Prime, Real.log p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le))
    have h2 : ∑ p ∈ (range (N + 1)).filter Nat.Prime, Real.log p
        = primeSum (fun p => Real.log p) N := rfl
    linarith [h1, chebyshev_theta N]
  -- assemble
  have hJnn : (0 : ℝ) ≤ (J N p₀ : ℝ) := Nat.cast_nonneg _
  have hlog2 : 2 * (∑ p ∈ inertPrimes D N p₀,
      ((∑ q : ↥(Omega N p₀), q.1.1 / p : ℕ) : ℝ) * Real.log p)
      = ∑ p ∈ inertPrimes D N p₀,
        ((2 * ∑ q : ↥(Omega N p₀), q.1.1 / p : ℕ) : ℝ) * Real.log p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    push_cast
    ring
  rw [inertSumGe_eq_sum_inertPrimes]
  rw [← hlog2] at hlog1
  nlinarith [hlog1, hfloor, hTle, hJnn]

lemma inertPrimes_subset (D : ℤ) (N : ℕ) (p₀ : ℝ) :
    inertPrimes D N p₀ ⊆ (range (N + 1)).filter Nat.Prime := by
  intro p hp
  obtain ⟨h1, h2, -, -⟩ := mem_inertPrimes.mp hp
  simp [Nat.lt_succ_iff, h2, h1]

lemma inertSumGe_le_primeSum (D : ℤ) (N : ℕ) (p₀ : ℝ) :
    inertSumGe D p₀ N ≤ primeSum (fun p => Real.log p / p) N := by
  rw [inertSumGe_eq_sum_inertPrimes]
  have h1 : ∑ p ∈ inertPrimes D N p₀, Real.log p / p
      ≤ ∑ p ∈ (range (N + 1)).filter Nat.Prime, Real.log p / p := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (inertPrimes_subset D N p₀) ?_
    intro p hp _
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpp.one_le)) (Nat.cast_nonneg _)
  have h2 : (∑ p ∈ (range (N + 1)).filter Nat.Prime, Real.log p / p)
      = primeSum (fun p => Real.log p / p) N := rfl
  linarith [h1]

lemma sum_fst_eq_rBareSum (N : ℕ) (p₀ : ℝ) :
    ∑ q : ↥(Omega N p₀), (q.1.1 : ℝ) = rBareSum N p₀ := by
  rw [rBareSum]
  exact Finset.sum_coe_sort (s := Omega N p₀) (f := fun q : ℕ × ℕ => (q.1 : ℝ))

lemma sum_one_coe (N : ℕ) (p₀ : ℝ) :
    ∑ _q : ↥(Omega N p₀), (1 : ℝ) = (J N p₀ : ℝ) := by simp [J]

/-- **Equation `jmix`**, reduced to three named inputs: non-vanishing of `M`
(Proposition 5.5), the `p`-adic divisibility, and Mertens' upper bound. -/
theorem jmix_of_inputs {D : ℤ} {N L : ℕ} {p₀ : ℝ}
    (hD : IsFundamentalDiscriminant D) (hN : 1 ≤ N) (hp₀ : 2 < p₀)
    (hL : 1 ≤ L) (hL_lower : 2 * (N : ℝ) / p₀ ≤ (L : ℝ))
    (Z : Fin N → ℤ√D) (hZ : Function.Injective Z) (hZb : SmallEvaluations D Z)
    (hM : bigM D N L (Omega N p₀) Z ≠ 0)
    (hpadic : ∀ (p : ℕ), p.Prime → p ≠ 2 → p₀ ≤ (p : ℝ) →
      kroneckerPrime D p = -1 →
      (p : ℤ) ^ (2 * ∑ q : ↥(Omega N p₀), q.1.1 / p) ∣ bigM D N L (Omega N p₀) Z)
    (hmertens : primeSum (fun p => Real.log p / p) N ≤ Real.log (4 * (N : ℝ))) :
    rSum N p₀ *
        (inertSumGe D p₀ N - 1 / 2 * Real.log (4 * (N : ℝ)) -
          1 / 4 * Real.log (absD D)) ≤
      (J N p₀ : ℝ) / 2 * Real.log (4 * (N : ℝ)) +
        (J N p₀ : ℝ) * (N : ℝ) * Real.log 4 +
        (J N p₀ : ℝ) / 2 * Real.log (2 * (N : ℝ) * (L : ℝ)) +
        (L : ℝ) * (J N p₀ : ℝ) * Real.log (N : ℝ) +
        ∑ q : ↥(Omega N p₀), ((q.1.2 : ℝ) - 1 / 2) *
          (1 / 2 * Real.log (4 * (N : ℝ)) + 1 / 4 * Real.log (absD D)) := by
  set L4 : ℝ := 1 / 2 * Real.log (4 * (N : ℝ)) + 1 / 4 * Real.log (absD D) with hL4
  set Sr : ℝ := ∑ q : ↥(Omega N p₀), (q.1.1 : ℝ) with hSr
  set Ss : ℝ := ∑ q : ↥(Omega N p₀), (q.1.2 : ℝ) with hSs
  set Jc : ℝ := (J N p₀ : ℝ) with hJc
  set S : ℝ := inertSumGe D p₀ N with hSdef
  set A2 : ℝ := ∑ q : ↥(Omega N p₀),
    (((q.1.1 + q.1.2 : ℕ) : ℝ)) * (Real.log (4 * (N : ℝ)) + 1 / 2 * Real.log (absD D)) with hA2
  have hp₀1 : 1 ≤ p₀ := le_of_lt (lt_trans (by norm_num) hp₀)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hcard : (((Omega N p₀).card : ℕ) : ℝ) = Jc := by rw [hJc, J]
  -- the archimedean upper bound
  have hΩ : ∀ q ∈ Omega N p₀, q.1 + q.2 < N :=
    fun q hq => Omega_mem_totalDegree hp₀1 hq
  have hArch0 := archimedean hD hN hL (Omega N p₀) Z hZb hΩ
  -- the p-adic lower bound
  have hLow0 := log_abs_bigM_ge (D := D) (N := N) (L := L) (p₀ := p₀) hp₀ hN Z hM hpadic
  -- Mertens' upper bound for the inert-prime sum
  have hmert : S ≤ Real.log (4 * (N : ℝ)) := by
    rw [hSdef]
    linarith [inertSumGe_le_primeSum D N p₀, hmertens]
  -- put the Archimedean bound in the abbreviations
  have hArch : Real.log |(bigM D N L (Omega N p₀) Z : ℝ)| ≤
      Jc * Real.log (2 * (N : ℝ) * (L : ℝ)) + 2 * (L : ℝ) * Jc * Real.log (N : ℝ) + A2 := by
    have h := hArch0
    rw [hcard, ← hA2] at h
    simpa using h
  have hLow : 2 * Sr * S - 2 * Jc * ((N : ℝ) * Real.log 4)
      ≤ Real.log |(bigM D N L (Omega N p₀) Z : ℝ)| := by
    have h := hLow0
    rw [← sum_fst_eq_rBareSum, ← hSr, ← hSdef, ← hJc] at h
    simpa using h
  -- `A2 = 2 * (Sr + Ss) * L4`
  have hsumAdd : ∑ q : ↥(Omega N p₀), (((q.1.1 + q.1.2 : ℕ) : ℝ)) = Sr + Ss := by
    have hstep : ∀ q : ↥(Omega N p₀),
        (((q.1.1 + q.1.2 : ℕ) : ℝ)) = (q.1.1 : ℝ) + (q.1.2 : ℝ) := by
      intro q; push_cast; ring
    rw [Finset.sum_congr rfl (fun q _ => hstep q), Finset.sum_add_distrib, ← hSr, ← hSs]
  have hA2eq : A2 = 2 * (Sr + Ss) * L4 := by
    have hstep : ∀ q : ↥(Omega N p₀),
        (((q.1.1 + q.1.2 : ℕ) : ℝ)) *
            (Real.log (4 * (N : ℝ)) + 1 / 2 * Real.log (absD D))
          = 2 * ((((q.1.1 + q.1.2 : ℕ) : ℝ)) * L4) := by
      intro q; rw [hL4]; ring
    calc A2 = ∑ q : ↥(Omega N p₀), (((q.1.1 + q.1.2 : ℕ) : ℝ)) *
            (Real.log (4 * (N : ℝ)) + 1 / 2 * Real.log (absD D)) := hA2
      _ = ∑ q : ↥(Omega N p₀), 2 * ((((q.1.1 + q.1.2 : ℕ) : ℝ)) * L4) :=
            Finset.sum_congr rfl (fun q _ => hstep q)
      _ = 2 * ∑ q : ↥(Omega N p₀), ((((q.1.1 + q.1.2 : ℕ) : ℝ)) * L4) := by
            rw [Finset.mul_sum]
      _ = 2 * ((∑ q : ↥(Omega N p₀), (((q.1.1 + q.1.2 : ℕ) : ℝ))) * L4) := by
            rw [Finset.sum_mul]
      _ = 2 * ((Sr + Ss) * L4) := by rw [hsumAdd]
      _ = 2 * (Sr + Ss) * L4 := by ring
  -- `rSum = Sr + Jc/2`
  have hhalf : ∑ _q : ↥(Omega N p₀), (1 / 2 : ℝ) = Jc / 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hJc, J]
    simp
    ring
  have hrSum : rSum N p₀ = Sr + Jc / 2 := by
    have hcoe : rSum N p₀ = ∑ q : ↥(Omega N p₀), ((q.1.1 : ℝ) + 1 / 2) := by
      rw [rSum]
      exact (Finset.sum_coe_sort (s := Omega N p₀)
        (f := fun q : ℕ × ℕ => (q.1 : ℝ) + 1 / 2)).symm
    rw [hcoe, Finset.sum_add_distrib, ← hSr, hhalf]
  -- the sum over `s_j`
  have hsSum : ∑ q : ↥(Omega N p₀), ((q.1.2 : ℝ) - 1 / 2) * L4 = Ss * L4 - Jc / 2 * L4 := by
    have hsub : ∑ q : ↥(Omega N p₀), ((q.1.2 : ℝ) - 1 / 2) = Ss - Jc / 2 := by
      rw [Finset.sum_sub_distrib, ← hSs, hhalf]
    calc ∑ q : ↥(Omega N p₀), ((q.1.2 : ℝ) - 1 / 2) * L4
        = (∑ q : ↥(Omega N p₀), ((q.1.2 : ℝ) - 1 / 2)) * L4 := by rw [Finset.sum_mul]
      _ = (Ss - Jc / 2) * L4 := by rw [hsub]
      _ = Ss * L4 - Jc / 2 * L4 := by ring
  -- assemble
  have h1 : Sr * S ≤ Jc / 2 * Real.log (2 * (N : ℝ) * (L : ℝ)) +
      (L : ℝ) * Jc * Real.log (N : ℝ) + (Sr + Ss) * L4 + Jc * ((N : ℝ) * Real.log 4) := by
    rw [hA2eq] at hArch
    linarith [hArch, hLow]
  have h2 : Jc / 2 * S ≤ Jc / 2 * Real.log (4 * (N : ℝ)) := by
    refine mul_le_mul_of_nonneg_left hmert ?_
    rw [hJc]; positivity
  have hgoal : rSum N p₀ * (inertSumGe D p₀ N - 1 / 2 * Real.log (4 * (N : ℝ)) -
      1 / 4 * Real.log (absD D)) = (Sr + Jc / 2) * (S - L4) := by
    rw [hL4, hSdef, hrSum]
    ring
  rw [hgoal, hsSum]
  have hmain : Sr * S - Sr * L4 + Jc / 2 * S - Jc / 2 * L4
      ≤ Jc / 2 * Real.log (4 * (N : ℝ)) + Jc * ((N : ℝ) * Real.log 4) +
        Jc / 2 * Real.log (2 * (N : ℝ) * (L : ℝ)) + (L : ℝ) * Jc * Real.log (N : ℝ) +
        (Ss * L4 - Jc / 2 * L4) := by
    linarith [h1, h2]
  linarith [hmain]


end JmixReduction

/-- **Equation `jmix`**, after the Archimedean bound, the `p`-adic bound, and
the log-product formula.  The lower bound `2 < p₀` makes every prime in
`inertSumGe` odd; it holds for the final parameter choice below. -/
theorem jmix (hD : IsFundamentalDiscriminant D) (hN : 1 ≤ N)
    (hp₀ : 2 < p₀) (hL : 1 ≤ L) (hL_lower : 2 * (N : ℝ) / p₀ ≤ (L : ℝ))
    (Z : Fin N → ℤ√D) (hZ : Function.Injective Z) (hZb : SmallEvaluations D Z) :
    rSum N p₀ *
        (inertSumGe D p₀ N - 1 / 2 * Real.log (4 * (N : ℝ)) -
          1 / 4 * Real.log (absD D)) ≤
      (J N p₀ : ℝ) / 2 * Real.log (4 * (N : ℝ)) +
        (J N p₀ : ℝ) * (N : ℝ) * Real.log 4 +
        (J N p₀ : ℝ) / 2 * Real.log (2 * (N : ℝ) * (L : ℝ)) +
        (L : ℝ) * (J N p₀ : ℝ) * Real.log (N : ℝ) +
        ∑ q : ↥(Omega N p₀), ((q.1.2 : ℝ) - 1 / 2) *
          (1 / 2 * Real.log (4 * (N : ℝ)) + 1 / 4 * Real.log (absD D)) := by
  have hp₀1 : 1 ≤ p₀ := le_of_lt (lt_trans (by norm_num) hp₀)
  exact jmix_of_inputs hD hN hp₀ hL hL_lower Z hZ hZb
    (proposition_5_5 D N L p₀ hD hN hp₀1 hL hL_lower Z hZ)
    (fun p hpp hp2 hp0 hkr => padic_divisibility D N L p₀ hD hp₀1 Z hpp hp2 hp0 hkr)
    (mertens_upper hN)

end Parameters

/-- The right-hand side of equation `siegel-char-est`, before specializing
`p₀` and `L`. -/
noncomputable def auxiliaryBound (D : ℤ) (N L : ℕ) (p₀ : ℝ) : ℝ :=
  1 / 2 * Real.log (4 * (N : ℝ)) + 1 / 4 * Real.log (absD D) +
    Real.log p₀ + mfun p₀ +
    3 * (1 + (p₀ + 1) / (N : ℝ)) ^ 2 *
      (1 / 2 * Real.log (4 * (N : ℝ)) +
        1 / 2 * Real.log (2 * (N : ℝ) * (L : ℝ)) +
        (N : ℝ) * Real.log 4 + (L : ℝ) * Real.log (N : ℝ)) / (N : ℝ) +
    (1 + 3 / (N : ℝ)) *
      (1 / 2 * Real.log (4 * (N : ℝ)) + 1 / 4 * Real.log (absD D)) / p₀

/-! ## `siegel_char_est` from `jmix` and the two lattice inputs -/

/-- `log p / p ≥ 0` for a prime `p`. -/
lemma prime_log_div_nonneg {p : ℕ} (hp : p.Prime) : (0 : ℝ) ≤ Real.log p / p :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) (Nat.cast_nonneg _)

lemma primeSum_log_div_nonneg (N : ℕ) : (0 : ℝ) ≤ primeSum (fun p => Real.log p / p) N := by
  refine Finset.sum_nonneg (fun p hp => ?_)
  exact prime_log_div_nonneg (Finset.mem_filter.mp hp).2

lemma log_add_mfun_nonneg (x : ℝ) : 0 ≤ Real.log x + mfun x := by
  have h := primeSum_log_div_nonneg ⌊x⌋₊
  simp only [mfun]
  linarith

/-- **Equation `siegel-char-est`**, reduced to `jmix` plus the three numerical
consequences of Lemma 5.3 (`j-bound`, `rj-bound`, `sj-bound`). -/
theorem siegel_char_est_of_inputs {D : ℤ} {N L : ℕ} {p₀ : ℝ}
    (hD : IsFundamentalDiscriminant D) (hN : 1 ≤ N) (hp₀ : 2 < p₀)
    (hL : 1 ≤ L) (hL_lower : 2 * (N : ℝ) / p₀ ≤ (L : ℝ))
    (Z : Fin N → ℤ√D) (hZ : Function.Injective Z) (hZb : SmallEvaluations D Z)
    (hM : bigM D N L (Omega N p₀) Z ≠ 0)
    (hpadic : ∀ (p : ℕ), p.Prime → p ≠ 2 → p₀ ≤ (p : ℝ) →
      kroneckerPrime D p = -1 →
      (p : ℤ) ^ (2 * ∑ q : ↥(Omega N p₀), q.1.1 / p) ∣ bigM D N L (Omega N p₀) Z)
    (hmertens : primeSum (fun p => Real.log p / p) N ≤ Real.log (4 * (N : ℝ)))
    (hJ : (J N p₀ : ℝ) ≤ ((N : ℝ) + p₀ + 1) ^ 2 / (2 * p₀))
    (hR : (N : ℝ) ^ 3 / (6 * p₀) ≤ rSum N p₀)
    (hSs : sSum N p₀ ≤ (N : ℝ) ^ 3 / (6 * p₀ ^ 2) + (N : ℝ) ^ 2 / (2 * p₀ ^ 2)) :
    inertSum D N ≤ auxiliaryBound D N L p₀ := by
  have hp₀' : (0 : ℝ) < p₀ := lt_trans (by norm_num) hp₀
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hD3 : (3 : ℝ) ≤ absD D := three_le_absD hD
  have hlog4N : 0 ≤ Real.log (4 * (N : ℝ)) := Real.log_nonneg (by nlinarith)
  have hlogD : 0 ≤ Real.log (absD D) := Real.log_nonneg (by linarith)
  have hlog2NL : 0 ≤ Real.log (2 * (N : ℝ) * (L : ℝ)) := Real.log_nonneg (by nlinarith)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  set L4 : ℝ := 1 / 2 * Real.log (4 * (N : ℝ)) + 1 / 4 * Real.log (absD D) with hL4
  set R : ℝ := rSum N p₀ with hRdef
  set Jc : ℝ := (J N p₀ : ℝ) with hJc
  set A : ℝ := 1 / 2 * Real.log (4 * (N : ℝ)) + 1 / 2 * Real.log (2 * (N : ℝ) * (L : ℝ)) +
    (N : ℝ) * Real.log 4 + (L : ℝ) * Real.log (N : ℝ) with hA
  set S : ℝ := inertSumGe D p₀ N with hS
  set Ssm : ℝ := sSum N p₀ with hSsm
  have hL4nn : 0 ≤ L4 := by rw [hL4]; linarith
  have hAnn : 0 ≤ A := by rw [hA]; nlinarith
  have hRpos : 0 < R := by
    have hK : 0 < (N : ℝ) ^ 3 / (6 * p₀) := by positivity
    rw [hRdef]; linarith
  have hcoef : 0 ≤ 6 * p₀ / (N : ℝ) ^ 3 := by positivity
  -- jmix in the abbreviations
  have hjS : ∑ q : ↥(Omega N p₀), ((q.1.2 : ℝ) - 1 / 2) = Ssm := by
    rw [hSsm, sSum]
    exact Finset.sum_coe_sort (s := Omega N p₀) (f := fun q : ℕ × ℕ => (q.2 : ℝ) - 1 / 2)
  have hmix0 : R * (S - L4) ≤ Jc * A + Ssm * L4 := by
    have hj := jmix_of_inputs hD hN hp₀ hL hL_lower Z hZ hZb hM hpadic hmertens
    have h1 : rSum N p₀ * (inertSumGe D p₀ N - 1 / 2 * Real.log (4 * (N : ℝ)) -
        1 / 4 * Real.log (absD D)) = R * (S - L4) := by
      rw [hL4, hS, hRdef]; ring
    have hs1 : ∑ q : ↥(Omega N p₀), ((q.1.2 : ℝ) - 1 / 2) *
        (1 / 2 * Real.log (4 * (N : ℝ)) + 1 / 4 * Real.log (absD D)) = Ssm * L4 := by
      rw [hL4, ← Finset.sum_mul, hjS]
    have h2 : (J N p₀ : ℝ) / 2 * Real.log (4 * (N : ℝ)) + (J N p₀ : ℝ) * (N : ℝ) * Real.log 4 +
        (J N p₀ : ℝ) / 2 * Real.log (2 * (N : ℝ) * (L : ℝ)) + (L : ℝ) * (J N p₀ : ℝ) * Real.log (N : ℝ) +
        ∑ q : ↥(Omega N p₀), ((q.1.2 : ℝ) - 1 / 2) *
          (1 / 2 * Real.log (4 * (N : ℝ)) + 1 / 4 * Real.log (absD D)) = Jc * A + Ssm * L4 := by
      rw [hs1, hA, hJc]; ring
    rw [h1, h2] at hj
    exact hj
  -- the numerical inequality from Lemma 5.3
  have hmix : (6 * p₀ / (N : ℝ) ^ 3) * (Jc * A + Ssm * L4) ≤
      3 * (1 + (p₀ + 1) / (N : ℝ)) ^ 2 * A / (N : ℝ) + (1 + 3 / (N : ℝ)) * L4 / p₀ := by
    have hb1 : Jc * A ≤ ((N : ℝ) + p₀ + 1) ^ 2 / (2 * p₀) * A :=
      mul_le_mul_of_nonneg_right hJ hAnn
    have hb2 : Ssm * L4 ≤ ((N : ℝ) ^ 3 / (6 * p₀ ^ 2) + (N : ℝ) ^ 2 / (2 * p₀ ^ 2)) * L4 :=
      mul_le_mul_of_nonneg_right hSs hL4nn
    have hkey : Jc * A + Ssm * L4 ≤ ((N : ℝ) + p₀ + 1) ^ 2 / (2 * p₀) * A +
        ((N : ℝ) ^ 3 / (6 * p₀ ^ 2) + (N : ℝ) ^ 2 / (2 * p₀ ^ 2)) * L4 := by linarith
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    have hpne : p₀ ≠ 0 := ne_of_gt hp₀'
    have hcalc : (6 * p₀ / (N : ℝ) ^ 3) * (((N : ℝ) + p₀ + 1) ^ 2 / (2 * p₀) * A +
            ((N : ℝ) ^ 3 / (6 * p₀ ^ 2) + (N : ℝ) ^ 2 / (2 * p₀ ^ 2)) * L4)
        = 3 * (1 + (p₀ + 1) / (N : ℝ)) ^ 2 * A / (N : ℝ) + (1 + 3 / (N : ℝ)) * L4 / p₀ := by
      field_simp
      ring
    exact le_trans (mul_le_mul_of_nonneg_left hkey hcoef) (le_of_eq hcalc)
  -- divide the jmix inequality by `R > 0`
  have hdiv : S - L4 ≤ (Jc * A + Ssm * L4) / R := by
    rw [le_div_iff₀ hRpos, mul_comm]
    exact hmix0
  -- assemble with the sign case split
  have hsmall : inertSum D N ≤ S + (Real.log p₀ + mfun p₀) := by
    have h := inertSum_le_inertSumGe_add (D := D) (N := N) (p₀ := p₀)
    simpa only [add_comm] using h
  have hml : 0 ≤ Real.log p₀ + mfun p₀ := log_add_mfun_nonneg p₀
  have haux : auxiliaryBound D N L p₀ = L4 + (Real.log p₀ + mfun p₀) +
      3 * (1 + (p₀ + 1) / (N : ℝ)) ^ 2 * A / (N : ℝ) + (1 + 3 / (N : ℝ)) * L4 / p₀ := by
    rw [auxiliaryBound, hL4, hA]
    ring
  have hnonneg1 : 0 ≤ 3 * (1 + (p₀ + 1) / (N : ℝ)) ^ 2 * A / (N : ℝ) := by
    have h1 : 0 ≤ 3 * (1 + (p₀ + 1) / (N : ℝ)) ^ 2 := by positivity
    exact div_nonneg (mul_nonneg h1 hAnn) (le_of_lt hNpos)
  have hnonneg2 : 0 ≤ (1 + 3 / (N : ℝ)) * L4 / p₀ := by
    have h1 : 0 ≤ 1 + 3 / (N : ℝ) := by positivity
    exact div_nonneg (mul_nonneg h1 hL4nn) (le_of_lt hp₀')
  rw [haux]
  by_cases hpos : 0 ≤ Jc * A + Ssm * L4
  · have hcoefR : 1 ≤ (6 * p₀ / (N : ℝ) ^ 3) * R := by
      have h1 : (6 * p₀ / (N : ℝ) ^ 3) * ((N : ℝ) ^ 3 / (6 * p₀)) = 1 := by
        have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
        have hpne : p₀ ≠ 0 := ne_of_gt hp₀'
        field_simp
      nlinarith [hR, hcoef, h1]
    have hle : (Jc * A + Ssm * L4) / R ≤ (6 * p₀ / (N : ℝ) ^ 3) * (Jc * A + Ssm * L4) := by
      rw [div_le_iff₀ hRpos]
      nlinarith [hcoefR, hpos]
    have hbound : S ≤ L4 + (6 * p₀ / (N : ℝ) ^ 3) * (Jc * A + Ssm * L4) := by
      linarith [hdiv, hle]
    linarith [hsmall, hbound, hmix, hml]
  · have hneg : Jc * A + Ssm * L4 ≤ 0 := le_of_lt (not_le.mp hpos)
    have hle0 : (Jc * A + Ssm * L4) / R ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hneg (le_of_lt hRpos)
    have hSle : S ≤ L4 := by linarith [hdiv, hle0]
    linarith [hsmall, hSle, hml, hnonneg1, hnonneg2]

/-- **Equation `siegel-char-est`**, with `p₀` and `L` still unspecified.
As in `jmix`, `2 < p₀` rules out the exceptional prime two. -/
theorem siegel_char_est {D : ℤ} (hD : IsFundamentalDiscriminant D)
    {N L : ℕ} (hN : 1 ≤ N) {p₀ : ℝ} (hp₀ : 2 < p₀)
    (hL : 1 ≤ L) (hL_lower : 2 * (N : ℝ) / p₀ ≤ (L : ℝ))
    (Z : Fin N → ℤ√D) (hZ : Function.Injective Z) (hZb : SmallEvaluations D Z) :
    inertSum D N ≤ auxiliaryBound D N L p₀ := by
  have hp₀1 : 1 ≤ p₀ := le_of_lt (lt_trans (by norm_num) hp₀)
  obtain ⟨-, hJ, hR, hSs⟩ := lemma_5_3 hN hp₀1
  exact siegel_char_est_of_inputs hD hN hp₀ hL hL_lower Z hZ hZb
    (proposition_5_5 D N L p₀ hD hN hp₀1 hL hL_lower Z hZ)
    (fun p hpp hp2 hp0 hkr => padic_divisibility D N L p₀ hD hp₀1 Z hpp hp2 hp0 hkr)
    (mertens_upper hN) hJ hR hSs

/-! ### The explicit error term and the final parameter specialization -/

/-- Equation `A-def`. -/
noncomputable def Aparam (t : ℝ) : ℝ :=
  3 * (1 + (13 * t + 2) / (2 * Real.exp t)) ^ 2 *
    (Real.log 4 + 4 / 13 + (Real.log 4 + 5 * t) / (2 * Real.exp t))

/-- Equation `B-def`. -/
noncomputable def Bparam (s t : ℝ) : ℝ :=
  (1 + 3 / Real.exp t) *
    (1 / 13 + (2 * Real.log s + 4 * Real.log 2) / (26 * t))

/-- `p₀ = (13/2) log N`, equation `param-choices` with `C₀ = 13/2`. -/
noncomputable def p₀Chosen (N : ℕ) : ℝ := (13 / 2 : ℝ) * Real.log N

/-- `L = ⌈2N/p₀⌉`, equation `param-choices`. -/
noncomputable def LChosen (N : ℕ) : ℕ := ⌈2 * (N : ℝ) / p₀Chosen N⌉₊

/-- The fully explicit replacement for the `O(1)` term in Theorem 5.2. -/
noncomputable def explicitRemainder (D : ℤ) (N : ℕ) : ℝ :=
  let t := Real.log (N : ℝ)
  Real.log 13 + Aparam t + Bparam (Real.sqrt (absD D)) t + mfun (13 * t / 2)

/-- The right-hand side of Theorem 5.2 (`siegel-explicit`). -/
noncomputable def mainBound (D : ℤ) (N : ℕ) : ℝ :=
  1 / 2 * Real.log (N : ℝ) + 1 / 4 * Real.log (absD D) +
    Real.log (Real.log (N : ℝ)) + explicitRemainder D N

/-- The eventual choice of `p₀` is in the odd-prime range whenever `N ≥ 2`. -/
theorem p₀Chosen_gt_two {N : ℕ} (hN : 2 ≤ N) : 2 < p₀Chosen N := by
  have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hN'
  have h2 : (4 / 13 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  unfold p₀Chosen
  linarith

/-- `LChosen` is a positive integer when `N ≥ 2`. -/
theorem LChosen_pos {N : ℕ} (hN : 2 ≤ N) : 1 ≤ LChosen N := by
  have h2 : 2 < p₀Chosen N := p₀Chosen_gt_two hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  unfold LChosen
  exact Nat.one_le_ceil_iff.mpr (by positivity)

/-- The ceiling choice satisfies the hypothesis of Proposition 5.5. -/
theorem LChosen_lower {N : ℕ} (hN : 2 ≤ N) :
    2 * (N : ℝ) / p₀Chosen N ≤ (LChosen N : ℝ) := by
  unfold LChosen
  exact Nat.le_ceil _

/-- The standard upper estimate for the ceiling choice of `L`. -/
theorem LChosen_upper {N : ℕ} (hN : 2 ≤ N) :
    (LChosen N : ℝ) ≤ 2 * (N : ℝ) / p₀Chosen N + 1 := by
  have h2 : 2 < p₀Chosen N := p₀Chosen_gt_two hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hnn : (0 : ℝ) ≤ 2 * (N : ℝ) / p₀Chosen N := by positivity
  unfold LChosen
  have := Nat.ceil_lt_add_one hnn
  linarith

/-- The side condition `2L ≤ N` used when estimating `log(2NL)` in the final
constant computation. -/
theorem two_LChosen_le {N : ℕ} (hN : 2 ≤ N) : 2 * LChosen N ≤ N := by
  have hlog2 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  suffices h : 2 * (N : ℝ) / p₀Chosen N ≤ ((N / 2 : ℕ) : ℝ) by
    have hL : LChosen N ≤ N / 2 := by
      rw [LChosen]
      exact Nat.ceil_le.mpr h
    rw [Nat.mul_comm 2, ← Nat.le_div_iff_mul_le (show 0 < 2 by norm_num)]
    exact hL
  rcases lt_or_ge N 4 with h4 | h4
  · interval_cases N
    · have hden : (4 : ℝ) < (13 / 2) * Real.log 2 := by nlinarith
      have h1 : (2 : ℝ) * 2 / ((13 / 2) * Real.log 2) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      simpa [p₀Chosen] using h1
    · have h3 : (1 : ℝ) < Real.log 3 := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]
        exact Real.exp_one_lt_three
      have hden : (6 : ℝ) < (13 / 2) * Real.log 3 := by nlinarith
      have h1 : (2 : ℝ) * 3 / ((13 / 2) * Real.log 3) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      simpa [p₀Chosen] using h1
  · have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h4
    have hlogN : 2 * Real.log 2 ≤ Real.log (N : ℝ) := by
      have h1 : Real.log 4 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hN4
      have h2 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      rwa [h2] at h1
    have hdiv : ((N : ℝ) - 1) / 2 ≤ ((N / 2 : ℕ) : ℝ) := by
      have h := Nat.div_add_mod N 2
      have hmod : ((N % 2 : ℕ) : ℝ) ≤ 1 := by
        have h2 : N % 2 < 2 := Nat.mod_lt _ (by norm_num)
        have h3 : (N % 2 : ℕ) ≤ 1 := by omega
        exact_mod_cast h3
      have hcast : ((N / 2 : ℕ) : ℝ) * 2 + ((N % 2 : ℕ) : ℝ) = (N : ℝ) := by
        have := congrArg (fun x : ℕ => (x : ℝ)) h
        push_cast at this
        linarith
      linarith
    have hkey : 2 * (N : ℝ) / p₀Chosen N ≤ ((N : ℝ) - 1) / 2 := by
      rw [p₀Chosen]
      rw [div_le_iff₀ (by nlinarith)]
      nlinarith
    linarith

/-- The last arithmetic step: specialize `siegel-char-est` to
`p₀ = (13/2) log N` and `L = ⌈2N/p₀⌉`, obtaining exactly `siegel-explicit`.
This statement uses `N ≥ |D|^(1/2)` through `log √|D| ≤ log N`. -/
theorem auxiliaryBound_le_mainBound {D : ℤ} (hD : IsFundamentalDiscriminant D)
    {N : ℕ} (hND : Real.sqrt (absD D) ≤ (N : ℝ)) :
    auxiliaryBound D N (LChosen N) (p₀Chosen N) ≤ mainBound D N := by
  have hN2 : 2 ≤ N := two_le_N D N hD hND
  have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hN1 : (1 : ℝ) < (N : ℝ) := by linarith
  set t := Real.log (N : ℝ) with ht
  have htpos : 0 < t := Real.log_pos hN1
  have htne : t ≠ 0 := ne_of_gt htpos
  have hexp : Real.exp t = (N : ℝ) := by
    rw [ht]; exact Real.exp_log hNpos
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h, Real.log_pow]; norm_num
  have hlog4N : Real.log (4 * (N : ℝ)) = Real.log 4 + t := by
    rw [Real.log_mul (by norm_num) hNne, ht]
  have hp0eq : p₀Chosen N = 13 * t / 2 := by
    rw [p₀Chosen, ← ht]; ring
  have hlogp0 : Real.log (p₀Chosen N) = Real.log 13 + Real.log t - Real.log 2 := by
    rw [hp0eq, Real.log_div (by positivity) (by norm_num),
      Real.log_mul (by norm_num) htne]
  have hlogsqrt : Real.log (Real.sqrt (absD D)) = Real.log (absD D) / 2 :=
    Real.log_sqrt (abs_nonneg (D : ℝ))
  have hlogD : Real.log (absD D) = 2 * Real.log (Real.sqrt (absD D)) := by
    rw [hlogsqrt]; ring
  have hL1 : (1 : ℝ) ≤ (LChosen N : ℝ) := by exact_mod_cast LChosen_pos hN2
  have hLposR : (0 : ℝ) < (LChosen N : ℝ) := by linarith
  have h2L : 2 * (LChosen N : ℝ) ≤ (N : ℝ) := by exact_mod_cast two_LChosen_le hN2
  -- (1) the two log terms add up to `1/2 log N + log 13 + log t`
  have h1 : 1 / 2 * Real.log (4 * (N : ℝ)) + Real.log (p₀Chosen N)
      = 1 / 2 * t + (Real.log 13 + Real.log t) := by
    rw [hlog4N, hlogp0, hlog4]; ring
  -- (2) `mfun` cancels
  have h2 : mfun (p₀Chosen N) = mfun (13 * t / 2) := by rw [hp0eq]
  -- (3) the `1/p₀` term is exactly `Bparam`
  have hB : (1 + 3 / (N : ℝ)) *
        (1 / 2 * Real.log (4 * (N : ℝ)) + 1 / 4 * Real.log (absD D)) /
          (p₀Chosen N) = Bparam (Real.sqrt (absD D)) t := by
    have hinner : (1 / 2 * Real.log (4 * (N : ℝ)) + 1 / 4 * Real.log (absD D)) /
          (p₀Chosen N)
        = 1 / 13 + (2 * Real.log (Real.sqrt (absD D)) + 4 * Real.log 2) /
            (26 * t) := by
      rw [hlog4N, hlog4, hp0eq, hlogD]
      field_simp
      ring
    rw [mul_div_assoc, hinner, Bparam, ← hexp]
  -- (4) the A-correction
  have hlog2NL : Real.log (2 * (N : ℝ) * (LChosen N : ℝ)) ≤ 2 * t := by
    have hpos : (0 : ℝ) < 2 * (N : ℝ) * (LChosen N : ℝ) := by positivity
    have hle : 2 * (N : ℝ) * (LChosen N : ℝ) ≤ (N : ℝ) * (N : ℝ) := by nlinarith
    calc Real.log (2 * (N : ℝ) * (LChosen N : ℝ))
        ≤ Real.log ((N : ℝ) * (N : ℝ)) := Real.log_le_log hpos hle
      _ = 2 * t := by rw [Real.log_mul hNne hNne, ← ht]; ring
  have hLt : (LChosen N : ℝ) * t ≤ 4 * (N : ℝ) / 13 + t := by
    have hup : (LChosen N : ℝ) ≤ 2 * (N : ℝ) / p₀Chosen N + 1 :=
      LChosen_upper hN2
    have step1 : (LChosen N : ℝ) * t ≤ (2 * (N : ℝ) / p₀Chosen N + 1) * t :=
      mul_le_mul_of_nonneg_right hup (le_of_lt htpos)
    have step2 : (2 * (N : ℝ) / p₀Chosen N + 1) * t = 4 * (N : ℝ) / 13 + t := by
      rw [hp0eq]; field_simp; ring
    linarith [step1, step2]
  have hlogN : Real.log (N : ℝ) = t := ht.symm
  have hS : 1 / 2 * Real.log (4 * (N : ℝ)) +
        1 / 2 * Real.log (2 * (N : ℝ) * (LChosen N : ℝ)) +
        (N : ℝ) * Real.log 4 + (LChosen N : ℝ) * Real.log (N : ℝ)
      ≤ (N : ℝ) * (Real.log 4 + 4 / 13) + (Real.log 4 + 5 * t) / 2 := by
    rw [hlog4N, hlogN]
    nlinarith [hlog2NL, hLt]
  have hbr : (1 / 2 * Real.log (4 * (N : ℝ)) +
        1 / 2 * Real.log (2 * (N : ℝ) * (LChosen N : ℝ)) +
        (N : ℝ) * Real.log 4 + (LChosen N : ℝ) * Real.log (N : ℝ)) / (N : ℝ)
      ≤ Real.log 4 + 4 / 13 + (Real.log 4 + 5 * t) / (2 * Real.exp t) := by
    have hgoal : Real.log 4 + 4 / 13 + (Real.log 4 + 5 * t) / (2 * Real.exp t)
        = Real.log 4 + 4 / 13 + (Real.log 4 + 5 * t) / (2 * (N : ℝ)) := by
      rw [hexp]
    have hkey : (Real.log 4 + 4 / 13 + (Real.log 4 + 5 * t) / (2 * (N : ℝ))) *
          (N : ℝ) = (N : ℝ) * (Real.log 4 + 4 / 13) + (Real.log 4 + 5 * t) / 2 := by
      field_simp
    rw [hgoal, div_le_iff₀ hNpos, hkey]
    exact hS
  have hcoef : (0 : ℝ) ≤ 3 * (1 + (p₀Chosen N + 1) / (N : ℝ)) ^ 2 := by positivity
  have hAcorr : 3 * (1 + (p₀Chosen N + 1) / (N : ℝ)) ^ 2 *
        (1 / 2 * Real.log (4 * (N : ℝ)) +
          1 / 2 * Real.log (2 * (N : ℝ) * (LChosen N : ℝ)) +
          (N : ℝ) * Real.log 4 + (LChosen N : ℝ) * Real.log (N : ℝ)) / (N : ℝ)
      ≤ Aparam t := by
    have hmul : 3 * (1 + (p₀Chosen N + 1) / (N : ℝ)) ^ 2 *
          ((1 / 2 * Real.log (4 * (N : ℝ)) +
            1 / 2 * Real.log (2 * (N : ℝ) * (LChosen N : ℝ)) +
            (N : ℝ) * Real.log 4 + (LChosen N : ℝ) * Real.log (N : ℝ)) / (N : ℝ))
        ≤ 3 * (1 + (p₀Chosen N + 1) / (N : ℝ)) ^ 2 *
          (Real.log 4 + 4 / 13 + (Real.log 4 + 5 * t) / (2 * Real.exp t)) :=
      mul_le_mul_of_nonneg_left hbr hcoef
    have hp0div : (p₀Chosen N + 1) / (N : ℝ) = (13 * t + 2) / (2 * Real.exp t) := by
      rw [hp0eq, ← hexp]
      field_simp
    have hcoefeq : 3 * (1 + (p₀Chosen N + 1) / (N : ℝ)) ^ 2
        = 3 * (1 + (13 * t + 2) / (2 * Real.exp t)) ^ 2 := by rw [hp0div]
    calc 3 * (1 + (p₀Chosen N + 1) / (N : ℝ)) ^ 2 *
          (1 / 2 * Real.log (4 * (N : ℝ)) +
            1 / 2 * Real.log (2 * (N : ℝ) * (LChosen N : ℝ)) +
            (N : ℝ) * Real.log 4 + (LChosen N : ℝ) * Real.log (N : ℝ)) / (N : ℝ)
        = 3 * (1 + (p₀Chosen N + 1) / (N : ℝ)) ^ 2 *
          ((1 / 2 * Real.log (4 * (N : ℝ)) +
            1 / 2 * Real.log (2 * (N : ℝ) * (LChosen N : ℝ)) +
            (N : ℝ) * Real.log 4 + (LChosen N : ℝ) * Real.log (N : ℝ)) / (N : ℝ)) := by
          ring
      _ ≤ _ := hmul
      _ = Aparam t := by rw [hcoefeq, Aparam]
  -- (5) unfold the right-hand side
  have hmain : mainBound D N = 1 / 2 * t + 1 / 4 * Real.log (absD D) +
      Real.log t + (Real.log 13 + Aparam t + Bparam (Real.sqrt (absD D)) t +
        mfun (13 * t / 2)) := by
    simp only [mainBound, explicitRemainder]
    rw [← ht]
  rw [hmain, auxiliaryBound]
  linarith [h1, h2, hB, hAcorr]


/-- The embedding of an element is no larger than its `sizeO`. -/
theorem norm_embC_le_sizeO (D : ℤ) (A : ℤ√D) : ‖embC D A‖ ≤ sizeO D A := by
  rw [embC]
  split_ifs with hD
  · have hs : 0 ≤ Real.sqrt (absD D) := Real.sqrt_nonneg _
    rw [Complex.norm_real, Real.norm_eq_abs, sizeO]
    calc |(A.re : ℝ) + (A.im : ℝ) * Real.sqrt (absD D)|
        ≤ |(A.re : ℝ)| + |(A.im : ℝ) * Real.sqrt (absD D)| := abs_add_le _ _
      _ = |(A.re : ℝ)| + |(A.im : ℝ)| * Real.sqrt (absD D) := by
          rw [abs_mul, abs_of_nonneg hs]
  · have hs : 0 ≤ Real.sqrt (absD D) := Real.sqrt_nonneg _
    rw [sizeO]
    refine le_trans (norm_add_le _ _) ?_
    simp [Complex.norm_intCast, abs_of_nonneg hs]

/-- The `sizeO` of the conjugate equals the `sizeO` of the element. -/
theorem sizeO_star (D : ℤ) (A : ℤ√D) : sizeO D (star A) = sizeO D A := by
  simp [sizeO, Zsqrtd.re_star, Zsqrtd.im_star]

/-- A `sizeO` bound on the evaluation points implies `SmallEvaluations`
for both embeddings. -/
theorem smallEvaluations_of_sizeO (D : ℤ) {N : ℕ} {Z : Fin N → ℤ√D}
    (h : ∀ i, sizeO D (Z i) ≤ evalBound D N) : SmallEvaluations D Z := by
  intro i
  have h1 : ‖embC D (star (Z i))‖ ≤ sizeO D (star (Z i)) := norm_embC_le_sizeO D _
  rw [sizeO_star] at h1
  exact ⟨le_trans (norm_embC_le_sizeO D (Z i)) (h i), le_trans h1 (h i)⟩

/-- **Theorem 5.2 (`siegel-explicit`)**, with the error term completely
explicit.  Here `s = √|D|` and `t = log N` are expanded in `explicitRemainder`. -/
theorem theorem_5_2 {D : ℤ} (hD : IsFundamentalDiscriminant D)
    {N : ℕ} (hND : Real.sqrt (absD D) ≤ (N : ℝ)) :
    inertSum D N ≤ mainBound D N := by
  have hN2 : 2 ≤ N := two_le_N D N hD hND
  have hN : 1 ≤ N := le_trans (by norm_num) hN2
  obtain ⟨S, hScard, hSsize⟩ := exists_small_set D N hD hN
  let e : Fin N ≃ ↥S := (S.equivFinOfCardEq hScard).symm
  let Z : Fin N → ℤ√D := fun i => (e i).1
  have hZ : Function.Injective Z := fun i j hij => e.injective (Subtype.ext hij)
  have hZb : SmallEvaluations D Z :=
    smallEvaluations_of_sizeO D (fun i => hSsize (Z i) (e i).2)
  exact le_trans
    (siegel_char_est hD hN (p₀Chosen_gt_two hN2) (LChosen_pos hN2)
      (LChosen_lower hN2) Z hZ hZb)
    (auxiliaryBound_le_mainBound hD hND)

/-! ### Companion asymptotic form (Theorem 5.1 in the TeX source) -/

/-- The explicit remainder is bounded independently of `D` and `N` on the
range of Theorem 5.2.  This is the input needed to recover the `O(1)` form. -/
theorem explicitRemainder_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : ℤ) (N : ℕ), IsFundamentalDiscriminant D →
      Real.sqrt (absD D) ≤ (N : ℝ) → explicitRemainder D N ≤ C := by
  refine ⟨Real.log 13 + (3 * (1 + 13 / 2) ^ 2 * (3 + 4 / 13 + (3 / 4 + 5 / 2)) + 10 / 13 + 3),
    ?_, ?_⟩
  · have h13 : (0 : ℝ) ≤ Real.log 13 := Real.log_nonneg (by norm_num)
    nlinarith
  intro D N hD hND
  have hN2 : 2 ≤ N := two_le_N D N hD hND
  have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1 : (1 : ℝ) < (N : ℝ) := by linarith
  set t := Real.log (N : ℝ) with htdef
  have hexp : Real.exp t = (N : ℝ) := by rw [htdef]; exact Real.exp_log hNpos
  have htpos : 0 < t := by rw [htdef]; exact Real.log_pos hN1
  have htlb : Real.log 2 ≤ t := by
    rw [htdef]; exact Real.log_le_log (by norm_num) hN2R
  have htub : t ≤ (N : ℝ) - 1 := by
    rw [htdef]; exact Real.log_le_sub_one_of_pos hNpos
  have hlog4ub : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  have hlog4nn : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  -- (1) `Aparam`
  have hA : Aparam t ≤ 3 * (1 + 13 / 2) ^ 2 * (3 + 4 / 13 + (3 / 4 + 5 / 2)) := by
    have harg_nn : (0 : ℝ) ≤ (13 * t + 2) / (2 * Real.exp t) := by
      apply div_nonneg _ (by positivity)
      linarith
    have harg : (13 * t + 2) / (2 * Real.exp t) ≤ 13 / 2 := by
      rw [hexp, div_le_iff₀ (by linarith)]
      nlinarith
    have hfac_nn : (0 : ℝ) ≤ Real.log 4 + 4 / 13 + (Real.log 4 + 5 * t) / (2 * Real.exp t) := by
      have : (0 : ℝ) ≤ (Real.log 4 + 5 * t) / (2 * Real.exp t) := by
        apply div_nonneg _ (by positivity)
        linarith
      linarith
    have hfac : Real.log 4 + 4 / 13 + (Real.log 4 + 5 * t) / (2 * Real.exp t)
        ≤ 3 + 4 / 13 + (3 / 4 + 5 / 2) := by
      have h2 : (Real.log 4 + 5 * t) / (2 * Real.exp t) ≤ 3 / 4 + 5 / 2 := by
        rw [hexp, div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    have hsq : (1 + (13 * t + 2) / (2 * Real.exp t)) ^ 2 ≤ (1 + 13 / 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    unfold Aparam
    calc 3 * (1 + (13 * t + 2) / (2 * Real.exp t)) ^ 2 *
          (Real.log 4 + 4 / 13 + (Real.log 4 + 5 * t) / (2 * Real.exp t))
        = 3 * ((1 + (13 * t + 2) / (2 * Real.exp t)) ^ 2 *
          (Real.log 4 + 4 / 13 + (Real.log 4 + 5 * t) / (2 * Real.exp t))) := by ring
      _ ≤ 3 * ((1 + 13 / 2) ^ 2 * (3 + 4 / 13 + (3 / 4 + 5 / 2))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul hsq hfac hfac_nn (by positivity)
      _ = 3 * (1 + 13 / 2) ^ 2 * (3 + 4 / 13 + (3 / 4 + 5 / 2)) := by ring
  -- (2) `Bparam`
  have hB : Bparam (Real.sqrt (absD D)) t ≤ 10 / 13 := by
    have hsq3 : Real.sqrt (absD D) ≤ (N : ℝ) := hND
    have hs1 : (1 : ℝ) ≤ Real.sqrt (absD D) := by
      have h3 : (3 : ℝ) ≤ absD D := three_le_absD hD
      have : (1 : ℝ) ≤ Real.sqrt 3 := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith [Real.sqrt_le_sqrt h3]
    have hsnn : (0 : ℝ) ≤ Real.log (Real.sqrt (absD D)) := Real.log_nonneg hs1
    have hlogs : Real.log (Real.sqrt (absD D)) ≤ t := by
      rw [htdef]; exact Real.log_le_log (by linarith) hsq3
    have hexpnn : (0 : ℝ) < Real.exp t := Real.exp_pos t
    have hfirst : 1 + 3 / Real.exp t ≤ 5 / 2 := by
      have h3 : 3 / Real.exp t ≤ 3 / 2 := by
        rw [hexp, div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    have hfirst_nn : (0 : ℝ) ≤ 1 + 3 / Real.exp t := by
      have : (0 : ℝ) ≤ 3 / Real.exp t := by positivity
      linarith
    have hsecond : 1 / 13 + (2 * Real.log (Real.sqrt (absD D)) + 4 * Real.log 2) / (26 * t)
        ≤ 1 / 13 + 3 / 13 := by
      have hd : (0 : ℝ) < 26 * t := by linarith
      have hfrac : (2 * Real.log (Real.sqrt (absD D)) + 4 * Real.log 2) / (26 * t) ≤ 3 / 13 := by
        rw [div_le_iff₀ hd]
        nlinarith
      linarith
    have hsecond_nn : (0 : ℝ) ≤
        1 / 13 + (2 * Real.log (Real.sqrt (absD D)) + 4 * Real.log 2) / (26 * t) := by
      have hlog2nn : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have : (0 : ℝ) ≤ (2 * Real.log (Real.sqrt (absD D)) + 4 * Real.log 2) / (26 * t) := by
        apply div_nonneg _ (by linarith)
        linarith
      linarith
    unfold Bparam
    calc (1 + 3 / Real.exp t) *
          (1 / 13 + (2 * Real.log (Real.sqrt (absD D)) + 4 * Real.log 2) / (26 * t))
        ≤ (5 / 2) * (1 / 13 + 3 / 13) :=
          mul_le_mul hfirst hsecond hsecond_nn (by norm_num)
      _ = 10 / 13 := by norm_num
  -- (3) `mfun`
  have hmf : mfun (13 * t / 2) ≤ 3 := by
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hx4 : (4 : ℝ) ≤ 13 * t / 2 := by nlinarith
    have hxpos : (0 : ℝ) < 13 * t / 2 := by linarith
    have hfloor : 1 ≤ ⌊13 * t / 2⌋₊ := Nat.le_floor (by push_cast; linarith)
    have hm := mertens_upper (N := ⌊13 * t / 2⌋₊) hfloor
    have hxfloor : ((⌊13 * t / 2⌋₊ : ℕ) : ℝ) ≤ 13 * t / 2 := Nat.floor_le (le_of_lt hxpos)
    have hstep : primeSum (fun p => Real.log p / p) ⌊13 * t / 2⌋₊ ≤ Real.log (4 * (13 * t / 2)) := by
      refine le_trans hm (Real.log_le_log (by positivity) ?_)
      nlinarith
    have hlog : Real.log (4 * (13 * t / 2)) - Real.log (13 * t / 2) = Real.log 4 := by
      rw [Real.log_mul (by norm_num) (ne_of_gt hxpos)]
      ring
    simp only [mfun]
    linarith
  -- (4) assemble
  have hexpR : explicitRemainder D N
      = Real.log 13 + Aparam t + Bparam (Real.sqrt (absD D)) t + mfun (13 * t / 2) := by
    simp only [explicitRemainder, ← htdef]
  rw [hexpR]
  linarith

/-- **Theorem 5.1 (`thm:landau`)**, retained only as a clearly labelled
companion to the requested Theorem 5.2. -/
theorem theorem_5_1 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : ℤ) (N : ℕ), IsFundamentalDiscriminant D →
      Real.sqrt (absD D) ≤ (N : ℝ) →
        inertSum D N ≤ 1 / 2 * Real.log (N : ℝ) + 1 / 4 * Real.log (absD D) +
          Real.log (Real.log (N : ℝ)) + C := by
  obtain ⟨C, hC0, hC⟩ := explicitRemainder_bounded
  refine ⟨C, hC0, fun D N hD hND => ?_⟩
  have h := theorem_5_2 hD hND
  have hr := hC D N hD hND
  simp only [mainBound] at h
  linarith

end Theorem5_2
end LandauSiegel
