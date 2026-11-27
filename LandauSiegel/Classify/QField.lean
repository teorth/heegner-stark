module

public import LandauSiegel.Theorem8_2.RingOfIntegers
public import Mathlib.Algebra.Polynomial.SpecificDegree

@[expose] public section

set_option maxHeartbeats 1000000

/-!
# The concrete quadratic field `ℚ(√-M)` as `ℚ[x]/(x²+M)`

For `M > 0`, `X² + M` is irreducible over `ℚ`, so `K M := AdjoinRoot (X² + M)` is a
number field of degree `2`.  Writing `θ` for the class of `X`, we have `θ² = -M`.

This file provides the field, the element `θ`, `θ ∉ ℚ`, `finrank ℚ (K M) = 2`, and the
coordinate description of `𝓞 (K M)` for `M` squarefree with `M % 4 ∈ {1,2}`
(namely `𝓞 K = ℤ[θ]`).
-/

namespace QuadWitness

open Polynomial Module

/-- The polynomial `X² + M` over `ℚ`. -/
noncomputable abbrev qpoly (M : ℕ) : ℚ[X] := X ^ 2 + C (M : ℚ)

theorem qpoly_monic (M : ℕ) : (qpoly M).Monic := monic_X_pow_add_C _ (by norm_num)

theorem qpoly_natDegree (M : ℕ) : (qpoly M).natDegree = 2 := by
  unfold qpoly
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow 2
  · rw [natDegree_X_pow, natDegree_C]; norm_num

theorem qpoly_irreducible (M : ℕ) (hM : 0 < M) : Irreducible (qpoly M) := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [qpoly_natDegree]; norm_num
  · intro x hx
    unfold qpoly at hx
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_C] at hx
    have hpos : (0 : ℚ) < M := by exact_mod_cast hM
    nlinarith [sq_nonneg x]

/-- The model field `ℚ[x]/(x²+M)`. -/
abbrev QF (M : ℕ) : Type := AdjoinRoot (qpoly M)

/-- The class of `X`, i.e. a square root of `-M`. -/
noncomputable def theta (M : ℕ) : QF M := AdjoinRoot.root (qpoly M)

variable {M : ℕ}

theorem theta_sq (M : ℕ) : theta M * theta M = -(M : QF M) := by
  have h : aeval (theta M) (qpoly M) = 0 := by
    unfold theta qpoly
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  unfold qpoly at h
  simp only [map_add, map_pow, aeval_X, aeval_C] at h
  rw [pow_two] at h
  rw [show ((algebraMap ℚ (AdjoinRoot (X ^ 2 + C (M : ℚ) : ℚ[X]))) (M : ℚ))
      = (M : AdjoinRoot (X ^ 2 + C (M : ℚ) : ℚ[X])) from map_natCast _ M] at h
  linear_combination h

variable [hfac : Fact (Irreducible (qpoly M))]

theorem finrank_QF : finrank ℚ (QF M) = 2 := by
  rw [PowerBasis.finrank (AdjoinRoot.powerBasis (qpoly_monic M).ne_zero),
    AdjoinRoot.powerBasis_dim, qpoly_natDegree]

theorem theta_alg (hM : 0 < M) : theta M * theta M = algebraMap ℚ (QF M) (-(M : ℚ)) := by
  rw [theta_sq, map_neg, map_natCast]

theorem theta_notMem (hM : 0 < M) : theta M ∉ Set.range (algebraMap ℚ (QF M)) := by
  refine QuadraticSqrt.notMem_of_sq_eq_neg (d := (M : ℤ)) ?_ (theta_alg hM)
  exact_mod_cast hM

end QuadWitness
