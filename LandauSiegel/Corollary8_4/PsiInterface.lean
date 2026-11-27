/-
# Corollary 8.4: the only remaining numerical input

The prime-power tail is proved in `Tail.lean`.  The following export supplies exactly the
remaining Chebyshev bound `{x y : ℝ} (hx : 50 ≤ x) (hxy : x ≤ y)`.
-/
module

public import LandauSiegel.Corollary8_4.Closure
public import LandauSiegel.Corollary8_4.Tail

@[expose] public section

open scoped BigOperators
open Finset

namespace LandauSiegel

/-- Corollary 8.4, now conditional solely on the exact Chebyshev `ψ` bound. -/
theorem mfun_sub_le_two_of_psi_bound
    (Hpsi : ∀ X : ℕ, 50 ≤ X → Chebyshev.psi (X : ℝ) ≤ Real.log 4 * X)
    (x y : ℝ) (hx : 50 ≤ x) (hxy : x ≤ y) : mfun x - mfun y ≤ 2 :=
  mfun_sub_le_two_of Hpsi tail_bound x y hx hxy


end LandauSiegel
