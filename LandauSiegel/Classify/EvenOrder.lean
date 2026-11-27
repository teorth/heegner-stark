module

public import LandauSiegel.Classify.QField

@[expose] public section

/-!
# The discriminant of `ℚ(√-M)` for `M ≡ 1, 2 (mod 4)` squarefree

For `M` squarefree with `M ≡ 1, 2 (mod 4)`, the ring of integers of `QF M = ℚ[x]/(x²+M)` is
`ℤ[θ]` with `θ = √-M`, so `NumberField.discr (QF M) = -4M`. This standard computation is taken
from Tau Ceti (`NumberField.discr_eq_four_mul_of_mod_four_ne_one`) via
`QuadraticSqrt.discr_eq_neg_four_mul`.
-/

namespace QuadWitness

open Polynomial Module
open scoped NumberField

variable {M : ℕ} [hfac : Fact (Irreducible (qpoly M))]

/-- **The discriminant**: for `M` squarefree with `M ≡ 1, 2 (mod 4)`,
`discr ℚ(√-M) = -4M`. -/
theorem discr_even (hM : 0 < M) (hsq : Squarefree (M : ℤ))
    (hmod : (M : ℤ) % 4 = 1 ∨ (M : ℤ) % 4 = 2) :
    NumberField.discr (QF M) = -(4 * (M : ℤ)) :=
  QuadraticSqrt.discr_eq_neg_four_mul finrank_QF hM hsq hmod (theta_alg hM)

end QuadWitness
