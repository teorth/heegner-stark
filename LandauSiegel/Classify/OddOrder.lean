module

public import LandauSiegel.Classify.QField
public import LandauSiegel.Theorem8_2.OrderIso

@[expose] public section

/-!
# `ω = (1+√-d)/2` and the discriminant of `ℚ(√-d)`, for `d ≡ 3 (mod 4)` squarefree

For `d` squarefree with `d % 4 = 3`, `K = QF d = ℚ[x]/(x²+d)` and `θ = √-d`, the element
`ω = (1+θ)/2` lies in `𝓞 K` (`exists_omega_QF`, from
`LandauSiegel.Theorem8_2.SplitPrime.exists_omega_ring`), and `NumberField.discr K = -d`
(`discr_odd`). The discriminant is the standard computation `𝓞 K = ℤ[ω]`, taken from Tau Ceti
(`NumberField.discr_eq_of_squarefree_of_mod_four_eq_one`) via
`QuadraticSqrt.discr_eq_neg_of_mod_four_eq_three`.
-/

namespace QuadWitness

open Polynomial Module
open scoped NumberField

variable {d : ℕ} [hfac : Fact (Irreducible (qpoly d))]

/-- The element `ω = (1+θ)/2` of `𝓞 (QF d)`. -/
theorem exists_omega_QF (hd : 0 < d) (hmod : d % 4 = 3) :
    ∃ ω : 𝓞 (QF d), (algebraMap (𝓞 (QF d)) (QF d)) ω = (1 + theta d) / 2 ∧
      ω * ω = ω - algebraMap ℤ (𝓞 (QF d))
        (LandauSiegel.Theorem8_2.SplitPrime.mI d) :=
  LandauSiegel.Theorem8_2.SplitPrime.exists_omega_ring (K := QF d) hmod hd (theta_alg hd)

/-- **The discriminant**: for `d ≡ 3 (mod 4)` squarefree, `discr ℚ(√-d) = -d`. -/
theorem discr_odd (hd : 0 < d) (hmod : d % 4 = 3) (hsq : Squarefree (d : ℤ)) :
    NumberField.discr (QF d) = -(d : ℤ) :=
  QuadraticSqrt.discr_eq_neg_of_mod_four_eq_three finrank_QF hd hsq hmod (theta_alg hd)

end QuadWitness
