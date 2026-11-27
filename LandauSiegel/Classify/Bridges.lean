module

public import LandauSiegel.Classify.EvenOrder
public import LandauSiegel.Classify.OddOrder
public import LandauSiegel.Theorem8_2.Basic

@[expose] public section

set_option maxHeartbeats 2000000

/-!
# Assembly bridges for the remaining witnesses

`classNumber K = 1` is equivalent to `𝓞 K` being a principal ideal ring, so any
independent proof of principality for the concrete field `QF d = ℚ[x]/(x²+d)`
yields `HasClassNumberOne d` with no further work.

* `hasClassNumberOne_of_pir_even` : PIR of `𝓞 (QF M)` gives `HasClassNumberOne (4*M)`
  (fundamental discriminants `-4M`, `M` squarefree, `M ≡ 1,2 (mod 4)`).
* `hasClassNumberOne_of_pir_odd` : PIR of `𝓞 (QF d)` gives `HasClassNumberOne d`
  (`d ≡ 3 (mod 4)` squarefree).
* `pir_QF_of_pir_R` : principality of the existing model
  `LandauSiegel.Theorem8_2.SplitPrime.R d = ℤ[(1+√-d)/2] ⊂ ℂ` transfers to `𝓞 (QF d)`
  along `SplitPrime.orderEquiv`.
-/

namespace QuadWitness

open Polynomial Module
open scoped NumberField

variable {M : ℕ} [hfac : Fact (Irreducible (qpoly M))]

/-- Principality of `𝓞 (QF M)` gives class number one for `-4M`. -/
theorem hasClassNumberOne_of_pir_even (hM : 0 < M) (hsq : Squarefree (M : ℤ))
    (hmod : (M : ℤ) % 4 = 1 ∨ (M : ℤ) % 4 = 2)
    (h : IsPrincipalIdealRing (𝓞 (QF M))) :
    LandauSiegel.Theorem8_2.HasClassNumberOne (4 * M) := by
  have hdisc : NumberField.discr (QF M) = -((4 * M : ℕ) : ℤ) := by
    rw [discr_even hM hsq hmod]
    push_cast
    ring
  refine ⟨QF M, inferInstance, inferInstance, finrank_QF, hdisc, ?_⟩
  exact NumberField.classNumber_eq_one_iff.mpr h

variable {d : ℕ} [hfacd : Fact (Irreducible (qpoly d))]

/-- Principality of `𝓞 (QF d)` gives class number one for `d ≡ 3 (mod 4)`. -/
theorem hasClassNumberOne_of_pir_odd (hd : 0 < d) (hmod : d % 4 = 3)
    (hsq : Squarefree (d : ℤ)) (h : IsPrincipalIdealRing (𝓞 (QF d))) :
    LandauSiegel.Theorem8_2.HasClassNumberOne d := by
  refine ⟨QF d, inferInstance, inferInstance, finrank_QF, discr_odd hd hmod hsq, ?_⟩
  exact NumberField.classNumber_eq_one_iff.mpr h

/-- Principality of the `ℂ`-model order `ℤ[(1+√-d)/2]` transfers to `𝓞 (QF d)`. -/
theorem pir_QF_of_pir_R (hd : 0 < d) (hmod : d % 4 = 3) (hsq : Squarefree (d : ℤ))
    (h : IsPrincipalIdealRing (LandauSiegel.Theorem8_2.SplitPrime.R d)) :
    IsPrincipalIdealRing (𝓞 (QF d)) := by
  obtain ⟨ω, hω, hωsq⟩ := exists_omega_QF (d := d) hd hmod
  refine LandauSiegel.Theorem8_2.SplitPrime.isPrincipalIdealRing_of_ringEquiv
    (LandauSiegel.Theorem8_2.SplitPrime.orderEquiv (K := QF d) hmod hd hsq finrank_QF
      (theta_alg hd) hω hωsq).symm h

/-- Class number one from principality of the `ℂ`-model order. -/
theorem hasClassNumberOne_of_pir_R (hd : 0 < d) (hmod : d % 4 = 3)
    (hsq : Squarefree (d : ℤ))
    (h : IsPrincipalIdealRing (LandauSiegel.Theorem8_2.SplitPrime.R d)) :
    LandauSiegel.Theorem8_2.HasClassNumberOne d :=
  hasClassNumberOne_of_pir_odd hd hmod hsq (pir_QF_of_pir_R hd hmod hsq h)

end QuadWitness
