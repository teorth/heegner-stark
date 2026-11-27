/-
# Bridge to the split-prime representation

`Theorem8_2.OrderIso` proves `SplitRep d` from class number one, in the coordinates
`quad d a b = a² + ab + ((d+1)/4)b²` of the order `ℤ[ω]`.  This file transports it to
the real coordinates `pt d u v = u + v(1+√-d)/2` used by the geometric development.
-/
module

public import LandauSiegel.Theorem8_2.OrderIso
public import LandauSiegel.Prop85.LatticeSums

@[expose] public section

open scoped BigOperators

namespace LandauSiegel.Prop85

noncomputable section

/-- `SplitRep` (m8) restated for this development's `pt`: every split prime is the
squared modulus of a lattice point with positive imaginary part. -/
theorem splitRep_pt {d : ℕ} (hd : 163 ≤ d) (hmod : d % 4 = 3) (hsq : Squarefree d)
    (hc : LandauSiegel.Theorem8_2.HasClassNumberOne d) {p : ℕ} (hp : p.Prime)
    (hk : LandauSiegel.kroneckerPrime (-(d:ℤ)) p = 1) :
    ∃ u v : ℤ, v ≠ 0 ∧ (pt d u v).1 ^ 2 + (pt d u v).2 ^ 2 = (p : ℝ) := by
  obtain ⟨a, b, hb, hs, hquad⟩ :=
    (LandauSiegel.Theorem8_2.SplitPrime.splitRep_of_hasClassNumberOne hd hmod hsq hc) p hp hk
  refine ⟨a, b, by omega, ?_⟩
  rw [pt_sq]
  -- relate `mZ` to `((d:ℝ)+1)/4`
  have hm4 : (4:ℤ) * LandauSiegel.Theorem8_2.SplitPrime.mZ d = (d:ℤ) + 1 :=
    LandauSiegel.Theorem8_2.SplitPrime.mZ_spec hmod
  have hm : (((d:ℝ) + 1) / 4) = (LandauSiegel.Theorem8_2.SplitPrime.mZ d : ℝ) := by
    have h5 : ((4:ℝ) * (LandauSiegel.Theorem8_2.SplitPrime.mZ d : ℝ)) = ((d:ℝ) + 1) := by
      exact_mod_cast hm4
    linarith
  have hq : ((LandauSiegel.Theorem8_2.SplitPrime.quad d a b : ℤ) : ℝ) = (p:ℝ) := by
    rw [hquad]; push_cast; ring
  rw [hm]
  simp only [LandauSiegel.Theorem8_2.SplitPrime.quad] at hq
  push_cast at hq
  linarith [hq]

end

end LandauSiegel.Prop85
