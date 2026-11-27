module

public import Mathlib
public import LandauSiegel.Theorem5_2

@[expose] public section

namespace LandauSiegel.Theorem8_2

/-- `ℚ(√-d)` has class number one, phrased via Mathlib's ideal class group: there
is a number field of degree two and discriminant `-d` whose class group is
trivial.  For `-d` a fundamental discriminant such a field is unique (it is
`ℚ(√-d)`), so this is exactly `h(-d) = 1`. -/
def HasClassNumberOne (d : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K),
    Module.finrank ℚ K = 2 ∧ NumberField.discr K = -(d : ℤ) ∧
      NumberField.classNumber K = 1

/-- The split-prime partial sum `∑_{p ≤ N, (D/p) = 1} log p / p`. -/
noncomputable def splitSum (D : ℤ) (N : ℕ) : ℝ :=
  primeSum (fun p => if kroneckerPrime D p = 1 then Real.log p / p else 0) N

end LandauSiegel.Theorem8_2
