module

public import LandauSiegel.Classify.MainEven
public import LandauSiegel.Classify.MainOdds
public import LandauSiegel.Classify.Bridges

@[expose] public section

set_option maxHeartbeats 2000000

/-!
# Class number one for `d = 3, 4, 7, 8`: the complete witness set

Four of the nine negative fundamental discriminants of class number one, with an
actual number field for each one: `HasClassNumberOne d` is *proved*, not
assumed.

| `d` | field `K`                | `discr K` | `classNumber K` |
|-----|--------------------------|-----------|-----------------|
| 3   | `QF 3 = ℚ[x]/(x²+3)`     | `-3`      | `1`             |
| 4   | `QF 1 = ℚ[x]/(x²+1)`     | `-4`      | `1`             |
| 7   | `QF 7 = ℚ[x]/(x²+7)`     | `-7`      | `1`             |
| 8   | `QF 2 = ℚ[x]/(x²+2)`     | `-8`      | `1`             |

All four use the same two ingredients:

* `discr_odd` / `discr_even`: `𝓞 K = ℤ[ω]` (`ω = (1+√-d)/2`) or `ℤ[√-M]`, and the
  trace matrix of that `ℤ`-basis gives `NumberField.discr K` with no index
  computation;
* `classNumber_eq_one`: for a degree-two field with `discr < 0` and `|discr| < 9`
  Minkowski's bound `2√|discr|/π < π` forces every ideal class to contain an ideal
  of norm `1`, so `𝓞 K` is a principal ideal ring.

No `sorry`, no custom axiom, no `native_decide`: the only axioms are
`propext`, `Classical.choice`, `Quot.sound`.
-/

namespace QuadWitness

open Polynomial Module
open scoped NumberField

/-- The four witnesses together. -/
theorem witnesses :
    LandauSiegel.Theorem8_2.HasClassNumberOne 3 ∧
      LandauSiegel.Theorem8_2.HasClassNumberOne 4 ∧
      LandauSiegel.Theorem8_2.HasClassNumberOne 7 ∧
      LandauSiegel.Theorem8_2.HasClassNumberOne 8 :=
  ⟨hasClassNumberOne_three, hasClassNumberOne_four,
    hasClassNumberOne_seven, hasClassNumberOne_eight⟩

end QuadWitness

