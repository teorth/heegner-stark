module

public import LandauSiegel.Classify.Witnesses

@[expose] public section

set_option maxHeartbeats 2000000

/-!
# Final interface: the four witnesses as a `Finset` membership statement
-/

namespace QuadWitness

open Polynomial Module
open scoped NumberField

/-- Every element of `{3,4,7,8}` has class number one (`HasClassNumberOne`). -/
theorem hasClassNumberOne_of_mem_small (d : ℕ) (hd : d ∈ ({3, 4, 7, 8} : Finset ℕ)) :
    LandauSiegel.Theorem8_2.HasClassNumberOne d := by
  fin_cases hd
  · exact hasClassNumberOne_three
  · exact hasClassNumberOne_four
  · exact hasClassNumberOne_seven
  · exact hasClassNumberOne_eight

end QuadWitness

