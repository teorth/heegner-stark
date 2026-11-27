/-
# The six residue classes modulo `840`

If `d` is odd and `(-d/p) = -1` for `p = 2, 3, 5, 7`, then `d` lies in one of the
six classes `43, 67, 163, 403, 547, 667` modulo `840`.  (The source paper prints
`163, 283, 403, 523, 643, 763`, which is *not* the set cut out by the condition at
`p = 7`: e.g. `d = 283` is split at `7`.  The set below is the correct one; it
contains the class-number-one values `43, 67, 163`.)

The `mod 840` computation itself is a finite `decide` over the `840` residues.
-/
module

public import LandauSiegel.Sieve.Tables

@[expose] public section

set_option maxRecDepth 100000

namespace LandauSiegel
namespace Sieve

open LandauSiegel.Theorem8_2

/-- The six residue classes modulo `840`. -/
def Classes840 : Finset ℕ := {43, 67, 163, 403, 547, 667}

/-- Finite CRT check: the residues modulo `8, 3, 5, 7` together with `r % 4 = 3`
cut out exactly the six classes of `Classes840`. -/
lemma crt_840_all :
    ∀ r ∈ Finset.range 840,
      r % 8 ∈ ({3, 5} : Finset ℕ) → r % 4 = 3 → r % 3 ∈ ({1} : Finset ℕ) →
      r % 5 ∈ ({2, 3} : Finset ℕ) → r % 7 ∈ ({1, 2, 4} : Finset ℕ) →
      r ∈ Classes840 := by
  decide

/-- **The residue classes modulo `840`**: a `d` that is inert at `2, 3, 5, 7`
satisfies `d % 840 ∈ {43, 67, 163, 403, 547, 667}`. -/
theorem residue840 {d : ℕ} (hodd : Odd d) (h4 : d % 4 = 3)
    (h2 : kroneckerPrime (-(d : ℤ)) 2 = -1) (h3 : kroneckerPrime (-(d : ℤ)) 3 = -1)
    (h5 : kroneckerPrime (-(d : ℤ)) 5 = -1) (h7 : kroneckerPrime (-(d : ℤ)) 7 = -1) :
    d % 840 ∈ Classes840 := by
  have h8 := mem_ns_2' hodd h2
  have h3' := mem_ns_3' h3
  have h5' := mem_ns_5' h5
  have h7' := mem_ns_7' h7
  refine crt_840_all (d % 840) (Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
    ?_ ?_ ?_ ?_ ?_
  · rwa [Nat.mod_mod_of_dvd _ (by norm_num : 8 ∣ 840)]
  · rwa [Nat.mod_mod_of_dvd _ (by norm_num : 4 ∣ 840)]
  · rwa [Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 840)]
  · rwa [Nat.mod_mod_of_dvd _ (by norm_num : 5 ∣ 840)]
  · rwa [Nat.mod_mod_of_dvd _ (by norm_num : 7 ∣ 840)]

end Sieve
end LandauSiegel
