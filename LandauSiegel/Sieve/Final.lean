/-
# The tenth discriminant: `d ≤ 163`

`-d` a negative fundamental discriminant of class number one implies `d ≤ 163`
(equivalently `d < 164`), by the finite sieve of Blomer--Green--Pascadi--Pratt--
Silberman--Tao, Section "No tenth discriminant".

Pipeline:

* `Theorem8_2.tenth` gives `d < 50000` (already proved in the repo);
* Gauss genus theory gives `d` prime (`d > 8`), and the fundamental-discriminant
  axioms give `d % 4 = 3` and `Squarefree d`;
* for every prime `p ≤ 37` the split-prime norm bound of Proposition 8.5 forces
  `(-d/p) = -1` (`Sieve.smallPrimeInert`);
* the residues at `p = 2, 3, 5, 7` force `d % 840 ∈ {43, 67, 163, 403, 547, 667}`
  (`Sieve.residue840`);
* writing `d = 840 * q + (d % 840)` with `q < 60`, the residues at
  `p ∈ {11,13,17,19,23,29,31,37}` rule out every one of the `6 × 60` grid points
  with `d ≥ 164` (`Sieve.sieve_core`, a `decide` over 360 grid points).

Note: every candidate is killed by one of `11,…,37`, so the primality of `d` is
used only through the inertness theorem.
-/
module

public import LandauSiegel.Sieve.CRT

@[expose] public section

set_option maxRecDepth 100000

namespace LandauSiegel
namespace Sieve

open LandauSiegel.Theorem8_2

/-! ## The inert residue sets for `11 ≤ p ≤ 37` -/

/-- Residues `r mod 11` with `(-r/11) = -1`. -/
def NS11 : Finset ℕ := {1, 3, 4, 5, 9}
/-- Residues `r mod 13` with `(-r/13) = -1`. -/
def NS13 : Finset ℕ := {2, 5, 6, 7, 8, 11}
/-- Residues `r mod 17` with `(-r/17) = -1`. -/
def NS17 : Finset ℕ := {3, 5, 6, 7, 10, 11, 12, 14}
/-- Residues `r mod 19` with `(-r/19) = -1`. -/
def NS19 : Finset ℕ := {1, 4, 5, 6, 7, 9, 11, 16, 17}
/-- Residues `r mod 23` with `(-r/23) = -1`. -/
def NS23 : Finset ℕ := {1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18}
/-- Residues `r mod 29` with `(-r/29) = -1`. -/
def NS29 : Finset ℕ := {2, 3, 8, 10, 11, 12, 14, 15, 17, 18, 19, 21, 26, 27}
/-- Residues `r mod 31` with `(-r/31) = -1`. -/
def NS31 : Finset ℕ := {1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28}
/-- Residues `r mod 37` with `(-r/37) = -1`. -/
def NS37 : Finset ℕ := {2, 5, 6, 8, 13, 14, 15, 17, 18, 19, 20, 22, 23, 24, 29, 31, 32, 35}

/-! ## The finite sieve -/

/-- **The `6 × 60` grid.**  For `r` in one of the six classes modulo `840` and
`q < 60` with `840 q + r ≥ 164`, the number `840 q + r` cannot be inert at all
primes `11 ≤ p ≤ 37`.  This is a finite check over `360` grid points. -/
lemma sieve_core :
    ∀ r ∈ Classes840, ∀ q ∈ Finset.range 60, 164 ≤ 840 * q + r →
      ¬ ((840 * q + r) % 11 ∈ NS11 ∧ (840 * q + r) % 13 ∈ NS13 ∧
         (840 * q + r) % 17 ∈ NS17 ∧ (840 * q + r) % 19 ∈ NS19 ∧
         (840 * q + r) % 23 ∈ NS23 ∧ (840 * q + r) % 29 ∈ NS29 ∧
         (840 * q + r) % 31 ∈ NS31 ∧ (840 * q + r) % 37 ∈ NS37) := by
  decide

/-- **Theorem 8.2, sharpened**: a negative fundamental discriminant of class
number one has `d ≤ 163`. -/
theorem tenth_le_163 (d : ℕ) (hc : HasClassNumberOne d)
    (hD : IsFundamentalDiscriminant (-(d : ℤ))) : d ≤ 163 := by
  by_contra hcon
  have hd164 : 164 ≤ d := by omega
  have hdp : d.Prime := by
    rcases genus_theory hD hc with h | h
    · exact h
    · omega
  have hodd : Odd d := hdp.odd_of_ne_two (by omega)
  obtain ⟨h4, -⟩ := fund_facts_small hdp (by omega) hD
  have hlt : d < 50000 := Theorem8_2.tenth d hc hD
  have inert : ∀ p : ℕ, p.Prime → p ≤ 37 → kroneckerPrime (-(d : ℤ)) p = -1 :=
    fun p hp hp37 => smallPrimeInert hd164 hc hD hp hp37
  have h840 : d % 840 ∈ Classes840 :=
    residue840 hodd h4 (inert 2 (by norm_num) (by norm_num))
      (inert 3 (by norm_num) (by norm_num)) (inert 5 (by norm_num) (by norm_num))
      (inert 7 (by norm_num) (by norm_num))
  have hdecomp : d = 840 * (d / 840) + d % 840 := (Nat.div_add_mod d 840).symm
  have hq : d / 840 ∈ Finset.range 60 := Finset.mem_range.mpr (by omega)
  have hcore := sieve_core (d % 840) h840 (d / 840) hq (by omega)
  refine hcore ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := mem_ns_11' (inert 11 (by norm_num) (by norm_num))
    rwa [hdecomp] at h
  · have h := mem_ns_13' (inert 13 (by norm_num) (by norm_num))
    rwa [hdecomp] at h
  · have h := mem_ns_17' (inert 17 (by norm_num) (by norm_num))
    rwa [hdecomp] at h
  · have h := mem_ns_19' (inert 19 (by norm_num) (by norm_num))
    rwa [hdecomp] at h
  · have h := mem_ns_23' (inert 23 (by norm_num) (by norm_num))
    rwa [hdecomp] at h
  · have h := mem_ns_29' (inert 29 (by norm_num) (by norm_num))
    rwa [hdecomp] at h
  · have h := mem_ns_31' (inert 31 (by norm_num) (by norm_num))
    rwa [hdecomp] at h
  · have h := mem_ns_37' (inert 37 (by norm_num) (by norm_num))
    rwa [hdecomp] at h

/-- The strict form: `d < 164`. -/
theorem tenth_lt_164 (d : ℕ) (hc : HasClassNumberOne d)
    (hD : IsFundamentalDiscriminant (-(d : ℤ))) : d < 164 := by
  have := tenth_le_163 d hc hD
  omega

end Sieve
end LandauSiegel

