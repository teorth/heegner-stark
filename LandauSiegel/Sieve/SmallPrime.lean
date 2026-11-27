/-
# Small primes are inert for a class-number-one discriminant `-d`, `d ≥ 164`

If `-d` is a negative fundamental discriminant of class number one with
`164 ≤ d`, then for every prime `p ≤ 37` the Kronecker symbol `(-d/p)` equals
`-1`, i.e. `p` is inert in `ℚ(√-d)`.

The proof is the paper's argument: `d` is prime (Gauss genus theory), so
`(-d/p) = ±1`; if `(-d/p) = 1` then the split prime `p` is the norm of a
first-quadrant lattice point, which forces `d < 4p ≤ 148 < 164`.
-/
module

public import LandauSiegel.Theorem8_2

@[expose] public section

namespace LandauSiegel
namespace Sieve

open LandauSiegel.Theorem8_2

/-- `-d` is odd when `d` is odd (local copy, the main file's version has the same
statement but we keep this file independent of `Theorem8_2`'s internals). -/
lemma not_even_neg_natCast' {d : ℕ} (hdodd : Odd d) : ¬ Even (-(d : ℤ)) := by
  rintro ⟨k, hk⟩
  obtain ⟨m, hm⟩ := hdodd
  have hm' : (d : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
  omega

/-- **Fundamental-discriminant facts for a prime `d > 2`**: `d ≡ 3 (mod 4)` and `d`
is squarefree.  This is the `50000`-free version of the main file's `fund_facts`. -/
lemma fund_facts_small {d : ℕ} (hdp : d.Prime) (_hd2 : 2 < d)
    (hD : IsFundamentalDiscriminant (-(d : ℤ))) : d % 4 = 3 ∧ Squarefree d := by
  obtain ⟨-, -, hcase⟩ := hD
  rcases hcase with ⟨hmod, hsq⟩ | ⟨m, hm, -, -⟩
  · have hmodZ : (d : ℤ) % 4 = 3 := by omega
    refine ⟨by omega, ?_⟩
    have h := (Int.squarefree_natAbs).mpr hsq
    simpa using h
  · exfalso
    have h4 : (4 : ℤ) ∣ (d : ℤ) := ⟨-m, by linarith⟩
    have h4n : (4 : ℕ) ∣ d := by exact_mod_cast h4
    obtain ⟨k, hk⟩ := h4n
    have h2n : (2 : ℕ) ∣ d := ⟨2 * k, by omega⟩
    have h2d : d = 2 := (hdp.dvd_iff_eq (by norm_num)).mp h2n
    omega

/-- **The small-prime inertness theorem.**  For `164 ≤ d`, `-d` a negative
fundamental discriminant of class number one and `p ≤ 37` prime, the Kronecker
symbol is `-1`. -/
theorem smallPrimeInert {d : ℕ} (hd164 : 164 ≤ d) (hc : HasClassNumberOne d)
    (hD : IsFundamentalDiscriminant (-(d : ℤ))) {p : ℕ} (hpp : p.Prime) (hp37 : p ≤ 37) :
    kroneckerPrime (-(d : ℤ)) p = -1 := by
  have hdp : d.Prime := by
    rcases genus_theory hD hc with h | h
    · exact h
    · omega
  have hpd : p ≠ d := by omega
  obtain h1 | h1 := kroneckerPrime_neg_prime_ne_zero (hdp.odd_of_ne_two (by omega)) hdp hpp hpd
  · -- split case: contradiction with the norm bound `d < 4 p`
    obtain ⟨hmod, hsq⟩ := fund_facts_small hdp (by omega) hD
    obtain ⟨a, b, -, -, -, hlt⟩ :=
      LandauSiegel.Theorem8_2.SplitPrime.split_prime_first_quadrant_point_unconditional (by omega) hmod hsq hc hpp h1
    have hp37' : (p : ℝ) ≤ 37 := by exact_mod_cast hp37
    have hd164' : (164 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd164
    push_cast at hlt
    linarith
  · exact h1

end Sieve
end LandauSiegel
