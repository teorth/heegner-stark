/-
# Residue classes of the Kronecker symbol `(-d/p)`

The Kronecker symbol `kroneckerPrime (-d) p` (`p` prime) depends only on `d % p`
for odd `p`, and only on `d % 8` for `p = 2` (this is the repo's custom
convention at `2`, which agrees with the standard Kronecker symbol there).
-/
module

public import LandauSiegel.Sieve.SmallPrime

@[expose] public section

namespace LandauSiegel
namespace Sieve

open LandauSiegel.Theorem8_2

/-! ## The residue of `-d` modulo `n` -/

/-- `(d : ℤ)` and `-d` reduced modulo `n`: if `d ≡ r` then `-d ≡ -r`. -/
lemma neg_emod_eq_of_emod_eq {d r : ℕ} {n : ℤ} (h : (d : ℤ) % n = (r : ℤ)) :
    (-(d : ℤ)) % n = (-(r : ℤ)) % n := by
  have h1 : (d : ℤ) = n * ((d : ℤ) / n) + (r : ℤ) := by
    have := Int.emod_add_mul_ediv (d : ℤ) n
    rw [h] at this
    linarith
  rw [h1]
  have hring : (-(n * ((d : ℤ) / n) + (r : ℤ)) : ℤ) = (-(r : ℤ)) + n * (-((d : ℤ) / n)) := by
    ring
  rw [hring, Int.add_mul_emod_self_left]

/-- The residue of a natural number cast to `ℤ`. -/
lemma natCast_emod (d p : ℕ) : (d : ℤ) % (p : ℤ) = ((d % p : ℕ) : ℤ) :=
  (Int.natCast_mod d p).symm

/-- **Periodicity for odd primes**: `(-d/p)` depends only on `d % p`. -/
lemma kron_mod_odd {p : ℕ} (hpp : p.Prime) (hp2 : p ≠ 2) (d : ℕ) :
    kroneckerPrime (-(d : ℤ)) p = kroneckerPrime (-(((d % p : ℕ)) : ℤ)) p := by
  have : Fact p.Prime := ⟨hpp⟩
  rw [Theorem5_2.Frob.kroneckerPrime_eq_legendreSym hpp hp2,
    Theorem5_2.Frob.kroneckerPrime_eq_legendreSym hpp hp2,
    legendreSym.mod p (-(d : ℤ)), legendreSym.mod p (-(((d % p : ℕ)) : ℤ))]
  congr 1
  exact neg_emod_eq_of_emod_eq (natCast_emod d p)

/-- The explicit value of the custom Kronecker symbol at `2` for odd `d`. -/
lemma kron_two_eq (d : ℕ) (hodd : Odd d) :
    kroneckerPrime (-(d : ℤ)) 2
      = (if (-(d : ℤ)) % 8 = 1 ∨ (-(d : ℤ)) % 8 = 7 then (1 : ℤ) else -1) := by
  rw [kroneckerPrime, if_pos rfl, if_neg (not_even_neg_natCast' hodd)]

/-- **Periodicity at `p = 2`**: for odd `d`, `(-d/2)` depends only on `d % 8`
(with the repo's own convention at `2`). -/
lemma kron_mod_two (d : ℕ) (hodd : Odd d) :
    kroneckerPrime (-(d : ℤ)) 2 = kroneckerPrime (-(((d % 8 : ℕ)) : ℤ)) 2 := by
  have hodd8 : Odd (d % 8) := by
    rw [Nat.odd_iff]
    rw [Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 8)]
    exact Nat.odd_iff.mp hodd
  have h8 : (d : ℤ) % (8 : ℤ) = ((d % 8 : ℕ) : ℤ) := by
    simp [natCast_emod d 8]
  rw [kron_two_eq d hodd, kron_two_eq (d % 8) hodd8, neg_emod_eq_of_emod_eq h8]

end Sieve
end LandauSiegel
