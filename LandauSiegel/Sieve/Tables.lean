/-
# Inert residue tables for the primes `p <= 37`

For each prime `p <= 37` and each residue `d % p` (or `d % 8` when `p = 2`, the
repo's custom convention at `2`), the value of `kroneckerPrime (-d) p` is
computed by reducing `-d` modulo `p`.  Hence `(-d/p) = -1` forces `d % p` into
the explicit set below.

Everything is checked with `decide` on concrete residues plus `norm_num` on the
Kronecker symbol of a numeral (no `native_decide`).  `SieveFinal` gives the same
literals the names `NS11, ..., NS37`.
-/
module

public import LandauSiegel.Sieve.Residues

@[expose] public section

namespace LandauSiegel
namespace Sieve

open LandauSiegel.Theorem8_2

/-! ## Tables -/

/-- For the odd prime `3`, `(-d/3) = -1` forces `d % 3` into `{1}`. -/
lemma mem_ns_3 (r : ℕ) (hr : r < 3)
    (h : kroneckerPrime (-((r : ℤ))) 3 = -1) : r ∈ ({1} : Finset ℕ) := by
  interval_cases r <;> first | decide | (norm_num [kroneckerPrime] at h)

lemma mem_ns_3' {d : ℕ} (h : kroneckerPrime (-(d : ℤ)) 3 = -1) :
    d % 3 ∈ ({1} : Finset ℕ) := by
  rw [kron_mod_odd (by norm_num : Nat.Prime 3) (by norm_num : (3 : ℕ) ≠ 2)] at h
  exact mem_ns_3 (d % 3) (Nat.mod_lt _ (by norm_num)) h

/-- For the odd prime `5`, `(-d/5) = -1` forces `d % 5` into `{2, 3}`. -/
lemma mem_ns_5 (r : ℕ) (hr : r < 5)
    (h : kroneckerPrime (-((r : ℤ))) 5 = -1) : r ∈ ({2, 3} : Finset ℕ) := by
  interval_cases r <;> first | decide | (norm_num [kroneckerPrime] at h)

lemma mem_ns_5' {d : ℕ} (h : kroneckerPrime (-(d : ℤ)) 5 = -1) :
    d % 5 ∈ ({2, 3} : Finset ℕ) := by
  rw [kron_mod_odd (by norm_num : Nat.Prime 5) (by norm_num : (5 : ℕ) ≠ 2)] at h
  exact mem_ns_5 (d % 5) (Nat.mod_lt _ (by norm_num)) h

/-- For the odd prime `7`, `(-d/7) = -1` forces `d % 7` into `{1, 2, 4}`. -/
lemma mem_ns_7 (r : ℕ) (hr : r < 7)
    (h : kroneckerPrime (-((r : ℤ))) 7 = -1) : r ∈ ({1, 2, 4} : Finset ℕ) := by
  interval_cases r <;> first | decide | (norm_num [kroneckerPrime] at h)

lemma mem_ns_7' {d : ℕ} (h : kroneckerPrime (-(d : ℤ)) 7 = -1) :
    d % 7 ∈ ({1, 2, 4} : Finset ℕ) := by
  rw [kron_mod_odd (by norm_num : Nat.Prime 7) (by norm_num : (7 : ℕ) ≠ 2)] at h
  exact mem_ns_7 (d % 7) (Nat.mod_lt _ (by norm_num)) h

/-- For the odd prime `11`, `(-d/11) = -1` forces `d % 11` into `{1, 3, 4, 5, 9}`. -/
lemma mem_ns_11 (r : ℕ) (hr : r < 11)
    (h : kroneckerPrime (-((r : ℤ))) 11 = -1) : r ∈ ({1, 3, 4, 5, 9} : Finset ℕ) := by
  interval_cases r <;> first | decide | (norm_num [kroneckerPrime] at h)

lemma mem_ns_11' {d : ℕ} (h : kroneckerPrime (-(d : ℤ)) 11 = -1) :
    d % 11 ∈ ({1, 3, 4, 5, 9} : Finset ℕ) := by
  rw [kron_mod_odd (by norm_num : Nat.Prime 11) (by norm_num : (11 : ℕ) ≠ 2)] at h
  exact mem_ns_11 (d % 11) (Nat.mod_lt _ (by norm_num)) h

/-- For the odd prime `13`, `(-d/13) = -1` forces `d % 13` into `{2, 5, 6, 7, 8, 11}`. -/
lemma mem_ns_13 (r : ℕ) (hr : r < 13)
    (h : kroneckerPrime (-((r : ℤ))) 13 = -1) : r ∈ ({2, 5, 6, 7, 8, 11} : Finset ℕ) := by
  interval_cases r <;> first | decide | (norm_num [kroneckerPrime] at h)

lemma mem_ns_13' {d : ℕ} (h : kroneckerPrime (-(d : ℤ)) 13 = -1) :
    d % 13 ∈ ({2, 5, 6, 7, 8, 11} : Finset ℕ) := by
  rw [kron_mod_odd (by norm_num : Nat.Prime 13) (by norm_num : (13 : ℕ) ≠ 2)] at h
  exact mem_ns_13 (d % 13) (Nat.mod_lt _ (by norm_num)) h

/-- For the odd prime `17`, `(-d/17) = -1` forces `d % 17` into `{3, 5, 6, 7, 10, 11, 12, 14}`. -/
lemma mem_ns_17 (r : ℕ) (hr : r < 17)
    (h : kroneckerPrime (-((r : ℤ))) 17 = -1) : r ∈ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset ℕ) := by
  interval_cases r <;> first | decide | (norm_num [kroneckerPrime] at h)

lemma mem_ns_17' {d : ℕ} (h : kroneckerPrime (-(d : ℤ)) 17 = -1) :
    d % 17 ∈ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset ℕ) := by
  rw [kron_mod_odd (by norm_num : Nat.Prime 17) (by norm_num : (17 : ℕ) ≠ 2)] at h
  exact mem_ns_17 (d % 17) (Nat.mod_lt _ (by norm_num)) h

/-- For the odd prime `19`, `(-d/19) = -1` forces `d % 19` into `{1, 4, 5, 6, 7, 9, 11, 16, 17}`. -/
lemma mem_ns_19 (r : ℕ) (hr : r < 19)
    (h : kroneckerPrime (-((r : ℤ))) 19 = -1) : r ∈ ({1, 4, 5, 6, 7, 9, 11, 16, 17} : Finset ℕ) := by
  interval_cases r <;> first | decide | (norm_num [kroneckerPrime] at h)

lemma mem_ns_19' {d : ℕ} (h : kroneckerPrime (-(d : ℤ)) 19 = -1) :
    d % 19 ∈ ({1, 4, 5, 6, 7, 9, 11, 16, 17} : Finset ℕ) := by
  rw [kron_mod_odd (by norm_num : Nat.Prime 19) (by norm_num : (19 : ℕ) ≠ 2)] at h
  exact mem_ns_19 (d % 19) (Nat.mod_lt _ (by norm_num)) h

/-- For the odd prime `23`, `(-d/23) = -1` forces `d % 23` into `{1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18}`. -/
lemma mem_ns_23 (r : ℕ) (hr : r < 23)
    (h : kroneckerPrime (-((r : ℤ))) 23 = -1) : r ∈ ({1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18} : Finset ℕ) := by
  interval_cases r <;> first | decide | (norm_num [kroneckerPrime] at h)

lemma mem_ns_23' {d : ℕ} (h : kroneckerPrime (-(d : ℤ)) 23 = -1) :
    d % 23 ∈ ({1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18} : Finset ℕ) := by
  rw [kron_mod_odd (by norm_num : Nat.Prime 23) (by norm_num : (23 : ℕ) ≠ 2)] at h
  exact mem_ns_23 (d % 23) (Nat.mod_lt _ (by norm_num)) h

/-- For the odd prime `29`, `(-d/29) = -1` forces `d % 29` into `{2, 3, 8, 10, 11, 12, 14, 15, 17, 18, 19, 21, 26, 27}`. -/
lemma mem_ns_29 (r : ℕ) (hr : r < 29)
    (h : kroneckerPrime (-((r : ℤ))) 29 = -1) : r ∈ ({2, 3, 8, 10, 11, 12, 14, 15, 17, 18, 19, 21, 26, 27} : Finset ℕ) := by
  interval_cases r <;> first | decide | (norm_num [kroneckerPrime] at h)

lemma mem_ns_29' {d : ℕ} (h : kroneckerPrime (-(d : ℤ)) 29 = -1) :
    d % 29 ∈ ({2, 3, 8, 10, 11, 12, 14, 15, 17, 18, 19, 21, 26, 27} : Finset ℕ) := by
  rw [kron_mod_odd (by norm_num : Nat.Prime 29) (by norm_num : (29 : ℕ) ≠ 2)] at h
  exact mem_ns_29 (d % 29) (Nat.mod_lt _ (by norm_num)) h

/-- For the odd prime `31`, `(-d/31) = -1` forces `d % 31` into `{1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28}`. -/
lemma mem_ns_31 (r : ℕ) (hr : r < 31)
    (h : kroneckerPrime (-((r : ℤ))) 31 = -1) : r ∈ ({1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28} : Finset ℕ) := by
  interval_cases r <;> first | decide | (norm_num [kroneckerPrime] at h)

lemma mem_ns_31' {d : ℕ} (h : kroneckerPrime (-(d : ℤ)) 31 = -1) :
    d % 31 ∈ ({1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28} : Finset ℕ) := by
  rw [kron_mod_odd (by norm_num : Nat.Prime 31) (by norm_num : (31 : ℕ) ≠ 2)] at h
  exact mem_ns_31 (d % 31) (Nat.mod_lt _ (by norm_num)) h

/-- For the odd prime `37`, `(-d/37) = -1` forces `d % 37` into `{2, 5, 6, 8, 13, 14, 15, 17, 18, 19, 20, 22, 23, 24, 29, 31, 32, 35}`. -/
lemma mem_ns_37 (r : ℕ) (hr : r < 37)
    (h : kroneckerPrime (-((r : ℤ))) 37 = -1) : r ∈ ({2, 5, 6, 8, 13, 14, 15, 17, 18, 19, 20, 22, 23, 24, 29, 31, 32, 35} : Finset ℕ) := by
  interval_cases r <;> first | decide | (norm_num [kroneckerPrime] at h)

lemma mem_ns_37' {d : ℕ} (h : kroneckerPrime (-(d : ℤ)) 37 = -1) :
    d % 37 ∈ ({2, 5, 6, 8, 13, 14, 15, 17, 18, 19, 20, 22, 23, 24, 29, 31, 32, 35} : Finset ℕ) := by
  rw [kron_mod_odd (by norm_num : Nat.Prime 37) (by norm_num : (37 : ℕ) ≠ 2)] at h
  exact mem_ns_37 (d % 37) (Nat.mod_lt _ (by norm_num)) h

/-- At `p = 2`, with the repo's custom convention, `(-d/2) = -1` (for odd `d`)
forces `d % 8` into `{3, 5}`. -/
lemma mem_ns_2 (r : ℕ) (hr : r < 8) (h : kroneckerPrime (-((r : ℤ))) 2 = -1) :
    r ∈ ({3, 5} : Finset ℕ) := by
  interval_cases r <;> first | decide | (norm_num [kroneckerPrime] at h)

lemma mem_ns_2' {d : ℕ} (hodd : Odd d) (h : kroneckerPrime (-(d : ℤ)) 2 = -1) :
    d % 8 ∈ ({3, 5} : Finset ℕ) := by
  rw [kron_mod_two d hodd] at h
  exact mem_ns_2 (d % 8) (Nat.mod_lt _ (by norm_num)) h


end Sieve
end LandauSiegel
