/-
End-to-end closure of the *real-analytic* tail of Theorem 8.2 (`tenth`).

Combines
  * the monotonicity lemmas of `Theorem8_2.Monotonicity`, and
  * the endpoint computation `F(√50000) < -1/10` of `Theorem8_2.Endpoint`,
to obtain: equation `left-opt-2` at any admissible `(s,t)` with `s ≥ √50000` is
FALSE.  No `sorry`, no custom axioms.

This file is a *demonstration* that the two pieces compose: the coordinator should
inline the endpoint proof (or import m2's module) and then use
`tenth_tail_closed_contradiction` below, whose only hypothesis beyond `left-opt-2`
and the range of `(s,t)` is `tenthS0 ≤ s`.
-/
module

public import LandauSiegel.Theorem8_2.Monotonicity
public import LandauSiegel.Theorem8_2.Endpoint

@[expose] public section

namespace LandauSiegel
namespace Theorem8_2

open LandauSiegel.Theorem5_2 (Aparam Bparam)

/-- The two definitions of `F` (equation `Fs-def`) agree definitionally. -/
theorem Fend_eq_tenthF (s : ℝ) : Fend s = tenthF s := rfl

theorem tenthF_endpoint_lt : tenthF tenthS0 < -1 / 10 := by
  have h := Fend_sqrt50000_lt
  rw [Fend_eq_tenthF] at h
  simpa [tenthS0] using h

/-- `4 * F(√50000) < -1`, transferred to `tenthF`. -/
theorem four_mul_tenthF_endpoint_lt : 4 * tenthF tenthS0 < -1 := by
  have h := four_mul_Fend_sqrt50000_lt
  rw [Fend_eq_tenthF] at h
  simpa [tenthS0] using h

/-- **The real-analytic tail of Theorem 8.2, closed.**
Equation `left-opt-2` (hypothesis `hmain`) cannot hold for `s ≥ √50000` and
`t ∈ [s/π, s/π+1)`. -/
theorem tenth_tail_closed_contradiction {s t : ℝ} (hs : tenthS0 ≤ s)
    (hst : s / Real.pi ≤ t) (ht1 : t < s / Real.pi + 1)
    (hmain : 0 ≤ -(1 / 2) * t + (1 / 2) * Real.log s + Real.log t + Aparam t +
      Bparam s t + 2 + Real.log 13 + Real.pi * t ^ 2 / (4 * s) +
      2 * Real.log s / s ^ 2) : False :=
  tenth_contradiction' hs hst ht1 hmain tenthF_endpoint_lt

/-- Same, from the equivalent `left-opt` form carrying an explicit `C(t)` term
bounded by `2 + log 13` (the paper's equation `C-upper`). -/
theorem tenth_tail_closed_contradiction_C {s t C : ℝ} (hs : tenthS0 ≤ s)
    (hst : s / Real.pi ≤ t) (ht1 : t < s / Real.pi + 1) (hC : C ≤ 2 + Real.log 13)
    (hleft : 0 ≤ -(1 / 2) * t + (1 / 2) * Real.log s + Real.log t + Aparam t +
      Bparam s t + C + Real.pi * t ^ 2 / (4 * s) + 2 * Real.log s / s ^ 2) :
    False := by
  refine tenth_tail_closed_contradiction hs hst ht1 ?_
  linarith

end Theorem8_2
end LandauSiegel
