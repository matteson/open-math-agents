import Mathlib

/-!
# A292217: Almost all sociable cycles have sum divisible by ten

Source: https://oeis.org/A292217
Full source: https://github.com/oeis/oeisdata/blob/main/seq/A292/A292217.seq
Credit: @matteson

The conjecture concerns cycles, rather than their individual members, and excludes
perfect numbers and amicable pairs. We represent a cycle by its least member.
For the limiting percentage, we use the standard increasing least-member order;
the OEIS comment does not explicitly specify an ordering of cycles. A bound on
the least member counts each cycle once, even if some of its members exceed the
bound. The predicate below requires the least positive return time to exceed two.
-/

namespace OMA.S_oeis_a292217

def aliquotSum (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d

def IsCycle (m k : ℕ) : Prop :=
  0 < m ∧ 2 < k ∧ aliquotSum^[k] m = m ∧
    (∀ j : ℕ, 0 < j → j < k → aliquotSum^[j] m ≠ m) ∧
    (∀ j : ℕ, j < k → m ≤ aliquotSum^[j] m)

/-- A unique representative for each sociable cycle of length greater than two. -/
def IsRepresentative (m : ℕ) : Prop := ∃ k : ℕ, IsCycle m k

/-- The sum uses exactly one traversal of the cycle, without repeating its start. -/
def IsGoodRepresentative (m : ℕ) : Prop :=
  ∃ k : ℕ, IsCycle m k ∧ 10 ∣ ∑ j ∈ Finset.range k, aliquotSum^[j] m

noncomputable def cycleCount (N : ℕ) : ℕ :=
  Set.ncard {m : ℕ | m ≤ N ∧ IsRepresentative m}

noncomputable def goodCycleCount (N : ℕ) : ℕ :=
  Set.ncard {m : ℕ | m ≤ N ∧ IsGoodRepresentative m}

theorem main :
    Filter.Tendsto
      (fun N : ℕ => (goodCycleCount N : ℝ) / (cycleCount N : ℝ))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a292217
