import Mathlib

/-!
# Compactness of the integral of a set-valued function

Source: https://mathoverflow.net/questions/421355
Credit: @matteson
Known result: https://mathoverflow.net/a/421506, using Proposition 7, p. 73,
Werner Hildenbrand, *Core and Equilibria of a Large Economy* (1974).

No extra condition on the probability measure is required. The compact space
`X`, compact set `A`, and integrable vector-valued function `v` are as in the
question. The answer specifies selections measurable for the completion of the
measure when `v` is merely integrable; this is represented by `AEMeasurable`.
Selections take values in `A` everywhere, as in the question. For compact
nonempty `A`, a completion-measurable selection has a measurable representative
that can be changed on its exceptional null set to stay in `A` everywhere, so
this convention gives the same set of integrals as measurable selections.
-/

open MeasureTheory

namespace OMA.S_mo_421355

/-- The scalar integrals obtained from the measurable `A`-valued selections. -/
def integralSet {X : Type*} [MeasurableSpace X] (μ : Measure X) (d : ℕ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (v : X → EuclideanSpace ℝ (Fin d)) : Set ℝ :=
  {r | ∃ f : X → EuclideanSpace ℝ (Fin d),
    AEMeasurable f μ ∧ (∀ x, f x ∈ A) ∧
      r = ∫ x, inner ℝ (f x) (v x) ∂μ}

/-- For every probability measure, the set of scalar integrals in the question is compact. -/
theorem main :
    ∀ (X : Type*) [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
      (μ : Measure X), IsProbabilityMeasure μ →
      ∀ (d : ℕ) (A : Set (EuclideanSpace ℝ (Fin d)))
        (v : X → EuclideanSpace ℝ (Fin d)),
        IsCompact A → Integrable v μ → IsCompact (integralSet μ d A v) := by
  sorry

end OMA.S_mo_421355
