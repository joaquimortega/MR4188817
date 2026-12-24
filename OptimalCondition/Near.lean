/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalCondition.PointsToParallel

/-!
# Parallels that are close to the point (Lemmas 6.3 and 6.4)

`A` equidistributed points in the parallel `Q_h`, where `A` is comparable to `√N √(1 - h²)`. In the
paper the parallel is one of those of `𝒫_N`; only this comparison is used, and Lemma 6.4
needs only the lower bound for `A`. Lemma 6.3 is proved for
every parallel at distance at most `K/√N` of `p`, and not only for the parallel that contains the
point of `𝒫_N` closest to `p`: this is needed in the proof of Theorem 1.11 (see `NOTEBOOK.md`).
-/

public section

open MeasureTheory Set

namespace OptimalCondition

/-- **Lemma 6.3.** If `p` is at distance at most `K/√N` of `Q_h` and `q_{i₀}` is a closest point to
`p` among the `A` points of the parallel, then the sum of `log |p - qᵢ|` over the other points is
`A f_p(h) + log √N + O(1)`. -/
theorem lemma6_3 {K : ℝ} (hK : 0 < K) : ∃ K' : ℝ, 0 < K' ∧
    ∀ (N A : ℕ) (h α : ℝ) (p : S2) (i₀ : ℕ), h ∈ Icc (-1 : ℝ) 1 →
    √N * √(1 - h ^ 2) ≤ K * A → A ≤ K * (√N * √(1 - h ^ 2)) →
    (∃ θ, ‖(p : E3) - gamma h θ‖ ≤ K / √N) → i₀ < A →
    (∀ i < A, ‖(p : E3) - gamma h (α + 2 * Real.pi * i₀ / A)‖ ≤
      ‖(p : E3) - gamma h (α + 2 * Real.pi * i / A)‖) →
    |∑ i ∈ (Finset.range A).erase i₀,
        Real.log ‖(p : E3) - gamma h (α + 2 * Real.pi * i / A)‖ -
      A * meanLog p h - Real.log √N| ≤ K' := by
  sorry

/-- **Lemma 6.4.** If `p` is at distance at least `δ/√N` of `Q_h`, then the sum of `log |p - qᵢ|` is
`A f_p(h) + O(1)`. -/
theorem lemma6_4 {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) : ∃ K' : ℝ, 0 < K' ∧
    ∀ (N A : ℕ) (h α : ℝ) (p : S2), 1 ≤ N → 1 ≤ A → h ∈ Ioo (-1 : ℝ) 1 →
    √N * √(1 - h ^ 2) ≤ K * A →
    (∀ θ, δ / √N ≤ ‖(p : E3) - gamma h θ‖) →
    |∑ i ∈ Finset.range A, Real.log ‖(p : E3) - gamma h (α + 2 * Real.pi * i / A)‖ -
      A * meanLog p h| ≤ K' := by
  sorry

end OptimalCondition
