/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalCondition.PointsToParallel
public import OptimalCondition.Configuration

/-!
# Parallels that are far from the point (Lemma 6.5)
-/

public section

open MeasureTheory Set

namespace OptimalCondition

/-- **Lemma 6.5.** The point `p` is in the band `B_ℓ`, and the sums are over the parallels with
`j ≠ ℓ-1, ℓ, ℓ+1`. The sum of the absolute values is bounded. -/
theorem lemma6_5 {C₁ : ℝ} (hC₁ : 0 < C₁) (C₂ : ℝ) : ∃ K : ℝ, 0 < K ∧
    ∀ (N M : ℕ) (r : ℕ → ℕ) (α β : ℕ → ℝ), 1 ≤ N → Admissible C₁ C₂ N M r →
    ∀ l ∈ Finset.Icc 1 (2 * M - 1),
    ∀ p ∈ band (heightH N (symmR M r) l) (heightH N (symmR M r) (l - 1)),
    ∑ j ∈ Finset.Icc 2 (2 * M - 2) with j + 2 ≤ l ∨ l + 2 ≤ j,
        |∑ i ∈ Finset.range (nMid M r j), Real.log ‖(p : E3) -
            gamma (heighth N (symmR M r) j) (α j + 2 * Real.pi * i / nMid M r j)‖ -
          nMid M r j * meanLog p (heighth N (symmR M r) j)| ≤ K ∧
    ∑ j ∈ Finset.Icc 1 (2 * M - 2) with j + 2 ≤ l ∨ l + 2 ≤ j,
        |∑ i ∈ Finset.range (nEdge M r j), Real.log ‖(p : E3) -
            gamma (heightH N (symmR M r) j) (β j + 2 * Real.pi * i / nEdge M r j)‖ -
          nEdge M r j * meanLog p (heightH N (symmR M r) j)| ≤ K := by
  sorry

end OptimalCondition
