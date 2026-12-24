/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalCondition.Bands
public import OptimalCondition.Configuration

/-!
# From bands to parallels (Proposition 6.1)
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace OptimalCondition

/-- The sum `S_N`: the mean values of `log |p - q|` over the parallels, with the numbers of points as
weights. The polar caps are included in the first sum, because `nMid M r 1 = nMid M r (2M-1) = r₁`. -/
def parallelSum (N M : ℕ) (r : ℕ → ℕ) (p : E3) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (2 * M - 1), nMid M r j * meanLog p (heighth N (symmR M r) j) +
    ∑ j ∈ Finset.Icc 1 (2 * M - 2), nEdge M r j * meanLog p (heightH N (symmR M r) j)

/-- **Proposition 6.1.** -/
theorem proposition6_1 {C₁ : ℝ} (hC₁ : 0 < C₁) (C₂ : ℝ) : ∃ K : ℝ, 0 < K ∧
    ∀ (N M : ℕ) (r : ℕ → ℕ), 1 ≤ N → Admissible C₁ C₂ N M r → ∀ p : S2,
      |parallelSum N M r p - N * ∫ q : S2, Real.log ‖(p : E3) - q‖ ∂sigma| ≤ K := by
  sorry

end OptimalCondition
