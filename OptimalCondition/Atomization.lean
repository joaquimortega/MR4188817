/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalCondition.BandsToParallels
public import OptimalCondition.Near
public import OptimalCondition.Far

/-!
# Atomization of the logarithmic potential (Theorem 1.11)

For fixed constants `C₁, C₂` of the admissible integers all the estimates are uniform in `N`, in
the integers, and in the longitudes of the points of each parallel.
-/

public section

open MeasureTheory Set Metric

namespace OptimalCondition

/-- The main estimate: if `q₀` is a point of `𝒫_N` closest to `p`, the sum of `log |p - q|` over the
other points is `-κN + log √N + O(1)`. -/
theorem sum_log_erase_closest {C₁ : ℝ} (hC₁ : 0 < C₁) (C₂ : ℝ) : ∃ K : ℝ, 0 < K ∧
    ∀ (N M : ℕ) (r : ℕ → ℕ) (α β : ℕ → ℝ), 1 ≤ N → Admissible C₁ C₂ N M r →
    ∀ p : S2, ∀ q₀ ∈ points N M r α β, (∀ q ∈ points N M r α β, ‖(p : E3) - q₀‖ ≤ ‖(p : E3) - q‖) →
      |∑ q ∈ points N M r α β with q ≠ q₀, Real.log ‖(p : E3) - q‖ + kappa * N -
        Real.log √N| ≤ K := by
  sorry

/-- **Theorem 1.11**, (10). At a point of `𝒫_N` both sides of (10) are `-∞`; see
`remark1_12`. -/
theorem theorem1_11 {C₁ : ℝ} (hC₁ : 0 < C₁) (C₂ : ℝ) : ∃ K : ℝ, 0 < K ∧
    ∀ (N M : ℕ) (r : ℕ → ℕ) (α β : ℕ → ℝ), 1 ≤ N → Admissible C₁ C₂ N M r → ∀ p : S2,
      √N * infDist (p : E3) (points N M r α β) ≤ K ∧
      ((p : E3) ∉ points N M r α β →
        |∑ q ∈ points N M r α β, Real.log ‖(p : E3) - q‖ + kappa * N -
          Real.log (√N * infDist (p : E3) (points N M r α β))| ≤ K) := by
  sorry

/-- **Theorem 1.11**, (11), without quotients. -/
theorem theorem1_11_prod {C₁ : ℝ} (hC₁ : 0 < C₁) (C₂ : ℝ) : ∃ K : ℝ, 0 < K ∧
    ∀ (N M : ℕ) (r : ℕ → ℕ) (α β : ℕ → ℝ), 1 ≤ N → Admissible C₁ C₂ N M r → ∀ p : S2,
      K⁻¹ * (Real.exp (-2 * kappa * N) * N * infDist (p : E3) (points N M r α β) ^ 2) ≤
          ∏ q ∈ points N M r α β, ‖(p : E3) - q‖ ^ 2 ∧
        ∏ q ∈ points N M r α β, ‖(p : E3) - q‖ ^ 2 ≤
          K * (Real.exp (-2 * kappa * N) * N * infDist (p : E3) (points N M r α β) ^ 2) := by
  sorry

/-- **Remark 1.12.** -/
theorem remark1_12 {C₁ : ℝ} (hC₁ : 0 < C₁) (C₂ : ℝ) : ∃ K : ℝ, 0 < K ∧
    ∀ (N M : ℕ) (r : ℕ → ℕ) (α β : ℕ → ℝ), 1 ≤ N → Admissible C₁ C₂ N M r →
    ∀ p ∈ points N M r α β,
      K⁻¹ * (Real.exp (-2 * kappa * N) * N) ≤ ∏ q ∈ points N M r α β with q ≠ p, ‖p - q‖ ^ 2 ∧
        ∏ q ∈ points N M r α β with q ≠ p, ‖p - q‖ ^ 2 ≤
          K * (Real.exp (-2 * kappa * N) * N) := by
  sorry

end OptimalCondition
