/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalCondition.Parallel
public import OptimalCondition.Quadrature

/-!
# Comparison of the finite sum with the integral along the parallel (Lemma 5.2)
-/

public section

open MeasureTheory Set

namespace OptimalCondition

/-- The parallel is divided in `A` arcs of angle `2π/A`, centered at the points. -/
theorem natCast_mul_meanLog_eq_sum (p : S2) {h : ℝ} (hh : h ∈ Icc (-1 : ℝ) 1) {A : ℕ} (hA : 1 ≤ A)
    (α : ℝ) :
    A * meanLog p h = ∑ i ∈ Finset.range A, A / (2 * Real.pi) *
      ∫ θ in (α + 2 * Real.pi * i / A - Real.pi / A)..(α + 2 * Real.pi * i / A + Real.pi / A),
        Real.log ‖(p : E3) - gamma h θ‖ := by
  sorry

/-- **Lemma 5.2**, first part (17). The hypothesis says that `dist(p, Q_h) ≥ δ √(1-h²) / A`; the
constant depends only on `δ`. -/
theorem lemma5_2 {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ, 0 < K ∧ ∀ (p : S2) (h : ℝ) (A : ℕ) (α : ℝ),
    h ∈ Ioo (-1 : ℝ) 1 → 1 ≤ A → (∀ θ, δ * √(1 - h ^ 2) / A ≤ ‖(p : E3) - gamma h θ‖) →
    |∑ i ∈ Finset.range A, Real.log ‖(p : E3) - gamma h (α + 2 * Real.pi * i / A)‖ -
        A * meanLog p h| ≤
      K / (A : ℝ) ^ 2 *
        (√(1 - h ^ 2) * (∫ θ in 0..2 * Real.pi, 1 / ‖(p : E3) - gamma h θ‖) +
          bigR ((p : E3) 2) h * ∫ θ in 0..2 * Real.pi, 1 / ‖(p : E3) - gamma h θ‖ ^ 3) := by
  sorry

/-- **Lemma 5.2**, second part: the integral over the parallel is comparable to the mean value over
a thin band that contains it. The paper has the exponents `s = 1` and `s = 3`. -/
theorem lemma5_2_band {δ K₀ : ℝ} (hδ : 0 < δ) (hK₀ : 0 < K₀) (s : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (p : S2) (h a b : ℝ) (A : ℕ),
      h ∈ Ioo (-1 : ℝ) 1 → 1 ≤ A → -1 ≤ a → b ≤ 1 → a < b → h ∈ Icc a b →
      b - a ≤ K₀ * (1 - h ^ 2) / A →
      (∀ q ∈ band a b, δ * √(1 - h ^ 2) / A ≤ ‖(p : E3) - q‖) →
      ∫ θ in 0..2 * Real.pi, 1 / ‖(p : E3) - gamma h θ‖ ^ s ≤
          K * ((sigma.real (band a b))⁻¹ * ∫ q in band a b, 1 / ‖(p : E3) - q‖ ^ s ∂sigma) ∧
        (sigma.real (band a b))⁻¹ * ∫ q in band a b, 1 / ‖(p : E3) - q‖ ^ s ∂sigma ≤
          K * ∫ θ in 0..2 * Real.pi, 1 / ‖(p : E3) - gamma h θ‖ ^ s := by
  sorry

end OptimalCondition
