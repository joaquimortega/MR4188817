/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalCondition.Defs

/-!
# The normalized surface measure of the sphere

Integration in cylindrical coordinates (height and longitude), the measure of a band, and the
invariance under rotations in the form `∫ g(⟨p, q⟩) dσ(q) = ½ ∫_{-1}^{1} g(t) dt`.
-/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace OptimalCondition

/-- The band `{q ∈ 𝕊² : a ≤ ⟨q, e₃⟩ ≤ b}`. -/
def band (a b : ℝ) : Set S2 := {q | (q : E3) 2 ∈ Icc a b}

/-- A band is measurable. -/
theorem measurableSet_band (a b : ℝ) : MeasurableSet (band a b) := by
  sorry

/-- `σ` is a probability measure. -/
instance isProbabilityMeasure_sigma : IsProbabilityMeasure sigma := by
  sorry

/-- The points of the parallels are in the sphere. -/
theorem norm_gamma {h : ℝ} (hh : h ∈ Icc (-1 : ℝ) 1) (θ : ℝ) : ‖gamma h θ‖ = 1 := by
  sorry

/-- Every point of the sphere is in a parallel. -/
theorem exists_eq_gamma (p : S2) : ∃ φ ∈ Ico 0 (2 * Real.pi), (p : E3) = gamma ((p : E3) 2) φ := by
  sorry

/-- The height of a point of the sphere is in `[-1, 1]`. -/
theorem height_mem (p : S2) : (p : E3) 2 ∈ Icc (-1 : ℝ) 1 := by
  sorry

/-- The band of all the heights is the sphere. -/
theorem band_neg_one_one : band (-1) 1 = univ := by
  sorry

/-- `γ` is continuous in the two variables. -/
theorem continuous_gamma : Continuous fun x : ℝ × ℝ ↦ gamma x.1 x.2 := by
  sorry

/-- **Cylindrical coordinates**, for the lower integral. -/
theorem lintegral_sigma {f : E3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q : S2, f q ∂sigma = ENNReal.ofReal (4 * Real.pi)⁻¹ *
      ∫⁻ t in Ioc (-1 : ℝ) 1, ∫⁻ θ in Ioc 0 (2 * Real.pi), f (gamma t θ) := by
  sorry

/-- **Cylindrical coordinates** on a band. -/
theorem setIntegral_band {f : E3 → ℝ} (hf : Measurable f) {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) (hi : IntegrableOn (fun q : S2 ↦ f q) (band a b) sigma) :
    ∫ q in band a b, f q ∂sigma =
      (4 * Real.pi)⁻¹ * ∫ t in a..b, ∫ θ in 0..2 * Real.pi, f (gamma t θ) := by
  sorry

/-- The measure of a band is half of its height. -/
theorem sigma_real_band {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    sigma.real (band a b) = (b - a) / 2 := by
  sorry

/-- The set of the points of a given height is a null set. -/
theorem sigma_height_eq (a : ℝ) : sigma {q : S2 | (q : E3) 2 = a} = 0 := by
  sorry

/-- For every `p ∈ 𝕊²` the function `q ↦ ⟨p, q⟩` is uniformly distributed in `[-1, 1]`. -/
theorem map_inner_sigma (p : S2) :
    sigma.map (fun q : S2 ↦ inner ℝ (p : E3) (q : E3)) =
      ENNReal.ofReal 2⁻¹ • (volume.restrict (Icc (-1 : ℝ) 1)) := by
  sorry

/-- `∫ g(⟨p, q⟩) dσ(q) = ½ ∫_{-1}^{1} g(t) dt`. -/
theorem integral_inner_sigma (p : S2) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ q : S2, g (inner ℝ (p : E3) (q : E3)) ∂sigma = 2⁻¹ * ∫ t in (-1 : ℝ)..1, g t := by
  sorry

/-- `|p - q|² = 2 - 2⟨p, q⟩` on the sphere. -/
theorem norm_sub_sq_sphere (p q : S2) :
    ‖(p : E3) - q‖ ^ 2 = 2 - 2 * inner ℝ (p : E3) (q : E3) := by
  sorry

/-- The logarithmic kernel is integrable on the sphere. -/
theorem integrable_log_norm_sub (p : S2) :
    Integrable (fun q : S2 ↦ Real.log ‖(p : E3) - q‖) sigma := by
  sorry

/-- The potential of `σ` is constant on the sphere. -/
theorem integral_log_norm_sub (p : S2) : ∫ q : S2, Real.log ‖(p : E3) - q‖ ∂sigma = -kappa := by
  sorry

/-- (9) `κ = ∬ log |x - y|⁻¹ dσ(x) dσ(y) = 1/2 - log 2 < 0`. -/
theorem integral_integral_log :
    ∫ p : S2, ∫ q : S2, Real.log ‖(p : E3) - q‖⁻¹ ∂sigma ∂sigma = kappa ∧ kappa < 0 := by
  sorry

/-- (29) `∫_{|p - q| ≥ δ/√N} |p - q|⁻³ dσ(q) ≤ √N / δ`. -/
theorem setIntegral_norm_sub_rpow_neg_three_le (p : S2) {δ : ℝ} (hδ : 0 < δ) :
    ∫ q : S2 in {q : S2 | δ ≤ ‖(p : E3) - q‖}, 1 / ‖(p : E3) - q‖ ^ 3 ∂sigma ≤ 1 / δ := by
  sorry

end OptimalCondition
