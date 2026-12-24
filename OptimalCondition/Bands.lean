/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalCondition.Parallel
public import OptimalCondition.Quadrature

/-!
# Comparison of integrals on parallels and bands (Lemmas 5.5, 5.6, 6.2)

The mean value of `log |p - w|` over the band `h - ε ≤ ⟨w, e₃⟩ ≤ h + ε` is
`(2ε)⁻¹ ∫_{h-ε}^{h+ε} f_p(t) dt`; it is compared with the midpoint rule `f_p(h)` and the Simpson
rule.
-/

public section

open MeasureTheory Set

namespace OptimalCondition

/-- The function `t ↦ f_p(t)` is integrable. -/
theorem intervalIntegrable_meanLog (p : S2) {a b : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1)
    (hb : b ∈ Icc (-1 : ℝ) 1) : IntervalIntegrable (meanLog p) volume a b := by
  sorry

/-- The integral over a band is `½ ∫ f_p(t) dt`. -/
theorem setIntegral_band_log (p : S2) {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ w in band a b, Real.log ‖(p : E3) - w‖ ∂sigma = 1 / 2 * ∫ t in a..b, meanLog p t := by
  sorry

/-- `½ ∫_{-1}^{1} f_p(t) dt = -κ`. -/
theorem integral_meanLog (p : S2) : 1 / 2 * ∫ t in (-1 : ℝ)..1, meanLog p t = -kappa := by
  sorry

/-- **Lemma 5.5**, (18). The point `p` can be in the boundary of the band. -/
theorem lemma5_5_midpoint : ∃ K : ℝ, 0 < K ∧ ∀ (p : S2) (h ε : ℝ), 0 < ε → -1 < h - ε →
    h + ε < 1 → (p : E3) 2 ∉ Ioo (h - ε) (h + ε) →
    |meanLog p h - 1 / ε * ∫ w in band (h - ε) (h + ε), Real.log ‖(p : E3) - w‖ ∂sigma| ≤
      K * (ε ^ 2 / (1 - max |h - ε| |h + ε| ^ 2) ^ 2) := by
  sorry

/-- **Lemma 5.5**, (19). The point `p` can be in the boundary of the band. -/
theorem lemma5_5_simpson : ∃ K : ℝ, 0 < K ∧ ∀ (p : S2) (h ε : ℝ), 0 < ε → -1 < h - ε →
    h + ε < 1 → (p : E3) 2 ∉ Ioo (h - ε) (h + ε) →
    |(meanLog p (h - ε) + 4 * meanLog p h + meanLog p (h + ε)) / 6 -
        1 / ε * ∫ w in band (h - ε) (h + ε), Real.log ‖(p : E3) - w‖ ∂sigma| ≤
      K * (ε ^ 4 / (1 - max |h - ε| |h + ε| ^ 2) ^ 4) := by
  sorry

/-- **Lemma 5.6**, (20). -/
theorem lemma5_6_midpoint : ∃ K : ℝ, 0 < K ∧ ∀ (p : S2) (h ε : ℝ), 0 < ε → -1 < h - ε →
    h + ε < 1 → (p : E3) 2 ∈ Icc (h - ε) (h + ε) →
    |meanLog p h - 1 / ε * ∫ w in band (h - ε) (h + ε), Real.log ‖(p : E3) - w‖ ∂sigma| ≤
      K * (ε / (1 - (p : E3) 2 ^ 2)) := by
  sorry

/-- **Lemma 5.6**, (21). -/
theorem lemma5_6_simpson : ∃ K : ℝ, 0 < K ∧ ∀ (p : S2) (h ε : ℝ), 0 < ε → -1 < h - ε →
    h + ε < 1 → (p : E3) 2 ∈ Icc (h - ε) (h + ε) →
    |1 / 6 * (meanLog p (h - ε) + 4 * meanLog p h + meanLog p (h + ε)) -
        1 / ε * ∫ w in band (h - ε) (h + ε), Real.log ‖(p : E3) - w‖ ∂sigma| ≤
      K * (ε / (1 - (p : E3) 2 ^ 2)) := by
  sorry

/-- **Lemma 6.2**: the two polar caps `⟨w, e₃⟩ ≥ 1 - 2ε` and `⟨w, e₃⟩ ≤ -1 + 2ε`. In the paper
`ε = σ(B₁) = r₁/N`. For `ε = 1` the cap is the sphere. -/
theorem lemma6_2 : ∃ K : ℝ, 0 < K ∧ ∀ (p : S2) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 ∨ ε = 1 →
    |meanLog p (1 - ε) - 1 / ε * ∫ w in band (1 - 2 * ε) 1, Real.log ‖(p : E3) - w‖ ∂sigma| ≤ K ∧
    |meanLog p (-1 + ε) -
        1 / ε * ∫ w in band (-1) (-1 + 2 * ε), Real.log ‖(p : E3) - w‖ ∂sigma| ≤ K := by
  sorry

end OptimalCondition
