/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalCondition.Defs

/-!
# The error of the midpoint and Simpson rules (Appendix A)

Lemmas A.1 and A.2 of the paper: the classical midpoint and Simpson rules, and the midpoint rule
with the correction term `(b - a)² / 24 ∫ f''`.
-/

public section

open MeasureTheory Set intervalIntegral

namespace OptimalCondition

/-- **Lemma A.1**, midpoint rule. -/
theorem midpoint_rule {f : ℝ → ℝ} {a b K : ℝ} (hab : a < b) (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hK : ∀ x ∈ Icc a b, |iteratedDerivWithin 2 f (Icc a b) x| ≤ K) :
    |(∫ x in a..b, f x) - (b - a) * f ((a + b) / 2)| ≤ (b - a) ^ 3 * K / 24 := by
  sorry

/-- **Lemma A.1**, Simpson rule. -/
theorem simpson_rule {f : ℝ → ℝ} {a b K : ℝ} (hab : a < b) (hf : ContDiffOn ℝ 4 f (Icc a b))
    (hK : ∀ x ∈ Icc a b, |iteratedDerivWithin 4 f (Icc a b) x| ≤ K) :
    |(∫ x in a..b, f x) - (b - a) / 6 * (f a + 4 * f ((a + b) / 2) + f b)| ≤
      (b - a) ^ 5 * K / 2880 := by
  sorry

/-- **Lemma A.2**, the midpoint rule with a correction term. -/
theorem corrected_midpoint_rule {f : ℝ → ℝ} {a b K : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 3 f (Icc a b))
    (hK : ∀ x ∈ Icc a b, |iteratedDerivWithin 3 f (Icc a b) x| ≤ K) :
    |(∫ x in a..b, f x) - (b - a) * f ((a + b) / 2) -
        (b - a) ^ 2 / 24 * ∫ x in a..b, iteratedDerivWithin 2 f (Icc a b) x| ≤
      (b - a) ^ 4 * K / 64 := by
  sorry

end OptimalCondition
