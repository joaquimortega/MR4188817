/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalCondition.Sphere

/-!
# Parallels: distances and mean values (Lemmas 4.1, 5.1, 5.3, 5.4)

`parDist c h` is the distance between the parallels `Q_c` and `Q_h`, and `meanLog p h` is the mean
value `f_p(h)` of `log |p - q|` over the parallel `Q_h`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric

namespace OptimalCondition

/-! ### The distance between two parallels -/

/-- The distance between the parallels `Q_c` and `Q_h`. -/
def parDist (c h : ℝ) : ℝ := √(2 - 2 * (h * c) - 2 * (√(1 - c ^ 2) * √(1 - h ^ 2)))

/-- The distance between two points given by height and longitude. -/
theorem norm_gamma_sub_sq {c h : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) (hh : h ∈ Icc (-1 : ℝ) 1)
    (φ θ : ℝ) :
    ‖gamma c φ - gamma h θ‖ ^ 2 =
      2 - 2 * (h * c) - 2 * (√(1 - c ^ 2) * √(1 - h ^ 2)) * Real.cos (φ - θ) := by
  sorry

/-- The same formula, with the distance of the parallels. -/
theorem norm_gamma_sub_sq' {c h : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) (hh : h ∈ Icc (-1 : ℝ) 1)
    (φ θ : ℝ) :
    ‖gamma c φ - gamma h θ‖ ^ 2 =
      parDist c h ^ 2 + 4 * (√(1 - c ^ 2) * √(1 - h ^ 2)) * Real.sin ((φ - θ) / 2) ^ 2 := by
  sorry

/-- The distance of two points of a parallel. -/
theorem norm_gamma_sub_same {h : ℝ} (hh : h ∈ Icc (-1 : ℝ) 1) (φ θ : ℝ) :
    ‖gamma h φ - gamma h θ‖ = 2 * √(1 - h ^ 2) * |Real.sin ((φ - θ) / 2)| := by
  sorry

/-- The distance of two points is at least the distance of their parallels. -/
theorem parDist_le {c h : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) (hh : h ∈ Icc (-1 : ℝ) 1) (φ θ : ℝ) :
    parDist c h ≤ ‖gamma c φ - gamma h θ‖ := by
  sorry

/-- The distance of the parallels is attained at the points of the same longitude. -/
theorem parDist_eq {c h : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) (hh : h ∈ Icc (-1 : ℝ) 1) (φ : ℝ) :
    ‖gamma c φ - gamma h φ‖ = parDist c h := by
  sorry

/-- The distance of the parallels is symmetric. -/
theorem parDist_comm (c h : ℝ) : parDist c h = parDist h c := by simp [parDist, mul_comm]

/-- The reflection `h ↦ -h` preserves the distance of the parallels. -/
theorem parDist_neg (c h : ℝ) : parDist (-c) (-h) = parDist c h := by simp [parDist]

/-- `γ_h` is Lipschitz with constant `√(1-h²)`. -/
theorem norm_gamma_sub_same_le {h : ℝ} (hh : h ∈ Icc (-1 : ℝ) 1) (φ θ : ℝ) :
    ‖gamma h φ - gamma h θ‖ ≤ √(1 - h ^ 2) * |φ - θ| := by
  sorry

/-- Among `A` equidistributed points of `Q_h` there is one at distance at most `π √(1-h²) / A` of a
given point of the parallel. -/
theorem exists_norm_gamma_sub_le {h : ℝ} (hh : h ∈ Icc (-1 : ℝ) 1) {A : ℕ} (hA : 1 ≤ A)
    (α φ : ℝ) :
    ∃ i < A, ‖gamma h φ - gamma h (α + 2 * Real.pi * i / A)‖ ≤
      √(1 - h ^ 2) * Real.pi / A := by
  sorry

/-- The upper bound of Lemma 4.1, for all the heights:
`dist(Q_c, Q_h) (√(1-c²) + √(1-h²)) ≤ 2 |h - c|`. -/
theorem parDist_mul_le {c h : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) (hh : h ∈ Icc (-1 : ℝ) 1) :
    parDist c h * (√(1 - c ^ 2) + √(1 - h ^ 2)) ≤ 2 * |h - c| := by
  sorry

/-- The lower bound of Lemma 4.1, for all the heights:
`|h - c| ≤ dist(Q_c, Q_h) √(1 - hc)`. -/
theorem abs_sub_le_parDist_mul {c h : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) (hh : h ∈ Icc (-1 : ℝ) 1) :
    |h - c| ≤ parDist c h * √(1 - h * c) := by
  sorry

/-- `|√(1-c²) - √(1-h²)| ≤ dist(Q_c, Q_h)`. -/
theorem abs_sqrt_sub_sqrt_le {c h : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) (hh : h ∈ Icc (-1 : ℝ) 1) :
    |√(1 - c ^ 2) - √(1 - h ^ 2)| ≤ parDist c h := by
  sorry

/-- The distance of the parallels is monotone. -/
theorem parDist_mono {t x y c : ℝ} (ht : -1 ≤ t) (htx : t ≤ x) (hxy : x ≤ y) (hyc : y ≤ c)
    (hc : c ≤ 1) : parDist y x ≤ parDist c t := by
  sorry

/-- **Lemma 4.1.** -/
theorem lemma4_1 : ∃ K : ℝ, 0 < K ∧ ∀ h ∈ Ioo (-1 : ℝ) 1, ∀ c ∈ Ioo (-1 : ℝ) 1, |h| ≤ |c| →
    |h - c| ≤ 1 / 4 →
    K⁻¹ * (|h - c| / √(1 - h ^ 2)) ≤ parDist c h ∧ parDist c h ≤ K * (|h - c| / √(1 - h ^ 2)) ∧
      |h - c| / √(1 - h ^ 2) ≤ |h - c| / √(1 - c ^ 2) := by
  sorry

/-! ### The mean value of the logarithm over a parallel -/

/-- The mean value `f_p(h)` of `log |p - q|` when `q` is in the parallel `Q_h`. -/
def meanLog (p : E3) (h : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in 0..2 * Real.pi, Real.log ‖p - gamma h θ‖

/-- The integrand of `f_p(h)` is integrable, also when `p ∈ Q_h`. -/
theorem intervalIntegrable_log_norm_sub_gamma (p : S2) {h : ℝ} (hh : h ∈ Icc (-1 : ℝ) 1)
    (a b : ℝ) :
    IntervalIntegrable (fun θ ↦ Real.log ‖(p : E3) - gamma h θ‖) volume a b := by
  sorry

/-- **Lemma 5.3**, the formula `f_p(h) = ½ log (1 - hc + |h - c|)`. -/
theorem lemma5_3 (p : S2) {h : ℝ} (hh : h ∈ Icc (-1 : ℝ) 1) :
    meanLog p h = 1 / 2 * Real.log (1 - h * (p : E3) 2 + |h - (p : E3) 2|) := by
  sorry

/-- **Lemma 5.3**, the case `h ≥ c`. -/
theorem lemma5_3_of_le (p : S2) {h : ℝ} (hh : h ∈ Ioc (-1 : ℝ) 1)
    (hc : (p : E3) 2 < 1) (hle : (p : E3) 2 ≤ h) :
    meanLog p h = 1 / 2 * (Real.log (1 + h) + Real.log (1 - (p : E3) 2)) := by
  sorry

/-- **Lemma 5.3**, the case `h ≤ c`. -/
theorem lemma5_3_of_ge (p : S2) {h : ℝ} (hh : h ∈ Ico (-1 : ℝ) 1)
    (hc : -1 < (p : E3) 2) (hle : h ≤ (p : E3) 2) :
    meanLog p h = 1 / 2 * (Real.log (1 - h) + Real.log (1 + (p : E3) 2)) := by
  sorry

/-- **Lemma 5.4.** -/
theorem lemma5_4 (p : S2) {h : ℝ} (hh : h ∈ Icc (-1 : ℝ) 1) (hne : h ≠ (p : E3) 2) :
    (2 * Real.pi)⁻¹ * ∫ θ in 0..2 * Real.pi, 1 / ‖(p : E3) - gamma h θ‖ ^ 2 =
      1 / (2 * |h - (p : E3) 2|) := by
  sorry

/-! ### The derivatives of the logarithm along a parallel -/

/-- The function `R(c, z) = 6 √(1-c²) (1-z²) + 8 (1-z²)^{3/2}`. -/
def bigR (c z : ℝ) : ℝ := 6 * √(1 - c ^ 2) * (1 - z ^ 2) + 8 * √(1 - z ^ 2) ^ 3

/-- The logarithm is smooth along a parallel, out of the pole. -/
theorem contDiffAt_log_norm_sub_gamma {p : E3} {h θ : ℝ} (hne : p ≠ gamma h θ) (n : ℕ) :
    ContDiffAt ℝ n (fun θ ↦ Real.log ‖p - gamma h θ‖) θ := by
  sorry

/-- (14)–(16) The second derivative of the logarithm along a parallel. -/
theorem abs_iteratedDeriv_two_le (p : S2) {h : ℝ} (hh : h ∈ Icc (-1 : ℝ) 1) {θ : ℝ}
    (hne : (p : E3) ≠ gamma h θ) :
    |iteratedDeriv 2 (fun θ ↦ Real.log ‖(p : E3) - gamma h θ‖) θ| ≤
      (√(1 - (p : E3) 2 ^ 2) * √(1 - h ^ 2) + 2 * (1 - h ^ 2)) / ‖(p : E3) - gamma h θ‖ ^ 2 := by
  sorry

/-- **Lemma 5.1.** -/
theorem lemma5_1 (p : S2) {h : ℝ} (hh : h ∈ Icc (-1 : ℝ) 1) {θ : ℝ}
    (hne : (p : E3) ≠ gamma h θ) :
    |iteratedDeriv 3 (fun θ ↦ Real.log ‖(p : E3) - gamma h θ‖) θ| ≤
      √(1 - h ^ 2) / ‖(p : E3) - gamma h θ‖ +
        bigR ((p : E3) 2) h / ‖(p : E3) - gamma h θ‖ ^ 3 := by
  sorry

end OptimalCondition
