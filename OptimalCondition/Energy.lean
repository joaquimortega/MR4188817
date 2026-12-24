/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalCondition.Weyl

/-!
# Lower bounds (Section 3) and the result of Shub and Smale (Theorem 1.4)

The lower bound of the minimal logarithmic energy, quoted in the paper as a part of (8), is proved
here with an elementary argument. It gives Lemma 1.1.
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal Polynomial

namespace OptimalCondition

/-- The lower bound in (8), with an explicit constant:
`∑_{i ≠ j} log (1/|xᵢ - xⱼ|) ≥ κN² - ½ N log N - ½ N` for different points. -/
theorem logEnergy_ge {N : ℕ} (x : Fin N → S2) (hx : Function.Injective x) :
    kappa * N ^ 2 - N / 2 * Real.log N - N / 2 ≤ logEnergy x := by
  sorry

/-- The infimum `ℰ_N` is at most the energy of any set of `N` different points. -/
theorem minEnergy_le {N : ℕ} (x : Fin N → S2) (hx : Function.Injective x) :
    minEnergy N ≤ logEnergy x := by
  sorry

/-- The lower bound in (8). -/
theorem minEnergy_ge (N : ℕ) : kappa * N ^ 2 - N / 2 * Real.log N - N / 2 ≤ minEnergy N := by
  sorry

/-- The infimum in the definition of `ℰ_N` is a minimum. -/
theorem exists_logEnergy_eq_minEnergy (N : ℕ) :
    ∃ x : Fin N → S2, Function.Injective x ∧ logEnergy x = minEnergy N := by
  sorry

/-- Jensen's inequality: `∫ ∏ⱼ |p - xⱼ|² dσ(p) ≥ e^{-2κN}`. -/
theorem exp_le_integral_prod {N : ℕ} (x : Fin N → S2) :
    Real.exp (-2 * kappa * N) ≤ ∫ p : S2, ∏ j, ‖(p : E3) - x j‖ ^ 2 ∂sigma := by
  sorry

/-- **Lemma 1.1.** `μ_norm(P) ≥ C √N` for every polynomial of degree `N ≥ 1`. -/
theorem lemma1_1 : ∃ C : ℝ, 0 < C ∧ ∀ P : ℂ[X], 1 ≤ P.natDegree →
    ENNReal.ofReal (C * √P.natDegree) ≤ muNorm P := by
  sorry

/-- **Theorem 1.4** (Shub and Smale). If `ℰ(ẑ₁, …, ẑ_N) ≤ ℰ_N + c log N`, then the polynomial with
zeros `z₁, …, z_N` satisfies `μ_norm(P) ≤ √(N^{1+c} (N+1))`. -/
theorem theorem1_4 {N : ℕ} (hN : 1 ≤ N) (c : ℝ) (z : Fin N → ℂ) (hz : Function.Injective z)
    (hE : logEnergy (fun i ↦ stereo (z i)) ≤ minEnergy N + c * Real.log N) :
    muNorm (∏ j, (Polynomial.X - Polynomial.C (z j))) ≤
      ENNReal.ofReal √((N : ℝ) ^ (1 + c) * (N + 1)) := by
  sorry

end OptimalCondition
