/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalCondition.Atomization
public import OptimalCondition.Energy

/-!
# The polynomials with optimal condition number (Lemma 1.7, Theorem 1.8)
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal Polynomial

namespace OptimalCondition

/-- The number `M = ⌊√(N/4)⌋` of Lemma 1.7. -/
@[expose] noncomputable def explicitM (N : ℕ) : ℕ := ⌊√((N : ℝ) / 4)⌋₊

/-- The integers `r_j = 4j - 1`, `j < M`, and `r_M = N - 4M² + 6M - 2` of Lemma 1.7. -/
@[expose] noncomputable def explicitR (N j : ℕ) : ℕ :=
  if j < explicitM N then 4 * j - 1 else N + 6 * explicitM N - 2 - 4 * explicitM N ^ 2

/-- **Lemma 1.7.** The constants are `C₁ = 1` and `C₂ = 16`. -/
theorem lemma1_7 {N : ℕ} (hN : 16 ≤ N) :
    2 ≤ explicitM N ∧ Admissible 1 16 N (explicitM N) (explicitR N) ∧
      (explicitR N (explicitM N) : ℤ) =
        N - 2 * ∑ j ∈ Finset.Icc 1 (explicitM N - 1), (explicitR N j : ℤ) := by
  sorry

/-- There is an admissible family, defined for all `N ≥ 1`. -/
theorem exists_isAdmissibleFamily : ∃ (M : ℕ → ℕ) (r : ℕ → ℕ → ℕ), IsAdmissibleFamily M r := by
  sorry

/-- The polynomial `P_N` has degree `N`. -/
theorem Admissible.natDegree_optPoly {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) {N M : ℕ} {r : ℕ → ℕ}
    (h : Admissible C₁ C₂ N M r) : (optPoly N M r).natDegree = N := by
  sorry

/-- The zeros of `P_N` are simple, and correspond to the set `𝒫_N` where the first point of each
parallel has longitude zero. -/
theorem Admissible.optPoly_roots {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) {N M : ℕ} {r : ℕ → ℕ}
    (h : Admissible C₁ C₂ N M r) : (optPoly N M r).roots.Nodup ∧
      ((optPoly N M r).roots.map fun z ↦ (stereo z : E3)) = (points N M r 0 0).val := by
  sorry

/-- **Theorem 1.8**, for one `N`: the constant depends only on the constants of the admissible
integers. -/
theorem theorem1_8_uniform {C₁ : ℝ} (hC₁ : 0 < C₁) (C₂ : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ (N M : ℕ) (r : ℕ → ℕ), 1 ≤ N → Admissible C₁ C₂ N M r →
      muNorm (optPoly N M r) ≤ ENNReal.ofReal (C * √N) := by
  sorry

/-- **Theorem 1.8.** -/
theorem theorem1_8 {M : ℕ → ℕ} {r : ℕ → ℕ → ℕ} (h : IsAdmissibleFamily M r) :
    ∃ C : ℝ, 0 < C ∧ ∀ N ≥ 1, (optPoly N (M N) (r N)).natDegree = N ∧
      muNorm (optPoly N (M N) (r N)) ≤ ENNReal.ofReal (C * √N) := by
  sorry

/-- **Problem 1.2** (Remark 1.9): an explicit family of polynomials with `μ_norm(P_N) ≤ N` for all
large `N`. -/
theorem problem1_2 : ∃ N₀ : ℕ, ∀ N ≥ N₀,
    (optPoly N (explicitM N) (explicitR N)).natDegree = N ∧
      muNorm (optPoly N (explicitM N) (explicitR N)) ≤ N := by
  sorry

/-- The first terms of (8): `ℰ_N = κN² - ½ N log N + O(N)`. The upper bound comes from the
sets `𝒫_N`. -/
theorem abs_minEnergy_sub_le : ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ,
    |minEnergy N - (kappa * N ^ 2 - N / 2 * Real.log N)| ≤ K * N := by
  sorry

end OptimalCondition
