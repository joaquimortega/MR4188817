/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalCondition.SolutionMap
public import OptimalCondition.Sphere

/-!
# The Weyl norm and the condition number of polynomials in one variable (Sections 1.1 and 1.3)

The formulas (4), (5), (6) and (7) of the paper, and the Weyl norm as an integral over the sphere.
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal Polynomial

namespace OptimalCondition

/-- (4) `μ_norm(P, z) = √N ‖P‖ (1 + |z|²)^{N/2-1} / |P'(z)|`, for a zero `z` of `P`. -/
theorem muNormAt_eq {P : ℂ[X]} {z : ℂ} (hz : P.eval z = 0) :
    muNormAt P z =
      ENNReal.ofReal (√P.natDegree * weylNorm (coeffs P) *
        (1 + ‖z‖ ^ 2) ^ ((P.natDegree : ℝ) / 2 - 1)) /
        ENNReal.ofReal ‖P.derivative.eval z‖ := by
  sorry

/-- `μ_norm(P)` is the maximum of `μ_norm(P, z)` over the zeros of `P`. -/
theorem muNorm_eq_iSup (P : ℂ[X]) :
    muNorm P = ⨆ z ∈ P.roots.toFinset, muNormAt P z := by
  sorry

/-- `μ_norm(P, z) = ∞` if and only if `z` is a multiple zero. -/
theorem muNormAt_eq_top_iff {P : ℂ[X]} (hP : P ≠ 0) {z : ℂ} (hz : P.eval z = 0) :
    muNormAt P z = ∞ ↔ P.derivative.eval z = 0 := by
  sorry

/-- (5) The condition number of `z^N - 1` is the same at all the zeros. -/
theorem muNormAt_X_pow_sub_one {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : z ^ N = 1) :
    muNormAt (Polynomial.X ^ N - 1) z =
      ENNReal.ofReal ((2 : ℝ) ^ ((N : ℝ) / 2 - 1 / 2) / √N) := by
  sorry

/-- (5) The condition number of `z^N - 1`. -/
theorem muNorm_X_pow_sub_one {N : ℕ} (hN : 1 ≤ N) :
    muNorm (Polynomial.X ^ N - 1) =
      ENNReal.ofReal ((2 : ℝ) ^ ((N : ℝ) / 2 - 1 / 2) / √N) := by
  sorry

/-- The Weyl norm as an integral over the sphere: `‖P‖² = (N+1) ∫ |P(z)|² / (1+|z|²)^N dσ(ẑ)`. The
integrand is written in terms of the coordinates `q = (a, b, c)`: if `q = ẑ`, then
`(a + ib)/2 = z/(1+|z|²)` and `(1 - c)/2 = 1/(1+|z|²)`, so `q ↦ g((a+ib)/√(2(1-c)), √((1-c)/2))`. -/
theorem weylNorm_sq_eq_integral {N : ℕ} (a : Fin (N + 1) → ℂ) :
    weylNorm a ^ 2 = (N + 1) * ∫ q : S2,
      ‖homEval a !₂[(((q : E3) 0 : ℂ) + (q : E3) 1 * Complex.I) / (√(2 * (1 - (q : E3) 2)) : ℝ),
        ((√((1 - (q : E3) 2) / 2) : ℝ) : ℂ)]‖ ^ 2 ∂sigma := by
  sorry

/-- The chordal distance: `|ẑ - ŵ| = 2|z - w| / (√(1+|z|²) √(1+|w|²))`. -/
theorem norm_stereo_sub (z w : ℂ) :
    ‖(stereo z : E3) - stereo w‖ = 2 * ‖z - w‖ / (√(1 + ‖z‖ ^ 2) * √(1 + ‖w‖ ^ 2)) := by
  sorry

/-- The stereographic projection is injective. -/
theorem stereo_injective : Function.Injective stereo := by
  sorry

/-- The points of the sphere different from the north pole are images of complex numbers, given by
`z = (a + ib)/(1 - c)`. -/
theorem exists_stereo_eq (p : S2) (hp : (p : E3) 2 ≠ 1) :
    stereo ((((p : E3) 0 : ℂ) + (p : E3) 1 * Complex.I) / ((1 - (p : E3) 2 : ℝ) : ℂ)) = p := by
  sorry

/-- (6), Proposition 2 of Shub and Smale, for `P(z) = ∏ᵢ (z - zᵢ)`:
`μ_norm(P, zᵢ) = ½ √(N(N+1)) (∫ ∏ⱼ |p - ẑⱼ|² dσ(p))^{1/2} / ∏_{j ≠ i} |ẑᵢ - ẑⱼ|`. -/
theorem muNormAt_prod {N : ℕ} (z : Fin N → ℂ) (i : Fin N) :
    muNormAt (∏ j, (Polynomial.X - Polynomial.C (z j))) (z i) =
      ENNReal.ofReal (1 / 2 * √(N * (N + 1)) *
        √(∫ p : S2, ∏ j, ‖(p : E3) - stereo (z j)‖ ^ 2 ∂sigma)) /
        ENNReal.ofReal (∏ j with j ≠ i, ‖(stereo (z i) : E3) - stereo (z j)‖) := by
  sorry

/-- (7) The formula for `μ_norm(P)`. -/
theorem muNorm_prod {N : ℕ} (z : Fin N → ℂ) :
    muNorm (∏ j, (Polynomial.X - Polynomial.C (z j))) =
      ⨆ i, ENNReal.ofReal (1 / 2 * √(N * (N + 1)) *
        √(∫ p : S2, ∏ j, ‖(p : E3) - stereo (z j)‖ ^ 2 ∂sigma)) /
        ENNReal.ofReal (∏ j with j ≠ i, ‖(stereo (z i) : E3) - stereo (z j)‖) := by
  sorry

/-- The condition number does not change if the polynomial is multiplied by a constant. -/
theorem muNorm_C_mul {P : ℂ[X]} {c : ℂ} (hc : c ≠ 0) :
    muNorm (Polynomial.C c * P) = muNorm P := by
  sorry

end OptimalCondition
