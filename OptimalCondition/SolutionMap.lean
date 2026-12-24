/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalCondition.Defs

/-!
# The solution map and the invariance of the Weyl norm (Section 1.1)

What the paper recalls in Section 1.1: the condition number as the norm of the derivative of the
solution map (quoted from Shub and Smale), the unitary invariance of the Weyl norm, and the Weyl
norm as an integral over the projective line.
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal Topology

namespace OptimalCondition

variable {N : ℕ}

/-- The norm of the restriction of a linear form `L` to the line `ζ^⊥`, which is spanned by
`ζ' = (conj ζ₁, -conj ζ₀)`, is `|L ζ'| / ‖ζ‖`. -/
theorem norm_comp_subtypeL_orthogonal (L : C2 →L[ℂ] ℂ) {ζ : C2} (hζ : ζ ≠ 0) :
    ‖L.comp (Submodule.span ℂ {ζ})ᗮ.subtypeL‖ =
      ‖L !₂[starRingEnd ℂ (ζ 1), -starRingEnd ℂ (ζ 0)]‖ / ‖ζ‖ := by
  sorry

/-- (2) **The solution map.** Let `ζ ≠ 0` be a zero of the polynomial with coefficients `a`, and
suppose that `Dg(ζ)` does not vanish on `ζ^⊥`. The points of the projective line near `ζ` are
represented by the vectors of `ζ + ζ^⊥`; in this chart the Fubini–Study norm at `ζ` is `‖w‖ / ‖ζ‖`.
There is a unique solution map `Sol` near `a`, it is differentiable, and the norm of its derivative,
multiplied by `‖g‖`, is `μ(g, ζ)`. -/
theorem exists_solutionMap (a : Fin (N + 1) → ℂ) {ζ : C2} (hζ : ζ ≠ 0)
    (hz : homEval a ζ = 0)
    (hD : (fderiv ℂ (homEval a) ζ).comp (Submodule.span ℂ {ζ})ᗮ.subtypeL ≠ 0) :
    ∃ (Sol : (Fin (N + 1) → ℂ) → C2) (L : (Fin (N + 1) → ℂ) →L[ℂ] C2),
      Sol a = ζ ∧ HasStrictFDerivAt Sol L a ∧
      (∀ᶠ b in 𝓝 a, homEval b (Sol b) = 0 ∧ Sol b - ζ ∈ (Submodule.span ℂ {ζ})ᗮ) ∧
      (∀ᶠ x : (Fin (N + 1) → ℂ) × C2 in 𝓝 (a, ζ), x.2 - ζ ∈ (Submodule.span ℂ {ζ})ᗮ →
        homEval x.1 x.2 = 0 → x.2 = Sol x.1) ∧
      condNumber a ζ = ENNReal.ofReal (weylNorm a) *
        ⨆ (b : Fin (N + 1) → ℂ) (_ : weylNorm b ≤ 1), ENNReal.ofReal (‖L b‖ / ‖ζ‖) := by
  sorry

/-- The Weyl norm is invariant under unitary changes of variables. -/
theorem weylNorm_comp_unitary (U : C2 ≃ₗᵢ[ℂ] C2) {a b : Fin (N + 1) → ℂ}
    (hab : ∀ ζ, homEval b ζ = homEval a (U ζ)) : weylNorm b = weylNorm a := by
  sorry

/-- The composition of a homogeneous polynomial with a linear map is a homogeneous polynomial. -/
theorem exists_homEval_comp (U : C2 →ₗ[ℂ] C2) (a : Fin (N + 1) → ℂ) :
    ∃ b : Fin (N + 1) → ℂ, ∀ ζ, homEval b ζ = homEval a (U ζ) := by
  sorry

/-- The Weyl norm as an integral over the projective line, in the affine chart `ζ = (z, 1)`, where
the volume form is `dA(z)/(1+|z|²)²`: `‖g‖² = (N+1)/π ∫ |g(ζ)|² / ‖ζ‖^{2N} dV(ζ)`. -/
theorem weylNorm_sq_eq_integral_plane (a : Fin (N + 1) → ℂ) :
    weylNorm a ^ 2 = (N + 1) / Real.pi *
      ∫ z : ℂ, ‖homEval a !₂[z, 1]‖ ^ 2 / ‖(!₂[z, 1] : C2)‖ ^ (2 * N) / (1 + ‖z‖ ^ 2) ^ 2 := by
  sorry

end OptimalCondition
