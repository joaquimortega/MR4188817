/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Definitions for "A sequence of polynomials with optimal condition number"

C. Beltrán, U. Etayo, J. Marzo, J. Ortega-Cerdà, *A sequence of polynomials with optimal condition
number*, J. Amer. Math. Soc. 34 (2021), 219–244.

* Section 1.1: bivariate homogeneous polynomials, the Weyl norm, the normalized condition number.
* Section 1.3: the stereographic projection, the measure `σ`, the logarithmic energy.
* Section 1.4: admissible integers and the polynomials `P_N` of Theorem 1.8.
* Section 4: the parallels and the point sets `𝒫_N`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal Polynomial

namespace OptimalCondition

/-! ### Condition number of polynomials -/

/-- The space `ℂ²` with its Hermitian norm. -/
abbrev C2 : Type := EuclideanSpace ℂ (Fin 2)

variable {N : ℕ}

/-- (1) The bivariate homogeneous polynomial `g(x, y) = ∑ᵢ aᵢ xⁱ y^{N-i}` with coefficients `a`. -/
def homEval (a : Fin (N + 1) → ℂ) (ζ : C2) : ℂ :=
  ∑ i : Fin (N + 1), a i * ζ 0 ^ (i : ℕ) * ζ 1 ^ (N - i)

/-- The Weyl norm `‖g‖ = (∑ᵢ (N choose i)⁻¹ |aᵢ|²)^{1/2}`. -/
def weylNorm (a : Fin (N + 1) → ℂ) : ℝ :=
  √(∑ i : Fin (N + 1), ((N.choose i : ℝ))⁻¹ * ‖a i‖ ^ 2)

/-- (2) The condition number `μ(g, ζ) = ‖g‖ ‖ζ‖^{N-1} |(Dg(ζ)|_{ζ^⊥})⁻¹|`. The space `ζ^⊥` has
dimension one, so the norm of the inverse is the inverse of the norm. If `g ≠ 0`,
the value is `∞` when the restriction of the derivative vanishes. -/
def condNumber (a : Fin (N + 1) → ℂ) (ζ : C2) : ℝ≥0∞ :=
  ENNReal.ofReal (weylNorm a * ‖ζ‖ ^ (N - 1)) /
    ENNReal.ofReal ‖(fderiv ℂ (homEval a) ζ).comp (Submodule.span ℂ {ζ})ᗮ.subtypeL‖

/-- (3) The normalized condition number `μ_norm(g, ζ) = √N μ(g, ζ)` at a zero `ζ`. -/
def condNormAt (a : Fin (N + 1) → ℂ) (ζ : C2) : ℝ≥0∞ :=
  ENNReal.ofReal √N * condNumber a ζ

/-- The normalized condition number `μ_norm(g)`, the maximum of `μ_norm(g, ζ)` over the zeros. -/
def condNorm (a : Fin (N + 1) → ℂ) : ℝ≥0∞ :=
  ⨆ (ζ : C2) (_ : ζ ≠ 0) (_ : homEval a ζ = 0), condNormAt a ζ

/-- The coefficients of the homogeneous counterpart of a polynomial in one variable. -/
def coeffs (P : ℂ[X]) : Fin (P.natDegree + 1) → ℂ := fun i ↦ P.coeff i

/-- `μ_norm(P, z) = μ_norm(g, (z, 1))`. -/
def muNormAt (P : ℂ[X]) (z : ℂ) : ℝ≥0∞ := condNormAt (coeffs P) !₂[z, 1]

/-- `μ_norm(P) = μ_norm(g)`. -/
def muNorm (P : ℂ[X]) : ℝ≥0∞ := condNorm (coeffs P)

/-! ### The sphere -/

/-- The space `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere `𝕊²` of `ℝ³`. -/
abbrev S2 : Type := sphere (0 : E3) 1

/-- The surface measure `σ` of `𝕊²`, normalized by `σ(𝕊²) = 1`. -/
def sigma : Measure S2 :=
  ((volume : Measure E3).toSphere univ)⁻¹ • (volume : Measure E3).toSphere

/-- The point `ẑ` of `𝕊²` given by the stereographic projection:
`ẑ = (z + z̄, (z - z̄)/i, |z|² - 1) / (1 + |z|²)`. -/
def stereo (z : ℂ) : S2 :=
  ⟨!₂[2 * z.re / (1 + ‖z‖ ^ 2), 2 * z.im / (1 + ‖z‖ ^ 2), (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2)], by
    have h : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Matrix.cons_val]
    field_simp
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring⟩

/-- The point `γ_h(θ) = (√(1-h²) cos θ, √(1-h²) sin θ, h)` of the parallel `Q_h`. -/
def gamma (h θ : ℝ) : E3 :=
  !₂[√(1 - h ^ 2) * Real.cos θ, √(1 - h ^ 2) * Real.sin θ, h]

/-- (9) The continuous logarithmic energy `κ = 1/2 - log 2`. -/
def kappa : ℝ := 1 / 2 - Real.log 2

/-- The logarithmic energy `ℰ(x₁, …, x_N) = ∑_{i ≠ j} log (1 / |xᵢ - xⱼ|)`. -/
def logEnergy (x : Fin N → S2) : ℝ :=
  ∑ i, ∑ j with j ≠ i, Real.log (1 / dist (x i) (x j))

/-- The minimal logarithmic energy `ℰ_N` of `N` (different) points of `𝕊²`. -/
def minEnergy (N : ℕ) : ℝ := sInf (logEnergy '' {x : Fin N → S2 | Function.Injective x})

/-! ### Admissible integers and the polynomials -/

/-- **Definition 1.6** for one `N`: the integers `M, r₁, …, r_M` are admissible with the constants
`C₁, C₂`. The values of `r` outside `{1, …, M}` play no role. -/
structure Admissible (C₁ C₂ : ℝ) (N M : ℕ) (r : ℕ → ℕ) : Prop where
  /-- There is at least one band. -/
  one_le : 1 ≤ M
  /-- `N = r_M + 2 (r₁ + ⋯ + r_{M-1})`. -/
  sum_eq : N = r M + 2 * ∑ j ∈ Finset.Icc 1 (M - 1), r j
  /-- `C₁ j ≤ r_j`. -/
  le_r : ∀ j ∈ Finset.Icc 1 M, C₁ * j ≤ r j
  /-- `r_j ≤ C₂ j`. -/
  r_le : ∀ j ∈ Finset.Icc 1 M, (r j : ℝ) ≤ C₂ * j

/-- **Definition 1.6**: admissible integers `M(N), r₁(N), …, r_{M(N)}(N)`, `N ≥ 1`. The constants
do not depend on `N`. -/
def IsAdmissibleFamily (M : ℕ → ℕ) (r : ℕ → ℕ → ℕ) : Prop :=
  ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ N ≥ 1, Admissible C₁ C₂ N (M N) (r N)

/-- The height `H_j = 1 - (2/N) ∑_{k ≤ j} r_k`. -/
def heightH (N : ℕ) (r : ℕ → ℕ) (j : ℕ) : ℝ :=
  1 - 2 / N * ∑ k ∈ Finset.Icc 1 j, (r k : ℝ)

/-- The height `h_j = 1 - (2/N) ∑_{k ≤ j-1} r_k - r_j/N`. -/
def heighth (N : ℕ) (r : ℕ → ℕ) (j : ℕ) : ℝ :=
  1 - 2 / N * ∑ k ∈ Finset.Icc 1 (j - 1), (r k : ℝ) - r j / N

/-- The function `ρ(x) = √((1-x)/(1+x))` of Theorem 1.8. -/
def rho (x : ℝ) : ℝ := √((1 - x) / (1 + x))

/-- The factor `(zⁿ - ρⁿ)(zⁿ - 1/ρⁿ)`, removed if `n = 0`. -/
def pairFactor (n : ℕ) (ρ : ℝ) : ℂ[X] :=
  if n = 0 then 1 else
    (Polynomial.X ^ n - Polynomial.C ((ρ : ℂ) ^ n)) *
      (Polynomial.X ^ n - Polynomial.C (1 / (ρ : ℂ) ^ n))

/-- The polynomial `P_N = P_N⁽¹⁾ P_N⁽²⁾ P_N⁽³⁾ P_N⁽⁴⁾` of Theorem 1.8, with `s_j = r_j / 6` and
`rem_j = r_j % 6`. The formula of the paper is for `M ≥ 2`; if `M = 1` there is only one parallel,
the equator, and the polynomial is `z^N - 1`. -/
def optPoly (N M : ℕ) (r : ℕ → ℕ) : ℂ[X] :=
  if M = 1 then Polynomial.X ^ N - 1 else
    ((Polynomial.X ^ (4 * (r M / 6) + r M % 6) - 1) * pairFactor (r 1) (rho (heighth N r 1))) *
      pairFactor (r 2 / 6) (rho (heightH N r 1)) *
      (∏ j ∈ Finset.Icc 2 (M - 1),
        pairFactor (4 * (r j / 6) + r j % 6) (rho (heighth N r j))) *
      ∏ j ∈ Finset.Icc 2 (M - 1),
        pairFactor (r j / 6 + r (j + 1) / 6) (rho (heightH N r j))

/-! ### The point sets -/

/-- The integers `r₁, …, r_{2M-1}`, with `r_{M+j} = r_{M-j}`. -/
def symmR (M : ℕ) (r : ℕ → ℕ) (j : ℕ) : ℕ := if j ≤ M then r j else r (2 * M - j)

/-- The integers `r̃_j / 6`, `1 ≤ j ≤ 2M-1`: the quotient of `r_j` by six, zero for the two polar
caps. -/
def sixth (M : ℕ) (r : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j = 1 ∨ j = 2 * M - 1 then 0 else symmR M r j / 6

/-- The number `4 r̃_j / 6 + rem_j` of points of the parallel `Q_{h_j}`; it is `r₁` for the two
polar caps. -/
def nMid (M : ℕ) (r : ℕ → ℕ) (j : ℕ) : ℕ :=
  4 * sixth M r j + (symmR M r j - 6 * sixth M r j)

/-- The number `(r̃_j + r̃_{j+1}) / 6` of points of the parallel `Q_{H_j}`. -/
def nEdge (M : ℕ) (r : ℕ → ℕ) (j : ℕ) : ℕ := sixth M r j + sixth M r (j + 1)

open Classical in
/-- `n` equidistributed points of the parallel `Q_h`, the first one with longitude `α`. -/
def circlePts (h : ℝ) (n : ℕ) (α : ℝ) : Finset E3 :=
  (Finset.range n).image fun i : ℕ ↦ gamma h (α + 2 * Real.pi * i / n)

open Classical in
/-- The set `𝒫_N` of Section 4. The longitudes `α_j`, `β_j` of the first point of each parallel are
arbitrary. -/
def points (N M : ℕ) (r : ℕ → ℕ) (α β : ℕ → ℝ) : Finset E3 :=
  ((Finset.Icc 1 (2 * M - 1)).biUnion fun j ↦
      circlePts (heighth N (symmR M r) j) (nMid M r j) (α j)) ∪
    (Finset.Icc 1 (2 * M - 2)).biUnion fun j ↦
      circlePts (heightH N (symmR M r) j) (nEdge M r j) (β j)

end OptimalCondition
