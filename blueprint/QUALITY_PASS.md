# Quality pass

All the modules of `OptimalCondition/` went through the Tau Ceti quality filters. `Defs.lean` and
the statements of the public theorems are unchanged. `scripts/check_statements.py statements-final`
reports only helper lemmas, which were private and are now public, or were private and are deleted.
`scripts/lbuild OptimalCondition` gives no warning and `#lint in OptimalCondition` passes.

## Q1. Library lemmas in place of our own

* `integral_pow_mul_one_sub_pow` is proved from `Complex.integral_pow_mul_one_sub_pow` (Tau Ceti).
* `integral_norm_sq_sum_exp` is proved from Parseval's identity for polynomials
  (`Polynomial.sum_sq_norm_coeff_eq_circleAverage`, Mathlib).
* The private mean of `log |z - a|` on a circle is replaced by
  `TauCeti.circleAverage_log_norm_sub_const_eq_log_max`.
* The private `integrable_sphere` and `sum_one_div_sq_le` are replaced by
  `Continuous.integrable_of_hasCompactSupport` and `sum_Ioo_inv_sq_le`.

Left:
* `SphereCoordinates` (vendored): no spherical coordinates of `ℝ³` were found in Mathlib, Tau Ceti
  or the toolkit.
* `map_inner_sigma`: Tau Ceti has `map_inner_uniformSphereMeasure` (and `sigma` is its
  `uniformSphereMeasure E3`), but with a Beta law whose conversion to Lebesgue measure uses a
  module that is not compiled. The present proof with a reflection is short.
* `sum_Icc_cast`, `sum_Icc_shift`, `prod_Icc_odd`, `prod_Icc_even`: a few lines each over Mathlib,
  in the form in which they are used.

## Q2. Lemmas proved twice

One public copy with a docstring:
* `Sphere`: `gamma_apply_two` (three copies and several inline proofs), `gamma_periodic`,
  `continuous_norm_sub_gamma`, `le_norm_sub_gamma_of_band`, `sum_sq_sphere`.
* `SolutionMap`: `homEval_smul`, `differentiable_homEval`, `hasDerivAt_homEval_line`,
  `weylNorm_sq`.
* `Configuration`: `six_mul_sixth_le`, `Admissible.heightH_last`, `Admissible.heightH_mem_Icc`,
  `mem_points_iff`; the private copy of `Admissible.heightH_symm` is deleted.
* `Energy`: `logEnergy_eq_sum_log_prod`, now also used in `Main`.

Left: the proofs of the midpoint, Simpson and corrected midpoint rules (`Quadrature`), and a few
statements of `Configuration` and `Bands`, start with the same lines of notation; a common lemma
would only move these lines.

## Q3. Hypotheses, unused lemmas, imports

* One unused private lemma (`rho_pos`) is deleted. The linters report no unused argument.
* No import could be removed. Eight `public import` became `import`.

Left: `Defs` imports all of `Mathlib`; it is the file of the definitions and was not touched.

## Q4. Long declarations and readability

No declaration has more than 100 lines. The two that had were shortened with the named steps
`abs_sum_erase_parIndex_le` (the parallels other than the closest one) and
`inv_sigma_real_band_le` (with `le_norm_sub_gamma_of_band`).

Left: `lemma6_3` (99 lines with its docstring) and `exists_abs_bandError_le` (96) follow the steps
of the paper in order and use many local quantities.

## Q5. Names and docstrings

Module docstrings of `Atomization`, `BandsToParallels`, `PointsToParallel`, `Far` and `Main` now
describe the content; references to working notes are removed. Every public declaration has a
docstring.

Left: the names of the theorems of the paper and of the public helpers that existed before; short
private helpers without docstring.

## Q6. Blueprint

The table and the diagram of `README.md` (module `SphereCoordinates`, present imports) and the
implementation notes of `B`, `C`, `E`, `F`, `G` are updated.

## Candidates for the library

General facts that other papers may use. The files are in `OptimalCondition/`.

| Name | File | Statement |
|---|---|---|
| `midpoint_rule` | `Quadrature` | `f ∈ C²[a,b]`, `\|f''\| ≤ K`: `\|∫f - (b-a) f((a+b)/2)\| ≤ (b-a)³K/24` |
| `simpson_rule` | `Quadrature` | `f ∈ C⁴`, `\|f⁽⁴⁾\| ≤ K`: error of Simpson's rule `≤ (b-a)⁵K/2880` |
| `corrected_midpoint_rule` | `Quadrature` | `f ∈ C³`, `\|f'''\| ≤ K`: `\|∫f - (b-a) f(m) - (b-a)²/24 ∫f''\| ≤ (b-a)⁴K/64` |
| `lintegral_toSphere_sphPt` | `SphereCoordinates` | `∫⁻` over `𝕊²` in spherical coordinates, with the weight `sin θ` |
| `lintegral_sigma`, `setIntegral_band` | `Sphere` | integrals on `𝕊²` and on bands in cylindrical coordinates (height, longitude) |
| `integral_inner_sigma` | `Sphere` | `∫ g(⟨p,q⟩) dσ(q) = ½ ∫_{-1}^{1} g` (Archimedes) |
| `norm_comp_subtypeL_orthogonal` | `SolutionMap` | norm of a linear form of `ℂ²` on `ζ^⊥` |
| `integral_inv_sq_add_sq_sub_cos` (private) | `Parallel` | `0 ≤ a < b`: `∫_0^{2π} (a²+b²-2ab cos t)⁻¹ = 2π/(b²-a²)` |
| `sum_integral_arcs` (private) | `PointsToParallel` | the integrals of a periodic function over `A` adjacent arcs add up to the integral over a period |
| `le_mul_mean_and_mean_le_mul` (private) | `PointsToParallel` | if `x` and `J t` are comparable for all `t ∈ [a,b]`, so are `x` and the mean of `J` |
| `abs_sub_average_le` (private) | `Bands` | `\|x - f t\| ≤ C` on `[a,b]` implies `\|x - mean f\| ≤ C` |
| `abs_log_sub_log_le` (private) | `Bands` | `d ≤ x, y`: `\|log x - log y\| ≤ \|x-y\|/d` |
| `sum_inv_sq_cyclic_le` (private) | `Near` | `∑_{i ≠ i₀ (mod A)} dist_cyc(i,i₀)⁻² ≤ 4` |
