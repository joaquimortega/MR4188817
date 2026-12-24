# B. The sphere and its parallels — `SphereCoordinates`, `Sphere`, `Parallel`

## `Sphere`
**Cylindrical coordinates** (`lintegral_sigma`). `../MR2726443/FeketeSphere/SphereTwo/Coordinates.lean` proves `∫ g dσ_surface = ∫_{-π}^{π}∫_0^π g(sphPt φ θ) sin θ dθ dφ` for `toSphere` (`lintegral_surface_two`) and the area `4π`. Copy only `sphPt`, `lintegral_three`, `lintegral_plane`, `lintegral_halfPlane`, `lintegral_eq_lintegral_sphPt`, `lintegral_surface_two` (the file itself imports a long chain, `FeketeSphere.CapMeasure`) and `measurePreserving_sphereMap` of `Sphere/Surface.lean`, to `OptimalCondition/SphereCoordinates.lean`, with `TauCeti.MeasureTheory.Constructions.HaarToSphere` as import and `volume.toSphere` in place of `surface 2`; provenance line, `VENDORED.md`, then substitute `t = cos θ` (`lintegral_image_eq_lintegral_abs_deriv_mul` on `Ioo 0 π`, `cos` is injective with derivative `-sin θ`, `√(1-t²) = sin θ`), and shift the longitude by the period (`f(gamma t ·)` is `2π`-periodic). Tonelli to exchange `φ` and `t` (measurability from `continuous_gamma`).
`exists_eq_gamma`: `a² + b² = 1 - c²`; write `a + ib = |a+ib| e^{iφ}` (`Complex.arg`, shifted to `[0,2π)`).
`setIntegral_band`: `f 1_{t ∈ [a,b]}`; positive and negative parts, or `integral_prod` for the image measure: from `lintegral_sigma` the map `(t,θ) ↦ gamma t θ` pushes `(4π)⁻¹ dt dθ` on `(-1,1]×(0,2π]` to `σ` (as measures of `E3`). This form of the statement is the most useful one: prove it as a private lemma and deduce everything (integrability included) from `integral_map`, `integrable_map_measure`.
`sigma_real_band`: `f = 1`. `sigma_height_eq`: the band `[a,a]` if `|a| ≤ 1`, empty otherwise.

**Rotations** (`map_inner_sigma`). For `p = e₃`, `⟨e₃,q⟩ = q₂` and the previous formula gives `½ dt`. In general let `T` be the reflection that exchanges `p` and `e₃` (`Submodule.reflection_sub`, both have norm 1); `T` preserves `σ` (`LinearIsometryEquiv.map_toSphere` of Tau Ceti, see `measurePreserving_sphereMap` in `../MR2726443/FeketeSphere/Sphere/Surface.lean`), and `⟨p, q⟩ = ⟨e₃, Tq⟩`.
`integral_inner_sigma`: `integral_map`; `Ioc` against `Icc` is a null set.
`norm_sub_sq_sphere`: `norm_sub_sq_real`.
`integral_log_norm_sub`: `log|p-q| = ½ log(2-2⟨p,q⟩)`, so the integral is `¼∫_{-1}^1 log(2-2t)dt = ⅛∫_0^4 log s ds = ⅛(4 log 4 - 4) = log 2 - ½` (`integral_log`). Integrability: `intervalIntegrable_log'` composed with an affine map, and `integrable_map_measure`.
`integral_integral_log`: `log x⁻¹ = -log x`, `σ` is a probability; `log 2 > ½` (`Real.log_two_gt_d9`).
`setIntegral_norm_sub_rpow_neg_three_le`: `g(t) = 1_{2-2t ≥ δ²}(2-2t)^{-3/2}`; `½∫_{-1}^{1-δ²/2}(2-2t)^{-3/2}dt = ½(1/δ - ½) ≤ 1/δ` if `δ ≤ 2`; if `δ > 2` the set is empty. (Derivative of `(2-2t)^{-1/2}` is `(2-2t)^{-3/2}`.)

## `Parallel`: distances (Lemma 4.1)
`norm_gamma_sub_sq`: `|γ_c(φ)-γ_h(θ)|² = 2 - 2⟨·,·⟩`, `⟨γ_c(φ),γ_h(θ)⟩ = uv cos(φ-θ) + ch`. With `cos x = 1 - 2 sin²(x/2)` one gets `norm_gamma_sub_sq'`; `D² = 2 - 2hc - 2uv ≥ 0` because `(hc+uv)² ≤ (h²+v²)(c²+u²) = 1`. `norm_gamma_sub_same`: `D = 0` for `c = h`.
**The identity**: `(1-hc-uv)(1-hc+uv) = (1-hc)² - (1-c²)(1-h²) = (h-c)²`, i.e. `D²(1 - hc + uv) = 2(h-c)²`. (*)
* `parDist_mul_le`: `(u+v)² = 2 - h² - c² + 2uv ≤ 2(1-hc+uv)` because `2hc ≤ h²+c²`. So `D²(u+v)² ≤ 4(h-c)²`.
* `abs_sub_le_parDist_mul`: `uv ≤ 1-hc`, so by (*) `2(h-c)² ≤ 2D²(1-hc)`.
* `abs_sqrt_sub_sqrt_le`: `D² = (u-v)² + (h-c)²`.
* `parDist_mono`: put `t = cos a`, … (`Real.arccos`): `D(cos a, cos b)² = 2 - 2cos(a-b)`, and `0 ≤ |a_y - a_x| ≤ |a_c - a_t| ≤ π`; `cos` decreases on `[0,π]`.
* `lemma4_1`: upper bound: `D ≤ 2|h-c|/(u+v) ≤ 2|h-c|/v`. Lower bound: `|h-c| ≤ D√(1-hc)`; if `hc ≥ 0`, `|h| ≤ |c|` gives `hc ≥ h²`, `1-hc ≤ v²`. If `hc < 0`: `|h|+|c| ≤ 1/4`, so `1-hc ≤ 2` and `v² ≥ 15/16`. Third claim: `u ≤ v`. (The paper uses the arc sine and the mean value theorem; the identity (*) replaces it, and gives inequalities without the condition `|h-c| ≤ 1/4`, which are needed. NOTEBOOK S-entry.)

## `Parallel`: Lemmas 5.3, 5.4
Let `p = γ_c(φ)`. Put `α = √((1+h)(1-c))`, `β = √((1-h)(1+c))`. Then `α²+β² = 2-2hc`, `αβ = uv`, so `|p-γ_h(θ)| = |α - β e^{i(θ-φ)}|`, and `α²-β² = 2(h-c)`, `max(α²,β²) = 1-hc+|h-c|`.
**`lemma5_3`** (the paper quotes 4.224.9 of Gradshteyn–Ryzhik): the mean value over the period of `log|α - βe^{iθ}|` is `log max(α,β)`: `circleAverage_log_norm_sub_const_eq_log_radius_add_posLog` (Mathlib, `Analysis/SpecialFunctions/Integrals/PosLog.lean`; if `β ≠ 0`: circle of radius `β`, point `α`; if `β = 0` the function is constant). If `α=β=0` both sides are `½ log 0 = 0`.
Integrability: `circleIntegrable_log_norm_sub…`/`MeromorphicOn.circleIntegrable_log_norm`; on `[a,b]` any interval, by periodicity (`Function.Periodic.intervalIntegrable`).
`lemma5_3_of_le`, `_of_ge`: `log` of the product, factors positive.
**`lemma5_4`** (3.661.4): `α ≠ β`; the Poisson kernel: mean value of `1/|α-βe^{iθ}|²` is `1/|α²-β²| = 1/(2|h-c|)`. Mathlib: `DiffContOnCl.circleAverage_poissonKernel_smul` with the constant function 1 (radius the larger one; `|α-βe^{iθ}| = |β-αe^{-iθ}|` exchanges the two).

## `Parallel`: derivatives (Lemma 5.1)
`F(θ) = ½ log G(θ)`, `G(θ) = |p-γ(θ)|² = (2-2hc) - 2uv cos(φ-θ) > 0` near `θ`. `G' = -2⟨p,γ'⟩`, `⟨p,γ'(θ)⟩ = uv sin(φ-θ)`, `⟨p,γ''⟩ = -uv cos(φ-θ)`, `γ''' = -γ'`.
`F'' = -⟨p,γ''⟩/G - 2⟨p,γ'⟩²/G²`, `F''' = -⟨p,γ'''⟩/G - 6⟨p,γ''⟩⟨p,γ'⟩/G² - 8⟨p,γ'⟩³/G³`.
Bounds: (15) `|⟨p,γ'⟩| ≤ v√G`: `⟨p,γ'⟩² = v²·u² sin²(φ-θ)` and `u²sin²(φ-θ) ≤ 1 - ⟨p,γ⟩² ≤ 2 - 2⟨p,γ⟩ = G`. (Paper: Cauchy–Schwarz with `p - ⟨p,γ⟩γ`. Directly: `1-⟨p,γ⟩² - u²sin² = (cv - hu cos(φ-θ))² ≥ 0`.) (16) `|⟨p,γ''⟩| ≤ uv`.
So `|F''| ≤ uv/G + 2v²/G`, and `|F'''| ≤ v/√G + 6uv·v/G^{3/2} + 8v³/G^{3/2}`. `iteratedDeriv` at `θ`: the formulas hold in a neighbourhood of `θ` (`G > 0` is open; `Filter.EventuallyEq.deriv`).
In Lean it is easier to compute with the real functions `G`, `sin`, `cos` than with the vector `γ`.

## Implementation notes (`Sphere`)
* `OptimalCondition/SphereCoordinates.lean` is the copy of the spherical coordinates (see `VENDORED.md`).
* In `lintegral_sigma` the longitude is shifted from `(-π, π)` to `(0, 2π]` with `IsAddFundamentalDomain.setLIntegral_eq`.
* `σ(𝕊²)` is normalized with `Measure.toSphere_apply_univ` and the volume of the ball, not with the area from the coordinates.
* Lemma 5.3 uses `TauCeti.circleAverage_log_norm_sub_const_eq_log_max` for the mean of `log |z - a|` on a circle.
* `Sphere` holds the facts on `gamma` used by the later modules: `gamma_apply_two`, `gamma_periodic`, `continuous_norm_sub_gamma`, `le_norm_sub_gamma_of_band`, and `sum_sq_sphere`.
* `setIntegral_band` uses the private lemma `map_val_sigma` (`σ`, seen in `ℝ³`, is the image of `dt dθ / 4π`) and `integral_prod`.
