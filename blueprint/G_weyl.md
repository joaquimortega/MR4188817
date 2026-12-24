# G. Weyl norm and condition number — `Weyl`, `SolutionMap` (Sections 1.1, 1.3)
`N = natDegree P ≥ 1`, `a = coeffs P`, `g = homEval a`, `g(z,1) = P(z)`.

**(4).** `ζ = (z,1)`, `‖ζ‖² = 1+|z|²`. `ζ^⊥` is spanned by `ζ' = (1,-z̄)` (`⟨ζ,ζ'⟩ = z̄·1 + 1·(-z̄) = 0`), `‖ζ'‖ = ‖ζ‖`. `g` is a polynomial, `Dg(ζ)(w) = g_x w₀ + g_y w₁`. Euler: `z g_x + g_y = N g(ζ) = 0`, and `g_x(z,1) = P'(z)`. So `Dg(ζ)ζ' = g_x - z̄g_y = g_x(1+|z|²)`, and the norm of the restriction to the line `ζ^⊥` is `|Dg(ζ)ζ'|/‖ζ'‖ = |P'(z)|√(1+|z|²)`. Then `condNumber = ‖P‖(1+|z|²)^{(N-1)/2}/(|P'(z)|(1+|z|²)^{1/2})`.
The norm of the restriction of a linear form to `ζ^⊥` is the public lemma `norm_comp_subtypeL_orthogonal` of `SolutionMap`, which `Weyl` imports. Degree 0: both sides of (4) and of `muNorm_eq_iSup` are 0, because `√N = 0` (`P(z) = 0` gives `P = 0`). In `ℝ≥0∞`: `ofReal(x s)/ofReal(y s) = ofReal x/ofReal y` for `s > 0`.
**`muNorm_eq_iSup`.** A zero `(x,y) ≠ 0` of `g` has `y ≠ 0` (otherwise `g = a_N x^N ≠ 0`). `condNormAt a (λζ) = condNormAt a ζ` for `λ ≠ 0`: `‖λζ‖^{N-1} = |λ|^{N-1}‖ζ‖^{N-1}`, `Dg(λζ) = λ^{N-1}Dg(ζ)`, `(λζ)^⊥ = ζ^⊥`. So one can take `(x/y,1)`.
`muNormAt_eq_top_iff`: the numerator in (4) is positive (`P ≠ 0`) and finite.
**(5)**, first for each zero (`muNormAt_X_pow_sub_one`), then the maximum: the zeros have `|z| = 1`, `‖z^N-1‖_W = √2`, `|P'(z)| = N`: `√N·√2·2^{N/2-1}/N = 2^{N/2-1/2}/√N`.
**`weylNorm_sq_eq_integral`.** In the coordinates `q = γ_t(θ)` the integrand is `|∑a_i e^{iθ i}√((1+t)/2)^i√((1-t)/2)^{N-i}|²` (`(a+ib)/√(2(1-c)) = √(1-t²)e^{iθ}/√(2(1-t)) = √((1+t)/2)e^{iθ}`). The mean over `θ` is `∑|a_i|²((1+t)/2)^i((1-t)/2)^{N-i}` (orthogonality of the `e^{ikθ}`), and `½∫_{-1}^1((1+t)/2)^i((1-t)/2)^{N-i}dt = ∫_0^1s^i(1-s)^{N-i}ds = i!(N-i)!/(N+1)! = ((N+1)C(N,i))⁻¹` (Beta function: `Complex.betaIntegral`/`integral_pow_mul_one_sub_pow`-type lemma, or induction by parts). At the pole `t = 1` a null set.
**`norm_stereo_sub`**: square, `|ẑ-ŵ|² = 2-2⟨ẑ,ŵ⟩ = 4|z-w|²/((1+|z|²)(1+|w|²))`; polynomial identity in the real and imaginary parts. `stereo_injective` follows. `exists_stereo_eq`: `|z|² = (1-c²)/(1-c)² = (1+c)/(1-c)`.
**(6).** `P = ∏(X-z_j)`, monic of degree `N`. For `q = ẑ`: the integrand of the Weyl norm is `|P(z)|²/(1+|z|²)^N = ∏_j|z-z_j|²/(1+|z|²) = 4^{-N}∏_j|ẑ-ẑ_j|²(1+|z_j|²)`. So `‖P‖² = (N+1)4^{-N}∏_j(1+|z_j|²)∫∏_j|p-ẑ_j|²dσ` (every `p` except the north pole is a `ẑ`: `exists_stereo_eq`). `|P'(z_i)| = ∏_{j≠i}|z_i-z_j| = ∏_{j≠i}½|ẑ_i-ẑ_j|√(1+|z_i|²)√(1+|z_j|²)`. Put them in (4): the powers of 2 give `2^{-N}·2^{N-1} = ½`; the factors `√(1+|z_j|²)`, `j ≠ i`, cancel; the exponent of `1+|z_i|²` is `½ + (N/2-1) - (N-1)/2 = 0`. If a zero is repeated, both sides are `∞` (the numerator is positive).
**(7)**: `muNorm_eq_iSup`; the roots of `P` are the `z_i`.
`muNorm_C_mul`: `natDegree` and the roots do not change (careful with the dependent type of `coeffs`: use (4) and `muNorm_eq_iSup`, not the definition; degree 0 included, both sides are 0).

## `SolutionMap`
**`exists_solutionMap`** (quoted from Shub–Smale I). `ζ' = (ζ̄₁,-ζ̄₀)`, `ζ^⊥ = ℂζ'`. `Φ(b,s) = homEval b (ζ+sζ')` on `(Fin(N+1)→ℂ)×ℂ` is a polynomial, `Φ(a,0) = 0`, `∂_sΦ(a,0) = Dg(ζ)ζ' ≠ 0`. Implicit function theorem (`HasStrictFDerivAt.implicitFunctionOfProdDomain` or `ImplicitFunctionData`): `s(b)` with `Φ(b,s(b)) = 0`, unique near `(a,0)`, strictly differentiable with derivative `s'(a)(b) = -homEval b ζ/Dg(ζ)ζ'`. `Sol b = ζ+s(b)ζ'`, `L b = s'(a)(b)ζ'`, `‖L b‖/‖ζ‖ = |homEval b ζ|/|Dg(ζ)ζ'|`.
`sup_{‖b‖_W≤1}|homEval b ζ| = ‖ζ‖^N`: Cauchy–Schwarz with weights `C(N,i)`, `∑C(N,i)|ζ₀|^{2i}|ζ₁|^{2(N-i)} = ‖ζ‖^{2N}`; equality for `b_i = C(N,i)conj(ζ₀^iζ₁^{N-i})/‖ζ‖^N`. So the supremum is `‖ζ‖^N/|Dg(ζ)ζ'| = ‖ζ‖^{N-1}/‖Dg(ζ)|_{ζ^⊥}‖`.
In the paper the tangent space of `ℋ_N` has the Weyl norm; then the factor `‖g‖` in (2) is not there: it appears if the changes of `g` are measured relatively, `‖ġ‖/‖g‖` (the projective space of `ℋ_N`), as in Shub and Smale (NOTEBOOK).
**`weylNorm_comp_unitary`.** `J(a) = ∫_{ℂ²}|g(ζ)|²e^{-‖ζ‖²}dζ = π²N!‖g‖²`: monomials are orthogonal, `∫_ℂ|x|^{2i}e^{-|x|²} = πi!`. A unitary map preserves the volume of `ℂ²` and `‖ζ‖`. The volume of `C2 = EuclideanSpace ℂ (Fin 2)` as a real inner product space against the product `ℂ×ℂ`: `EuclideanSpace.volume_preserving_…`. **Recommended**, without integrals (there is no volume lemma for `EuclideanSpace ℂ (Fin 2)` in Mathlib): polarize; the Weyl inner product has the reproducing property `⟨K_w, b⟩ = homEval b w`, `K_w = ⟨w,·⟩^N`, `K_w∘U = K_{U⁻¹w}`; so `b ↦ b∘U` preserves `⟨K_w,K_{w'}⟩ = ⟨w',w⟩^N`, and the `K_w` span the space (dimension `N+1`: Vandermonde).
**`exists_homEval_comp`**: expand `(αx+βy)^i(γx+δy)^{N-i}`; or: `MvPolynomial` homogeneous of degree `N`. An induction-free way: the coefficients of the polynomial `∑a_i(αX+β)^i(γX+δ)^{N-i}` of degree `≤ N`, and homogeneity (`y ≠ 0`), then continuity for `y = 0`.
**`weylNorm_sq_eq_integral_plane`**: polar coordinates, orthogonality in the angle, `∫_0^∞ 2r^{2i+1}(1+r²)^{-N-2}dr = i!(N-i)!/(N+1)!`.

## Implementation notes
The written arguments are followed. Small differences:
* `exists_homEval_comp` uses the kernels too: `a = ∑ c_k K_{w_k}`, and then `b = ∑ c_k K_{U†w_k}`. That the kernels of `w_k = (1,k)`, `k ≤ N`, span the space is the invertibility of a Vandermonde matrix.
* `norm_stereo_sub` is computed with the three coordinates, not through `2 - 2⟨ẑ,ŵ⟩`.
* (6): no separate case for a repeated zero; numerator and denominator of (4) are those of (6) times the same positive constant.
* The radial integral of `weylNorm_sq_eq_integral_plane` is reduced to the Beta integral by `s = r²/(1+r²)`; both integral formulas are computed with lower integrals.
* Two public lemmas of `SolutionMap` are shared with `Weyl`: `integral_norm_sq_sum_exp` (mean over the angle) and `integral_pow_mul_one_sub_pow` (Beta integral).
* No general fact of another module was needed beyond the statements of `Sphere` (`lintegral_sigma`, `sigma_height_eq`).
