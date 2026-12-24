# E. From points to parallels — `PointsToParallel`, `Near`, `Far` (Lemmas 5.2, 6.3, 6.4, 6.5)
Notation: `g(θ) = |p-γ_h(θ)|`, `F = log g`, `θ_i = α + 2πi/A`, `I_i = [θ_i-π/A, θ_i+π/A]`, `u = √(1-c²)`, `v = √(1-h²) > 0`, `D = parDist c h = min g`. `A f_p(h) = (A/2π)∑_i∫_{I_i}F` (periodicity; the intervals are adjacent).
`|γ_h(θ)-γ_h(θ')| ≤ v|θ-θ'|`, so `g` varies at most `πv/A` between a point of `I_i` and `θ_i`, `2πv/A` in `I_i`.

## Lemma 5.2, first part
`g ≥ δv/A > 0`, so `F` is smooth and `∫_0^{2π}F'' = 0` (`F'` is periodic). Lemma A.2 in each `I_i` (length `2π/A`), multiplied by `A/2π`:
`|F(θ_i) - (A/2π)∫_{I_i}F + (π/(12A))∫_{I_i}F''| ≤ (A/2π)(2π/A)⁴/64 · sup_{I_i}|F'''| ≤ K A⁻³ sup_{I_i}(v/g + R/g³)`, `R = bigR c h`, by Lemma 5.1. The terms with `F''` have the same coefficient in all the intervals, and add up to zero.
In `I_i`: `max g ≤ min g + 2πv/A ≤ (1+2π/δ) min g`. So `sup_{I_i}(v/g+R/g³) ≤ (1+2π/δ)³ (A/2π)∫_{I_i}(v/g+R/g³)`. Sum: `K A⁻²∫_0^{2π}(v/g + R/g³)`. `iteratedDerivWithin` is `iteratedDeriv` because `F` is smooth.

## Lemma 5.2, second part
`q = γ_t(θ)` in the band, `q' = γ_h(θ)`: `|q-q'| = D(t,h) ≤ 2|t-h|/v ≤ 2(b-a)/v ≤ 2K₀v/A` (`parDist_mul_le`; the paper uses Lemma 4.1). `q'` is in the band. Then `|p-q| ≤ |p-q'| + 2K₀v/A ≤ (1+2K₀/δ)|p-q'|` and the same with `q, q'` exchanged. By `setIntegral_band` and `σ(B) = (b-a)/2`: `σ(B)⁻¹∫_B|p-q|^{-s} = (2π(b-a))⁻¹∫_a^b∫_0^{2π}|p-γ_t(θ)|^{-s}dθdt`, and each inner integral is comparable with `∫|p-γ_h(θ)|^{-s}dθ`, constant `(1+2K₀/δ)^s`. Integrability: `|p-q| ≥ δv/A` in the band, bounded continuous function.

## Lemma 6.4
From `√N v ≤ KA` one has `v/A ≤ K/√N`, so `g ≥ (δ/K)(v/A)`: first part of Lemma 5.2 with `δ/K`. (The upper bound of `A` is not needed.) It remains to bound `A⁻²(v∮1/g + R∮1/g³)`:
`A⁻²v∮1/g ≤ A⁻²v·2π√N/δ ≤ 2πK/(δA)`. `A⁻²R∮1/g³ ≤ A⁻²v²(6u+8v)(√N/δ)∮1/g²`, `∮1/g² = π/|h-c|` (Lemma 5.4; `h ≠ c` because `D ≥ δ/√N > 0`), `|h-c| ≥ D(u+v)/2 ≥ δ(u+v)/(2√N)` (`parDist_mul_le`), and `v²/A² ≤ K²/N`: the product is at most `(K²/N)·8(u+v)·(√N/δ)·2π√N/(δ(u+v)) = 16πK²/δ²`.

## Lemma 6.3
**Almost everywhere.** `p` can be in `Q_h`; then `g(θ) = 0` at one `θ` modulo `2π`, and there `log(√N g) = 0` in Lean. The inequalities and identities for the logarithm in 3, 4 and 6 are for `sin((φ-θ)/2) ≠ 0`; the other `θ` are countable: use `intervalIntegral.integral_mono_ae`, `integral_congr_ae`.
Hypotheses: `A/K ≤ √N v ≤ KA`, `D ≤ K/√N`, `q_i = γ_h(θ_i)`, `q_{i₀}` closest to `p`. `p = γ_c(φ)`. Let `k(i) = min(|i-i₀|, A-|i-i₀|)` be the cyclic distance.
1. `|p-q_i| ≥ ½|q_i-q_{i₀}| = v|sin(π(i-i₀)/A)| ≥ 2v k(i)/A ≥ 2k(i)/(K√N)` (`|q_i-q_{i₀}| ≤ |q_i-p|+|p-q_{i₀}| ≤ 2|p-q_i|`; Jordan's inequality).
2. `|p-q_i| ≤ |p-γ_h(φ)| + |γ_h(φ)-q_{i₀}| + |q_{i₀}-q_i|`, with `|p-γ_h(φ)| = D`. Some `q_j` has `|γ_h(φ)-q_j| ≤ πv/A ≤ πK/√N`, so `|p-q_{i₀}| ≤ (1+π)K/√N` and `|p-q_i| ≤ (1+π)K/√N + 2πk(i)K/√N`.
3. **(27), for every `i`**: `|(A/2π)∫_{I_i}log(√N g)| ≤ K'(1+k(i))`. Upper bound of the logarithm: `√N g ≤ K'(1+k(i))` by 2. Lower bound: for all `θ`, `|γ_h(φ)-γ_h(θ)| ≤ |γ_h(φ)-p|+|p-γ_h(θ)| = D + g ≤ 2g`; so `√N g ≥ √N v|sin((φ-θ)/2)| ≥ (A/K)|sin((φ-θ)/2)|`. And for every interval `I` of length `2π/A` and every `φ`:
   `(A/2π)∫_I log⁻(A|sin((φ-θ)/2)|)dθ ≤ K'` (**S**).
   Proof of (S): by periodicity `I ⊂ [φ-2π, φ+2π]`; there `|sin(x/2)| ≥ min_{k=-1,0,1}|x-2πk|/π`, so `log⁻(A|sin(x/2)|) ≤ ∑_k log⁻(A|x-2πk|/π)`, and `∫_ℝ log⁻(A|x|/π)dx = 2π/A`. Total at most `3`.
   This replaces the maximum principle for the Laplace–Beltrami operator (p. 236) and the range of `-log(1-cos θ) ≤ log(4/θ²)`, which is `|θ| ≤ π/2`: it does not cover `c_ℓ = 1` (NOTEBOOK).
4. **Points with `k(i) ≤ k₀`**, `i ≠ i₀`, where `k₀ = ⌈πK²⌉`: at most `2k₀`. By 1, 2 and 3: `|log(√N|p-q_i|)| ≤ K'` (`k(i) ≥ 1`) and `|(A/2π)∫_{I_i}log(√N g)| ≤ K'`; so `|log|p-q_i| - (A/2π)∫_{I_i}F| ≤ 2K'`.
5. **Points with `k(i) > k₀`**: `|q_i-γ_h(θ)| ≤ πv/A ≤ πK/√N ≤ ½|p-q_i|` for `θ ∈ I_i`, so `g ≥ ½|p-q_i| ≥ k(i)/(K√N)` there. Midpoint rule (Lemma A.1): `|F(θ_i)-(A/2π)∫_{I_i}F| ≤ (A/2π)(2π/A)³/24·sup|F''|`, `|F''| ≤ (uv+2v²)/g²` (`abs_iteratedDeriv_two_le`), `u ≤ v+D ≤ v+K/√N ≤ (1+K²)v` (`abs_sqrt_sub_sqrt_le`; `1/√N ≤ Kv/A ≤ Kv`). So it is at most `K'A⁻²v²N/k(i)² ≤ K''/k(i)²`. Each value of `k` is taken at most twice: the sum is at most `4K''`.
6. `∑_{i≠i₀}log|p-q_i| - Af_p(h) - ½log N = ∑_{i≠i₀}[log|p-q_i|-(A/2π)∫_{I_i}F] - (A/2π)∫_{I_{i₀}}log(√N g)`; use 4, 5, and 3 with `i = i₀`.
The paper divides the points with the condition `dist(p,γ(I_j)) ≥ 1/√N`; here with `k(i) > k₀`: the number of the points near `p` has to be bounded (the paper does not say it, NOTEBOOK).

## Lemma 6.5
`p ∈ B_ℓ`, `j ∈ [1,2M-2]`, `|j-ℓ| ≥ 2`; `x` is `h_j` or `H_j`, `A` the number of points (`A = 0`: the term is zero). Always use the band `B_j = [H_j,H_{j-1}]`, which contains both parallels. `m = j*`. By `C_configuration`: `A ≍ m`, `R_j ≍ m`, `1-x² ≍ m²/N`; `|p-q| ≥ δ/√N` for `q ∈ B_j` (`exists_separation_bands`), and `δ/√N ≥ δ'√(1-x²)/A`; the height of the band is `2R_j/N ≤ K₀(1-x²)/A`. So Lemma 5.2 (both parts, `s = 1, 3`, `σ(B_j) = R_j/N`), with `v² = 1-x²`:
`|D_j| ≤ K A⁻²(N/R_j)[v∫_{B_j}|p-q|⁻¹ + (6uv²+8v³)∫_{B_j}|p-q|⁻³] ≤ K∫_{B_j}[√N m⁻²|p-q|⁻¹ + (u/m + 1/√N)|p-q|⁻³]dσ(q)`.
These are the sums `T₁, T₂, T₃` of the paper. For `q ∈ B_j` with height `t` let `w = √(1-t²)`: `w ≤ Km/√N` (`1-t² ≤ 1-min(|H_{j-1}|,|H_j|)² ≤ Km²/N`; if `j = M` use `N ≤ C₂M²`). Put `a(q) = min(1, 1/(√N w))`: then `1/m ≤ K a(q)`. And `u ≤ w + |p-q|` (`abs_sqrt_sub_sqrt_le`, `parDist_le`), so `u/m ≤ w/m + |p-q|/m ≤ K/√N + K a|p-q|`. With `b = 1/(√N|p-q|)`:
`|D_j| ≤ K∫_{B_j}N(a²b + ab² + b³)dσ ≤ 3K∫_{B_j}N(a³+b³)dσ` (`xy² ≤ x³+y³` for `x,y ≥ 0`).
(The paper divides `q` near and far from the poles, and uses Hölder's inequality; here the truncated function `a` and Young's inequality do the same. In the paper the two cases `|p-e₃| ≤ |q-e₃|` and `|p+e₃| ≤ |q+e₃|` are interchanged, NOTEBOOK.)
Sum over `j`: the bands have disjoint interiors, and the circles are null sets (`sigma_height_eq`): it is at most `3K N∫_{|p-q| ≥ δ/√N}(a³+b³)dσ`.
`N∫b³ = N^{-1/2}∫_{|p-q| ≥ δ/√N}|p-q|⁻³ ≤ 1/δ` (`setIntegral_norm_sub_rpow_neg_three_le`).
`N∫a³dσ = (N/2)∫_{-1}^1 min(1,(N(1-t²))^{-3/2})dt ≤ N∫_0^1 min(1,(N(1-t))^{-3/2})dt ≤ ∫_0^∞min(1,s^{-3/2})ds = 3` (`1-t² ≥ 1-t` for `t ≥ 0`; `integral_inner_sigma` with `p = e₃`, or `setIntegral_band`).
In Lean the function `a` can have any value at the poles, a null set (`1/0 = 0`); define it as `if √N w ≤ 1 then 1 else 1/(√N w)`.

## Implementation notes
The argument is the one above, with these technical changes.
* Lemma 5.2, second part: the integral over `γ_t` is made continuous in `t` with the kernel `1/max(|p-q|, δv/A)^s`, which agrees with `|p-q|^{-s}` in the band.
* Lemma 6.3, (S): the statement proved is that there is an integrable majorant `G` of the negative part on the arc with `∫G ≤ 6π/A`.
* Lemma 6.3, step 4: the near points are not counted. Their error `≤ E` is bounded by `E (πK²)²/k²`, so all the points `i ≠ i₀` are summed with `∑ 1/k² ≤ 4`.
* Lemma 6.5: `N∫a³ ≤ 3` is computed by splitting `[0,1]` at `1 - 1/N`. The sum over the bands uses that almost every point is in at most one band.
* The bound of a distance on a parallel by the distance to a band is `le_norm_sub_gamma_of_band` (`Sphere`).
