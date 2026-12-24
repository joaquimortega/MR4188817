# D. Parallels and bands — `Bands`, `BandsToParallels` (Lemmas 5.5, 5.6, 6.2, Proposition 6.1)
`f(t) = meanLog p t`, `c` the height of `p`. By Lemma 5.3 `f(t) = ½(log(1+t)+log(1-c))` for `t ≥ c`, `f(t) = ½(log(1-t)+log(1+c))` for `t ≤ c` (heights in the open interval `(-1,1)`).

`intervalIntegrable_meanLog`: the formula `½ log(1-tc+|t-c|)`; `1-tc+|t-c| = max((1+t)(1-c),(1-t)(1+c))`. On `[-1,1]` it is, on each side of `c`, a constant plus `½log(1±t)`, which is integrable (also if `c = ±1`).
`setIntegral_band_log`: `setIntegral_band` with `F(q) = log‖p-q‖`: `(4π)⁻¹∫_a^b 2π f(t) dt`.
`integral_meanLog`: `a=-1`, `b=1`, `integral_log_norm_sub`.
So the average over the band `[h-ε,h+ε]` is `(1/ε)∫_B log = (2ε)⁻¹∫_{h-ε}^{h+ε} f`.

**Lemma 5.5.** If `c ≤ h-ε`, on `[h-ε,h+ε]` `f` is `g(t) = ½(log(1+t)+log(1-c))` (note `c < 1`), smooth for `t > -1`, `|g''| = ½(1+t)⁻²`, `|g''''| = 3(1+t)⁻⁴`; if `c ≥ h+ε`, the same with `1-t`. Let `m = max(|h-ε|,|h+ε|) < 1`; `1±t ≥ 1-m`. Midpoint rule: error of the average `≤ (2ε)²/24 · ½(1-m)⁻²`. Simpson: `≤ (2ε)⁴/2880 · 3(1-m)⁻⁴`. And `1-m² ≤ 2(1-m)`, so `(1-m)⁻² ≤ 4(1-m²)⁻²`, `(1-m)⁻⁴ ≤ 16(1-m²)⁻⁴`. `c` can be an end point: the formula of `f` holds up to `t = c`.

**Lemma 5.6.** `f` is Lipschitz on `[h-ε,h+ε]` with constant `L = (1-c²)⁻¹`: for `t < c` the slope is `-½(1-t)⁻¹`, at most `½(1-c)⁻¹`; for `t > c`, `½(1+t)⁻¹ ≤ ½(1+c)⁻¹`; the sum `½(1-c)⁻¹+½(1+c)⁻¹ = (1-c²)⁻¹`. (In Lean: `|log x - log y| ≤ |x-y|/min(x,y)`.) So `|f(t)-f(h)| ≤ Lε` for `t` in the band, the same with the values at `h±ε`, and both differences are at most `2Lε`. (The paper treats Simpson's rule as a mean of the midpoint and the trapezoidal rules; the same estimate.)

**Lemma 6.2.** `ε ≤ 1`. *First case, `ε ≤ ½`.* Write `t = 1-x`, `c = 1-y`, `f = ½log max((2-x)y, x(2-y))`, `x ∈ [0,2ε]`.
If `c ≤ 1-2ε` (`y ≥ 2ε`; the case `p ∉ B₁`): `f(t) = ½(log(1+t)+log(1-c))` with `1+t ∈ [1,2]`: the difference between `f(1-ε)` and the average is at most `½log 2`.
If `c > 1-2ε`: `x,y ∈ [0,2ε] ⊂ [0,1]`, `2-x, 2-y ∈ [1,2]`, so `½log max(x,y) ≤ f ≤ ½log max(x,y) + ½log 2` (for `x > 0`). `log x ≤ log max(x,y) ≤ log 2ε`; the average over `x ∈ [0,2ε]` of `log x` is `log 2ε - 1`; at `x = ε`: `log ε ≤ · ≤ log 2ε`. So the difference is at most `½(1+log 2)`.
The paper says "it is a little longer computation"; this is one. *Second case, `½ ≤ ε ≤ 1`*: `max((1+t)(1-c),(1-t)(1+c)) ≥ 1-tc ≥ 1-|t|`, so `½log(1-|t|) ≤ f(t) ≤ log 2`. The average is at most `(2ε)⁻¹∫_{-1}^1|f| ≤ 2log 2+1` in absolute value (`2ε ≥ 1`), and `|f(1-ε)| ≤ (3/2)log 2` because `1-|1-ε| = ε ≥ ½`.
Second claim: the reflection `(a,b,c) ↦ (a,b,-c)`: with the formula of Lemma 5.3, `f_{p'}(-t) = f_p(t)`. (Do the estimate for the function `½log(1-tc+|t-c|)`, `c ∈ [-1,1]`, and then use it for `c` and `-c`.)

**Proposition 6.1.** `ε_j = R_j/N`, `I_j = (1/ε_j)∫_{B_j}log|p-q|dσ`; `N∫log|p-q|dσ = ∑_{j=1}^{2M-1} R_j I_j` (adjacent intervals, `intervalIntegral.sum_integral_adjacent_intervals`; `B_j` has heights `[h_j-ε_j, h_j+ε_j]`).
With `s_j = sixth_j`, `nMid_j = 4s_j + rem_j`, `R_j = 6s_j + rem_j`, `s_1 = s_{2M-1} = 0`, and moving the sum over the `H_j`:
`S_N = ∑_{j=1}^{2M-1} [rem_j f(h_j) + s_j(f(H_{j-1}) + 4f(h_j) + f(H_j))]`.
So `S_N - N∫ = ∑_j E_j`, `E_j = rem_j(f(h_j)-I_j) + 6s_j(⅙(f(H_{j-1})+4f(h_j)+f(H_j)) - I_j)`.
* `j = 1, 2M-1`: `s_j = 0`, `rem_j = r_1 ≤ C₂`; Lemma 6.2 with `ε = r_1/N`. If `M ≥ 2`, `N ≥ 2r_1 + r_M > 2r_1`, so `ε ≤ ½`; if `M = 1`, `N = r_1` and `ε = 1`. (If `M = 1` there is only one band; the printed `S_N` would count it twice, NOTEBOOK.)
* `2 ≤ j ≤ 2M-2`, `c ∉ (H_j,H_{j-1})`: `rem_j ≤ 5`, `1-max(|H_{j-1}|,|H_j|)² ≥ j*²/(KN)`: the larger one in absolute value is `H_{j*-1}`, and `1-H_{j*-1}² ≥ C₁(j*-1)j*/N ≥ C₁j*²/(2N)` because `j* ≥ 2`. `ε_j ≤ Kj*/N`. Lemma 5.5: `|E_j| ≤ K(j*/N)²(N/j*²)² + Kj*(j*/N)⁴(N/j*²)⁴ = K/j*² + K/j*³ ≤ 2K/j*²`. Sum over `j`: each value of `j*` appears at most twice; `∑1/j² ≤ 2`. (The paper writes `j` for `j*`.)
* the only `j` with `c ∈ (H_j,H_{j-1})`: Lemma 5.6. `1-c² ≥ 1-max(…)² ≥ j*²/(KN)`; `|E_j| ≤ R_j·Kε_j/(1-c²) ≤ K j*·(j*/N)·(N/j*²) = K`.

## Implementation notes
* All the estimates are proved for the private function `phi c t = ½ log max((1+t)(1-c), (1-t)(1+c))`, equal to `meanLog p t` for `t ∈ [-1,1]`; the case `c ≥ h+ε` of Lemma 5.5 and the lower cap follow by `phi c (-t) = phi (-c) t`.
* Constants: `K = 1` in (18), (19), `K = 2` in (20), (21), `K = 5` in Lemma 6.2.
* Lemma 6.2, `ε ≥ ½`: instead of `∫|f|` the bound `|f| ≤ 2 log 2 - ½ log(1-t) - ½ log(1+t)` is integrated.
* Proposition 6.1: the bound of `1 - max(|H_{j-1}|,|H_j|)²` uses `exists_one_sub_sq_bounds` (Lemma 4.2) for `H_{j-1}` and `H_j`.
