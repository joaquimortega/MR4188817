# H. Lower bounds — `Energy` (Section 3, Theorem 1.4)
**`logEnergy_ge`** (the paper quotes (8); only this lower bound is used). Let `ε > 0`, `x_i ∈ 𝕊²` different, `t_{ij} = ⟨x_i,x_j⟩`, and
`k(t) = -½log(1+ε-t) + ½ε/(1+ε-t)`, `-1 ≤ t ≤ 1`.
1. *`k` is positive definite up to the constants*: with `a = 1+ε > 1`, `k(t) = k(0) + ∑_{n≥1}c_n t^n`, `c_n = 1/(2n a^n) + ε/(2a^{n+1}) ≥ 0`, uniformly convergent on `[-1,1]` (`Real.hasSum_pow_div_log_of_abs_lt_one`, geometric series).
2. *Moments*: `∑_{i,j}t_{ij}^n ≥ N²m_n`, `m_n = ½∫_{-1}^1t^ndt`. For `s : Fin n → Fin 3` let `φ_s(x) = ∏_l x_{s(l)}`; `⟨x,y⟩^n = ∑_sφ_s(x)φ_s(y)` (`Finset.sum_pow'`/`Fintype.sum_pow`). `A_s = ∑_iφ_s(x_i)`, `B_s = ∫φ_sdσ`. `∑_sA_s² = ∑_{ij}t_{ij}^n`, `∑_sA_sB_s = ∑_i∫⟨x_i,y⟩^ndσ(y) = Nm_n` (`integral_inner_sigma`), `∑_sB_s² = ∬⟨x,y⟩^n = m_n`. And `0 ≤ ∑_s(A_s-NB_s)²`.
3. So `∑_{i,j}k(t_{ij}) ≥ N²·½∫_{-1}^1k(t)dt`, sum over `n` (the integral and the sum commute: `hasSum_integral_of_summable_integral_norm`, `|c_nt^n| ≤ c_n`; `c_0 = k(0)` can be negative, but the moment of order 0 is exact). *The mean of `k`*: with `s = 1-t`, `∫_0^2log(s+ε)ds = (2+ε)log(2+ε) - ε log ε - 2`, `∫_0^2ε/(s+ε)ds = ε log((2+ε)/ε)`; so `½∫k = ½ - ½log(2+ε)`. (The term `ε/(1+ε-t)` cancels `ε log ε`; without it one gets only `-¾N log N`.)
4. *Comparison*: `k(t) ≤ -½log(1-t)` for `t < 1`: with `y = ε/(1-t)`, it says `y/(1+y) ≤ log(1+y)` (`Real.one_sub_inv_le_log_of_pos`). And `k(1) = -½log ε + ½`.
5. `log(1/|x_i-x_j|) = -½log 2 - ½log(1-t_{ij})`. Therefore
`ℰ ≥ -½log 2·N(N-1) + ∑_{i≠j}k(t_{ij}) ≥ -½log 2·N² + ½log 2·N + N²(½-½log(2+ε)) - N(½-½log ε)`. With `ε = 1/N`, `log(2+ε) ≤ log 2 + ε/2`:
`ℰ ≥ N²(½-log 2) - N/4 - N/2 - ½N log N + ½N log 2 ≥ κN² - ½N log N - ½N`, because `¾ - ½log 2 < ½`. `N = 0`: `0 ≤ 0`.
`minEnergy_le`, `minEnergy_ge`: bounded below; the set is not empty (`𝕊²` is infinite).
`exists_logEnergy_eq_minEnergy`: a minimizing sequence; for injective `x` with energy `≤ E`, every distance is `≥ e^{-E'}` (each term of the sum is `≥ -log 2`), so one can restrict to the compact set `{x : dist(x_i,x_j) ≥ η ∀i≠j}` of `(𝕊²)^N`, where the energy is continuous.

**Lemma 1.1** (Section 3). `R² = ∫∏|p-x_j|²dσ ≥ e^{-2κN}` (`exp_le_integral_prod`): Jensen (`ConvexOn.map_integral_le` for `exp`), `∫∑log|p-x_j|² = -2κN` (`integral_log_norm_sub`); `∏|p-x_j|² = exp(∑log|p-x_j|²)` except at the points `x_j`, a null set (`sigma_height_eq`, or no atoms).
`P = c∏(X-z_j)` (ℂ is algebraically closed), `muNorm_C_mul`. If a zero is multiple `μ_norm = ∞`. Otherwise `S_i = ∏_{j≠i}|ẑ_i-ẑ_j| > 0`; `S = min S_i`; `-N log S ≥ ℰ ≥ κN²-½N log N-½N` gives `S ≤ e^{-κN+1/2}√N`; by (7) `μ_norm ≥ ½√(N(N+1))e^{-κN}/(e^{-κN+1/2}√N) ≥ ½e^{-1/2}√N`.

**Theorem 1.4** (quoted from Shub–Smale III). Fix `i`; for `p ∈ 𝕊²` different from all `ẑ_j` replace `ẑ_i` by `p`: `ℰ(…p…) ≥ ℰ_N ≥ ℰ(ẑ) - c log N`. In both energies the pairs without `i` cancel: `-2∑_{j≠i}log|p-ẑ_j| ≥ -2∑_{j≠i}log|ẑ_i-ẑ_j| - c log N`, i.e. `∏_{j≠i}|p-ẑ_j|² ≤ N^c∏_{j≠i}|ẑ_i-ẑ_j|²`. Multiply by `|p-ẑ_i|²` and integrate: `∫|p-ẑ_i|²dσ = ∫(2-2⟨p,ẑ_i⟩)dσ = 2`. By (6) `μ_norm(P,z_i) ≤ ½√(N(N+1))√(2N^c) ≤ √(N^{1+c}(N+1))`.

## Implementation notes
* The argument is the one written above. The injective sets of `N` points used for `minEnergy` are `ẑ` for `z = 0, …, N-1`.
