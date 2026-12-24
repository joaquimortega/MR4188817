# C. The point sets — `Configuration` (Section 4)
Write `R_j = symmR M r j`, `j* = min(j, 2M-j)` for `1 ≤ j ≤ 2M-1`, `H_j = heightH N R j`, `h_j = heighth N R j`. `N ≥ 1` follows from `r_M ≥ C₁M > 0`.

**Sums.** `sum_symmR`: `∑_{1}^{2M-1} R_j = r_M + 2∑_{1}^{M-1} r_j` (reflect `j ↦ 2M-j` in the second half). `sq_bounds`: `∑_{1}^{M-1} j = M(M-1)/2`, so `N ≥ C₁(M + M(M-1)) = C₁M²`.
**Symmetry.** `H_{2M-1-j} = 1 - (2/N)(N - ∑_{k>2M-1-j} R_k) = -1 + (2/N)∑_{k ≤ j}R_k = -H_j`; `h_j = (H_{j-1}+H_j)/2`, hence `h_{2M-j} = -h_j`.
**(12)** for `j ≤ M`: `∑_{k<j} r_k ≥ C₁ j(j-1)/2`, so `1-h_j ≥ C₁(j(j-1)+j)/N`; `1-H_j ≥ C₁ j(j+1)/N`; same with `C₂`. **(13)**: symmetry (`H_{2M-j} = -H_{j-1}`).
`heightH_lt`: `R_k > 0`. `heighth_mem`, `heightH_mem`: from `H_0 = 1`, `H_{2M-1} = -1`, strict monotonicity, and `h_j` the midpoint.
`exists_mem_band`: `1 = H_0 > … > H_{2M-1} = -1`; take the least `j ≥ 1` with `H_j ≤ c`.

**Lemma 4.2.** For `j ≤ M`, `0 ≤ h_j`, so `1-h_j ≤ 1-h_j² ≤ 2(1-h_j)` and `C₁j²/N ≤ 1-h_j² ≤ 2C₂j²/N`; divide by `r_j ∈ [C₁j, C₂j]`: `√C₁/C₂ · 1/√N ≤ … ≤ √(2C₂)/C₁ · 1/√N`. For `j > M` symmetry (`R_{2M-j} = R_j`).
For `H_j`: put `j° = min(j, 2M-1-j) ≥ 1` (for `1 ≤ j ≤ 2M-2`); `|H_j| = H_{j°}`, `H_{j°} ≥ 0` (as `j° ≤ M-1`), `C₁j°(j°+1)/N ≤ 1-H_j² ≤ 2C₂j°(j°+1)/N`, and `j° ≤ j* ≤ j°+1 ≤ 2j°`.
Public form (`exists_one_sub_sq_bounds`; the third part because `1-t² ≤ 1-min(|H_{j-1}|,|H_j|)²` if the band does not contain `0`, and `1 ≤ C₂M²/N` if `j = M`; for `j = 1` use `1-t² ≤ 2(1-H_1)`): `(j*)²/(KN) ≤ 1-h_j² ≤ K(j*)²/N`, `(j*)²/(KN) ≤ 1-H_j² ≤ K(j*)²/N`, `j*/K ≤ R_j ≤ Kj*`. `lemma4_2_div` follows; for `H_{j-1}`, `2 ≤ j ≤ 2M-1`, use the symmetry `j ↦ 2M-j`.

**Lemma 4.3.** `|H_{j-1}-h_j| = |H_j-h_j| = R_j/N`. Upper bound: `parDist_mul_le`: `D ≤ 2(R_j/N)/√(1-h_j²) ≤ K/√N`. Lower bound: `D ≥ |x-y|/√(1-xy)` (`abs_sub_le_parDist_mul`), with `y = h_j`, `x = H_{j-1}` or `H_j`, and `1-xy ≤ K j*²/N`:
if `j < M`, `H_{j-1} > h_j > H_j ≥ 0` and `1-xy ≤ 1-min(x,y)² ≤ K j*²/N`; `j = M`: `y = 0`, `1-xy = 1 ≤ K M²/N` by `N ≤ C₂M²`; `j > M` symmetry. (No smallness of `R_j/N` is needed; the paper applies Lemma 4.1, which has the condition `|h-c| ≤ 1/4`, NOTEBOOK.)

**Numbers of points.** `nMid = R_j - 2·sixth_j`, `6·sixth_j ≤ R_j`, so `(2/3)R_j ≤ nMid ≤ R_j`, `nMid ≥ 1` (if `R_j ≥ 1`: `R - 2⌊R/6⌋ ≥ 1`). `nEdge_j = sixth_j + sixth_{j+1} ≤ (R_j+R_{j+1})/6 ≤ K j*`. If `nEdge_j ≠ 0`, one of the two terms is not zero, and `⌊R/6⌋ ≥ R/12` if `⌊R/6⌋ ≥ 1` (`R < 6(⌊R/6⌋+1) ≤ 12⌊R/6⌋`); so `nEdge_j ≥ min(R_j,R_{j+1})/12 ≥ j*/K` (`(j+1)* ≥ j*-1`; and `(j+1)* ≥ 1`, so `(j+1)* ≥ j*/2`). Combine with Lemma 4.2.

**Separation.** Same parallel: `norm_gamma_sub_same`: `2√(1-x²)|sin(π(i-k)/A)|`, `1 ≤ |i-k| ≤ A-1`, `|sin(πm/A)| ≥ 2 min(m,A-m)/A ≥ 2/A` (Jordan's inequality `Real.mul_le_sin`), and `A ≤ K√N√(1-x²)`: distance `≥ 4/(K√N)`.
Different parallels: all the heights are `h_1 > H_1 > h_2 > H_2 > … > h_{2M-1}`. For two of them, `parDist_mono` reduces to two consecutive ones, and this is Lemma 4.3.
Bands: `c ≥ H_ℓ`, `q₂ ≤ H_{j-1} ≤ H_{ℓ+1}` if `j ≥ ℓ+2`; `parDist_le` and `parDist_mono`: distance `≥ D(H_ℓ, H_{ℓ+1}) ≥ D(H_ℓ, h_{ℓ+1}) ≥ 1/(K√N)`. The other case is symmetric.

**The set.** `sum_points`: `Finset.sum_union` and `sum_biUnion` (different heights: the third coordinate of `gamma h θ` is `h`), `sum_image` (injectivity in one parallel: `exists_separation_same`). `card_points`: `F = 1`: `∑ nMid + ∑ nEdge = ∑_{j=1}^{2M-1}(R_j - 2s_j) + ∑_{j=1}^{2M-2}(s_j+s_{j+1}) = N - 2∑s_j + 2∑s_j - s_1 - s_{2M-1} = N`, because `s_1 = s_{2M-1} = 0`.
`points_separated`: two points of the same parallel, or of different parallels (`parDist_le`).
`points_dense`: `p ∈ B_ℓ`, `p = γ_c(φ)`. `D(c, h_ℓ) ≤ D(H_{ℓ-1}, h_ℓ)` or `≤ D(H_ℓ, h_ℓ)` (monotone), so `|p - γ_{h_ℓ}(φ)| ≤ K/√N`. The parallel `Q_{h_ℓ}` has `A = nMid ≥ 1` points; some of them, with angle `θ_i`, satisfies `|φ-θ_i| ≤ π/A` modulo `2π`, so its distance to `γ_{h_ℓ}(φ)` is at most `√(1-h_ℓ²)π/A ≤ K/√N`.

## Implementation notes
* All the estimates of `1 - h_j²`, `1 - H_j²` and `1 - t²` come from one theorem with the explicit constant `2/C₁ + 16 max(C₂, C₁)` (`Admissible.one_sub_sq_const`); Lemmas 4.2, 4.3 and the counts use it.
* Third part of `exists_one_sub_sq_bounds`: for `j < M` one has `H_j ≥ 0`, also for `j = 1`, so the separate argument for `j = 1` is not needed.
* Lemma 4.3, lower bound: in all the cases there is `t` in the band `B_j` with `t² ≤ x h_j`, so `1 - x h_j ≤ 1 - t²`; the case `j = M` (`h_M = 0`) is included.
* Statement: the hypothesis `h2 : j ≤ 2 * M - 1` of `symmR_symm` is not needed (for `j ≥ 2M` both sides are `r 0`), hence the linter warns. The statement is left as it is.
