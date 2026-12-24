# I. The polynomials — `Main` (Lemma 1.7, Theorem 1.8)
**Lemma 1.7.** `M = ⌊√(N/4)⌋`: `4M² ≤ N ≤ 4M²+8M+3`, `M ≥ 2`. `∑_{1}^{M-1}(4j-1) = (M-1)(2M-1)`, `r_M = N-2(M-1)(2M-1) = N-4M²+6M-2`, so `6M-2 ≤ r_M ≤ 14M+1`; `j ≤ 4j-1 ≤ 16j`.
`exists_isAdmissibleFamily`: for `N < 16`, `M = 1`, `r_1 = N`; constants 1 and 16.
**Degree.** `pairFactor n ρ` has degree `2n` (`ρ ≠ 0`), `X^n-1` degree `n`. `M ≥ 2`: `(4s_M+rem_M) + 2r_1 + 2s_2 + 2∑_{2}^{M-1}(4s_j+rem_j) + 2∑_{2}^{M-1}(s_j+s_{j+1}) = r_M + 2∑_{1}^{M-1}r_j`: as in `card_points`. (Or: from the roots and `card_points`, because `P_N` is monic and splits.)
**Roots.** For `h ∈ (-1,1)`, `n ≥ 1`: the roots of `z^n - ρ^n`, `ρ > 0`, are `ρe^{2πik/n}`, `k < n`, simple. `stereo(ρ'e^{iθ}) = γ_x(θ)` with `x = (ρ'²-1)/(ρ'²+1)`; for `ρ' = ρ(h) = √((1-h)/(1+h))` it is `x = -h`, for `1/ρ(h)` it is `x = h`. So `pairFactor n (rho h)` gives `circlePts (-h) n 0 ∪ circlePts h n 0`; and `X^n - 1` gives `circlePts 0 n 0`.
In `points N M r 0 0`: `h_M = 0`, `h_{2M-j} = -h_j`, `H_{2M-1-j} = -H_j` (`heighth_symm`, `heightH_symm`), `nMid (2M-j) = nMid j`, `nEdge (2M-1-j) = nEdge j`; for `j ≤ M-1` the heights of `symmR M r` are those of `r`. `nMid M = 4(r_M/6)+r_M%6` (`M ≥ 2`), `nMid 1 = r_1`, `nEdge 1 = r_2/6`. If `M = 1`: `2M-1 = 1`, `nMid 1 = r_1 = N`, `h_1 = 0`, no edges.
`Nodup` and the equality of multisets: the images of the roots are in different places. A practical way: show that `P_N = ∏_{q ∈ 𝒫_N}(X - z(q))`, where `z(q) = (a+ib)/(1-c)` is the inverse of the projection (`exists_stereo_eq`), with `sum_points` in the multiplicative form (apply it to the counting functions, or prove first a version of `sum_points` for a commutative monoid in `Configuration`), and `X^n - ρ^n = ∏_{k<n}(X-ρe^{2πik/n})` (`X_pow_sub_C_eq_prod`, primitive roots). Then the roots are the image of `𝒫_N` by the injective map `z`.
**Theorem 1.8** (p. 226). By `optPoly_roots`, `P_N` is (monic, or up to a constant) `∏(X-z_j)` with `{ẑ_j} = 𝒫_N`. By Theorem 1.11 `∫∏|p-ẑ_j|²dσ ≤ Ke^{-2κN}N∫dist² ≤ K'e^{-2κN}`, by Remark 1.12 `∏_{j≠i}|ẑ_i-ẑ_j| ≥ K⁻¹e^{-κN}√N`; (7): `μ_norm ≤ ½√(N(N+1))K e^{-κN}/(e^{-κN}√N) ≤ K''√N`.
`problem1_2`: `C√N ≤ N` if `N ≥ C²`; `N ≥ 16`.
**`abs_minEnergy_sub_le`.** Lower bound `minEnergy_ge`. Upper bound: an enumeration of `𝒫_N` for an admissible family; `ℰ(𝒫_N) = -∑_p∑_{q≠p}log|p-q| ≤ -∑_p(-κN+½log N-K) = κN²-½N log N+KN` (Remark 1.12).

## Implementation notes
* `optPoly N M r = ∏_{q ∈ 𝒫_N} (X - z(q))` (`optPoly_eq_prod`) gives the degree and the roots; `sum_points` is applied in `Additive ℂ[X]`.
