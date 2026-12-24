# F. Theorem 1.11 — `Atomization`
**`sum_log_erase_closest`.** Let `q₀ ∈ 𝒫_N` be a point closest to `p`, in the parallel `Q⁰`. `|p-q₀| ≤ K/√N` (`points_dense`). For a parallel `Q` with height `x` and `A` points put `D_Q = ∑_{q ∈ Q∩𝒫_N}log|p-q| - A f_p(x)`. By `sum_points` and Proposition 6.1 and `integral_log_norm_sub`:
`∑_{q ≠ q₀}log|p-q| + κN - log√N = O(1) + ∑_{Q ≠ Q⁰}D_Q + [∑_{q ∈ Q⁰, q ≠ q₀}log|p-q| - A⁰f_p(x⁰) - log√N]`.
* *In Lean*: `sum_points` with `F(q) = if q = q₀ then 0 else log‖p-q‖`. `q₀ = γ_{x⁰}(θ_{i₀})` in one parallel (membership in `points`); the points with other indices of `Q⁰` are different from `q₀` (`exists_separation_same`), and those of the other parallels too (different heights). So the sum over `Q⁰` is the sum over `(range A).erase i₀` of `lemma6_3`. If `p ∈ 𝒫_N`, then `q₀ = p`, and `p ∉ Q∩𝒫_N` for `Q ≠ Q⁰`.
* The bracket is `O(1)` by Lemma 6.3: `p` is at distance at most `K/√N` of `Q⁰`, and `q₀` is the closest point of `Q⁰∩𝒫_N`.
* `p ∈ B_ℓ` for some `ℓ`. The parallels `Q ≠ Q⁰` with `|j-ℓ| ≥ 2` (and `j ≠ 1, 2M-1` for the `h_j`): Lemma 6.5; the sum of the absolute values is `O(1)`, so `Q⁰` can be left out of it.
* The other ones (`h_j` with `|j-ℓ| ≤ 1` or `j ∈ {1,2M-1}`; `H_j` with `|j-ℓ| ≤ 1`): at most 8. Claim: **`|D_Q| ≤ K` for every `Q ≠ Q⁰`** with `A ≥ 1`.
  - If `|p-γ_x(θ)| ≥ 1/√N` for all `θ`: Lemma 6.4 with `δ = 1`.
  - If not, `p` is at distance less than `1/√N` of `Q`. Let `q₁` be the closest point to `p` in `Q∩𝒫_N`. Lemma 6.3: `D_Q = log|p-q₁| + log√N + O(1) = log(√N|p-q₁|) + O(1)`. Upper bound: `|p-q₁| ≤ K/√N` (`p` near `Q`, and the points of `Q` have distance `≤ K/√N` of any point of `Q`). Lower bound: `q₁ ≠ q₀` because the parallels are different, so by the separation `c/√N ≤ |q₁-q₀| ≤ |p-q₁|+|p-q₀| ≤ 2|p-q₁|`. So `|log(√N|p-q₁|)| ≤ K`.

  **This last case is missing in the paper**: a parallel different from `Q⁰` can be as close to `p` as we like, and even contain `p` (between two points of `Q∩𝒫_N`), and then Lemma 6.4 cannot be applied. Lemma 6.3 must be proved for all the parallels near `p`, as here (NOTEBOOK).

It is convenient to prove first the claim as a lemma for one parallel (height `x`, number `A`, with the inequalities of `exists_card_bounds`), and use it for the `h_j` and the `H_j`.

**`theorem1_11`.** First part: `points_dense`. `𝒫_N` is finite and not empty (`card = N ≥ 1`): `infDist` is attained at `q₀`. If `p ∉ 𝒫_N`, `|p-q₀| > 0`, `log(√N dist) = log√N + log|p-q₀|`, and add `log|p-q₀|` to the sum.
**`remark1_12`**: `p ∈ 𝒫_N`, `q₀ = p`; exponential of twice the sum: `∏|p-q|² = exp(2∑log|p-q|)`, `exp(2(-κN+½log N+O(1)))`.
**`theorem1_11_prod`**: if `p ∈ 𝒫_N` the product and the distance are zero. Otherwise the exponential of (10).

## Implementation notes
* The parallels of both kinds are indexed by one disjoint sum (`parIndex`), so the claim for one parallel is used once.
* The sum over the parallels other than the one of `q₀` is bounded in `abs_sum_erase_parIndex_le`.
* In the claim, the lower bound for `|p-q₁|` uses `points_separated` (the points `q₁ ≠ q₀` of `𝒫_N`). The claim is `abs_sum_log_sub_le`; the splitting of the sum is `sum_split`.
