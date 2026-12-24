# Notebook: errors, clarifications and simplifications

C. Beltrán, U. Etayo, J. Marzo, J. Ortega-Cerdà, *A sequence of polynomials with optimal condition number*, J. Amer. Math. Soc. 34 (2021), 219–244. Pages are those of the journal.

**Summary.** The results are correct. One step of the proof of Theorem 1.11 has a gap (E-01), which is repaired with the lemmas of the paper. The case `M = 1` has to be separated in Theorem 1.8 and in Section 4 (E-02). In the proof of Lemma 6.5 two cases are interchanged (E-03), and a formula in the proof of Lemma 6.2 is wrong (E-04). The rest are small corrections.

## Errata

**E-01 (p. 236–238 and 242, proof of Theorem 1.11: a case is missing).** The paper applies Lemma 6.3 to the parallel that contains the point of `𝒫_N` closest to `p`, and Lemma 6.4 to the other parallels in `B_{ℓ-1}, B_ℓ, B_{ℓ+1}`. Lemma 6.4 needs `dist(p, Q) ≳ 1/√N`. But a different parallel `Q` can be as near to `p` as we like, and can even contain `p`: this happens if `p` is in `Q` between two points of `Q ∩ 𝒫_N` and the closest point of `𝒫_N` is in the next parallel.
*Correction.* Lemma 6.3 is true, with the same proof, for every parallel `Q` with `dist(p,Q) ≲ 1/√N`, if `p_{i₀}` is the closest point to `p` in `Q ∩ 𝒫_N`. If `Q` does not contain the closest point `q₀` of `𝒫_N`, then `c/√N ≤ |p_{i₀} - q₀| ≤ 2|p - p_{i₀}|` by the separation, so `log(√N|p - p_{i₀}|) = O(1)` and the whole sum over `Q` is `O(1)`, as in Lemma 6.4.

**E-02 (p. 224–225, Theorem 1.8; p. 228–229; p. 234: the case `M = 1`).** The definition of the polynomials is for `M ≥ 2`. If `M = 1` (possible only for `N ≤ C₂`) the only parallel is the equator, but the formula has three factors with `r₁` and uses `s₁, h₁`, which are not defined for `M = 1`; the degree would not be `N`. The same in Section 4 (`Q_{h₁}` and `Q_{h_{2M-1}}` are the same parallel) and in the definition of `S_N`, which counts `r₁` twice. *Correction:* `P_N(z) = z^N - 1` if `M = 1`.

**E-03 (p. 240, the bound for `T₂`: the cases are interchanged).** "If `|p-e₃| ≤ |q-e₃|` then using `|p-e₃| ≤ |p-q|+|q-e₃|` it suffices to bound …, otherwise `|p+e₃| ≤ |q+e₃|` and by a symmetry argument". If `|p-e₃| ≤ |q-e₃|`, the quotient `|p-e₃||p+e₃|/(|q-e₃||q+e₃|)` is at most `|p+e₃|/|q+e₃|`, and the inequality to use is `|p+e₃| ≤ |p-q|+|q+e₃|`. The integral that is written corresponds to the case `|p+e₃| ≤ |q+e₃|`.

**E-04 (p. 235, proof of Lemma 6.2: the formula).** For `p ∉ B₁` the quantity is
`½ log(1+h₁) - (N/2r₁) log 2 + ½ + (N/2r₁) log(2 - 2r₁/N) - ½ log(2 - 2r₁/N)`.
The printed formula has `N/2` in place of `N/(2r₁)`, `+½ log(2-2r₁/N)` in place of `-½ log(2-2r₁/N)`, and the constant `½` is missing. (For `N = 1000`, `r₁ = 3`: the true value is about `2·10⁻⁷`, the printed one `-0.81`.) Also `log(1-2r₁/N) ≍ 1/N` should have a minus sign. The lemma is true.

**E-05 (p. 219–220, definition of `μ(g, ζ)`).** With the Weyl norm in `T_g ℋ_N` and the Fubini–Study metric, `‖DSol(g,ζ)‖ = ‖ζ‖^{N-1}|(Dg(ζ)|_{ζ^⊥})⁻¹|`, without the factor `‖g‖` of (2). The factor appears if the variations of `g` are measured relatively to `‖g‖`, that is, in the projective space of `ℋ_N`, as Shub and Smale do.

**E-06 (p. 229, construction of `𝒫_N`).** "For `2 ≤ j ≤ 2M-1`, we take `4r̃_j/6 + rem_j` points": it should be `2 ≤ j ≤ 2M-2` (`rem_{2M-1}` is not defined, and the points of `Q_{h_{2M-1}}` are given in the previous item).

**E-07 (p. 224).** "`2M-1` to the number of parallels": `2M-1` is the number of bands. The number of parallels is up to `4M-3`.

**E-08 (p. 230, proof of Lemma 4.3).** Lemma 4.1 needs `|h-c| ≤ 1/4`, that is `r_j/N ≤ 1/4`, and heights in `(-1,1)`. The first is not true for some small `N`, and the second fails for `H₀ = 1`. Both are harmless (`r_j/N ≤ C₂/(C₁M)`, so the first fails only for finitely many `N`). The inequalities in S-01 do not need the conditions.

**E-09 (p. 233, Lemma 5.5).** The lemma is stated for `p ∉ B`, but in Proposition 6.1 it is used also when `p` is in the boundary of `B_j`, common to `B_ℓ`. It is true if `p` is not in the interior of the band.

**E-10 (p. 234, 235, 238–241).** `r_j ≍ j` and `j² ≍ N(1-h_j²)` hold for `j ≤ M` only; the sums go up to `2M-2`. For `j > M` the symmetric index `2M-j` must be used. The bounds of the sums do not change, except for a factor 2.

**E-11 (p. 237).** `-log(1-cos θ) ≤ log(4/θ²)` is used for `|θ| ≤ π/c_ℓ`; it is true for `|θ| ≤ π/2`, but not up to `π`, which is needed if `c_ℓ = 1`. (With `π²/2` in place of `4` it is true for `|θ| ≤ π`.)

**E-12 (p. 237).** For the indices `j ≠ 1` with `dist(p, γ(I_j)) ≤ 1/√N` each term is bounded; one has to add that the number of these indices is bounded, because of the separation.

**E-13 (p. 238, Lemma 6.4).** "Lemma 5.2 with `A = j`": `A` is the number of points of the parallel, comparable to `j`. In the second part the number `(r̃_j+r̃_{j+1})/6` can be zero for some small `j`; then there is nothing to prove.

**E-14 (p. 239–242).** The parallels `Q_{h₁}`, `Q_{h_{2M-1}}` are not in the sums of Lemma 6.5. If they are far from `p`, Lemma 6.4 must be applied to them. And the text says that Lemma 6.5 is for the parallels that do not touch `B_{ℓ-1}, B_ℓ, B_{ℓ+1}`, but its second sum contains `Q_{H_{ℓ-2}}`, which is in the boundary of `B_{ℓ-1}`. The proof is good for it, with the band `B_{ℓ-2}`.

**E-15 (p. 226, (11)).** At the points of `𝒫_N` the quotient is `0/0`; Remark 1.12 gives its meaning. (10) is for `p ∉ 𝒫_N`.

**E-16 (p. 221, Remark 1.3).** "For all `N ≤ N₀` polynomials with `μ(P_N) < N` are known to exist": not for `N = 1`; every polynomial of degree 1 has `μ_norm = 1`.

**E-17 (p. 231, Lemma 5.2).** "band of height `ε`" in the statement, "between `Q_{h₀}` and `Q_{h₀+2ε}`" in the proof.

**E-18.** Misprints: p. 224 "Define the the parallel heights"; p. 225 "Then there exists a constant … such that the polynomials … satisfy"; p. 226 "defined in as Section 4".

## Clarifications
**C-01 (uniformity).** In Theorems 1.8 and 1.11 the constant depends only on `C₁, C₂`. The Lean statements are for one `N` and any admissible integers with these constants, and any longitudes of the first points of the parallels; the statement for sequences follows.
**C-02 ((8)).** Only `ℰ_N ≥ κN² - ½N log N - CN` is used, in Lemma 1.1. It is proved here (S-02), with `C = ½`. Theorem 1.11 gives the upper bound, so `ℰ_N = κN² - ½N log N + O(N)`. The existence of `C_log` (Bétermin–Sandier) is not used.
**C-03 (Lemma 1.1).** `N ≥ 1`. The proof gives the constant `½e^{-1/2} ≈ 0.303`. For a multiple zero `μ_norm = ∞`.
**C-04 (Lemma 6.2, `p ∈ B₁`).** The "little longer computation" is in `blueprint/D_bands.md`.
**C-05.** In (13) and Lemma 1.7 the bounds are for the integers of the paper; Lemma 1.7 holds with `C₁ = 1`, `C₂ = 16`.

## Simplifications
**S-01 (Lemma 4.1).** `D² = |Q_c - Q_h|²` satisfies `D²(1 - hc + √(1-h²)√(1-c²)) = 2(h-c)²`. So `D(√(1-h²)+√(1-c²)) ≤ 2|h-c| ≤ 2D√(1-hc)` for all the heights, without the arc sine and without `|h-c| ≤ 1/4`.
**S-02 (lower bound in (8)).** `k(t) = -½log(1+ε-t) + ½ε/(1+ε-t)` has nonnegative Taylor coefficients, is at most `-½log(1-t)`, and its mean is `½-½log(2+ε)`. With `ε = 1/N` this gives the bound in half a page (`blueprint/H_energy.md`).
**S-03 (Lemma 6.3).** The maximum principle for the Laplace–Beltrami operator is not necessary: if `p*` is the point of `Q` with the longitude of `p`, then `|p*-q| ≤ 2|p-q|` for every `q ∈ Q`, because `|p-p*| = dist(p,Q)`. The formalization uses this.
**S-04 (Lemma 6.5).** With `a = min(1, 1/√(N(1-t²)))` and `b = 1/(√N|p-q|)` the three sums `T₁, T₂, T₃` are bounded together by `N∫(a²b+ab²+b³)dσ ≤ 3N∫(a³+b³)dσ`; Hölder's inequality and the division near the poles are not necessary, and `√(1-c²) ≤ √(1-t²)+|p-q|` replaces the two cases of E-03. The formalization uses this form.
**S-05 (a shorter proof of Section 6.2, not used).** For `A` equidistributed points `q_i` of `Q_h`, `∏_i|w - re^{2πi(k+α)/A}| = |w^A - r^A e^{2πiα}|` and the stereographic projection give the exact formula
`∑_i log|p-q_i| - A f_p(h) = log|1 - τ^A|`, where `|τ| ≤ 1` is the quotient of the projections of `p` and `q_0` (or its inverse).
Hence Lemmas 6.3, 6.4 and 6.5 without Lemmas 5.1, 5.2, 5.4 and A.2: far from `p` the terms decrease exponentially. The formalized proof is that of the paper.
