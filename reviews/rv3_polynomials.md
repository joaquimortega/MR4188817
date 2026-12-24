# Referee rv3: polynomials and energy (`Defs`, `Weyl`, `SolutionMap`, `Energy`, `Main`)

Read in full: the PDF p. 219–230 and 234–235, `Defs.lean`, the four modules, `G_weyl.md`, `H_energy.md`, `I_main.md`. `Sphere`, `Configuration`, `Atomization`: statements only.

## Verdict

| Module | Statements | Written proof |
|---|---|---|
| `Defs` | accept (true to (1)–(4), (9), Def. 1.6, Theorem 1.8, Section 4) | – |
| `Weyl` | accept; superfluous hypotheses (2) | accept, small gaps (5, 6) |
| `SolutionMap` | accept; one superfluous hypothesis (2) | accept |
| `Energy` | accept; one superfluous hypothesis (2) | accept **after correction of step 5 (1)** |
| `Main` | accept | accept |
| Interfaces | sufficient; two improvements before the freeze (3, 4) | – |
| `NOTEBOOK.md`, my items | correct, except one item of E-18 (7) and three wordings (9–11); one erratum is missing (8) | – |

No false statement found. No blocker.

## Findings

**1. (major, `H_energy.md`, step 5, the displayed inequality.)** The term `+½ log 2·N` of `-½ log 2·N(N-1)` is dropped in the display (`≥ -½ log 2·N² + …`) and reappears in the last line (`+½ N log 2`). As displayed, the chain gives only `κN² - ½N log N - ¾N`, which does not prove `logEnergy_ge`. For `N = 100` the displayed middle expression is below the claimed bound by `0.249 N`; with the term it is above it by `0.097 N`. The theorem and the last line are correct.
*Fix:* replace the display by
`ℰ ≥ -½log 2·N(N-1) + ∑_{i≠j}k(t_{ij}) ≥ -½log 2·N² + ½log 2·N + N²(½-½log(2+ε)) - N(½-½log ε)`.
Then with `ε = 1/N`, `N ≥ 1`: `≥ κN² - ½N log N - (¾-½log 2)N`, and `¾-½log 2 ≈ 0.403 < ½`.

**2. (minor, superfluous hypotheses.)** At degree 0 the factor `√N = 0` gives `muNormAt P z = 0` and `muNorm P = 0` (checked in Lean, `simp`).
* `muNormAt_eq`, `muNorm_eq_iSup`: `hP : 1 ≤ P.natDegree` can be removed. If the degree is 0, `P(z) = 0` forces `P = 0` and both sides of (4) are 0; in `muNorm_eq_iSup` there are no roots.
* `muNormAt_eq_top_iff`: false for `P = 0`, true for `P ≠ 0`; the minimal hypothesis is `P ≠ 0`.
* `muNorm_prod`, `theorem1_4`: `hN` can be removed (`N = 0`: `0 = 0` and `0 ≤ 1`).
* `exists_solutionMap`: `hN` follows from `hD` (for `N = 0`, `homEval a` is constant and the restriction is 0; checked in Lean). `hζ`, `hz` are needed.
* `theorem1_8_uniform` and the uniform statements of `Configuration` and `Atomization`: `1 ≤ N` follows from `Admissible` and `C₁ > 0` (`N ≥ r_M ≥ C₁M > 0`).

*Fix:* remove them, or keep them for readability but in each proof use them, so that the linter is silent. I recommend removal in the first five and leaving `1 ≤ N` in the uniform statements.

**3. (minor, but before the freeze: `Admissible.sum_points`.)** It is stated for `F : E3 → ℝ`. `optPoly_roots` needs an equality of multisets, and `I_main.md` proposes counting functions or a second version. *Fix:* state it for `{A : Type*} [AddCommMonoid A] (F : E3 → A)`; the proof is the same (`sum_union`, `sum_biUnion`, `sum_image`). With `F q = ({q} : Multiset E3)` and `Finset.sum_multiset_singleton` it gives directly `(points …).val = ∑ … {gamma …}`.

**4. (minor, duplicates.)** `G_weyl.md` lets `Weyl` and `SolutionMap` prove two copies of "the norm of the restriction of `L` to `ζ^⊥` is `|L ζ'|/‖ζ‖`". `GUIDE_review.md` excludes duplicates. *Fix:* one public lemma in `SolutionMap` (it imports only `Defs`) and `public import OptimalCondition.SolutionMap` in `Weyl`; or the lemma in `Weyl`, imported by `SolutionMap`. The first needs a change of the diagram in `README.md`.

**5. (minor, `G_weyl.md`, `muNorm_C_mul`.)** The proof by (4) and `muNorm_eq_iSup` needs degree `≥ 1`, but the statement has no such hypothesis. *Fix:* add "degree 0 (also `P = 0`): both sides are 0 because of `√N = 0`", or remove `hP` as in 2.

**6. (minor, `Sphere`, what my modules need.)** Everything is there, but `weylNorm_sq_eq_integral` integrates over the whole sphere and only `setIntegral_band` is available. *Fix:* add to `Sphere` `band (-1) 1 = univ` (from `height_mem`) or a version `integral_sigma` of the cylindrical coordinates. For `minEnergy_le` the infinitude of `𝕊²` is `Infinite.of_injective stereo stereo_injective`.

**7. (minor, NOTEBOOK E-18: not an error.)** The second item (p. 225, "there exists a constant … such that the polynomials … satisfy") is correct English in the journal: the subject of "satisfy" is "the polynomials `P_N(z) = …` with …". *Fix:* delete the item. The other two misprints are in the PDF.

**8. (minor, erratum missing: p. 221, Remark 1.3; p. 222.)** Problem 1.2 asks `μ_norm(P_N) ≤ N`, but the whole Remark 1.3 is written with `μ`: "`μ(P_N) ≤ N`", "check whether `μ(P) ≤ N`", "`μ(P_N) < N`". As `μ_norm = √N μ`, the condition with `μ` is weaker (`μ_norm ≤ N^{3/2}`) and does not solve Problem 1.2. It must be `μ_norm` in the three places. Probably the same on p. 222, "`μ(P_N) ≈ √N/2`" for the example of Lairez. *Fix:* new entry in `NOTEBOOK.md`. `problem1_2` in Lean uses `μ_norm`, which is right.

**9. (minor, NOTEBOOK E-06, incomplete.)** The correction is right for the `4r̃_j/6 + rem_j` points. The same sentence also describes each parallel `Q_{H_j}`, `1 ≤ j ≤ 2M-2`, twice: as the upper boundary of `B_{j+1}` and as the lower boundary of `B_j`. Read literally one takes the points twice, and the total is more than `N`. It is the same set of `(r̃_j+r̃_{j+1})/6` points. *Fix:* add this sentence to E-06. `points` in `Defs.lean` is right.

**10. (minor, NOTEBOOK E-05, precision.)** True. One can add why the projective space gives exactly (2): the tangent space is `g^⊥`, and the maximizer `b_i = C(N,i)·conj(ζ₀^iζ₁^{N-i})` is in it, because `⟨b,g⟩ = g(ζ) = 0`.

**11. (minor, NOTEBOOK C-03, C-05.)** C-03: add that the constant of Lemma 1.1 must be positive; the printed statement does not say it (the Lean statement does). C-05: the first half ("the bounds are for the integers of the paper") says nothing that can be checked; keep only "Lemma 1.7 holds with `C₁ = 1`, `C₂ = 16`".

**12. (optional.)** The paper says that the condition number of `z^N-1` "is equal at all of its zeros"; `muNorm_X_pow_sub_one` gives only the maximum. The written proof gives the stronger statement `muNormAt (X^N-1) z = …` for every zero `z`; one could state it and deduce (5).

## What was checked

**Definitions.** `cond`, `condNormAt`, `condNorm`: (2), (3) and the maximum over the zeros; numerator positive if `a ≠ 0`, so a multiple zero gives `∞`; `0/0` occurs only for the zero polynomial, which the paper excludes. `coeffs`: the degree is `natDegree`, so `a_N ≠ 0` and there is no zero at `(1,0)`. `muNormAt`: the representative `(z,1)`. `optPoly`: the four factors, the index ranges, the removed factors (`s₂ = 0`, `s_j+s_{j+1} = 0`), `M = 1` and `M = 2`. `logEnergy`, `minEnergy`: injectivity is necessary because `log(1/0) = 0` in Lean; `N = 0, 1` give 0.

**Degenerate cases.** `N = 0`: `logEnergy_ge`, `exp_le_integral_prod` (`1 ≤ 1`), `abs_minEnergy_sub_le`, `weylNorm_sq_eq_integral`, `weylNorm_sq_eq_integral_plane` are true. `N = 1`: `μ_norm = 1`; (5), (6), Lemma 1.1, Theorem 1.4 are true. Repeated zeros: both sides of (6) are `∞`. A zero at the origin is allowed (`ẑ` is the south pole). `M = 1`: `points` is `circlePts 0 N`, there is no `Q_{H_j}`, `P_N = z^N-1`. `theorem1_4` with `c < 0`: the hypothesis is impossible for `N ≥ 2`. `explicitR`: the natural subtractions are harmless for `N ≥ 16`.

**Proofs, by hand.** (4), (5), (6) with the powers of 2 and the exponents; both integral formulas for the Weyl norm; the supremum in `exists_solutionMap`; Jensen; Lemma 1.1 with the constant `½e^{-1/2}`; Theorem 1.4 (the argument gives even `√(N^{1+c}(N+1)/2)`); Lemma 1.7 (`6M-2 ≤ r_M ≤ 14M+1`); the degree count for `M = 2` and `M ≥ 3`; Theorem 1.8; the upper bound of `ℰ_N`.

**The energy lower bound (`H_energy.md`).** Step 1: the coefficients `c_n` are right and nonnegative, and `c_0` may be negative because the moment of order 0 is exact. Step 2: right. Step 3: right; for the exchange of sum and integral use `MeasureTheory.hasSum_integral_of_summable_integral_norm` with `|c_n t^n| ≤ c_n`. Step 4: right. Step 5: finding 1. The remark that without the term `ε/(1+ε-t)` one gets `-¾N log N` is right. The argument is not in the paper, which quotes (8); the document gives the reason.

**Numerics** (`scratch/rv3/`, all under a minute).
* (3), (4) and (6) agree to `10⁻¹⁴` for random zeros, `N ≤ 8`; (5) for `N = 1, 2, 5`; the solution map by finite differences agrees with (2) to `10⁻⁶`.
* Taylor series and mean of `k`, `k ≤ -½log(1-t)`, the moment inequalities, and `logEnergy_ge` for `N ≤ 300`, random and minimized sets: the smallest slack was `0.458 N`.
* Zeros of `optPoly` = `points` (as sets with `N` different points): Lemma 1.7 for `16 ≤ N ≤ 129` and `N = 200`, and 516 small admissible choices with `M ≤ 4`.
* `μ_norm/√N` for Lemma 1.7 reproduces Figure 1 (`4.16` at `N = 16`, `9.58` at `64`, `17.26` at `399`). `μ_norm(P_N) ≤ N` fails for some small `N` (`N = 16`: `16.6`; `N = 64`: `76.6`), so the `N₀` of `problem1_2` is necessary.
* The formula of S-05 for `A = 1, 3, 7`.

**Library names.** The names in the three documents exist, among them `Fintype.sum_pow`, `Finset.sum_pow'`, `Real.hasSum_pow_div_log_of_abs_lt_one` (its index is shifted by one), `Real.one_sub_inv_le_log_of_pos`, `HasStrictFDerivAt.implicitFunctionOfProdDomain`, `X_pow_sub_C_eq_prod`, `ConvexOn.map_integral_le`. The name with dots is `EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp`; it is for `EuclideanSpace ℝ ι`, as are `PiLp.volume_preserving_ofLp` and `…_toLp`. I found no version for `EuclideanSpace ℂ (Fin 2)`, so the first proof of `weylNorm_comp_unitary` (Gaussian integral over `ℂ²`) needs an extra step through a real orthonormal basis. **I recommend the second proof** (reproducing kernels `K_w = ⟨w,·⟩^N`), which is purely algebraic; I checked its identities. `integral_pow_mul_one_sub_pow` does not exist: use `Complex.betaIntegral_eq_Gamma_mul_div` or integration by parts.

**NOTEBOOK.** Correct against the PDF: E-02, E-05, E-06, E-07 (`4M-3 = (2M-1)+(2M-2)`), E-15, E-16 (`μ_norm = μ = 1` for degree 1), C-01 to C-03, S-02, S-05. E-17 (I read only the printed statement and proof of Lemma 5.2 for it): correct. E-18: finding 7. C-04 refers to `D_bands.md`, which I did not review.
