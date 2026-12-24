# Formalization of Beltrán, Etayo, Marzo, Ortega-Cerdà, *A sequence of polynomials with optimal condition number* (JAMS 2021)

A Lean 4 / Mathlib formalization of

> C. Beltrán, U. Etayo, J. Marzo, J. Ortega-Cerdà, *A sequence of polynomials with optimal condition number*, J. Amer. Math. Soc. 34 (2021), no. 1, 219–244. MR4188817.

Page numbers are those of the journal. The formalization was directed by one of the authors.

The condition number `μ_norm(P)` measures how the zeros of a polynomial `P` of degree `N` change with its coefficients. It is at least a constant times `√N`. Shub and Smale asked in 1993 for an explicit family with `μ_norm(P_N) ≤ N`. The paper gives explicit polynomials `P_N` with `μ_norm(P_N) ≤ C√N`, the optimal order: their zeros, in the sphere, are equidistributed in well chosen parallels, so that the discrete logarithmic potential is very near the potential of the area measure.

## What is proved

All the results of the paper, with complete proofs: no `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`, and **no hypothesis taken from the literature**. The names are in the namespace `OptimalCondition`.

| Paper | Lean | File |
|---|---|---|
| **Theorem 1.8**: `μ_norm(P_N) ≤ C√N`; also with a constant that depends only on `C₁, C₂` | `theorem1_8`, `theorem1_8_uniform` | `Main.lean` |
| The degree of `P_N`; its zeros are simple and are the points `𝒫_N` | `Admissible.natDegree_optPoly`, `Admissible.optPoly_roots` | `Main.lean` |
| Lemma 1.7, an explicit choice of the integers; Problem 1.2 of Shub and Smale for it, for `N ≥ N₀` | `lemma1_7`, `exists_isAdmissibleFamily`, `problem1_2` | `Main.lean` |
| Lemma 1.1: `μ_norm(P) ≥ C√N` for every `P` of degree `N ≥ 1` | `lemma1_1` | `Energy.lean` |
| **Theorem 1.11**, (10), (11) and Remark 1.12: the discrete potential of `𝒫_N` | `theorem1_11`, `theorem1_11_prod`, `remark1_12` | `Atomization.lean` |
| Section 4: `𝒫_N` has `N` points, is separated and relatively dense | `Admissible.card_points`, `points_separated`, `points_dense` | `Configuration.lean` |
| Lemmas 4.1–4.3 | `lemma4_1`, `lemma4_2`, `lemma4_2_div`, `lemma4_3` | `Parallel.lean`, `Configuration.lean` |
| Lemmas 5.1–5.6 | `lemma5_1`, `lemma5_2`, `lemma5_2_band`, `lemma5_3`, `lemma5_4`, `lemma5_5_midpoint`, `lemma5_5_simpson`, `lemma5_6_midpoint`, `lemma5_6_simpson` | `Parallel.lean`, `PointsToParallel.lean`, `Bands.lean` |
| Proposition 6.1, Lemmas 6.2–6.5 | `proposition6_1`, `lemma6_2`, `lemma6_3`, `lemma6_4`, `lemma6_5` | `BandsToParallels.lean`, `Bands.lean`, `Near.lean`, `Far.lean` |
| Lemmas A.1, A.2: midpoint and Simpson rules | in `Quadrature.lean` | `Quadrature.lean` |

The results that the paper quotes and uses are proved too:

| Quoted result | Lean | File |
|---|---|---|
| (2): `μ(g, ζ)` is the norm of the derivative of the solution map (Shub, Smale) | `exists_solutionMap` | `SolutionMap.lean` |
| Section 1.1: the Weyl norm is invariant under unitary maps, and is an integral over the projective line | `weylNorm_comp_unitary`, `exists_homEval_comp`, `weylNorm_sq_eq_integral_plane` | `SolutionMap.lean` |
| (4) and (5) | `muNormAt_eq`, `muNorm_eq_iSup`, `muNormAt_X_pow_sub_one`, `muNorm_X_pow_sub_one` | `Weyl.lean` |
| (6) and (7), the condition number in terms of the points in the sphere (Shub, Smale) | `muNormAt_prod`, `muNorm_prod` | `Weyl.lean` |
| Theorem 1.4: points with energy at most `ℰ_N + c log N` give well conditioned polynomials (Shub, Smale) | `theorem1_4` | `Energy.lean` |
| (8), the first two terms: `ℰ_N = κN² - ½N log N + O(N)` | `logEnergy_ge`, `minEnergy_ge`, `abs_minEnergy_sub_le` | `Energy.lean`, `Main.lean` |
| (9): `κ = ½ - log 2` | `integral_integral_log` | `Sphere.lean` |

Not formalized: the existence of the constant `C_log` in the term `C_log N` of (8) (Bétermin, Sandier) and its bounds, which the paper recalls and does not use; the probabilistic statements of Shub and Smale at the beginning of Section 1.2; the model of computation in Remark 1.3; the numerical data of Figure 1 and the remark that one can choose the integers so that the coefficients of `P_N` are rational (p. 225); the history of the problem.

## Statements

- The definitions are in [`OptimalCondition/Defs.lean`](OptimalCondition/Defs.lean) and use only Mathlib.
- `μ_norm` has values in `[0, ∞]`; it is `∞` if the polynomial has a multiple zero.
- `Admissible C₁ C₂ N M r` is Definition 1.6 for one `N`; `IsAdmissibleFamily` is the definition for all `N ≥ 1`. In the uniform statements `N ≥ 1` is not written, because it follows from `Admissible` and `0 < C₁`.
- If `M = 1`, there is only one parallel, and `P_N(z) = z^N - 1`. The paper does not separate this case, where its formula is not right.
- The longitudes of the first points of the parallels are arbitrary in Section 4 and in Theorem 1.11.

[`NOTEBOOK.md`](NOTEBOOK.md) lists the errors of the paper. The most important one: the proof of Theorem 1.11 does not treat a parallel that is near `p` but does not contain the point of `𝒫_N` closest to `p`. Lemma 6.3, in a more general form, repairs it. The results of the paper are correct.

**Differences in the proofs.** The proofs follow the paper, with some simplifications (`NOTEBOOK.md`). The lower bound in (8) has an elementary proof, which is not in the paper.

## Repository

| Path | Content |
|---|---|
| `OptimalCondition/` | the formalization |
| `OptimalConditionChallenge.lean`, `OptimalConditionSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | design and proof documents |
| `reviews/` | independent reviews of the definitions, statements and proof documents |
| `VENDORED.md` | lemmas copied from other formalizations |
| `NOTEBOOK.md` | errors, clarifications and simplifications found in the paper |
| `fixed/` | the corrected paper (the TeX and the red-marked version are kept locally) |

## Checks

- [comparator](https://github.com/leanprover/comparator) checks the 33 main theorems. `OptimalConditionChallenge.lean` states them with Mathlib only. See [`comparator/README.md`](comparator/README.md) and the log `comparator/last_run.log`.
- `lake build` gives no warning (Mathlib standard linter set) and `#lint` finds nothing. See [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).
- The axioms of all the theorems are `propext`, `Classical.choice` and `Quot.sound`.
- `OptimalCondition/` has 16 files and about 8700 lines.

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893`, AnalysisToolkit `v0.3.0` (a private library of one of the authors; Mathlib and Tau Ceti come through it). Because of this library the project can be built only with access to it; `OptimalConditionChallenge.lean` needs only Mathlib.

```sh
lake exe cache get
lake build OptimalCondition
```
