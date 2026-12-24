# Review rv1: definitions, quadrature, sphere, parallels, configuration

Scope: `Defs`, `Quadrature`, `Sphere`, `Parallel`, `Configuration`; `A_quadrature.md`, `B_sphere.md`, `C_configuration.md`; Sections 1.1, 1.3, 1.4, 4, 5 (up to Lemma 5.4) and Appendix A of the paper; the errata of `NOTEBOOK.md` on these pages.

## Verdicts
| Module | Verdict |
|---|---|
| `Defs` | Accept after F1. The values of all the definitions are correct and faithful; `circlePts` elaborates in a way that must be repaired. |
| `Quadrature` | Accept. |
| `Sphere` | Accept. One wrong indication in the document (F6). |
| `Parallel` | Accept. Small additions (F4). |
| `Configuration` | Accept. All true; one redundant hypothesis everywhere (F2), additions for later modules (F3–F5). |

No false statement was found. **Blockers: none. Major: F1.** The rest are minor, but F2–F5 change statements or interfaces, so they should be decided before the freeze.

## Findings

**F1 (`Defs.circlePts`; major).** In `(Finset.range n).image fun i ↦ gamma h (α + 2 * Real.pi * i / n)` Lean elaborates the function before the set and takes `i : ℝ`. The set of natural numbers is then lifted with the `Finset` monad. `#print circlePts` gives
```
Finset.image (fun i => gamma h (α + 2 * Real.pi * i / ↑n)) do
  let a ← Finset.range n
  pure (↑a : ℝ)
```
The value is the intended one (I proved the equality with the version below: `ext x; simp [circlePts, Finset.bind_def, Finset.pure_def]`). But this definition is in the statements of Theorems 1.8 (`optPoly_roots`) and 1.11 and goes to the challenge file; a reader has to trust a monadic lift with classical instances, and `Finset.sum_image`, `mem_image` do not apply directly.
*Fix:* `(Finset.range n).image fun i : ℕ ↦ gamma h (α + 2 * Real.pi * i / n)`. Checked: it elaborates to `Finset.image (fun i => gamma h (α + 2 * π * ↑i / ↑n)) (Finset.range n)`.
I printed the other definitions of `Defs` except `gamma`, `stereo`, `kappa`, `rho`, `weylNorm`, `symmR`, `sixth`, `nEdge` and the wrappers of `cond`, which I only read, and the statements with sums over the points (`sum_points`, `exists_separation_same`, Lemmas 5.2, 6.3, 6.4, 6.5, Theorem 1.11): no other case of this.

**F2 (hypothesis `1 ≤ N`; minor, in many statements).** `Admissible C₁ C₂ N M r` and `0 < C₁` imply `1 ≤ N` (`r_M ≥ C₁ M > 0`; proof checked in `scratch/rv1_check3.lean`). So `1 ≤ N →` is redundant in `lemma4_2`, `lemma4_2_div`, `lemma4_3`, `exists_card_bounds`, the three `exists_separation_*`, `points_separated`, `points_dense`, and outside my modules in `proposition6_1`, `lemma6_5`, `Atomization` and `theorem1_8_uniform`.
*Fix:* add to `Configuration`
```lean
/-- `N ≥ 1`. -/
theorem Admissible.one_le_card (h : Admissible C₁ C₂ N M r) (hC₁ : 0 < C₁) : 1 ≤ N
```
and delete `1 ≤ N →`. If it is kept in the main theorems because the paper says "for all `N ≥ 1`", say so in the docstring.

**F3 (`Admissible.heighth_bounds`, `Admissible.heightH_bounds`; minor).** `hC₁` is not used: for `N ≥ 1` the two estimates are sums of `C₁ k ≤ r_k ≤ C₂ k`, and for `N = 0` all the terms are 1 (`x/0 = 0`). *Fix:* delete `(hC₁ : 0 < C₁)` in these two. In the "primed" versions (13), in the symmetry statements and in `heightH_lt`, `*_mem`, `exists_mem_band`, `sum_points`, `card_points` it is needed: for `C₁ ≤ 0`, `N = 0` or `r_j = 0` is possible. (`norm_of_mem_points` is also true without it; harmless.)

**F4 (lemmas used by the documents, but not stated; minor).** B, C and E use the symmetry of the distance and the reflection `j ↦ 2M-j` all the time; `Main` needs the symmetry of the numbers of points and that `optPoly` (written with `r`) and `points` (written with `symmR M r`) have the same heights. *Fix:* add (the first two to `Parallel`, the rest to `Configuration`; all proved in `scratch/rv1_check3.lean`, they can be copied):
```lean
theorem parDist_comm (c h : ℝ) : parDist c h = parDist h c
theorem parDist_neg (c h : ℝ) : parDist (-c) (-h) = parDist c h
theorem sixth_symm (r) (h1 : 1 ≤ j) (h2 : j ≤ 2 * M - 1) : sixth M r (2 * M - j) = sixth M r j
theorem nMid_symm (r) (h1 : 1 ≤ j) (h2 : j ≤ 2 * M - 1) : nMid M r (2 * M - j) = nMid M r j
theorem nEdge_symm (r) (h1 : 1 ≤ j) (h2 : j ≤ 2 * M - 2) : nEdge M r (2 * M - 1 - j) = nEdge M r j
theorem heightH_symmR (N) (r) (h : j ≤ M) : heightH N (symmR M r) j = heightH N r j
theorem heighth_symmR (N) (r) (h : j ≤ M) : heighth N (symmR M r) j = heighth N r j
```
C calls "a useful private form" the bounds of `1-h_j²` and `1-H_j²` by `j*²/N`, `j* = min(j, 2M-j)`. D (Proposition 6.1) and E (Lemma 6.5) use exactly this form, so it should be public (it elaborates; `lemma4_2` and `symmR_bounds` imply it):
```lean
theorem exists_one_sub_sq_bounds (hC₁ : 0 < C₁) (C₂ : ℝ) : ∃ K : ℝ, 0 < K ∧
    ∀ (N M : ℕ) (r : ℕ → ℕ), Admissible C₁ C₂ N M r →
    (∀ j ∈ Finset.Icc 1 (2 * M - 1),
      K⁻¹ * ((min j (2 * M - j) : ℕ) ^ 2 / N) ≤ 1 - heighth N (symmR M r) j ^ 2 ∧
        1 - heighth N (symmR M r) j ^ 2 ≤ K * ((min j (2 * M - j) : ℕ) ^ 2 / N)) ∧
    (∀ j ∈ Finset.Icc 1 (2 * M - 2),
      K⁻¹ * ((min j (2 * M - j) : ℕ) ^ 2 / N) ≤ 1 - heightH N (symmR M r) j ^ 2 ∧
        1 - heightH N (symmR M r) j ^ 2 ≤ K * ((min j (2 * M - j) : ℕ) ^ 2 / N))
```

**F5 (`Admissible.sum_points`; minor).** `I_main.md` asks for this statement in a commutative monoid (multisets of roots or products). *Fix:* `{G : Type*} [AddCommMonoid G]` and `F : E3 → G`. The statement elaborates and the proof of C (`sum_union`, `sum_biUnion`, `sum_image`) is the same.

**F6 (`B_sphere.md`, cylindrical coordinates; minor).** "it imports `TauCeti.MeasureTheory.Constructions.HaarToSphere`" is wrong: `SphereTwo/Coordinates.lean` imports `FeketeSphere.CapMeasure`, a long chain of that project. *Fix:* say that only `sphPt`, `lintegral_three`, `lintegral_plane`, `lintegral_halfPlane`, `lintegral_eq_lintegral_sphPt`, `lintegral_surface_two` (and `measurePreserving_sphereMap` of `Sphere/Surface.lean`) have to be copied, with `HaarToSphere` as import and `surface 2` replaced by `volume.toSphere`; not `geoDist`, `cap`, `surface_two_real_cap`. I found nothing for this in the index of the common library.

**F7 (`Defs.cond`; minor).** (a) The docstring says "The value is `∞` if the restriction of the derivative vanishes". For `g = 0` it is `0/0 = 0` in `ℝ≥0∞`. *Fix:* add "and `g ≠ 0`". No theorem is affected (`natDegree ≥ 1`, `P_N ≠ 0`). (b) With `open OptimalCondition` the name is ambiguous with `_root_.cond` of `Bool` (I got the error `Ambiguous term cond`). *Fix:* rename, for example `condNumber`.

**F8 (`lemma5_3_of_le`, `lemma5_3_of_ge`; minor).** `hh : h ∈ Icc (-1) 1` with `h1 : -1 < h` (resp. `h1 : h < 1`) says one thing twice. *Fix:* `h ∈ Ioc (-1) 1`, resp. `h ∈ Ico (-1) 1`. The strict inequalities are necessary: for `h = c = -1` the first formula would give `½ log 2`, and the mean value is `0` in Lean.

**F9 (documents; minor).** B, `abs_sqrt_sub_sqrt_le`: delete the unfinished "`≤ 2 - 2hc - 2uv + ...`; precisely"; the identity `D² = (u-v)²+(h-c)²` is the proof.

## Notebook
**N1 (E-06, incomplete).** The bound `2M-1` of the item on p. 229 is wrong only for the points of `Q_{h_j}`; for the upper parallels `Q_{H_{j-1}}` the range `2 ≤ j ≤ 2M-1` is right. Moreover the item describes each `Q_{H_j}`, `1 ≤ j ≤ 2M-2`, twice (as lower boundary of `B_j` and as upper boundary of `B_{j+1}`): read literally as two choices of points, the total is more than `N`. *Proposed text:* "it should be `2 ≤ j ≤ 2M-2` for the points of `Q_{h_j}`. The points of `Q_{H_j}` are described twice; it is the same set, and it is counted once."

**N2 (missing, p. 230, proofs of Lemmas 4.2 and 4.3; harmless).** "By symmetry we can assume `j ≤ M` … the inequality for `H_j` is proved in a similar way": the symmetry of the `H_j` is `j ↦ 2M-1-j`, not `2M-j`, and `H_M = -H_{M-1} < 0`, so `1-H_j² ≍ 1-H_j` fails at `j = M`. One has to take `j ≤ M-1` and use `r_j ≍ r_{j+1}`. In Lemma 4.3, for `dist(Q_{H_j},Q_{h_j})` with `j < M` one has `|H_j| < |h_j|`: Lemma 4.1 gives `(r_j/N)/√(1-H_j²)`, and the quotients of Lemma 4.2 are used. C does both correctly.

**N3 (missing, p. 230, Lemma 4.2; clarification).** "The distance between two neighboring points … i.e. `√(1-h_j²)/r_j ≍ 1/√N`": the number of points is not `r_j` but `4r̃_j/6+rem_j`, resp. `(r̃_j+r̃_{j+1})/6`. The first is comparable to `r_j`; the second only if it is not zero, and a parallel can have one point. `exists_card_bounds` is the precise statement.

**N4 (misprint, p. 228, for E-18).** In the definition of `B_j` the colon after `𝕊²` is missing.

E-02, E-05, E-07, E-08, E-10 and S-01 are correct (checked by hand). E-02: with `M = 1` the printed formula does not have degree `N`.

## What was checked
**Definitions.** `homEval`, `weylNorm`, `cond`: exponents and casts printed (`N - ↑i` in `ℕ`). `cond` computed from the definition agrees with (4) for random polynomials and with (5) for `z^N-1`, `N = 1, 2, 5, 9`. `sigma`: `toSphere` divided by its total mass. `stereo`, `kappa`, `logEnergy`: as printed. `heightH`, `heighth`: real division. `minEnergy`: infimum over different points, the same as the minimum of the paper. `symmR`, `sixth`, `nMid`, `nEdge`: natural subtraction is exact in the ranges used; for `M = 1`: `sixth = 0`, `nMid = r₁ = N`, height `0`, no edges. The two factors with `H₁` and `s₂` agree with `nEdge M r 1 = r₂/6` for `M ≥ 2`, also `M = 2`.
**Numerics** (`scratch/rv1_num.py`, 13 s at most). Random admissible integers for `(C₁,C₂) = (1,16), (0.3,1.2), (1,1), (5,8), (2,2)`, `M = 1, 2, 3, 4, 6, 10, 20`: `#𝒫_N = N`; the roots of the factors of `optPoly`, projected with `stereo`, are exactly `points N M r 0 0`; symmetry, (12), (13), `sq_bounds`; the ratios in Lemmas 4.2, 4.3, `exists_card_bounds`, separation and density stay in bounded ranges.
**Parallels.** `D²(1-hc+uv) = 2(h-c)²` and its three consequences, `parDist_mono` (2·10⁵ random samples; the poles included, except for `parDist_mono`); in Lemma 4.1 the ratio is between 0.99 and 1.88. Lemma 5.3 also for `p` a pole, `h = ±1` and `h = c`: for `p = γ_h(θ)`, `h = ±1`, both sides are `0`. Lemma 5.4 at the poles. The bounds of `F''`, `F'''`: largest ratios 0.98 and 0.87.
**Quadrature.** The constants `1/24` and `1/2880` are attained by `x²/2`, `x⁴/24`; for `|x|³/6` on `[-1,1]` the error in Lemma A.2 is `1/12 ≤ 1/4`. The derivations in A are right.
**Sphere.** By hand: `∫log|p-q|dσ = log 2 - ½ = -κ`; `(29)`: `½(1/δ - ½) ≤ 1/δ` for `δ ≤ 2`, and `0` for `δ > 2`; `integral_inner_sigma` without integrability: both sides are `0`.
**Degenerate cases.** `C₂ ≤ 0` or `C₂ < C₁`: no admissible integers, the statements are empty and any `K > 0` is good. `M = 1`: `N = r₁ ≤ C₂`, Lemma 4.3 is about `D(±1, 0) = √2`. `N = 1`: `𝒫_1` is one point of the equator. `M = 0` is excluded by `one_le`.
**Library names** quoted in A, B, C: those I searched exist (`taylor_mean_remainder_bound`, `circleAverage_log_norm_sub_const_eq_log_radius_add_posLog`, `DiffContOnCl.circleAverage_poissonKernel_smul`, `Submodule.reflection_sub`, `LinearIsometryEquiv.map_toSphere`, `Real.mul_le_sin`, `integral_log`, `lintegral_image_eq_lintegral_abs_deriv_mul` and others).
**Argument.** It is the one of the paper, except Lemma 4.1 (an identity instead of the arc sine; reason given in S-01) and Lemmas 5.3, 5.4 (proofs from Mathlib instead of the tables).
Not checked: the PDF was read in its text version (`work/paper.txt`) next to the TeX, not in the page images; no `sorry` was replaced by a proof, apart from the short lemmas of F1, F2, F4.
