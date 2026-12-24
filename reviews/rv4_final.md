# Final review rv4: challenge file, notebook, corrected paper, README

## Verdict

| Part | Verdict |
|---|---|
| `OptimalConditionChallenge.lean` (definitions, 33 statements) | **Accept.** Faithful, not vacuous, constants uniform. No change needed. |
| `NOTEBOOK.md` | Accept after changes. E-01 to E-21 are right in substance, on the right pages (one small page correction). **One real erratum is missing (finding 1)**; three wordings to correct. |
| `fixed/` | **Not yet.** Every change made is mathematically right, but the corrected proof of Theorem 1.11 is still not correct as written in three places (1, 2, 3); some errata are not carried over (4, 5, 6); one misprint that is not in the journal was brought in from the old TeX (7). |
| `README.md`, `comparator/README.md` | Accept; true and clear, all the names exist. Small points (11, 12). |

The results of the paper are correct and proved. Findings 1–10 concern only the text of the notebook and of the corrected paper, not the Lean code.

## Findings, by gravity

Line numbers of the corrected paper are those of `fixed/sequence_polynomials_fixed.tex`.

**1. (major; missing in `NOTEBOOK.md` and in `fixed/`) Lemma 6.5 and the end of the proof of Theorem 1.11, p. 239 and 242.**
(a) Lemma 6.5 is stated without absolute values: `∑_j [ … ] ≲ 1` is only an upper bound, and the theorem needs both sides. The proof bounds the sum of the absolute values.
(b) The paper assumes that the parallel `Q⁰` with the point of `𝒫_N` closest to `p` is one of those of `B_{ℓ-1}, B_ℓ, B_{ℓ+1}`, where `p ∈ B_ℓ`. For general `C₁, C₂` this is false. Example with the constants 1 and 16 suggested on p. 224: `M = 40`, `r_j = j` for `20 ≤ j ≤ 30`, `r_j = 16j` for the other `j`. Numerically there are points `p ∈ B_20` with closest point in `Q_{h_27}`, and `p ∈ B_22` with closest point in `Q_{H_30}`. The term of `Q⁰` is then inside the sum of Lemma 6.5 and has to be taken out, which a one-sided bound of the whole sum does not allow. (The letter `ℓ` is also used for two things: the band of `p` and the parallel of `p_{i_0}`.)
The Lean proof does it right: `lemma6_5` has `∑ |…| ≤ K`, and `F_atomization.md` says "the sum of the absolute values is `O(1)`, so `Q⁰` can be left out of it". The notebook does not say it.
*Fix, notebook:* new entry
> **E-22 (p. 239 and 242, Lemma 6.5).** The two sums must be sums of absolute values, `∑_j |…| ≲ 1`; this is what the proof gives. It is needed for the lower bound in (10), and also because the closest point `p_{i_0}` can be in a parallel that is not in `B_{ℓ-1}, B_ℓ, B_{ℓ+1}` (`p ∈ B_ℓ`), if the integers `r_j` change much from one band to the next; the term of that parallel is then left out of the sum.

*Fix, `fixed/`:* in Lemma 6.5 (both displays) and in the first display of its proof replace `\left[ … \right]` by `\left| … \right|`. In the proof of Theorem 1.11, after "and the remark before Lemma 6.4," add: "(if $Q_{h_\ell}$ is one of the parallels of Lemma 6.5, we leave its term out of the sum, which is a sum of absolute values)".

**2. (major; `fixed/`, line 1254, Section 6.2.2)** The text still says "(with the exception of **the closest parallel to $p$**, that we have already dealt with)". This is the confusion of E-01: the closest parallel to `p` may not contain the closest point, and then it is not dealt with; it is the case that the new red text treats. As written, the exception excludes that case.
*Fix:* "(with the exception of the parallel that contains the point $q_0$ of $\mathcal P_N$ closest to $p$, that we have already dealt with)", and then "If one of them, $Q$, is nearer to $p$, we use Lemma 6.3: …" (the words "and does not contain the point $q_0$ …" are then not needed).
Also Section 6.2.1: after the new red words, "If there is more than one parallel with this property, we can apply the lemma to any of them" is ambiguous. *Fix:* "We can apply the lemma to each of them."

**3. (major; `fixed/`) The case `M = 1` is not proved.** Proposition 6.1 now has "let $M\ge 2$", but Theorem 1.11 is for every `N`, and its proof uses the proposition without a word on `M = 1`.
*Fix:* at the beginning of Section 6.2, after "In this section we prove Theorem 1.11.": "If $M=1$ then $N\le C_2$, and $\mathcal P_N$ consists of $N$ equidistributed points of the equator; there is a finite number of such sets, up to rotations, and the theorem is clear for them. So we assume that $M\ge 2$." In E-02 of the notebook add: "Theorem 1.11 is clear for `M = 1`, because `N ≤ C₂`."

**4. (minor; E-20 not carried over)** "`rem₁` and `rem_{2M-1}` are not defined" (Lemmas 6.3 and 6.4 for `h₁`, `h_{2M-1}`): no change in `fixed/`.
*Fix,* one line in Section 4: "we define $\tilde r_1=\tilde r_{2M-1}=0$, $rem_1=rem_{2M-1}=r_1$ and $r_j=\tilde r_j+rem_j$ for $2\le j\le 2M-2$ …".

**5. (minor; E-10 and E-13 carried over only in part)** The symmetric index is corrected for (22) and in Lemma 6.5, but not in (24)+(25) (`1/ℓ`), in Lemma 6.3 (`c_ℓ ≍ ℓ`), in Lemma 6.4 (`√N√(1-h_j²) ≍ r_j ≍ j`, `A ≍ j`, and `j` in `I_1, I_2, I_3`), and at the end of the proof of Theorem 1.11 (`c_ℓ ≍ ℓ`). *Fix,* one general sentence at the beginning of Section 6 in place of the two local ones: "In the estimates of this section, if $j>M$ the index $j$ must be replaced by $2M-j$ in expressions like $r_j\eqsim j$ or $1/j$; the same for $\ell$."
The second part of E-13 (a parallel `Q_{H_j}` without points) is not there either. *Fix:* in the proof of Lemma 6.4, after "the number of points of the parallel": "(if it is zero there is nothing to prove)".

**6. (minor; E-08 carried over only in part)** The new sentence in the proof of Lemma 4.3 treats `r_j/N ≤ 1/4`, but not `H_0 = 1`, which is outside the interval `(-1,1)` of Lemma 4.1. *Fix:* add "For $j=1$ the parallel $Q_{H_0}$ is the pole, and $\dist(Q_{H_0},Q_{h_1})=\sqrt{2r_1/N}$."
In the notebook, E-08 should say that Lemma 4.1 is also used without checking `|h-c| ≤ 1/4` on p. 232 (Lemma 5.2) and p. 239 (Lemma 6.4). Both are harmless: S-01, or for Lemma 6.4 the bound is trivial if `|h_j-c| > 1/4`.

**7. (minor; `fixed/`, a misprint that the journal does not have)** Line 232: "in the case $x=\zeta=\hat z_i$". The journal (p. 222) has the correct $x=\hat\zeta=\hat z_i$. Line 1357: "an similar integral"; the journal (p. 240) has "a similar integral". They come from the old TeX, `align.py` does not correct them, and `CHANGES.md` does not list them, although it says "with respect to the printed text". *Fix:* two lines in `align.py`: `R("in the case $x=\\zeta=\\hat z_i$", "in the case $x=\\hat\\zeta=\\hat z_i$")`, `R("with an similar integral", "with a similar integral")`. The other differences found by a word comparison of `base.pdf` with the journal are only of punctuation and "x, y" / "x and y".

**8. (minor; `NOTEBOOK.md`, E-01, exaggerated)** "for `r_j = 4j-1` the middle point of two neighbours … always has its closest point in another parallel, for the values of `j` and `M` that we tried". I checked it (longitudes 0): true if `r_j = 4j-1` for **all** `j ≤ M` (`M` = 3, 5, 8, 12, 15, 20, 31). It is not true for the integers of Lemma 1.7, which a reader will think of, where `r_M` can be much larger: `N = 300`, `j = 7`: 19 of 19 middle points have their closest point in the same parallel; `N = 1000`, `j = 14`: 14 of 40; `N = 4000`, `j = 30`: 21 of 75. *Fix:* "for `r_j = 4j-1`, `1 ≤ j ≤ M` (also `j = M`), … for the values of `M ≤ 31` that we tried; for the integers of Lemma 1.7 it can fail only near the equator, for `j = M-1`, in our experiments."

**9. (minor; `NOTEBOOK.md`, other wordings)**
* E-17: the statement is on p. 231, the proof ("between `Q_{h₀}` and `Q_{h₀+2ε}`") on p. 232. *Fix:* "(p. 231–232, Lemma 5.2)".
* S-02: "`k(t)` has nonnegative Taylor coefficients": the constant term `k(0) = -½log(1+ε)+½ε/(1+ε)` is negative. *Fix:* "nonnegative Taylor coefficients of order `≥ 1`" (as in `H_energy.md`).
* E-19: "in the three places": `CHANGES.md` corrects also "by the continuity of `μ`". *Fix:* "in these places, and in 'the continuity of `μ`'".
* C-05: Definition 1.6 asks for integers for all `N ≥ 1`, Lemma 1.7 gives them only for `N ≥ 16`. *Fix:* add "for `N < 16` take `M = 1`, `r₁ = N` (`exists_isAdmissibleFamily`)".
* The order E-08, E-21, E-09 … E-16, E-19, E-20, E-17, E-18 is confusing. Put them in the order of the numbers (do not renumber: the tags are used in `CHANGES.md`).

**10. (minor; small misprints of the paper that are not in the notebook)** Add them to E-18; optional in `fixed/`.
* P. 231, Lemma 5.2: "for some `h > 0`"; it is used also for `h ≤ 0` (the equator, the southern hemisphere). It should be `h ∈ (-1,1)`; the proof says "we can assume `h ≥ 0`".
* P. 236, proof of Lemma 6.3: "`δ_u` is Dirac's delta" should be `δ_q`; "the function `-log|r-q|`" should be `-log|u-q|`; "smaller that" should be "smaller than" (still so in `fixed/`).

**11. (minor; `fixed/`, red version)** On the first page the three notes with the grants are also red, as if they were changes: `\color{red}` in the first `\thanks` is not closed. *Fix* in `make_fixed.py`: `"\\thanks{{\\color{red}" + NOTE + " … in red.}}\n"`.

**12. (minor; `README.md`, `comparator/README.md`)**
* `README.md` points to `blueprint/QUALITY_PASS.md`, which does not exist yet, and says that `lake build` has no warning and `#lint` finds nothing. I did not check this. Do not publish the sentence before the quality pass has finished.
* "Not formalized": add the numerical Figure 1 and the remark of p. 225 that the integers can be chosen so that the coefficients are rational. Then the list is complete.
* "`NOTEBOOK.md` lists the errors … The most important one": after finding 1 is added, nothing else changes.
* `comparator/README.md`: "about 4 minutes … peak 2.3 GB in the last run" cannot be seen in `last_run.log`. Keep it only if it was measured in the last run.
* `@NTHM@` is 33.

## What was checked

**1. Fidelity.** All the definitions and the 33 statements, read against the page images.
* `condNumber`, `condNorm`: `0/0 = 0` only for `g = 0`; `∞` for a multiple zero. The supremum is over all the representatives `ζ ≠ 0`. Degree 0 gives 0 and is harmless: Lemma 1.1 has `1 ≤ natDegree`.
* (2): the solution map is unique near `(a, ζ)`, strictly differentiable, with the Fubini–Study norm `‖w‖/‖ζ‖` and the factor `‖g‖` of E-05.
* `logEnergy` has `log(1/0) = 0` for repeated points; so `minEnergy` and `logEnergy_ge` are for injective families, and `theorem1_4` has the hypothesis `Injective z`. This is the meaning of the paper, where the energy is then `∞`. The infimum is a minimum (`exists_logEnergy_eq_minEnergy`).
* `optPoly`: degree computed by hand, `r_M + 2∑_{j<M} r_j`, also for `M = 2` (where `s₂ = s_M`). `pairFactor` removes the factor exactly when the paper does; `4s_j+rem_j ≥ 1` always. `heighth`, `heightH`, `rho`, `points` agree with p. 224–229. `M = 1` is separated and documented.
* `Admissible`: `r_j ≥ 1` and `N ≥ 1` follow from `0 < C₁`. The class is not empty (`lemma1_7`, `exists_isAdmissibleFamily`). In all the uniform statements `K` is chosen after `C₁, C₂` and before `N, M, r, α, β, p`.
* `theorem1_11`: `infDist` is to a nonempty set; (10) is for `p ∉ 𝒫_N`, where no logarithm is of zero. `theorem1_11_prod` covers all `p`, and `remark1_12` the points of the set. The first claim of Theorem 1.11 is included.
* `explicitR` uses natural subtraction, but `lemma1_7` proves the identity in `ℤ`. `problem1_2`: `μ_norm ≤ N` in `[0,∞]`, with degree `N`.
* The statements of the challenge file are literally those of `OptimalCondition/` (text comparison of the 33) and the definitions those of `Defs.lean`. The comparator log present on 2026-12-24 10:28 ends with "Your solution is okay!". `#print axioms` for 16 theorems, `lemma5_2_band` and `lemma6_5` included: only `propext`, `Classical.choice`, `Quot.sound`. No `sorry` in `OptimalCondition/`.
* The lemmas that are not in the challenge file (4.1–4.3, 5.1–5.6, 6.2–6.5, A.1, A.2): the statements were read; they agree with the paper as corrected in the notebook. `comparator/README.md` says that they are not in the list.

**2. Notebook.** Images of p. 219–242 read, and the formulas of the paper derived again: (4), (5), (12), (13), `F''`, `F'''`, (17), Lemmas 5.3–5.6, (22)–(26), Lemma 6.2 (E-04: true value `1.88·10⁻⁷`, printed formula `-0.811`), (27), (28), `T₁, T₂, T₃`, the final identity of p. 242, the constants of A.1 and A.2, the degree of `P_N`, Lemma 1.7. E-01 to E-21, C-01 to C-06 and S-01 to S-05 are right, except for the wordings in 8 and 9. E-19 is rightly cautious on the example of Lairez. S-05 was checked by hand, only the formula. The bibliography (p. 243–244) was not checked.

**3. Corrected paper.** All the 52 rows of `CHANGES.md` read against the TeX and the notebook, and 20 of the 24 pages of the red version seen as images (1–3, 5–7, 9–22; pages 4, 8, 23 and 24 have no red text). Every erratum E-01 to E-21 has at least one row; those carried over only in part are in 4, 5, 6. No change made is wrong; they are short and in correct English.

**4. READMEs.** All the names in the tables exist, in the files given, and say what the table says.
