# Review rv2: the potential (Bands, BandsToParallels, PointsToParallel, Near, Far, Atomization)

Referee rv2, 2026-12-24. Documents D, E, F; paper: Lemmas 5.2, 5.5, 5.6, Section 6, Theorem 1.11, Remark 1.12; errata E-01, E-03, E-04, E-08 to E-14.

## Verdicts

| Module | Statements | Proof document |
|---|---|---|
| `Bands` | true, accepted; F-1 optional | D correct |
| `BandsToParallels` | true, accepted | D correct |
| `PointsToParallel` | true, accepted | E correct (residue in the text, F-5) |
| `Near` | true, accepted after F-2 (unused hypothesis) | E correct (one detail to add, F-6) |
| `Far` | true, accepted | E correct |
| `Atomization` | true, accepted | F correct (one detail to add, F-7) |

No blocker, no major. Seven minor findings on the modules (F-1 to F-7), two on the notebook entries (N-1, N-2), and a list of missing small errata (N-3).

## Findings on the modules

**F-1 (`lemma6_2`, minor, optional).** The hypothesis `ε ≤ 1 / 2 ∨ ε = 1` can be `ε ≤ 1`. The lemma is true for all `0 < ε ≤ 1` (numerically the supremum of the first quantity is about 0.19).
Proof for `½ ≤ ε ≤ 1`, which also covers `ε = 1`: the maximum of `(1+t)(1-c)`, `(1-t)(1+c)` is at least their mean `1-tc ≥ 1-|t|`, so `½log(1-|t|) ≤ f(t) ≤ log 2`. Since `2ε ≥ 1`, the average is at most `∫_{-1}^1|f| ≤ 2log 2 + 1` in absolute value, and `|f(1-ε)| ≤ (3/2)log 2` because `1-|1-ε| = ε ≥ ½`.
Fix: `theorem lemma6_2 : ∃ K, 0 < K ∧ ∀ (p : S2) (ε : ℝ), 0 < ε → ε ≤ 1 → …`, and drop the last sentence of the docstring.

**F-2 (`lemma6_4`, minor).** The hypothesis `A ≤ K * (√N * √(1 - h ^ 2))` is not used: the proof in E needs only `√N v ≤ K A`. The lemma is true without it (tested with `A` up to 40 times larger, same supremum). Fix: delete it, and say in the module docstring that Lemma 6.4 needs only a lower bound for `A`.

**F-3 (redundant hypotheses, minor).**
* `1 ≤ N` follows from `Admissible C₁ C₂ N M r` and `0 < C₁` in `proposition6_1`, `lemma6_5` and all of `Atomization` (checked in Lean, `scratch/rv2_check.lean`). Either delete it there and in `Configuration`, or keep it as in the paper and say so in README, Conventions.
* In `lemma6_3`, `1 ≤ A` follows from `i₀ < A`, and then `1 ≤ N` and `√(1-h²) > 0` (so `h ∈ Ioo (-1) 1`) follow from `A ≤ K (√N √(1-h²))`. In `lemma6_4`, `1 ≤ N` is necessary: for `N = 0` the distance hypothesis is empty.

**F-4 (interfaces: shared facts without a public statement, minor).** The modules can be proved with the present statements, but these facts are needed in several modules and would be proved several times by different implementers. Proposed public statements:
* `Parallel`: `‖gamma h φ - gamma h θ‖ ≤ √(1 - h ^ 2) * |φ - θ|` for `h ∈ Icc (-1) 1` (Configuration, PointsToParallel, Near).
* `Parallel`: for `h ∈ Icc (-1) 1`, `1 ≤ A` and all `α φ`, `∃ i < A, ‖gamma h φ - gamma h (α + 2 * π * i / A)‖ ≤ √(1 - h ^ 2) * π / A` (`points_dense`, step 2 of Lemma 6.3, the claim in F).
* `PointsToParallel`: `A * meanLog p h = ∑ i ∈ range A, A / (2 * π) * ∫ θ in (α + 2 * π * i / A - π / A)..(α + 2 * π * i / A + π / A), log ‖p - gamma h θ‖` for `1 ≤ A`, `h ∈ Icc (-1) 1` (Lemmas 5.2 and 6.3).
* `Configuration`: the bounds that C calls "a useful private form", with `m = min j (2M-j)`: `m²/(KN) ≤ 1-h_j² ≤ Km²/N` (`1 ≤ j ≤ 2M-1`), the same for `H_j` (`1 ≤ j ≤ 2M-2`), and `1-t² ≤ Km²/N` for every `t ∈ [H_j, H_{j-1}]`. Used in Proposition 6.1 and Lemma 6.5. They can be deduced from `lemma4_2`, `lemma4_2_div` and `symmR_bounds`, but not in one line.

**F-5 (E_points.md, minor).** Editing residue: "`+ (π/12A)·… ∫_{I_i}F''`" (Lemma 5.2) should be `+ (π/(12A))∫_{I_i}F''`; "`g ≥ δ/√N ≥ (δ/K)v/A·…`" (Lemma 6.4); "`|p-q_i| ≤ D + v|φ-θ_i|…:`" (Lemma 6.3, step 2). In D, Lemma 5.5, add `(1-m)⁻⁴ ≤ 16(1-m²)⁻⁴` for Simpson's rule.

**F-6 (E_points.md, Lemma 6.3, steps 3, 4 and 6, minor).** The pointwise lower bound `log(√N g) ≥ -log⁻(A|sin((φ-θ)/2)|) - log⁺K` and the identity `log(√N g) = log√N + F` are false in Lean at a point with `g(θ) = 0` (`log 0 = 0`), which exists if `p ∈ Q_h`. They hold for `sin((φ-θ)/2) ≠ 0`, that is, almost everywhere. The document should say so (`intervalIntegral.integral_mono_ae`, `integral_congr_ae`; the exceptional set is countable).

**F-7 (F_atomization.md, minor).** To pass from `∑_{q ≠ q₀}` to the sums over the parallels: use `sum_points` with `F(q) = if q = q₀ then 0 else log‖p-q‖`; `q₀ = γ_x(θ_{i₀})` in one parallel (membership in `points`), the other indices of `Q⁰` give points different from `q₀` (`exists_separation_same`), and so do the other parallels (different heights). Then the sum over `Q⁰` is the sum over `(range A).erase i₀` of `lemma6_3`. In the definition of `D_Q`, "`log 0 = 0` if `p ∈ Q ∩ 𝒫_N`" is not needed: if `p ∈ 𝒫_N` then `q₀ = p`, so `p ∉ Q` for `Q ≠ Q⁰` in that case.

## What was checked

**Statements.** The elaborated terms were printed with all the parentheses: the sums, the filters, `max … ^ 2` and the conjunctions are parsed as intended. The constants are quantified before `N, M, r, α, β, p` everywhere, and depend only on `C₁, C₂` (or `δ, K, K₀, s`). Degenerate cases:
* `M = 1`: `parallelSum` counts the equator once; the sums of `lemma6_5` are empty; `lemma6_2` with `ε = 1` is what is needed. `N = 1`: the main sum is empty, `remark1_12` has the empty product 1.
* `A = 1` in Lemmas 5.2, 6.3, 6.4; `A = 0` (empty parallel `Q_{H_j}`): the terms are zero.
* `p` a pole: `lemma5_3_of_le/_of_ge` apply in Lemma 5.5 (`c ≤ h-ε` gives `c < 1`), and in Lemma 5.2 both sides are consistent (constant function).
* `p` in a parallel: allowed in Lemma 6.3; excluded by the hypotheses of Lemmas 5.2 and 6.4. `p` on the boundary of two bands: Lemma 5.5 is stated for it. `p ∈ 𝒫_N`: excluded in (10), where it would be false in Lean, and correct in (11) (`0 ≤ 0`).
* `C₂ ≤ 0`: no admissible integers.

**Proofs.** Every estimate of D, E and F was recomputed. In particular: the constants of Lemmas 5.5 (`1/3`, `4/15`), 5.6 (`2`) and 6.2 (`½(1+log 2)`); the rearrangement of `S_N` and the three cases of Proposition 6.1; the coefficient `π/(12A)` and the cancellation of `F''`; `16πK²/δ²` in Lemma 6.4; (S) with the constant 3; the choice `k₀ = ⌈πK²⌉`; the powers of `N` and `m` in Lemma 6.5, the bound `3(a³+b³)`, and the integral equal to 3; the claim for `Q ≠ Q⁰` in F and the count 8.

**Faithfulness.** The lemmas of the paper are covered. Lemmas 6.3 and 6.4 are for an arbitrary parallel, which is more general and is necessary (E-01). Changes of the argument: (S) for the maximum principle, `k(i) > k₀` for the set `J`, the functions `a, b` for Hölder's inequality. All have a reason in the documents.

**Numerics** (`scratch/rv2_num.py`, 43 s). Suprema found: Lemma 6.3 (`K = 4`) 2.3; Lemma 6.4 (`K = 4`, `δ = ¼`) 2.7; Lemma 5.2 (`δ = 0.3`) quotient 0.13; second part of Lemma 5.2, quotients between 0.34 and 2.7; Lemma 5.5 0.32 and 0.17; Lemma 5.6 0.25 and 0.08; (S) 0.69. With 1500 random admissible families (`M ≤ 25`, `C₁ = 1`, `C₂ ≤ 12`), `p` random, a pole, or in a parallel: Proposition 6.1 2.1; Lemma 6.5 3.9; `|D_Q|` for `Q ≠ Q⁰` 1.9; main estimate 4.1.

## Errata of `NOTEBOOK.md`, against the PDF

* **E-01: correct, and the gap is real.** It is not exceptional. For `r_j = 4j-1`, `M = 20` and `j = 3, 8, 15`, if `p` is the midpoint of two points of `Q_{H_j}`, its distance to them is about `6/√N` to `9/√N`, but the next parallel is at distance `1.3/√N` to `1.7/√N` with half spacing about `3/√N`; so the closest point is always in another parallel, and `p ∈ Q_{H_j}`. The random test found 309 cases with `dist(p,Q) = 0`, `Q ≠ Q⁰`. The correction is right. It could be useful to add this example to the entry.
* **E-03: correct** (p. 240). If `|p-e₃| ≤ |q-e₃|` and `q → -e₃` the integrand is not bounded and the printed one is.
* **E-04: the formula is correct** (derived by hand, and numerically `1.88·10⁻⁷` against `-0.811`). Incomplete, see N-1.
* **E-08, E-09, E-11, E-12, E-13, E-14: correct.** In E-11, the inequality with 4 is true up to `|θ| ≈ 2.78`, and with `π²/2` up to `π`.
* **E-10: correct**; add p. 236 and p. 242 (`c_ℓ ≍ ℓ`) to the pages.

**N-1 (E-04, minor, to fix).** The last printed identity on p. 235, `log(2-2r₁/N) - log 2 = log(1-2r₁/N)`, is also false: it is `log(1-r₁/N)`. E-04 repeats `log(1-2r₁/N)` and corrects only the sign. Replace the sentence by: "Also `log(2-2r₁/N) - log 2` is `log(1-r₁/N)`, not `log(1-2r₁/N)`, and it is `≍ -1/N`."

**N-2 (E-10, minor).** Pages, as above.

**N-3 (missing small errata).**
* p. 235, bound of (24): `r̃_ℓ/(N(1-c²))` should be `r_ℓ/(N(1-c²))`. If `r_ℓ < 6`, `r̃_ℓ = 0` but (24) is not zero (`ε = r_ℓ/N`).
* p. 235: "(26) `≍ 1`" should be "`≲ 1`".
* p. 237–238: the set `J` should be in `{2, …, c_ℓ}`, and `|p-q_j| ≳ j/√N` is for `2 ≤ j ≤ c_ℓ/2`: `q₁` is the closest point and `p = q₁` is possible.
* p. 236 and 238, Lemmas 6.3 and 6.4 for `h₁`, `h_{2M-1}`: `rem₁` and `rem_{2M-1}` are not defined (p. 228 has `2 ≤ j ≤ 2M-2`); the number of points is `r₁`. It can go with E-06.
* p. 239, proof of Lemma 6.5: the second sum goes up to `2M-1`; it should be `2M-2`.
* p. 240, (29): the equality of the integral over the sphere and the integral in `t` needs the factor `2^{-5/2}`; `=` should be `≍`.
