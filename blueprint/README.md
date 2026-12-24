# Blueprint: A sequence of polynomials with optimal condition number (MR4188817)

Source: `literature/2021_JAMS_sequence_of_polynomials.pdf` (authoritative, pages 219–244). The TeX of the authors was compared with it word by word: the mathematics is the same; the differences are small corrections of the wording, the numbers of the references, and the lower bound for `C_log` (p. 223).

| Document | Lean modules (`OptimalCondition/`) | Part of the paper |
|---|---|---|
| `A_quadrature.md` | `Quadrature` | Appendix A |
| `B_sphere.md` | `Defs`, `SphereCoordinates`, `Sphere`, `Parallel` | (9), (29), Lemmas 4.1, 5.1, 5.3, 5.4 |
| `C_configuration.md` | `Configuration` | Section 4: (12), (13), Lemmas 4.2, 4.3, separation, density |
| `D_bands.md` | `Bands`, `BandsToParallels` | Lemmas 5.5, 5.6, 6.2, Proposition 6.1 |
| `E_points.md` | `PointsToParallel`, `Near`, `Far` | Lemmas 5.2, 6.3, 6.4, 6.5 |
| `F_atomization.md` | `Atomization` | Theorem 1.11, Remark 1.12 |
| `G_weyl.md` | `Weyl`, `SolutionMap` | Section 1.1, (2)–(7) |
| `H_energy.md` | `Energy` | (8) (lower bound), Lemma 1.1, Theorem 1.4 |
| `I_main.md` | `Main` | Lemma 1.7, Theorem 1.8, Problem 1.2, (8) (upper bound) |

Direct imports between the modules (`A → B`: `B` imports `A`):

```mermaid
graph LR
  Defs --> Quadrature & SphereCoordinates & SolutionMap
  Defs --> Sphere
  SphereCoordinates --> Sphere
  Sphere --> Parallel & Weyl
  Parallel --> Configuration & Bands & PointsToParallel
  Quadrature --> Bands & PointsToParallel
  Bands & Configuration --> BandsToParallels
  PointsToParallel --> Near & Far
  Configuration --> Far
  SolutionMap --> Weyl
  Weyl --> Energy
  BandsToParallels & Near & Far --> Atomization
  Atomization & Energy --> Main
```

No result from the literature is a hypothesis. The results quoted by the paper and proved here: (2) (Shub–Smale I), (4), (6)–(7) (Shub–Smale III, Prop. 2), Theorem 1.4 (Shub–Smale III), the lower bound of (8) (Wagner, Brauchart and others) and the two integrals of Gradshteyn–Ryzhik.
Not formalized: the existence of the constant `C_log` in (8) (Bétermin–Sandier, very heavy; the paper uses only the lower bound with an error `O(N)`), the numerical bounds for `C_log`, the probability statements of Shub and Smale and the complexity model in Remark 1.3.

Guides: `GUIDE_impl.md`, `GUIDE_review.md`. Quality pass: `QUALITY_PASS.md`.

## Conventions
* `E3 = EuclideanSpace ℝ (Fin 3)`, `S2` its unit sphere, `p : S2` is used in `E3` by coercion; the height of `p` is `(p : E3) 2`, written `c` in the documents. Points of the parallels are vectors of `E3`: `gamma h θ`. For `|h| > 1` it is a junk value (`√` of a negative number is 0).
* `u = √(1-c²)`, `v = √(1-h²)`, `D = parDist c h`.
* `K` is a constant that changes from line to line. In all the statements about `𝒫_N` it depends only on `C₁, C₂`, not on `N, M, r_j` nor on the longitudes. The statements have the form `∃ K > 0, ∀ N …`. From `C₁ ≤ r₁ ≤ C₂` one gets `0 < C₂`, so this is not a hypothesis; if `C₂ ≤ 0` there is nothing to prove.
* `log 0 = 0` and `x/0 = 0` in Lean. The integrals `∫ θ in 0..2π, log ‖p - gamma h θ‖` do not see one point.
