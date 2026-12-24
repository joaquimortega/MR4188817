# A. Midpoint and Simpson rules — `Quadrature` (Appendix A)
Put `m = (a+b)/2`, `L = (b-a)/2`. For `t ∈ [0, L]` compare `∫_{m-t}^{m+t} f` with the rule on `[m-t, m+t]` and differentiate with respect to `t`. Inside `(a,b)` the derivatives within `[a,b]` are the ordinary ones; it is convenient to write first a private version with functions `f₁, f₂, …` and hypotheses `HasDerivAt f (f₁ x) x` on `Ioo a b` and continuity on `Icc a b`. The step "`E(0)=0` and `|E'(t)| ≤ c tⁿ` give `|E(t)| ≤ c tⁿ⁺¹/(n+1)`" is a private lemma (`image_norm_le_of_norm_deriv_right_le_deriv_boundary` or the integral of the derivative).

**`midpoint_rule`.** `E(t) = ∫_{m-t}^{m+t} f - 2t f(m)`. `E' = f(m+t) + f(m-t) - 2f(m)`, `E'(0)=0`, `E'' = f'(m+t) - f'(m-t)`, `|E''| ≤ 2Kt` (mean value theorem). So `|E'| ≤ Kt²`, `|E| ≤ Kt³/3`, and `KL³/3 = K(b-a)³/24`.

**`simpson_rule`.** `E(t) = ∫_{m-t}^{m+t} f - (t/3)(f(m-t) + 4f(m) + f(m+t))`. With `f± = f(m±t)`:
`E' = (2/3)(f₊+f₋) - (4/3) f(m) - (t/3)(f'₊-f'₋)`; `E'' = (1/3)(f'₊-f'₋) - (t/3)(f''₊+f''₋)`; `E''' = -(t/3)(f'''₊-f'''₋)`. All vanish at 0 and `|E'''| ≤ (t/3)(2tK)`. Integrating three times `|E| ≤ (2K/3) t⁵/60 = K t⁵/90`; `t = L`: `K(b-a)⁵/2880`.

**`corrected_midpoint_rule`** (Lemma A.2; the proof of the paper). Translate: `x = m + s`, `|s| ≤ L`. Taylor: `f(m+s) = f(m) + f'(m)s + ½f''(m)s² + ρ(s)`, `|ρ(s)| ≤ K|s|³/6`; `f''(m+s) = f''(m) + η(s)`, `|η(s)| ≤ K|s|`. Hence
`∫f = 2L f(m) + f''(m)L³/3 + ∫ρ`, `((2L)²/24)∫f'' = (L²/6)(2L f''(m) + ∫η) = f''(m)L³/3 + (L²/6)∫η`. The difference is at most `K L⁴/12 + (L²/6)KL² = KL⁴/4 = K(b-a)⁴/64`.
(The paper first reduces to `[-1,1]`; not needed.)
Taylor with remainder: `taylor_mean_remainder_bound` (Mathlib) for `x ≥ m`, and for `x ≤ m` apply it to `x ↦ f(2m - x)`; or integrate the bound of `f''` twice.

## Implementation notes
* All three rules are obtained by integrating bounds of derivatives in `t ∈ [0, (b-a)/2]` (private lemma `abs_le_of_abs_deriv_le`); no Taylor theorem of Mathlib is used.
* Lemma A.2: the bounds of `∫ρ` and `∫η` of the document are proved in this way, with `η(t)+η(-t)` (bounded by `2Kt` from `|f'''| ≤ K`) in place of `η`. Same constant `1/64`.
