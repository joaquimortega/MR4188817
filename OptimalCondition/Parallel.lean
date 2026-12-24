/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalCondition.Sphere

/-!
# Parallels: distances and mean values (Lemmas 4.1, 5.1, 5.3, 5.4)

`parDist c h` is the distance between the parallels `Q_c` and `Q_h`, and `meanLog p h` is the mean
value `f_p(h)` of `log |p - q|` over the parallel `Q_h`.

## Implementation notes

* Lemma 4.1: the paper uses the arc sine and the mean value theorem. Here the identity
  `D² (1 - hc + uv) = 2 (h - c)²`, with `u = √(1-c²)`, `v = √(1-h²)`, `D = parDist c h`,
  replaces them; `lemma4_1` holds with `K = 2`.
* NOTEBOOK: the identity also gives the two bounds of Lemma 4.1 without the condition
  `|h - c| ≤ 1/4` (`parDist_mul_le`, `abs_sub_le_parDist_mul`); they are needed in this form.
* (15): instead of Cauchy–Schwarz, `1 - ⟨p, γ⟩² - u² sin² (φ - θ)` is written as a square.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric

namespace OptimalCondition

/-! ### The distance between two parallels -/

/-- The distance between the parallels `Q_c` and `Q_h`. -/
def parDist (c h : ℝ) : ℝ := √(2 - 2 * (h * c) - 2 * (√(1 - c ^ 2) * √(1 - h ^ 2)))

/-- The distance between two points given by height and longitude. -/
theorem norm_gamma_sub_sq {c h : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) (hh : h ∈ Icc (-1 : ℝ) 1)
    (φ θ : ℝ) :
    ‖gamma c φ - gamma h θ‖ ^ 2 =
      2 - 2 * (h * c) - 2 * (√(1 - c ^ 2) * √(1 - h ^ 2)) * Real.cos (φ - θ) := by
  have hu : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith [hc.1, hc.2])
  have hv : √(1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt (by nlinarith [hh.1, hh.2])
  rw [EuclideanSpace.norm_sq_eq]
  simp only [gamma, Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
    Matrix.cons_val]
  rw [Real.cos_sub]
  linear_combination hu + hv + √(1 - c ^ 2) ^ 2 * Real.sin_sq_add_cos_sq φ +
    √(1 - h ^ 2) ^ 2 * Real.sin_sq_add_cos_sq θ

/-- `u v + h c ≤ 1`, where `u = √(1-c²)` and `v = √(1-h²)`. -/
private lemma sqrt_mul_sqrt_le {c h : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) (hh : h ∈ Icc (-1 : ℝ) 1) :
    √(1 - c ^ 2) * √(1 - h ^ 2) ≤ 1 - h * c := by
  have hu : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith [hc.1, hc.2])
  have hv : √(1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt (by nlinarith [hh.1, hh.2])
  have h1 : 0 ≤ 1 - h * c := by
    nlinarith [sq_nonneg (h - c), hc.1, hc.2, hh.1, hh.2]
  refine le_of_sq_le_sq ?_ h1
  rw [mul_pow, hu, hv]
  nlinarith [sq_nonneg (h - c)]

/-- The square of the distance of two parallels. -/
private lemma parDist_sq {c h : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) (hh : h ∈ Icc (-1 : ℝ) 1) :
    parDist c h ^ 2 = 2 - 2 * (h * c) - 2 * (√(1 - c ^ 2) * √(1 - h ^ 2)) :=
  Real.sq_sqrt (by linarith [sqrt_mul_sqrt_le hc hh])

/-- The identity `D² (1 - hc + uv) = 2 (h - c)²`. -/
private lemma parDist_sq_mul {c h : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) (hh : h ∈ Icc (-1 : ℝ) 1) :
    parDist c h ^ 2 * (1 - h * c + √(1 - c ^ 2) * √(1 - h ^ 2)) = 2 * (h - c) ^ 2 := by
  have hu : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith [hc.1, hc.2])
  have hv : √(1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt (by nlinarith [hh.1, hh.2])
  rw [parDist_sq hc hh]
  linear_combination (-2 * √(1 - h ^ 2) ^ 2) * hu - 2 * (1 - c ^ 2) * hv

/-- The same formula, with the distance of the parallels. -/
theorem norm_gamma_sub_sq' {c h : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) (hh : h ∈ Icc (-1 : ℝ) 1)
    (φ θ : ℝ) :
    ‖gamma c φ - gamma h θ‖ ^ 2 =
      parDist c h ^ 2 + 4 * (√(1 - c ^ 2) * √(1 - h ^ 2)) * Real.sin ((φ - θ) / 2) ^ 2 := by
  rw [norm_gamma_sub_sq hc hh, parDist_sq hc hh, Real.sin_sq_eq_half_sub,
    show 2 * ((φ - θ) / 2) = φ - θ by ring]
  ring

/-- The distance of two points of a parallel. -/
theorem norm_gamma_sub_same {h : ℝ} (hh : h ∈ Icc (-1 : ℝ) 1) (φ θ : ℝ) :
    ‖gamma h φ - gamma h θ‖ = 2 * √(1 - h ^ 2) * |Real.sin ((φ - θ) / 2)| := by
  have hD : parDist h h = 0 := by
    have hv : √(1 - h ^ 2) * √(1 - h ^ 2) = 1 - h ^ 2 :=
      Real.mul_self_sqrt (by nlinarith [hh.1, hh.2])
    rw [parDist, hv]
    ring_nf
    exact Real.sqrt_zero
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [norm_gamma_sub_sq' hh hh, hD, mul_pow, mul_pow, sq_abs,
    Real.mul_self_sqrt (by nlinarith [hh.1, hh.2]),
    Real.sq_sqrt (by nlinarith [hh.1, hh.2])]
  ring

/-- The distance of two points is at least the distance of their parallels. -/
theorem parDist_le {c h : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) (hh : h ∈ Icc (-1 : ℝ) 1) (φ θ : ℝ) :
    parDist c h ≤ ‖gamma c φ - gamma h θ‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_gamma_sub_sq' hc hh]
  exact le_add_of_nonneg_right (by positivity)

/-- The distance of the parallels is attained at the points of the same longitude. -/
theorem parDist_eq {c h : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) (hh : h ∈ Icc (-1 : ℝ) 1) (φ : ℝ) :
    ‖gamma c φ - gamma h φ‖ = parDist c h := by
  refine (sq_eq_sq₀ (norm_nonneg _) (show 0 ≤ parDist c h from Real.sqrt_nonneg _)).1 ?_
  simp [norm_gamma_sub_sq' hc hh]

/-- The distance of the parallels is symmetric. -/
theorem parDist_comm (c h : ℝ) : parDist c h = parDist h c := by simp [parDist, mul_comm]

/-- The reflection `h ↦ -h` preserves the distance of the parallels. -/
theorem parDist_neg (c h : ℝ) : parDist (-c) (-h) = parDist c h := by simp [parDist]

/-- `γ_h` is Lipschitz with constant `√(1-h²)`. -/
theorem norm_gamma_sub_same_le {h : ℝ} (hh : h ∈ Icc (-1 : ℝ) 1) (φ θ : ℝ) :
    ‖gamma h φ - gamma h θ‖ ≤ √(1 - h ^ 2) * |φ - θ| := by
  rw [norm_gamma_sub_same hh]
  have h1 : |Real.sin ((φ - θ) / 2)| ≤ |φ - θ| / 2 := by
    refine Real.abs_sin_le_abs.trans_eq ?_
    rw [abs_div, abs_two]
  calc 2 * √(1 - h ^ 2) * |Real.sin ((φ - θ) / 2)|
      ≤ 2 * √(1 - h ^ 2) * (|φ - θ| / 2) := by gcongr
    _ = √(1 - h ^ 2) * |φ - θ| := by ring

/-- Among `A` equidistributed points of `Q_h` there is one at distance at most `π √(1-h²) / A` of a
given point of the parallel. -/
theorem exists_norm_gamma_sub_le {h : ℝ} (hh : h ∈ Icc (-1 : ℝ) 1) {A : ℕ} (hA : 1 ≤ A)
    (α φ : ℝ) :
    ∃ i < A, ‖gamma h φ - gamma h (α + 2 * Real.pi * i / A)‖ ≤
      √(1 - h ^ 2) * Real.pi / A := by
  have : (0 : ℝ) < A := by exact_mod_cast hA
  have hAz : (0 : ℤ) < A := by exact_mod_cast hA
  set t : ℝ := (φ - α) * A / (2 * Real.pi) with ht
  set n : ℤ := round t
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = n % A :=
    ⟨(n % A).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ hAz.ne')⟩
  refine ⟨i, by exact_mod_cast hi ▸ Int.emod_lt_of_pos n hAz, ?_⟩
  have hdiv : (i : ℝ) + A * (n / A : ℤ) = n := by exact_mod_cast hi ▸ Int.emod_add_mul_ediv n A
  have hper : gamma h (α + 2 * Real.pi * i / A) =
      gamma h (α + 2 * Real.pi * n / A - (n / A : ℤ) * (2 * Real.pi)) := by
    congr 1
    rw [← hdiv]
    field_simp
    ring
  have hper' : ∀ x : ℝ, ∀ k : ℤ, gamma h (x - k * (2 * Real.pi)) = gamma h x := fun x k ↦ by
    simp only [gamma, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
  rw [hper, hper']
  refine (norm_gamma_sub_same_le hh _ _).trans ?_
  rw [mul_div_assoc (√(1 - h ^ 2))]
  gcongr
  have h1 : φ - (α + 2 * Real.pi * n / A) = 2 * Real.pi / A * (t - n) := by
    rw [ht]
    field_simp
    ring
  rw [h1, abs_mul, abs_of_nonneg (by positivity)]
  calc 2 * Real.pi / A * |t - n| ≤ 2 * Real.pi / A * (1 / 2) := by
        gcongr
        exact abs_sub_round t
    _ = Real.pi / A := by ring

/-- The upper bound of Lemma 4.1, for all the heights:
`dist(Q_c, Q_h) (√(1-c²) + √(1-h²)) ≤ 2 |h - c|`. -/
theorem parDist_mul_le {c h : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) (hh : h ∈ Icc (-1 : ℝ) 1) :
    parDist c h * (√(1 - c ^ 2) + √(1 - h ^ 2)) ≤ 2 * |h - c| := by
  have hu : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith [hc.1, hc.2])
  have hv : √(1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt (by nlinarith [hh.1, hh.2])
  have h1 : (√(1 - c ^ 2) + √(1 - h ^ 2)) ^ 2 ≤
      2 * (1 - h * c + √(1 - c ^ 2) * √(1 - h ^ 2)) := by
    nlinarith [sq_nonneg (h - c)]
  refine le_of_sq_le_sq ?_ (by positivity)
  calc (parDist c h * (√(1 - c ^ 2) + √(1 - h ^ 2))) ^ 2
      ≤ parDist c h ^ 2 * (2 * (1 - h * c + √(1 - c ^ 2) * √(1 - h ^ 2))) := by
        rw [mul_pow]; gcongr
    _ = (2 * |h - c|) ^ 2 := by
        rw [mul_pow, sq_abs]; linear_combination 2 * parDist_sq_mul hc hh

/-- The lower bound of Lemma 4.1, for all the heights:
`|h - c| ≤ dist(Q_c, Q_h) √(1 - hc)`. -/
theorem abs_sub_le_parDist_mul {c h : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) (hh : h ∈ Icc (-1 : ℝ) 1) :
    |h - c| ≤ parDist c h * √(1 - h * c) := by
  have h1 := sqrt_mul_sqrt_le hc hh
  have h0 : 0 ≤ 1 - h * c := le_trans (by positivity) h1
  have hD : 0 ≤ parDist c h := Real.sqrt_nonneg _
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt h0]
  have h2 : parDist c h ^ 2 * (1 - h * c + √(1 - c ^ 2) * √(1 - h ^ 2)) ≤
      parDist c h ^ 2 * (2 * (1 - h * c)) := by
    gcongr
    linarith
  linarith [parDist_sq_mul hc hh]

/-- `|√(1-c²) - √(1-h²)| ≤ dist(Q_c, Q_h)`. -/
theorem abs_sqrt_sub_sqrt_le {c h : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) (hh : h ∈ Icc (-1 : ℝ) 1) :
    |√(1 - c ^ 2) - √(1 - h ^ 2)| ≤ parDist c h := by
  have hu : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith [hc.1, hc.2])
  have hv : √(1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt (by nlinarith [hh.1, hh.2])
  refine abs_le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [parDist_sq hc hh]
  nlinarith [sq_nonneg (h - c)]

/-- The distance of the parallels in terms of the polar angles. -/
private lemma parDist_sq_arccos {c h : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) (hh : h ∈ Icc (-1 : ℝ) 1) :
    parDist c h ^ 2 = 2 - 2 * Real.cos (Real.arccos h - Real.arccos c) := by
  rw [parDist_sq hc hh, Real.cos_sub, Real.cos_arccos hc.1 hc.2, Real.cos_arccos hh.1 hh.2,
    Real.sin_arccos, Real.sin_arccos]
  ring

/-- The distance of the parallels is monotone. -/
theorem parDist_mono {t x y c : ℝ} (ht : -1 ≤ t) (htx : t ≤ x) (hxy : x ≤ y) (hyc : y ≤ c)
    (hc : c ≤ 1) : parDist y x ≤ parDist c t := by
  have hx : x ∈ Icc (-1 : ℝ) 1 := ⟨ht.trans htx, hxy.trans (hyc.trans hc)⟩
  have hy : y ∈ Icc (-1 : ℝ) 1 := ⟨hx.1.trans hxy, hyc.trans hc⟩
  have hc' : c ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.trans hyc, hc⟩
  have ht' : t ∈ Icc (-1 : ℝ) 1 := ⟨ht, htx.trans hx.2⟩
  have h1 := Real.arccos_le_arccos htx
  have h2 := Real.arccos_le_arccos hxy
  have h3 := Real.arccos_le_arccos hyc
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [parDist_sq_arccos hy hx, parDist_sq_arccos hc' ht']
  have h4 : Real.cos (Real.arccos t - Real.arccos c) ≤
      Real.cos (Real.arccos x - Real.arccos y) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith)
      (by linarith [Real.arccos_le_pi t, Real.arccos_nonneg c]) (by linarith)
  linarith

/-- **Lemma 4.1.** -/
theorem lemma4_1 : ∃ K : ℝ, 0 < K ∧ ∀ h ∈ Ioo (-1 : ℝ) 1, ∀ c ∈ Ioo (-1 : ℝ) 1, |h| ≤ |c| →
    |h - c| ≤ 1 / 4 →
    K⁻¹ * (|h - c| / √(1 - h ^ 2)) ≤ parDist c h ∧ parDist c h ≤ K * (|h - c| / √(1 - h ^ 2)) ∧
      |h - c| / √(1 - h ^ 2) ≤ |h - c| / √(1 - c ^ 2) := by
  refine ⟨2, two_pos, fun h hh c hc hle hsmall ↦ ?_⟩
  have hh' : h ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hh
  have hc' : c ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hc
  have hv2 : 0 < 1 - h ^ 2 := by nlinarith [hh.1, hh.2]
  have hu2 : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  have hv : 0 < √(1 - h ^ 2) := Real.sqrt_pos.2 hv2
  have hu : 0 < √(1 - c ^ 2) := Real.sqrt_pos.2 hu2
  have hD : 0 ≤ parDist c h := Real.sqrt_nonneg _
  have hsq : h ^ 2 ≤ c ^ 2 := sq_le_sq.2 hle
  have huv : √(1 - c ^ 2) ≤ √(1 - h ^ 2) := Real.sqrt_le_sqrt (by linarith)
  refine ⟨?_, ?_, by gcongr⟩
  · have h1 : √(1 - h * c) ≤ 2 * √(1 - h ^ 2) := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hv2.le]
      rcases le_or_gt 0 (h * c) with hpos | hneg
      · have h2 : h ^ 2 ≤ h * c := by
          have h3 : h ^ 2 ≤ |h| * |c| := by
            rw [← sq_abs, sq]; gcongr
          rwa [← abs_mul, abs_of_nonneg hpos] at h3
        linarith
      · have h2 : |h - c| = |h| + |c| := by
          rcases mul_neg_iff.1 hneg with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · rw [abs_of_pos h3, abs_of_neg h4, abs_of_pos (by linarith)]; ring
          · rw [abs_of_neg h3, abs_of_pos h4, abs_of_neg (by linarith)]; ring
        have h3 : |h| ≤ 1 / 4 := by linarith [abs_nonneg c]
        have h4 : h ^ 2 ≤ (1 / 4) ^ 2 := by rw [← sq_abs]; gcongr
        have h5 : |h * c| ≤ 1 := by
          rw [abs_mul]
          calc |h| * |c| ≤ 1 * 1 := mul_le_mul (abs_le.2 hh') (abs_le.2 hc') (abs_nonneg _)
                zero_le_one
            _ = 1 := one_mul 1
        linarith [(abs_le.1 h5).1]
    rw [inv_mul_le_iff₀ two_pos, div_le_iff₀ hv]
    calc |h - c| ≤ parDist c h * √(1 - h * c) := abs_sub_le_parDist_mul hc' hh'
      _ ≤ parDist c h * (2 * √(1 - h ^ 2)) := by gcongr
      _ = 2 * parDist c h * √(1 - h ^ 2) := by ring
  · rw [← mul_div_assoc, le_div_iff₀ hv]
    refine le_trans ?_ (parDist_mul_le hc' hh')
    gcongr
    exact le_add_of_nonneg_left hu.le

/-! ### The mean value of the logarithm over a parallel -/

/-- The mean value `f_p(h)` of `log |p - q|` when `q` is in the parallel `Q_h`. -/
def meanLog (p : E3) (h : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in 0..2 * Real.pi, Real.log ‖p - gamma h θ‖

/-- `|b e^{it} - a|² = a² + b² - 2ab cos t` for real `a`, `b`. -/
private lemma norm_circleMap_sub_ofReal_sq (a b t : ℝ) :
    ‖circleMap 0 b t - a‖ ^ 2 = a ^ 2 + b ^ 2 - 2 * a * b * Real.cos t := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [circleMap_zero, Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  linear_combination b ^ 2 * Real.sin_sq_add_cos_sq t

/-- A point of the sphere and a parallel: the distances are those from a point of the plane
to a circle, with `α = √((1+h)(1-c))` and `β = √((1-h)(1+c))`. -/
private lemma exists_norm_sub_gamma_eq (p : S2) {h : ℝ} (hh : h ∈ Icc (-1 : ℝ) 1) :
    ∃ α β φ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α ^ 2 = (1 + h) * (1 - (p : E3) 2) ∧
      β ^ 2 = (1 - h) * (1 + (p : E3) 2) ∧
      ∀ θ, ‖(p : E3) - gamma h θ‖ = ‖circleMap 0 β (θ - φ) - α‖ := by
  obtain ⟨φ, -, hφ⟩ := exists_eq_gamma p
  have hc := height_mem p
  set c := (p : E3) 2
  have h1 : 0 ≤ (1 + h) * (1 - c) := mul_nonneg (by linarith [hh.1]) (by linarith [hc.2])
  have h2 : 0 ≤ (1 - h) * (1 + c) := mul_nonneg (by linarith [hh.2]) (by linarith [hc.1])
  have h3 : √((1 + h) * (1 - c)) * √((1 - h) * (1 + c)) = √(1 - c ^ 2) * √(1 - h ^ 2) := by
    rw [← Real.sqrt_mul h1, ← Real.sqrt_mul (by nlinarith [hc.1, hc.2])]
    congr 1
    ring
  refine ⟨_, _, φ, Real.sqrt_nonneg _, Real.sqrt_nonneg _, Real.sq_sqrt h1, Real.sq_sqrt h2,
    fun θ ↦ ?_⟩
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [hφ, norm_gamma_sub_sq hc hh, norm_circleMap_sub_ofReal_sq, Real.sq_sqrt h1,
    Real.sq_sqrt h2, ← neg_sub θ φ, Real.cos_neg]
  linear_combination 2 * Real.cos (θ - φ) * h3

/-- The integrand of `f_p(h)` is integrable, also when `p ∈ Q_h`. -/
theorem intervalIntegrable_log_norm_sub_gamma (p : S2) {h : ℝ} (hh : h ∈ Icc (-1 : ℝ) 1)
    (a b : ℝ) :
    IntervalIntegrable (fun θ ↦ Real.log ‖(p : E3) - gamma h θ‖) volume a b := by
  obtain ⟨α, β, φ, -, -, -, -, hn⟩ := exists_norm_sub_gamma_eq p hh
  simp_rw [hn]
  have hper : Function.Periodic (fun t ↦ Real.log ‖circleMap 0 β t - α‖) (2 * Real.pi) :=
    (periodic_circleMap 0 β).comp fun z ↦ Real.log ‖z - α‖
  have h0 : CircleIntegrable (fun z ↦ Real.log ‖z - α‖) 0 β :=
    MeromorphicOn.circleIntegrable_log_norm (fun _ _ ↦ by fun_prop)
  have h1 := hper.intervalIntegrable Real.two_pi_pos.ne' (t := 0) (by rw [zero_add]; exact h0)
  simpa using (h1 (a - φ) (b - φ)).comp_sub_right φ

/-- The mean value of `log |z - a|` over the circle of radius `b` is `log (max a b)`. -/
private lemma circleAverage_log_norm_sub_ofReal {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.circleAverage (fun z ↦ Real.log ‖z - a‖) 0 b = Real.log (max a b) := by
  rcases hb.eq_or_lt with rfl | hb'
  · rw [Real.circleAverage_zero, max_eq_left ha]
    simp [abs_of_nonneg ha]
  · rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hb'.ne', zero_sub, norm_neg,
      Complex.norm_of_nonneg ha, Real.posLog_eq_log_max_one (by positivity),
      ← Real.log_mul hb'.ne' (by positivity), mul_max_of_nonneg _ _ hb, mul_one,
      mul_inv_cancel_left₀ hb'.ne', max_comm]

/-- **Lemma 5.3**, the formula `f_p(h) = ½ log (1 - hc + |h - c|)`. -/
theorem lemma5_3 (p : S2) {h : ℝ} (hh : h ∈ Icc (-1 : ℝ) 1) :
    meanLog p h = 1 / 2 * Real.log (1 - h * (p : E3) 2 + |h - (p : E3) 2|) := by
  obtain ⟨α, β, φ, hα, hβ, hα2, hβ2, hn⟩ := exists_norm_sub_gamma_eq p hh
  set c := (p : E3) 2
  have hper : Function.Periodic (fun t ↦ Real.log ‖circleMap 0 β t - α‖) (2 * Real.pi) :=
    (periodic_circleMap 0 β).comp fun z ↦ Real.log ‖z - α‖
  have h1 : meanLog p h = Real.circleAverage (fun z ↦ Real.log ‖z - α‖) 0 β := by
    rw [meanLog, Real.circleAverage_def, smul_eq_mul]
    congr 1
    simp_rw [hn]
    rw [intervalIntegral.integral_comp_sub_right
      (fun t ↦ Real.log ‖circleMap 0 β t - α‖), zero_sub, sub_eq_neg_add (2 * Real.pi)]
    simpa using hper.intervalIntegral_add_eq (-φ) 0
  have h2 : max α β ^ 2 = 1 - h * c + |h - c| := by
    have h3 : max α β ^ 2 = max (α ^ 2) (β ^ 2) := by
      rcases le_total α β with hab | hab
      · rw [max_eq_right hab, max_eq_right (pow_le_pow_left₀ hα hab 2)]
      · rw [max_eq_left hab, max_eq_left (pow_le_pow_left₀ hβ hab 2)]
    rw [h3, hα2, hβ2, show (1 + h) * (1 - c) = 1 - h * c + (h - c) by ring,
      show (1 - h) * (1 + c) = 1 - h * c + -(h - c) by ring, max_add_add_left,
      ← abs_eq_max_neg]
  rw [h1, circleAverage_log_norm_sub_ofReal hα hβ, ← h2, Real.log_pow]
  push_cast
  ring

/-- **Lemma 5.3**, the case `h ≥ c`. -/
theorem lemma5_3_of_le (p : S2) {h : ℝ} (hh : h ∈ Ioc (-1 : ℝ) 1)
    (hc : (p : E3) 2 < 1) (hle : (p : E3) 2 ≤ h) :
    meanLog p h = 1 / 2 * (Real.log (1 + h) + Real.log (1 - (p : E3) 2)) := by
  rw [lemma5_3 p (Ioc_subset_Icc_self hh), abs_of_nonneg (sub_nonneg.2 hle),
    ← Real.log_mul (by linarith [hh.1]) (by linarith)]
  congr 2
  ring

/-- **Lemma 5.3**, the case `h ≤ c`. -/
theorem lemma5_3_of_ge (p : S2) {h : ℝ} (hh : h ∈ Ico (-1 : ℝ) 1)
    (hc : -1 < (p : E3) 2) (hle : h ≤ (p : E3) 2) :
    meanLog p h = 1 / 2 * (Real.log (1 - h) + Real.log (1 + (p : E3) 2)) := by
  rw [lemma5_3 p (Ico_subset_Icc_self hh), abs_of_nonpos (sub_nonpos.2 hle),
    ← Real.log_mul (by linarith [hh.2]) (by linarith)]
  congr 2
  ring

/-- The mean value of the inverse of `|b e^{it} - a|²`, by the Poisson kernel. -/
private lemma integral_inv_sq_add_sq_sub_cos {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∫ t in 0..2 * Real.pi, (a ^ 2 + b ^ 2 - 2 * a * b * Real.cos t)⁻¹ =
      2 * Real.pi / (b ^ 2 - a ^ 2) := by
  have hb : 0 < b := ha.trans_lt hab
  have hne : b ^ 2 - a ^ 2 ≠ 0 := (sub_pos.2 (pow_lt_pow_left₀ hab ha two_ne_zero)).ne'
  have hw : (a : ℂ) ∈ ball (0 : ℂ) b := by
    rwa [mem_ball_zero_iff, Complex.norm_of_nonneg ha]
  have h1 := (diffContOnCl_const (c := (1 : ℂ))).circleAverage_poissonKernel_smul hw
  have h2 : ∀ t, (poissonKernel 0 a • fun _ ↦ (1 : ℂ)) (circleMap 0 b t) =
      (((b ^ 2 - a ^ 2) * (a ^ 2 + b ^ 2 - 2 * a * b * Real.cos t)⁻¹ : ℝ) : ℂ) := fun t ↦ by
    rw [Pi.smul_apply', Complex.real_smul, mul_one, poissonKernel_def, sub_zero, sub_zero,
      norm_circleMap_zero, norm_circleMap_sub_ofReal_sq, Complex.norm_of_nonneg ha,
      abs_of_pos hb, div_eq_mul_inv]
  simp only [Real.circleAverage_def, h2, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_const_mul, Complex.real_smul] at h1
  have h3 := Complex.ofReal_eq_one.1 (by rw [Complex.ofReal_mul]; exact h1)
  have hpi := Real.pi_ne_zero
  field_simp at h3 ⊢
  linear_combination h3

/-- **Lemma 5.4.** -/
theorem lemma5_4 (p : S2) {h : ℝ} (hh : h ∈ Icc (-1 : ℝ) 1) (hne : h ≠ (p : E3) 2) :
    (2 * Real.pi)⁻¹ * ∫ θ in 0..2 * Real.pi, 1 / ‖(p : E3) - gamma h θ‖ ^ 2 =
      1 / (2 * |h - (p : E3) 2|) := by
  obtain ⟨α, β, φ, hα, hβ, hα2, hβ2, hn⟩ := exists_norm_sub_gamma_eq p hh
  set c := (p : E3) 2
  have hsub : α ^ 2 - β ^ 2 = 2 * (h - c) := by rw [hα2, hβ2]; ring
  have hper : Function.Periodic
      (fun t ↦ (α ^ 2 + β ^ 2 - 2 * α * β * Real.cos t)⁻¹) (2 * Real.pi) :=
    Real.cos_periodic.comp fun x ↦ (α ^ 2 + β ^ 2 - 2 * α * β * x)⁻¹
  have h1 : ∫ θ in 0..2 * Real.pi, 1 / ‖(p : E3) - gamma h θ‖ ^ 2 =
      ∫ t in 0..2 * Real.pi, (α ^ 2 + β ^ 2 - 2 * α * β * Real.cos t)⁻¹ := by
    simp_rw [hn, one_div, norm_circleMap_sub_ofReal_sq]
    rw [intervalIntegral.integral_comp_sub_right
      (fun t ↦ (α ^ 2 + β ^ 2 - 2 * α * β * Real.cos t)⁻¹), zero_sub,
      sub_eq_neg_add (2 * Real.pi)]
    simpa using hper.intervalIntegral_add_eq (-φ) 0
  have h2 : ∫ t in 0..2 * Real.pi, (α ^ 2 + β ^ 2 - 2 * α * β * Real.cos t)⁻¹ =
      2 * Real.pi / |α ^ 2 - β ^ 2| := by
    have hne' : α ≠ β := fun hab ↦ hne (by rw [hab, sub_self] at hsub; linarith)
    rcases hne'.lt_or_gt with hab | hab
    · rw [integral_inv_sq_add_sq_sub_cos hα hab, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hα hab.le 2))]
    · rw [abs_of_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hβ hab.le 2)),
        ← integral_inv_sq_add_sq_sub_cos hβ hab]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [h1, h2, hsub, abs_mul, abs_two]
  have hpi := Real.pi_ne_zero
  field_simp

/-! ### The derivatives of the logarithm along a parallel -/

/-- The function `R(c, z) = 6 √(1-c²) (1-z²) + 8 (1-z²)^{3/2}`. -/
def bigR (c z : ℝ) : ℝ := 6 * √(1 - c ^ 2) * (1 - z ^ 2) + 8 * √(1 - z ^ 2) ^ 3

/-- The logarithm is smooth along a parallel, out of the pole. -/
theorem contDiffAt_log_norm_sub_gamma {p : E3} {h θ : ℝ} (hne : p ≠ gamma h θ) (n : ℕ) :
    ContDiffAt ℝ n (fun θ ↦ Real.log ‖p - gamma h θ‖) θ := by
  have hg : ContDiff ℝ n (gamma h) := by
    refine contDiff_euclidean.2 fun i ↦ ?_
    fin_cases i
    exacts [show ContDiff ℝ n fun θ ↦ √(1 - h ^ 2) * Real.cos θ by fun_prop,
      show ContDiff ℝ n fun θ ↦ √(1 - h ^ 2) * Real.sin θ by fun_prop, contDiff_const]
  exact ((contDiffAt_const.sub hg.contDiffAt).norm ℝ (sub_ne_zero.2 hne)).log
    (norm_ne_zero_iff.2 (sub_ne_zero.2 hne))

/-- The first three derivatives of `½ log G`, where `G = A - 2 w cos (φ - θ)`. -/
private lemma iteratedDeriv_half_log {A w φ θ : ℝ} (hG : A - 2 * (w * Real.cos (φ - θ)) ≠ 0) :
    let G := A - 2 * (w * Real.cos (φ - θ))
    let s := w * Real.sin (φ - θ)
    let k := w * Real.cos (φ - θ)
    let F := fun t ↦ 1 / 2 * Real.log (A - 2 * (w * Real.cos (φ - t)))
    iteratedDeriv 2 F θ = k / G - 2 * s ^ 2 / G ^ 2 ∧
      iteratedDeriv 3 F θ = s / G + 6 * k * s / G ^ 2 - 8 * s ^ 3 / G ^ 3 := by
  intro G s k F
  have hsin : ∀ t, HasDerivAt (fun t ↦ w * Real.sin (φ - t)) (-(w * Real.cos (φ - t))) t :=
    fun t ↦ (((hasDerivAt_id t).const_sub φ).sin.const_mul w).congr_deriv (by simp)
  have hcos : ∀ t, HasDerivAt (fun t ↦ w * Real.cos (φ - t)) (w * Real.sin (φ - t)) t :=
    fun t ↦ (((hasDerivAt_id t).const_sub φ).cos.const_mul w).congr_deriv (by simp)
  have hg : ∀ t, HasDerivAt (fun t ↦ A - 2 * (w * Real.cos (φ - t)))
      (-(2 * (w * Real.sin (φ - t)))) t := fun t ↦ ((hcos t).const_mul 2).const_sub A
  have hnear : ∀ᶠ t in nhds θ, A - 2 * (w * Real.cos (φ - t)) ≠ 0 :=
    (hg θ).continuousAt.eventually_ne hG
  have h1 : deriv F =ᶠ[nhds θ]
      fun t ↦ -(w * Real.sin (φ - t)) / (A - 2 * (w * Real.cos (φ - t))) := by
    filter_upwards [hnear] with t ht
    refine ((((hg t).log ht).const_mul (1 / 2)).congr_deriv ?_).deriv
    ring
  have h2 : deriv (deriv F) =ᶠ[nhds θ] fun t ↦
      w * Real.cos (φ - t) / (A - 2 * (w * Real.cos (φ - t))) -
        2 * (w * Real.sin (φ - t)) ^ 2 / (A - 2 * (w * Real.cos (φ - t))) ^ 2 := by
    filter_upwards [h1.deriv, hnear] with t ht ht0
    rw [ht]
    refine (((hsin t).neg.div (hg t) ht0).congr_deriv ?_).deriv
    simp only [Pi.neg_apply]
    field_simp
  have h3 : deriv (deriv (deriv F)) θ = s / G + 6 * k * s / G ^ 2 - 8 * s ^ 3 / G ^ 3 := by
    rw [h2.deriv_eq]
    refine ((((hcos θ).div (hg θ) hG).sub
      ((((hsin θ).pow 2).const_mul 2).div ((hg θ).pow 2) (pow_ne_zero 2 hG))).congr_deriv
        ?_).deriv
    simp only [Pi.pow_apply, s, k, G]
    generalize A - 2 * (w * Real.cos (φ - θ)) = Γ at hG ⊢
    generalize w * Real.sin (φ - θ) = σ
    generalize w * Real.cos (φ - θ) = κ
    field_simp
    ring
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  exact ⟨h2.eq_of_nhds, h3⟩

/-- (14)–(16) The data of the derivatives of `log |p - γ_h(θ)|`. -/
private lemma exists_log_norm_sub_gamma_data (p : S2) {h : ℝ} (hh : h ∈ Icc (-1 : ℝ) 1)
    (θ : ℝ) :
    ∃ A w φ : ℝ,
      (fun t ↦ Real.log ‖(p : E3) - gamma h t‖) =
        (fun t ↦ 1 / 2 * Real.log (A - 2 * (w * Real.cos (φ - t)))) ∧
      A - 2 * (w * Real.cos (φ - θ)) = ‖(p : E3) - gamma h θ‖ ^ 2 ∧
      |w * Real.cos (φ - θ)| ≤ √(1 - (p : E3) 2 ^ 2) * √(1 - h ^ 2) ∧
      |w * Real.sin (φ - θ)| ≤ √(1 - h ^ 2) * ‖(p : E3) - gamma h θ‖ := by
  obtain ⟨φ, -, hφ⟩ := exists_eq_gamma p
  have hc := height_mem p
  set c := (p : E3) 2
  have hu : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith [hc.1, hc.2])
  have hv : √(1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt (by nlinarith [hh.1, hh.2])
  have hG : ∀ t, ‖(p : E3) - gamma h t‖ ^ 2 =
      2 - 2 * (h * c) - 2 * (√(1 - c ^ 2) * √(1 - h ^ 2) * Real.cos (φ - t)) := fun t ↦ by
    rw [hφ, norm_gamma_sub_sq hc hh]; ring
  refine ⟨2 - 2 * (h * c), √(1 - c ^ 2) * √(1 - h ^ 2), φ, ?_, (hG θ).symm, ?_, ?_⟩
  · funext t
    rw [← hG, Real.log_pow]
    push_cast
    ring
  · rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  · have h1 : (√(1 - c ^ 2) * Real.sin (φ - θ)) ^ 2 ≤ ‖(p : E3) - gamma h θ‖ ^ 2 := by
      set d := φ - θ
      set x := √(1 - c ^ 2) * √(1 - h ^ 2) * Real.cos d + h * c with hx
      have h2 : 1 - x ^ 2 - (√(1 - c ^ 2) * Real.sin d) ^ 2 =
          (c * √(1 - h ^ 2) - h * √(1 - c ^ 2) * Real.cos d) ^ 2 := by
        rw [hx]
        linear_combination (-(√(1 - c ^ 2) ^ 2)) * Real.sin_sq_add_cos_sq d -
          (√(1 - c ^ 2) ^ 2 * Real.cos d ^ 2 + c ^ 2) * hv - (1 - h ^ 2 * 0) * hu
      have h3 : ‖(p : E3) - gamma h θ‖ ^ 2 = 2 - 2 * x := by rw [hG, hx]; ring
      nlinarith [sq_nonneg (1 - x),
        sq_nonneg (c * √(1 - h ^ 2) - h * √(1 - c ^ 2) * Real.cos d)]
    have h4 := abs_le_of_sq_le_sq h1 (norm_nonneg _)
    calc |√(1 - c ^ 2) * √(1 - h ^ 2) * Real.sin (φ - θ)|
        = √(1 - h ^ 2) * |√(1 - c ^ 2) * Real.sin (φ - θ)| := by
          rw [← abs_of_nonneg (Real.sqrt_nonneg (1 - h ^ 2)), ← abs_mul,
            abs_of_nonneg (Real.sqrt_nonneg (1 - h ^ 2))]
          ring_nf
      _ ≤ √(1 - h ^ 2) * ‖(p : E3) - gamma h θ‖ := by gcongr

/-- (14)–(16) The second derivative of the logarithm along a parallel. -/
theorem abs_iteratedDeriv_two_le (p : S2) {h : ℝ} (hh : h ∈ Icc (-1 : ℝ) 1) {θ : ℝ}
    (hne : (p : E3) ≠ gamma h θ) :
    |iteratedDeriv 2 (fun θ ↦ Real.log ‖(p : E3) - gamma h θ‖) θ| ≤
      (√(1 - (p : E3) 2 ^ 2) * √(1 - h ^ 2) + 2 * (1 - h ^ 2)) / ‖(p : E3) - gamma h θ‖ ^ 2 := by
  obtain ⟨A, w, φ, hF, hG, hk, hs⟩ := exists_log_norm_sub_gamma_data p hh θ
  have hr : 0 < ‖(p : E3) - gamma h θ‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hv : √(1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt (by nlinarith [hh.1, hh.2])
  rw [hF, (iteratedDeriv_half_log (hG ▸ (pow_pos hr 2).ne')).1, hG, ← hv]
  set r := ‖(p : E3) - gamma h θ‖
  set v := √(1 - h ^ 2)
  set u := √(1 - (p : E3) 2 ^ 2)
  set s := w * Real.sin (φ - θ)
  set k := w * Real.cos (φ - θ)
  rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_div, abs_of_nonneg (sq_nonneg r), abs_of_nonneg (sq_nonneg (r ^ 2)),
    abs_of_nonneg (show 0 ≤ 2 * s ^ 2 by positivity), ← sq_abs s]
  calc |k| / r ^ 2 + 2 * |s| ^ 2 / (r ^ 2) ^ 2
      ≤ u * v / r ^ 2 + 2 * (v * r) ^ 2 / (r ^ 2) ^ 2 := by gcongr
    _ = (u * v + 2 * v ^ 2) / r ^ 2 := by field_simp

/-- **Lemma 5.1.** -/
theorem lemma5_1 (p : S2) {h : ℝ} (hh : h ∈ Icc (-1 : ℝ) 1) {θ : ℝ}
    (hne : (p : E3) ≠ gamma h θ) :
    |iteratedDeriv 3 (fun θ ↦ Real.log ‖(p : E3) - gamma h θ‖) θ| ≤
      √(1 - h ^ 2) / ‖(p : E3) - gamma h θ‖ +
        bigR ((p : E3) 2) h / ‖(p : E3) - gamma h θ‖ ^ 3 := by
  obtain ⟨A, w, φ, hF, hG, hk, hs⟩ := exists_log_norm_sub_gamma_data p hh θ
  have hr : 0 < ‖(p : E3) - gamma h θ‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hv : √(1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt (by nlinarith [hh.1, hh.2])
  rw [hF, (iteratedDeriv_half_log (hG ▸ (pow_pos hr 2).ne')).2, hG, bigR, ← hv]
  set r := ‖(p : E3) - gamma h θ‖
  set v := √(1 - h ^ 2)
  set u := √(1 - (p : E3) 2 ^ 2)
  set s := w * Real.sin (φ - θ)
  set k := w * Real.cos (φ - θ)
  rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
  have h1 : |s / r ^ 2 + 6 * k * s / (r ^ 2) ^ 2 - 8 * s ^ 3 / (r ^ 2) ^ 3| ≤
      |s| / r ^ 2 + 6 * |k| * |s| / (r ^ 2) ^ 2 + 8 * |s| ^ 3 / (r ^ 2) ^ 3 := by
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans_eq ?_) (le_of_eq ?_))
    · simp [abs_div, abs_mul]
    · simp [abs_div, abs_mul]
  refine h1.trans ?_
  calc |s| / r ^ 2 + 6 * |k| * |s| / (r ^ 2) ^ 2 + 8 * |s| ^ 3 / (r ^ 2) ^ 3
      ≤ v * r / r ^ 2 + 6 * (u * v) * (v * r) / (r ^ 2) ^ 2 + 8 * (v * r) ^ 3 / (r ^ 2) ^ 3 := by
        gcongr
    _ = v / r + (6 * u * v ^ 2 + 8 * v ^ 3) / r ^ 3 := by field_simp; ring

end OptimalCondition
