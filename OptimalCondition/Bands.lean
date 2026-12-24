/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalCondition.Parallel
public import OptimalCondition.Quadrature

/-!
# Comparison of integrals on parallels and bands (Lemmas 5.5, 5.6, 6.2)

The mean value of `log |p - w|` over the band `h - ε ≤ ⟨w, e₃⟩ ≤ h + ε` is
`(2ε)⁻¹ ∫_{h-ε}^{h+ε} f_p(t) dt`; it is compared with the midpoint rule `f_p(h)` and the Simpson
rule.
-/

public section

open MeasureTheory Set

namespace OptimalCondition

/-! ### The function `f_p` as a function of the height of `p` -/

/-- `f_p(t)` for a point `p` of height `c`: `½ log max((1+t)(1-c), (1-t)(1+c))`. -/
private noncomputable def phi (c t : ℝ) : ℝ :=
  1 / 2 * Real.log (max ((1 + t) * (1 - c)) ((1 - t) * (1 + c)))

private theorem meanLog_eq_phi (p : S2) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    meanLog p t = phi ((p : E3) 2) t := by
  rw [lemma5_3 p ht, phi]
  congr 2
  rcases le_total ((p : E3) 2) t with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h), max_eq_left (by nlinarith)]
    ring
  · rw [abs_of_nonpos (sub_nonpos.2 h), max_eq_right (by nlinarith)]
    ring

private theorem phi_of_le {c t : ℝ} (h : c ≤ t) :
    phi c t = 1 / 2 * Real.log ((1 + t) * (1 - c)) := by
  rw [phi, max_eq_left (by nlinarith)]

private theorem phi_of_ge {c t : ℝ} (h : t ≤ c) :
    phi c t = 1 / 2 * Real.log ((1 - t) * (1 + c)) := by
  rw [phi, max_eq_right (by nlinarith)]

private theorem phi_neg (c t : ℝ) : phi c (-t) = phi (-c) t := by
  rw [phi, phi, max_comm]
  congr 3
  ring

private theorem intervalIntegrable_phi {c a b : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1)
    (ha : a ∈ Icc (-1 : ℝ) 1) (hb : b ∈ Icc (-1 : ℝ) 1) :
    IntervalIntegrable (phi c) volume a b := by
  have key (d e : ℝ) (g : ℝ → ℝ) (hg : AnalyticOnNhd ℝ g univ)
      (heq : EqOn (fun t ↦ 1 / 2 * Real.log (g t)) (phi c) (uIcc d e)) :
      IntervalIntegrable (phi c) volume d e := by
    have h : MeromorphicOn g (uIcc d e) := fun x _ ↦ (hg x (mem_univ x)).meromorphicAt
    exact (h.intervalIntegrable_log.const_mul (1 / 2)).congr (heq.mono uIoc_subset_uIcc)
  have h1 : IntervalIntegrable (phi c) volume (-1) c := by
    refine key _ _ (fun t ↦ (1 - t) * (1 + c))
      (fun x _ ↦ (analyticAt_const.sub analyticAt_id).mul analyticAt_const) fun t ht ↦ ?_
    rw [uIcc_of_le hc.1] at ht
    exact (phi_of_ge ht.2).symm
  have h2 : IntervalIntegrable (phi c) volume c 1 := by
    refine key _ _ (fun t ↦ (1 + t) * (1 - c))
      (fun x _ ↦ (analyticAt_const.add analyticAt_id).mul analyticAt_const) fun t ht ↦ ?_
    rw [uIcc_of_le hc.2] at ht
    exact (phi_of_le ht.1).symm
  have h := h1.trans h2
  refine h.mono_set (uIcc_subset_uIcc ?_ ?_) <;> rwa [uIcc_of_le (by norm_num)]

/-- The function `t ↦ f_p(t)` is integrable. -/
theorem intervalIntegrable_meanLog (p : S2) {a b : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1)
    (hb : b ∈ Icc (-1 : ℝ) 1) : IntervalIntegrable (meanLog p) volume a b := by
  have h := intervalIntegrable_phi (height_mem p) ha hb
  refine h.congr fun t ht ↦ (meanLog_eq_phi p ?_).symm
  exact (uIcc_subset_Icc ha hb) (uIoc_subset_uIcc ht)

/-- The integral over a band is `½ ∫ f_p(t) dt`. -/
theorem setIntegral_band_log (p : S2) {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ w in band a b, Real.log ‖(p : E3) - w‖ ∂sigma = 1 / 2 * ∫ t in a..b, meanLog p t := by
  have hm : Measurable fun w : E3 ↦ Real.log ‖(p : E3) - w‖ := by fun_prop
  rw [setIntegral_band hm ha hab hb (integrable_log_norm_sub p).integrableOn]
  have e (t : ℝ) : ∫ θ in 0..2 * Real.pi, Real.log ‖(p : E3) - gamma t θ‖ =
      2 * Real.pi * meanLog p t := by
    rw [meanLog, mul_inv_cancel_left₀ (by positivity)]
  simp only [e]
  rw [intervalIntegral.integral_const_mul]
  field_simp
  ring

/-- `½ ∫_{-1}^{1} f_p(t) dt = -κ`. -/
theorem integral_meanLog (p : S2) : 1 / 2 * ∫ t in (-1 : ℝ)..1, meanLog p t = -kappa := by
  rw [← setIntegral_band_log p le_rfl (by norm_num) le_rfl, band_neg_one_one,
    setIntegral_univ, integral_log_norm_sub]

/-- The average over a band. -/
private theorem average_band (p : S2) {h ε : ℝ} (hε : 0 < ε) (h1 : -1 ≤ h - ε) (h2 : h + ε ≤ 1) :
    1 / ε * ∫ w in band (h - ε) (h + ε), Real.log ‖(p : E3) - w‖ ∂sigma =
      (2 * ε)⁻¹ * ∫ t in (h - ε)..(h + ε), phi ((p : E3) 2) t := by
  have hab : h - ε ≤ h + ε := by linarith
  rw [setIntegral_band_log p h1 hab h2]
  have : ∫ t in (h - ε)..(h + ε), meanLog p t =
      ∫ t in (h - ε)..(h + ε), phi ((p : E3) 2) t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hab] at ht
    exact meanLog_eq_phi p ⟨h1.trans ht.1, ht.2.trans h2⟩
  rw [this]
  ring

/-- If `|x - f| ≤ C` on `[a, b]`, then `x` differs at most `C` from the average of `f`. -/
private theorem abs_sub_average_le {f : ℝ → ℝ} {a b x C : ℝ} (hab : a < b)
    (hf : IntervalIntegrable f volume a b) (h : ∀ t ∈ Icc a b, |x - f t| ≤ C) :
    |x - (b - a)⁻¹ * ∫ t in a..b, f t| ≤ C := by
  have hpos : 0 < b - a := sub_pos.2 hab
  have e : x - (b - a)⁻¹ * ∫ t in a..b, f t = (b - a)⁻¹ * ∫ t in a..b, (x - f t) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hf,
      intervalIntegral.integral_const, smul_eq_mul]
    field_simp
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := C)
    (f := fun t ↦ x - f t) fun t ht ↦ by
      rw [uIoc_of_le hab.le] at ht
      exact h t (Ioc_subset_Icc_self ht)
  rw [Real.norm_eq_abs, abs_of_pos hpos] at this
  rw [e, abs_mul, abs_inv, abs_of_pos hpos, inv_mul_le_iff₀ hpos, mul_comm]
  exact this

/-! ### Away from the point: the quadrature rules -/

private theorem iteratedDeriv_model (C : ℝ) (k : ℕ) {x : ℝ} (hx : -1 < x) :
    iteratedDeriv (k + 1) (fun t ↦ 1 / 2 * (Real.log (1 + t) + C)) x =
      1 / 2 * ((-1) ^ k * k.factorial * (1 + x) ^ (-1 - k : ℤ)) := by
  have hd : deriv (fun t ↦ 1 / 2 * (Real.log (1 + t) + C)) =ᶠ[nhds x]
      fun t ↦ 1 / 2 * (1 + t)⁻¹ := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    have h0 : 1 + t ≠ 0 := by linarith [mem_Ioi.1 ht]
    have := ((((hasDerivAt_id t).const_add 1).log h0).add_const C).const_mul (1 / 2 : ℝ)
    simpa [one_div] using this.deriv
  rw [iteratedDeriv_succ', hd.iteratedDeriv_eq, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_add k (fun y : ℝ ↦ y⁻¹) 1]
  simp only [iteratedDeriv_eq_iterate, iter_deriv_inv]

private theorem abs_iteratedDerivWithin_model (C : ℝ) (k : ℕ) {a b m : ℝ} (hab : a < b)
    (hm : m < 1) (ha : -m ≤ a) :
    ∀ x ∈ Icc a b, |iteratedDerivWithin (k + 1) (fun t ↦ 1 / 2 * (Real.log (1 + t) + C))
      (Icc a b) x| ≤ k.factorial / 2 * ((1 - m) ^ (k + 1))⁻¹ := by
  intro x hx
  have hx1 : -1 < x := by linarith [hx.1]
  have hc : ContDiffAt ℝ (k + 1 : ℕ) (fun t ↦ 1 / 2 * (Real.log (1 + t) + C)) x :=
    contDiffAt_const.mul
      (((contDiffAt_const.add contDiffAt_id).log (by simp; linarith)).add contDiffAt_const)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hc hx,
    iteratedDeriv_model C k hx1]
  have h0 : 0 < 1 - m := by linarith
  have h1 : 1 - m ≤ 1 + x := by linarith [hx.1]
  have e : (-1 - k : ℤ) = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e, zpow_neg, zpow_natCast, abs_mul, abs_mul, abs_mul, abs_inv, abs_pow, abs_pow,
    abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast, abs_of_pos (h0.trans_le h1),
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h2 : ((1 + x) ^ (k + 1))⁻¹ ≤ ((1 - m) ^ (k + 1))⁻¹ :=
    inv_anti₀ (pow_pos h0 _) (pow_le_pow_left₀ h0.le h1 _)
  calc 1 / 2 * ((k.factorial : ℝ) * ((1 + x) ^ (k + 1))⁻¹)
      ≤ 1 / 2 * ((k.factorial : ℝ) * ((1 - m) ^ (k + 1))⁻¹) := by gcongr
    _ = _ := by ring

private theorem contDiffOn_model (C : ℝ) (n : ℕ) {a b : ℝ} (ha : -1 < a) :
    ContDiffOn ℝ n (fun t ↦ 1 / 2 * (Real.log (1 + t) + C)) (Icc a b) :=
  contDiffOn_const.mul (((contDiffOn_const.add contDiffOn_id).log
    fun t ht ↦ by simp; linarith [ht.1]).add contDiffOn_const)

/-- `1 - m² ≤ 2 (1 - m)`. -/
private theorem inv_one_sub_pow_le {m : ℝ} (h0 : 0 ≤ m) (hm : m < 1) (n : ℕ) :
    ((1 - m) ^ n)⁻¹ ≤ 2 ^ n / (1 - m ^ 2) ^ n := by
  have h1 : 0 < 1 - m := by linarith
  have h2 : 0 < 1 - m ^ 2 := by nlinarith
  rw [← div_pow, ← inv_pow]
  refine pow_le_pow_left₀ (inv_nonneg.2 h1.le) ?_ n
  rw [inv_eq_one_div, div_le_div_iff₀ h1 h2]
  nlinarith

private theorem model_midpoint (C : ℝ) {h ε m : ℝ} (hε : 0 < ε) (h0 : 0 ≤ m) (hm : m < 1)
    (ha : -m ≤ h - ε) :
    |1 / 2 * (Real.log (1 + h) + C) -
        (2 * ε)⁻¹ * ∫ t in (h - ε)..(h + ε), 1 / 2 * (Real.log (1 + t) + C)| ≤
      ε ^ 2 / (1 - m ^ 2) ^ 2 := by
  have hab : h - ε < h + ε := by linarith
  have key := midpoint_rule (K := 1 / 2 * ((1 - m) ^ 2)⁻¹) hab
    (contDiffOn_model C 2 (by linarith)) fun x hx ↦ by
      have := abs_iteratedDerivWithin_model C 1 hab hm ha x hx
      simpa using this
  have e1 : h + ε - (h - ε) = 2 * ε := by ring
  have e2 : (h - ε + (h + ε)) / 2 = h := by ring
  rw [e1, e2] at key
  set I := ∫ t in (h - ε)..(h + ε), 1 / 2 * (Real.log (1 + t) + C)
  set g := 1 / 2 * (Real.log (1 + h) + C)
  have hε2 : 0 < 2 * ε := by linarith
  have e3 : g - (2 * ε)⁻¹ * I = -(2 * ε)⁻¹ * (I - 2 * ε * g) := by field_simp; ring
  rw [e3, abs_mul, abs_neg, abs_inv, abs_of_pos hε2, inv_mul_le_iff₀ hε2]
  refine key.trans ?_
  have h4 := inv_one_sub_pow_le h0 hm 2
  have h5 : 0 ≤ ε ^ 2 / (1 - m ^ 2) ^ 2 := by positivity
  calc (2 * ε) ^ 3 * (1 / 2 * ((1 - m) ^ 2)⁻¹) / 24
      ≤ (2 * ε) ^ 3 * (1 / 2 * (2 ^ 2 / (1 - m ^ 2) ^ 2)) / 24 := by gcongr
    _ = 2 * ε * (ε ^ 2 / (1 - m ^ 2) ^ 2) * (1 / 3) := by ring
    _ ≤ 2 * ε * (ε ^ 2 / (1 - m ^ 2) ^ 2) :=
        mul_le_of_le_one_right (mul_nonneg hε2.le h5) (by norm_num)

private theorem model_simpson (C : ℝ) {h ε m : ℝ} (hε : 0 < ε) (h0 : 0 ≤ m) (hm : m < 1)
    (ha : -m ≤ h - ε) :
    |(1 / 2 * (Real.log (1 + (h - ε)) + C) + 4 * (1 / 2 * (Real.log (1 + h) + C)) +
          1 / 2 * (Real.log (1 + (h + ε)) + C)) / 6 -
        (2 * ε)⁻¹ * ∫ t in (h - ε)..(h + ε), 1 / 2 * (Real.log (1 + t) + C)| ≤
      ε ^ 4 / (1 - m ^ 2) ^ 4 := by
  have hab : h - ε < h + ε := by linarith
  have key := simpson_rule (K := 3 * ((1 - m) ^ 4)⁻¹) hab
    (contDiffOn_model C 4 (by linarith)) fun x hx ↦ by
      have := abs_iteratedDerivWithin_model C 3 hab hm ha x hx
      have e : ((Nat.factorial 3 : ℕ) : ℝ) / 2 = 3 := by norm_num [Nat.factorial]
      rwa [e] at this
  have e1 : h + ε - (h - ε) = 2 * ε := by ring
  have e2 : (h - ε + (h + ε)) / 2 = h := by ring
  rw [e1, e2] at key
  set I := ∫ t in (h - ε)..(h + ε), 1 / 2 * (Real.log (1 + t) + C)
  set S := 1 / 2 * (Real.log (1 + (h - ε)) + C) + 4 * (1 / 2 * (Real.log (1 + h) + C)) +
          1 / 2 * (Real.log (1 + (h + ε)) + C)
  have hε2 : 0 < 2 * ε := by linarith
  have e3 : S / 6 - (2 * ε)⁻¹ * I = -(2 * ε)⁻¹ * (I - 2 * ε / 6 * S) := by field_simp; ring
  rw [e3, abs_mul, abs_neg, abs_inv, abs_of_pos hε2, inv_mul_le_iff₀ hε2]
  refine key.trans ?_
  have h4 := inv_one_sub_pow_le h0 hm 4
  have h5 : 0 ≤ ε ^ 4 / (1 - m ^ 2) ^ 4 := by positivity
  calc (2 * ε) ^ 5 * (3 * ((1 - m) ^ 4)⁻¹) / 2880
      ≤ (2 * ε) ^ 5 * (3 * (2 ^ 4 / (1 - m ^ 2) ^ 4)) / 2880 := by gcongr
    _ = 2 * ε * (ε ^ 4 / (1 - m ^ 2) ^ 4) * (4 / 15) := by ring
    _ ≤ 2 * ε * (ε ^ 4 / (1 - m ^ 2) ^ 4) :=
        mul_le_of_le_one_right (mul_nonneg hε2.le h5) (by norm_num)

private theorem phi_midpoint_above {c h ε : ℝ} (hε : 0 < ε) (h1 : -1 < h - ε) (h2 : h + ε < 1)
    (hc : c ≤ h - ε) :
    |phi c h - (2 * ε)⁻¹ * ∫ t in (h - ε)..(h + ε), phi c t| ≤
        ε ^ 2 / (1 - max |h - ε| |h + ε| ^ 2) ^ 2 ∧
      |(phi c (h - ε) + 4 * phi c h + phi c (h + ε)) / 6 -
          (2 * ε)⁻¹ * ∫ t in (h - ε)..(h + ε), phi c t| ≤
        ε ^ 4 / (1 - max |h - ε| |h + ε| ^ 2) ^ 4 := by
  set m := max |h - ε| |h + ε|
  have h0 : 0 ≤ m := (abs_nonneg _).trans (le_max_left _ _)
  have hm1 : m < 1 := max_lt (abs_lt.2 ⟨h1, by linarith⟩) (abs_lt.2 ⟨by linarith, h2⟩)
  have ha : -m ≤ h - ε := (neg_le_neg (le_max_left _ _)).trans (neg_abs_le _)
  have hc1 : (0 : ℝ) < 1 - c := by linarith
  have key : EqOn (phi c) (fun t ↦ 1 / 2 * (Real.log (1 + t) + Real.log (1 - c)))
      (Icc (h - ε) (h + ε)) := fun t ht ↦ by
    have : 0 < 1 + t := by linarith [ht.1]
    simp only [phi_of_le (hc.trans ht.1), Real.log_mul this.ne' hc1.ne']
  have hI : ∫ t in (h - ε)..(h + ε), phi c t =
      ∫ t in (h - ε)..(h + ε), 1 / 2 * (Real.log (1 + t) + Real.log (1 - c)) :=
    intervalIntegral.integral_congr (by rwa [uIcc_of_le (by linarith)])
  rw [hI, key ⟨le_rfl, by linarith⟩, key ⟨by linarith, by linarith⟩,
    key ⟨by linarith, le_rfl⟩]
  exact ⟨model_midpoint _ hε h0 hm1 ha, model_simpson _ hε h0 hm1 ha⟩

private theorem phi_quadrature {c h ε : ℝ} (hε : 0 < ε) (h1 : -1 < h - ε) (h2 : h + ε < 1)
    (hc : c ∉ Ioo (h - ε) (h + ε)) :
    |phi c h - (2 * ε)⁻¹ * ∫ t in (h - ε)..(h + ε), phi c t| ≤
        ε ^ 2 / (1 - max |h - ε| |h + ε| ^ 2) ^ 2 ∧
      |(phi c (h - ε) + 4 * phi c h + phi c (h + ε)) / 6 -
          (2 * ε)⁻¹ * ∫ t in (h - ε)..(h + ε), phi c t| ≤
        ε ^ 4 / (1 - max |h - ε| |h + ε| ^ 2) ^ 4 := by
  rcases le_or_gt c (h - ε) with hle | hlt
  · exact phi_midpoint_above hε h1 h2 hle
  have hge : h + ε ≤ c := not_lt.1 fun h' ↦ hc ⟨hlt, h'⟩
  have := phi_midpoint_above (c := -c) (h := -h) hε (by linarith) (by linarith) (by linarith)
  have e1 : -h - ε = -(h + ε) := by ring
  have e2 : -h + ε = -(h - ε) := by ring
  rw [e1, e2] at this
  rw [← intervalIntegral.integral_comp_neg] at this
  simp only [phi_neg, neg_neg, abs_neg] at this
  rw [max_comm] at this
  refine ⟨this.1, le_of_eq_of_le ?_ this.2⟩
  ring_nf

/-! ### Close to the point: `f_p` is Lipschitz -/

private theorem abs_log_sub_log_le {x y d : ℝ} (hd : 0 < d) (hx : d ≤ x) (hy : d ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / d := by
  have key (x y : ℝ) (hx : d ≤ x) (hy : d ≤ y) : Real.log x - Real.log y ≤ |x - y| / d := by
    have hx0 := hd.trans_le hx
    have hy0 := hd.trans_le hy
    rw [← Real.log_div hx0.ne' hy0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hx0 hy0)).trans ?_
    rw [div_sub_one hy0.ne']
    exact div_le_div₀ (abs_nonneg _) (le_abs_self _) hd hy
  refine abs_sub_le_iff.2 ⟨key x y hx hy, ?_⟩
  rw [abs_sub_comm]
  exact key y x hy hx

private theorem phi_lipschitz {c t s : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1) (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hs : s ∈ Ioo (-1 : ℝ) 1) : |phi c t - phi c s| ≤ |t - s| / (1 - c ^ 2) := by
  have hc1 : 0 < 1 - c := by linarith [hc.2]
  have hc2 : 0 < 1 + c := by linarith [hc.1]
  have e (u : ℝ) (hu : u ∈ Ioo (-1 : ℝ) 1) :
      phi c u = 1 / 2 * (Real.log (1 + max u c) + Real.log (1 - min u c)) := by
    rcases le_total c u with h | h
    · rw [phi_of_le h, max_eq_left h, min_eq_right h,
        Real.log_mul (by linarith [hu.1]) hc1.ne']
    · rw [phi_of_ge h, max_eq_right h, min_eq_left h,
        Real.log_mul (by linarith [hu.2]) hc2.ne', add_comm (Real.log (1 + c))]
  have h1 := abs_log_sub_log_le (x := 1 + max t c) (y := 1 + max s c) hc2
    (by linarith [le_max_right t c]) (by linarith [le_max_right s c])
  have h2 := abs_log_sub_log_le (x := 1 - min t c) (y := 1 - min s c) hc1
    (by linarith [min_le_right t c]) (by linarith [min_le_right s c])
  have h3 : |1 + max t c - (1 + max s c)| ≤ |t - s| := by
    rw [add_sub_add_left_eq_sub]
    exact abs_max_sub_max_le_abs t s c
  have h4 : |1 - min t c - (1 - min s c)| ≤ |t - s| := by
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    simpa using abs_min_sub_min_le_max t c s c
  have h5 := h1.trans (div_le_div_of_nonneg_right h3 hc2.le)
  have h6 := h2.trans (div_le_div_of_nonneg_right h4 hc1.le)
  have e5 : |t - s| / (1 - c ^ 2) = 1 / 2 * (|t - s| / (1 + c) + |t - s| / (1 - c)) := by
    have : 1 - c ^ 2 = (1 - c) * (1 + c) := by ring
    rw [this]
    field_simp
    ring
  rw [e t ht, e s hs, e5, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    add_sub_add_comm]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h5 h6)) (by norm_num)

private theorem phi_near {c h ε : ℝ} (hε : 0 < ε) (h1 : -1 < h - ε) (h2 : h + ε < 1)
    (hc : c ∈ Icc (h - ε) (h + ε)) :
    |phi c h - (2 * ε)⁻¹ * ∫ t in (h - ε)..(h + ε), phi c t| ≤ 2 * (ε / (1 - c ^ 2)) ∧
      |1 / 6 * (phi c (h - ε) + 4 * phi c h + phi c (h + ε)) -
          (2 * ε)⁻¹ * ∫ t in (h - ε)..(h + ε), phi c t| ≤ 2 * (ε / (1 - c ^ 2)) := by
  have hc' : c ∈ Ioo (-1 : ℝ) 1 := ⟨h1.trans_le hc.1, hc.2.trans_lt h2⟩
  have hd : 0 < 1 - c ^ 2 := by nlinarith [hc'.1, hc'.2]
  have hin (t : ℝ) (ht : t ∈ Icc (h - ε) (h + ε)) : t ∈ Ioo (-1 : ℝ) 1 :=
    ⟨h1.trans_le ht.1, ht.2.trans_lt h2⟩
  have hh : h ∈ Icc (h - ε) (h + ε) := ⟨by linarith, by linarith⟩
  have hlip (t : ℝ) (ht : t ∈ Icc (h - ε) (h + ε)) : |phi c h - phi c t| ≤ ε / (1 - c ^ 2) := by
    refine (phi_lipschitz hc' (hin h hh) (hin t ht)).trans (div_le_div_of_nonneg_right ?_ hd.le)
    exact abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hi : IntervalIntegrable (phi c) volume (h - ε) (h + ε) :=
    intervalIntegrable_phi (Ioo_subset_Icc_self hc')
      ⟨h1.le, by linarith⟩ ⟨by linarith, h2.le⟩
  have hav := abs_sub_average_le (x := phi c h) (by linarith : h - ε < h + ε) hi hlip
  have e : h + ε - (h - ε) = 2 * ε := by ring
  rw [e] at hav
  have hL : 0 ≤ ε / (1 - c ^ 2) := div_nonneg hε.le hd.le
  refine ⟨hav.trans (by linarith), ?_⟩
  have k1 := abs_le.1 (hlip (h - ε) ⟨le_rfl, by linarith⟩)
  have k2 := abs_le.1 (hlip (h + ε) ⟨by linarith, le_rfl⟩)
  have k3 := abs_le.1 hav
  exact abs_le.2 ⟨by linarith [k1.1, k1.2, k2.1, k2.2, k3.1], by
    linarith [k1.1, k1.2, k2.1, k2.2, k3.2]⟩

/-! ### The polar cap -/

private theorem integral_log_cap (ε : ℝ) :
    ∫ t in (1 - 2 * ε)..1, 1 / 2 * Real.log (1 - t) =
      1 / 2 * (2 * ε * Real.log (2 * ε) - 2 * ε) := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun x ↦ Real.log x), sub_self, sub_sub_cancel,
    integral_log, Real.log_zero]
  ring

/-- The cap when `p` is in it and `ε ≤ ½`. -/
private theorem phi_cap_near {c ε : ℝ} (hc : c ≤ 1) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hcc : 1 - 2 * ε < c) :
    |phi c (1 - ε) - (2 * ε)⁻¹ * ∫ t in (1 - 2 * ε)..1, phi c t| ≤ 2 := by
  have hab : 1 - 2 * ε < 1 := by linarith
  have hi : IntervalIntegrable (phi c) volume (1 - 2 * ε) 1 :=
    intervalIntegrable_phi ⟨by linarith, hc⟩ ⟨by linarith, hab.le⟩ ⟨by norm_num, le_rfl⟩
  have bounds (t : ℝ) (ht1 : 1 - 2 * ε ≤ t) (ht2 : t < 1) :
      1 / 2 * Real.log (1 - t) ≤ phi c t ∧
        phi c t ≤ 1 / 2 * Real.log (2 * ε) + 1 / 2 * Real.log 2 := by
    set x := 1 - t with hx
    set y := 1 - c with hy
    have hx0 : 0 < x := by linarith
    have hy0 : 0 ≤ y := by linarith
    have hx2 : x ≤ 2 * ε := by linarith
    have hy2 : y ≤ 2 * ε := by linarith
    have e : max ((1 + t) * (1 - c)) ((1 - t) * (1 + c)) = max ((2 - x) * y) (x * (2 - y)) := by
      rw [hx, hy]; ring_nf
    have low : max x y ≤ max ((2 - x) * y) (x * (2 - y)) := by
      refine max_le (le_max_of_le_right ?_) (le_max_of_le_left ?_)
      · exact le_mul_of_one_le_right hx0.le (by linarith)
      · exact le_mul_of_one_le_left hy0 (by linarith)
    have up : max ((2 - x) * y) (x * (2 - y)) ≤ 2 * ε * 2 := by
      refine max_le ?_ ?_
      · rw [mul_comm]; exact mul_le_mul hy2 (by linarith) (by linarith) (by linarith)
      · exact mul_le_mul hx2 (by linarith) (by linarith) (by linarith)
    have hxm : 0 < max x y := lt_max_of_lt_left hx0
    rw [phi, e, ← mul_add, ← Real.log_mul (by positivity) two_ne_zero]
    constructor
    · exact mul_le_mul_of_nonneg_left
        (Real.log_le_log hx0 ((le_max_left x y).trans low)) (by norm_num)
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log (hxm.trans_le low) up) (by norm_num)
  have hlow : IntervalIntegrable (fun t ↦ 1 / 2 * Real.log (1 - t)) volume (1 - 2 * ε) 1 := by
    have h : MeromorphicOn (fun t : ℝ ↦ 1 - t) (uIcc (1 - 2 * ε) 1) := fun x _ ↦
      (analyticAt_const.sub analyticAt_id).meromorphicAt
    exact h.intervalIntegrable_log.const_mul (1 / 2)
  have I1 := intervalIntegral.integral_mono_on_of_le_Ioo hab.le hlow hi
    fun t ht ↦ (bounds t ht.1.le ht.2).1
  have I2 := intervalIntegral.integral_mono_on_of_le_Ioo hab.le hi intervalIntegrable_const
    fun t ht ↦ (bounds t ht.1.le ht.2).2
  rw [integral_log_cap ε] at I1
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at I2
  have h2ε : 0 < 2 * ε := by linarith
  have A1 : 1 / 2 * Real.log (2 * ε) - 1 / 2 ≤
      (2 * ε)⁻¹ * ∫ t in (1 - 2 * ε)..1, phi c t := by
    rw [le_inv_mul_iff₀ h2ε]
    exact (le_of_eq (by ring)).trans I1
  have A2 : (2 * ε)⁻¹ * ∫ t in (1 - 2 * ε)..1, phi c t ≤
      1 / 2 * Real.log (2 * ε) + 1 / 2 * Real.log 2 := by
    rw [inv_mul_le_iff₀ h2ε]
    exact I2
  have B := bounds (1 - ε) (by linarith) (by linarith)
  rw [sub_sub_cancel] at B
  have hl : Real.log (2 * ε) = Real.log 2 + Real.log ε := Real.log_mul two_ne_zero hε.ne'
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  exact abs_le.2 ⟨by linarith [B.1, B.2], by linarith [B.1, B.2]⟩

/-- The cap when `p` is not in it and `ε ≤ ½`. -/
private theorem phi_cap_far {c ε : ℝ} (hc : -1 ≤ c) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hcc : c ≤ 1 - 2 * ε) :
    |phi c (1 - ε) - (2 * ε)⁻¹ * ∫ t in (1 - 2 * ε)..1, phi c t| ≤ 2 := by
  have hab : 1 - 2 * ε < 1 := by linarith
  have hc1 : (0 : ℝ) < 1 - c := by linarith
  have hi : IntervalIntegrable (phi c) volume (1 - 2 * ε) 1 :=
    intervalIntegrable_phi ⟨hc, by linarith⟩ ⟨by linarith, hab.le⟩ ⟨by norm_num, le_rfl⟩
  have key (t : ℝ) (ht : t ∈ Icc (1 - 2 * ε) 1) :
      1 / 2 * Real.log (1 - c) ≤ phi c t ∧
        phi c t ≤ 1 / 2 * Real.log (1 - c) + 1 / 2 * Real.log 2 := by
    have h1 : 1 ≤ 1 + t := by linarith [ht.1]
    have h0 : 0 < 1 + t := by linarith
    rw [phi_of_le (hcc.trans ht.1), Real.log_mul h0.ne' hc1.ne']
    have l1 : 0 ≤ Real.log (1 + t) := Real.log_nonneg h1
    have l2 : Real.log (1 + t) ≤ Real.log 2 := Real.log_le_log h0 (by linarith [ht.2])
    exact ⟨by linarith, by linarith⟩
  have B := key (1 - ε) ⟨by linarith, by linarith⟩
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have := abs_sub_average_le (x := phi c (1 - ε)) (C := 2) hab hi fun t ht ↦ by
    have A := key t ht
    exact abs_le.2 ⟨by linarith [A.1, A.2, B.1, B.2], by linarith [A.1, A.2, B.1, B.2]⟩
  rwa [sub_sub_cancel] at this

private theorem integral_log_one_add_mul (s : ℝ) (hs : s = 1 ∨ s = -1) :
    IntervalIntegrable (fun t ↦ Real.log (1 + s * t)) volume (-1) 1 ∧
      ∫ t in (-1 : ℝ)..1, Real.log (1 + s * t) = 2 * Real.log 2 - 2 := by
  have h : MeromorphicOn (fun t : ℝ ↦ 1 + s * t) (uIcc (-1) 1) := fun x _ ↦
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).meromorphicAt
  refine ⟨h.intervalIntegrable_log, ?_⟩
  have e : ∫ t in (-1 : ℝ)..1, Real.log (1 + t) = 2 * Real.log 2 - 2 := by
    rw [intervalIntegral.integral_comp_add_left (fun x ↦ Real.log x), add_neg_cancel,
      one_add_one_eq_two, integral_log, Real.log_zero]
    ring
  rcases hs with rfl | rfl
  · simpa using e
  · have := intervalIntegral.integral_comp_neg (a := -1) (b := 1) fun t ↦ Real.log (1 + t)
    rw [neg_neg, e] at this
    simpa using this

/-- The cap when `½ ≤ ε`. -/
private theorem phi_cap_large {c ε : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) (hε : 1 / 2 ≤ ε)
    (hε1 : ε ≤ 1) :
    |phi c (1 - ε) - (2 * ε)⁻¹ * ∫ t in (1 - 2 * ε)..1, phi c t| ≤ 5 := by
  set B : ℝ → ℝ := fun t ↦
    Real.log 4 - 1 / 2 * Real.log (1 - t) - 1 / 2 * Real.log (1 + t) with hB
  have h3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have bounds (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : |phi c t| ≤ B t ∧
      (|t| ≤ 1 / 2 → |phi c t| ≤ 3 / 2 * Real.log 2) := by
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    have ht2 : 0 < 1 + t := by linarith [ht.1]
    have hat : |t| < 1 := abs_lt.2 ht
    have hc1 : 0 ≤ 1 - c := by linarith [hc.2]
    have hc2 : 0 ≤ 1 + c := by linarith [hc.1]
    set M := max ((1 + t) * (1 - c)) ((1 - t) * (1 + c))
    have low : 1 - |t| ≤ M := by
      rcases le_total c t with h | h
      · refine le_max_of_le_left ?_
        nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith [hc.1] : (0 : ℝ) ≤ 1),
          neg_le_abs t, le_abs_self t, mul_nonneg ht2.le (sub_nonneg.2 h)]
      · refine le_max_of_le_right ?_
        nlinarith [neg_le_abs t, le_abs_self t, mul_nonneg ht1.le (sub_nonneg.2 h)]
    have up : M ≤ 4 := max_le (by nlinarith [ht.2, hc.1]) (by nlinarith [ht.1, hc.2])
    have hM0 : 0 < M := lt_of_lt_of_le (by linarith) low
    have l4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have u : Real.log M ≤ 2 * Real.log 2 := l4 ▸ Real.log_le_log hM0 up
    have l : Real.log (1 - |t|) ≤ Real.log M := Real.log_le_log (by linarith) low
    have lm : Real.log (1 - t) + Real.log (1 + t) - Real.log 2 ≤ Real.log (1 - |t|) := by
      rw [← Real.log_mul ht1.ne' ht2.ne', ← Real.log_div (by positivity) two_ne_zero]
      refine Real.log_le_log (by positivity) ?_
      rcases abs_cases t with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> nlinarith
    have n1 : Real.log (1 - t) ≤ Real.log 2 := Real.log_le_log ht1 (by linarith [ht.1])
    have n2 : Real.log (1 + t) ≤ Real.log 2 := Real.log_le_log ht2 (by linarith [ht.2])
    have e : phi c t = 1 / 2 * Real.log M := rfl
    refine ⟨?_, fun h ↦ ?_⟩
    · have eB : B t = 2 * Real.log 2 - 1 / 2 * Real.log (1 - t) - 1 / 2 * Real.log (1 + t) := by
        rw [← l4]
      rw [e, eB]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · have : Real.log (1 / 2) ≤ Real.log (1 - |t|) :=
        Real.log_le_log (by norm_num) (by linarith)
      rw [one_div, Real.log_inv] at this
      rw [e]
      exact abs_le.2 ⟨by linarith, by linarith⟩
  have l1 := integral_log_one_add_mul (-1) (Or.inr rfl)
  have l2 := integral_log_one_add_mul 1 (Or.inl rfl)
  simp only [neg_one_mul, ← sub_eq_add_neg, one_mul] at l1 l2
  have hBi : IntervalIntegrable B volume (-1) 1 :=
    (intervalIntegrable_const.sub (l1.1.const_mul _)).sub (l2.1.const_mul _)
  have hBint : ∫ t in (-1 : ℝ)..1, B t = 2 * Real.log 2 + 2 := by
    rw [hB, intervalIntegral.integral_sub (intervalIntegrable_const.sub (l1.1.const_mul _))
        (l2.1.const_mul _),
      intervalIntegral.integral_sub intervalIntegrable_const (l1.1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, l1.2, l2.2,
      intervalIntegral.integral_const, smul_eq_mul,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have hab : 1 - 2 * ε ≤ 1 := by linarith
  have ha : -1 ≤ 1 - 2 * ε := by linarith
  have hBae : ∀ᵐ t ∂volume.restrict (Ioc (-1 : ℝ) 1), 0 ≤ B t ∧ |phi c t| ≤ B t := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact ⟨(abs_nonneg _).trans (bounds t ht).1, (bounds t ht).1⟩
  have hI : |∫ t in (1 - 2 * ε)..1, phi c t| ≤ 2 * Real.log 2 + 2 := by
    have s1 : ‖∫ t in (1 - 2 * ε)..1, phi c t‖ ≤ ∫ t in (1 - 2 * ε)..1, B t := by
      refine intervalIntegral.norm_integral_le_of_norm_le hab ?_
        (hBi.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by norm_num)]; exact ⟨ha, hab⟩)
          right_mem_uIcc))
      have := (ae_restrict_iff' measurableSet_Ioc).1 hBae
      filter_upwards [this] with t ht htm
      exact (ht ⟨ha.trans_lt htm.1, htm.2⟩).2
    have s2 : ∫ t in (1 - 2 * ε)..1, B t ≤ ∫ t in (-1 : ℝ)..1, B t :=
      intervalIntegral.integral_mono_interval ha hab le_rfl (hBae.mono fun _ h ↦ h.1) hBi
    rw [hBint] at s2
    exact s1.trans s2
  have h2ε : 1 ≤ 2 * ε := by linarith
  have A : |(2 * ε)⁻¹ * ∫ t in (1 - 2 * ε)..1, phi c t| ≤ 2 * Real.log 2 + 2 := by
    rw [abs_mul, abs_inv, abs_of_pos (by linarith : (0 : ℝ) < 2 * ε)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ h2ε)).trans hI
  have C := (bounds (1 - ε) ⟨by linarith, by linarith⟩).2
    (by rw [abs_of_nonneg (by linarith)]; linarith)
  have := Real.log_two_lt_d9
  exact (abs_sub _ _).trans (by linarith)

private theorem phi_cap {c ε : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    |phi c (1 - ε) - 1 / ε * ∫ w in (1 - 2 * ε)..1, 1 / 2 * phi c w| ≤ 5 := by
  have e : 1 / ε * ∫ w in (1 - 2 * ε)..1, 1 / 2 * phi c w =
      (2 * ε)⁻¹ * ∫ t in (1 - 2 * ε)..1, phi c t := by
    rw [intervalIntegral.integral_const_mul]; ring
  rw [e]
  rcases le_total ε (1 / 2) with h | h
  swap
  · exact phi_cap_large hc h hε1
  rcases le_or_gt c (1 - 2 * ε) with h' | h'
  · exact (phi_cap_far hc.1 hε h h').trans (by norm_num)
  · exact (phi_cap_near hc.2 hε h h').trans (by norm_num)

/-- **Lemma 5.5**, (18). The point `p` can be in the boundary of the band. -/
theorem lemma5_5_midpoint : ∃ K : ℝ, 0 < K ∧ ∀ (p : S2) (h ε : ℝ), 0 < ε → -1 < h - ε →
    h + ε < 1 → (p : E3) 2 ∉ Ioo (h - ε) (h + ε) →
    |meanLog p h - 1 / ε * ∫ w in band (h - ε) (h + ε), Real.log ‖(p : E3) - w‖ ∂sigma| ≤
      K * (ε ^ 2 / (1 - max |h - ε| |h + ε| ^ 2) ^ 2) := by
  refine ⟨1, one_pos, fun p h ε hε h1 h2 hc ↦ ?_⟩
  rw [average_band p hε h1.le h2.le, meanLog_eq_phi p ⟨by linarith, by linarith⟩, one_mul]
  exact (phi_quadrature hε h1 h2 hc).1

/-- **Lemma 5.5**, (19). The point `p` can be in the boundary of the band. -/
theorem lemma5_5_simpson : ∃ K : ℝ, 0 < K ∧ ∀ (p : S2) (h ε : ℝ), 0 < ε → -1 < h - ε →
    h + ε < 1 → (p : E3) 2 ∉ Ioo (h - ε) (h + ε) →
    |(meanLog p (h - ε) + 4 * meanLog p h + meanLog p (h + ε)) / 6 -
        1 / ε * ∫ w in band (h - ε) (h + ε), Real.log ‖(p : E3) - w‖ ∂sigma| ≤
      K * (ε ^ 4 / (1 - max |h - ε| |h + ε| ^ 2) ^ 4) := by
  refine ⟨1, one_pos, fun p h ε hε h1 h2 hc ↦ ?_⟩
  rw [average_band p hε h1.le h2.le, meanLog_eq_phi p (t := h - ε) ⟨h1.le, by linarith⟩,
    meanLog_eq_phi p (t := h) ⟨by linarith, by linarith⟩,
    meanLog_eq_phi p (t := h + ε) ⟨by linarith, h2.le⟩, one_mul]
  exact (phi_quadrature hε h1 h2 hc).2

/-- **Lemma 5.6**, (20). -/
theorem lemma5_6_midpoint : ∃ K : ℝ, 0 < K ∧ ∀ (p : S2) (h ε : ℝ), 0 < ε → -1 < h - ε →
    h + ε < 1 → (p : E3) 2 ∈ Icc (h - ε) (h + ε) →
    |meanLog p h - 1 / ε * ∫ w in band (h - ε) (h + ε), Real.log ‖(p : E3) - w‖ ∂sigma| ≤
      K * (ε / (1 - (p : E3) 2 ^ 2)) := by
  refine ⟨2, two_pos, fun p h ε hε h1 h2 hc ↦ ?_⟩
  rw [average_band p hε h1.le h2.le, meanLog_eq_phi p ⟨by linarith, by linarith⟩]
  exact (phi_near hε h1 h2 hc).1

/-- **Lemma 5.6**, (21). -/
theorem lemma5_6_simpson : ∃ K : ℝ, 0 < K ∧ ∀ (p : S2) (h ε : ℝ), 0 < ε → -1 < h - ε →
    h + ε < 1 → (p : E3) 2 ∈ Icc (h - ε) (h + ε) →
    |1 / 6 * (meanLog p (h - ε) + 4 * meanLog p h + meanLog p (h + ε)) -
        1 / ε * ∫ w in band (h - ε) (h + ε), Real.log ‖(p : E3) - w‖ ∂sigma| ≤
      K * (ε / (1 - (p : E3) 2 ^ 2)) := by
  refine ⟨2, two_pos, fun p h ε hε h1 h2 hc ↦ ?_⟩
  rw [average_band p hε h1.le h2.le, meanLog_eq_phi p (t := h - ε) ⟨h1.le, by linarith⟩,
    meanLog_eq_phi p (t := h) ⟨by linarith, by linarith⟩,
    meanLog_eq_phi p (t := h + ε) ⟨by linarith, h2.le⟩]
  exact (phi_near hε h1 h2 hc).2

/-- **Lemma 6.2**: the two polar caps `⟨w, e₃⟩ ≥ 1 - 2ε` and `⟨w, e₃⟩ ≤ -1 + 2ε`. In the paper
`ε = σ(B₁) = r₁/N`. -/
theorem lemma6_2 : ∃ K : ℝ, 0 < K ∧ ∀ (p : S2) (ε : ℝ), 0 < ε → ε ≤ 1 →
    |meanLog p (1 - ε) - 1 / ε * ∫ w in band (1 - 2 * ε) 1, Real.log ‖(p : E3) - w‖ ∂sigma| ≤ K ∧
    |meanLog p (-1 + ε) -
        1 / ε * ∫ w in band (-1) (-1 + 2 * ε), Real.log ‖(p : E3) - w‖ ∂sigma| ≤ K := by
  refine ⟨5, by norm_num, fun p ε hε hε1 ↦ ?_⟩
  set c := (p : E3) 2 with hc
  have hcm : c ∈ Icc (-1 : ℝ) 1 := height_mem p
  have hband (a b : ℝ) (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      ∫ w in band a b, Real.log ‖(p : E3) - w‖ ∂sigma = ∫ t in a..b, 1 / 2 * phi c t := by
    rw [setIntegral_band_log p ha hab hb, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hab] at ht
    simp only [meanLog_eq_phi p ⟨ha.trans ht.1, ht.2.trans hb⟩, ← hc]
  rw [hband _ _ (by linarith) (by linarith) le_rfl,
    hband _ _ le_rfl (by linarith) (by linarith),
    meanLog_eq_phi p ⟨by linarith, by linarith⟩, meanLog_eq_phi p ⟨by linarith, by linarith⟩,
    ← hc]
  refine ⟨phi_cap hcm hε hε1, ?_⟩
  have h := phi_cap (c := -c) ⟨by linarith [hcm.2], by linarith [hcm.1]⟩ hε hε1
  have e1 : phi c (-1 + ε) = phi (-c) (1 - ε) := by rw [← phi_neg]; ring_nf
  have e2 : ∫ t in (-1 : ℝ)..(-1 + 2 * ε), 1 / 2 * phi c t =
      ∫ t in (1 - 2 * ε)..1, 1 / 2 * phi (-c) t := by
    have := intervalIntegral.integral_comp_neg (a := 1 - 2 * ε) (b := 1)
      fun t ↦ 1 / 2 * phi c t
    simp only [phi_neg] at this
    rw [this, neg_sub, neg_add_eq_sub]
  rwa [e1, e2]

end OptimalCondition
