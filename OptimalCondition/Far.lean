/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

import OptimalCondition.PointsToParallel
public import OptimalCondition.Configuration

/-!
# Parallels that are far from the point (Lemma 6.5)

For a parallel of a band that is not a neighbour of the band of `p`, the difference between the sum
of `log |p - qᵢ|` and `A f_p(h)` is bounded (Lemma 5.2) by the integral over the band of a kernel
in `|p - q|`. The bands have disjoint interiors, so these bounds add up to an integral over a
region at distance at least `c/√N` of `p`, which is bounded uniformly.
-/

public section

open MeasureTheory Set

namespace OptimalCondition

/-- The truncation `a(t) = min(1, 1/(√N √(1-t²)))`, equal to `1` at the poles. -/
private noncomputable def trunc (N : ℕ) (t : ℝ) : ℝ :=
  if √N * √(1 - t ^ 2) ≤ 1 then 1 else 1 / (√N * √(1 - t ^ 2))

private lemma trunc_mem (N : ℕ) (t : ℝ) : trunc N t ∈ Icc (0 : ℝ) 1 := by
  unfold trunc
  split_ifs with h
  · exact ⟨zero_le_one, le_rfl⟩
  · have h1 := not_le.1 h
    exact ⟨by positivity, (div_le_one (zero_lt_one.trans h1)).2 h1.le⟩

private lemma measurable_trunc (N : ℕ) : Measurable (trunc N) := by
  have h : Measurable fun t : ℝ ↦ √N * √(1 - t ^ 2) := by fun_prop
  exact Measurable.ite (measurableSet_le h measurable_const) measurable_const (h.const_div 1)

private lemma intervalIntegrable_trunc (N : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ trunc N t ^ 3) volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
    ((measurable_trunc N).pow_const 3).aestronglyMeasurable (.of_forall fun t ↦ ?_)
  have h := trunc_mem N t
  simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h.1 3)]
  exact pow_le_one₀ h.1 h.2

/-- `∫_0^1 a(t)³ dt ≤ 3/N`. -/
private lemma integral_trunc_le {N : ℕ} (hN : 1 ≤ N) :
    ∫ t in (0 : ℝ)..1, trunc N t ^ 3 ≤ 3 / N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN0
  have hinv : 1 / (N : ℝ) ≤ 1 := (div_le_one hN0).2 hN1
  have hinv0 : 0 < 1 / (N : ℝ) := by positivity
  set t₀ : ℝ := 1 - 1 / N with ht₀
  have h00 : 0 ≤ t₀ := by linarith
  have h01 : t₀ ≤ 1 := by linarith
  have hpos : ∀ t ∈ uIcc 0 t₀, 0 < 1 - t := by
    intro t ht
    rw [uIcc_of_le h00] at ht
    linarith [ht.2]
  have hcont : ContinuousOn (fun t : ℝ ↦ 1 / (√N * √(1 - t)) ^ 3) (uIcc 0 t₀) := by
    refine continuousOn_const.div (Continuous.continuousOn (by fun_prop)) fun t ht ↦ ?_
    have := Real.sqrt_pos.2 (hpos t ht)
    positivity
  have hderiv : ∀ t ∈ uIcc 0 t₀, HasDerivAt (fun t : ℝ ↦ 2 / (√N) ^ 3 * (√(1 - t))⁻¹)
      (1 / (√N * √(1 - t)) ^ 3) t := by
    intro t ht
    have h1 := hpos t ht
    have h2 := Real.sqrt_pos.2 h1
    have := ((((hasDerivAt_id t).const_sub 1).sqrt h1.ne').inv h2.ne').const_mul (2 / (√N) ^ 3)
    refine this.congr_deriv ?_
    simp only [id]
    field_simp
  have hA : ∫ t in (0 : ℝ)..t₀, trunc N t ^ 3 ≤ 2 / N := by
    have h1 : ∫ t in (0 : ℝ)..t₀, trunc N t ^ 3 ≤
        ∫ t in (0 : ℝ)..t₀, 1 / (√N * √(1 - t)) ^ 3 := by
      refine intervalIntegral.integral_mono_on h00 (intervalIntegrable_trunc N _ _)
        hcont.intervalIntegrable fun t ht ↦ ?_
      have h2 : 0 < 1 - t := hpos t (by rwa [uIcc_of_le h00])
      have h3 : √(1 - t) ≤ √(1 - t ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [ht.1, ht.2])
      have h4 : 1 ≤ √N * √(1 - t) := by
        rw [← Real.sqrt_mul hN0.le, Real.one_le_sqrt]
        have := mul_le_mul_of_nonneg_left (show 1 / (N : ℝ) ≤ 1 - t by linarith [ht.2]) hN0.le
        rwa [mul_one_div_cancel hN0.ne'] at this
      have h5 : trunc N t ≤ 1 / (√N * √(1 - t)) := by
        have h6 := mul_le_mul_of_nonneg_left h3 hsN.le
        unfold trunc
        split_ifs with h
        · rw [le_div_iff₀ (zero_lt_one.trans_le h4)]; linarith
        · exact one_div_le_one_div_of_le (zero_lt_one.trans_le h4) h6
      rw [← one_div_pow]
      exact pow_le_pow_left₀ (trunc_mem N t).1 h5 3
    refine h1.trans ?_
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    have e : √(1 - t₀) = (√(N : ℝ))⁻¹ := by
      rw [ht₀, sub_sub_cancel, one_div, Real.sqrt_inv]
    have e2 : 2 / (√(N : ℝ)) ^ 3 * (√(1 - t₀))⁻¹ = 2 / N := by
      rw [e, inv_inv]
      have h9 : √(N : ℝ) ^ 2 = N := Real.sq_sqrt hN0.le
      calc 2 / (√(N : ℝ)) ^ 3 * √N = 2 / (√(N : ℝ)) ^ 2 := by field_simp
        _ = 2 / (N : ℝ) := by rw [h9]
    rw [e2]
    have : 0 ≤ 2 / (√(N : ℝ)) ^ 3 * (√(1 - 0))⁻¹ := by positivity
    linarith
  have hB : ∫ t in t₀..1, trunc N t ^ 3 ≤ 1 / N := by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ ↦ (1 : ℝ)) h01
      (intervalIntegrable_trunc N _ _) intervalIntegrable_const fun t _ ↦
      pow_le_one₀ (trunc_mem N t).1 (trunc_mem N t).2
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, ht₀, sub_sub_cancel] at h1
    exact h1
  rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_trunc N 0 t₀)
    (intervalIntegrable_trunc N t₀ 1)]
  refine (add_le_add hA hB).trans_eq ?_
  ring

/-- The majorant `N (a³ + b³)`, with `b = 1/(√N |p - q|)` restricted to `|p - q| ≥ c/√N`. -/
private noncomputable def major (c : ℝ) (N : ℕ) (p q : S2) : ℝ :=
  N * (trunc N ((q : E3) 2) ^ 3 +
    if c / √N ≤ ‖(p : E3) - q‖ then (1 / (√N * ‖(p : E3) - q‖)) ^ 3 else 0)

private lemma major_nonneg (c : ℝ) (N : ℕ) (p q : S2) : 0 ≤ major c N p q := by
  have := pow_nonneg (trunc_mem N ((q : E3) 2)).1 3
  unfold major
  split_ifs <;> positivity

/-- The majorant is integrable and its integral is bounded. -/
private lemma integral_major_le {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 1 ≤ N) (p : S2) :
    Integrable (major c N p) sigma ∧ ∫ q, major c N p q ∂sigma ≤ 3 + 1 / c := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN0
  set S : Set S2 := {q | c / √N ≤ ‖(p : E3) - q‖} with hS
  have hg : Measurable fun q : S2 ↦ ‖(p : E3) - q‖ :=
    (continuous_const.sub continuous_subtypeVal).norm.measurable
  have hSm : MeasurableSet S := measurableSet_le measurable_const hg
  have ht : Measurable fun q : S2 ↦ (q : E3) 2 := by fun_prop
  set f : S2 → ℝ := fun q ↦ trunc N ((q : E3) 2) ^ 3 with hf
  set k : S2 → ℝ := S.indicator fun q ↦ 1 / ‖(p : E3) - q‖ ^ 3 with hk
  have hfi : Integrable f sigma := by
    refine Integrable.of_bound (((measurable_trunc N).comp ht).pow_const 3).aestronglyMeasurable 1
      (.of_forall fun q ↦ ?_)
    have h := trunc_mem N ((q : E3) 2)
    simp only [hf, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h.1 3)]
    exact pow_le_one₀ h.1 h.2
  have hki : Integrable k sigma := by
    refine Integrable.of_bound (((hg.pow_const 3).const_div 1).indicator hSm).aestronglyMeasurable
      ((√N / c) ^ 3) (.of_forall fun q ↦ ?_)
    by_cases h : q ∈ S
    · have h0 : 0 < ‖(p : E3) - q‖ := (div_pos hc hsN).trans_le h
      rw [hk, indicator_of_mem h, Real.norm_of_nonneg (by positivity), ← one_div_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 3
      rw [← one_div_div c]
      exact one_div_le_one_div_of_le (div_pos hc hsN) h
    · rw [hk, indicator_of_notMem h, norm_zero]; positivity
  have e : major c N p = fun q ↦ N * f q + N / (√N) ^ 3 * k q := by
    funext q
    by_cases h : c / √N ≤ ‖(p : E3) - q‖
    · have h' : q ∈ S := h
      simp only [major, ite_eq_left h, hf, hk, indicator_of_mem h']
      ring
    · have h' : q ∉ S := h
      simp only [major, ite_eq_right h, hf, hk, indicator_of_notMem h']
      ring
  rw [e]
  refine ⟨(hfi.const_mul _).add (hki.const_mul _), ?_⟩
  rw [integral_add (hfi.const_mul _) (hki.const_mul _), integral_const_mul, integral_const_mul]
  refine add_le_add ?_ ?_
  · let n : S2 := ⟨EuclideanSpace.single 2 1, by simp⟩
    have hn : ∀ q : S2, inner ℝ (n : E3) (q : E3) = (q : E3) 2 := fun q ↦ by
      simp [n, EuclideanSpace.inner_single_left]
    have h1 := integral_inner_sigma n (g := fun t ↦ trunc N t ^ 3)
      ((measurable_trunc N).pow_const 3)
    simp only [hn] at h1
    have h2 : ∫ t in (-1 : ℝ)..0, trunc N t ^ 3 = ∫ t in (0 : ℝ)..1, trunc N t ^ 3 := by
      have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) fun t ↦ trunc N t ^ 3
      rw [neg_zero] at this
      rw [← this]
      simp only [trunc, neg_sq]
    rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_trunc N (-1) 0)
      (intervalIntegrable_trunc N 0 1), h2] at h1
    change (N : ℝ) * ∫ q, trunc N ((q : E3) 2) ^ 3 ∂sigma ≤ 3
    rw [h1, ← two_mul, inv_mul_cancel_left₀ two_ne_zero]
    have := mul_le_mul_of_nonneg_left (integral_trunc_le hN) hN0.le
    rwa [mul_div_cancel₀ _ hN0.ne'] at this
  · have h1 := setIntegral_norm_sub_rpow_neg_three_le p (div_pos hc hsN)
    rw [← hS, ← integral_indicator hSm, ← hk, one_div_div] at h1
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    have h9 : √(N : ℝ) ^ 2 = N := Real.sq_sqrt hN0.le
    calc (N : ℝ) / (√N) ^ 3 * (√N / c) = N / (√N) ^ 2 * (1 / c) := by field_simp
      _ = 1 / c := by rw [h9, div_self hN0.ne', one_mul]

/-- The pointwise estimate: the sum of the three kernels `T₁, T₂, T₃` is bounded by the
majorant. -/
private lemma kernel_le_major {c₀ Ks m : ℝ} {N : ℕ} {p q : S2} (hc₀ : 0 < c₀) (hKs : 0 < Ks)
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hw : 1 - (q : E3) 2 ^ 2 ≤ Ks * (m ^ 2 / N))
    (hsep : c₀ / √N ≤ ‖(p : E3) - q‖) :
    √N / m ^ 2 * (1 / ‖(p : E3) - q‖ ^ 1) +
        (√(1 - (p : E3) 2 ^ 2) / m + 1 / √N) * (1 / ‖(p : E3) - q‖ ^ 3) ≤
      (max 1 √Ks ^ 2 + max 1 √Ks + √Ks + 1) * major c₀ N p q := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN0
  have hm0 : 0 < m := by linarith
  set g := ‖(p : E3) - q‖ with hg
  have hg0 : 0 < g := (div_pos hc₀ hsN).trans_le hsep
  set t := (q : E3) 2 with ht
  set a := trunc N t with ha
  set b := 1 / (√N * g) with hb
  set K₁ := max 1 √Ks
  have ha0 : 0 ≤ a := (trunc_mem N t).1
  have hb0 : 0 ≤ b := by positivity
  have hK1 : 1 ≤ K₁ := le_max_left _ _
  have hw0 : √(1 - t ^ 2) ≤ √Ks * m / √N := by
    refine (Real.sqrt_le_sqrt hw).trans_eq ?_
    rw [Real.sqrt_mul hKs.le, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hm0.le, mul_div_assoc]
  have h1m : 1 / m ≤ K₁ * a := by
    rw [ha, trunc]
    split_ifs with h
    · rw [mul_one]
      exact ((div_le_one hm0).2 hm).trans hK1
    · have h2 := zero_lt_one.trans (not_le.1 h)
      rw [mul_one_div, div_le_div_iff₀ hm0 h2, one_mul]
      rw [le_div_iff₀ hsN, mul_comm] at hw0
      exact hw0.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hm0.le)
  have hu : √(1 - (p : E3) 2 ^ 2) ≤ √(1 - t ^ 2) + g := by
    obtain ⟨φ, -, hφ⟩ := exists_eq_gamma p
    obtain ⟨θ, -, hθ⟩ := exists_eq_gamma q
    have h2 := (le_abs_self _).trans (abs_sqrt_sub_sqrt_le (height_mem p) (height_mem q))
    have h3 := parDist_le (height_mem p) (height_mem q) φ θ
    rw [← hφ, ← hθ, ← hg] at h3
    rw [← ht] at h2 h3
    linarith
  have hum : √(1 - (p : E3) 2 ^ 2) / m ≤ √Ks / √N + K₁ * a * g := by
    have h2 : √(1 - t ^ 2) / m ≤ √Ks / √N := by
      rw [div_le_iff₀ hm0]
      exact hw0.trans_eq (by ring)
    have h3 : g / m ≤ K₁ * a * g := by
      have := mul_le_mul_of_nonneg_right h1m hg0.le
      rwa [one_div_mul_eq_div] at this
    have h4 := div_le_div_of_nonneg_right hu hm0.le
    rw [add_div] at h4
    linarith
  have hsq : √(N : ℝ) ^ 2 = N := Real.sq_sqrt hN0.le
  have T1 : √N / m ^ 2 * (1 / g ^ 1) ≤ N * (K₁ ^ 2 * (a ^ 2 * b)) := by
    have e : √N / m ^ 2 * (1 / g ^ 1) = N * ((1 / m) ^ 2 * b) := by
      rw [hb, pow_one]
      nth_rewrite 2 [← hsq]
      field_simp
    have h2 : (1 / m) ^ 2 ≤ K₁ ^ 2 * a ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1m 2
    rw [e, ← mul_assoc (K₁ ^ 2)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hb0) hN0.le
  have T3 : (√(1 - (p : E3) 2 ^ 2) / m + 1 / √N) * (1 / g ^ 3) ≤
      N * ((√Ks + 1) * b ^ 3 + K₁ * (a * b ^ 2)) := by
    have e : (√Ks / √N + K₁ * a * g + 1 / √N) * (1 / g ^ 3) =
        N * ((√Ks + 1) * b ^ 3 + K₁ * (a * b ^ 2)) := by
      rw [hb]
      nth_rewrite 3 [← hsq]
      field_simp
      ring
    rw [← e]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have y1 : a ^ 2 * b ≤ a ^ 3 + b ^ 3 := by
    nlinarith [mul_nonneg (add_nonneg ha0 hb0) (sq_nonneg (a - b)), mul_nonneg ha0 (sq_nonneg b)]
  have y2 : a * b ^ 2 ≤ a ^ 3 + b ^ 3 := by
    nlinarith [mul_nonneg (add_nonneg ha0 hb0) (sq_nonneg (a - b)), mul_nonneg hb0 (sq_nonneg a)]
  have y3 : b ^ 3 ≤ a ^ 3 + b ^ 3 := le_add_of_nonneg_left (pow_nonneg ha0 3)
  have e : major c₀ N p q = N * (a ^ 3 + b ^ 3) := by
    rw [major, ite_eq_left hsep]
  rw [e]
  refine (add_le_add T1 T3).trans ?_
  have z1 := mul_le_mul_of_nonneg_left y1 (sq_nonneg K₁)
  have z2 := mul_le_mul_of_nonneg_left y2 (zero_le_one.trans hK1)
  have z3 := mul_le_mul_of_nonneg_left y3 (show 0 ≤ √Ks + 1 by positivity)
  have := mul_le_mul_of_nonneg_left (add_le_add z1 (add_le_add z3 z2)) hN0.le
  refine le_of_eq_of_le (by ring) (this.trans_eq (by ring))

/-- The kernels `|p - q|^{-s}` are integrable on a set at positive distance of `p`. -/
private lemma integrableOn_inv_pow {δ : ℝ} (hδ : 0 < δ) (p : S2) {S : Set S2} (hS : MeasurableSet S)
    (h : ∀ q ∈ S, δ ≤ ‖(p : E3) - q‖) (s : ℕ) :
    IntegrableOn (fun q : S2 ↦ 1 / ‖(p : E3) - q‖ ^ s) S sigma := by
  have hg : Measurable fun q : S2 ↦ ‖(p : E3) - q‖ :=
    (continuous_const.sub continuous_subtypeVal).norm.measurable
  refine Integrable.of_bound ((hg.pow_const s).const_div 1).aestronglyMeasurable ((1 / δ) ^ s) ?_
  refine (ae_restrict_iff' hS).2 (.of_forall fun q hq ↦ ?_)
  have h0 : 0 < ‖(p : E3) - q‖ := hδ.trans_le (h q hq)
  rw [Real.norm_of_nonneg (by positivity), ← one_div_pow]
  exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le hδ (h q hq)) s

/-- The consequences of `v² ≍ m²/N` and `A ≍ √N v`: `v ≲ m/√N` and `A ≍ m`. -/
private lemma card_bounds_of_height {Kc Ks m v A : ℝ} {N : ℕ} (hKc : 0 < Kc) (hKs : 0 < Ks)
    (hsN : 0 < √(N : ℝ)) (hm : 0 ≤ m) (hv : 0 ≤ v) (hlo : Ks⁻¹ * (m ^ 2 / N) ≤ v ^ 2)
    (hhi : v ^ 2 ≤ Ks * (m ^ 2 / N)) (hvA : √N * v ≤ Kc * A) (hAv : A ≤ Kc * (√N * v)) :
    v ≤ √Ks * m / √N ∧ A ≤ Kc * √Ks * m ∧ m / (Kc * √Ks) ≤ A := by
  have hsKs : 0 < √Ks := Real.sqrt_pos.2 hKs
  have hvle : v ≤ √Ks * m / √N := by
    have h1 := Real.sqrt_le_sqrt hhi
    rwa [Real.sqrt_sq hv, Real.sqrt_mul hKs.le, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hm,
      mul_div_assoc'] at h1
  refine ⟨hvle, ?_, ?_⟩
  · have h1 : √N * v ≤ √Ks * m := by
      rw [mul_comm]; exact (le_div_iff₀ hsN).1 hvle
    rw [mul_assoc]; exact hAv.trans (mul_le_mul_of_nonneg_left h1 hKc.le)
  · have h1 : √Ks⁻¹ * m ≤ √N * v := by
      have h2 := Real.sqrt_le_sqrt hlo
      rw [Real.sqrt_mul (inv_nonneg.2 hKs.le), Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hm,
        Real.sqrt_sq hv, mul_div_assoc', div_le_iff₀ hsN] at h2
      rwa [mul_comm (√N)]
    have h3 := h1.trans hvA
    rw [Real.sqrt_inv, inv_mul_eq_div, div_le_iff₀ hsKs] at h3
    rw [div_le_iff₀ (mul_pos hKc hsKs)]
    exact h3.trans_eq (by ring)

/-- The term `T₁`. -/
private lemma first_term_le {Kc Ks C₁ B m v A I : ℝ} {N : ℕ} (hC₁ : 0 < C₁)
    (hsN : 0 < √(N : ℝ)) (hm : 0 < m) (hB : 0 ≤ B) (hI : 0 ≤ I) (hv : 0 ≤ v)
    (hvle : v ≤ √Ks * m / √N) (hA : 1 / A ^ 2 ≤ (Kc * √Ks) ^ 2 / m ^ 2) :
    v * (B * (N / (C₁ * m) * I)) / A ^ 2 ≤
      (Kc * √Ks) ^ 2 * √Ks * B / C₁ * (√N / m ^ 2 * I) := by
  have h0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_right hvle
    (show 0 ≤ B * (N / (C₁ * m) * I) by positivity)) hA (by positivity)
    (mul_nonneg (hv.trans hvle) (by positivity))
  rw [mul_one_div] at h1
  refine h1.trans_eq ?_
  have hsq : √(N : ℝ) ^ 2 = N := Real.sq_sqrt h0
  nth_rewrite 2 [← hsq]
  field_simp

/-- The terms `T₂` and `T₃`. -/
private lemma third_term_le {Kc Ks C₁ B m u v A I : ℝ} {N : ℕ} (hC₁ : 0 < C₁) (hKs : 0 < Ks)
    (hsN : 0 < √(N : ℝ)) (hm : 0 < m) (hB : 0 ≤ B) (hI : 0 ≤ I) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hvle : v ≤ √Ks * m / √N) (hv2 : v ^ 2 ≤ Ks * (m ^ 2 / N))
    (hA : 1 / A ^ 2 ≤ (Kc * √Ks) ^ 2 / m ^ 2) :
    (6 * u * v ^ 2 + 8 * v ^ 3) * (B * (N / (C₁ * m) * I)) / A ^ 2 ≤
      (Kc * √Ks) ^ 2 * B / C₁ * (6 * Ks + 8 * Ks * √Ks) * ((u / m + 1 / √N) * I) := by
  have hN0 : (0 : ℝ) < N := Real.sqrt_pos.1 hsN
  have h3 : 6 * u * v ^ 2 + 8 * v ^ 3 ≤
      (6 * Ks + 8 * Ks * √Ks) * (m ^ 3 / N) * (u / m + 1 / √N) := by
    have h4 : v ^ 3 ≤ Ks * (m ^ 2 / N) * (√Ks * m / √N) := by
      rw [pow_succ]; exact mul_le_mul hv2 hvle hv (by positivity)
    have h5 := mul_le_mul_of_nonneg_left hv2 (show 0 ≤ 6 * u by positivity)
    have e : (6 * Ks + 8 * Ks * √Ks) * (m ^ 3 / N) * (u / m + 1 / √N) =
        6 * u * (Ks * (m ^ 2 / N)) + 8 * (Ks * (m ^ 2 / N) * (√Ks * m / √N)) +
          (6 * Ks * (m ^ 3 / N) * (1 / √N) + 8 * Ks * √Ks * (m ^ 2 / N) * u) := by
      field_simp
      ring
    have : 0 ≤ 6 * Ks * (m ^ 3 / N) * (1 / √N) + 8 * Ks * √Ks * (m ^ 2 / N) * u := by
      positivity
    linarith
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_right h3
    (show 0 ≤ B * (N / (C₁ * m) * I) by positivity)) hA (by positivity) (by positivity)
  rw [mul_one_div] at h1
  refine h1.trans_eq ?_
  field_simp

/-- The final assembly of the estimates of one parallel. -/
private lemma assemble_bound {d K A v R J₁ J₃ P₁ P₃ D₁ D₃ S₁ S₃ E Z : ℝ} (hK : 0 ≤ K)
    (hD₁ : 0 ≤ D₁) (hD₃ : 0 ≤ D₃) (hv : 0 ≤ v) (hR : 0 ≤ R) (h1 : J₁ ≤ P₁) (h3 : J₃ ≤ P₃)
    (T₁ : v * P₁ / A ^ 2 ≤ D₁ * S₁) (T₃ : R * P₃ / A ^ 2 ≤ D₃ * S₃) (hS₁ : 0 ≤ S₁)
    (hS₃ : 0 ≤ S₃) (hS : S₁ + S₃ ≤ E * Z) (h : d ≤ K / A ^ 2 * (v * J₁ + R * J₃)) :
    d ≤ K * (D₁ + D₃) * E * Z := by
  have h6 : v * J₁ + R * J₃ ≤ v * P₁ + R * P₃ :=
    add_le_add (mul_le_mul_of_nonneg_left h1 hv) (mul_le_mul_of_nonneg_left h3 hR)
  refine h.trans ((mul_le_mul_of_nonneg_left h6 (div_nonneg hK (sq_nonneg _))).trans ?_)
  have e : K / A ^ 2 * (v * P₁ + R * P₃) = K * (v * P₁ / A ^ 2 + R * P₃ / A ^ 2) := by ring
  have h8 : D₁ * S₁ + D₃ * S₃ ≤ (D₁ + D₃) * (S₁ + S₃) := by
    linarith [mul_nonneg hD₁ hS₃, mul_nonneg hD₃ hS₁]
  have h9 := ((add_le_add T₁ T₃).trans h8).trans
    (mul_le_mul_of_nonneg_left hS (add_nonneg hD₁ hD₃))
  rw [e]
  exact (mul_le_mul_of_nonneg_left h9 hK).trans_eq (by ring)

/-- A band of width `2R/N`, with `R ≥ L > 0`, has measure at least `L/N`. -/
private lemma inv_sigma_real_band_le {a b R L N : ℝ} (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hwidth : b - a = 2 * R / N) (hL : 0 < L) (hR : L ≤ R) (hN : 0 < N) :
    (sigma.real (band a b))⁻¹ ≤ N / L := by
  rw [sigma_real_band ha hab.le hb, hwidth]
  have : 0 < R := hL.trans_le hR
  have e : (2 * R / N / 2)⁻¹ = N / R := by field_simp
  rw [e]
  exact div_le_div_of_nonneg_left hN.le hL hR

/-- The bound of one parallel of the band `B = [a, b]`, with the constants of the estimates of
Section 4. -/
private lemma abs_parallel_le {c₀ Kc Ks C₁ C₂ : ℝ} (hc₀ : 0 < c₀) (hKc : 0 < Kc) (hKs : 0 < Ks)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) : ∃ C : ℝ, 0 < C ∧
    ∀ (N A : ℕ) (x α a b m R : ℝ) (p : S2), 1 ≤ N → 1 ≤ A → x ∈ Ioo (-1 : ℝ) 1 →
    -1 ≤ a → b ≤ 1 → a < b → x ∈ Icc a b → 1 ≤ m → C₁ * m ≤ R → R ≤ C₂ * m →
    b - a = 2 * R / N → √N * √(1 - x ^ 2) ≤ Kc * A → A ≤ Kc * (√N * √(1 - x ^ 2)) →
    Ks⁻¹ * (m ^ 2 / N) ≤ 1 - x ^ 2 → 1 - x ^ 2 ≤ Ks * (m ^ 2 / N) →
    (∀ t ∈ Icc a b, 1 - t ^ 2 ≤ Ks * (m ^ 2 / N)) →
    (∀ q ∈ band a b, c₀ / √N ≤ ‖(p : E3) - q‖) →
    |∑ i ∈ Finset.range A, Real.log ‖(p : E3) - gamma x (α + 2 * Real.pi * i / A)‖ -
      A * meanLog p x| ≤ C * ∫ q in band a b, major c₀ N p q ∂sigma := by
  set K₀ := 2 * C₂ * Ks * Kc * √Ks with hK₀
  have hsKs : 0 < √Ks := Real.sqrt_pos.2 hKs
  have hK₀0 : 0 < K₀ := by positivity
  obtain ⟨K₅, hK₅, H₅⟩ := lemma5_2 (δ := c₀ / Kc) (div_pos hc₀ hKc)
  obtain ⟨B₁, hB₁, H₁⟩ := lemma5_2_band (δ := c₀ / Kc) (div_pos hc₀ hKc) hK₀0 1
  obtain ⟨B₃, hB₃, H₃⟩ := lemma5_2_band (δ := c₀ / Kc) (div_pos hc₀ hKc) hK₀0 3
  set D₁ := (Kc * √Ks) ^ 2 * √Ks * B₁ / C₁
  set D₃ := (Kc * √Ks) ^ 2 * B₃ / C₁ * (6 * Ks + 8 * Ks * √Ks)
  set E := max 1 √Ks ^ 2 + max 1 √Ks + √Ks + 1
  have hD₁0 : 0 < D₁ := by positivity
  have hD₃0 : 0 < D₃ := by positivity
  have : 0 < E := by positivity
  refine ⟨K₅ * (D₁ + D₃) * E, by positivity, ?_⟩
  intro N A x α a b m R p hN hA hx ha hb hab hxab hm hRm hRm' hwidth hvA hAv hvlo hvhi hband hsep
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN0
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  have hm0 : 0 < m := by linarith
  set v := √(1 - x ^ 2) with hv
  have hx1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hv0 : 0 < v := Real.sqrt_pos.2 hx1
  have hv2 : v ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hx1.le
  obtain ⟨hvle, hAup, hAlo⟩ := card_bounds_of_height hKc hKs hsN hm0.le hv0.le
    (by rw [hv2]; exact hvlo) (by rw [hv2]; exact hvhi) hvA hAv
  have hsepA : ∀ q ∈ band a b, c₀ / Kc * v / A ≤ ‖(p : E3) - q‖ := by
    intro q hq
    refine le_trans ?_ (hsep q hq)
    rw [div_mul_eq_mul_div, div_div, div_le_div_iff₀ (mul_pos hKc hA0) hsN]
    have := mul_le_mul_of_nonneg_left hvA hc₀.le
    linarith
  have hwidth' : b - a ≤ K₀ * (1 - x ^ 2) / A := by
    rw [le_div_iff₀ hA0, hwidth, ← hv2]
    have h1 : m ^ 2 / N * Ks⁻¹ ≤ v ^ 2 := by rw [mul_comm, hv2]; exact hvlo
    have h2 := mul_le_mul_of_nonneg_left h1 hK₀0.le
    have e : K₀ * (m ^ 2 / N * Ks⁻¹) = 2 * (C₂ * m) / N * (Kc * √Ks * m) := by
      rw [hK₀]; field_simp
    have h3 : 2 * R / N * A ≤ 2 * (C₂ * m) / N * (Kc * √Ks * m) :=
      mul_le_mul (by gcongr) hAup hA0.le (by positivity)
    linarith
  have hγ : ∀ θ, c₀ / Kc * v / A ≤ ‖(p : E3) - gamma x θ‖ :=
    le_norm_sub_gamma_of_band ha hb hsepA hxab
  have hσ : (sigma.real (band a b))⁻¹ ≤ N / (C₁ * m) :=
    inv_sigma_real_band_le ha hab hb hwidth (mul_pos hC₁ hm0) hRm hN0
  have hi : ∀ s : ℕ, IntegrableOn (fun q : S2 ↦ 1 / ‖(p : E3) - q‖ ^ s) (band a b) sigma :=
    integrableOn_inv_pow (div_pos hc₀ hsN) p (measurableSet_band a b) hsep
  have hI0 : ∀ s : ℕ, 0 ≤ ∫ q in band a b, 1 / ‖(p : E3) - q‖ ^ s ∂sigma := fun s ↦
    integral_nonneg fun q ↦ by positivity
  set u := √(1 - (p : E3) 2 ^ 2) with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  set I₁ := ∫ q in band a b, 1 / ‖(p : E3) - q‖ ^ 1 ∂sigma with hI₁
  set I₃ := ∫ q in band a b, 1 / ‖(p : E3) - q‖ ^ 3 ∂sigma with hI₃
  have J₁ : ∫ θ in 0..2 * Real.pi, 1 / ‖(p : E3) - gamma x θ‖ ≤ B₁ * (N / (C₁ * m) * I₁) := by
    have := (H₁ p x a b A hx hA ha hb hab hxab hwidth' hsepA).1
    simp only [pow_one] at this hI₁
    rw [← hI₁] at this
    exact this.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hσ (hI₁ ▸ integral_nonneg fun q ↦ by positivity)) hB₁.le)
  have J₃ : ∫ θ in 0..2 * Real.pi, 1 / ‖(p : E3) - gamma x θ‖ ^ 3 ≤ B₃ * (N / (C₁ * m) * I₃) :=
    ((H₃ p x a b A hx hA ha hb hab hxab hwidth' hsepA).1).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hσ (hI0 3)) hB₃.le)
  have hR : bigR ((p : E3) 2) x = 6 * u * v ^ 2 + 8 * v ^ 3 := by
    rw [bigR, ← hu, ← hv, hv2]
  have hAinv : 1 / (A : ℝ) ^ 2 ≤ (Kc * √Ks) ^ 2 / m ^ 2 := by
    have h1 := one_div_le_one_div_of_le (pow_pos (div_pos hm0 (mul_pos hKc hsKs)) 2)
      (pow_le_pow_left₀ (by positivity) hAlo 2)
    rwa [div_pow, one_div_div] at h1
  have T₁ : v * (B₁ * (N / (C₁ * m) * I₁)) / (A : ℝ) ^ 2 ≤ D₁ * (√N / m ^ 2 * I₁) :=
    first_term_le hC₁ hsN hm0 hB₁.le (hI0 1) hv0.le hvle hAinv
  have T₃ : (6 * u * v ^ 2 + 8 * v ^ 3) * (B₃ * (N / (C₁ * m) * I₃)) / (A : ℝ) ^ 2 ≤
      D₃ * ((u / m + 1 / √N) * I₃) :=
    third_term_le hC₁ hKs hsN hm0 hB₃.le (hI0 3) hu0 hv0.le hvle (hv2 ▸ hvhi) hAinv
  have hsum : √N / m ^ 2 * I₁ + (u / m + 1 / √N) * I₃ ≤
      E * ∫ q in band a b, major c₀ N p q ∂sigma := by
    rw [hI₁, hI₃, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hi 1).const_mul _) ((hi 3).const_mul _)]
    refine setIntegral_mono_on (((hi 1).const_mul _).add ((hi 3).const_mul _))
      ((integral_major_le hc₀ hN p).1.integrableOn.const_mul _) (measurableSet_band a b)
      fun q hq ↦ ?_
    exact kernel_le_major hc₀ hKs hN hm (hband _ hq) (hsep q hq)
  have h5 := H₅ p x A α hx hA hγ
  rw [← hv, hR] at h5
  exact assemble_bound hK₅.le hD₁0.le hD₃0.le hv0.le (by positivity) J₁ J₃ T₁ T₃
    (mul_nonneg (by positivity) (hI0 1)) (mul_nonneg (by positivity) (hI0 3)) hsum h5

/-- The bands `B_j` have disjoint interiors. -/
private lemma sum_setIntegral_band_le {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) {N M : ℕ} {r : ℕ → ℕ}
    (h : Admissible C₁ C₂ N M r) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 (2 * M - 1)) {G : S2 → ℝ}
    (hG : Integrable G sigma) (hG0 : ∀ q, 0 ≤ G q) :
    ∑ j ∈ S, ∫ q in band (heightH N (symmR M r) j) (heightH N (symmR M r) (j - 1)), G q ∂sigma ≤
      ∫ q, G q ∂sigma := by
  set H := heightH N (symmR M r)
  have hae : ∀ᵐ q : S2 ∂sigma, ∀ k ∈ Finset.range (2 * M), (q : E3) 2 ≠ H k := by
    refine (Finset.range (2 * M)).eventually_all.2 fun k _ ↦ ?_
    exact measure_eq_zero_iff_ae_notMem.1 (sigma_height_eq (H k))
  have e : ∀ j ∈ S, ∫ q in band (H j) (H (j - 1)), G q ∂sigma =
      ∫ q, (band (H j) (H (j - 1))).indicator G q ∂sigma := fun j _ ↦
    (integral_indicator (measurableSet_band _ _)).symm
  rw [Finset.sum_congr rfl e, ← integral_finsetSum _ fun j _ ↦
    hG.indicator (measurableSet_band _ _)]
  refine integral_mono_ae (integrable_finsetSum _ fun j _ ↦
    hG.indicator (measurableSet_band _ _)) hG ?_
  filter_upwards [hae] with q hq
  have key : ∀ j ∈ S, ∀ k ∈ S, j < k → q ∈ band (H j) (H (j - 1)) →
      q ∈ band (H k) (H (k - 1)) → False := by
    intro j hj k hk hjk hqj hqk
    have hj' := Finset.mem_Icc.1 (hS hj)
    have hk' := Finset.mem_Icc.1 (hS hk)
    have h1 : H (k - 1) ≤ H j := by
      rcases (show j ≤ k - 1 by omega).lt_or_eq with h1 | h1
      · exact (h.heightH_lt hC₁ h1 (by omega)).le
      · rw [h1]
    exact hq j (Finset.mem_range.2 (by omega)) (le_antisymm (hqk.2.trans h1) hqj.1)
  by_cases hex : ∃ j ∈ S, q ∈ band (H j) (H (j - 1))
  · obtain ⟨j, hj, hqj⟩ := hex
    rw [Finset.sum_eq_single_of_mem j hj fun k hk hkj ↦ ?_, indicator_of_mem hqj]
    refine indicator_of_notMem (fun hqk ↦ ?_) _
    rcases lt_or_gt_of_ne hkj with h1 | h1
    · exact key k hk j hj h1 hqk hqj
    · exact key j hj k hk h1 hqj hqk
  · rw [Finset.sum_eq_zero fun j hj ↦ indicator_of_notMem (fun hqj ↦ hex ⟨j, hj, hqj⟩) _]
    exact hG0 q

/-- **Lemma 6.5.** The point `p` is in the band `B_ℓ`, and the sums are over the parallels with
`j ≠ ℓ-1, ℓ, ℓ+1`. The sum of the absolute values is bounded. -/
theorem lemma6_5 {C₁ : ℝ} (hC₁ : 0 < C₁) (C₂ : ℝ) : ∃ K : ℝ, 0 < K ∧
    ∀ (N M : ℕ) (r : ℕ → ℕ) (α β : ℕ → ℝ), Admissible C₁ C₂ N M r →
    ∀ l ∈ Finset.Icc 1 (2 * M - 1),
    ∀ p ∈ band (heightH N (symmR M r) l) (heightH N (symmR M r) (l - 1)),
    ∑ j ∈ Finset.Icc 2 (2 * M - 2) with j + 2 ≤ l ∨ l + 2 ≤ j,
        |∑ i ∈ Finset.range (nMid M r j), Real.log ‖(p : E3) -
            gamma (heighth N (symmR M r) j) (α j + 2 * Real.pi * i / nMid M r j)‖ -
          nMid M r j * meanLog p (heighth N (symmR M r) j)| ≤ K ∧
    ∑ j ∈ Finset.Icc 1 (2 * M - 2) with j + 2 ≤ l ∨ l + 2 ≤ j,
        |∑ i ∈ Finset.range (nEdge M r j), Real.log ‖(p : E3) -
            gamma (heightH N (symmR M r) j) (β j + 2 * Real.pi * i / nEdge M r j)‖ -
          nEdge M r j * meanLog p (heightH N (symmR M r) j)| ≤ K := by
  obtain ⟨c₀, hc₀, Hsep⟩ := exists_separation_bands hC₁ C₂
  obtain ⟨Kc, hKc, Hcard⟩ := exists_card_bounds hC₁ C₂
  obtain ⟨Ks, hKs, Hsq⟩ := exists_one_sub_sq_bounds hC₁ C₂
  obtain ⟨C, hC, H⟩ := abs_parallel_le (C₂ := max C₂ 1) hc₀ hKc hKs hC₁
    (lt_max_of_lt_right one_pos)
  refine ⟨C * (3 + 1 / c₀), by positivity, ?_⟩
  intro N M r α β hadm l hl p hp
  have hN := hadm.one_le_card hC₁
  set Hh := heightH N (symmR M r) with hHh
  have hmaj := integral_major_le hc₀ hN p
  -- the bound of one parallel of the band `B_j`
  have one : ∀ j ∈ Finset.Icc 1 (2 * M - 2), (j + 2 ≤ l ∨ l + 2 ≤ j) → ∀ (x γ : ℝ) (A : ℕ),
      x ∈ Ioo (-1 : ℝ) 1 → x ∈ Icc (Hh j) (Hh (j - 1)) → (A ≠ 0 →
        √N * √(1 - x ^ 2) ≤ Kc * A ∧ (A : ℝ) ≤ Kc * (√N * √(1 - x ^ 2))) →
      Ks⁻¹ * (((min j (2 * M - j) : ℕ) : ℝ) ^ 2 / N) ≤ 1 - x ^ 2 →
      1 - x ^ 2 ≤ Ks * (((min j (2 * M - j) : ℕ) : ℝ) ^ 2 / N) →
      |∑ i ∈ Finset.range A, Real.log ‖(p : E3) - gamma x (γ + 2 * Real.pi * i / A)‖ -
        A * meanLog p x| ≤
        C * ∫ q in band (Hh j) (Hh (j - 1)), major c₀ N p q ∂sigma := by
    intro j hj hfar x γ A hx hxab hA hlo hhi
    rw [Finset.mem_Icc] at hj
    have hj1 : j ∈ Finset.Icc 1 (2 * M - 1) := Finset.mem_Icc.2 ⟨hj.1, by omega⟩
    rcases Nat.eq_zero_or_pos A with h0 | hA0
    · subst h0
      simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, sub_zero, abs_zero]
      exact mul_nonneg hC.le (integral_nonneg fun q ↦ major_nonneg _ _ _ _)
    have hA' := hA hA0.ne'
    have hR := hadm.symmR_bounds (j := j) hj.1 (by omega)
    have hm : (1 : ℝ) ≤ ((min j (2 * M - j) : ℕ) : ℝ) := by
      exact_mod_cast show 1 ≤ min j (2 * M - j) by omega
    have hHj := hadm.heightH_mem hC₁ hj.1 hj.2
    have hHj1 : Hh (j - 1) ≤ 1 := by
      rcases Nat.eq_zero_or_pos (j - 1) with h0 | h0
      · rw [h0, hHh, heightH_zero]
      · exact (hadm.heightH_mem hC₁ h0 (by omega)).2.le
    have hlt : Hh j < Hh (j - 1) := hadm.heightH_lt hC₁ (by omega) (by omega)
    have hw := heighth_add_sub (N := N) (r := symmR M r) hj.1
    refine H N A x γ (Hh j) (Hh (j - 1)) _ (symmR M r j) p hN hA0 hx hHj.1.le hHj1 hlt hxab hm
      hR.1 (hR.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) ?_
      hA'.1 hA'.2 hlo hhi ((Hsq N M r hadm).2.2 j hj1) fun q hq ↦
      Hsep N M r hadm l hl j hj1 hfar p hp q hq
    rw [hHh, ← hw.1, ← hw.2]; ring
  have total : ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (2 * M - 1) → ∀ D : ℕ → ℝ,
      (∀ j ∈ S, D j ≤ C * ∫ q in band (Hh j) (Hh (j - 1)), major c₀ N p q ∂sigma) →
      ∑ j ∈ S, D j ≤ C * (3 + 1 / c₀) := by
    intro S hS D hD
    refine (Finset.sum_le_sum hD).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      ((sum_setIntegral_band_le hC₁ hadm hS hmaj.1 (major_nonneg _ _ _)).trans hmaj.2) hC.le
  have hmem : ∀ j ∈ Finset.Icc 1 (2 * M - 2), ∀ x : ℝ,
      x = heighth N (symmR M r) j ∨ x = Hh j → x ∈ Icc (Hh j) (Hh (j - 1)) := by
    intro j hj x hx
    rw [Finset.mem_Icc] at hj
    have hw := heighth_add_sub (N := N) (r := symmR M r) hj.1
    have h0 : (0 : ℝ) ≤ (symmR M r j : ℝ) / N := by positivity
    rw [← hHh] at hw
    have hlt : Hh j < Hh (j - 1) := hadm.heightH_lt hC₁ (by omega) (by omega)
    rcases hx with rfl | rfl
    · constructor <;> linarith [hw.1, hw.2]
    · exact ⟨le_rfl, hlt.le⟩
  constructor
  · refine total _ (fun j hj ↦ ?_) _ fun j hj ↦ ?_
    · simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢; omega
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    have hj' : j ∈ Finset.Icc 1 (2 * M - 2) := Finset.mem_Icc.2 ⟨by omega, hj.1.2⟩
    have hj1 : j ∈ Finset.Icc 1 (2 * M - 1) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have hb := (Hsq N M r hadm).1 j hj1
    refine one j hj' hj.2 _ (α j) _ (hadm.heighth_mem hC₁ (by omega) (by omega))
      (hmem j hj' _ (.inl rfl)) (fun _ ↦ ?_) hb.1 hb.2
    exact ((Hcard N M r hadm).1 j hj1).2
  · refine total _ (fun j hj ↦ ?_) _ fun j hj ↦ ?_
    · simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢; omega
    rw [Finset.mem_filter] at hj
    have hj' := Finset.mem_Icc.1 hj.1
    have hb := (Hsq N M r hadm).2.1 j hj.1
    exact one j hj.1 hj.2 _ (β j) _ (hadm.heightH_mem hC₁ hj'.1 hj'.2)
      (hmem j hj.1 _ (.inr rfl)) ((Hcard N M r hadm).2 j hj.1) hb.1 hb.2

end OptimalCondition
