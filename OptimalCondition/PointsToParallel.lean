/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalCondition.Parallel
public import OptimalCondition.Quadrature

/-!
# Comparison of the finite sum with the integral along the parallel (Lemma 5.2)
-/

public section

open MeasureTheory Set

namespace OptimalCondition

/-- `γ_h` has period `2π`. -/
private lemma gamma_periodic (h : ℝ) : Function.Periodic (gamma h) (2 * Real.pi) := fun θ ↦ by
  simp [gamma, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The integrals over `A` adjacent arcs of angle `2π/A` add up to the integral over a period. -/
private lemma sum_integral_arcs {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi))
    (hi : ∀ a b : ℝ, IntervalIntegrable f volume a b) {A : ℕ} (hA : 1 ≤ A) (α : ℝ) :
    ∑ i ∈ Finset.range A, ∫ θ in (α + 2 * Real.pi * i / A - Real.pi / A)..
        (α + 2 * Real.pi * i / A + Real.pi / A), f θ = ∫ θ in 0..2 * Real.pi, f θ := by
  have hA0 : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set a : ℕ → ℝ := fun i ↦ α - Real.pi / A + 2 * Real.pi * i / A with ha
  have e : ∀ i : ℕ, (∫ θ in (α + 2 * Real.pi * i / A - Real.pi / A)..
      (α + 2 * Real.pi * i / A + Real.pi / A), f θ) = ∫ θ in a i..a (i + 1), f θ := by
    intro i
    congr 1
    · simp only [ha]; ring
    · simp only [ha, Nat.cast_add_one]; ring
  simp only [e]
  rw [intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦ hi _ _]
  have h0 : a A = a 0 + 2 * Real.pi := by
    simp only [ha, Nat.cast_zero]; field_simp; ring
  rw [h0, hf.intervalIntegral_add_eq (a 0) 0, zero_add]

/-- The parallel is divided in `A` arcs of angle `2π/A`, centered at the points. -/
theorem natCast_mul_meanLog_eq_sum (p : S2) {h : ℝ} (hh : h ∈ Icc (-1 : ℝ) 1) {A : ℕ} (hA : 1 ≤ A)
    (α : ℝ) :
    A * meanLog p h = ∑ i ∈ Finset.range A, A / (2 * Real.pi) *
      ∫ θ in (α + 2 * Real.pi * i / A - Real.pi / A)..(α + 2 * Real.pi * i / A + Real.pi / A),
        Real.log ‖(p : E3) - gamma h θ‖ := by
  have hA0 : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hper : Function.Periodic (fun θ ↦ Real.log ‖(p : E3) - gamma h θ‖) (2 * Real.pi) :=
    fun θ ↦ by simp only [gamma_periodic h θ]
  rw [← Finset.mul_sum, sum_integral_arcs hper
    (fun a b ↦ intervalIntegrable_log_norm_sub_gamma p hh a b) hA, meanLog]
  field_simp

/-- The estimate of the third derivative in one arc: if `g ≥ δ v / A`, the values of `g` in an arc
of angle `2π/A` are comparable, so it is bounded by the mean value over the arc of `v/g + R/g³`. -/
private lemma abs_deriv_three_le_arc {δ : ℝ} (hδ : 0 < δ) (p : S2) {h : ℝ}
    (hh : h ∈ Icc (-1 : ℝ) 1) {A : ℕ} (hA : 1 ≤ A)
    (hg : ∀ θ, δ * √(1 - h ^ 2) / A ≤ ‖(p : E3) - gamma h θ‖)
    (hpos : ∀ θ, 0 < ‖(p : E3) - gamma h θ‖) {a b x : ℝ} (hab : b - a = 2 * Real.pi / A)
    (hx : x ∈ Icc a b) :
    |iteratedDeriv 3 (fun θ ↦ Real.log ‖(p : E3) - gamma h θ‖) x| ≤
      (1 + 2 * Real.pi / δ) ^ 3 * (A / (2 * Real.pi)) *
        ∫ θ in a..b, (√(1 - h ^ 2) / ‖(p : E3) - gamma h θ‖ +
          bigR ((p : E3) 2) h / ‖(p : E3) - gamma h θ‖ ^ 3) := by
  set v := √(1 - h ^ 2)
  set g : ℝ → ℝ := fun θ ↦ ‖(p : E3) - gamma h θ‖ with hgdef
  set R := bigR ((p : E3) 2) h with hR
  set L := 1 + 2 * Real.pi / δ with hL
  set w : ℝ → ℝ := fun θ ↦ v / g θ + R / g θ ^ 3 with hw
  have : (0 : ℝ) < A := by exact_mod_cast hA
  have := Real.pi_pos
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hR0 : 0 ≤ R := by
    have h1 : 0 ≤ 1 - h ^ 2 := by nlinarith [hh.1, hh.2]
    simp only [hR, bigR]
    positivity
  have hL1 : 1 ≤ L := by
    have : 0 ≤ 2 * Real.pi / δ := by positivity
    linarith
  have hab' : a ≤ b := by
    have : 0 ≤ 2 * Real.pi / A := by positivity
    linarith
  have hgc : Continuous g :=
    (continuous_const.sub (continuous_gamma.comp (Continuous.prodMk_right h))).norm
  have hwc : Continuous w :=
    (continuous_const.div hgc fun θ ↦ (hpos θ).ne').add
      (continuous_const.div (hgc.pow 3) fun θ ↦ (pow_pos (hpos θ) 3).ne')
  have key : ∀ θ ∈ Icc a b, w x ≤ L ^ 3 * w θ := by
    intro θ hθ
    have hlip : g θ ≤ g x + v * (2 * Real.pi / A) := by
      have h1 := norm_gamma_sub_same_le hh x θ
      have h2 : |x - θ| ≤ 2 * Real.pi / A := by
        rw [abs_le]
        constructor <;> linarith [hθ.1, hθ.2, hx.1, hx.2]
      have h3 := norm_sub_le_norm_sub_add_norm_sub (p : E3) (gamma h x) (gamma h θ)
      have h4 : v * |x - θ| ≤ v * (2 * Real.pi / A) := mul_le_mul_of_nonneg_left h2 hv0
      simp only [hgdef]
      linarith
    have h5 : v * (2 * Real.pi / A) ≤ 2 * Real.pi / δ * g x := by
      have := mul_le_mul_of_nonneg_left (hg x) (show 0 ≤ 2 * Real.pi / δ by positivity)
      refine le_trans (le_of_eq ?_) this
      field_simp
    have hle : g θ ≤ L * g x := by rw [hL]; linarith
    have hθ0 : 0 < g θ := hpos θ
    have hx0 : 0 < g x := hpos x
    have e1 : v / g x ≤ L ^ 3 * (v / g θ) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hx0 hθ0]
      have : g θ ≤ L ^ 3 * g x :=
        hle.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hL1 (by norm_num)) hx0.le)
      nlinarith [mul_le_mul_of_nonneg_left this hv0]
    have e2 : R / g x ^ 3 ≤ L ^ 3 * (R / g θ ^ 3) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (pow_pos hx0 3) (pow_pos hθ0 3)]
      have : g θ ^ 3 ≤ L ^ 3 * g x ^ 3 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hθ0.le hle 3
      nlinarith [mul_le_mul_of_nonneg_left this hR0]
    simp only [hw]
    linarith
  have h3 : |iteratedDeriv 3 (fun θ ↦ Real.log ‖(p : E3) - gamma h θ‖) x| ≤ w x :=
    lemma5_1 p hh fun e ↦ (hpos x).ne' (by simp only [e, sub_self, norm_zero])
  have h4 : (b - a) * w x ≤ L ^ 3 * ∫ θ in a..b, w θ := by
    have := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ ↦ w x) hab'
      intervalIntegrable_const ((hwc.const_mul (L ^ 3)).intervalIntegrable _ _) key
    rwa [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      smul_eq_mul] at this
  refine h3.trans ?_
  rw [hab] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ (A : ℝ) / (2 * Real.pi) by positivity)
  calc w x = A / (2 * Real.pi) * (2 * Real.pi / A * w x) := by field_simp
    _ ≤ A / (2 * Real.pi) * (L ^ 3 * ∫ θ in a..b, w θ) := h5
    _ = L ^ 3 * (A / (2 * Real.pi)) * ∫ θ in a..b, w θ := by ring

/-- Lemma A.2 in one arc of angle `2π/A`, multiplied by `A/2π`. -/
private lemma corrected_midpoint_arc {A : ℕ} (hA : 1 ≤ A) (c : ℝ) {F : ℝ → ℝ} {K : ℝ}
    (hF : ContDiff ℝ 3 F)
    (hK : ∀ x ∈ Icc (c - Real.pi / A) (c + Real.pi / A), |iteratedDeriv 3 F x| ≤ K) :
    |(A : ℝ) / (2 * Real.pi) * (∫ θ in (c - Real.pi / A)..(c + Real.pi / A), F θ) - F c -
        2 * Real.pi / A / 24 *
          ∫ θ in (c - Real.pi / A)..(c + Real.pi / A), iteratedDeriv 2 F θ| ≤
      (2 * Real.pi / A) ^ 3 * K / 64 := by
  have := Real.pi_pos
  have : (0 : ℝ) < A := by exact_mod_cast hA
  have hlen : c + Real.pi / A - (c - Real.pi / A) = 2 * Real.pi / A := by ring
  have hmid : (c - Real.pi / A + (c + Real.pi / A)) / 2 = c := by ring
  have hlt : c - Real.pi / A < c + Real.pi / A := by
    have : 0 < Real.pi / A := by positivity
    linarith
  have hU := uniqueDiffOn_Icc hlt
  have h3 : ∀ x ∈ Icc (c - Real.pi / A) (c + Real.pi / A),
      |iteratedDerivWithin 3 F (Icc (c - Real.pi / A) (c + Real.pi / A)) x| ≤ K := by
    intro x hx
    rw [iteratedDerivWithin_eq_iteratedDeriv hU hF.contDiffAt hx]
    exact hK x hx
  have h2 : (∫ x in (c - Real.pi / A)..(c + Real.pi / A),
      iteratedDerivWithin 2 F (Icc (c - Real.pi / A) (c + Real.pi / A)) x) =
      ∫ x in (c - Real.pi / A)..(c + Real.pi / A), iteratedDeriv 2 F x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hlt.le] at hx
    exact iteratedDerivWithin_eq_iteratedDeriv hU (hF.of_le (by norm_num)).contDiffAt hx
  have := corrected_midpoint_rule hlt hF.contDiffOn h3
  rw [h2, hlen, hmid] at this
  have hk : 0 ≤ (A : ℝ) / (2 * Real.pi) := by positivity
  have h4 := mul_le_mul_of_nonneg_left this hk
  rw [← abs_of_nonneg hk, ← abs_mul, abs_of_nonneg hk] at h4
  refine le_of_eq_of_le (congrArg abs ?_) (h4.trans_eq ?_)
  · field_simp
  · field_simp

/-- The integral over a period of the second derivative of a smooth periodic function is zero. -/
private lemma integral_iteratedDeriv_two_of_periodic {F : ℝ → ℝ} {T : ℝ} (hF : ContDiff ℝ 3 F)
    (hper : Function.Periodic F T) :
    Function.Periodic (iteratedDeriv 2 F) T ∧ ∫ θ in 0..T, iteratedDeriv 2 F θ = 0 := by
  have hshift : (fun x ↦ F (x + T)) = F := funext hper
  have hD2c : Continuous (iteratedDeriv 2 F) := hF.continuous_iteratedDeriv 2 (by norm_num)
  refine ⟨fun θ ↦ by rw [← congrFun (iteratedDeriv_comp_add_const 2 F T) θ, hshift], ?_⟩
  have hd : Differentiable ℝ (deriv F) := by
    have := hF.differentiable_iteratedDeriv 1 (by norm_num)
    rwa [iteratedDeriv_one] at this
  have e2 : iteratedDeriv 2 F = deriv (deriv F) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [intervalIntegral.integral_deriv_eq_sub' (deriv F) e2.symm (fun x _ ↦ hd x)
    hD2c.continuousOn, sub_eq_zero]
  have := deriv_comp_add_const F T 0
  rw [hshift, zero_add] at this
  exact this.symm

/-- **Lemma 5.2**, first part (17). The hypothesis says that `dist(p, Q_h) ≥ δ √(1-h²) / A`; the
constant depends only on `δ`. -/
theorem lemma5_2 {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ, 0 < K ∧ ∀ (p : S2) (h : ℝ) (A : ℕ) (α : ℝ),
    h ∈ Ioo (-1 : ℝ) 1 → 1 ≤ A → (∀ θ, δ * √(1 - h ^ 2) / A ≤ ‖(p : E3) - gamma h θ‖) →
    |∑ i ∈ Finset.range A, Real.log ‖(p : E3) - gamma h (α + 2 * Real.pi * i / A)‖ -
        A * meanLog p h| ≤
      K / (A : ℝ) ^ 2 *
        (√(1 - h ^ 2) * (∫ θ in 0..2 * Real.pi, 1 / ‖(p : E3) - gamma h θ‖) +
          bigR ((p : E3) 2) h * ∫ θ in 0..2 * Real.pi, 1 / ‖(p : E3) - gamma h θ‖ ^ 3) := by
  have := Real.pi_pos
  refine ⟨(2 * Real.pi) ^ 2 * (1 + 2 * Real.pi / δ) ^ 3 / 64, by positivity, ?_⟩
  intro p h A α hh hA hg
  have hh' : h ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hh
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  have hv : 0 < √(1 - h ^ 2) := Real.sqrt_pos.2 (by nlinarith [hh.1, hh.2])
  have hpos : ∀ θ, 0 < ‖(p : E3) - gamma h θ‖ := fun θ ↦
    lt_of_lt_of_le (div_pos (mul_pos hδ hv) hA0) (hg θ)
  have hne : ∀ θ, (p : E3) ≠ gamma h θ := fun θ e ↦
    (hpos θ).ne' (by simp only [e, sub_self, norm_zero])
  set F : ℝ → ℝ := fun θ ↦ Real.log ‖(p : E3) - gamma h θ‖ with hF
  have hFs : ContDiff ℝ 3 F :=
    contDiff_iff_contDiffAt.2 fun θ ↦ contDiffAt_log_norm_sub_gamma (hne θ) 3
  have hFper : Function.Periodic F (2 * Real.pi) := fun θ ↦ by
    simp only [hF, gamma_periodic h θ]
  have hD2c : Continuous (iteratedDeriv 2 F) := hFs.continuous_iteratedDeriv 2 (by norm_num)
  obtain ⟨hD2per, hD2int⟩ := integral_iteratedDeriv_two_of_periodic hFs hFper
  set w : ℝ → ℝ := fun θ ↦ √(1 - h ^ 2) / ‖(p : E3) - gamma h θ‖ +
    bigR ((p : E3) 2) h / ‖(p : E3) - gamma h θ‖ ^ 3 with hw
  have hgc : Continuous fun θ ↦ ‖(p : E3) - gamma h θ‖ :=
    (continuous_const.sub (continuous_gamma.comp (Continuous.prodMk_right h))).norm
  have hc1 : Continuous fun θ ↦ 1 / ‖(p : E3) - gamma h θ‖ :=
    continuous_const.div hgc fun θ ↦ (hpos θ).ne'
  have hc3 : Continuous fun θ ↦ 1 / ‖(p : E3) - gamma h θ‖ ^ 3 :=
    continuous_const.div (hgc.pow 3) fun θ ↦ (pow_pos (hpos θ) 3).ne'
  have hwc : Continuous w :=
    (continuous_const.div hgc fun θ ↦ (hpos θ).ne').add
      (continuous_const.div (hgc.pow 3) fun θ ↦ (pow_pos (hpos θ) 3).ne')
  have hwper : Function.Periodic w (2 * Real.pi) := fun θ ↦ by
    simp only [hw, gamma_periodic h θ]
  set c : ℕ → ℝ := fun i ↦ α + 2 * Real.pi * i / A
  set L := 1 + 2 * Real.pi / δ
  set I : (ℝ → ℝ) → ℕ → ℝ := fun f i ↦ ∫ θ in (c i - Real.pi / A)..(c i + Real.pi / A), f θ
  have harc : ∀ i : ℕ, |(A : ℝ) / (2 * Real.pi) * I F i - F (c i) -
      2 * Real.pi / A / 24 * I (iteratedDeriv 2 F) i| ≤
      (2 * Real.pi / A) ^ 3 * (L ^ 3 * (A / (2 * Real.pi)) * I w i) / 64 := fun i ↦
    corrected_midpoint_arc hA (c i) hFs fun x hx ↦
      abs_deriv_three_le_arc hδ p hh' hA hg hpos (by ring) hx
  have hsum := (Finset.abs_sum_le_sum_abs _ (Finset.range A)).trans
    (Finset.sum_le_sum fun i _ ↦ harc i)
  have hS2 : ∑ i ∈ Finset.range A, I (iteratedDeriv 2 F) i = 0 := by
    rw [← hD2int]
    exact sum_integral_arcs hD2per (fun a b ↦ hD2c.intervalIntegrable a b) hA α
  have hSw : ∑ i ∈ Finset.range A, I w i = ∫ θ in 0..2 * Real.pi, w θ :=
    sum_integral_arcs hwper (fun a b ↦ hwc.intervalIntegrable a b) hA α
  have hw2 : ∫ θ in 0..2 * Real.pi, w θ =
      √(1 - h ^ 2) * (∫ θ in 0..2 * Real.pi, 1 / ‖(p : E3) - gamma h θ‖) +
        bigR ((p : E3) 2) h * ∫ θ in 0..2 * Real.pi, 1 / ‖(p : E3) - gamma h θ‖ ^ 3 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hc1.const_mul _).intervalIntegrable _ _)
        ((hc3.const_mul _).intervalIntegrable _ _)]
    simp only [hw, mul_one_div]
  have hL' : ∑ i ∈ Finset.range A, ((A : ℝ) / (2 * Real.pi) * I F i - F (c i) -
      2 * Real.pi / A / 24 * I (iteratedDeriv 2 F) i) =
      A * meanLog p h - ∑ i ∈ Finset.range A, F (c i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum _ (I (iteratedDeriv 2 F)),
      hS2, mul_zero, sub_zero, natCast_mul_meanLog_eq_sum p hh' hA α]
  rw [hL'] at hsum
  have hR' : ∑ i ∈ Finset.range A,
      (2 * Real.pi / A) ^ 3 * (L ^ 3 * (A / (2 * Real.pi)) * I w i) / 64 =
      (2 * Real.pi) ^ 2 * L ^ 3 / 64 / (A : ℝ) ^ 2 * ∫ θ in 0..2 * Real.pi, w θ := by
    rw [← hSw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp
  rw [hR', hw2, abs_sub_comm] at hsum
  exact hsum

/-- Moving a point of a thin band along its meridian to the parallel `Q_h` of the band. -/
private lemma norm_gamma_sub_le_of_band {t h a b K₀ A : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (hh : h ∈ Icc (-1 : ℝ) 1) (htab : t ∈ Icc a b) (hhab : h ∈ Icc a b)
    (hv : 0 < √(1 - h ^ 2)) (hwidth : b - a ≤ K₀ * √(1 - h ^ 2) ^ 2 / A) (θ : ℝ) :
    ‖gamma t θ - gamma h θ‖ ≤ 2 * K₀ * √(1 - h ^ 2) / A := by
  rw [parDist_eq ht hh]
  have h1 := parDist_mul_le ht hh
  have h2 : |h - t| ≤ b - a := by
    rw [abs_le]
    constructor <;> linarith [htab.1, htab.2, hhab.1, hhab.2]
  have h3 : parDist t h * √(1 - h ^ 2) ≤ 2 * (b - a) := by
    have hD : 0 ≤ parDist t h := Real.sqrt_nonneg _
    have : 0 ≤ parDist t h * √(1 - t ^ 2) := mul_nonneg hD (Real.sqrt_nonneg _)
    rw [mul_add] at h1
    linarith
  have h4 : 2 * (b - a) ≤ 2 * K₀ * √(1 - h ^ 2) / A * √(1 - h ^ 2) := by
    have e : 2 * K₀ * √(1 - h ^ 2) / A * √(1 - h ^ 2) = 2 * (K₀ * √(1 - h ^ 2) ^ 2 / A) := by
      ring
    rw [e]; linarith
  exact le_of_mul_le_mul_right (h3.trans h4) hv

/-- Two points at distance at most `2K₀m/δ`, both at distance at least `m` of `p`, have comparable
kernels. -/
private lemma rpow_compare_of_near {δ K₀ m v A : ℝ} {p x y : E3} (hδ : 0 < δ) (hK₀ : 0 < K₀)
    (s : ℕ) (hm0 : 0 < m) (hm : m = δ * v / A) (hxy : ‖x - y‖ ≤ 2 * K₀ * v / A)
    (hx : m ≤ ‖p - x‖) (hy : m ≤ ‖p - y‖) :
    1 / ‖p - y‖ ^ s ≤ (1 + 2 * K₀ / δ) ^ s * (1 / ‖p - x‖ ^ s) ∧
      1 / ‖p - x‖ ^ s ≤ (1 + 2 * K₀ / δ) ^ s * (1 / ‖p - y‖ ^ s) := by
  set L := 1 + 2 * K₀ / δ with hL
  have hK : 0 ≤ 2 * K₀ / δ := by positivity
  have hmove : ‖x - y‖ ≤ 2 * K₀ / δ * m := by
    refine hxy.trans_eq ?_
    rw [hm]; field_simp
  have hpow : ∀ x y : ℝ, 0 < x → 0 < y → x ≤ L * y → 1 / y ^ s ≤ L ^ s * (1 / x ^ s) := by
    intro x y hx hy hxy
    rw [mul_one_div, div_le_div_iff₀ (pow_pos hy s) (pow_pos hx s), one_mul, ← mul_pow]
    exact pow_le_pow_left₀ hx.le hxy s
  constructor
  · refine hpow _ _ (hm0.trans_le hx) (hm0.trans_le hy) ?_
    have h4 := norm_sub_le_norm_sub_add_norm_sub p y x
    rw [norm_sub_rev y] at h4
    have := mul_le_mul_of_nonneg_left hy hK
    rw [hL]; linarith
  · refine hpow _ _ (hm0.trans_le hy) (hm0.trans_le hx) ?_
    have h4 := norm_sub_le_norm_sub_add_norm_sub p x y
    have := mul_le_mul_of_nonneg_left hx hK
    rw [hL]; linarith

/-- A continuous function comparable in `[a, b]` with the number `x` has a mean value comparable
with `x`. -/
private lemma le_mul_mean_and_mean_le_mul {J : ℝ → ℝ} {a b c x : ℝ} (hab : a < b)
    (hJ : Continuous J) (h : ∀ t ∈ Icc a b, x ≤ c * J t ∧ J t ≤ c * x) :
    x ≤ c * ((∫ t in a..b, J t) / (b - a)) ∧ (∫ t in a..b, J t) / (b - a) ≤ c * x := by
  have hba : 0 < b - a := by linarith
  have hlo := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ ↦ x) hab.le
    intervalIntegrable_const ((hJ.const_mul c).intervalIntegrable _ _) fun t ht ↦ (h t ht).1
  have hhi := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ ↦ c * x) hab.le
    (hJ.intervalIntegrable _ _) intervalIntegrable_const fun t ht ↦ (h t ht).2
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul] at hlo
  rw [intervalIntegral.integral_const, smul_eq_mul] at hhi
  constructor
  · rw [← mul_div_assoc, le_div_iff₀ hba, mul_comm]; exact hlo
  · rw [div_le_iff₀ hba, mul_comm]; exact hhi

/-- **Lemma 5.2**, second part: the integral over the parallel is comparable to the mean value over
a thin band that contains it. The paper has the exponents `s = 1` and `s = 3`. -/
theorem lemma5_2_band {δ K₀ : ℝ} (hδ : 0 < δ) (hK₀ : 0 < K₀) (s : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (p : S2) (h a b : ℝ) (A : ℕ),
      h ∈ Ioo (-1 : ℝ) 1 → 1 ≤ A → -1 ≤ a → b ≤ 1 → a < b → h ∈ Icc a b →
      b - a ≤ K₀ * (1 - h ^ 2) / A →
      (∀ q ∈ band a b, δ * √(1 - h ^ 2) / A ≤ ‖(p : E3) - q‖) →
      ∫ θ in 0..2 * Real.pi, 1 / ‖(p : E3) - gamma h θ‖ ^ s ≤
          K * ((sigma.real (band a b))⁻¹ * ∫ q in band a b, 1 / ‖(p : E3) - q‖ ^ s ∂sigma) ∧
        (sigma.real (band a b))⁻¹ * ∫ q in band a b, 1 / ‖(p : E3) - q‖ ^ s ∂sigma ≤
          K * ∫ θ in 0..2 * Real.pi, 1 / ‖(p : E3) - gamma h θ‖ ^ s := by
  have hπ := Real.pi_pos
  set L := 1 + 2 * K₀ / δ
  have hL0 : 0 < L := by
    have : 0 ≤ 2 * K₀ / δ := by positivity
    linarith
  refine ⟨2 * Real.pi * L ^ s, by positivity, ?_⟩
  intro p h a b A hh hA ha hb hab hhab hwidth hsep
  have hh' : h ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hh
  have : (0 : ℝ) < A := by exact_mod_cast hA
  have hv : 0 < √(1 - h ^ 2) := Real.sqrt_pos.2 (by nlinarith [hh.1, hh.2])
  set v := √(1 - h ^ 2)
  have hv2 : v ^ 2 = 1 - h ^ 2 := Real.sq_sqrt (by nlinarith [hh.1, hh.2])
  set m := δ * v / A with hm
  have hm0 : 0 < m := by positivity
  have hmem : ∀ t ∈ Icc a b, t ∈ Icc (-1 : ℝ) 1 := fun t ht ↦
    ⟨ha.trans ht.1, ht.2.trans hb⟩
  have hlow : ∀ t ∈ Icc a b, ∀ θ, m ≤ ‖(p : E3) - gamma t θ‖ := by
    intro t ht θ
    let q : S2 := ⟨gamma t θ, mem_sphere_zero_iff_norm.2 (norm_gamma (hmem t ht) θ)⟩
    have e : (q : E3) 2 = t := by simp [q, gamma]
    have hq : q ∈ band a b := show (q : E3) 2 ∈ Icc a b from e.symm ▸ ht
    exact hsep q hq
  have hwidth' : b - a ≤ K₀ * v ^ 2 / A := by rwa [hv2]
  have hcomp : ∀ t ∈ Icc a b, ∀ θ,
      1 / ‖(p : E3) - gamma h θ‖ ^ s ≤ L ^ s * (1 / ‖(p : E3) - gamma t θ‖ ^ s) ∧
        1 / ‖(p : E3) - gamma t θ‖ ^ s ≤ L ^ s * (1 / ‖(p : E3) - gamma h θ‖ ^ s) :=
    fun t ht θ ↦ rpow_compare_of_near hδ hK₀ s hm0 hm
      (norm_gamma_sub_le_of_band (hmem t ht) hh' ht hhab hv hwidth' θ)
      (hlow t ht θ) (hlow h hhab θ)
  set f : E3 → ℝ := fun q ↦ 1 / max ‖(p : E3) - q‖ m ^ s with hf
  have hfc : Continuous f :=
    continuous_const.div (((continuous_const.sub continuous_id).norm.max continuous_const).pow s)
      fun q ↦ (pow_pos (lt_max_of_lt_right hm0) s).ne'
  have hfg : ∀ t ∈ Icc a b, ∀ θ, f (gamma t θ) = 1 / ‖(p : E3) - gamma t θ‖ ^ s := by
    intro t ht θ
    simp only [hf, max_eq_left (hlow t ht θ)]
  have hbint : (∫ q in band a b, 1 / ‖(p : E3) - q‖ ^ s ∂sigma) = ∫ q in band a b, f q ∂sigma := by
    refine setIntegral_congr_fun (measurableSet_band a b) fun q hq ↦ ?_
    simp only [hf, max_eq_left (hsep q hq)]
  have hfi : IntegrableOn (fun q : S2 ↦ f q) (band a b) sigma :=
    ((hfc.comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  set J : ℝ → ℝ := fun t ↦ ∫ θ in 0..2 * Real.pi, f (gamma t θ) with hJ
  have hJc : Continuous J :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t θ ↦ f (gamma t θ)) (hfc.comp continuous_gamma) 0 (2 * Real.pi)
  have hJh : J h = ∫ θ in 0..2 * Real.pi, 1 / ‖(p : E3) - gamma h θ‖ ^ s :=
    intervalIntegral.integral_congr fun θ _ ↦ hfg h hhab θ
  have hci : ∀ t, IntervalIntegrable (fun θ ↦ f (gamma t θ)) volume 0 (2 * Real.pi) := fun t ↦
    (hfc.comp (continuous_gamma.comp (Continuous.prodMk_right t))).intervalIntegrable _ _
  have hJcomp : ∀ t ∈ Icc a b, J h ≤ L ^ s * J t ∧ J t ≤ L ^ s * J h := by
    intro t ht
    simp only [hJ, ← intervalIntegral.integral_const_mul]
    constructor
    · refine intervalIntegral.integral_mono_on (by positivity) (hci h) ((hci t).const_mul _)
        fun θ _ ↦ ?_
      rw [hfg h hhab, hfg t ht]; exact (hcomp t ht θ).1
    · refine intervalIntegral.integral_mono_on (by positivity) (hci t) ((hci h).const_mul _)
        fun θ _ ↦ ?_
      rw [hfg h hhab, hfg t ht]; exact (hcomp t ht θ).2
  have havg : (sigma.real (band a b))⁻¹ * ∫ q in band a b, 1 / ‖(p : E3) - q‖ ^ s ∂sigma =
      (2 * Real.pi)⁻¹ * ((∫ t in a..b, J t) / (b - a)) := by
    rw [hbint, sigma_real_band ha hab.le hb, setIntegral_band hfc.measurable ha hab.le hb hfi]
    have : b - a ≠ 0 := by linarith
    simp only [hJ]
    field_simp
    ring
  obtain ⟨hlo', hhi'⟩ := le_mul_mean_and_mean_le_mul hab hJc hJcomp
  have hJ0 : 0 ≤ J h :=
    intervalIntegral.integral_nonneg (by positivity) fun θ _ ↦ by
      simp only [hf]; positivity
  rw [havg, ← hJh]
  constructor
  · refine hlo'.trans_eq ?_
    field_simp
  · have h1 : (2 * Real.pi)⁻¹ ≤ 2 * Real.pi :=
      (inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])).trans
        (by linarith [Real.pi_gt_three])
    calc (2 * Real.pi)⁻¹ * ((∫ t in a..b, J t) / (b - a))
        ≤ (2 * Real.pi)⁻¹ * (L ^ s * J h) := mul_le_mul_of_nonneg_left hhi' (by positivity)
      _ ≤ 2 * Real.pi * (L ^ s * J h) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 * Real.pi * L ^ s * J h := by ring

end OptimalCondition
