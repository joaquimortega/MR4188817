/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalCondition.Defs
import OptimalCondition.SphereCoordinates

/-!
# The normalized surface measure of the sphere

Integration in cylindrical coordinates (height and longitude), the measure of a band, and the
invariance under rotations in the form `∫ g(⟨p, q⟩) dσ(q) = ½ ∫_{-1}^{1} g(t) dt`.
-/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace OptimalCondition

/-- The band `{q ∈ 𝕊² : a ≤ ⟨q, e₃⟩ ≤ b}`. -/
def band (a b : ℝ) : Set S2 := {q | (q : E3) 2 ∈ Icc a b}

/-- A band is measurable. -/
theorem measurableSet_band (a b : ℝ) : MeasurableSet (band a b) := by
  have : Continuous fun q : S2 ↦ (q : E3) 2 :=
    (PiLp.continuous_apply 2 _ 2).comp continuous_subtypeVal
  exact this.measurable measurableSet_Icc

private theorem toSphere_univ :
    (volume : Measure E3).toSphere univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin,
    EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
    Nat.cast_ofNat, ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

private theorem sigma_eq : sigma =
    ENNReal.ofReal (4 * Real.pi)⁻¹ • (volume : Measure E3).toSphere := by
  rw [sigma, toSphere_univ, ENNReal.ofReal_inv_of_pos (by positivity)]

/-- `σ` is a probability measure. -/
instance isProbabilityMeasure_sigma : IsProbabilityMeasure sigma := by
  refine ⟨?_⟩
  rw [sigma_eq, smul_apply, toSphere_univ, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

/-- The third coordinate of `γ_h(θ)` is the height `h`. -/
@[simp]
theorem gamma_apply_two (h θ : ℝ) : gamma h θ 2 = h := rfl

/-- The parametrization of a parallel is `2π`-periodic. -/
theorem gamma_periodic (h : ℝ) : Function.Periodic (gamma h) (2 * Real.pi) := fun θ ↦ by
  simp only [gamma, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The points of the parallels are in the sphere. -/
theorem norm_gamma {h : ℝ} (hh : h ∈ Icc (-1 : ℝ) 1) (θ : ℝ) : ‖gamma h θ‖ = 1 := by
  have h1 : 0 ≤ 1 - h ^ 2 := by nlinarith [hh.1, hh.2]
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp only [gamma, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Matrix.cons_val, mul_pow,
    Real.sq_sqrt h1]
  linear_combination (1 - h ^ 2) * Real.cos_sq_add_sin_sq θ

/-- The squares of the coordinates of a point of the sphere add up to `1`. -/
theorem sum_sq_sphere (p : S2) :
    (p : E3) 0 ^ 2 + (p : E3) 1 ^ 2 + (p : E3) 2 ^ 2 = 1 := by
  have := EuclideanSpace.real_norm_sq_eq (p : E3)
  rw [norm_eq_of_mem_sphere, Fin.sum_univ_three] at this
  rw [← this, one_pow]

/-- A lower bound for the distance from `p` to a band holds on every parallel of the band. -/
theorem le_norm_sub_gamma_of_band {p : E3} {a b m t : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1)
    (hsep : ∀ q ∈ band a b, m ≤ ‖p - q‖) (ht : t ∈ Icc a b) (θ : ℝ) : m ≤ ‖p - gamma t θ‖ :=
  hsep ⟨gamma t θ,
    mem_sphere_zero_iff_norm.2 (norm_gamma ⟨ha.trans ht.1, ht.2.trans hb⟩ θ)⟩ ht

/-- Every point of the sphere is in a parallel. -/
theorem exists_eq_gamma (p : S2) : ∃ φ ∈ Ico 0 (2 * Real.pi), (p : E3) = gamma ((p : E3) 2) φ := by
  set z : ℂ := ⟨(p : E3) 0, (p : E3) 1⟩ with hz
  have hr : √(1 - (p : E3) 2 ^ 2) = ‖z‖ := by
    rw [Complex.norm_def, Complex.normSq_apply, hz]
    congr 1
    linear_combination -(sum_sq_sphere p)
  have key : ∀ φ : ℝ, Real.cos φ = Real.cos z.arg → Real.sin φ = Real.sin z.arg →
      (p : E3) = gamma ((p : E3) 2) φ := by
    intro φ hc hs
    refine PiLp.ext fun i ↦ ?_
    fin_cases i
    · change (p : E3) 0 = √(1 - (p : E3) 2 ^ 2) * Real.cos φ
      rw [hr, hc, Complex.norm_mul_cos_arg]
    · change (p : E3) 1 = √(1 - (p : E3) 2 ^ 2) * Real.sin φ
      rw [hr, hs, Complex.norm_mul_sin_arg]
    · rfl
  have h1 := Complex.neg_pi_lt_arg z
  have h2 := Complex.arg_le_pi z
  have h3 := Real.pi_pos
  by_cases h : 0 ≤ z.arg
  · exact ⟨z.arg, ⟨h, by linarith⟩, key _ rfl rfl⟩
  · exact ⟨z.arg + 2 * Real.pi, ⟨by linarith, by linarith⟩,
      key _ (Real.cos_add_two_pi _) (Real.sin_add_two_pi _)⟩

/-- The height of a point of the sphere is in `[-1, 1]`. -/
theorem height_mem (p : S2) : (p : E3) 2 ∈ Icc (-1 : ℝ) 1 := by
  have := sum_sq_sphere p
  constructor <;> nlinarith [sq_nonneg ((p : E3) 0), sq_nonneg ((p : E3) 1)]

/-- The band of all the heights is the sphere. -/
theorem band_neg_one_one : band (-1) 1 = univ := by
  exact eq_univ_of_forall height_mem

/-- `γ` is continuous in the two variables. -/
theorem continuous_gamma : Continuous fun x : ℝ × ℝ ↦ gamma x.1 x.2 := by
  unfold gamma
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    fun_prop

/-- The distance from a point to `γ_h(θ)` is continuous in `θ`. -/
theorem continuous_norm_sub_gamma (p : E3) (h : ℝ) : Continuous fun θ ↦ ‖p - gamma h θ‖ :=
  (continuous_const.sub (continuous_gamma.comp (Continuous.prodMk_right h))).norm

private theorem gamma_cos {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) :
    gamma (Real.cos θ) φ = (sphPt φ θ : E3) := by
  have h : √(1 - Real.cos θ ^ 2) = Real.sin θ :=
    (Real.sin_eq_sqrt_one_sub_cos_sq hθ.1.le hθ.2.le).symm
  simp only [gamma, sphPt, h]

/-- The substitution `t = cos θ`. -/
private theorem lintegral_gamma_height {f : E3 → ℝ≥0∞} (φ : ℝ) :
    ∫⁻ t in Ioc (-1 : ℝ) 1, f (gamma t φ) =
      ∫⁻ θ in Ioo 0 Real.pi, f (sphPt φ θ) * ENNReal.ofReal (Real.sin θ) := by
  have himg : Real.cos '' Ioo 0 Real.pi = Ioo (-1) 1 := by
    apply Subset.antisymm
    · rintro _ ⟨θ, hθ, rfl⟩
      have hs := Real.sin_pos_of_mem_Ioo hθ
      have h1 := Real.sin_sq_add_cos_sq θ
      exact ⟨by nlinarith, by nlinarith⟩
    · intro t ht
      exact ⟨Real.arccos t, ⟨Real.arccos_pos.2 ht.2, Real.arccos_lt_pi.2 ht.1⟩,
        Real.cos_arccos ht.1.le ht.2.le⟩
  rw [← setLIntegral_congr Ioo_ae_eq_Ioc, ← himg,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun θ _ ↦ (Real.hasDerivAt_cos θ).hasDerivWithinAt)
      (Real.injOn_cos.mono Ioo_subset_Icc_self)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  simp only [abs_neg, abs_of_pos (Real.sin_pos_of_mem_Ioo hθ), gamma_cos hθ, mul_comm]

/-- The integral over a period of the longitude does not depend on its starting point. -/
private theorem lintegral_longitude {F : ℝ → ℝ≥0∞} (hF : Function.Periodic F (2 * Real.pi)) :
    ∫⁻ φ in Ioo (-Real.pi) Real.pi, F φ = ∫⁻ φ in Ioc 0 (2 * Real.pi), F φ := by
  have h := (isAddFundamentalDomain_Ioc Real.two_pi_pos (-Real.pi)).setLIntegral_eq
    (isAddFundamentalDomain_Ioc Real.two_pi_pos 0) F (fun g x ↦ by
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 g.property
      rw [AddSubgroup.vadd_def, vadd_eq_add, ← hn, add_comm]
      exact hF.zsmul n x)
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at h
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, h]

/-- **Cylindrical coordinates**, for the lower integral. -/
theorem lintegral_sigma {f : E3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q : S2, f q ∂sigma = ENNReal.ofReal (4 * Real.pi)⁻¹ *
      ∫⁻ t in Ioc (-1 : ℝ) 1, ∫⁻ θ in Ioc 0 (2 * Real.pi), f (gamma t θ) := by
  have hg : Measurable fun x : ℝ × ℝ ↦ f (gamma x.1 x.2) := hf.comp continuous_gamma.measurable
  have hper : Function.Periodic (fun φ ↦ ∫⁻ t in Ioc (-1 : ℝ) 1, f (gamma t φ))
      (2 * Real.pi) := by
    intro φ
    simp only [gamma, Real.cos_add_two_pi, Real.sin_add_two_pi]
  rw [sigma_eq, lintegral_smul_measure, smul_eq_mul,
    lintegral_toSphere_sphPt (g := fun q : S2 ↦ f q) (hf.comp measurable_subtypeVal)]
  congr 1
  simp only [← lintegral_gamma_height]
  rw [lintegral_longitude hper]
  exact lintegral_lintegral_swap (f := fun φ t ↦ f (gamma t φ))
    (hg.comp measurable_swap).aemeasurable

/-- The Lebesgue measure of the heights and longitudes. -/
private noncomputable def cyl : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc (-1 : ℝ) 1)).prod (volume.restrict (Ioc 0 (2 * Real.pi)))

/-- `σ`, seen in `ℝ³`, is the image of the measure of the heights and longitudes. -/
private theorem map_val_sigma : sigma.map (Subtype.val : S2 → E3) =
    ENNReal.ofReal (4 * Real.pi)⁻¹ • cyl.map (fun x ↦ gamma x.1 x.2) := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf measurable_subtypeVal, lintegral_sigma hf, lintegral_smul_measure,
    lintegral_map hf continuous_gamma.measurable, smul_eq_mul, cyl,
    lintegral_prod (fun x : ℝ × ℝ ↦ f (gamma x.1 x.2))
      (hf.comp continuous_gamma.measurable).aemeasurable]

/-- **Cylindrical coordinates** on a band. -/
theorem setIntegral_band {f : E3 → ℝ} (hf : Measurable f) {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) (hi : IntegrableOn (fun q : S2 ↦ f q) (band a b) sigma) :
    ∫ q in band a b, f q ∂sigma =
      (4 * Real.pi)⁻¹ * ∫ t in a..b, ∫ θ in 0..2 * Real.pi, f (gamma t θ) := by
  have hg : Measurable fun x : ℝ × ℝ ↦ gamma x.1 x.2 := continuous_gamma.measurable
  set s : Set E3 := {x | x 2 ∈ Icc a b} with hs
  have hsm : MeasurableSet s := (PiLp.continuous_apply 2 _ 2).measurable measurableSet_Icc
  have hval : MeasurableEmbedding (Subtype.val : S2 → E3) :=
    MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet
  have hpre : (fun x : ℝ × ℝ ↦ gamma x.1 x.2) ⁻¹' s = Icc a b ×ˢ univ := by
    ext x
    simp [hs, gamma]
  have hres : cyl.restrict (Icc a b ×ˢ univ) =
      (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc 0 (2 * Real.pi))) := by
    have hae : (Icc a b ∩ Ioc (-1) 1 : Set ℝ) =ᵐ[volume] Ioc a b := by
      have h1 : Ioc a b ⊆ Icc a b ∩ Ioc (-1) 1 := fun t ht ↦
        ⟨Ioc_subset_Icc_self ht, ha.trans_lt ht.1, ht.2.trans hb⟩
      refine ae_eq_set.2 ⟨measure_mono_null (t := {a}) ?_ Real.volume_singleton,
        by rw [sdiff_eq_empty.2 h1, measure_empty]⟩
      rintro t ⟨⟨ht, -⟩, ht'⟩
      exact le_antisymm (not_lt.1 fun h ↦ ht' ⟨h, ht.2⟩) ht.1
    rw [cyl, ← Measure.restrict_prod_eq_prod_univ, Measure.restrict_restrict measurableSet_Icc,
      Measure.restrict_congr_set hae]
  have hmap : (sigma.map Subtype.val).restrict s = ENNReal.ofReal (4 * Real.pi)⁻¹ •
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc 0 (2 * Real.pi)))).map
        (fun x ↦ gamma x.1 x.2) := by
    rw [map_val_sigma, Measure.restrict_smul, Measure.restrict_map hg hsm, hpre, hres]
  have hint : Integrable (fun x : ℝ × ℝ ↦ f (gamma x.1 x.2))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc 0 (2 * Real.pi)))) := by
    have h1 : IntegrableOn f s (sigma.map Subtype.val) :=
      (hval.integrableOn_map_iff).2 hi
    rw [IntegrableOn, hmap, integrable_smul_measure
      (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top] at h1
    exact (integrable_map_measure hf.aestronglyMeasurable hg.aemeasurable).1 h1
  have h2 : ∫ q in band a b, f q ∂sigma = ∫ x in s, f x ∂(sigma.map Subtype.val) :=
    (hval.setIntegral_map f s).symm
  rw [h2, hmap, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    integral_map hg.aemeasurable hf.aestronglyMeasurable, integral_prod _ hint,
    intervalIntegral.integral_of_le hab, smul_eq_mul]
  simp only [intervalIntegral.integral_of_le Real.two_pi_pos.le]

/-- The measure of a band is half of its height. -/
theorem sigma_real_band {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    sigma.real (band a b) = (b - a) / 2 := by
  have h := setIntegral_band (f := fun _ ↦ 1) measurable_const ha hab hb
    (integrable_const (1 : ℝ)).integrableOn
  simp only [setIntegral_const, smul_eq_mul, mul_one, intervalIntegral.integral_const,
    sub_zero] at h
  rw [h]
  field_simp
  ring

/-- The set of the points of a given height is a null set. -/
theorem sigma_height_eq (a : ℝ) : sigma {q : S2 | (q : E3) 2 = a} = 0 := by
  by_cases ha : a ∈ Icc (-1 : ℝ) 1
  · have h := sigma_real_band ha.1 le_rfl ha.2
    rw [sub_self, zero_div, measureReal_eq_zero_iff] at h
    simpa [band] using h
  · have : {q : S2 | (q : E3) 2 = a} = ∅ :=
      eq_empty_of_forall_notMem fun q (hq : (q : E3) 2 = a) ↦ ha (hq ▸ height_mem q)
    rw [this, measure_empty]

/-- The height is uniformly distributed in `[-1, 1]`. -/
private theorem map_height_sigma : sigma.map (fun q : S2 ↦ (q : E3) 2) =
    ENNReal.ofReal 2⁻¹ • (volume.restrict (Icc (-1 : ℝ) 1)) := by
  have hc : Measurable fun x : E3 ↦ x 2 := (PiLp.continuous_apply 2 _ 2).measurable
  refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
  have hg' : Measurable fun x : E3 ↦ g (x 2) := hg.comp hc
  rw [lintegral_map hg (by fun_prop : Measurable fun q : S2 ↦ (q : E3) 2),
    lintegral_sigma (f := fun x ↦ g (x 2)) hg', lintegral_smul_measure, smul_eq_mul,
    ← setLIntegral_congr Ioc_ae_eq_Icc]
  have h : ∀ t : ℝ, ∫⁻ θ in Ioc 0 (2 * Real.pi), g (gamma t θ 2) =
      g t * ENNReal.ofReal (2 * Real.pi) := by
    intro t
    simp only [gamma_apply_two, setLIntegral_const, Real.volume_Ioc, sub_zero]
  simp only [h]
  rw [lintegral_mul_const _ hg, mul_comm (∫⁻ t in Ioc (-1 : ℝ) 1, g t), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp
  ring

/-- For every `p ∈ 𝕊²` the function `q ↦ ⟨p, q⟩` is uniformly distributed in `[-1, 1]`. -/
theorem map_inner_sigma (p : S2) :
    sigma.map (fun q : S2 ↦ inner ℝ (p : E3) (q : E3)) =
      ENNReal.ofReal 2⁻¹ • (volume.restrict (Icc (-1 : ℝ) 1)) := by
  set e : E3 := EuclideanSpace.single 2 1 with he
  set T := (ℝ ∙ ((p : E3) - e))ᗮ.reflection
  have hTp : T p = e := Submodule.reflection_sub (by simp [he])
  have hmem : ∀ x : S2, T x ∈ sphere (0 : E3) 1 := by simp
  set F : S2 → S2 := fun x ↦ ⟨T x, hmem x⟩
  have hF : MeasurePreserving F sigma sigma :=
    (measurePreserving_sphereMap T F fun _ ↦ rfl).smul_measure _
  have hcomp : (fun q : S2 ↦ inner ℝ (p : E3) (q : E3)) = (fun q : S2 ↦ (q : E3) 2) ∘ F := by
    funext q
    change _ = T q 2
    rw [← T.inner_map_map, hTp, he, EuclideanSpace.inner_single_left, map_one, one_mul]
  rw [hcomp, ← Measure.map_map (by fun_prop) hF.measurable, hF.map_eq, map_height_sigma]

/-- `∫ g(⟨p, q⟩) dσ(q) = ½ ∫_{-1}^{1} g(t) dt`. -/
theorem integral_inner_sigma (p : S2) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ q : S2, g (inner ℝ (p : E3) (q : E3)) ∂sigma = 2⁻¹ * ∫ t in (-1 : ℝ)..1, g t := by
  have hm : Measurable fun q : S2 ↦ inner ℝ (p : E3) (q : E3) := by fun_prop
  rw [← integral_map (φ := fun q : S2 ↦ inner ℝ (p : E3) (q : E3)) hm.aemeasurable
      hg.aestronglyMeasurable, map_inner_sigma, integral_smul_measure,
    ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by norm_num)]

/-- `|p - q|² = 2 - 2⟨p, q⟩` on the sphere. -/
theorem norm_sub_sq_sphere (p q : S2) :
    ‖(p : E3) - q‖ ^ 2 = 2 - 2 * inner ℝ (p : E3) (q : E3) := by
  rw [norm_sub_sq_real, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]
  ring

private theorem log_norm_sub_eq (p q : S2) :
    Real.log ‖(p : E3) - q‖ = 2⁻¹ * Real.log (2 - 2 * inner ℝ (p : E3) (q : E3)) := by
  rw [← norm_sub_sq_sphere, Real.log_pow]
  ring

/-- The logarithmic kernel is integrable on the sphere. -/
theorem integrable_log_norm_sub (p : S2) :
    Integrable (fun q : S2 ↦ Real.log ‖(p : E3) - q‖) sigma := by
  have hm : Measurable fun q : S2 ↦ inner ℝ (p : E3) (q : E3) := by fun_prop
  have hg : Measurable fun t : ℝ ↦ 2⁻¹ * Real.log (2 - 2 * t) := by fun_prop
  have hi : IntervalIntegrable (fun t : ℝ ↦ 2⁻¹ * Real.log (2 - 2 * t)) volume (-1) 1 := by
    have h := (intervalIntegral.intervalIntegrable_log' (a := 4) (b := 0)).comp_sub_left 2
    have h' := h.comp_mul_left (c := 2)
    norm_num at h'
    exact h'.const_mul _
  have h : Integrable (fun t : ℝ ↦ 2⁻¹ * Real.log (2 - 2 * t))
      (sigma.map fun q : S2 ↦ inner ℝ (p : E3) (q : E3)) := by
    rw [map_inner_sigma]
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).1 hi).smul_measure
      ENNReal.ofReal_ne_top
  simp only [log_norm_sub_eq p]
  exact (integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable).1 h

/-- The potential of `σ` is constant on the sphere. -/
theorem integral_log_norm_sub (p : S2) : ∫ q : S2, Real.log ‖(p : E3) - q‖ ∂sigma = -kappa := by
  have hg : Measurable fun t : ℝ ↦ 2⁻¹ * Real.log (2 - 2 * t) := by fun_prop
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
  simp only [log_norm_sub_eq p]
  rw [integral_inner_sigma p hg, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_mul (fun s ↦ Real.log s) two_ne_zero, integral_log, kappa]
  norm_num [h4]
  ring

/-- (9) `κ = ∬ log |x - y|⁻¹ dσ(x) dσ(y) = 1/2 - log 2 < 0`. -/
theorem integral_integral_log :
    ∫ p : S2, ∫ q : S2, Real.log ‖(p : E3) - q‖⁻¹ ∂sigma ∂sigma = kappa ∧ kappa < 0 := by
  have h : ∀ p : S2, ∫ q : S2, Real.log ‖(p : E3) - q‖⁻¹ ∂sigma = kappa := by
    intro p
    simp only [Real.log_inv, integral_neg, integral_log_norm_sub, neg_neg]
  refine ⟨by rw [integral_congr_ae (ae_of_all _ h), integral_const, probReal_univ, one_smul], ?_⟩
  have := Real.log_two_gt_d9
  rw [kappa]
  linarith

/-- The integral that gives (29). -/
private theorem integral_rpow_neg_three {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2) :
    ∫ t in (-1 : ℝ)..(1 - δ ^ 2 / 2), 1 / √(2 - 2 * t) ^ 3 = 1 / δ - 1 / 2 := by
  have hab : (-1 : ℝ) ≤ 1 - δ ^ 2 / 2 := by nlinarith
  have hpos : ∀ t ∈ uIcc (-1 : ℝ) (1 - δ ^ 2 / 2), 0 < 2 - 2 * t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    nlinarith [ht.2]
  have hd : ∀ t ∈ uIcc (-1 : ℝ) (1 - δ ^ 2 / 2),
      HasDerivAt (fun t ↦ (√(2 - 2 * t))⁻¹) (1 / √(2 - 2 * t) ^ 3) t := by
    intro t ht
    have h0 := hpos t ht
    have hs : √(2 - 2 * t) ≠ 0 := (Real.sqrt_pos.2 h0).ne'
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 - 2 * t) (-2) t := by
      simpa using ((hasDerivAt_id t).const_mul 2).const_sub 2
    refine ((h1.sqrt h0.ne').inv hs).congr_deriv ?_
    field_simp
  have hc : ContinuousOn (fun t : ℝ ↦ 1 / √(2 - 2 * t) ^ 3)
      (uIcc (-1 : ℝ) (1 - δ ^ 2 / 2)) := by
    refine continuousOn_const.div (by fun_prop) fun t ht ↦ ?_
    exact pow_ne_zero _ (Real.sqrt_pos.2 (hpos t ht)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  have e1 : √(2 - 2 * (1 - δ ^ 2 / 2)) = δ := by
    rw [show 2 - 2 * (1 - δ ^ 2 / 2) = δ ^ 2 by ring, Real.sqrt_sq hδ.le]
  have e2 : √(2 - 2 * (-1)) = 2 := by
    rw [show (2 : ℝ) - 2 * (-1) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [e1, e2, one_div, one_div]

/-- (29) `∫_{|p - q| ≥ δ/√N} |p - q|⁻³ dσ(q) ≤ √N / δ`. -/
theorem setIntegral_norm_sub_rpow_neg_three_le (p : S2) {δ : ℝ} (hδ : 0 < δ) :
    ∫ q : S2 in {q : S2 | δ ≤ ‖(p : E3) - q‖}, 1 / ‖(p : E3) - q‖ ^ 3 ∂sigma ≤ 1 / δ := by
  by_cases hδ2 : δ ≤ 2
  swap
  · have : {q : S2 | δ ≤ ‖(p : E3) - q‖} = ∅ := by
      refine eq_empty_of_forall_notMem fun q (hq : δ ≤ ‖(p : E3) - q‖) ↦ hδ2 (hq.trans ?_)
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]
      norm_num
    rw [this, Measure.restrict_empty, integral_zero_measure]
    positivity
  set a : ℝ := 1 - δ ^ 2 / 2 with ha
  have ha1 : -1 ≤ a := by nlinarith
  have ha2 : a ≤ 1 := by nlinarith
  set g : ℝ → ℝ := (Iic a).indicator fun t ↦ 1 / √(2 - 2 * t) ^ 3 with hg
  have hgm : Measurable g := (by fun_prop : Measurable fun t : ℝ ↦
    1 / √(2 - 2 * t) ^ 3).indicator measurableSet_Iic
  have hnorm : ∀ q : S2, ‖(p : E3) - q‖ = √(2 - 2 * inner ℝ (p : E3) (q : E3)) := by
    intro q
    rw [← norm_sub_sq_sphere, Real.sqrt_sq (norm_nonneg _)]
  have hset : ∀ q : S2, δ ≤ ‖(p : E3) - q‖ ↔ inner ℝ (p : E3) (q : E3) ≤ a := by
    intro q
    rw [← sq_le_sq₀ hδ.le (norm_nonneg _), norm_sub_sq_sphere, ha]
    constructor <;> intro h <;> linarith
  have hm : MeasurableSet {q : S2 | δ ≤ ‖(p : E3) - q‖} :=
    measurableSet_le measurable_const (by fun_prop)
  have h1 : ∫ q : S2 in {q : S2 | δ ≤ ‖(p : E3) - q‖}, 1 / ‖(p : E3) - q‖ ^ 3 ∂sigma =
      ∫ q : S2, g (inner ℝ (p : E3) (q : E3)) ∂sigma := by
    rw [← integral_indicator hm]
    congr 1
    funext q
    by_cases h : δ ≤ ‖(p : E3) - q‖
    · rw [indicator_of_mem (by exact h), hg, indicator_of_mem (by exact (hset q).1 h), hnorm]
    · rw [indicator_of_notMem (by exact h), hg,
        indicator_of_notMem (by exact mt (hset q).2 h)]
  have h2 : ∫ t in (-1 : ℝ)..1, g t = 1 / δ - 1 / 2 := by
    rw [← integral_rpow_neg_three hδ hδ2, ← ha, intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le ha1, hg, setIntegral_indicator measurableSet_Iic,
      Ioc_inter_Iic, min_eq_right ha2]
  rw [h1, integral_inner_sigma p hgm, h2]
  have : 0 < 1 / δ := by positivity
  linarith

end OptimalCondition
