/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalCondition.SolutionMap
public import OptimalCondition.Sphere

/-!
# The Weyl norm and the condition number of polynomials in one variable (Sections 1.1 and 1.3)

The formulas (4), (5), (6) and (7) of the paper, and the Weyl norm as an integral over the sphere.
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal Polynomial

namespace OptimalCondition

/-! ### Homogeneous polynomials -/

private lemma homEval_smul {N : ℕ} (a : Fin (N + 1) → ℂ) (c : ℂ) (x : C2) :
    homEval a (c • x) = c ^ N * homEval a x := by
  simp only [homEval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : c ^ N = c ^ (i : ℕ) * c ^ (N - i) := by
    rw [← pow_add]
    congr 1
    omega
  simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, h]
  ring

private lemma differentiable_homEval {N : ℕ} (a : Fin (N + 1) → ℂ) :
    Differentiable ℂ (homEval a) := by
  unfold homEval
  fun_prop

private lemma hasDerivAt_homEval_line {N : ℕ} (a : Fin (N + 1) → ℂ) (ζ v : C2) :
    HasDerivAt (fun s : ℂ ↦ homEval a (ζ + s • v)) (fderiv ℂ (homEval a) ζ v) 0 := by
  have h2 : HasDerivAt (fun s : ℂ ↦ ζ + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add ζ
  exact HasFDerivAt.comp_hasDerivAt (l := homEval a) (f := fun s : ℂ ↦ ζ + s • v) (0 : ℂ)
    (by simpa using (differentiable_homEval a ζ).hasFDerivAt) h2

/-- The derivative of a homogeneous polynomial is homogeneous. -/
private lemma fderiv_homEval_smul {N : ℕ} (hN : 1 ≤ N) (a : Fin (N + 1) → ℂ) {c : ℂ} (hc : c ≠ 0)
    (ζ v : C2) :
    fderiv ℂ (homEval a) (c • ζ) v = c ^ (N - 1) * fderiv ℂ (homEval a) ζ v := by
  have h1 := hasDerivAt_homEval_line a (c • ζ) (c • v)
  have h2 := (hasDerivAt_homEval_line a ζ v).const_mul (c ^ N)
  have he : (fun s : ℂ ↦ homEval a (c • ζ + s • c • v)) =
      fun s ↦ c ^ N * homEval a (ζ + s • v) := by
    funext s
    rw [smul_comm s, ← smul_add, homEval_smul]
  have h := (he ▸ h1).unique h2
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [map_smul, smul_eq_mul, pow_succ'] at h
  rw [Nat.add_sub_cancel]
  exact mul_left_cancel₀ hc (by rw [h, mul_assoc])

/-- The condition number only depends on the point of the projective line. -/
private lemma condNormAt_smul {N : ℕ} (hN : 1 ≤ N) (a : Fin (N + 1) → ℂ) {c : ℂ} (hc : c ≠ 0)
    {ζ : C2} (hζ : ζ ≠ 0) : condNormAt a (c • ζ) = condNormAt a ζ := by
  have hperp : (!₂[starRingEnd ℂ ((c • ζ) 1), -starRingEnd ℂ ((c • ζ) 0)] : C2) =
      starRingEnd ℂ c • !₂[starRingEnd ℂ (ζ 1), -starRingEnd ℂ (ζ 0)] := by
    ext i
    fin_cases i <;> simp
  have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hD : ‖(fderiv ℂ (homEval a) (c • ζ)).comp (Submodule.span ℂ {c • ζ})ᗮ.subtypeL‖ =
      ‖c‖ ^ (N - 1) *
        ‖(fderiv ℂ (homEval a) ζ).comp (Submodule.span ℂ {ζ})ᗮ.subtypeL‖ := by
    rw [norm_comp_subtypeL_orthogonal _ (smul_ne_zero hc hζ),
      norm_comp_subtypeL_orthogonal _ hζ, hperp, map_smul, fderiv_homEval_smul hN a hc,
      norm_smul, norm_smul, norm_mul, norm_pow, RCLike.norm_conj]
    field_simp
  have h0 : ENNReal.ofReal (‖c‖ ^ (N - 1)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (pow_pos hc' _)).ne'
  unfold condNormAt condNumber
  rw [hD, norm_smul, mul_pow, mul_left_comm, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (p := ‖c‖ ^ (N - 1)) (by positivity),
    ENNReal.mul_div_mul_left _ _ h0 ENNReal.ofReal_ne_top]

private lemma homEval_coeffs (P : ℂ[X]) (w : ℂ) : homEval (coeffs P) !₂[w, 1] = P.eval w := by
  rw [Polynomial.eval_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range fun i ↦ P.coeff i * w ^ i]
  simp [homEval, coeffs]

private lemma weylNorm_coeffs (P : ℂ[X]) :
    weylNorm (coeffs P) = √(∑ i ∈ Finset.range (P.natDegree + 1),
      ((P.natDegree.choose i : ℝ))⁻¹ * ‖P.coeff i‖ ^ 2) := by
  rw [weylNorm, ← Fin.sum_univ_eq_sum_range
    fun i ↦ ((P.natDegree.choose i : ℝ))⁻¹ * ‖P.coeff i‖ ^ 2]
  rfl

private lemma weylNorm_coeffs_pos {P : ℂ[X]} (hP : P ≠ 0) : 0 < weylNorm (coeffs P) := by
  rw [weylNorm_coeffs, Real.sqrt_pos]
  refine Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨P.natDegree, by simp, ?_⟩
  simpa using pow_pos (norm_pos_iff.2 (Polynomial.leadingCoeff_ne_zero.2 hP)) 2

private lemma muNormAt_of_natDegree_eq_zero {P : ℂ[X]} (h : P.natDegree = 0) (ζ : C2) :
    condNormAt (coeffs P) ζ = 0 := by
  simp [condNormAt, h]

/-! ### The formulas of the paper -/

/-- (4) `μ_norm(P, z) = √N ‖P‖ (1 + |z|²)^{N/2-1} / |P'(z)|`, for a zero `z` of `P`. -/
theorem muNormAt_eq {P : ℂ[X]} {z : ℂ} (hz : P.eval z = 0) :
    muNormAt P z =
      ENNReal.ofReal (√P.natDegree * weylNorm (coeffs P) *
        (1 + ‖z‖ ^ 2) ^ ((P.natDegree : ℝ) / 2 - 1)) /
        ENNReal.ofReal ‖P.derivative.eval z‖ := by
  rcases Nat.eq_zero_or_pos P.natDegree with h0 | hN
  · rw [muNormAt, muNormAt_of_natDegree_eq_zero h0]
    simp [h0]
  set ζ : C2 := !₂[z, 1] with hζdef
  set D := fderiv ℂ (homEval (coeffs P)) ζ with hDdef
  set t : ℝ := 1 + ‖z‖ ^ 2
  have ht : 0 < t := by positivity
  have hζ : ζ ≠ 0 := fun h ↦ by simpa [ζ] using congrArg (fun x : C2 ↦ x 1) h
  have hnζ : ‖ζ‖ = √t := by
    simp [ζ, t, EuclideanSpace.norm_eq, Fin.sum_univ_two, add_comm]
  -- Euler's identity at the zero
  have heuler : D ζ = 0 := by
    have h1 := hasDerivAt_homEval_line (coeffs P) ζ ζ
    have h2 : (fun s : ℂ ↦ homEval (coeffs P) (ζ + s • ζ)) = fun _ ↦ 0 := by
      funext s
      rw [show ζ + s • ζ = (1 + s) • ζ by rw [add_smul, one_smul], homEval_smul, hζdef,
        homEval_coeffs, hz, mul_zero]
    exact (h2 ▸ h1).unique (hasDerivAt_const _ _)
  have hx : D !₂[1, 0] = P.derivative.eval z := by
    have h1 := hasDerivAt_homEval_line (coeffs P) ζ !₂[1, 0]
    have h2 : (fun s : ℂ ↦ homEval (coeffs P) (ζ + s • !₂[1, 0])) = fun s ↦ P.eval (z + s) := by
      funext s
      rw [← homEval_coeffs]
      congr 1
      ext i
      fin_cases i <;> simp [ζ]
    have h3 : HasDerivAt (fun s : ℂ ↦ P.eval (z + s)) (P.derivative.eval z) 0 :=
      HasDerivAt.comp_const_add (f := fun x ↦ P.eval x) z 0 (by simpa using P.hasDerivAt z)
    exact (h2 ▸ h1).unique h3
  have hperp : (!₂[starRingEnd ℂ (ζ 1), -starRingEnd ℂ (ζ 0)] : C2) =
      (t : ℂ) • !₂[1, 0] - starRingEnd ℂ z • ζ := by
    ext i
    fin_cases i
    · simp [ζ, t, Complex.conj_mul']
    · simp [ζ]
  have hnorm : ‖D.comp (Submodule.span ℂ {ζ})ᗮ.subtypeL‖ = ‖P.derivative.eval z‖ * √t := by
    rw [norm_comp_subtypeL_orthogonal _ hζ, hperp, map_sub, map_smul, map_smul, heuler, hx,
      smul_zero, sub_zero, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le, hnζ,
      div_eq_iff (Real.sqrt_pos.2 ht).ne', mul_assoc, Real.mul_self_sqrt ht.le, mul_comm]
  have hpow : √t ^ (P.natDegree - 1) = t ^ ((P.natDegree : ℝ) / 2 - 1) * √t := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ht.le, ← Real.rpow_add ht, Nat.cast_sub hN]
    congr 1
    push_cast
    ring
  have h0 : ENNReal.ofReal √t ≠ 0 := by simpa using ht
  unfold muNormAt condNormAt condNumber
  rw [← hζdef, ← hDdef, hnorm, hnζ, hpow, ← mul_assoc (weylNorm _),
    ENNReal.ofReal_mul (q := √t)
      (mul_nonneg (show 0 ≤ weylNorm (coeffs P) from Real.sqrt_nonneg _) (by positivity)),
    ENNReal.ofReal_mul (q := √t) (norm_nonneg _),
    ENNReal.mul_div_mul_right _ _ h0 ENNReal.ofReal_ne_top, ← mul_div_assoc,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_assoc √_]

/-- `μ_norm(P)` is the maximum of `μ_norm(P, z)` over the zeros of `P`. -/
theorem muNorm_eq_iSup (P : ℂ[X]) :
    muNorm P = ⨆ z ∈ P.roots.toFinset, muNormAt P z := by
  rcases Nat.eq_zero_or_pos P.natDegree with h0 | hN
  · simp [muNorm, condNorm, muNormAt, muNormAt_of_natDegree_eq_zero h0]
  have hP : P ≠ 0 := by
    rintro rfl
    simp at hN
  have hζ (z : ℂ) : (!₂[z, 1] : C2) ≠ 0 :=
    fun h ↦ by simpa using congrArg (fun x : C2 ↦ x 1) h
  refine le_antisymm (iSup_le fun ζ ↦ iSup₂_le fun hζ0 hz ↦ ?_) (iSup₂_le fun z hz ↦ ?_)
  · have h1 : ζ 1 ≠ 0 := by
      intro h1
      have h0 : ζ 0 ≠ 0 := fun h0 ↦ hζ0 <| by
        ext i
        fin_cases i <;> simp [h0, h1]
      have : homEval (coeffs P) ζ = P.leadingCoeff * ζ 0 ^ P.natDegree := by
        rw [homEval, Finset.sum_eq_single (Fin.last P.natDegree)]
        · simp [coeffs]
        · intro i _ hi
          have : P.natDegree - (i : ℕ) ≠ 0 := by
            have := Fin.val_lt_last hi
            omega
          simp [h1, zero_pow this]
        · simp
      rw [this] at hz
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hP) (pow_ne_zero _ h0) hz
    have he : ζ = ζ 1 • !₂[ζ 0 / ζ 1, 1] := by
      ext i
      fin_cases i
      · simp [mul_div_cancel₀ _ h1]
      · simp
    have hroot : P.eval (ζ 0 / ζ 1) = 0 := by
      rw [he, homEval_smul, homEval_coeffs] at hz
      exact (mul_eq_zero.1 hz).resolve_left (pow_ne_zero _ h1)
    refine le_iSup₂_of_le (ζ 0 / ζ 1) (by simp [hP, hroot]) (le_of_eq ?_)
    conv_lhs => rw [he]
    exact condNormAt_smul hN _ h1 (hζ _)
  · rw [Multiset.mem_toFinset, Polynomial.mem_roots hP] at hz
    exact le_iSup_of_le !₂[z, 1] (le_iSup₂_of_le (hζ z) (by rw [homEval_coeffs]; exact hz) le_rfl)

/-- `μ_norm(P, z) = ∞` if and only if `z` is a multiple zero. -/
theorem muNormAt_eq_top_iff {P : ℂ[X]} (hP : P ≠ 0) {z : ℂ} (hz : P.eval z = 0) :
    muNormAt P z = ∞ ↔ P.derivative.eval z = 0 := by
  have hN : 0 < P.natDegree := by
    refine Nat.pos_of_ne_zero fun h ↦ hP ?_
    rw [Polynomial.eq_C_of_natDegree_eq_zero h] at hz ⊢
    simp_all
  have hpos : 0 < √P.natDegree * weylNorm (coeffs P) *
      (1 + ‖z‖ ^ 2) ^ ((P.natDegree : ℝ) / 2 - 1) := by
    have := weylNorm_coeffs_pos hP
    have : (0 : ℝ) < P.natDegree := by exact_mod_cast hN
    positivity
  rw [muNormAt_eq hz, ENNReal.div_eq_top_iff]
  simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le.2 hpos, not_false_eq_true, true_and,
    norm_le_zero_iff, ENNReal.ofReal_ne_top, false_and, or_false]

/-- (5) The condition number of `z^N - 1` is the same at all the zeros. -/
theorem muNormAt_X_pow_sub_one {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : z ^ N = 1) :
    muNormAt (Polynomial.X ^ N - 1) z =
      ENNReal.ofReal ((2 : ℝ) ^ ((N : ℝ) / 2 - 1 / 2) / √N) := by
  have hdeg : (Polynomial.X ^ N - 1 : ℂ[X]).natDegree = N := by
    rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
  have hroot : (Polynomial.X ^ N - 1 : ℂ[X]).eval z = 0 := by simp [hz]
  have hnz : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz (by omega)
  have hW : weylNorm (coeffs (Polynomial.X ^ N - 1 : ℂ[X])) = √2 := by
    rw [weylNorm_coeffs, hdeg, Finset.sum_range_succ,
      Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (by omega))]
    · have h0 : N ≠ 0 := by omega
      simp [Polynomial.coeff_one, h0, h0.symm]
      norm_num
    · intro i hi h0
      have : i ≠ N := (Finset.mem_range.1 hi).ne
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, this, h0]
  have hder : ‖(Polynomial.X ^ N - 1 : ℂ[X]).derivative.eval z‖ = N := by
    simp [Polynomial.derivative_X_pow, hnz]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [muNormAt_eq hroot, hW, hdeg, hder, hnz, ← ENNReal.ofReal_div_of_pos hN']
  congr 1
  have h2 : (2 : ℝ) ^ ((N : ℝ) / 2 - 1 / 2) = √2 * 2 ^ ((N : ℝ) / 2 - 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add two_pos]
    congr 1
    ring
  rw [h2, one_pow, one_add_one_eq_two, div_eq_div_iff hN'.ne' (Real.sqrt_pos.2 hN').ne']
  linear_combination (√2 * (2 : ℝ) ^ ((N : ℝ) / 2 - 1)) * Real.mul_self_sqrt hN'.le

/-- (5) The condition number of `z^N - 1`. -/
theorem muNorm_X_pow_sub_one {N : ℕ} (hN : 1 ≤ N) :
    muNorm (Polynomial.X ^ N - 1) =
      ENNReal.ofReal ((2 : ℝ) ^ ((N : ℝ) / 2 - 1 / 2) / √N) := by
  have hP : (Polynomial.X ^ N - 1 : ℂ[X]) ≠ 0 := by
    rw [← Polynomial.C_1]
    exact Polynomial.X_pow_sub_C_ne_zero hN 1
  have hmem (z : ℂ) : z ∈ (Polynomial.X ^ N - 1 : ℂ[X]).roots.toFinset ↔ z ^ N = 1 := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
    simp [sub_eq_zero]
  rw [muNorm_eq_iSup]
  refine le_antisymm (iSup₂_le fun z hz ↦ ?_) (le_iSup₂_of_le 1 ((hmem 1).2 (one_pow N)) ?_)
  · rw [muNormAt_X_pow_sub_one hN ((hmem z).1 hz)]
  · rw [muNormAt_X_pow_sub_one hN (one_pow N)]

/-- The integrand of the Weyl norm over the sphere. -/
private noncomputable def sphereIntegrand {N : ℕ} (a : Fin (N + 1) → ℂ) (q : E3) : ℝ :=
  ‖homEval a !₂[((q 0 : ℂ) + q 1 * Complex.I) / (√(2 * (1 - q 2)) : ℝ),
    ((√((1 - q 2) / 2) : ℝ) : ℂ)]‖ ^ 2

/-- The integral of `sphereIntegrand` over the parallel of height `t`. -/
private noncomputable def meanSq {N : ℕ} (a : Fin (N + 1) → ℂ) (t : ℝ) : ℝ :=
  2 * Real.pi *
    ∑ i : Fin (N + 1), ‖a i‖ ^ 2 * (((1 + t) / 2) ^ (i : ℕ) * ((1 - t) / 2) ^ (N - i))

private lemma continuous_meanSq {N : ℕ} (a : Fin (N + 1) → ℂ) : Continuous (meanSq a) := by
  unfold meanSq
  fun_prop

private lemma meanSq_nonneg {N : ℕ} (a : Fin (N + 1) → ℂ) {t : ℝ} (ht : t ∈ Ioc (-1 : ℝ) 1) :
    0 ≤ meanSq a t := by
  have h1 : 0 ≤ (1 + t) / 2 := by linarith [ht.1]
  have h2 : 0 ≤ (1 - t) / 2 := by linarith [ht.2]
  unfold meanSq
  positivity

private lemma lintegral_sphereIntegrand_gamma {N : ℕ} (a : Fin (N + 1) → ℂ) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) :
    ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal (sphereIntegrand a (gamma t θ)) =
      ENNReal.ofReal (meanSq a t) := by
  have htl : t < 1 := ht.2
  have h1 : 0 ≤ (1 + t) / 2 := by linarith [ht.1]
  have h2 : 0 ≤ (1 - t) / 2 := by linarith
  have h3 : √(1 - t ^ 2) / √(2 * (1 - t)) = √((1 + t) / 2) := by
    rw [← Real.sqrt_div' _ (by linarith)]
    congr 1
    have : 1 - t ≠ 0 := by linarith
    field_simp
    ring
  set c : Fin (N + 1) → ℂ := fun i ↦
    a i * (√((1 + t) / 2) : ℂ) ^ (i : ℕ) * (√((1 - t) / 2) : ℂ) ^ (N - i) with hc
  have hpt (θ : ℝ) : sphereIntegrand a (gamma t θ) =
      ‖∑ i : Fin (N + 1), c i * Complex.exp (θ * Complex.I) ^ (i : ℕ)‖ ^ 2 := by
    have hz : (((gamma t θ) 0 : ℂ) + (gamma t θ) 1 * Complex.I) /
        (√(2 * (1 - (gamma t θ) 2)) : ℝ) =
          (√((1 + t) / 2) : ℂ) * Complex.exp (θ * Complex.I) := by
      simp only [gamma, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [← h3, Complex.exp_mul_I]
      push_cast
      ring
    have h2' : (gamma t θ) 2 = t := by simp [gamma]
    simp only [sphereIntegrand]
    rw [hz, h2']
    simp only [homEval, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hc, mul_pow]; ring
  have hcont : Continuous fun θ : ℝ ↦
      ‖∑ i : Fin (N + 1), c i * Complex.exp (θ * Complex.I) ^ (i : ℕ)‖ ^ 2 := by fun_prop
  simp only [hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal
      (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (.of_forall fun _ ↦ by positivity),
    ← intervalIntegral.integral_of_le (by positivity)]
  have h := integral_norm_sq_sum_exp c 0
  rw [zero_add] at h
  rw [h]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [hc, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, ← pow_mul, mul_comm _ 2]
  rw [pow_mul, pow_mul, Real.sq_sqrt h1, Real.sq_sqrt h2]
  ring

private lemma integral_meanSq {N : ℕ} (a : Fin (N + 1) → ℂ) :
    ∫ t in (-1 : ℝ)..1, meanSq a t = 4 * Real.pi / (N + 1) * weylNorm a ^ 2 := by
  have hW : weylNorm a ^ 2 = ∑ i : Fin (N + 1), ((N.choose i : ℝ))⁻¹ * ‖a i‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hbeta (i : Fin (N + 1)) :
      ∫ t in (-1 : ℝ)..1, ((1 + t) / 2) ^ (i : ℕ) * ((1 - t) / 2) ^ (N - i) =
        2 * (((N : ℝ) + 1) * N.choose i)⁻¹ := by
    have h := intervalIntegral.integral_comp_mul_add
      (fun s : ℝ ↦ s ^ (i : ℕ) * (1 - s) ^ (N - i)) (a := -1) (b := 1)
      (c := 2⁻¹) (by norm_num) 2⁻¹
    norm_num only [smul_eq_mul] at h
    rw [integral_pow_mul_one_sub_pow (by omega)] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  unfold meanSq
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
    fun i _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _, hW, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, hbeta]
  have : (N.choose i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  field_simp
  ring

/-- The Weyl norm as an integral over the sphere: `‖P‖² = (N+1) ∫ |P(z)|² / (1+|z|²)^N dσ(ẑ)`. The
integrand is written in terms of the coordinates `q = (a, b, c)`: if `q = ẑ`, then
`(a + ib)/2 = z/(1+|z|²)` and `(1 - c)/2 = 1/(1+|z|²)`, so `q ↦ g((a+ib)/√(2(1-c)), √((1-c)/2))`. -/
theorem weylNorm_sq_eq_integral {N : ℕ} (a : Fin (N + 1) → ℂ) :
    weylNorm a ^ 2 = (N + 1) * ∫ q : S2,
      ‖homEval a !₂[(((q : E3) 0 : ℂ) + (q : E3) 1 * Complex.I) / (√(2 * (1 - (q : E3) 2)) : ℝ),
        ((√((1 - (q : E3) 2) / 2) : ℝ) : ℂ)]‖ ^ 2 ∂sigma := by
  set F := sphereIntegrand a
  have hFm : Measurable F := by
    unfold F sphereIntegrand homEval
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    fun_prop
  have hF0 (q : E3) : 0 ≤ F q := sq_nonneg _
  set G := meanSq a
  have hGc : Continuous G := continuous_meanSq a
  have hG0 : ∀ t ∈ Ioc (-1 : ℝ) 1, 0 ≤ G t := fun t ht ↦ meanSq_nonneg a ht
  have hang : ∀ᵐ t : ℝ, t ∈ Ioc (-1 : ℝ) 1 →
      ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal (F (gamma t θ)) = ENNReal.ofReal (G t) := by
    filter_upwards [Measure.ae_ne volume 1] with t ht1 ht
    exact lintegral_sphereIntegrand_gamma a ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
  have hGI : ∫ t in (-1 : ℝ)..1, G t = 4 * Real.pi / (N + 1) * weylNorm a ^ 2 := integral_meanSq a
  have hlin : ∫⁻ q : S2, ENNReal.ofReal (F q) ∂sigma =
      ENNReal.ofReal (weylNorm a ^ 2 / (N + 1)) := by
    rw [lintegral_sigma (f := fun q ↦ ENNReal.ofReal (F q)) hFm.ennreal_ofReal,
      setLIntegral_congr_fun_ae measurableSet_Ioc hang,
      ← ofReal_integral_eq_lintegral_ofReal (hGc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        ((ae_restrict_mem measurableSet_Ioc).mono hG0),
      ← intervalIntegral.integral_of_le (by norm_num), hGI,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  change _ = _ * ∫ q : S2, F q ∂sigma
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun q : S2 ↦ F q) (.of_forall fun q ↦ hF0 q)
      (hFm.comp measurable_subtypeVal).aestronglyMeasurable, hlin,
    ENNReal.toReal_ofReal (by positivity)]
  field_simp

/-- The chordal distance: `|ẑ - ŵ| = 2|z - w| / (√(1+|z|²) √(1+|w|²))`. -/
theorem norm_stereo_sub (z w : ℂ) :
    ‖(stereo z : E3) - stereo w‖ = 2 * ‖z - w‖ / (√(1 + ‖z‖ ^ 2) * √(1 + ‖w‖ ^ 2)) := by
  have hz : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have hw : 0 < 1 + ‖w‖ ^ 2 := by positivity
  refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hz.le, Real.sq_sqrt hw.le,
    EuclideanSpace.norm_sq_eq]
  simp only [stereo, Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hz hw ⊢
  field_simp
  ring

/-- The stereographic projection is injective. -/
theorem stereo_injective : Function.Injective stereo := by
  intro z w h
  have h1 := norm_stereo_sub z w
  rw [h, sub_self, norm_zero, eq_comm, div_eq_zero_iff] at h1
  have h2 : √(1 + ‖z‖ ^ 2) * √(1 + ‖w‖ ^ 2) ≠ 0 := by positivity
  simpa [h2, sub_eq_zero] using h1

/-- The points of the sphere different from the north pole are images of complex numbers, given by
`z = (a + ib)/(1 - c)`. -/
theorem exists_stereo_eq (p : S2) (hp : (p : E3) 2 ≠ 1) :
    stereo ((((p : E3) 0 : ℂ) + (p : E3) 1 * Complex.I) / ((1 - (p : E3) 2 : ℝ) : ℂ)) = p := by
  have hsum : (p : E3) 0 ^ 2 + (p : E3) 1 ^ 2 + (p : E3) 2 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq (p : E3)
    rw [norm_eq_of_mem_sphere p] at h
    simpa [Fin.sum_univ_three] using h.symm
  have hc : 1 - (p : E3) 2 ≠ 0 := sub_ne_zero.2 hp.symm
  set z : ℂ := (((p : E3) 0 : ℂ) + (p : E3) 1 * Complex.I) / ((1 - (p : E3) 2 : ℝ) : ℂ) with hz
  have hre : z.re = (p : E3) 0 / (1 - (p : E3) 2) := by
    rw [hz, Complex.div_ofReal_re]
    simp
  have him : z.im = (p : E3) 1 / (1 - (p : E3) 2) := by
    rw [hz, Complex.div_ofReal_im]
    simp
  have hn : 1 + ‖z‖ ^ 2 = 2 / (1 - (p : E3) 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    field_simp
    linear_combination hsum
  have hn' : ‖z‖ ^ 2 - 1 = 2 / (1 - (p : E3) 2) - 2 := by linear_combination hn
  refine Subtype.ext (PiLp.ext fun i ↦ ?_)
  fin_cases i <;> simp [stereo, hn, hn', hre, him] <;> field_simp
  ring

/-- The point of `ℂ²` in the integrand of `weylNorm_sq_eq_integral` at `q = ŵ`. -/
private lemma vec_stereo (w : ℂ) :
    (!₂[(((stereo w : E3) 0 : ℂ) + (stereo w : E3) 1 * Complex.I) /
        (√(2 * (1 - (stereo w : E3) 2)) : ℝ), ((√((1 - (stereo w : E3) 2) / 2) : ℝ) : ℂ)] : C2) =
      ((√(1 + ‖w‖ ^ 2))⁻¹ : ℂ) • !₂[w, 1] := by
  set s := √(1 + ‖w‖ ^ 2)
  have hs0 : 0 < s := by positivity
  have hs2 : s ^ 2 = 1 + ‖w‖ ^ 2 := Real.sq_sqrt (by positivity)
  have h0 : (stereo w : E3) 0 = 2 * w.re / s ^ 2 := by simp [stereo, hs2]
  have h1 : (stereo w : E3) 1 = 2 * w.im / s ^ 2 := by simp [stereo, hs2]
  have h2 : 1 - (stereo w : E3) 2 = 2 / s ^ 2 := by
    have : (stereo w : E3) 2 = (‖w‖ ^ 2 - 1) / (1 + ‖w‖ ^ 2) := by simp [stereo]
    rw [this, hs2]
    have : 1 + ‖w‖ ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have h3 : √(2 * (2 / s ^ 2)) = 2 / s := by
    rw [show 2 * (2 / s ^ 2) = (2 / s) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have h4 : √(2 / s ^ 2 / 2) = s⁻¹ := by
    rw [show 2 / s ^ 2 / 2 = (s⁻¹) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  rw [h0, h1, h2, h3, h4]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, PiLp.smul_apply, smul_eq_mul]
    conv_rhs => rw [← Complex.re_add_im w]
    push_cast
    field_simp
  · simp

/-- The Weyl norm of `∏ (X - zⱼ)`. -/
private lemma weylNorm_prod {N : ℕ} (z : Fin N → ℂ) :
    weylNorm (coeffs (∏ j, (Polynomial.X - Polynomial.C (z j)))) =
      √((N + 1) * ∫ p : S2, ∏ j, ‖(p : E3) - stereo (z j)‖ ^ 2 ∂sigma) *
        (∏ j, √(1 + ‖z j‖ ^ 2)) / 2 ^ N := by
  set P := ∏ j, (Polynomial.X - Polynomial.C (z j)) with hP
  have hdeg : P.natDegree = N := by simp [hP]
  set I := ∫ p : S2, ∏ j, ‖(p : E3) - stereo (z j)‖ ^ 2 ∂sigma with hI
  set S := ∏ j, √(1 + ‖z j‖ ^ 2) with hS
  have : 0 ≤ I := integral_nonneg fun p ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
  have h := weylNorm_sq_eq_integral (coeffs P)
  have hae : ∀ᵐ q : S2 ∂sigma,
      ‖homEval (coeffs P) !₂[(((q : E3) 0 : ℂ) + (q : E3) 1 * Complex.I) /
          (√(2 * (1 - (q : E3) 2)) : ℝ), ((√((1 - (q : E3) 2) / 2) : ℝ) : ℂ)]‖ ^ 2 =
        (S / 2 ^ N) ^ 2 * ∏ j, ‖(q : E3) - stereo (z j)‖ ^ 2 := by
    have : ∀ᵐ q : S2 ∂sigma, (q : E3) 2 ≠ 1 := by
      rw [ae_iff]
      simpa using sigma_height_eq 1
    filter_upwards [this] with q hq
    obtain ⟨w, rfl⟩ : ∃ w, stereo w = q := ⟨_, exists_stereo_eq q hq⟩
    rw [vec_stereo, homEval_smul, homEval_coeffs, hdeg, hP, Polynomial.eval_prod, norm_mul,
      norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_prod,
      hS, show (2 : ℝ) ^ N = ∏ _j : Fin N, (2 : ℝ) by simp, ← Finset.prod_div_distrib,
      show (√(1 + ‖w‖ ^ 2))⁻¹ ^ N = ∏ _j : Fin N, (√(1 + ‖w‖ ^ 2))⁻¹ by simp,
      ← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have : 0 < √(1 + ‖w‖ ^ 2) := by positivity
    have : 0 < √(1 + ‖z j‖ ^ 2) := by positivity
    rw [norm_stereo_sub, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    field_simp
  rw [integral_congr_ae hae, integral_const_mul, ← hI,
    show (P.natDegree : ℝ) = N by rw [hdeg]] at h
  have : 0 ≤ S := Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  rw [mul_div_assoc, ← Real.sqrt_sq (show 0 ≤ weylNorm (coeffs P) from Real.sqrt_nonneg _), h,
    ← Real.sqrt_sq (show 0 ≤ S / 2 ^ N by positivity), ← Real.sqrt_mul (by positivity),
    Real.sqrt_sq (show 0 ≤ S / 2 ^ N by positivity)]
  congr 1
  ring

/-- (6), Proposition 2 of Shub and Smale, for `P(z) = ∏ᵢ (z - zᵢ)`:
`μ_norm(P, zᵢ) = ½ √(N(N+1)) (∫ ∏ⱼ |p - ẑⱼ|² dσ(p))^{1/2} / ∏_{j ≠ i} |ẑᵢ - ẑⱼ|`. -/
theorem muNormAt_prod {N : ℕ} (z : Fin N → ℂ) (i : Fin N) :
    muNormAt (∏ j, (Polynomial.X - Polynomial.C (z j))) (z i) =
      ENNReal.ofReal (1 / 2 * √(N * (N + 1)) *
        √(∫ p : S2, ∏ j, ‖(p : E3) - stereo (z j)‖ ^ 2 ∂sigma)) /
        ENNReal.ofReal (∏ j with j ≠ i, ‖(stereo (z i) : E3) - stereo (z j)‖) := by
  set P := ∏ j, (Polynomial.X - Polynomial.C (z j)) with hP
  have hdeg : P.natDegree = N := by simp [hP]
  have hN : 1 ≤ N := by
    have := i.isLt
    omega
  have hroot : P.eval (z i) = 0 := by
    rw [hP, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  set s : Fin N → ℝ := fun j ↦ √(1 + ‖z j‖ ^ 2) with hs
  have hs0 (j : Fin N) : 0 < s j := by positivity
  set d : Fin N → ℝ := fun j ↦ ‖(stereo (z i) : E3) - stereo (z j)‖ with hd
  set J := Finset.univ.filter fun j ↦ j ≠ i
  have hJe : J = Finset.univ.erase i := Finset.filter_ne' _ _
  have hcard : J.card = N - 1 := by simp [hJe]
  have hder : ‖P.derivative.eval (z i)‖ = (∏ j ∈ J, d j) * (s i ^ (N - 1) * (∏ j ∈ J, s j)) /
      2 ^ (N - 1) := by
    have h : P.derivative.eval (z i) = ∏ j ∈ J, (z i - z j) := by
      have h := Lagrange.eval_nodal_derivative_eval_node_eq (v := z) (Finset.mem_univ i)
      rw [Lagrange.nodal_eq, Lagrange.nodal_eq] at h
      simpa only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, ← hJe] using h
    rw [h, norm_prod, ← hcard, ← Finset.prod_const, ← Finset.prod_const,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have h1 := hs0 i
    have h2 := hs0 j
    simp only [hd, norm_stereo_sub, hs] at h1 h2 ⊢
    field_simp
  have hpow : (1 + ‖z i‖ ^ 2) ^ ((N : ℝ) / 2 - 1) = s i ^ (N - 1) / s i := by
    have ht : 0 < 1 + ‖z i‖ ^ 2 := by positivity
    rw [eq_div_iff (hs0 i).ne']
    simp only [hs]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ht.le, ← Real.rpow_add ht, Nat.cast_sub hN]
    congr 1
    push_cast
    ring
  have hprod : ∏ j, s j = s i * ∏ j ∈ J, s j := by
    rw [hJe, Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  set I := ∫ p : S2, ∏ j, ‖(p : E3) - stereo (z j)‖ ^ 2 ∂sigma
  set c : ℝ := s i ^ (N - 1) * (∏ j ∈ J, s j) / 2 ^ (N - 1) with hc
  have hc0 : 0 < c := by
    have := hs0 i
    have : 0 < ∏ j ∈ J, s j := Finset.prod_pos fun j _ ↦ hs0 j
    positivity
  have hnum : √P.natDegree * weylNorm (coeffs P) * (1 + ‖z i‖ ^ 2) ^ ((P.natDegree : ℝ) / 2 - 1) =
      c * (1 / 2 * √(N * (N + 1)) * √I) := by
    have h2 : (2 : ℝ) ^ N = 2 * 2 ^ (N - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hN]
    have hW : weylNorm (coeffs P) = √((N + 1) * I) * (∏ j, s j) / 2 ^ N := weylNorm_prod z
    rw [hW, show (P.natDegree : ℝ) = N by rw [hdeg], hpow, hprod, h2,
      Real.sqrt_mul (Nat.cast_nonneg N),
      Real.sqrt_mul (show (0 : ℝ) ≤ N + 1 by positivity), hc]
    have := (hs0 i).ne'
    field_simp
  have hden : ‖P.derivative.eval (z i)‖ = c * ∏ j ∈ J, d j := by
    rw [hder, hc]
    ring
  rw [muNormAt_eq hroot, hnum, hden, ENNReal.ofReal_mul hc0.le, ENNReal.ofReal_mul hc0.le,
    ENNReal.mul_div_mul_left _ _ (by simpa using hc0) ENNReal.ofReal_ne_top]

/-- (7) The formula for `μ_norm(P)`. -/
theorem muNorm_prod {N : ℕ} (z : Fin N → ℂ) :
    muNorm (∏ j, (Polynomial.X - Polynomial.C (z j))) =
      ⨆ i, ENNReal.ofReal (1 / 2 * √(N * (N + 1)) *
        √(∫ p : S2, ∏ j, ‖(p : E3) - stereo (z j)‖ ^ 2 ∂sigma)) /
        ENNReal.ofReal (∏ j with j ≠ i, ‖(stereo (z i) : E3) - stereo (z j)‖) := by
  have hroots : (∏ j, (Polynomial.X - Polynomial.C (z j))).roots.toFinset =
      Finset.univ.image z := by
    have h : ∏ j, (Polynomial.X - Polynomial.C (z j)) =
        ((Finset.univ.val.map z).map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
      rw [Multiset.map_map]
      rfl
    rw [h, Polynomial.roots_multiset_prod_X_sub_C]
    rfl
  rw [muNorm_eq_iSup, hroots, Finset.iSup_finset_image]
  simp only [Finset.mem_univ, iSup_pos, muNormAt_prod]

/-- The condition number does not change if the polynomial is multiplied by a constant. -/
theorem muNorm_C_mul {P : ℂ[X]} {c : ℂ} (hc : c ≠ 0) :
    muNorm (Polynomial.C c * P) = muNorm P := by
  rw [muNorm_eq_iSup, muNorm_eq_iSup, Polynomial.roots_C_mul _ hc]
  refine iSup_congr fun z ↦ iSup_congr fun hz ↦ ?_
  rw [Multiset.mem_toFinset] at hz
  have hroot : P.eval z = 0 := (Polynomial.mem_roots'.1 hz).2
  have hdeg : (Polynomial.C c * P).natDegree = P.natDegree := Polynomial.natDegree_C_mul hc
  have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hW : weylNorm (coeffs (Polynomial.C c * P)) = ‖c‖ * weylNorm (coeffs P) := by
    rw [weylNorm_coeffs, weylNorm_coeffs, hdeg, ← Real.sqrt_sq hc'.le,
      ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.coeff_C_mul, norm_mul]
    ring
  have hroot' : (Polynomial.C c * P).eval z = 0 := by simp [hroot]
  rw [muNormAt_eq hroot, muNormAt_eq hroot', hW,
    show ((Polynomial.C c * P).natDegree : ℝ) = P.natDegree by rw [hdeg],
    Polynomial.derivative_C_mul,
    Polynomial.eval_C_mul, norm_mul, mul_left_comm (√_), mul_assoc ‖c‖,
    ENNReal.ofReal_mul hc'.le, ENNReal.ofReal_mul hc'.le,
    ENNReal.mul_div_mul_left _ _ (by simpa using hc) ENNReal.ofReal_ne_top]

end OptimalCondition
