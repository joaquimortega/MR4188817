/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalCondition.Weyl

/-!
# Lower bounds (Section 3) and the result of Shub and Smale (Theorem 1.4)

The lower bound of the minimal logarithmic energy, quoted in the paper as a part of (8), is proved
here with an elementary argument. It gives Lemma 1.1.
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal Polynomial

namespace OptimalCondition

/-- A continuous function on the sphere is integrable. -/
private lemma integrable_sphere {f : S2 → ℝ} (hf : Continuous f) : Integrable f sigma :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- `⟨x, y⟩ⁿ` as a sum of products of functions of `x` and of `y`. -/
private lemma inner_pow_eq_sum (x y : E3) (n : ℕ) :
    inner ℝ x y ^ n = ∑ s : Fin n → Fin 3, (∏ l, x (s l)) * ∏ l, y (s l) := by
  have h : inner ℝ x y = ∑ k, x k * y k := by
    simp [PiLp.inner_apply, mul_comm]
  rw [h, Fintype.sum_pow]
  simp_rw [Finset.prod_mul_distrib]

/-- The moments of the points are at least the moments of `σ`. -/
private lemma moment_le {N : ℕ} (x : Fin N → S2) (n : ℕ) :
    (N : ℝ) ^ 2 * (2⁻¹ * ∫ t in (-1 : ℝ)..1, t ^ n) ≤
      ∑ i, ∑ j, inner ℝ (x i : E3) (x j : E3) ^ n := by
  set m : ℝ := 2⁻¹ * ∫ t in (-1 : ℝ)..1, t ^ n
  set φ : (Fin n → Fin 3) → S2 → ℝ := fun s y ↦ ∏ l, (y : E3) (s l) with hφ
  have hc (s) : Continuous (φ s) := by
    refine continuous_finsetProd _ fun l _ ↦ ?_
    exact (PiLp.continuous_apply 2 _ (s l)).comp continuous_subtypeVal
  set A : (Fin n → Fin 3) → ℝ := fun s ↦ ∑ i, φ s (x i)
  set B : (Fin n → Fin 3) → ℝ := fun s ↦ ∫ y, φ s y ∂sigma
  have hmom (p : S2) : ∫ y : S2, ∑ s, φ s p * φ s y ∂sigma = m := by
    simp_rw [hφ, ← inner_pow_eq_sum]
    exact integral_inner_sigma p (g := fun t ↦ t ^ n) (by fun_prop)
  have hmom' (p : S2) : ∑ s, φ s p * B s = m := by
    rw [← hmom p, integral_finsetSum _ fun s _ ↦ (integrable_sphere (hc s)).const_mul _]
    simp_rw [integral_const_mul, B]
  have hAA : ∑ s, A s ^ 2 = ∑ i, ∑ j, inner ℝ (x i : E3) (x j : E3) ^ n := by
    simp_rw [inner_pow_eq_sum, sq, A, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  have hAB : ∑ s, A s * B s = N * m := by
    simp_rw [A, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [hmom']
  have hBB : ∑ s, B s ^ 2 = m := by
    have h1 (s) : B s ^ 2 = ∫ y : S2, φ s y * B s ∂sigma := by
      rw [integral_mul_const, sq]
    simp_rw [h1]
    rw [← integral_finsetSum _ fun s _ ↦ (integrable_sphere (hc s)).mul_const _]
    simp [hmom']
  have h0 : 0 ≤ ∑ s, (A s - N * B s) ^ 2 := Finset.sum_nonneg fun s _ ↦ sq_nonneg _
  have h2 : ∑ s, (A s - N * B s) ^ 2 =
      ∑ s, A s ^ 2 - 2 * N * ∑ s, A s * B s + N ^ 2 * ∑ s, B s ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [h2, hAA, hAB, hBB] at h0
  linarith

/-- The regularized logarithmic kernel. -/
private noncomputable def kker (ε t : ℝ) : ℝ :=
  -(1 / 2) * Real.log (1 + ε - t) + ε / 2 / (1 + ε - t)

/-- The coefficients of the expansion of `kker ε`. -/
private noncomputable def kco (ε : ℝ) (n : ℕ) : ℝ :=
  1 / (2 * (n + 1) * (1 + ε) ^ (n + 1)) + ε / (2 * (1 + ε) ^ (n + 2))

private lemma hasSum_kker {ε t : ℝ} (hε : 0 < ε) (ht : |t| ≤ 1) :
    HasSum (fun n ↦ kco ε n * t ^ (n + 1)) (kker ε t - kker ε 0) := by
  have ha : (0 : ℝ) < 1 + ε := by linarith
  have hu : |t / (1 + ε)| < 1 := by
    rw [abs_div, abs_of_pos ha, div_lt_one ha]; linarith
  have h1 := (Real.hasSum_pow_div_log_of_abs_lt_one hu).mul_left (1 / 2)
  have h2 := ((hasSum_geometric_of_abs_lt_one hu).mul_left (t / (1 + ε))).mul_left
    (ε / (2 * (1 + ε)))
  have h3 := h1.add h2
  have hsub : 0 < 1 + ε - t := by linarith [le_abs_self t]
  have hlog : Real.log (1 - t / (1 + ε)) = Real.log (1 + ε - t) - Real.log (1 + ε) := by
    rw [← Real.log_div hsub.ne' ha.ne']
    congr 1
    field_simp
  convert h3 using 1
  · funext n
    simp only [kco, div_pow, pow_succ]
    field_simp
  · have : 1 - t / (1 + ε) ≠ 0 := by
      have := (abs_lt.1 hu).2; intro h; linarith
    rw [hlog, kker, kker, sub_zero]
    field_simp
    ring

private lemma summable_kco {ε : ℝ} (hε : 0 < ε) : Summable (kco ε) := by
  have : (0 : ℝ) < 1 + ε := by linarith
  have hu : (1 + ε)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  refine Summable.of_nonneg_of_le (fun n ↦ by unfold kco; positivity) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (by positivity) hu).mul_left
      (1 / (2 * (1 + ε)) + ε / (2 * (1 + ε) ^ 2)))
  have h1 : 1 / (2 * (n + 1) * (1 + ε) ^ (n + 1)) ≤ 1 / (2 * (1 + ε) ^ (n + 1)) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  refine (add_le_add h1 le_rfl).trans_eq ?_
  rw [inv_pow, pow_succ (1 + ε) n, pow_add (1 + ε) n 2]
  field_simp

/-- The mean of the regularized kernel. -/
private lemma integral_kker {ε : ℝ} (hε : 0 < ε) :
    ∫ t in (-1 : ℝ)..1, kker ε t = 1 - Real.log (2 + ε) := by
  have h : ∫ t in (-1 : ℝ)..1, kker ε t =
      ∫ u in ε..(2 + ε), -(1 / 2) * Real.log u + ε / 2 * u⁻¹ := by
    have := intervalIntegral.integral_comp_sub_left (a := -1) (b := 1)
      (fun u ↦ -(1 / 2) * Real.log u + ε / 2 * u⁻¹) (1 + ε)
    rw [show 1 + ε - 1 = ε by ring, show 1 + ε - -1 = 2 + ε by ring] at this
    rw [← this]
    simp only [kker, div_eq_mul_inv]
  have h0 : (0 : ℝ) ∉ uIcc ε (2 + ε) := by
    rw [uIcc_of_le (by linarith)]
    exact fun h ↦ absurd h.1 (not_le.2 hε)
  have hi : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume ε (2 + ε) :=
    intervalIntegral.intervalIntegrable_inv (fun u hu h ↦ h0 (h ▸ hu)) continuousOn_id
  rw [h, intervalIntegral.integral_add
      (intervalIntegral.intervalIntegrable_log'.const_mul _) (hi.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_log,
    integral_inv_of_pos hε (by linarith), Real.log_div (by linarith) hε.ne']
  ring

/-- The sum of the regularized kernel over all the pairs of points. -/
private lemma le_sum_kker {N : ℕ} (x : Fin N → S2) {ε : ℝ} (hε : 0 < ε) :
    (N : ℝ) ^ 2 * (1 / 2 - 1 / 2 * Real.log (2 + ε)) ≤
      ∑ i, ∑ j, kker ε (inner ℝ (x i : E3) (x j : E3)) := by
  have hb (i j) : |inner ℝ (x i : E3) (x j : E3)| ≤ 1 := by
    refine (abs_real_inner_le_norm _ _).trans_eq ?_
    simp
  have hS : HasSum (fun n ↦ ∑ i, ∑ j, kco ε n * inner ℝ (x i : E3) (x j : E3) ^ (n + 1))
      (∑ i, ∑ j, (kker ε (inner ℝ (x i : E3) (x j : E3)) - kker ε 0)) :=
    hasSum_sum fun i _ ↦ hasSum_sum fun j _ ↦ hasSum_kker hε (hb i j)
  have hI : HasSum (fun n ↦ ∫ t in (-1 : ℝ)..1, kco ε n * t ^ (n + 1))
      (∫ t in (-1 : ℝ)..1, (kker ε t - kker ε 0)) := by
    have ht : ∀ t ∈ uIoc (-1 : ℝ) 1, |t| ≤ 1 := fun t ht ↦ by
      rw [uIoc_of_le (by norm_num)] at ht
      exact abs_le.2 ⟨ht.1.le, ht.2⟩
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ ↦ kco ε n)
      (fun n ↦ by fun_prop) (fun n ↦ .of_forall fun t h ↦ ?_)
      (.of_forall fun _ _ ↦ summable_kco hε) intervalIntegrable_const
      (.of_forall fun t h ↦ hasSum_kker hε (ht t h))
    have h0 : 0 ≤ kco ε n := by unfold kco; positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, abs_pow]
    exact mul_le_of_le_one_right h0 (pow_le_one₀ (abs_nonneg t) (ht t h))
  have hle := hasSum_le (fun n ↦ ?_) (hI.mul_left ((N : ℝ) ^ 2 * 2⁻¹)) hS
  · have hki : IntervalIntegrable (kker ε) volume (-1) 1 := by
      refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
      rw [uIcc_of_le (by norm_num)] at ht
      have : 1 + ε - t ≠ 0 := by linarith [ht.2]
      unfold kker
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
    rw [intervalIntegral.integral_sub hki intervalIntegrable_const, integral_kker hε] at hle
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith
  · simp_rw [intervalIntegral.integral_const_mul, ← Finset.mul_sum]
    have h0 : 0 ≤ kco ε n := by unfold kco; positivity
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (moment_le x (n + 1)) h0)
    ring

/-- The regularized kernel is at most the logarithmic one. -/
private lemma kker_le {ε t : ℝ} (hε : 0 < ε) (ht : t < 1) :
    kker ε t ≤ -(1 / 2) * Real.log (1 - t) := by
  have h1 : 0 < 1 - t := by linarith
  have h2 : 0 < 1 + ε - t := by linarith
  have h := Real.one_sub_inv_le_log_of_pos (div_pos h2 h1)
  rw [inv_div, Real.log_div h2.ne' h1.ne'] at h
  have h3 : 1 - (1 - t) / (1 + ε - t) = ε / (1 + ε - t) := by
    field_simp
    ring
  rw [h3] at h
  have h4 : ε / 2 / (1 + ε - t) = ε / (1 + ε - t) / 2 := by ring
  rw [kker, h4]
  linarith

/-- `log (1/|p - q|)` in terms of the inner product. -/
private lemma log_one_div_dist {p q : S2} (h : p ≠ q) :
    inner ℝ (p : E3) (q : E3) < 1 ∧ Real.log (1 / dist p q) =
      -(1 / 2) * Real.log 2 - 1 / 2 * Real.log (1 - inner ℝ (p : E3) (q : E3)) := by
  have hd : 0 < dist p q := dist_pos.2 h
  have h2 : dist p q ^ 2 = 2 * (1 - inner ℝ (p : E3) (q : E3)) := by
    rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_sphere]; ring
  have h3 : 0 < 1 - inner ℝ (p : E3) (q : E3) := by nlinarith
  refine ⟨by linarith, ?_⟩
  have h4 := congrArg Real.log h2
  rw [Real.log_pow, Real.log_mul two_ne_zero h3.ne'] at h4
  rw [one_div, Real.log_inv]
  push_cast at h4
  linarith

/-- The lower bound in (8), with an explicit constant:
`∑_{i ≠ j} log (1/|xᵢ - xⱼ|) ≥ κN² - ½ N log N - ½ N` for different points. -/
theorem logEnergy_ge {N : ℕ} (x : Fin N → S2) (hx : Function.Injective x) :
    kappa * N ^ 2 - N / 2 * Real.log N - N / 2 ≤ logEnergy x := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [logEnergy]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set ε : ℝ := 1 / N with hεdef
  have hε : 0 < ε := by positivity
  set k : Fin N → Fin N → ℝ := fun i j ↦ kker ε (inner ℝ (x i : E3) (x j : E3))
  have h1 (i : Fin N) : ∑ j with j ≠ i, (-(1 / 2) * Real.log 2 + k i j) ≤
      ∑ j with j ≠ i, Real.log (1 / dist (x i) (x j)) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hne : x i ≠ x j := hx.ne (Finset.mem_filter.1 hj).2.symm
    obtain ⟨ht, he⟩ := log_one_div_dist hne
    have := kker_le hε ht
    simp only [he, k]
    linarith
  have hkd (i : Fin N) : k i i = 1 / 2 * Real.log N + 1 / 2 := by
    simp only [k, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, kker, one_pow,
      add_sub_cancel_left]
    rw [hεdef, one_div (N : ℝ), Real.log_inv]
    field_simp
  have h2 (i : Fin N) : ∑ j with j ≠ i, (-(1 / 2) * Real.log 2 + k i j) =
      (N - 1) * (-(1 / 2) * Real.log 2) + (∑ j, k i j - (1 / 2 * Real.log N + 1 / 2)) := by
    rw [Finset.filter_ne', Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.sum_erase_eq_sub (Finset.mem_univ i),
      hkd, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pred hN]
  have h3 : ∑ i, ((N - 1) * (-(1 / 2) * Real.log 2) +
      (∑ j, k i j - (1 / 2 * Real.log N + 1 / 2))) ≤ logEnergy x :=
    Finset.sum_le_sum fun i _ ↦ (h2 i) ▸ h1 i
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h3
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  have h4 : (N : ℝ) ^ 2 * (1 / 2 - 1 / 2 * Real.log (2 + ε)) ≤ ∑ i, ∑ j, k i j :=
    le_sum_kker x hε
  have h5 : Real.log (2 + ε) ≤ Real.log 2 + ε / 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 + ε / 2 by positivity)
    rw [show (2 : ℝ) + ε = 2 * (1 + ε / 2) by ring,
      Real.log_mul two_ne_zero (by positivity)]
    linarith
  have h6 : (N : ℝ) ^ 2 * (ε / 2) = N / 2 := by rw [hεdef]; field_simp
  have h7 := mul_le_mul_of_nonneg_left h5 (sq_nonneg (N : ℝ))
  have h8 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h9 := mul_le_mul_of_nonneg_left h8 hN'.le
  rw [kappa]
  nlinarith

/-- The infimum `ℰ_N` is at most the energy of any set of `N` different points. -/
theorem minEnergy_le {N : ℕ} (x : Fin N → S2) (hx : Function.Injective x) :
    minEnergy N ≤ logEnergy x := by
  refine csInf_le ⟨kappa * N ^ 2 - N / 2 * Real.log N - N / 2, ?_⟩ ⟨x, hx, rfl⟩
  rintro _ ⟨y, hy, rfl⟩
  exact logEnergy_ge y hy

/-- There are `N` different points in the sphere. -/
private lemma exists_injective_sphere (N : ℕ) : ∃ x : Fin N → S2, Function.Injective x :=
  ⟨fun i ↦ stereo (i : ℕ), stereo_injective.comp
    (Nat.cast_injective.comp Fin.val_injective)⟩

/-- The lower bound in (8). -/
theorem minEnergy_ge (N : ℕ) : kappa * N ^ 2 - N / 2 * Real.log N - N / 2 ≤ minEnergy N := by
  obtain ⟨x, hx⟩ := exists_injective_sphere N
  refine le_csInf ⟨_, x, hx, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  exact logEnergy_ge y hy

/-- Two points of an injective family with bounded energy are separated. -/
private lemma exp_le_dist {N : ℕ} {x : Fin N → S2} (hx : Function.Injective x) {E : ℝ}
    (hE : logEnergy x ≤ E) {i j : Fin N} (hij : i ≠ j) :
    Real.exp (-(E + N * N * Real.log 2)) ≤ dist (x i) (x j) := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hterm (a b : Fin N) (hab : a ≠ b) :
      0 ≤ Real.log (1 / dist (x a) (x b)) + Real.log 2 := by
    have hd : 0 < dist (x a) (x b) := dist_pos.2 (hx.ne hab)
    have h2 : dist (x a) (x b) ≤ 2 := by
      rw [Subtype.dist_eq, dist_eq_norm]
      refine (norm_sub_le _ _).trans_eq ?_
      norm_num
    have := Real.log_le_log hd h2
    rw [one_div, Real.log_inv]
    linarith
  set f : Fin N → Fin N → ℝ := fun a b ↦
    if b ≠ a then Real.log (1 / dist (x a) (x b)) + Real.log 2 else 0 with hf
  have hf0 (a b) : 0 ≤ f a b := by
    simp only [hf]
    split_ifs with h
    · exact hterm a b h.symm
    · exact le_rfl
  have h1 : f i j ≤ ∑ a, ∑ b, f a b :=
    (Finset.single_le_sum (fun b _ ↦ hf0 i b) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun a ↦ ∑ b, f a b)
        (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hf0 a b) (Finset.mem_univ i))
  have h2 : ∑ a, ∑ b, f a b ≤ logEnergy x + N * N * Real.log 2 := by
    have h3 : ∑ _a : Fin N, ∑ _b : Fin N, Real.log 2 = N * N * Real.log 2 := by
      simp [mul_assoc]
    rw [← h3, logEnergy, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    simp only [hf]
    split_ifs <;> linarith
  have hfij : f i j = Real.log (1 / dist (x i) (x j)) + Real.log 2 := by
    simp only [hf, ite_eq_left hij.symm]
  rw [hfij, one_div, Real.log_inv] at h1
  have hd : 0 < dist (x i) (x j) := dist_pos.2 (hx.ne hij)
  rw [← Real.le_log_iff_exp_le hd]
  linarith

/-- The infimum in the definition of `ℰ_N` is a minimum. -/
theorem exists_logEnergy_eq_minEnergy (N : ℕ) :
    ∃ x : Fin N → S2, Function.Injective x ∧ logEnergy x = minEnergy N := by
  obtain ⟨x₀, hx₀⟩ := exists_injective_sphere N
  set η := Real.exp (-(logEnergy x₀ + N * N * Real.log 2))
  set S : Set (Fin N → S2) := {x | ∀ i j, i ≠ j → η ≤ dist (x i) (x j)}
  have hinj : ∀ x ∈ S, Function.Injective x := by
    intro x hx i j h
    by_contra hij
    have := hx i j hij
    rw [h, dist_self] at this
    exact absurd this (not_le.2 (Real.exp_pos _))
  have hS : IsClosed S := by
    simp only [S, Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (by fun_prop)
  have h₀ : x₀ ∈ S := fun i j hij ↦ exp_le_dist hx₀ le_rfl hij
  have hcont : ContinuousOn (logEnergy (N := N)) S := by
    refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j hj ↦ ?_
    have hne : ∀ x ∈ S, dist (x i) (x j) ≠ 0 := fun x hx ↦
      dist_ne_zero.2 ((hinj x hx).ne (Finset.mem_filter.1 hj).2.symm)
    have hd : ContinuousOn (fun x : Fin N → S2 ↦ dist (x i) (x j)) S := by fun_prop
    exact (continuousOn_const.div hd hne).log fun x hx ↦ one_div_ne_zero (hne x hx)
  obtain ⟨y, hy, hmin⟩ := hS.isCompact.exists_isMinOn ⟨x₀, h₀⟩ hcont
  refine ⟨y, hinj y hy, le_antisymm ?_ (minEnergy_le y (hinj y hy))⟩
  refine le_csInf ⟨_, x₀, hx₀, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  rcases le_total (logEnergy x) (logEnergy x₀) with h | h
  · exact hmin fun i j hij ↦ exp_le_dist hx h hij
  · exact (hmin h₀).trans h

/-- Almost every point is different from finitely many given points. -/
private lemma ae_ne_points {N : ℕ} (x : Fin N → S2) : ∀ᵐ p ∂sigma, ∀ j, p ≠ x j := by
  refine ae_all_iff.2 fun j ↦ ?_
  have : ∀ᵐ p : S2 ∂sigma, (p : E3) 2 ≠ (x j : E3) 2 := by
    rw [ae_iff]
    simpa using sigma_height_eq ((x j : E3) 2)
  filter_upwards [this] with p hp h
  exact hp (by rw [h])

private lemma continuous_prod_sq {N : ℕ} (x : Fin N → S2) :
    Continuous fun p : S2 ↦ ∏ j, ‖(p : E3) - x j‖ ^ 2 := by fun_prop

/-- Jensen's inequality: `∫ ∏ⱼ |p - xⱼ|² dσ(p) ≥ e^{-2κN}`. -/
theorem exp_le_integral_prod {N : ℕ} (x : Fin N → S2) :
    Real.exp (-2 * kappa * N) ≤ ∫ p : S2, ∏ j, ‖(p : E3) - x j‖ ^ 2 ∂sigma := by
  set f : S2 → ℝ := fun p ↦ ∑ j, 2 * Real.log ‖(p : E3) - x j‖ with hf
  have hi (j : Fin N) : Integrable (fun p : S2 ↦ 2 * Real.log ‖(p : E3) - x j‖) sigma := by
    simp_rw [norm_sub_rev _ (x j : E3)]
    exact (integrable_log_norm_sub (x j)).const_mul 2
  have hfi : Integrable f sigma := integrable_finsetSum _ fun j _ ↦ hi j
  have hint : ∫ p, f p ∂sigma = -2 * kappa * N := by
    rw [hf, integral_finsetSum _ fun j _ ↦ hi j]
    have h (j : Fin N) : ∫ p : S2, 2 * Real.log ‖(p : E3) - x j‖ ∂sigma = -2 * kappa := by
      simp_rw [norm_sub_rev _ (x j : E3)]
      rw [integral_const_mul, integral_log_norm_sub]
      ring
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hae : (fun p ↦ Real.exp (f p)) =ᵐ[sigma] fun p : S2 ↦ ∏ j, ‖(p : E3) - x j‖ ^ 2 := by
    filter_upwards [ae_ne_points x] with p hp
    rw [hf]
    simp only [Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have : 0 < ‖(p : E3) - x j‖ :=
      norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hp j (Subtype.ext h))
    rw [two_mul, Real.exp_add, Real.exp_log this, sq]
  have hJ := convexOn_exp.map_integral_le (μ := sigma) (f := f) Real.continuous_exp.continuousOn
    isClosed_univ (.of_forall fun _ ↦ mem_univ _) hfi
    ((integrable_sphere (continuous_prod_sq x)).congr hae.symm)
  rwa [hint, integral_congr_ae hae] at hJ

/-- The energy in terms of the products of the distances. -/
private lemma logEnergy_eq_sum_log_prod {N : ℕ} {x : Fin N → S2} (hx : Function.Injective x) :
    logEnergy x = ∑ i, -Real.log (∏ j with j ≠ i, ‖(x i : E3) - x j‖) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.log_prod, ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_div, Real.log_inv, Subtype.dist_eq, dist_eq_norm]
  · intro j hj
    refine norm_ne_zero_iff.2 (sub_ne_zero.2 fun h ↦ ?_)
    exact (Finset.mem_filter.1 hj).2 (hx (Subtype.ext h)).symm

private lemma prod_dist_pos {N : ℕ} {x : Fin N → S2} (hx : Function.Injective x) (i : Fin N) :
    0 < ∏ j with j ≠ i, ‖(x i : E3) - x j‖ := by
  refine Finset.prod_pos fun j hj ↦ norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ ?_)
  exact (Finset.mem_filter.1 hj).2 (hx (Subtype.ext h)).symm

/-- **Lemma 1.1.** `μ_norm(P) ≥ C √N` for every polynomial of degree `N ≥ 1`. -/
theorem lemma1_1 : ∃ C : ℝ, 0 < C ∧ ∀ P : ℂ[X], 1 ≤ P.natDegree →
    ENNReal.ofReal (C * √P.natDegree) ≤ muNorm P := by
  refine ⟨1 / 2 * Real.exp (-(1 / 2)), by positivity, fun P hP ↦ ?_⟩
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at hP
  set N := P.natDegree with hNdef
  have hlen : P.roots.toList.length = N := by
    rw [Multiset.length_toList, hNdef]
    exact (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
  set z : Fin N → ℂ := fun i ↦ P.roots.toList[i.val]'(hlen.symm ▸ i.isLt)
  have hprod : ∏ j, (Polynomial.X - Polynomial.C (z j)) =
      (P.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    conv_rhs => rw [← P.roots.coe_toList]
    rw [Multiset.map_coe, Multiset.prod_coe, ← Fin.prod_univ_fun_getElem]
    exact Fintype.prod_equiv (finCongr hlen.symm) _ _ fun _ ↦ rfl
  have hfac : P = Polynomial.C P.leadingCoeff * ∏ j, (Polynomial.X - Polynomial.C (z j)) := by
    rw [hprod]
    exact (IsAlgClosed.splits P).eq_prod_roots
  conv_rhs => rw [hfac]
  rw [muNorm_C_mul (Polynomial.leadingCoeff_ne_zero.2 hP0), muNorm_prod]
  have hN : (0 : ℝ) < N := by exact_mod_cast hP
  set x : Fin N → S2 := fun i ↦ stereo (z i)
  set R := ∫ p : S2, ∏ j, ‖(p : E3) - stereo (z j)‖ ^ 2 ∂sigma
  have hR : Real.exp (-kappa * N) ≤ √R := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← Real.exp_natCast_mul]
    refine le_of_eq_of_le ?_ (exp_le_integral_prod x)
    push_cast
    ring_nf
  have hA : 0 < 1 / 2 * √(N * (N + 1)) * √R := by
    have := (Real.exp_pos _).trans_le hR
    positivity
  by_cases hinj : Function.Injective x
  swap
  · simp only [Function.Injective, not_forall] at hinj
    obtain ⟨a, b, hab, hne⟩ := hinj
    refine le_iSup_of_le a ?_
    have h0 : ∏ j with j ≠ a, ‖(stereo (z a) : E3) - stereo (z j)‖ = 0 := by
      refine Finset.prod_eq_zero (i := b) (by simpa using Ne.symm hne) ?_
      rw [show stereo (z a) = stereo (z b) from hab, sub_self, norm_zero]
    rw [h0, ENNReal.ofReal_zero, ENNReal.div_zero (ENNReal.ofReal_pos.2 hA).ne']
    exact le_top
  have : Nonempty (Fin N) := ⟨⟨0, hP⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ
    (fun i ↦ ∏ j with j ≠ i, ‖(x i : E3) - x j‖) Finset.univ_nonempty
  set S := ∏ j with j ≠ i, ‖(x i : E3) - x j‖
  have hS : 0 < S := prod_dist_pos hinj i
  have hE : logEnergy x ≤ N * -Real.log S := by
    rw [logEnergy_eq_sum_log_prod hinj]
    refine (Finset.sum_le_card_nsmul _ _ (-Real.log S) fun k _ ↦ ?_).trans_eq (by simp)
    exact neg_le_neg (Real.log_le_log hS (hi k (Finset.mem_univ k)))
  have hlogS : Real.log S ≤ -kappa * N + 1 / 2 + Real.log √N := by
    have := (logEnergy_ge x hinj).trans hE
    rw [Real.log_sqrt hN.le]
    refine le_of_mul_le_mul_left ?_ hN
    nlinarith
  have hSle : S ≤ Real.exp (-kappa * N) * Real.exp (1 / 2) * √N := by
    have := Real.exp_le_exp.2 hlogS
    rwa [Real.exp_log hS, Real.exp_add, Real.exp_add,
      Real.exp_log (Real.sqrt_pos.2 hN)] at this
  refine le_iSup_of_le i ?_
  rw [← ENNReal.ofReal_div_of_pos hS]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ hS]
  refine (mul_le_mul_of_nonneg_left hSle (by positivity)).trans ?_
  have h1 : Real.exp (-(1 / 2)) * Real.exp (1 / 2) = 1 := by
    rw [← Real.exp_add]; norm_num
  have h2 : √N * √N ≤ √(N * (N + 1)) := by
    rw [Real.mul_self_sqrt hN.le]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  calc 1 / 2 * Real.exp (-(1 / 2)) * √N * (Real.exp (-kappa * N) * Real.exp (1 / 2) * √N)
      = 1 / 2 * (√N * √N) * Real.exp (-kappa * N) *
          (Real.exp (-(1 / 2)) * Real.exp (1 / 2)) := by ring
    _ ≤ 1 / 2 * √(N * (N + 1)) * √R := by
      rw [h1, mul_one]; gcongr

/-- The terms of the energy which contain the point `i`. -/
private lemma sum_sum_ne_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ι → ℝ)
    (hf : ∀ a b, f a b = f b a) (i : ι) :
    ∑ a, ∑ b with b ≠ a, f a b =
      (∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a, f a b) +
        2 * ∑ b ∈ Finset.univ.erase i, f i b := by
  simp_rw [Finset.filter_ne']
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h : ∀ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase a, f a b =
      f i a + ∑ b ∈ (Finset.univ.erase i).erase a, f a b := by
    intro a ha
    have hai : i ∈ Finset.univ.erase a :=
      Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase ha).symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hai, hf a i, Finset.erase_right_comm]
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib]
  ring

/-- If the energy is almost minimal, then moving one point does not increase much the product of
the distances. -/
private lemma ae_prod_le_of_logEnergy_le {N : ℕ} (c : ℝ) {x : Fin N → S2}
    (hx : Function.Injective x) (hE : logEnergy x ≤ minEnergy N + c * Real.log N) (i : Fin N) :
    ∀ᵐ p : S2 ∂sigma, ∏ j, ‖(p : E3) - x j‖ ^ 2 ≤
      (N : ℝ) ^ c * (∏ j with j ≠ i, ‖(x i : E3) - x j‖) ^ 2 * ‖(p : E3) - x i‖ ^ 2 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast i.pos
  filter_upwards [ae_ne_points x] with p hp
  set y := Function.update x i p
  have hy : Function.Injective y := by
    intro a b hab
    simp only [y, Function.update_apply] at hab
    split_ifs at hab with ha hb hb
    · rw [ha, hb]
    · exact absurd hab (hp b)
    · exact absurd hab.symm (hp a)
    · exact hx hab
  have hmin := hE.trans (add_le_add (minEnergy_le y hy) le_rfl)
  have hsym (w : Fin N → S2) (a b : Fin N) :
      Real.log (1 / dist (w a) (w b)) = Real.log (1 / dist (w b) (w a)) := by rw [dist_comm]
  rw [logEnergy, logEnergy, sum_sum_ne_eq _ (hsym x) i, sum_sum_ne_eq _ (hsym y) i] at hmin
  have hrest : (∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
        Real.log (1 / dist (y a) (y b))) =
      ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
        Real.log (1 / dist (x a) (x b)) := by
    refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
    simp only [y, Function.update_of_ne (Finset.ne_of_mem_erase ha),
      Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb))]
  have hlog (w : S2) (hw : ∀ j ≠ i, w ≠ x j) :
      ∑ b ∈ Finset.univ.erase i, Real.log (1 / dist w (x b)) =
        -Real.log (∏ j ∈ Finset.univ.erase i, ‖(w : E3) - x j‖) := by
    rw [Real.log_prod, ← Finset.sum_neg_distrib]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_div, Real.log_inv, Subtype.dist_eq, dist_eq_norm]
    · intro j hj
      exact norm_ne_zero_iff.2 (sub_ne_zero.2 fun h ↦
        hw j (Finset.ne_of_mem_erase hj) (Subtype.ext h))
  have hyi : ∑ b ∈ Finset.univ.erase i, Real.log (1 / dist (y i) (y b)) =
      ∑ b ∈ Finset.univ.erase i, Real.log (1 / dist p (x b)) := by
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    simp only [y, Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hb)]
  rw [hrest, hyi, hlog p fun j _ ↦ hp j, hlog (x i) fun j hj ↦ hx.ne hj.symm] at hmin
  set T := ∏ j ∈ Finset.univ.erase i, ‖(p : E3) - x j‖ with hTdef
  rw [Finset.filter_ne']
  set S := ∏ j ∈ Finset.univ.erase i, ‖(x i : E3) - x j‖
  have hS : 0 < S := by
    have := prod_dist_pos hx i
    rwa [Finset.filter_ne'] at this
  have hT : 0 < T := Finset.prod_pos fun j _ ↦
    norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hp j (Subtype.ext h))
  have hTS : T ^ 2 ≤ (N : ℝ) ^ c * S ^ 2 := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_rpow hN]
    push_cast
    linarith
  have hsplit : ∏ j, ‖(p : E3) - x j‖ ^ 2 = ‖(p : E3) - x i‖ ^ 2 * T ^ 2 := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Finset.prod_pow, hTdef]
  rw [hsplit, mul_comm]
  exact mul_le_mul_of_nonneg_right hTS (sq_nonneg _)

/-- **Theorem 1.4** (Shub and Smale). If `ℰ(ẑ₁, …, ẑ_N) ≤ ℰ_N + c log N`, then the polynomial with
zeros `z₁, …, z_N` satisfies `μ_norm(P) ≤ √(N^{1+c} (N+1))`. -/
theorem theorem1_4 {N : ℕ} (c : ℝ) (z : Fin N → ℂ) (hz : Function.Injective z)
    (hE : logEnergy (fun i ↦ stereo (z i)) ≤ minEnergy N + c * Real.log N) :
    muNorm (∏ j, (Polynomial.X - Polynomial.C (z j))) ≤
      ENNReal.ofReal √((N : ℝ) ^ (1 + c) * (N + 1)) := by
  rw [muNorm_prod]
  refine iSup_le fun i ↦ ?_
  have hN : (0 : ℝ) < N := by exact_mod_cast i.pos
  set x : Fin N → S2 := fun i ↦ stereo (z i)
  have hx : Function.Injective x := stereo_injective.comp hz
  have hxz (j) : stereo (z j) = x j := rfl
  simp only [hxz]
  set S := ∏ j with j ≠ i, ‖(x i : E3) - x j‖ with hSdef
  have hS : 0 < S := prod_dist_pos hx i
  have hpt := ae_prod_le_of_logEnergy_le c hx hE i
  rw [← hSdef] at hpt
  have h2 : ∫ p : S2, ‖(p : E3) - x i‖ ^ 2 ∂sigma = 2 := by
    have h (p : S2) : ‖(p : E3) - x i‖ ^ 2 = 2 - 2 * inner ℝ (x i : E3) (p : E3) := by
      rw [norm_sub_rev, norm_sub_sq_sphere]
    simp_rw [h]
    rw [integral_inner_sigma (x i) (g := fun t ↦ 2 - 2 * t) (by fun_prop),
      intervalIntegral.integral_sub intervalIntegrable_const
        (intervalIntegral.intervalIntegrable_id.const_mul _),
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
    norm_num
  set R := ∫ p : S2, ∏ j, ‖(p : E3) - x j‖ ^ 2 ∂sigma
  have hR : R ≤ (N : ℝ) ^ c * S ^ 2 * 2 := by
    rw [← h2, ← integral_const_mul]
    exact integral_mono_ae (integrable_sphere (continuous_prod_sq x))
      (integrable_sphere (by fun_prop)) hpt
  rw [← ENNReal.ofReal_div_of_pos hS]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ hS]
  have : 0 ≤ (N : ℝ) ^ c := by positivity
  have hsR : √R ≤ √((N : ℝ) ^ c * 2) * S := by
    refine (Real.sqrt_le_sqrt hR).trans_eq ?_
    rw [show (N : ℝ) ^ c * S ^ 2 * 2 = (N : ℝ) ^ c * 2 * S ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hS.le]
  refine (mul_le_mul_of_nonneg_left hsR (by positivity)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hS.le
  rw [mul_assoc, ← Real.sqrt_mul (by positivity), Real.rpow_add hN, Real.rpow_one]
  have h4 : √(N * (N + 1) * ((N : ℝ) ^ c * 2)) ≤ 2 * √(N * (N : ℝ) ^ c * (N + 1)) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have : 0 ≤ N * (N : ℝ) ^ c * (N + 1) := by positivity
    nlinarith
  linarith

end OptimalCondition
