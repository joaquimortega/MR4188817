/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalCondition.Defs

/-!
# The solution map and the invariance of the Weyl norm (Section 1.1)

What the paper recalls in Section 1.1: the condition number as the norm of the derivative of the
solution map (quoted from Shub and Smale), the unitary invariance of the Weyl norm, and the Weyl
norm as an integral over the projective line.
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal Topology

namespace OptimalCondition

variable {N : ℕ}

/-! ### The line orthogonal to a vector of `ℂ²` -/

/-- The vector `(conj ζ₁, -conj ζ₀)`, which spans `ζ^⊥`. -/
private noncomputable def perp (ζ : C2) : C2 := !₂[starRingEnd ℂ (ζ 1), -starRingEnd ℂ (ζ 0)]

private lemma norm_perp (ζ : C2) : ‖perp ζ‖ = ‖ζ‖ := by
  simp [perp, EuclideanSpace.norm_eq, Fin.sum_univ_two, add_comm]

private lemma perp_mem (ζ : C2) : perp ζ ∈ (Submodule.span ℂ {ζ})ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp [perp, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- The coordinate of a vector of `ζ^⊥` in the basis `perp ζ`. -/
private noncomputable def perpCoord (ζ w : C2) : ℂ := (w 0 * ζ 1 - w 1 * ζ 0) / (‖ζ‖ : ℂ) ^ 2

private lemma eq_perpCoord_smul {ζ w : C2} (hζ : ζ ≠ 0) (hw : w ∈ (Submodule.span ℂ {ζ})ᗮ) :
    w = perpCoord ζ w • perp ζ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hw
  simp only [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two] at hw
  have hn : (‖ζ‖ : ℂ) ^ 2 = ζ 0 * starRingEnd ℂ (ζ 0) + ζ 1 * starRingEnd ℂ (ζ 1) := by
    rw [Complex.mul_conj', Complex.mul_conj', ← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  have : (‖ζ‖ : ℂ) ^ 2 ≠ 0 := by simpa using hζ
  ext i
  fin_cases i <;> simp [perp, perpCoord] <;> field_simp <;> rw [hn]
  · linear_combination ζ 0 * hw
  · linear_combination ζ 1 * hw

/-- The norm of the restriction of a linear form `L` to the line `ζ^⊥`, which is spanned by
`ζ' = (conj ζ₁, -conj ζ₀)`, is `|L ζ'| / ‖ζ‖`. -/
theorem norm_comp_subtypeL_orthogonal (L : C2 →L[ℂ] ℂ) {ζ : C2} (hζ : ζ ≠ 0) :
    ‖L.comp (Submodule.span ℂ {ζ})ᗮ.subtypeL‖ =
      ‖L !₂[starRingEnd ℂ (ζ 1), -starRingEnd ℂ (ζ 0)]‖ / ‖ζ‖ := by
  change _ = ‖L (perp ζ)‖ / ‖ζ‖
  have hn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_) ?_
  · have hw := eq_perpCoord_smul hζ w.property
    have h1 : ‖(w : C2)‖ = ‖perpCoord ζ w‖ * ‖ζ‖ := by
      conv_lhs => rw [hw]
      rw [norm_smul, norm_perp]
    have h2 : L w = perpCoord ζ w * L (perp ζ) := by
      conv_lhs => rw [hw]
      simp
    refine le_of_eq ?_
    change ‖L w‖ = _ * ‖(w : C2)‖
    rw [h1, h2, norm_mul]
    field_simp
  · rw [div_le_iff₀ hn]
    have := (L.comp (Submodule.span ℂ {ζ})ᗮ.subtypeL).le_opNorm ⟨perp ζ, perp_mem ζ⟩
    simpa [norm_perp] using this

/-! ### The reproducing kernels of the Weyl inner product -/

/-- The coefficients of the reproducing kernel `ζ ↦ ⟨w, ζ⟩^N`. -/
private noncomputable def kernel (N : ℕ) (w : C2) : Fin (N + 1) → ℂ :=
  fun i ↦ N.choose i * starRingEnd ℂ (w 0 ^ (i : ℕ) * w 1 ^ (N - i))

private lemma add_pow_fin (x y : ℂ) (N : ℕ) :
    (x + y) ^ N = ∑ i : Fin (N + 1), x ^ (i : ℕ) * y ^ (N - i) * N.choose i := by
  rw [add_pow, Fin.sum_univ_eq_sum_range fun i ↦ x ^ i * y ^ (N - i) * (N.choose i : ℂ)]

private lemma homEval_kernel (w ζ : C2) : homEval (kernel N w) ζ = inner ℂ w ζ ^ N := by
  simp only [homEval, kernel, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two, add_pow_fin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_mul, map_pow, mul_pow]
  ring

private lemma homEval_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (a : ι → Fin (N + 1) → ℂ) (ζ : C2) :
    homEval (∑ k ∈ s, c k • a k) ζ = ∑ k ∈ s, c k * homEval (a k) ζ := by
  simp only [homEval, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- The coefficients of a homogeneous polynomial are determined by its values. -/
private lemma eq_of_homEval_eq {a b : Fin (N + 1) → ℂ} (h : ∀ ζ, homEval a ζ = homEval b ζ) :
    a = b := by
  have hp : ∑ i : Fin (N + 1), Polynomial.monomial (i : ℕ) (a i) =
      ∑ i : Fin (N + 1), Polynomial.monomial (i : ℕ) (b i) := by
    refine Polynomial.funext fun z ↦ ?_
    simpa [homEval, Polynomial.eval_finsetSum] using h !₂[z, 1]
  funext i
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj,
    Finsupp.single_apply] using
    congrArg (fun p : Polynomial ℂ ↦ p.coeff i) hp

/-- The kernels of `N + 1` different points span all the polynomials. -/
private lemma exists_sum_kernel (a : Fin (N + 1) → ℂ) :
    ∃ c : Fin (N + 1) → ℂ, a = ∑ k : Fin (N + 1), c k • kernel N !₂[1, ((k : ℕ) : ℂ)] := by
  let V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := Matrix.vandermonde fun k ↦ ((k : ℕ) : ℂ)
  have hV : IsUnit V := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
    exact fun k l h ↦ Fin.val_injective (Nat.cast_injective h)
  obtain ⟨c, hc⟩ := Matrix.vecMul_surjective_iff_isUnit.2 hV
    fun j : Fin (N + 1) ↦ a j.rev / N.choose j.rev
  refine ⟨c, funext fun i ↦ ?_⟩
  have hi := congrFun hc i.rev
  have hr : (i.rev : ℕ) = N - i := by simp
  have h0 : (N.choose i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  simp only [Matrix.vecMul, dotProduct, V, Matrix.vandermonde_apply, Fin.rev_rev] at hi
  rw [eq_div_iff h0, hr] at hi
  rw [← hi, Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [kernel]
  ring

/-- The square of the Weyl norm. -/
private lemma weylNorm_sq (a : Fin (N + 1) → ℂ) :
    weylNorm a ^ 2 = ∑ i : Fin (N + 1), ((N.choose i : ℝ))⁻¹ * ‖a i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- The reproducing property of the kernels, for a linear combination of them. -/
private lemma weylNorm_sq_eq_sum_kernel {ι : Type*} [Fintype ι] {b : Fin (N + 1) → ℂ}
    (c : ι → ℂ) (w : ι → C2) (hb : b = ∑ k, c k • kernel N (w k)) :
    ((weylNorm b ^ 2 : ℝ) : ℂ) = ∑ k, starRingEnd ℂ (c k) * homEval b (w k) := by
  have h1 : ((weylNorm b ^ 2 : ℝ) : ℂ) =
      ∑ i : Fin (N + 1), ((N.choose i : ℂ))⁻¹ * (starRingEnd ℂ (b i) * b i) := by
    simp [weylNorm_sq, Complex.conj_mul']
  have h2 (i : Fin (N + 1)) : starRingEnd ℂ (b i) =
      N.choose i * ∑ k, starRingEnd ℂ (c k) * (w k 0 ^ (i : ℕ) * w k 1 ^ (N - i)) := by
    conv_lhs => rw [hb]
    rw [Finset.sum_apply, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [kernel]
    ring
  rw [h1]
  simp only [homEval, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h0 : (N.choose i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  rw [h2, mul_assoc, inv_mul_cancel_left₀ h0, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-! ### The solution map -/

/-- The supremum of `|g(ζ)|` over the unit ball of the Weyl norm is at most `‖ζ‖^N`. -/
private lemma norm_homEval_le (b : Fin (N + 1) → ℂ) (ζ : C2) :
    ‖homEval b ζ‖ ≤ weylNorm b * ‖ζ‖ ^ N := by
  have h0 (i : Fin (N + 1)) : (0 : ℝ) < N.choose i := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hk : ∑ i : Fin (N + 1), (N.choose i : ℝ) * (‖ζ 0‖ ^ (i : ℕ) * ‖ζ 1‖ ^ (N - i)) ^ 2 =
      (‖ζ‖ ^ N) ^ 2 := by
    rw [← pow_mul, mul_comm N, pow_mul, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, add_pow,
      Fin.sum_univ_eq_sum_range fun i ↦ (N.choose i : ℝ) * (‖ζ 0‖ ^ i * ‖ζ 1‖ ^ (N - i)) ^ 2]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  calc ‖homEval b ζ‖
      ≤ ∑ i : Fin (N + 1), ‖b i‖ * (‖ζ 0‖ ^ (i : ℕ) * ‖ζ 1‖ ^ (N - i)) := by
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
        simp [mul_assoc]
    _ = ∑ i : Fin (N + 1), (√((N.choose i : ℝ))⁻¹ * ‖b i‖) *
          (√(N.choose i : ℝ) * (‖ζ 0‖ ^ (i : ℕ) * ‖ζ 1‖ ^ (N - i))) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have := (Real.sqrt_pos.2 (h0 i)).ne'
        rw [Real.sqrt_inv]
        field_simp
    _ ≤ √(∑ i : Fin (N + 1), (√((N.choose i : ℝ))⁻¹ * ‖b i‖) ^ 2) *
          √(∑ i : Fin (N + 1),
            (√(N.choose i : ℝ) * (‖ζ 0‖ ^ (i : ℕ) * ‖ζ 1‖ ^ (N - i))) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = weylNorm b * ‖ζ‖ ^ N := by
        simp only [mul_pow (√_), Real.sq_sqrt (Nat.cast_nonneg _),
          Real.sq_sqrt (inv_nonneg.2 (Nat.cast_nonneg _))]
        rw [hk, Real.sqrt_sq (by positivity), weylNorm]

private lemma iSup_norm_homEval {ζ : C2} (hζ : ζ ≠ 0) {d : ℝ} (hd : 0 < d) :
    ⨆ (b : Fin (N + 1) → ℂ) (_ : weylNorm b ≤ 1), ENNReal.ofReal (‖homEval b ζ‖ / d) =
      ENNReal.ofReal (‖ζ‖ ^ N / d) := by
  have hn : 0 < ‖ζ‖ ^ N := pow_pos (norm_pos_iff.2 hζ) N
  refine le_antisymm (iSup₂_le fun b hb ↦ ENNReal.ofReal_le_ofReal ?_) ?_
  · gcongr
    exact (norm_homEval_le b ζ).trans (mul_le_of_le_one_left hn.le hb)
  · set b : Fin (N + 1) → ℂ := (((‖ζ‖ ^ N)⁻¹ : ℝ) : ℂ) • kernel N ζ with hbdef
    have hval : homEval b ζ = ((‖ζ‖ ^ N : ℝ) : ℂ) := by
      have := homEval_sum_smul (N := N) {()} (fun _ ↦ (((‖ζ‖ ^ N)⁻¹ : ℝ) : ℂ))
        (fun _ ↦ kernel N ζ) ζ
      simp only [Finset.sum_singleton] at this
      rw [hbdef, this, homEval_kernel, inner_self_eq_norm_sq_to_K]
      have : (‖ζ‖ : ℂ) ≠ 0 := by simpa using hζ
      change _ * ((‖ζ‖ : ℂ) ^ 2) ^ N = _
      push_cast
      field_simp
      ring
    have hb : weylNorm b = 1 := by
      have h := weylNorm_sq_eq_sum_kernel (N := N) (b := b)
        (fun _ : Unit ↦ (((‖ζ‖ ^ N)⁻¹ : ℝ) : ℂ)) (fun _ ↦ ζ) (by simp [hbdef])
      rw [Fintype.sum_unique, hval, Complex.conj_ofReal, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hn.ne', Complex.ofReal_inj] at h
      exact (pow_eq_one_iff_of_nonneg (Real.sqrt_nonneg _) two_ne_zero).1 h
    refine le_iSup₂_of_le b hb.le (le_of_eq ?_)
    rw [hval, Complex.norm_real, Real.norm_of_nonneg hn.le]

/-- The partial derivatives at `(a, 0)` of `(b, s) ↦ g_b(ζ + s ζ')`. -/
private lemma exists_hasStrictFDerivAt_line (a : Fin (N + 1) → ℂ) (ζ : C2) :
    ∃ (f' : (Fin (N + 1) → ℂ) × ℂ →L[ℂ] ℂ) (E : (Fin (N + 1) → ℂ) →L[ℂ] ℂ),
      HasStrictFDerivAt (fun x : (Fin (N + 1) → ℂ) × ℂ ↦ homEval x.1 (ζ + x.2 • perp ζ))
        f' (a, 0) ∧
      (∀ b, E b = homEval b ζ) ∧ f' ∘L .inl ℂ _ ℂ = E ∧
      (f' ∘L .inr ℂ (Fin (N + 1) → ℂ) ℂ) 1 = fderiv ℂ (homEval a) ζ (perp ζ) := by
  let Φ : (Fin (N + 1) → ℂ) × ℂ → ℂ := fun x ↦ homEval x.1 (ζ + x.2 • perp ζ)
  have hΦ : ContDiff ℂ 1 Φ := by
    unfold Φ homEval
    fun_prop
  set f' := fderiv ℂ Φ (a, 0)
  have hfd : HasFDerivAt Φ f' (a, 0) := (hΦ.differentiable one_ne_zero _).hasFDerivAt
  have hstrict : HasStrictFDerivAt Φ f' (a, 0) :=
    hΦ.contDiffAt.hasStrictFDerivAt hfd one_ne_zero
  let E : (Fin (N + 1) → ℂ) →L[ℂ] ℂ := ∑ i : Fin (N + 1),
    (ζ 0 ^ (i : ℕ) * ζ 1 ^ (N - i)) • ContinuousLinearMap.proj i
  have hE (b : Fin (N + 1) → ℂ) : E b = homEval b ζ := by
    simp only [E, homEval, sum_apply, _root_.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  refine ⟨f', E, hstrict, hE, ?_, ?_⟩
  · have h1 : HasFDerivAt (fun b ↦ Φ (b, 0)) (f' ∘L .inl ℂ _ ℂ) a :=
      HasFDerivAt.comp (g := Φ) a hfd (hasFDerivAt_prodMk_left a 0)
    have h2 : (fun b ↦ Φ (b, 0)) = E := by
      funext b
      simp [Φ, hE]
    exact h1.unique (h2 ▸ E.hasFDerivAt)
  · have h1 : HasFDerivAt (fun s ↦ Φ (a, s)) (f' ∘L .inr ℂ _ ℂ) 0 :=
      HasFDerivAt.comp (g := Φ) 0 hfd (hasFDerivAt_prodMk_right a 0)
    have h2 : HasDerivAt (fun s : ℂ ↦ ζ + s • perp ζ) (perp ζ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (perp ζ)).const_add ζ
    have h3 : HasFDerivAt (homEval a) (fderiv ℂ (homEval a) ζ) ζ := by
      refine DifferentiableAt.hasFDerivAt ?_
      unfold homEval
      fun_prop
    have h4 : HasDerivAt (fun s ↦ Φ (a, s)) (fderiv ℂ (homEval a) ζ (perp ζ)) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := homEval a) (f := fun s : ℂ ↦ ζ + s • perp ζ) (0 : ℂ)
        (by simpa using h3) h2
    exact h1.hasDerivAt.unique h4

/-- (2) **The solution map.** Let `ζ ≠ 0` be a zero of the polynomial with coefficients `a`, and
suppose that `Dg(ζ)` does not vanish on `ζ^⊥`. The points of the projective line near `ζ` are
represented by the vectors of `ζ + ζ^⊥`; in this chart the Fubini–Study norm at `ζ` is `‖w‖ / ‖ζ‖`.
There is a unique solution map `Sol` near `a`, it is differentiable, and the norm of its derivative,
multiplied by `‖g‖`, is `μ(g, ζ)`. -/
theorem exists_solutionMap (a : Fin (N + 1) → ℂ) {ζ : C2} (hζ : ζ ≠ 0)
    (hz : homEval a ζ = 0)
    (hD : (fderiv ℂ (homEval a) ζ).comp (Submodule.span ℂ {ζ})ᗮ.subtypeL ≠ 0) :
    ∃ (Sol : (Fin (N + 1) → ℂ) → C2) (L : (Fin (N + 1) → ℂ) →L[ℂ] C2),
      Sol a = ζ ∧ HasStrictFDerivAt Sol L a ∧
      (∀ᶠ b in 𝓝 a, homEval b (Sol b) = 0 ∧ Sol b - ζ ∈ (Submodule.span ℂ {ζ})ᗮ) ∧
      (∀ᶠ x : (Fin (N + 1) → ℂ) × C2 in 𝓝 (a, ζ), x.2 - ζ ∈ (Submodule.span ℂ {ζ})ᗮ →
        homEval x.1 x.2 = 0 → x.2 = Sol x.1) ∧
      condNumber a ζ = ENNReal.ofReal (weylNorm a) *
        ⨆ (b : Fin (N + 1) → ℂ) (_ : weylNorm b ≤ 1), ENNReal.ofReal (‖L b‖ / ‖ζ‖) := by
  set D := fderiv ℂ (homEval a) ζ with hDdef
  set d := D (perp ζ) with hddef
  have hn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
  have hnorm : ‖D.comp (Submodule.span ℂ {ζ})ᗮ.subtypeL‖ = ‖d‖ / ‖ζ‖ :=
    norm_comp_subtypeL_orthogonal D hζ
  have hd : d ≠ 0 := fun h ↦
    hD ((ContinuousLinearMap.opNorm_zero_iff _).1 (hnorm.trans (by rw [h, norm_zero, zero_div])))
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · have : homEval a = fun _ ↦ a 0 := by funext; simp [homEval]
      exact absurd (by simp [d, D, this]) hd
    · exact h
  let Φ : (Fin (N + 1) → ℂ) × ℂ → ℂ := fun x ↦ homEval x.1 (ζ + x.2 • perp ζ)
  obtain ⟨f', E, hstrict, hE, hinl, hinr⟩ := exists_hasStrictFDerivAt_line a ζ
  change HasStrictFDerivAt Φ f' (a, 0) at hstrict
  change (f' ∘L .inr ℂ (Fin (N + 1) → ℂ) ℂ) 1 = d at hinr
  have hinr' (s : ℂ) : (f' ∘L .inr ℂ (Fin (N + 1) → ℂ) ℂ) s = s * d := by
    rw [← hinr, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have hinv : (f' ∘L .inr ℂ (Fin (N + 1) → ℂ) ℂ).IsInvertible := by
    refine .of_inverse (g := d⁻¹ • .id ℂ ℂ) ?_ ?_ <;> ext <;>
      simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply,
        ContinuousLinearMap.id_apply, hinr', smul_eq_mul] <;> field_simp
  set ψ := hstrict.implicitFunctionOfProdDomain hinv with hψ
  have hiff := hstrict.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv
  have hψa : ψ a = 0 := hiff.self_of_nhds.1 rfl
  have hΦ0 : Φ (a, 0) = 0 := by simpa [Φ] using hz
  set ψ' := -(f' ∘L .inr ℂ _ ℂ).inverse ∘L (f' ∘L .inl ℂ _ ℂ) with hψ'
  have hψ'b (b : Fin (N + 1) → ℂ) : ψ' b = -homEval b ζ / d := by
    have h := hinv.self_apply_inverse (-(homEval b ζ))
    rw [hinr'] at h
    have : ψ' b = (f' ∘L .inr ℂ _ ℂ).inverse (-(homEval b ζ)) := by
      rw [hψ', hinl]
      simp [hE]
    rw [this, eq_div_iff hd, h]
  refine ⟨fun b ↦ ζ + ψ b • perp ζ, ψ'.smulRight (perp ζ), by simp [hψa], ?_, ?_, ?_, ?_⟩
  · exact ((hstrict.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv).smul_const
      (perp ζ)).const_add ζ
  · filter_upwards [hstrict.eventually_apply_implicitFunctionOfProdDomain hinv] with b hb
    refine ⟨hb.trans hΦ0, ?_⟩
    simpa using Submodule.smul_mem _ _ (perp_mem ζ)
  · have htend : Filter.Tendsto
        (fun x : (Fin (N + 1) → ℂ) × C2 ↦ (x.1, perpCoord ζ (x.2 - ζ)))
        (𝓝 (a, ζ)) (𝓝 (a, 0)) := by
      have hc : Continuous fun x : (Fin (N + 1) → ℂ) × C2 ↦ (x.1, perpCoord ζ (x.2 - ζ)) := by
        unfold perpCoord
        fun_prop
      simpa [perpCoord] using hc.tendsto (a, ζ)
    filter_upwards [htend.eventually hiff] with x hx hmem hx0
    have hw := eq_perpCoord_smul hζ hmem
    have hx2 : ζ + perpCoord ζ (x.2 - ζ) • perp ζ = x.2 := by
      rw [← hw, add_sub_cancel]
    have : ψ x.1 = perpCoord ζ (x.2 - ζ) := hx.1 (by rw [hΦ0]; simpa only [Φ, hx2] using hx0)
    simp only [this, hx2]
  · have hL (b : Fin (N + 1) → ℂ) :
        ‖ψ'.smulRight (perp ζ) b‖ / ‖ζ‖ = ‖homEval b ζ‖ / ‖d‖ := by
      rw [ContinuousLinearMap.smulRight_apply, norm_smul, norm_perp, hψ'b, norm_div, norm_neg,
        mul_div_cancel_right₀ _ hn.ne']
    have hd' : 0 < ‖d‖ := norm_pos_iff.2 hd
    simp only [hL, iSup_norm_homEval hζ hd']
    rw [condNumber, ← hDdef, hnorm, ← ENNReal.ofReal_div_of_pos (div_pos hd' hn),
      ← ENNReal.ofReal_mul (show 0 ≤ weylNorm a from Real.sqrt_nonneg _)]
    congr 1
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
    rw [Nat.add_sub_cancel, pow_succ]
    field_simp

/-- The Weyl norm is invariant under unitary changes of variables. -/
theorem weylNorm_comp_unitary (U : C2 ≃ₗᵢ[ℂ] C2) {a b : Fin (N + 1) → ℂ}
    (hab : ∀ ζ, homEval b ζ = homEval a (U ζ)) : weylNorm b = weylNorm a := by
  obtain ⟨c, hc⟩ := exists_sum_kernel a
  set w : Fin (N + 1) → C2 := fun k ↦ !₂[1, ((k : ℕ) : ℂ)]
  have hb : b = ∑ k, c k • kernel N (U.symm (w k)) := by
    refine eq_of_homEval_eq fun ζ ↦ ?_
    rw [hab]
    conv_lhs => rw [hc]
    simp only [homEval_sum_smul, homEval_kernel]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← U.inner_map_map (U.symm (w k)) ζ, U.apply_symm_apply]
  have h : ((weylNorm b ^ 2 : ℝ) : ℂ) = ((weylNorm a ^ 2 : ℝ) : ℂ) := by
    rw [weylNorm_sq_eq_sum_kernel c _ hb, weylNorm_sq_eq_sum_kernel c w hc]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hab, U.apply_symm_apply]
  exact (pow_left_inj₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).1
    (Complex.ofReal_injective h)

/-- The composition of a homogeneous polynomial with a linear map is a homogeneous polynomial. -/
theorem exists_homEval_comp (U : C2 →ₗ[ℂ] C2) (a : Fin (N + 1) → ℂ) :
    ∃ b : Fin (N + 1) → ℂ, ∀ ζ, homEval b ζ = homEval a (U ζ) := by
  obtain ⟨c, hc⟩ := exists_sum_kernel a
  refine ⟨∑ k : Fin (N + 1), c k • kernel N (U.adjoint !₂[1, ((k : ℕ) : ℂ)]), fun ζ ↦ ?_⟩
  conv_rhs => rw [hc]
  simp only [homEval_sum_smul, homEval_kernel, LinearMap.adjoint_inner_left]

/-! ### The two integrals behind the integral formulas for the Weyl norm -/

/-- The mean of `|∑ cᵢ e^{iθ}|²` over a period is `∑ |cᵢ|²`. -/
theorem integral_norm_sq_sum_exp (c : Fin (N + 1) → ℂ) (t : ℝ) :
    ∫ θ in t..t + 2 * Real.pi, ‖∑ i : Fin (N + 1), c i * Complex.exp (θ * Complex.I) ^ (i : ℕ)‖ ^ 2
      = 2 * Real.pi * ∑ i, ‖c i‖ ^ 2 := by
  have horth (i j : Fin (N + 1)) :
      ∫ θ : ℝ in t..t + 2 * Real.pi, Complex.exp ((((i : ℕ) : ℂ) - (j : ℕ)) * Complex.I * θ) =
        if i = j then 2 * (Real.pi : ℂ) else 0 := by
    split_ifs with h
    · simp [h]
    have h0 : (((i : ℕ) : ℂ) - (j : ℕ)) * Complex.I ≠ 0 := by
      refine mul_ne_zero (sub_ne_zero.2 fun h' ↦ h ?_) Complex.I_ne_zero
      exact Fin.val_injective (Nat.cast_injective h')
    rw [integral_exp_mul_complex h0, div_eq_zero_iff]
    left
    have : (((i : ℕ) : ℂ) - (j : ℕ)) * Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ) =
        (((i : ℕ) : ℂ) - (j : ℕ)) * Complex.I * (t : ℂ) +
          (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self]
  have hpt (θ : ℝ) :
      ((‖∑ i : Fin (N + 1), c i * Complex.exp (θ * Complex.I) ^ (i : ℕ)‖ ^ 2 : ℝ) : ℂ) =
        ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), c i * starRingEnd ℂ (c j) *
          Complex.exp ((((i : ℕ) : ℂ) - (j : ℕ)) * Complex.I * θ) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_pow, ← Complex.exp_conj, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul,
      mul_mul_mul_comm, ← Complex.exp_add]
    congr 2
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp only [hpt]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _]
  simp only [intervalIntegral.integral_const_mul, horth, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Complex.mul_conj']
  ring

/-- The Beta integral `∫₀¹ sⁱ (1-s)^{N-i} ds = 1 / ((N+1) (N choose i))`. -/
theorem integral_pow_mul_one_sub_pow {i : ℕ} (hi : i ≤ N) :
    ∫ s in (0 : ℝ)..1, s ^ i * (1 - s) ^ (N - i) = (((N : ℝ) + 1) * N.choose i)⁻¹ := by
  have h := Complex.betaIntegral_eq_Gamma_mul_div ((i : ℂ) + 1) (((N - i : ℕ) : ℂ) + 1)
    (by simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]; positivity)
    (by simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]; positivity)
  have hsum : (i : ℂ) + 1 + (((N - i : ℕ) : ℂ) + 1) = ((N + 1 : ℕ) : ℂ) + 1 := by
    rw [Nat.cast_sub hi]
    push_cast
    ring
  rw [hsum, Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    Complex.Gamma_nat_eq_factorial, Complex.betaIntegral] at h
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp only [add_sub_cancel_right, Complex.cpow_natCast] at h
  push_cast
  rw [h, Nat.cast_choose ℂ hi, Nat.factorial_succ]
  have h1 : ((N.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N.factorial_ne_zero
  push_cast
  field_simp

/-- The substitution `s = r² / (1 + r²)` in the radial integral. -/
private lemma lintegral_radial {i : ℕ} (hi : i ≤ N) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (2 * i + 1) / (1 + r ^ 2) ^ (N + 2)) =
      ENNReal.ofReal (2 * (((N : ℝ) + 1) * N.choose i))⁻¹ := by
  set s : ℝ → ℝ := fun r ↦ r ^ 2 / (1 + r ^ 2) with hs
  have hden (r : ℝ) : (1 + r ^ 2) ≠ 0 := by positivity
  have hder (r : ℝ) : HasDerivAt s (2 * r / (1 + r ^ 2) ^ 2) r := by
    have h := (hasDerivAt_pow 2 r).div ((hasDerivAt_pow 2 r).const_add 1) (hden r)
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hinj : InjOn s (Ioi 0) := by
    intro x hx y hy h
    simp only [hs, div_eq_div_iff (hden x) (hden y)] at h
    exact (pow_left_inj₀ (le_of_lt hx) (le_of_lt hy) two_ne_zero).1 (by linear_combination h)
  have himg : s '' Ioi 0 = Ioo 0 1 := by
    ext y
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hr' : (0 : ℝ) < r := hr
      refine ⟨by positivity, ?_⟩
      rw [hs, div_lt_one (by positivity)]
      linarith
    · intro hy
      have h1 : 0 < 1 - y := by linarith [hy.2]
      have h2 : 0 < y / (1 - y) := div_pos hy.1 h1
      refine ⟨√(y / (1 - y)), Real.sqrt_pos.2 h2, ?_⟩
      simp only [hs, Real.sq_sqrt h2.le]
      field_simp
      ring
  have hcov := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun r _ ↦ (hder r).hasDerivWithinAt) hinj
    (fun t ↦ ENNReal.ofReal (t ^ i * (1 - t) ^ (N - i)))
  have hbeta : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ i * (1 - t) ^ (N - i)) =
      ENNReal.ofReal (((N : ℝ) + 1) * N.choose i)⁻¹ := by
    rw [← integral_pow_mul_one_sub_pow hi, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, ofReal_integral_eq_lintegral_ofReal]
    · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
    · refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_
      have : 0 ≤ 1 - t := by linarith [ht.2]
      have := ht.1.le
      positivity
  rw [himg, hbeta] at hcov
  have hpt : ∀ r ∈ Ioi (0 : ℝ),
      ENNReal.ofReal |2 * r / (1 + r ^ 2) ^ 2| * ENNReal.ofReal (s r ^ i * (1 - s r) ^ (N - i)) =
        2 * ENNReal.ofReal (r ^ (2 * i + 1) / (1 + r ^ 2) ^ (N + 2)) := by
    intro r hr
    have hr' : (0 : ℝ) < r := hr
    have h1 : 1 - s r = (1 + r ^ 2)⁻¹ := by
      simp only [hs]
      field_simp
      ring
    rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_nonneg (by positivity),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two, h1]
    congr 1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
    simp only [hs, Nat.add_sub_cancel_left, div_pow, inv_pow]
    field_simp
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hpt,
    lintegral_const_mul _ (by fun_prop)] at hcov
  rw [mul_inv, ENNReal.ofReal_mul (by positivity), hcov, ENNReal.ofReal_inv_of_pos two_pos,
    ENNReal.ofReal_ofNat, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
    one_mul]

/-- `|g(z, 1)|² / (1+|z|²)^{N+2}`. -/
private noncomputable def affineIntegrand (a : Fin (N + 1) → ℂ) (z : ℂ) : ℝ :=
  ‖∑ i : Fin (N + 1), a i * z ^ (i : ℕ)‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ (N + 2)

private lemma continuous_affineIntegrand (a : Fin (N + 1) → ℂ) :
    Continuous (affineIntegrand a) := by
  refine Continuous.div (by fun_prop) (by fun_prop) fun z ↦ ?_
  positivity

/-- The integral over the angle, in polar coordinates, of the integrand in the affine chart. -/
private lemma lintegral_angle (a : Fin (N + 1) → ℂ) {r : ℝ} (hr : r ∈ Ioi (0 : ℝ)) :
    ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r •
        ENNReal.ofReal (affineIntegrand a (Complex.polarCoord.symm (r, θ))) =
      ∑ i : Fin (N + 1), ENNReal.ofReal (2 * Real.pi * ‖a i‖ ^ 2) *
        ENNReal.ofReal (r ^ (2 * (i : ℕ) + 1) / (1 + r ^ 2) ^ (N + 2)) := by
  set F := affineIntegrand a with hF
  unfold affineIntegrand at hF
  have hFc : Continuous F := continuous_affineIntegrand a
  have hF0 (z : ℂ) : 0 ≤ F z := by rw [hF]; positivity
  have hr' : (0 : ℝ) < r := hr
  have hpol (θ : ℝ) : Complex.polarCoord.symm (r, θ) = r * Complex.exp (θ * Complex.I) := by
    rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
    push_cast
    ring
  set G : ℝ → ℝ := fun θ ↦ r * F (r * Complex.exp (θ * Complex.I)) with hG
  have hGc : Continuous G := by
    exact continuous_const.mul (hFc.comp (by fun_prop))
  have hG0 (θ : ℝ) : 0 ≤ G θ := mul_nonneg hr'.le (hF0 _)
  have hGI : ∫ θ in Ioo (-Real.pi) Real.pi, G θ = ∑ i : Fin (N + 1),
      2 * Real.pi * ‖a i‖ ^ 2 * (r ^ (2 * (i : ℕ) + 1) / (1 + r ^ 2) ^ (N + 2)) := by
    have hGe (θ : ℝ) : G θ = r / (1 + r ^ 2) ^ (N + 2) *
        ‖∑ i : Fin (N + 1), (a i * (r : ℂ) ^ (i : ℕ)) *
          Complex.exp (θ * Complex.I) ^ (i : ℕ)‖ ^ 2 := by
      simp only [hG, hF, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr'.le,
        Complex.norm_exp_ofReal_mul_I, mul_one, mul_pow, mul_assoc]
      ring
    have h := integral_norm_sq_sum_exp (fun i : Fin (N + 1) ↦ a i * (r : ℂ) ^ (i : ℕ))
      (-Real.pi)
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    simp only [hGe]
    rw [intervalIntegral.integral_const_mul, h, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr'.le]
    ring
  have h1 : ∫⁻ θ in Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal r • ENNReal.ofReal (F (Complex.polarCoord.symm (r, θ))) =
        ENNReal.ofReal (∫ θ in Ioo (-Real.pi) Real.pi, G θ) := by
    rw [ofReal_integral_eq_lintegral_ofReal
      (hGc.integrableOn_Icc.mono_set Ioo_subset_Icc_self) (.of_forall hG0)]
    refine lintegral_congr fun θ ↦ ?_
    rw [smul_eq_mul, hpol, ← ENNReal.ofReal_mul hr'.le]
  rw [h1, hGI, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity]
  exact Finset.sum_congr rfl fun i _ ↦ ENNReal.ofReal_mul (by positivity)

/-- The Weyl norm as an integral over the projective line, in the affine chart `ζ = (z, 1)`, where
the volume form is `dA(z)/(1+|z|²)²`: `‖g‖² = (N+1)/π ∫ |g(ζ)|² / ‖ζ‖^{2N} dV(ζ)`. -/
theorem weylNorm_sq_eq_integral_plane (a : Fin (N + 1) → ℂ) :
    weylNorm a ^ 2 = (N + 1) / Real.pi *
      ∫ z : ℂ, ‖homEval a !₂[z, 1]‖ ^ 2 / ‖(!₂[z, 1] : C2)‖ ^ (2 * N) / (1 + ‖z‖ ^ 2) ^ 2 := by
  set F := affineIntegrand a with hF
  have hFc : Continuous F := continuous_affineIntegrand a
  unfold affineIntegrand at hF
  have hF0 (z : ℂ) : 0 ≤ F z := by rw [hF]; positivity
  have hint : (fun z : ℂ ↦
      ‖homEval a !₂[z, 1]‖ ^ 2 / ‖(!₂[z, 1] : C2)‖ ^ (2 * N) / (1 + ‖z‖ ^ 2) ^ 2) = F := by
    funext z
    have h1 : ‖(!₂[z, 1] : C2)‖ ^ 2 = 1 + ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, add_comm]
    have h2 : homEval a !₂[z, 1] = ∑ i : Fin (N + 1), a i * z ^ (i : ℕ) := by
      simp [homEval]
    rw [pow_mul, h1, h2, div_div, ← pow_add, hF]
  rw [hint]
  have hlin : ∫⁻ z : ℂ, ENNReal.ofReal (F z) =
      ENNReal.ofReal (Real.pi / (N + 1) * weylNorm a ^ 2) := by
    have hm : Measurable fun p : ℝ × ℝ ↦
        ENNReal.ofReal p.1 • ENNReal.ofReal (F (Complex.polarCoord.symm p)) := by
      have : Continuous fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p := by
        simp only [Complex.polarCoord_symm_apply]
        fun_prop
      exact measurable_fst.ennreal_ofReal.smul
        (hFc.comp this).measurable.ennreal_ofReal
    have hang (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) := lintegral_angle a hr
    rw [← Complex.lintegral_comp_polarCoord_symm, polarCoord_target,
      Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hm.aemeasurable,
      setLIntegral_congr_fun measurableSet_Ioi hang,
      lintegral_finsetSum _ fun i _ ↦ by fun_prop, weylNorm_sq, Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (i : ℕ) ≤ N := by omega
    rw [lintegral_const_mul _ (by fun_prop), lintegral_radial hi,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have : (N.choose i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hi).ne'
    field_simp
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hF0) hFc.aestronglyMeasurable, hlin,
    ENNReal.toReal_ofReal (by positivity)]
  field_simp

end OptimalCondition
