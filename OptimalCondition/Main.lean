/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalCondition.Atomization
public import OptimalCondition.Energy

/-!
# The polynomials with optimal condition number (Lemma 1.7, Theorem 1.8)
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal Polynomial

namespace OptimalCondition

/-- The number `M = ⌊√(N/4)⌋` of Lemma 1.7. -/
@[expose] noncomputable def explicitM (N : ℕ) : ℕ := ⌊√((N : ℝ) / 4)⌋₊

/-- The integers `r_j = 4j - 1`, `j < M`, and `r_M = N - 4M² + 6M - 2` of Lemma 1.7. -/
@[expose] noncomputable def explicitR (N j : ℕ) : ℕ :=
  if j < explicitM N then 4 * j - 1 else N + 6 * explicitM N - 2 - 4 * explicitM N ^ 2

/-- **Lemma 1.7.** The constants are `C₁ = 1` and `C₂ = 16`. -/
theorem lemma1_7 {N : ℕ} (hN : 16 ≤ N) :
    2 ≤ explicitM N ∧ Admissible 1 16 N (explicitM N) (explicitR N) ∧
      (explicitR N (explicitM N) : ℤ) =
        N - 2 * ∑ j ∈ Finset.Icc 1 (explicitM N - 1), (explicitR N j : ℤ) := by
  set M := explicitM N
  have h4 : (0 : ℝ) ≤ N / 4 := by positivity
  have hlow : 4 * M ^ 2 ≤ N := by
    have h1 : (M : ℝ) ≤ √((N : ℝ) / 4) := Nat.floor_le (Real.sqrt_nonneg _)
    have h2 := pow_le_pow_left₀ (Nat.cast_nonneg M) h1 2
    rw [Real.sq_sqrt h4] at h2
    exact_mod_cast (by linarith : (4 : ℝ) * (M : ℝ) ^ 2 ≤ N)
  have hup : N < 4 * (M + 1) ^ 2 := by
    have h1 : √((N : ℝ) / 4) < M + 1 := Nat.lt_floor_add_one _
    have h2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
    rw [Real.sq_sqrt h4] at h2
    exact_mod_cast (by linarith : (N : ℝ) < 4 * ((M : ℝ) + 1) ^ 2)
  have hM : 2 ≤ M := by
    refine Nat.le_floor ?_
    refine Real.le_sqrt_of_sq_le ?_
    have : (16 : ℝ) ≤ N := by exact_mod_cast hN
    norm_num
    linarith
  have hlt : ∀ j < M, explicitR N j = 4 * j - 1 := fun j hj ↦ ite_eq_left hj
  have hMR : explicitR N M = N + 6 * M - 2 - 4 * M ^ 2 := ite_eq_right (lt_irrefl M)
  have hsum : ∀ n < M, ∑ j ∈ Finset.Icc 1 n, (explicitR N j : ℤ) = n * (2 * n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      rw [Finset.sum_Icc_succ_top (by omega), ih (by omega), hlt _ hn,
        Nat.cast_sub (by omega)]
      push_cast
      ring
  have hrM : (explicitR N M : ℤ) =
      N - 2 * ∑ j ∈ Finset.Icc 1 (M - 1), (explicitR N j : ℤ) := by
    rw [hsum (M - 1) (by omega), hMR, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
      Nat.cast_sub (by omega : 1 ≤ M)]
    push_cast
    ring
  have hsq : 4 * (M + 1) ^ 2 = 4 * M ^ 2 + 8 * M + 4 := by ring
  refine ⟨hM, ⟨by omega, ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩, hrM⟩
  · have : (N : ℤ) = explicitR N M + 2 * ∑ j ∈ Finset.Icc 1 (M - 1), (explicitR N j : ℤ) := by
      rw [hrM]; ring
    exact_mod_cast this
  · rw [Finset.mem_Icc] at hj
    rw [one_mul, Nat.cast_le]
    rcases hj.2.lt_or_eq with h | rfl
    · rw [hlt j h]; omega
    · rw [hMR]; omega
  · rw [Finset.mem_Icc] at hj
    have : explicitR N j ≤ 16 * j := by
      rcases hj.2.lt_or_eq with h | rfl
      · rw [hlt j h]; omega
      · rw [hMR]; omega
    exact_mod_cast this

/-- There is an admissible family, defined for all `N ≥ 1`. -/
theorem exists_isAdmissibleFamily : ∃ (M : ℕ → ℕ) (r : ℕ → ℕ → ℕ), IsAdmissibleFamily M r := by
  refine ⟨fun N ↦ if N < 16 then 1 else explicitM N,
    fun N ↦ if N < 16 then fun _ ↦ N else explicitR N, 1, 16, one_pos, by norm_num,
    fun N hN ↦ ?_⟩
  by_cases h : N < 16
  · simp only [ite_eq_left h]
    refine ⟨le_rfl, by simp, fun j hj ↦ ?_, fun j hj ↦ ?_⟩ <;>
      obtain rfl : j = 1 := by simpa using hj
    · simpa using hN
    · simpa using h.le
  · simp only [ite_eq_right h]
    exact (lemma1_7 (not_lt.1 h)).2.1

/-- The inverse of the stereographic projection. -/
private noncomputable def zof (v : E3) : ℂ :=
  ((v 0 : ℂ) + v 1 * Complex.I) / ((1 - v 2 : ℝ) : ℂ)

private lemma rho_neg (h : ℝ) : rho (-h) = (rho h)⁻¹ := by
  rw [rho, rho, ← Real.sqrt_inv, inv_div]
  ring_nf

private lemma rho_pos {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) : 0 < rho h :=
  Real.sqrt_pos.2 (div_pos (by linarith [hh.2]) (by linarith [hh.1]))

private lemma zof_gamma {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) (θ : ℝ) :
    zof (gamma h θ) = rho (-h) * Complex.exp (θ * Complex.I) := by
  have h1 : 0 < 1 - h := by linarith [hh.2]
  have : 0 < 1 + h := by linarith [hh.1]
  have hρ : √(1 - h ^ 2) / (1 - h) = rho (-h) := by
    rw [rho, show (1 - -h) / (1 + -h) = (1 - h ^ 2) / (1 - h) ^ 2 by
        rw [div_eq_div_iff (by linarith) (by positivity)]; ring,
      Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq h1.le]
  have h0 : ((1 - h : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  rw [← hρ, zof, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [gamma, Matrix.cons_val]
  push_cast at h0 ⊢
  field_simp

/-- The factor of the polynomial which vanishes at the points of one parallel. -/
private noncomputable def circlePoly (h : ℝ) (n : ℕ) : ℂ[X] :=
  ∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C (zof (gamma h (0 + 2 * Real.pi * i / n))))

private lemma circlePoly_eq {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) {n : ℕ} (hn : 0 < n) :
    circlePoly h n = Polynomial.X ^ n - Polynomial.C ((rho (-h) : ℂ) ^ n) := by
  rw [X_pow_sub_C_eq_prod (Complex.isPrimitiveRoot_exp n hn.ne') hn rfl]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [zof_gamma hh, ← Complex.exp_natCast_mul, mul_comm (rho (-h) : ℂ)]
  congr 4
  push_cast
  ring

private lemma circlePoly_zero {n : ℕ} (hn : 0 < n) : circlePoly 0 n = Polynomial.X ^ n - 1 := by
  rw [circlePoly_eq (by norm_num) hn]
  simp [rho]

private lemma circlePoly_mul_neg {h : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) (n : ℕ) :
    circlePoly h n * circlePoly (-h) n = pairFactor n (rho h) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [circlePoly, pairFactor]
  have hh' : -h ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hh.2], by linarith [hh.1]⟩
  rw [pairFactor, ite_eq_right hn.ne', circlePoly_eq hh hn, circlePoly_eq hh' hn, neg_neg,
    rho_neg, mul_comm]
  push_cast
  rw [inv_pow, one_div]

/-- A product over `1, …, 2n+1` grouped in pairs around the middle. -/
private lemma prod_Icc_odd {G : Type*} [CommMonoid G] (f : ℕ → G) (n : ℕ) :
    ∏ j ∈ Finset.Icc 1 (2 * n + 1), f j =
      f (n + 1) * ∏ j ∈ Finset.Icc 1 n, f j * f (2 * n + 2 - j) := by
  simp only [← Finset.Ico_add_one_right_eq_Icc]
  rw [Finset.prod_mul_distrib, Finset.prod_Ico_reflect f 1 (by omega),
    ← Finset.prod_Ico_consecutive f (by omega : 1 ≤ n + 1) (by omega : n + 1 ≤ 2 * n + 1 + 1),
    Finset.prod_eq_prod_Ico_succ_bot (by omega : n + 1 < 2 * n + 1 + 1),
    show 2 * n + 2 + 1 - (n + 1) = n + 1 + 1 by omega,
    show 2 * n + 2 + 1 - 1 = 2 * n + 1 + 1 by omega]
  exact mul_left_comm _ _ _

/-- A product over `1, …, 2n` grouped in pairs. -/
private lemma prod_Icc_even {G : Type*} [CommMonoid G] (f : ℕ → G) (n : ℕ) :
    ∏ j ∈ Finset.Icc 1 (2 * n), f j = ∏ j ∈ Finset.Icc 1 n, f j * f (2 * n + 1 - j) := by
  simp only [← Finset.Ico_add_one_right_eq_Icc]
  rw [Finset.prod_mul_distrib, Finset.prod_Ico_reflect f 1 (by omega),
    show 2 * n + 1 + 1 - (n + 1) = n + 1 by omega,
    show 2 * n + 1 + 1 - 1 = 2 * n + 1 by omega,
    Finset.prod_Ico_consecutive f (by omega : 1 ≤ n + 1) (by omega : n + 1 ≤ 2 * n + 1)]

private lemma prod_points_eq {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) {N M : ℕ} {r : ℕ → ℕ}
    (h : Admissible C₁ C₂ N M r) :
    ∏ q ∈ points N M r 0 0, (Polynomial.X - Polynomial.C (zof q)) =
      (∏ j ∈ Finset.Icc 1 (2 * M - 1), circlePoly (heighth N (symmR M r) j) (nMid M r j)) *
        ∏ j ∈ Finset.Icc 1 (2 * M - 2), circlePoly (heightH N (symmR M r) j) (nEdge M r j) := by
  have := h.sum_points hC₁ 0 0
    (fun q ↦ Additive.ofMul (Polynomial.X - Polynomial.C (zof q)))
  simpa only [← ofMul_prod, ← ofMul_mul, Additive.ofMul.injective.eq_iff, Pi.zero_apply,
    circlePoly] using this

private lemma optPoly_eq_prod {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) {N M : ℕ} {r : ℕ → ℕ}
    (h : Admissible C₁ C₂ N M r) :
    optPoly N M r = ∏ q ∈ points N M r 0 0, (Polynomial.X - Polynomial.C (zof q)) := by
  have hN : 1 ≤ N := h.one_le_card hC₁
  have hr : ∀ j ∈ Finset.Icc 1 M, 0 < r j := fun j hj ↦ by
    have h1 : (0 : ℝ) < C₁ * j := mul_pos hC₁ (by exact_mod_cast (Finset.mem_Icc.1 hj).1)
    exact_mod_cast h1.trans_le (h.le_r j hj)
  rw [prod_points_eq hC₁ h]
  by_cases hM : M = 1
  · subst hM
    have hr1 : r 1 = N := by simpa using h.sum_eq.symm
    have h1 : heighth N (symmR 1 r) 1 = 0 := by
      have : (N : ℝ) ≠ 0 := by positivity
      simp [heighth, symmR, hr1, this]
    have h2 : nMid 1 r 1 = N := by simp [nMid, sixth, symmR, hr1]
    simp [optPoly, h1, h2, circlePoly_zero hN]
  have hM2 : 2 ≤ M := by have := h.one_le; omega
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
  have e1 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
  have e2 : 2 * (n + 1) - 2 = 2 * n := by omega
  have hsymm : ∀ j ≤ n + 1, symmR (n + 1) r j = r j := fun j hj ↦ ite_eq_left hj
  have hmid : ∀ j ∈ Finset.Icc 1 n, circlePoly (heighth N (symmR (n + 1) r) j)
        (nMid (n + 1) r j) * circlePoly (heighth N (symmR (n + 1) r) (2 * n + 2 - j))
        (nMid (n + 1) r (2 * n + 2 - j)) =
      pairFactor (nMid (n + 1) r j) (rho (heighth N r j)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hmem := h.heighth_mem hC₁ hj.1 (by omega : j ≤ 2 * (n + 1) - 1)
    rw [show 2 * n + 2 - j = 2 * (n + 1) - j by omega,
      h.heighth_symm hC₁ hj.1 (by omega), nMid_symm r hj.1 (by omega),
      circlePoly_mul_neg hmem, heighth_symmR N r (by omega)]
  have hedge : ∀ j ∈ Finset.Icc 1 n, circlePoly (heightH N (symmR (n + 1) r) j)
        (nEdge (n + 1) r j) * circlePoly (heightH N (symmR (n + 1) r) (2 * n + 1 - j))
        (nEdge (n + 1) r (2 * n + 1 - j)) =
      pairFactor (nEdge (n + 1) r j) (rho (heightH N r j)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hmem := h.heightH_mem hC₁ hj.1 (by omega : j ≤ 2 * (n + 1) - 2)
    rw [show 2 * n + 1 - j = 2 * (n + 1) - 1 - j by omega,
      h.heightH_symm hC₁ (by omega), nEdge_symm r hj.1 (by omega),
      circlePoly_mul_neg hmem, heightH_symmR N r (by omega)]
  have h0 : heighth N (symmR (n + 1) r) (n + 1) = 0 := by
    have := h.heighth_symm hC₁ (j := n + 1) (by omega) (by omega)
    rw [show 2 * (n + 1) - (n + 1) = n + 1 by omega] at this
    linarith
  have hsix : ∀ j, 2 ≤ j → j ≤ n + 1 → sixth (n + 1) r j = r j / 6 := fun j h1 h2 ↦ by
    rw [sixth, ite_eq_right (by omega), hsymm j h2]
  have hmid1 : nMid (n + 1) r 1 = r 1 := by simp [nMid, sixth, symmR]
  have hmidj : ∀ j, 2 ≤ j → j ≤ n + 1 → nMid (n + 1) r j = 4 * (r j / 6) + r j % 6 := by
    intro j h1 h2
    rw [nMid, hsix j h1 h2, hsymm j h2]
    omega
  have hedge1 : nEdge (n + 1) r 1 = r 2 / 6 := by
    rw [nEdge, hsix (1 + 1) (by omega) (by omega)]
    simp [sixth]
  have hedgej : ∀ j, 2 ≤ j → j ≤ n → nEdge (n + 1) r j = r j / 6 + r (j + 1) / 6 := by
    intro j h1 h2
    rw [nEdge, hsix j h1 (by omega), hsix (j + 1) (by omega) (by omega)]
  have hpos : 0 < nMid (n + 1) r (n + 1) := by
    have := hr (n + 1) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
    rw [hmidj _ hM2 le_rfl]
    omega
  rw [e1, e2, prod_Icc_odd, prod_Icc_even, Finset.prod_congr rfl hmid,
    Finset.prod_congr rfl hedge, h0, circlePoly_zero hpos,
    ← Finset.insert_Icc_add_one_left_eq_Icc (by omega : 1 ≤ n),
    Finset.prod_insert (by simp), Finset.prod_insert (by simp), optPoly, ite_eq_right hM,
    hmidj _ hM2 le_rfl, hmid1, hedge1, Nat.add_sub_cancel]
  have p1 : ∏ j ∈ Finset.Icc (1 + 1) n, pairFactor (nMid (n + 1) r j) (rho (heighth N r j)) =
      ∏ j ∈ Finset.Icc 2 n, pairFactor (4 * (r j / 6) + r j % 6) (rho (heighth N r j)) :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      rw [hmidj j hj.1 (by omega)]
  have p2 : ∏ j ∈ Finset.Icc (1 + 1) n, pairFactor (nEdge (n + 1) r j) (rho (heightH N r j)) =
      ∏ j ∈ Finset.Icc 2 n, pairFactor (r j / 6 + r (j + 1) / 6) (rho (heightH N r j)) :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      rw [hedgej j hj.1 hj.2]
  rw [p1, p2]
  ring

/-- The points of `𝒫_N` with longitudes zero are the images of their preimages. -/
private lemma stereo_zof {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) {N M : ℕ} {r : ℕ → ℕ}
    (h : Admissible C₁ C₂ N M r) {q : E3} (hq : q ∈ points N M r 0 0) :
    (stereo (zof q) : E3) = q := by
  have hn := h.norm_of_mem_points hC₁ hq
  have h2 : q 2 ≠ 1 := by
    have key : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ θ : ℝ, gamma x θ = q → q 2 ≠ 1 := by
      intro x hx θ e
      rw [← e]
      simpa [gamma] using hx.2.ne
    simp only [points, circlePts, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_Icc] at hq
    rcases hq with ⟨j, hj, i, -, e⟩ | ⟨j, hj, i, -, e⟩
    · exact key _ (h.heighth_mem hC₁ hj.1 hj.2) _ e
    · exact key _ (h.heightH_mem hC₁ hj.1 hj.2) _ e
  exact congrArg Subtype.val (exists_stereo_eq ⟨q, mem_sphere_zero_iff_norm.2 hn⟩ h2)

/-- The polynomial `P_N` has degree `N`. -/
theorem Admissible.natDegree_optPoly {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) {N M : ℕ} {r : ℕ → ℕ}
    (h : Admissible C₁ C₂ N M r) : (optPoly N M r).natDegree = N := by
  rw [optPoly_eq_prod hC₁ h, Polynomial.natDegree_finsetProd_X_sub_C_eq_card,
    h.card_points hC₁]

/-- The zeros of `P_N` are simple, and correspond to the set `𝒫_N` where the first point of each
parallel has longitude zero. -/
theorem Admissible.optPoly_roots {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) {N M : ℕ} {r : ℕ → ℕ}
    (h : Admissible C₁ C₂ N M r) : (optPoly N M r).roots.Nodup ∧
      ((optPoly N M r).roots.map fun z ↦ (stereo z : E3)) = (points N M r 0 0).val := by
  have hroots : (optPoly N M r).roots = (points N M r 0 0).val.map zof := by
    rw [optPoly_eq_prod hC₁ h, ← Polynomial.roots_multiset_prod_X_sub_C
      ((points N M r 0 0).val.map zof), Multiset.map_map]
    rfl
  rw [hroots]
  refine ⟨Multiset.Nodup.map_on (fun a ha b hb e ↦ ?_) (points N M r 0 0).nodup, ?_⟩
  · rw [← stereo_zof hC₁ h ha, ← stereo_zof hC₁ h hb, e]
  · rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id (points N M r 0 0).val]
    exact Multiset.map_congr rfl fun q hq ↦ stereo_zof hC₁ h hq

/-- The product over the other points, for an enumeration of a finite set. -/
private lemma prod_ne_enum {N : ℕ} {s : Finset E3} (e : Fin N ≃ s) (i : Fin N) (g : E3 → ℝ) :
    ∏ j with j ≠ i, g (e j) = ∏ q ∈ s with q ≠ (e i : E3), g q := by
  refine Finset.prod_bij (fun j _ ↦ (e j : E3)) (fun j hj ↦ ?_) (fun a _ b _ hab ↦ ?_)
    (fun q hq ↦ ?_) fun _ _ ↦ rfl
  · rw [Finset.mem_filter] at hj ⊢
    exact ⟨(e j).property, fun h ↦ hj.2 (e.injective (Subtype.ext h))⟩
  · exact e.injective (Subtype.ext hab)
  · rw [Finset.mem_filter] at hq
    refine ⟨e.symm ⟨q, hq.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h ↦ hq.2 ?_⟩, by simp⟩
    rw [← h, Equiv.apply_symm_apply]

/-- **Theorem 1.8**, for one `N`: the constant depends only on the constants of the admissible
integers. -/
theorem theorem1_8_uniform {C₁ : ℝ} (hC₁ : 0 < C₁) (C₂ : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ (N M : ℕ) (r : ℕ → ℕ), Admissible C₁ C₂ N M r →
      muNorm (optPoly N M r) ≤ ENNReal.ofReal (C * √N) := by
  obtain ⟨K, hK, hprod⟩ := theorem1_11_prod hC₁ C₂
  obtain ⟨K', hK', h10⟩ := theorem1_11 hC₁ C₂
  obtain ⟨K2, hK2, h12⟩ := remark1_12 hC₁ C₂
  refine ⟨K' * √(K * K2), by positivity, fun N M r h ↦ ?_⟩
  have hN : 1 ≤ N := h.one_le_card hC₁
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsN : 0 < √N := Real.sqrt_pos.2 hNpos
  set s := points N M r 0 0 with hs
  set e : Fin N ≃ s := (s.equivFinOfCardEq (h.card_points hC₁ 0 0)).symm
  set z : Fin N → ℂ := fun i ↦ zof (e i)
  have hst : ∀ i, (stereo (z i) : E3) = e i := fun i ↦ stereo_zof hC₁ h (e i).property
  have hP : optPoly N M r = ∏ j, (Polynomial.X - Polynomial.C (z j)) := by
    rw [optPoly_eq_prod hC₁ h, ← hs, ← Finset.prod_coe_sort s]
    exact (Fintype.prod_equiv e _ _ fun _ ↦ rfl).symm
  rw [hP, muNorm_prod]
  refine iSup_le fun i ↦ ?_
  simp only [hst]
  rw [prod_ne_enum e i fun q ↦ ‖(e i : E3) - q‖]
  set S := ∏ q ∈ s with q ≠ (e i : E3), ‖(e i : E3) - q‖ with hS
  set R := ∫ p : S2, ∏ j, ‖(p : E3) - e j‖ ^ 2 ∂sigma
  set E := Real.exp (-kappa * N) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hE2 : Real.exp (-2 * kappa * N) = E ^ 2 := by
    rw [sq, hE, ← Real.exp_add]
    ring_nf
  have hR : R ≤ K * K' ^ 2 * E ^ 2 := by
    have hpt : ∀ p : S2, ∏ j, ‖(p : E3) - e j‖ ^ 2 ≤ K * K' ^ 2 * E ^ 2 := by
      intro p
      have h1 : ∏ j, ‖(p : E3) - e j‖ ^ 2 = ∏ q ∈ s, ‖(p : E3) - q‖ ^ 2 := by
        rw [← Finset.prod_coe_sort s]
        exact Fintype.prod_equiv e _ _ fun _ ↦ rfl
      rw [h1]
      refine (hprod N M r 0 0 h p).2.trans ?_
      have h2 := (h10 N M r 0 0 h p).1
      have h3 := pow_le_pow_left₀ (mul_nonneg hsN.le infDist_nonneg) h2 2
      rw [mul_pow, Real.sq_sqrt hNpos.le] at h3
      rw [hE2, mul_assoc K, mul_assoc (E ^ 2), mul_comm (K' ^ 2) (E ^ 2), ← hs]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (sq_nonneg E)) hK.le
    have hc : Continuous fun p : S2 ↦ ∏ j, ‖(p : E3) - e j‖ ^ 2 := by fun_prop
    refine (integral_mono
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const _) hpt).trans_eq ?_
    simp
  have hSlow : K2⁻¹ * (E ^ 2 * N) ≤ S ^ 2 := by
    rw [← hE2, hS, ← Finset.prod_pow]
    exact (h12 N M r 0 0 h _ (e i).property).1
  have hS0 : 0 < S := by
    refine Finset.prod_pos fun q hq ↦ norm_pos_iff.2 (sub_ne_zero.2 ?_)
    exact (Finset.mem_filter.1 hq).2.symm
  rw [← ENNReal.ofReal_div_of_pos hS0]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ hS0]
  have h1 : √R ≤ √K * K' * E := by
    refine (Real.sqrt_le_sqrt hR).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hK.le, Real.sqrt_sq hK'.le,
      Real.sqrt_sq hE0.le]
  have h2 : E * √N ≤ √K2 * S := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hNpos.le, Real.sq_sqrt hK2.le]
    exact (inv_mul_le_iff₀ hK2).1 hSlow
  have h3 : √(N * (N + 1)) ≤ 2 * (√N * √N) := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    rw [Real.mul_self_sqrt hNpos.le, Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith⟩
  calc 1 / 2 * √(N * (N + 1)) * √R
      ≤ 1 / 2 * (2 * (√N * √N)) * (√K * K' * E) := by gcongr
    _ = √K * K' * √N * (E * √N) := by ring
    _ ≤ √K * K' * √N * (√K2 * S) := by gcongr
    _ = K' * √(K * K2) * √N * S := by
      rw [Real.sqrt_mul hK.le]; ring

/-- **Theorem 1.8.** -/
theorem theorem1_8 {M : ℕ → ℕ} {r : ℕ → ℕ → ℕ} (h : IsAdmissibleFamily M r) :
    ∃ C : ℝ, 0 < C ∧ ∀ N ≥ 1, (optPoly N (M N) (r N)).natDegree = N ∧
      muNorm (optPoly N (M N) (r N)) ≤ ENNReal.ofReal (C * √N) := by
  obtain ⟨C₁, C₂, hC₁, -, hA⟩ := h
  obtain ⟨C, hC, hmain⟩ := theorem1_8_uniform hC₁ C₂
  exact ⟨C, hC, fun N hN ↦ ⟨(hA N hN).natDegree_optPoly hC₁, hmain _ _ _ (hA N hN)⟩⟩

/-- **Problem 1.2** (Remark 1.9): an explicit family of polynomials with `μ_norm(P_N) ≤ N` for all
large `N`. -/
theorem problem1_2 : ∃ N₀ : ℕ, ∀ N ≥ N₀,
    (optPoly N (explicitM N) (explicitR N)).natDegree = N ∧
      muNorm (optPoly N (explicitM N) (explicitR N)) ≤ N := by
  obtain ⟨C, -, hmain⟩ := theorem1_8_uniform one_pos 16
  refine ⟨max 16 ⌈C ^ 2⌉₊, fun N hN ↦ ?_⟩
  have hA := (lemma1_7 (le_of_max_le_left hN)).2.1
  refine ⟨hA.natDegree_optPoly one_pos, (hmain _ _ _ hA).trans ?_⟩
  rw [← ENNReal.ofReal_natCast N]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : C ^ 2 ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hN)
  have h2 : C ≤ √N := Real.le_sqrt_of_sq_le h1
  exact (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt (Nat.cast_nonneg N))

/-- The first terms of (8): `ℰ_N = κN² - ½ N log N + O(N)`. The upper bound comes from the
sets `𝒫_N`. -/
theorem abs_minEnergy_sub_le : ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ,
    |minEnergy N - (kappa * N ^ 2 - N / 2 * Real.log N)| ≤ K * N := by
  obtain ⟨M, r, C₁, C₂, hC₁, -, hA⟩ := exists_isAdmissibleFamily
  obtain ⟨K, hK, h12⟩ := remark1_12 hC₁ C₂
  refine ⟨max |Real.log K| 1, lt_max_of_lt_right one_pos, fun N ↦ ?_⟩
  have hlow := minEnergy_ge N
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h0 := minEnergy_le (N := 0) Fin.elim0 fun a ↦ a.elim0
    simp only [logEnergy, Finset.univ_eq_empty, Finset.sum_empty] at h0
    simp only [CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_div, Real.log_zero, sub_zero] at hlow ⊢
    rw [le_antisymm h0 hlow, abs_zero]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h := hA N hN
  set s := points N (M N) (r N) 0 0 with hs
  set e : Fin N ≃ s := (s.equivFinOfCardEq (h.card_points hC₁ 0 0)).symm
  set x : Fin N → S2 := fun i ↦
    ⟨e i, mem_sphere_zero_iff_norm.2 (h.norm_of_mem_points hC₁ (e i).property)⟩
  have hxinj : Function.Injective x := fun a b hab ↦
    e.injective (Subtype.ext (congrArg (fun y : S2 ↦ (y : E3)) hab))
  have hterm : ∀ i, ∑ j with j ≠ i, Real.log (1 / dist (x i) (x j)) ≤
      Real.log K / 2 + kappa * N - Real.log N / 2 := by
    intro i
    have h1 : ∑ j with j ≠ i, Real.log (1 / dist (x i) (x j)) =
        -Real.log (∏ j with j ≠ i, ‖(e i : E3) - e j‖) := by
      rw [Real.log_prod, ← Finset.sum_neg_distrib]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [one_div, Real.log_inv, Subtype.dist_eq, dist_eq_norm]
      · intro j hj
        refine norm_ne_zero_iff.2 (sub_ne_zero.2 fun h ↦ ?_)
        exact (Finset.mem_filter.1 hj).2 (e.injective (Subtype.ext h)).symm
    rw [h1, prod_ne_enum e i fun q ↦ ‖(e i : E3) - q‖]
    have h2 := (h12 N (M N) (r N) 0 0 h _ (e i).property).1
    rw [Finset.prod_pow] at h2
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hNpos.ne',
      Real.log_inv, Real.log_exp, Real.log_pow, ← hs] at h3
    push_cast at h3
    linarith
  have hE : logEnergy x ≤ N * (Real.log K / 2 + kappa * N - Real.log N / 2) :=
    (Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ hterm i).trans_eq (by simp)
  have hup := (minEnergy_le x hxinj).trans hE
  have h1 := mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (le_max_left |Real.log K| 1)) hNpos.le
  have h2 := mul_le_mul_of_nonneg_left (le_max_right |Real.log K| 1) hNpos.le
  have := mul_nonneg hNpos.le (le_trans zero_le_one (le_max_right |Real.log K| 1))
  rw [abs_le]
  constructor <;> nlinarith

end OptimalCondition
