/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

import OptimalCondition.BandsToParallels
import OptimalCondition.Near
public import OptimalCondition.Far

/-!
# Atomization of the logarithmic potential (Theorem 1.11)

The estimate of `∑ log |p - q|` over the points `q` of `𝒫_N` other than a closest one
(`sum_log_erase_closest`), and from it (10), (11) and Remark 1.12. It is obtained by adding the
estimates of the parallels far from `p` (Lemma 6.5) and near `p` (Lemmas 6.3, 6.4) and the
comparison of Proposition 6.1.

For fixed constants `C₁, C₂` of the admissible integers all the estimates are uniform in `N`, in
the integers, and in the longitudes of the points of each parallel.
-/

public section

open MeasureTheory Set Metric

namespace OptimalCondition

/-- The claim for a parallel which does not contain the closest point `q₀`. -/
private lemma abs_sum_log_sub_le {K c : ℝ} (hK : 0 < K) (hc : 0 < c) :
    ∃ K' : ℝ, 0 < K' ∧ ∀ (N A : ℕ) (h α : ℝ) (p : S2) (q₀ : E3), 1 ≤ N → h ∈ Ioo (-1 : ℝ) 1 →
    (A ≠ 0 → √N * √(1 - h ^ 2) ≤ K * A ∧ A ≤ K * (√N * √(1 - h ^ 2))) →
    (∀ i < A, c / √N ≤ ‖gamma h (α + 2 * Real.pi * i / A) - q₀‖) →
    (∀ i < A, ‖(p : E3) - q₀‖ ≤ ‖(p : E3) - gamma h (α + 2 * Real.pi * i / A)‖) →
    |∑ i ∈ Finset.range A, Real.log ‖(p : E3) - gamma h (α + 2 * Real.pi * i / A)‖ -
      A * meanLog p h| ≤ K' := by
  obtain ⟨K4, hK4, h4⟩ := lemma6_4 hK one_pos
  obtain ⟨K3, hK3, h3⟩ := lemma6_3 (lt_max_of_lt_left hK : 0 < max K 1)
  set B := |Real.log (c / 2)| + |Real.log (1 + Real.pi * K)|
  refine ⟨K4 + K3 + B, by positivity, fun N A h α p q₀ hN hh hcard hsep hclose ↦ ?_⟩
  have hB : 0 ≤ B := by positivity
  rcases Nat.eq_zero_or_pos A with rfl | hA
  · simp only [Finset.range_zero, Finset.sum_empty, CharP.cast_eq_zero, zero_mul, sub_self,
      abs_zero]
    positivity
  obtain ⟨hlow, hup⟩ := hcard hA.ne'
  have hsN : 0 < √N := Real.sqrt_pos.2 (by exact_mod_cast hN)
  by_cases hfar : ∀ θ, 1 / √N ≤ ‖(p : E3) - gamma h θ‖
  · have := h4 N A h α p hN hA hh hlow hfar
    linarith
  simp only [not_forall, not_le] at hfar
  obtain ⟨θ, hθ⟩ := hfar
  set g : ℕ → E3 := fun i ↦ gamma h (α + 2 * Real.pi * i / A) with hg
  obtain ⟨i₁, hi₁, hmin⟩ := Finset.exists_min_image (Finset.range A)
    (fun i ↦ ‖(p : E3) - g i‖) (Finset.nonempty_range_iff.2 hA.ne')
  rw [Finset.mem_range] at hi₁
  have hIcc : h ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hh
  have hnear : ∃ θ, ‖(p : E3) - gamma h θ‖ ≤ max K 1 / √N :=
    ⟨θ, hθ.le.trans (div_le_div_of_nonneg_right (le_max_right _ _) hsN.le)⟩
  have h63 := h3 N A h α p i₁ hIcc
    (hlow.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg A)))
    (hup.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    hnear hi₁ fun i hi ↦ hmin i (Finset.mem_range.2 hi)
  set t := ‖(p : E3) - g i₁‖ with ht
  have htlow : c / √N ≤ 2 * t := by
    have h1 := hsep i₁ hi₁
    have h2 := hclose i₁ hi₁
    have h3 : ‖g i₁ - q₀‖ ≤ t + ‖(p : E3) - q₀‖ := by
      rw [ht, norm_sub_rev (p : E3) (g i₁)]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    simp only [hg, ht] at h1 h2 h3 ⊢
    linarith
  have htpos : 0 < t := by
    have : 0 < c / √N := div_pos hc hsN
    linarith
  have htup : t ≤ (1 + Real.pi * K) / √N := by
    obtain ⟨i, hi, hle⟩ := exists_norm_gamma_sub_le hIcc (Nat.one_le_iff_ne_zero.2 hA.ne') α θ
    have h1 : √(1 - h ^ 2) * Real.pi / A ≤ Real.pi * K / √N := by
      rw [div_le_div_iff₀ (by exact_mod_cast hA) hsN]
      have := mul_le_mul_of_nonneg_left hlow Real.pi_pos.le
      linarith
    calc t ≤ ‖(p : E3) - g i‖ := hmin i (Finset.mem_range.2 hi)
      _ ≤ ‖(p : E3) - gamma h θ‖ + ‖gamma h θ - g i‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 1 / √N + Real.pi * K / √N := add_le_add hθ.le (hle.trans h1)
      _ = (1 + Real.pi * K) / √N := by ring
  have hlog : |Real.log t + Real.log √N| ≤ B := by
    rw [← Real.log_mul htpos.ne' hsN.ne']
    have h1 : c / 2 ≤ t * √N := by
      rw [div_le_iff₀ hsN] at htlow
      linarith
    have h2 : t * √N ≤ 1 + Real.pi * K := (le_div_iff₀ hsN).1 htup
    have h3 := Real.log_le_log (half_pos hc) h1
    have h4 := Real.log_le_log (mul_pos htpos hsN) h2
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log (c / 2)), abs_nonneg (Real.log (1 + Real.pi * K))]
    · linarith [le_abs_self (Real.log (1 + Real.pi * K)), abs_nonneg (Real.log (c / 2))]
  have hsplit := Finset.add_sum_erase (Finset.range A) (fun i ↦ Real.log ‖(p : E3) - g i‖)
    (Finset.mem_range.2 hi₁)
  rw [← ht] at hsplit
  simp only [hg] at hsplit h63
  rw [← hsplit]
  rw [abs_le] at h63 hlog ⊢
  constructor <;> linarith [h63.1, h63.2, hlog.1, hlog.2]

/-- The parallels near the band `B_l` are at most eight. -/
private lemma card_filter_near_le (M l : ℕ) :
    ((Finset.Icc 1 (2 * M - 1)).filter fun j ↦
        ¬ (j ∈ Finset.Icc 2 (2 * M - 2) ∧ (j + 2 ≤ l ∨ l + 2 ≤ j))).card +
      ((Finset.Icc 1 (2 * M - 2)).filter fun j ↦ ¬ (j + 2 ≤ l ∨ l + 2 ≤ j)).card ≤ 8 := by
  have h1 : ((Finset.Icc 1 (2 * M - 1)).filter fun j ↦
        ¬ (j ∈ Finset.Icc 2 (2 * M - 2) ∧ (j + 2 ≤ l ∨ l + 2 ≤ j))) ⊆
      {1, 2 * M - 1, l - 1, l, l + 1} := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hj ⊢
    omega
  have h2 : ((Finset.Icc 1 (2 * M - 2)).filter fun j ↦ ¬ (j + 2 ≤ l ∨ l + 2 ≤ j)) ⊆
      {l - 1, l, l + 1} := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hj ⊢
    omega
  exact add_le_add ((Finset.card_le_card h1).trans Finset.card_le_five)
    ((Finset.card_le_card h2).trans Finset.card_le_three)

/-- A sum over all the parallels of quantities which are bounded, and whose sum over the far
parallels is bounded. -/
private lemma sum_le_of_near_far {M l : ℕ} {f g : ℕ → ℝ} {Kf Kn : ℝ} (hKn : 0 ≤ Kn)
    (hf : ∑ j ∈ Finset.Icc 2 (2 * M - 2) with j + 2 ≤ l ∨ l + 2 ≤ j, f j ≤ Kf)
    (hg : ∑ j ∈ Finset.Icc 1 (2 * M - 2) with j + 2 ≤ l ∨ l + 2 ≤ j, g j ≤ Kf)
    (F G : ℕ → ℝ) (hF0 : ∀ j, 0 ≤ f j)
    (hF : ∀ j ∈ Finset.Icc 1 (2 * M - 1), F j ≤ f j ∧ F j ≤ Kn)
    (hG : ∀ j ∈ Finset.Icc 1 (2 * M - 2), G j ≤ g j ∧ G j ≤ Kn) :
    ∑ j ∈ Finset.Icc 1 (2 * M - 1), F j + ∑ j ∈ Finset.Icc 1 (2 * M - 2), G j ≤
      2 * Kf + 8 * Kn := by
  have h8 := card_filter_near_le M l
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (2 * M - 1))
      (fun j ↦ j ∈ Finset.Icc 2 (2 * M - 2) ∧ (j + 2 ≤ l ∨ l + 2 ≤ j)),
    ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (2 * M - 2))
      (fun j ↦ j + 2 ≤ l ∨ l + 2 ≤ j)]
  set s₁ := (Finset.Icc 1 (2 * M - 1)).filter fun j ↦
    j ∈ Finset.Icc 2 (2 * M - 2) ∧ (j + 2 ≤ l ∨ l + 2 ≤ j)
  set t₁ := (Finset.Icc 1 (2 * M - 1)).filter fun j ↦
    ¬ (j ∈ Finset.Icc 2 (2 * M - 2) ∧ (j + 2 ≤ l ∨ l + 2 ≤ j))
  set s₂ := (Finset.Icc 1 (2 * M - 2)).filter fun j ↦ j + 2 ≤ l ∨ l + 2 ≤ j
  set t₂ := (Finset.Icc 1 (2 * M - 2)).filter fun j ↦ ¬ (j + 2 ≤ l ∨ l + 2 ≤ j)
  have h1 : ∑ j ∈ s₁, F j ≤ Kf := by
    refine (Finset.sum_le_sum fun j hj ↦ (hF j (Finset.mem_filter.1 hj).1).1).trans
      (le_trans ?_ hf)
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j _ _ ↦ hF0 j
    exact Finset.mem_filter.2 (Finset.mem_filter.1 hj).2
  have h2 : ∑ j ∈ s₂, G j ≤ Kf :=
    (Finset.sum_le_sum fun j hj ↦ (hG j (Finset.mem_filter.1 hj).1).1).trans hg
  have h3 : ∑ j ∈ t₁, F j ≤ t₁.card * Kn :=
    (Finset.sum_le_card_nsmul _ _ Kn fun j hj ↦ (hF j (Finset.mem_filter.1 hj).1).2).trans_eq
      (nsmul_eq_mul _ _)
  have h4 : ∑ j ∈ t₂, G j ≤ t₂.card * Kn :=
    (Finset.sum_le_card_nsmul _ _ Kn fun j hj ↦ (hG j (Finset.mem_filter.1 hj).1).2).trans_eq
      (nsmul_eq_mul _ _)
  have h5 : ((t₁.card : ℝ) + t₂.card) * Kn ≤ 8 * Kn :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h8) hKn
  linarith

/-- A product of squared distances as an exponential. -/
private lemma prod_norm_sq_eq_exp {s : Finset E3} {p : E3} (h : ∀ q ∈ s, p - q ≠ 0) :
    ∏ q ∈ s, ‖p - q‖ ^ 2 = Real.exp (2 * ∑ q ∈ s, Real.log ‖p - q‖) := by
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun q hq ↦ ?_
  rw [two_mul, Real.exp_add, Real.exp_log (norm_pos_iff.2 (h q hq)), sq]

/-- From an additive estimate of logarithms to a multiplicative one. -/
private lemma exp_bounds {K S k n L : ℝ} (h : |S + k * n - L| ≤ K) :
    (Real.exp (2 * K))⁻¹ * Real.exp (2 * (-k * n + L)) ≤ Real.exp (2 * S) ∧
      Real.exp (2 * S) ≤ Real.exp (2 * K) * Real.exp (2 * (-k * n + L)) := by
  rw [abs_le] at h
  rw [← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
  exact ⟨Real.exp_le_exp.2 (by linarith [h.1]), Real.exp_le_exp.2 (by linarith [h.2])⟩

/-- The indices of the parallels of `𝒫_N`: on the left the parallels `Q_{h_j}`, on the right the
parallels `Q_{H_j}`. -/
private def parIndex (M : ℕ) : Finset (ℕ ⊕ ℕ) :=
  (Finset.Icc 1 (2 * M - 1)).disjSum (Finset.Icc 1 (2 * M - 2))

/-- The heights of the parallels. -/
private noncomputable def parHeight (N M : ℕ) (r : ℕ → ℕ) : ℕ ⊕ ℕ → ℝ :=
  Sum.elim (heighth N (symmR M r)) (heightH N (symmR M r))

/-- The numbers of points of the parallels. -/
private def parCard (M : ℕ) (r : ℕ → ℕ) : ℕ ⊕ ℕ → ℕ := Sum.elim (nMid M r) (nEdge M r)

private lemma parallel_bounds {C₁ C₂ : ℝ} {N M : ℕ} {r : ℕ → ℕ} (h : Admissible C₁ C₂ N M r)
    (hC₁ : 0 < C₁) {Kc K : ℝ} (hKK : Kc ≤ K)
    (hcard : (∀ j ∈ Finset.Icc 1 (2 * M - 1), 1 ≤ nMid M r j ∧
        √N * √(1 - heighth N (symmR M r) j ^ 2) ≤ Kc * nMid M r j ∧
          nMid M r j ≤ Kc * (√N * √(1 - heighth N (symmR M r) j ^ 2))) ∧
      ∀ j ∈ Finset.Icc 1 (2 * M - 2), nEdge M r j ≠ 0 →
        √N * √(1 - heightH N (symmR M r) j ^ 2) ≤ Kc * nEdge M r j ∧
          nEdge M r j ≤ Kc * (√N * √(1 - heightH N (symmR M r) j ^ 2))) :
    ∀ P ∈ parIndex M, parHeight N M r P ∈ Ioo (-1 : ℝ) 1 ∧ (parCard M r P ≠ 0 →
      √N * √(1 - parHeight N M r P ^ 2) ≤ K * parCard M r P ∧
        parCard M r P ≤ K * (√N * √(1 - parHeight N M r P ^ 2))) := by
  have key : ∀ (n : ℕ) (y : ℝ), √N * √(1 - y ^ 2) ≤ Kc * n → n ≤ Kc * (√N * √(1 - y ^ 2)) →
      √N * √(1 - y ^ 2) ≤ K * n ∧ n ≤ K * (√N * √(1 - y ^ 2)) := fun n y h1 h2 ↦
    ⟨h1.trans (mul_le_mul_of_nonneg_right hKK (Nat.cast_nonneg n)),
      h2.trans (mul_le_mul_of_nonneg_right hKK (by positivity))⟩
  rintro (j | j) hP
  · rw [parIndex, Finset.inl_mem_disjSum] at hP
    obtain ⟨-, h1, h2⟩ := hcard.1 j hP
    rw [Finset.mem_Icc] at hP
    exact ⟨h.heighth_mem hC₁ hP.1 hP.2, fun _ ↦ key _ _ h1 h2⟩
  · rw [parIndex, Finset.inr_mem_disjSum] at hP
    have hP' := Finset.mem_Icc.1 hP
    exact ⟨h.heightH_mem hC₁ hP'.1 hP'.2, fun h0 ↦
      key _ _ (hcard.2 j hP h0).1 (hcard.2 j hP h0).2⟩

private lemma sum_parallels {C₁ C₂ : ℝ} {N M : ℕ} {r : ℕ → ℕ} (h : Admissible C₁ C₂ N M r)
    (hC₁ : 0 < C₁) (α β : ℕ → ℝ) (F : E3 → ℝ) :
    ∑ q ∈ points N M r α β, F q = ∑ P ∈ parIndex M, ∑ i ∈ Finset.range (parCard M r P),
      F (gamma (parHeight N M r P) (Sum.elim α β P + 2 * Real.pi * i / parCard M r P)) := by
  rw [h.sum_points hC₁ α β F, parIndex, Finset.sum_disjSum]
  rfl

private lemma parallel_mem_points {N M : ℕ} {r : ℕ → ℕ} (α β : ℕ → ℝ) {P : ℕ ⊕ ℕ}
    (hP : P ∈ parIndex M) {i : ℕ} (hi : i < parCard M r P) :
    gamma (parHeight N M r P) (Sum.elim α β P + 2 * Real.pi * i / parCard M r P) ∈
      points N M r α β := by
  rw [mem_points_iff]
  rcases P with j | j
  · rw [parIndex, Finset.inl_mem_disjSum] at hP
    exact Or.inl ⟨j, hP, i, hi, rfl⟩
  · rw [parIndex, Finset.inr_mem_disjSum] at hP
    exact Or.inr ⟨j, hP, i, hi, rfl⟩

private lemma exists_parallel_of_mem {N M : ℕ} {r : ℕ → ℕ} {α β : ℕ → ℝ} {q : E3}
    (hq : q ∈ points N M r α β) : ∃ P ∈ parIndex M, ∃ i < parCard M r P,
      gamma (parHeight N M r P) (Sum.elim α β P + 2 * Real.pi * i / parCard M r P) = q := by
  rcases mem_points_iff.1 hq with ⟨j, hj, i, hi, e⟩ | ⟨j, hj, i, hi, e⟩
  · exact ⟨.inl j, Finset.inl_mem_disjSum.2 hj, i, hi, e⟩
  · exact ⟨.inr j, Finset.inr_mem_disjSum.2 hj, i, hi, e⟩

/-- The sum of the errors over the parallels other than `P₀`: the far ones are bounded by `Kf` in
each of the two families, and the at most eight near ones by `Kn` each. -/
private lemma abs_sum_erase_parIndex_le {M l : ℕ} {D : ℕ ⊕ ℕ → ℝ} {P₀ : ℕ ⊕ ℕ} {Kf Kn : ℝ}
    (hKn : 0 ≤ Kn)
    (hfarm : ∑ j ∈ Finset.Icc 2 (2 * M - 2) with j + 2 ≤ l ∨ l + 2 ≤ j, |D (.inl j)| ≤ Kf)
    (hfare : ∑ j ∈ Finset.Icc 1 (2 * M - 2) with j + 2 ≤ l ∨ l + 2 ≤ j, |D (.inr j)| ≤ Kf)
    (hD : ∀ P ∈ parIndex M, P ≠ P₀ → |D P| ≤ Kn) :
    |∑ P ∈ (parIndex M).erase P₀, D P| ≤ 2 * Kf + 8 * Kn := by
  set E : ℕ ⊕ ℕ → ℝ := fun P ↦ if P = P₀ then 0 else |D P| with hE
  have hE1 : ∀ P ∈ parIndex M, E P ≤ |D P| ∧ E P ≤ Kn := by
    intro P hP
    simp only [hE]
    split_ifs with he
    · exact ⟨abs_nonneg _, hKn⟩
    · exact ⟨le_rfl, hD P hP he⟩
  have hEsum : ∑ P ∈ parIndex M, E P ≤ 2 * Kf + 8 * Kn := by
    simp only [parIndex, Finset.sum_disjSum]
    exact sum_le_of_near_far hKn hfarm hfare _ _ (fun j ↦ abs_nonneg _)
      (fun j hj ↦ hE1 _ (Finset.inl_mem_disjSum.2 hj))
      fun j hj ↦ hE1 _ (Finset.inr_mem_disjSum.2 hj)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (le_of_eq ?_) hEsum)
  rw [← Finset.sum_erase (a := P₀) (parIndex M) (show E P₀ = 0 from ite_eq_left rfl)]
  exact Finset.sum_congr rfl fun P hP ↦ (ite_eq_right (Finset.ne_of_mem_erase hP)).symm

/-- Different parallels have different heights. -/
private lemma parallel_height_ne {N M : ℕ} {r : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hpar : (∀ j ∈ Finset.Icc 1 (2 * M - 1), ∀ k ∈ Finset.Icc 1 (2 * M - 1), j ≠ k →
        c ≤ parDist (heighth N (symmR M r) j) (heighth N (symmR M r) k)) ∧
      (∀ j ∈ Finset.Icc 1 (2 * M - 2), ∀ k ∈ Finset.Icc 1 (2 * M - 2), j ≠ k →
        c ≤ parDist (heightH N (symmR M r) j) (heightH N (symmR M r) k)) ∧
      ∀ j ∈ Finset.Icc 1 (2 * M - 1), ∀ k ∈ Finset.Icc 1 (2 * M - 2),
        c ≤ parDist (heighth N (symmR M r) j) (heightH N (symmR M r) k))
    (hmem : ∀ P ∈ parIndex M, parHeight N M r P ∈ Ioo (-1 : ℝ) 1) :
    ∀ P ∈ parIndex M, ∀ Q ∈ parIndex M, P ≠ Q → parHeight N M r P ≠ parHeight N M r Q := by
  intro P hP Q hQ hne heq
  have h0 : parDist (parHeight N M r P) (parHeight N M r Q) = 0 := by
    have hy := hmem Q hQ
    have h1 : 0 ≤ 1 - parHeight N M r Q ^ 2 := by nlinarith [hy.1, hy.2]
    rw [heq, parDist, Real.mul_self_sqrt h1]
    ring_nf
    exact Real.sqrt_zero
  obtain ⟨hmm, hee, hme⟩ := hpar
  rcases P with j | j <;> rcases Q with k | k <;>
    simp only [parIndex, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hP hQ
  · exact (hc.trans_le (hmm j hP k hQ fun e ↦ hne (by rw [e]))).ne' h0
  · exact (hc.trans_le (hme j hP k hQ)).ne' h0
  · rw [parDist_comm] at h0
    exact (hc.trans_le (hme k hQ j hP)).ne' h0
  · exact (hc.trans_le (hee j hP k hQ fun e ↦ hne (by rw [e]))).ne' h0

/-- The separation of two points of a parallel. -/
private lemma parallel_separation {N M : ℕ} {r : ℕ → ℕ} {c : ℝ}
    (hsame : ∀ α : ℝ,
      (∀ j ∈ Finset.Icc 1 (2 * M - 1), ∀ i < nMid M r j, ∀ k < nMid M r j, i ≠ k →
        c ≤ ‖gamma (heighth N (symmR M r) j) (α + 2 * Real.pi * i / nMid M r j) -
          gamma (heighth N (symmR M r) j) (α + 2 * Real.pi * k / nMid M r j)‖) ∧
      ∀ j ∈ Finset.Icc 1 (2 * M - 2), ∀ i < nEdge M r j, ∀ k < nEdge M r j, i ≠ k →
        c ≤ ‖gamma (heightH N (symmR M r) j) (α + 2 * Real.pi * i / nEdge M r j) -
          gamma (heightH N (symmR M r) j) (α + 2 * Real.pi * k / nEdge M r j)‖)
    (a : ℕ ⊕ ℕ → ℝ) {P : ℕ ⊕ ℕ} (hP : P ∈ parIndex M) {i k : ℕ} (hi : i < parCard M r P)
    (hk : k < parCard M r P) (hik : i ≠ k) :
    c ≤ ‖gamma (parHeight N M r P) (a P + 2 * Real.pi * i / parCard M r P) -
      gamma (parHeight N M r P) (a P + 2 * Real.pi * k / parCard M r P)‖ := by
  rcases P with j | j <;>
    simp only [parIndex, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hP
  · exact (hsame (a (.inl j))).1 j hP i hi k hk hik
  · exact (hsame (a (.inr j))).2 j hP i hi k hk hik

/-- The sum over the points different from `q₀ = g P₀ i₀`, split by parallels. -/
private lemma sum_split {ι : Type*} [DecidableEq ι] {s : Finset ι} {A : ι → ℕ} {g : ι → ℕ → E3}
    {q₀ : E3} {P₀ : ι} {i₀ : ℕ} (hP₀ : P₀ ∈ s) (hq : g P₀ i₀ = q₀)
    (hother : ∀ P ∈ s, P ≠ P₀ → ∀ i < A P, g P i ≠ q₀)
    (hsame : ∀ i < A P₀, i ≠ i₀ → g P₀ i ≠ q₀) (f : E3 → ℝ) (m : ι → ℝ) (L : ℝ)
    [DecidablePred fun q : E3 ↦ q ≠ q₀] :
    ∑ P ∈ s, ∑ i ∈ Finset.range (A P), (if g P i ≠ q₀ then f (g P i) else 0) -
        ∑ P ∈ s, (A P : ℝ) * m P - L =
      (∑ i ∈ (Finset.range (A P₀)).erase i₀, f (g P₀ i) - A P₀ * m P₀ - L) +
        ∑ P ∈ s.erase P₀, (∑ i ∈ Finset.range (A P), f (g P i) - A P * m P) := by
  have h2 : ∑ i ∈ Finset.range (A P₀), (if g P₀ i ≠ q₀ then f (g P₀ i) else 0) =
      ∑ i ∈ (Finset.range (A P₀)).erase i₀, f (g P₀ i) := by
    rw [← Finset.sum_erase (a := i₀) _ (ite_eq_right (not_not.2 hq))]
    refine Finset.sum_congr rfl fun i hi ↦ ite_eq_left ?_
    rw [Finset.mem_erase, Finset.mem_range] at hi
    exact hsame i hi.2 hi.1
  have h3 : ∀ P ∈ s.erase P₀, ∑ i ∈ Finset.range (A P), (if g P i ≠ q₀ then f (g P i) else 0) =
      ∑ i ∈ Finset.range (A P), f (g P i) := by
    intro P hP
    rw [Finset.mem_erase] at hP
    exact Finset.sum_congr rfl fun i hi ↦
      ite_eq_left (hother P hP.2 hP.1 i (Finset.mem_range.1 hi))
  rw [← Finset.add_sum_erase s _ hP₀, ← Finset.add_sum_erase s (fun P ↦ (A P : ℝ) * m P) hP₀,
    Finset.sum_congr rfl h3, Finset.sum_sub_distrib, h2]
  ring

/-- The main estimate: if `q₀` is a point of `𝒫_N` closest to `p`, the sum of `log |p - q|` over the
other points is `-κN + log √N + O(1)`. -/
theorem sum_log_erase_closest {C₁ : ℝ} (hC₁ : 0 < C₁) (C₂ : ℝ) : ∃ K : ℝ, 0 < K ∧
    ∀ (N M : ℕ) (r : ℕ → ℕ) (α β : ℕ → ℝ), Admissible C₁ C₂ N M r →
    ∀ p : S2, ∀ q₀ ∈ points N M r α β, (∀ q ∈ points N M r α β, ‖(p : E3) - q₀‖ ≤ ‖(p : E3) - q‖) →
      |∑ q ∈ points N M r α β with q ≠ q₀, Real.log ‖(p : E3) - q‖ + kappa * N -
        Real.log √N| ≤ K := by
  obtain ⟨K1, -, hdense⟩ := points_dense hC₁ C₂
  obtain ⟨K2, hK2, h61⟩ := proposition6_1 hC₁ C₂
  obtain ⟨K3, hK3, h65⟩ := lemma6_5 hC₁ C₂
  obtain ⟨Kc, hKc, hcard⟩ := exists_card_bounds hC₁ C₂
  obtain ⟨c1, hc1, hsame⟩ := exists_separation_same hC₁ C₂
  obtain ⟨c2, hc2, hpar⟩ := exists_separation_parallels hC₁ C₂
  obtain ⟨c3, hc3, hsep⟩ := points_separated hC₁ C₂
  set K := max Kc K1
  have hK : 0 < K := lt_max_of_lt_left hKc
  obtain ⟨K6, hK6, h63⟩ := lemma6_3 hK
  obtain ⟨K7, hK7, hclaim⟩ := abs_sum_log_sub_le hK hc3
  refine ⟨K2 + K6 + 2 * K3 + 8 * K7, by positivity, fun N M r α β h p q₀ hq₀ hclose ↦ ?_⟩
  have hN : 1 ≤ N := h.one_le_card hC₁
  have hsN : 0 < √N := Real.sqrt_pos.2 (by exact_mod_cast hN)
  set x := parHeight N M r
  set A := parCard M r
  set a : ℕ ⊕ ℕ → ℝ := Sum.elim α β
  set s := parIndex M
  set g : ℕ ⊕ ℕ → ℕ → E3 := fun P i ↦ gamma (x P) (a P + 2 * Real.pi * i / A P) with hg
  have hmem : ∀ P ∈ s, x P ∈ Ioo (-1 : ℝ) 1 ∧
      (A P ≠ 0 → √N * √(1 - x P ^ 2) ≤ K * A P ∧ A P ≤ K * (√N * √(1 - x P ^ 2))) :=
    parallel_bounds h hC₁ (le_max_left _ _) (hcard N M r h)
  have hsum : ∀ F : E3 → ℝ, ∑ q ∈ points N M r α β, F q =
      ∑ P ∈ s, ∑ i ∈ Finset.range (A P), F (g P i) := sum_parallels h hC₁ α β
  have hgmem : ∀ P ∈ s, ∀ i < A P, g P i ∈ points N M r α β :=
    fun P hP i hi ↦ parallel_mem_points α β hP hi
  have hheight : ∀ P ∈ s, ∀ Q ∈ s, P ≠ Q → x P ≠ x Q :=
    parallel_height_ne (div_pos hc2 hsN) (hpar N M r h) fun P hP ↦ (hmem P hP).1
  obtain ⟨P₀, hP₀, i₀, hi₀, hq⟩ : ∃ P ∈ s, ∃ i < A P, g P i = q₀ := exists_parallel_of_mem hq₀
  have hother : ∀ P ∈ s, P ≠ P₀ → ∀ i < A P, g P i ≠ q₀ := by
    intro P hP hne i _ e
    refine hheight P hP P₀ hP₀ hne ?_
    have := congrArg (fun v : E3 ↦ v 2) (e.trans hq.symm)
    simpa only [hg, gamma_apply_two] using this
  have hsame₀ : ∀ i < A P₀, i ≠ i₀ → g P₀ i ≠ q₀ := by
    intro i hi hne e
    have hpos : 0 < c1 / √N := div_pos hc1 hsN
    have h0 : ‖g P₀ i - g P₀ i₀‖ = 0 := by rw [e, hq, sub_self, norm_zero]
    exact (hpos.trans_le
      (parallel_separation (hsame N M r h) a hP₀ hi hi₀ hne)).ne' h0
  -- the parallel of `q₀`
  have hdist : ‖(p : E3) - q₀‖ ≤ K / √N := by
    refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_right Kc K1) hsN.le)
    refine le_trans ?_ (hdense N M r α β h p)
    refine (le_infDist ⟨q₀, hq₀⟩).2 fun q hq ↦ ?_
    rw [dist_eq_norm]
    exact hclose q hq
  set D : ℕ ⊕ ℕ → ℝ := fun P ↦
    ∑ i ∈ Finset.range (A P), Real.log ‖(p : E3) - g P i‖ - A P * meanLog p (x P)
  set D₀ := ∑ i ∈ (Finset.range (A P₀)).erase i₀, Real.log ‖(p : E3) - g P₀ i‖ -
    A P₀ * meanLog p (x P₀) - Real.log √N
  have hD₀ : |D₀| ≤ K6 := by
    have hcard₀ := (hmem P₀ hP₀).2 (Nat.ne_of_gt (Nat.zero_lt_of_lt hi₀))
    refine h63 N (A P₀) (x P₀) (a P₀) p i₀ (Ioo_subset_Icc_self (hmem P₀ hP₀).1)
      hcard₀.1 hcard₀.2 ⟨a P₀ + 2 * Real.pi * i₀ / A P₀, ?_⟩ hi₀ fun i hi ↦ ?_
    · exact (congrArg (‖(p : E3) - ·‖) hq).trans_le hdist
    · exact (congrArg (‖(p : E3) - ·‖) hq).trans_le (hclose _ (hgmem P₀ hP₀ i hi))
  have hDfar : ∀ P ∈ s, P ≠ P₀ → |D P| ≤ K7 := by
    intro P hP hne
    refine hclaim N (A P) (x P) (a P) p q₀ hN (hmem P hP).1 (hmem P hP).2 (fun i hi ↦ ?_)
      fun i hi ↦ hclose _ (hgmem P hP i hi)
    exact hsep N M r α β h _ (hgmem P hP i hi) q₀ hq₀ (hother P hP hne i hi)
  -- the other parallels
  obtain ⟨l, hl, hpl⟩ := h.exists_mem_band hC₁ p
  obtain ⟨hfarm, hfare⟩ := h65 N M r α β h l hl p hpl
  -- the sum
  have htotal : ∑ q ∈ points N M r α β with q ≠ q₀, Real.log ‖(p : E3) - q‖ -
      parallelSum N M r p - Real.log √N = D₀ + ∑ P ∈ s.erase P₀, D P := by
    have hps : parallelSum N M r p = ∑ P ∈ s, (A P : ℝ) * meanLog p (x P) := by
      simp only [s, parIndex, Finset.sum_disjSum]
      rfl
    rw [Finset.sum_filter, hsum, hps]
    exact sum_split hP₀ hq hother hsame₀ (fun q ↦ Real.log ‖(p : E3) - q‖)
      (fun P ↦ meanLog p (x P)) (Real.log √N)
  have hrest : |∑ P ∈ s.erase P₀, D P| ≤ 2 * K3 + 8 * K7 :=
    abs_sum_erase_parIndex_le hK7.le hfarm hfare hDfar
  have h6 := h61 N M r h p
  rw [integral_log_norm_sub] at h6
  rw [abs_le] at h6 hD₀ hrest ⊢
  constructor <;> linarith [h6.1, h6.2, hD₀.1, hD₀.2, hrest.1, hrest.2]

/-- **Theorem 1.11**, (10). At a point of `𝒫_N` both sides of (10) are `-∞`; see
`remark1_12`. -/
theorem theorem1_11 {C₁ : ℝ} (hC₁ : 0 < C₁) (C₂ : ℝ) : ∃ K : ℝ, 0 < K ∧
    ∀ (N M : ℕ) (r : ℕ → ℕ) (α β : ℕ → ℝ), Admissible C₁ C₂ N M r → ∀ p : S2,
      √N * infDist (p : E3) (points N M r α β) ≤ K ∧
      ((p : E3) ∉ points N M r α β →
        |∑ q ∈ points N M r α β, Real.log ‖(p : E3) - q‖ + kappa * N -
          Real.log (√N * infDist (p : E3) (points N M r α β))| ≤ K) := by
  obtain ⟨K1, hK1, hdense⟩ := points_dense hC₁ C₂
  obtain ⟨K0, -, hmain⟩ := sum_log_erase_closest hC₁ C₂
  refine ⟨max K1 K0, lt_max_of_lt_left hK1, fun N M r α β h p ↦ ?_⟩
  have hN : 1 ≤ N := h.one_le_card hC₁
  have hsN : 0 < √N := Real.sqrt_pos.2 (by exact_mod_cast hN)
  refine ⟨?_, fun hp ↦ ?_⟩
  · refine le_trans ?_ (le_max_left K1 K0)
    have := (le_div_iff₀ hsN).1 (hdense N M r α β h p)
    linarith
  have hne : (points N M r α β).Nonempty := by
    rw [← Finset.card_pos, h.card_points hC₁]
    omega
  obtain ⟨q₀, hq₀, hmin⟩ := Finset.exists_min_image _ (fun q ↦ ‖(p : E3) - q‖) hne
  have hd : infDist (p : E3) (points N M r α β) = ‖(p : E3) - q₀‖ := by
    refine le_antisymm ((infDist_le_dist_of_mem hq₀).trans_eq (dist_eq_norm _ _)) ?_
    refine (le_infDist hne).2 fun q hq ↦ ?_
    rw [dist_eq_norm]
    exact hmin q hq
  have hpos : 0 < ‖(p : E3) - q₀‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 fun e ↦ hp (e ▸ hq₀))
  have hsum := Finset.add_sum_erase _ (fun q ↦ Real.log ‖(p : E3) - q‖) hq₀
  have h0 := hmain N M r α β h p q₀ hq₀ hmin
  rw [Finset.filter_ne'] at h0
  rw [hd, Real.log_mul hsN.ne' hpos.ne', ← hsum]
  refine le_trans (le_of_eq ?_) (h0.trans (le_max_right _ _))
  congr 1
  ring

/-- **Theorem 1.11**, (11), without quotients. -/
theorem theorem1_11_prod {C₁ : ℝ} (hC₁ : 0 < C₁) (C₂ : ℝ) : ∃ K : ℝ, 0 < K ∧
    ∀ (N M : ℕ) (r : ℕ → ℕ) (α β : ℕ → ℝ), Admissible C₁ C₂ N M r → ∀ p : S2,
      K⁻¹ * (Real.exp (-2 * kappa * N) * N * infDist (p : E3) (points N M r α β) ^ 2) ≤
          ∏ q ∈ points N M r α β, ‖(p : E3) - q‖ ^ 2 ∧
        ∏ q ∈ points N M r α β, ‖(p : E3) - q‖ ^ 2 ≤
          K * (Real.exp (-2 * kappa * N) * N * infDist (p : E3) (points N M r α β) ^ 2) := by
  obtain ⟨K, -, hmain⟩ := theorem1_11 hC₁ C₂
  refine ⟨Real.exp (2 * K), Real.exp_pos _, fun N M r α β h p ↦ ?_⟩
  by_cases hp : (p : E3) ∈ points N M r α β
  · have h0 : ∏ q ∈ points N M r α β, ‖(p : E3) - q‖ ^ 2 = 0 :=
      Finset.prod_eq_zero hp (by simp)
    rw [h0, infDist_zero_of_mem (Finset.mem_coe.2 hp)]
    simp
  have hN : 1 ≤ N := h.one_le_card hC₁
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsN : 0 < √N := Real.sqrt_pos.2 hNpos
  set d := infDist (p : E3) (points N M r α β) with hd
  have hdpos : 0 < d := by
    have hne : (points N M r α β).Nonempty := by
      rw [← Finset.card_pos, h.card_points hC₁]
      omega
    exact ((points N M r α β).finite_toSet.isClosed.notMem_iff_infDist_pos hne).1 hp
  have h1 := (hmain N M r α β h p).2 hp
  rw [← hd] at h1
  have h2 : Real.exp (-2 * kappa * N) * N * d ^ 2 =
      Real.exp (2 * (-kappa * N + Real.log (√N * d))) := by
    have : (N : ℝ) * d ^ 2 = Real.exp (2 * Real.log (√N * d)) := by
      rw [two_mul, Real.exp_add, Real.exp_log (mul_pos hsN hdpos), ← sq, mul_pow,
        Real.sq_sqrt hNpos.le]
    rw [mul_assoc, this, ← Real.exp_add]
    ring_nf
  have h3 : ∀ q ∈ points N M r α β, (p : E3) - q ≠ 0 :=
    fun q hq ↦ sub_ne_zero.2 fun e ↦ hp (e ▸ hq)
  rw [h2, prod_norm_sq_eq_exp h3]
  exact exp_bounds h1

/-- **Remark 1.12.** -/
theorem remark1_12 {C₁ : ℝ} (hC₁ : 0 < C₁) (C₂ : ℝ) : ∃ K : ℝ, 0 < K ∧
    ∀ (N M : ℕ) (r : ℕ → ℕ) (α β : ℕ → ℝ), Admissible C₁ C₂ N M r →
    ∀ p ∈ points N M r α β,
      K⁻¹ * (Real.exp (-2 * kappa * N) * N) ≤ ∏ q ∈ points N M r α β with q ≠ p, ‖p - q‖ ^ 2 ∧
        ∏ q ∈ points N M r α β with q ≠ p, ‖p - q‖ ^ 2 ≤
          K * (Real.exp (-2 * kappa * N) * N) := by
  obtain ⟨K, -, hmain⟩ := sum_log_erase_closest hC₁ C₂
  refine ⟨Real.exp (2 * K), Real.exp_pos _, fun N M r α β h p hp ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast h.one_le_card hC₁
  have h1 := hmain N M r α β h ⟨p, mem_sphere_zero_iff_norm.2 (h.norm_of_mem_points hC₁ hp)⟩ p hp
    fun q _ ↦ by simp
  have h2 : Real.exp (-2 * kappa * N) * N = Real.exp (2 * (-kappa * N + Real.log √N)) := by
    have : (N : ℝ) = Real.exp (2 * Real.log √N) := by
      rw [two_mul, Real.exp_add, Real.exp_log (Real.sqrt_pos.2 hNpos),
        Real.mul_self_sqrt hNpos.le]
    conv_lhs => arg 2; rw [this]
    rw [← Real.exp_add]
    ring_nf
  have h3 : ∀ q ∈ (points N M r α β).filter (· ≠ p), p - q ≠ 0 :=
    fun q hq ↦ sub_ne_zero.2 (Finset.mem_filter.1 hq).2.symm
  rw [h2, prod_norm_sq_eq_exp h3]
  exact exp_bounds h1

end OptimalCondition
