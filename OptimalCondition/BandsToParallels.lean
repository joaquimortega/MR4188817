/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalCondition.Bands
public import OptimalCondition.Configuration

/-!
# From bands to parallels (Proposition 6.1)
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace OptimalCondition

/-- The sum `S_N`: the mean values of `log |p - q|` over the parallels, with the numbers of points
as weights. The polar caps are included in the first sum: `nMid M r 1 = nMid M r (2M-1) = r₁`. -/
def parallelSum (N M : ℕ) (r : ℕ → ℕ) (p : E3) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (2 * M - 1), nMid M r j * meanLog p (heighth N (symmR M r) j) +
    ∑ j ∈ Finset.Icc 1 (2 * M - 2), nEdge M r j * meanLog p (heightH N (symmR M r) j)

/-! ### Auxiliary lemmas -/

/-- The sum over the parallels `Q_{H_j}`, moved to the bands. -/
private theorem sum_edge {n : ℕ} (s f : ℕ → ℝ) (hn : 1 ≤ n) (h1 : s 1 = 0) (hlast : s n = 0) :
    ∑ j ∈ Finset.Icc 1 (n - 1), (s j + s (j + 1)) * f j =
      ∑ j ∈ Finset.Icc 1 n, s j * (f (j - 1) + f j) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e (g : ℕ → ℝ) (k : ℕ) : ∑ j ∈ Finset.Icc 1 k, g j = ∑ i ∈ Finset.range k, g (i + 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' g 0 k 1]
    rfl
  have A : ∑ j ∈ Finset.Icc 1 (m + 1), s j * f (j - 1) =
      ∑ j ∈ Finset.Icc 1 m, s (j + 1) * f j := by
    rw [e, e, Finset.sum_range_succ']
    simp [h1]
  have B : ∑ j ∈ Finset.Icc 1 (m + 1), s j * f j = ∑ j ∈ Finset.Icc 1 m, s j * f j := by
    rw [Finset.sum_Icc_succ_top (by omega), hlast, zero_mul, add_zero]
  simp only [Nat.add_sub_cancel, add_mul, mul_add, Finset.sum_add_distrib, A, B, add_comm]

/-- `∑_{j=1}^{n} 1/j² ≤ 2`. -/
private theorem sum_one_div_sq_le (n : ℕ) : ∑ j ∈ Finset.Icc 1 n, 1 / (j : ℝ) ^ 2 ≤ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h := sum_Ioc_inv_sq_le_sub (α := ℝ) one_ne_zero hn
  have e : Finset.Icc 1 n = insert 1 (Finset.Ioc 1 n) := by
    ext j; simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_Ioc]; omega
  have : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  rw [e, Finset.sum_insert Finset.left_notMem_Ioc]
  simp only [one_div, Nat.cast_one, one_pow, inv_one] at h ⊢
  linarith

/-- The sum of `1/min(j, 2M-j)²` is bounded. -/
private theorem sum_one_div_min_sq_le (M : ℕ) :
    ∑ j ∈ Finset.Icc 2 (2 * M - 2), 1 / ((min j (2 * M - j) : ℕ) : ℝ) ^ 2 ≤ 4 := by
  set S := Finset.Icc 1 (2 * M - 1) with hS
  have h1 : ∑ j ∈ Finset.Icc 2 (2 * M - 2), 1 / ((min j (2 * M - j) : ℕ) : ℝ) ^ 2 ≤
      ∑ j ∈ S, (1 / (j : ℝ) ^ 2 + 1 / ((2 * M - j : ℕ) : ℝ) ^ 2) := by
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc (by omega) (by omega)) fun j _ _ ↦ by positivity)
    rcases le_total j (2 * M - j) with h | h
    · rw [min_eq_left h]; exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right h]; exact le_add_of_nonneg_left (by positivity)
  have h2 : ∑ j ∈ S, 1 / ((2 * M - j : ℕ) : ℝ) ^ 2 = ∑ j ∈ S, 1 / (j : ℝ) ^ 2 := by
    refine Finset.sum_nbij' (fun j ↦ 2 * M - j) (fun j ↦ 2 * M - j) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
    all_goals
      intro j hj
      simp only [hS, Finset.mem_Icc] at hj ⊢
      omega
  rw [Finset.sum_add_distrib, h2] at h1
  linarith [sum_one_div_sq_le (2 * M - 1)]

/-- The error of the band `B_j`. -/
private def bandError (N M : ℕ) (r : ℕ → ℕ) (p : S2) (j : ℕ) : ℝ :=
  nMid M r j * meanLog p (heighth N (symmR M r) j) +
    sixth M r j * (meanLog p (heightH N (symmR M r) (j - 1)) +
      meanLog p (heightH N (symmR M r) j)) -
    symmR M r j * (1 / ((symmR M r j : ℝ) / N) *
      ∫ w in band (heightH N (symmR M r) j) (heightH N (symmR M r) (j - 1)),
        Real.log ‖(p : E3) - w‖ ∂sigma)

private theorem six_mul_sixth_le (M : ℕ) (r : ℕ → ℕ) (j : ℕ) : 6 * sixth M r j ≤ symmR M r j := by
  rw [sixth]
  split_ifs <;> omega

/-- `S_N - N ∫ log |p - q| dσ(q)` is the sum of the errors of the bands. -/
private theorem parallelSum_sub_eq {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) {N M : ℕ} {r : ℕ → ℕ}
    (h : Admissible C₁ C₂ N M r) (p : S2) :
    parallelSum N M r p - N * ∫ q : S2, Real.log ‖(p : E3) - q‖ ∂sigma =
      ∑ j ∈ Finset.Icc 1 (2 * M - 1), bandError N M r p j := by
  have hM := h.one_le
  have hN : (N : ℝ) ≠ 0 := by
    have := h.one_le_card hC₁
    positivity
  set H := heightH N (symmR M r) with hH
  set f := meanLog p with hf
  have H0 : H 0 = 1 := heightH_zero _ _
  have Hlast : H (2 * M - 1) = -1 := by
    have := h.heightH_symm hC₁ (j := 2 * M - 1) le_rfl
    rw [Nat.sub_self, ← hH, H0] at this
    linarith
  have Hmem (j : ℕ) (hj : j ≤ 2 * M - 1) : H j ∈ Icc (-1 : ℝ) 1 := by
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · rw [H0]; norm_num
    rcases hj.eq_or_lt with rfl | h1
    · rw [Hlast]; norm_num
    exact Ioo_subset_Icc_self (h.heightH_mem hC₁ h0 (by omega))
  have Hstep (j : ℕ) (h1 : 1 ≤ j) : H (j - 1) - H j = 2 * ((symmR M r j : ℝ) / N) := by
    have := heighth_add_sub (N := N) (r := symmR M r) h1
    rw [← hH] at this
    linarith [this.1, this.2]
  have Hle (j : ℕ) (h1 : 1 ≤ j) : H j ≤ H (j - 1) := by
    have : (0 : ℝ) ≤ (symmR M r j : ℝ) / N := by positivity
    linarith [Hstep j h1]
  have hpos (j : ℕ) (hj : j ∈ Finset.Icc 1 (2 * M - 1)) : (symmR M r j : ℝ) ≠ 0 := by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
    have hm : (0 : ℝ) < (min j (2 * M - j) : ℕ) := by exact_mod_cast (by omega :
      0 < min j (2 * M - j))
    exact ((mul_pos hC₁ hm).trans_le (h.symmR_bounds h1 h2).1).ne'
  -- the integral over the sphere is the sum of the integrals over the bands
  have hsum : ∫ q : S2, Real.log ‖(p : E3) - q‖ ∂sigma =
      ∑ j ∈ Finset.Icc 1 (2 * M - 1),
        ∫ w in band (H j) (H (j - 1)), Real.log ‖(p : E3) - w‖ ∂sigma := by
    have hb (j : ℕ) (hj : j ∈ Finset.Icc 1 (2 * M - 1)) :
        ∫ w in band (H j) (H (j - 1)), Real.log ‖(p : E3) - w‖ ∂sigma =
          1 / 2 * ∫ t in H j..H (j - 1), f t := by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
      exact setIntegral_band_log p (Hmem j h2).1 (Hle j h1) (Hmem (j - 1) (by omega)).2
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume)
      (a := fun k ↦ H (2 * M - 1 - k)) (n := 2 * M - 1) fun k _ ↦
        intervalIntegrable_meanLog p (Hmem _ (by omega)) (Hmem _ (by omega))
    simp only [Nat.sub_self, Nat.sub_zero, Hlast, H0] at hadj
    have hrefl : ∑ j ∈ Finset.Icc 1 (2 * M - 1), ∫ t in H j..H (j - 1), f t =
        ∑ k ∈ Finset.range (2 * M - 1),
          ∫ t in H (2 * M - 1 - k)..H (2 * M - 1 - (k + 1)), f t := by
      refine Finset.sum_nbij' (fun j ↦ 2 * M - 1 - j) (fun k ↦ 2 * M - 1 - k) ?_ ?_ ?_ ?_ ?_
      iterate 4
        intro j hj
        simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢
        omega
      intro j hj
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
      rw [show 2 * M - 1 - (2 * M - 1 - j) = j by omega,
        show 2 * M - 1 - (2 * M - 1 - j + 1) = j - 1 by omega]
    rw [Finset.sum_congr rfl hb, ← Finset.mul_sum, hrefl, hadj, hf, integral_meanLog,
      integral_log_norm_sub]
  have hedge : ∑ j ∈ Finset.Icc 1 (2 * M - 2), (nEdge M r j : ℝ) * f (H j) =
      ∑ j ∈ Finset.Icc 1 (2 * M - 1), (sixth M r j : ℝ) * (f (H (j - 1)) + f (H j)) := by
    have := sum_edge (n := 2 * M - 1) (fun j ↦ (sixth M r j : ℝ)) (fun j ↦ f (H j))
      (by omega) (by simp [sixth]) (by simp [sixth])
    rw [show 2 * M - 1 - 1 = 2 * M - 2 by omega] at this
    simpa only [nEdge, Nat.cast_add] using this
  rw [parallelSum, ← hH, ← hf, hedge, hsum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hR := hpos j hj
  rw [bandError, ← hH, ← hf]
  field_simp

/-- The errors of the two polar caps. -/
private theorem abs_bandError_cap {C₁ C₂ K : ℝ} (hC₁ : 0 < C₁) {N M : ℕ} {r : ℕ → ℕ}
    (h : Admissible C₁ C₂ N M r) (p : S2)
    (hK : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      |meanLog p (1 - ε) - 1 / ε * ∫ w in band (1 - 2 * ε) 1, Real.log ‖(p : E3) - w‖ ∂sigma| ≤
          K ∧
        |meanLog p (-1 + ε) -
          1 / ε * ∫ w in band (-1) (-1 + 2 * ε), Real.log ‖(p : E3) - w‖ ∂sigma| ≤ K)
    {j : ℕ} (hj : j = 1 ∨ j = 2 * M - 1) : |bandError N M r p j| ≤ C₂ * K := by
  have hM := h.one_le
  have hj1 : j ∈ Finset.Icc 1 (2 * M - 1) := Finset.mem_Icc.2 (by omega)
  have hR : symmR M r j = r 1 := by
    rcases hj with rfl | rfl
    · rw [symmR, ite_eq_left hM]
    · rw [symmR_symm le_rfl (by omega), symmR, ite_eq_left hM]
  have h1M : 1 ∈ Finset.Icc 1 M := Finset.mem_Icc.2 ⟨le_rfl, hM⟩
  have hr1 := h.le_r 1 h1M
  have hr2 := h.r_le 1 h1M
  rw [Nat.cast_one, mul_one] at hr1 hr2
  have hN : (0 : ℝ) < N := by exact_mod_cast h.one_le_card hC₁
  have hRN : r 1 ≤ N := by
    rw [← h.sum_symmR, ← hR]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj1
  set ε : ℝ := (r 1 : ℝ) / N with hε
  have hε0 : 0 < ε := div_pos (hC₁.trans_le hr1) hN
  have hε1 : ε ≤ 1 := (div_le_one hN).2 (by exact_mod_cast hRN)
  have hs : sixth M r j = 0 := by rw [sixth, ite_eq_left hj]
  have hn : nMid M r j = r 1 := by rw [nMid, hs, hR]; omega
  have hstep := heighth_add_sub (N := N) (r := symmR M r) (j := j) (by omega)
  rw [hR, ← hε] at hstep
  have key : |meanLog p (heighth N (symmR M r) j) - 1 / ε *
      ∫ w in band (heightH N (symmR M r) j) (heightH N (symmR M r) (j - 1)),
        Real.log ‖(p : E3) - w‖ ∂sigma| ≤ K := by
    rcases hj with rfl | hj'
    · have e0 : heightH N (symmR M r) (1 - 1) = 1 := heightH_zero _ _
      have e1 : heighth N (symmR M r) 1 = 1 - ε := by linarith [hstep.1]
      have e2 : heightH N (symmR M r) 1 = 1 - 2 * ε := by linarith [hstep.2]
      rw [e0, e1, e2]
      exact (hK ε hε0 hε1).1
    · have e0 : heightH N (symmR M r) j = -1 := by
        have := h.heightH_symm hC₁ (j := 2 * M - 1) le_rfl
        rw [Nat.sub_self, heightH_zero] at this
        rw [hj']
        linarith
      have e1 : heighth N (symmR M r) j = -1 + ε := by linarith [hstep.2]
      have e2 : heightH N (symmR M r) (j - 1) = -1 + 2 * ε := by linarith [hstep.1]
      rw [e0, e1, e2]
      exact (hK ε hε0 hε1).2
  rw [bandError, hs, hn, hR, ← hε, Nat.cast_zero, zero_mul, add_zero, ← mul_sub, abs_mul,
    Nat.abs_cast]
  exact mul_le_mul hr2 key (abs_nonneg _) ((hC₁.trans_le hr1).le.trans hr2)

/-- The error of a band between the two caps, from the estimates of Lemmas 5.5 and 5.6. -/
private theorem abs_bandError_le {N M : ℕ} {r : ℕ → ℕ} {p : S2} {j : ℕ} {a b : ℝ}
    (ha : |meanLog p (heighth N (symmR M r) j) - 1 / ((symmR M r j : ℝ) / N) *
      ∫ w in band (heightH N (symmR M r) j) (heightH N (symmR M r) (j - 1)),
        Real.log ‖(p : E3) - w‖ ∂sigma| ≤ a)
    (hb : |1 / 6 * (meanLog p (heightH N (symmR M r) j) +
          4 * meanLog p (heighth N (symmR M r) j) +
          meanLog p (heightH N (symmR M r) (j - 1))) - 1 / ((symmR M r j : ℝ) / N) *
      ∫ w in band (heightH N (symmR M r) j) (heightH N (symmR M r) (j - 1)),
        Real.log ‖(p : E3) - w‖ ∂sigma| ≤ b) :
    |bandError N M r p j| ≤
      (symmR M r j - 6 * sixth M r j : ℕ) * a + 6 * sixth M r j * b := by
  have h6 := six_mul_sixth_le M r j
  set I := 1 / ((symmR M r j : ℝ) / N) *
      ∫ w in band (heightH N (symmR M r) j) (heightH N (symmR M r) (j - 1)),
        Real.log ‖(p : E3) - w‖ ∂sigma with hI
  have e : bandError N M r p j =
      (symmR M r j - 6 * sixth M r j : ℕ) * (meanLog p (heighth N (symmR M r) j) - I) +
        6 * sixth M r j * (1 / 6 * (meanLog p (heightH N (symmR M r) j) +
          4 * meanLog p (heighth N (symmR M r) j) +
          meanLog p (heightH N (symmR M r) (j - 1))) - I) := by
    rw [bandError, ← hI, nMid, Nat.cast_add, Nat.cast_mul, Nat.cast_sub h6, Nat.cast_mul]
    push_cast
    ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)
  · have h0 : (0 : ℝ) ≤ 6 * sixth M r j := by positivity
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left hb h0

/-- The heights of the parallels between the caps: `1 - max(|H_j|, |H_{j-1}|)² ≳ j*²/N` with
`j* = min(j, 2M-j)`. -/
private theorem exists_le_one_sub_max_sq {C₁ : ℝ} (hC₁ : 0 < C₁) (C₂ : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (N M : ℕ) (r : ℕ → ℕ), Admissible C₁ C₂ N M r →
      ∀ j ∈ Finset.Icc 2 (2 * M - 2), ((min j (2 * M - j) : ℕ) : ℝ) ^ 2 / (A * N) ≤
        1 - max |heightH N (symmR M r) j| |heightH N (symmR M r) (j - 1)| ^ 2 := by
  obtain ⟨K, hK, hb⟩ := exists_one_sub_sq_bounds hC₁ C₂
  refine ⟨4 * K, by positivity, fun N M r h j hj ↦ ?_⟩
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
  have hN : (0 : ℝ) < N := by exact_mod_cast h.one_le_card hC₁
  set m := ((min j (2 * M - j) : ℕ) : ℝ) with hm
  have key (k : ℕ) (hk : k ∈ Finset.Icc 1 (2 * M - 2))
      (hmk : min j (2 * M - j) ≤ 2 * min k (2 * M - k)) :
      m ^ 2 / (4 * K * N) ≤ 1 - heightH N (symmR M r) k ^ 2 := by
    have := ((hb N M r h).2.1 k hk).1
    refine le_trans ?_ this
    have hmk' : m ≤ 2 * ((min k (2 * M - k) : ℕ) : ℝ) := by rw [hm]; exact_mod_cast hmk
    have hsq := pow_le_pow_left₀ (by positivity) hmk' 2
    calc m ^ 2 / (4 * K * N)
        ≤ (2 * ((min k (2 * M - k) : ℕ) : ℝ)) ^ 2 / (4 * K * N) := by gcongr
      _ = _ := by field_simp; ring
  have A := key j (Finset.mem_Icc.2 ⟨by omega, h2⟩) (by omega)
  have B := key (j - 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩) (by omega)
  rcases max_cases |heightH N (symmR M r) j| |heightH N (symmR M r) (j - 1)| with
    ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e, sq_abs] <;> assumption

/-- The sum of the errors of the midpoint and Simpson rules in a band without `p`. -/
private theorem quadrature_errors_le {K1 K2 C A m x y : ℝ} (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (hm : 1 ≤ m) (hx5 : x ≤ 5) (hy : 0 ≤ y)
    (hyC : y ≤ C * m) :
    x * (K1 * (C * A / m) ^ 2) + y * (K2 * (C * A / m) ^ 4) ≤
      (5 * K1 * (C * A) ^ 2 + C * K2 * (C * A) ^ 4) * (1 / m ^ 2) := by
  have hm0 : 0 < m := one_pos.trans_le hm
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left (hy.trans hyC) hm0
  have t1 : K1 * (C * A / m) ^ 2 = K1 * (C * A) ^ 2 * (1 / m ^ 2) := by
    rw [div_pow]; ring
  have t2 : C * m * (K2 * (C * A / m) ^ 4) ≤ C * K2 * (C * A) ^ 4 * (1 / m ^ 2) := by
    have : C * m * (K2 * (C * A / m) ^ 4) = C * K2 * (C * A) ^ 4 * (1 / m ^ 3) := by
      rw [div_pow]; field_simp
    rw [this]
    gcongr
    norm_num
  calc _ ≤ 5 * (K1 * (C * A / m) ^ 2) + C * m * (K2 * (C * A / m) ^ 4) := by gcongr
    _ ≤ 5 * (K1 * (C * A) ^ 2 * (1 / m ^ 2)) + C * K2 * (C * A) ^ 4 * (1 / m ^ 2) := by
        rw [t1]; exact add_le_add le_rfl t2
    _ = _ := by ring

/-- The errors of the bands between the two caps. -/
private theorem exists_abs_bandError_le {C₁ : ℝ} (hC₁ : 0 < C₁) (C₂ : ℝ) :
    ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ ∀ (N M : ℕ) (r : ℕ → ℕ), Admissible C₁ C₂ N M r → ∀ p : S2,
      ∀ j ∈ Finset.Icc 2 (2 * M - 2), |bandError N M r p j| ≤
        B * (1 / ((min j (2 * M - j) : ℕ) : ℝ) ^ 2) +
          if (p : E3) 2 ∈ Ioo (heightH N (symmR M r) j) (heightH N (symmR M r) (j - 1))
            then D else 0 := by
  obtain ⟨A, hA, hmax⟩ := exists_le_one_sub_max_sq hC₁ C₂
  obtain ⟨K1, hK1, e1⟩ := lemma5_5_midpoint
  obtain ⟨K2, hK2, e2⟩ := lemma5_5_simpson
  obtain ⟨K3, hK3, e3⟩ := lemma5_6_midpoint
  obtain ⟨K4, hK4, e4⟩ := lemma5_6_simpson
  set C := max C₂ 1
  have hC0 : 0 < C := lt_max_of_lt_right one_pos
  refine ⟨5 * K1 * (C * A) ^ 2 + C * K2 * (C * A) ^ 4, (K3 + K4) * C ^ 2 * A, by positivity,
    by positivity, fun N M r h p j hj ↦ ?_⟩
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
  have hN : (0 : ℝ) < N := by exact_mod_cast h.one_le_card hC₁
  set m := ((min j (2 * M - j) : ℕ) : ℝ) with hm
  have hm1 : 1 ≤ m := by
    rw [hm]; exact_mod_cast (by omega : 1 ≤ min j (2 * M - j))
  have hm0 : 0 < m := one_pos.trans_le hm1
  have hbd := h.symmR_bounds (j := j) (by omega) (by omega)
  rw [← hm] at hbd
  have hRC : (symmR M r j : ℝ) ≤ C * m :=
    hbd.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hm0.le)
  have hR0 : (0 : ℝ) < symmR M r j := (mul_pos hC₁ hm0).trans_le hbd.1
  set ε : ℝ := (symmR M r j : ℝ) / N with hε
  have hε0 : 0 < ε := div_pos hR0 hN
  have hstep := heighth_add_sub (N := N) (r := symmR M r) (j := j) (by omega)
  rw [← hε] at hstep
  have eh1 : heighth N (symmR M r) j - ε = heightH N (symmR M r) j := hstep.2
  have eh2 : heighth N (symmR M r) j + ε = heightH N (symmR M r) (j - 1) := hstep.1
  have hHj := h.heightH_mem hC₁ (j := j) (by omega) h2
  have hHj' := h.heightH_mem hC₁ (j := j - 1) (by omega) (by omega)
  set d := 1 - max |heightH N (symmR M r) j| |heightH N (symmR M r) (j - 1)| ^ 2 with hd
  have hdm : m ^ 2 / (A * N) ≤ d := hmax N M r h j hj
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hdm
  have hratio : ε / d ≤ C * A / m := by
    calc ε / d ≤ (C * m / N) / (m ^ 2 / (A * N)) :=
          div_le_div₀ (by positivity) (div_le_div_of_nonneg_right hRC hN.le)
            (by positivity) hdm
      _ = C * A / m := by field_simp
  have h6 := six_mul_sixth_le M r j
  have hrem : symmR M r j - 6 * sixth M r j ≤ 5 := by
    have h1' : j ≠ 1 := by omega
    have h2' : j ≠ 2 * M - 1 := by omega
    rw [sixth, ite_eq_right (not_or.2 ⟨h1', h2'⟩)]
    omega
  have hsplit : ((symmR M r j - 6 * sixth M r j : ℕ) : ℝ) + 6 * sixth M r j = symmR M r j := by
    exact_mod_cast Nat.sub_add_cancel h6
  have h6s : (0 : ℝ) ≤ 6 * sixth M r j := by positivity
  split_ifs with hc
  · have hc' : (p : E3) 2 ∈ Icc (heightH N (symmR M r) j) (heightH N (symmR M r) (j - 1)) :=
      Ioo_subset_Icc_self hc
    have a3 := e3 p (heighth N (symmR M r) j) ε hε0 (by rw [eh1]; exact hHj.1)
      (by rw [eh2]; exact hHj'.2) (by rwa [eh1, eh2])
    have a4 := e4 p (heighth N (symmR M r) j) ε hε0 (by rw [eh1]; exact hHj.1)
      (by rw [eh2]; exact hHj'.2) (by rwa [eh1, eh2])
    rw [eh1, eh2] at a3 a4
    have hdc : d ≤ 1 - (p : E3) 2 ^ 2 := by
      have : |(p : E3) 2| ≤ max |heightH N (symmR M r) j| |heightH N (symmR M r) (j - 1)| :=
        abs_le_max_abs_abs hc'.1 hc'.2
      have := pow_le_pow_left₀ (abs_nonneg _) this 2
      rw [sq_abs] at this
      rw [hd]; linarith
    have hq : ε / (1 - (p : E3) 2 ^ 2) ≤ C * A / m :=
      (div_le_div_of_nonneg_left hε0.le hd0 hdc).trans hratio
    have hb := abs_bandError_le (a3.trans (mul_le_mul_of_nonneg_left hq hK3.le))
      (a4.trans (mul_le_mul_of_nonneg_left hq hK4.le))
    refine hb.trans (le_add_of_nonneg_of_le (by positivity) ?_)
    calc _ ≤ ((symmR M r j - 6 * sixth M r j : ℕ) : ℝ) * ((K3 + K4) * (C * A / m)) +
          6 * sixth M r j * ((K3 + K4) * (C * A / m)) := by
          gcongr
          · linarith
          · linarith
      _ = symmR M r j * ((K3 + K4) * (C * A / m)) := by rw [← add_mul, hsplit]
      _ ≤ C * m * ((K3 + K4) * (C * A / m)) :=
          mul_le_mul_of_nonneg_right hRC (by positivity)
      _ = (K3 + K4) * C ^ 2 * A := by field_simp
  · have a1 := e1 p (heighth N (symmR M r) j) ε hε0 (by rw [eh1]; exact hHj.1)
      (by rw [eh2]; exact hHj'.2) (by rwa [eh1, eh2])
    have a2 := e2 p (heighth N (symmR M r) j) ε hε0 (by rw [eh1]; exact hHj.1)
      (by rw [eh2]; exact hHj'.2) (by rwa [eh1, eh2])
    rw [eh1, eh2, ← hd] at a1 a2
    rw [← div_pow] at a1 a2
    have hq0 : 0 ≤ ε / d := by positivity
    have a1' := a1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hratio 2) hK1.le)
    have a2' := a2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hratio 4) hK2.le)
    rw [add_comm (meanLog p _) (4 * _), add_comm, ← add_assoc] at a2'
    have hb := abs_bandError_le (N := N) (M := M) (r := r) (p := p) (j := j) a1'
      (le_of_eq_of_le (by rw [div_eq_inv_mul, one_div]; ring_nf) a2')
    refine hb.trans (le_of_le_of_eq ?_ (add_zero _).symm)
    have h5 : ((symmR M r j - 6 * sixth M r j : ℕ) : ℝ) ≤ 5 := by exact_mod_cast hrem
    have h6C : 6 * (sixth M r j : ℝ) ≤ C * m := le_trans (by exact_mod_cast h6) hRC
    exact quadrature_errors_le hK1.le hK2.le hm1 h5 h6s h6C

/-- **Proposition 6.1.** -/
theorem proposition6_1 {C₁ : ℝ} (hC₁ : 0 < C₁) (C₂ : ℝ) : ∃ K : ℝ, 0 < K ∧
    ∀ (N M : ℕ) (r : ℕ → ℕ), Admissible C₁ C₂ N M r → ∀ p : S2,
      |parallelSum N M r p - N * ∫ q : S2, Real.log ‖(p : E3) - q‖ ∂sigma| ≤ K := by
  obtain ⟨K, hK, cap⟩ := lemma6_2
  obtain ⟨B, D, hB, hD, mid⟩ := exists_abs_bandError_le hC₁ C₂
  set C := max C₂ 1
  refine ⟨2 * (C * K) + B * 4 + D + 1, by positivity, fun N M r h p ↦ ?_⟩
  have hM := h.one_le
  rw [parallelSum_sub_eq hC₁ h p]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  set S := Finset.Icc 2 (2 * M - 2) with hS
  -- the caps
  have hcap (j : ℕ) (hj : j = 1 ∨ j = 2 * M - 1) : |bandError N M r p j| ≤ C * K :=
    (abs_bandError_cap hC₁ h p (cap p) hj).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hK.le)
  have hsub : Finset.Icc 1 (2 * M - 1) ⊆ insert 1 (insert (2 * M - 1) S) := fun j hj ↦ by
    simp only [hS, Finset.mem_insert, Finset.mem_Icc] at hj ⊢
    omega
  have hins (a : ℕ) (T : Finset ℕ) :
      ∑ j ∈ insert a T, |bandError N M r p j| ≤
        |bandError N M r p a| + ∑ j ∈ T, |bandError N M r p j| := by
    by_cases ha : a ∈ T
    · rw [Finset.insert_eq_of_mem ha]
      exact le_add_of_nonneg_left (abs_nonneg _)
    · rw [Finset.sum_insert ha]
  -- the bands between the caps; only one of them can contain the height of `p`
  set I : ℕ → Set ℝ := fun j ↦
    Ioo (heightH N (symmR M r) j) (heightH N (symmR M r) (j - 1))
  have hone : ∑ j ∈ S, (if (p : E3) 2 ∈ I j then D else 0) ≤ D := by
    have hanti (i k : ℕ) (hk : k ∈ S) (hik : i < k) (h1 : (p : E3) 2 ∈ I i)
        (h2 : (p : E3) 2 ∈ I k) : False := by
      have hk' := (Finset.mem_Icc.1 hk).2
      have hle : heightH N (symmR M r) (k - 1) ≤ heightH N (symmR M r) i := by
        rcases (show i ≤ k - 1 by omega).eq_or_lt with e | lt
        · rw [e]
        · exact (h.heightH_lt hC₁ lt (by omega)).le
      exact lt_irrefl _ (((h2.2.trans_le hle).trans h1.1))
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_of_le_one_left hD ?_
    have : (S.filter fun j ↦ (p : E3) 2 ∈ I j).card ≤ 1 := by
      refine Finset.card_le_one.2 fun i hi k hk ↦ ?_
      rw [Finset.mem_filter] at hi hk
      rcases lt_trichotomy i k with lt | e | lt
      · exact (hanti i k hk.1 lt hi.2 hk.2).elim
      · exact e
      · exact (hanti k i hi.1 lt hk.2 hi.2).elim
    exact_mod_cast this
  have hmid : ∑ j ∈ S, |bandError N M r p j| ≤ B * 4 + D := by
    refine (Finset.sum_le_sum fun j hj ↦ mid N M r h p j hj).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (sum_one_div_min_sq_le M) hB) hone
  have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub
    fun j _ _ ↦ abs_nonneg (bandError N M r p j)).trans (hins _ _)
  linarith [hins (2 * M - 1) S, hcap 1 (Or.inl rfl), hcap _ (Or.inr rfl)]

end OptimalCondition
