/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalCondition.Parallel

/-!
# The parallels and the point sets (Section 4)

The heights `H_j`, `h_j`, the estimates (12), (13), Lemmas 4.2 and 4.3, and the consequences for the
set `𝒫_N`: it has `N` points, it is uniformly separated and relatively dense. The constants depend
only on the constants `C₁, C₂` of the admissible integers.
-/

public section

open Set Metric

namespace OptimalCondition

variable {C₁ C₂ : ℝ} {N M : ℕ} {r : ℕ → ℕ}

/-! ### The heights -/

/-- `N ≥ 1`. -/
theorem Admissible.one_le_card (h : Admissible C₁ C₂ N M r) (hC₁ : 0 < C₁) :
    1 ≤ N := by
  have h1 := h.le_r M (Finset.mem_Icc.2 ⟨h.one_le, le_rfl⟩)
  have h2 : (0:ℝ) < r M := lt_of_lt_of_le (mul_pos hC₁ (by exact_mod_cast h.one_le)) h1
  have h3 : 0 < r M := by exact_mod_cast h2
  have := h.sum_eq
  omega

private theorem sum_Icc_cast (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

/-- The sum `r₁ + ⋯ + r_n` is comparable to `n (n + 1) / 2`. -/
private theorem Admissible.sum_bounds (h : Admissible C₁ C₂ N M r) {n : ℕ} (hn : n ≤ M) :
    C₁ * (n * (n + 1) / 2) ≤ ∑ k ∈ Finset.Icc 1 n, (r k : ℝ) ∧
      ∑ k ∈ Finset.Icc 1 n, (r k : ℝ) ≤ C₂ * (n * (n + 1) / 2) := by
  have hk : ∀ k ∈ Finset.Icc 1 n, k ∈ Finset.Icc 1 M := fun k hk ↦
    Finset.Icc_subset_Icc_right hn hk
  rw [← sum_Icc_cast, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun k h' ↦ h.le_r k (hk k h'),
    Finset.sum_le_sum fun k h' ↦ h.r_le k (hk k h')⟩

/-- `C₁ M² ≤ N ≤ C₂ M²`. -/
theorem Admissible.sq_bounds (h : Admissible C₁ C₂ N M r) :
    C₁ * M ^ 2 ≤ N ∧ (N : ℝ) ≤ C₂ * M ^ 2 := by
  have hM : M ∈ Finset.Icc 1 M := Finset.mem_Icc.2 ⟨h.one_le, le_rfl⟩
  have h1 := h.le_r M hM
  have h2 := h.r_le M hM
  obtain ⟨h3, h4⟩ := h.sum_bounds (Nat.sub_le M 1)
  have e : (N : ℝ) = r M + 2 * ∑ k ∈ Finset.Icc 1 (M - 1), (r k : ℝ) := by
    exact_mod_cast h.sum_eq
  rw [Nat.cast_sub h.one_le, Nat.cast_one] at h3 h4
  exact ⟨by linarith, by linarith⟩

/-- `r_{2M-j} = r_j`. -/
theorem symmR_symm {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 2 * M - 1) :
    symmR M r (2 * M - j) = symmR M r j := by
  unfold symmR
  split_ifs <;> congr 1 <;> omega

/-- The size of the symmetric sequence. -/
theorem Admissible.symmR_bounds (h : Admissible C₁ C₂ N M r) {j : ℕ} (h1 : 1 ≤ j)
    (h2 : j ≤ 2 * M - 1) :
    C₁ * (min j (2 * M - j) : ℕ) ≤ symmR M r j ∧
      (symmR M r j : ℝ) ≤ C₂ * (min j (2 * M - j) : ℕ) := by
  unfold symmR
  split_ifs with hj
  · rw [min_eq_left (by omega : j ≤ 2 * M - j)]
    exact ⟨h.le_r j (Finset.mem_Icc.2 ⟨h1, hj⟩), h.r_le j (Finset.mem_Icc.2 ⟨h1, hj⟩)⟩
  · rw [min_eq_right (by omega : 2 * M - j ≤ j)]
    have hm : 2 * M - j ∈ Finset.Icc 1 M := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    exact ⟨h.le_r _ hm, h.r_le _ hm⟩

/-- `N = r₁ + ⋯ + r_{2M-1}`. -/
theorem Admissible.sum_symmR (h : Admissible C₁ C₂ N M r) :
    ∑ j ∈ Finset.Icc 1 (2 * M - 1), symmR M r j = N := by
  have hM := h.one_le
  have a : Finset.Icc 1 (2 * M - 1) = Finset.Ico 1 (2 * M) := by
    ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have b : Finset.Icc 1 (M - 1) = Finset.Ico 1 M := by
    ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have c : ∑ j ∈ Finset.Ico (M + 1) (2 * M), symmR M r j =
      ∑ j ∈ Finset.Ico 1 M, symmR M r (2 * M - j) := by
    rw [Finset.sum_Ico_reflect _ _ (by omega)]
    congr 2; omega
  have d : ∑ j ∈ Finset.Ico 1 M, symmR M r (2 * M - j) = ∑ j ∈ Finset.Ico 1 M, symmR M r j :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [Finset.mem_Ico] at hj
      exact symmR_symm hj.1 (by omega)
  have e : ∑ j ∈ Finset.Ico 1 M, symmR M r j = ∑ j ∈ Finset.Ico 1 M, r j :=
    Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Finset.mem_Ico.1 hj).2.le
  have eM : symmR M r M = r M := ite_eq_left le_rfl
  rw [a, ← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ M + 1) (by omega : M + 1 ≤ 2 * M),
    Finset.sum_Ico_succ_top hM, c, d, e, eM]
  have := h.sum_eq
  rw [b] at this
  omega

/-- For `j ≤ M` the heights `H_j` depend only on `r₁, …, r_M`. -/
theorem heightH_symmR (N : ℕ) (r : ℕ → ℕ) {j : ℕ} (h : j ≤ M) :
    heightH N (symmR M r) j = heightH N r j := by
  simp only [heightH]; congr 2
  exact Finset.sum_congr rfl fun k hk ↦ by simp [symmR, (Finset.mem_Icc.1 hk).2.trans h]

/-- For `j ≤ M` the heights `h_j` depend only on `r₁, …, r_M`. -/
theorem heighth_symmR (N : ℕ) (r : ℕ → ℕ) {j : ℕ} (h : j ≤ M) :
    heighth N (symmR M r) j = heighth N r j := by
  have e : ∑ k ∈ Finset.Icc 1 (j - 1), (symmR M r k : ℝ) = ∑ k ∈ Finset.Icc 1 (j - 1), (r k : ℝ) :=
    Finset.sum_congr rfl fun k hk ↦ by
      have := (Finset.mem_Icc.1 hk).2
      rw [symmR, ite_eq_left (by omega)]
  rw [heighth, heighth, e, symmR, ite_eq_left h]

/-- `H₀ = 1`. -/
theorem heightH_zero (N : ℕ) (r : ℕ → ℕ) : heightH N r 0 = 1 := by
  simp [heightH]

/-- `h_j + r_j/N = H_{j-1}` and `h_j - r_j/N = H_j`. -/
theorem heighth_add_sub {j : ℕ} (h1 : 1 ≤ j) :
    heighth N r j + r j / N = heightH N r (j - 1) ∧
      heighth N r j - r j / N = heightH N r j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simp only [heightH, heighth, Nat.add_sub_cancel, Finset.sum_Icc_succ_top (Nat.le_add_left 1 k)]
  constructor <;> ring

private theorem heighth_eq_mid {j : ℕ} (h1 : 1 ≤ j) :
    heighth N r j = (heightH N r (j - 1) + heightH N r j) / 2 := by
  obtain ⟨a, b⟩ := heighth_add_sub (N := N) (r := r) h1
  linarith

/-- The partial sums of the symmetric sequence, from both ends. -/
private theorem Admissible.sum_symmR_add (h : Admissible C₁ C₂ N M r) {j : ℕ}
    (h2 : j ≤ 2 * M - 1) :
    ∑ k ∈ Finset.Icc 1 (2 * M - 1 - j), symmR M r k + ∑ k ∈ Finset.Icc 1 j, symmR M r k = N := by
  induction j with
  | zero => simpa using h.sum_symmR
  | succ j ih =>
    have e : 2 * M - 1 - j = (2 * M - 1 - (j + 1)) + 1 := by omega
    have e' : 2 * M - 1 - (j + 1) + 1 = 2 * M - (j + 1) := by omega
    have ih' := ih (by omega)
    rw [e, Finset.sum_Icc_succ_top (by omega), e', symmR_symm (by omega) h2] at ih'
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 j)]
    omega

private theorem Admissible.heightH_symm' (h : Admissible C₁ C₂ N M r) (hC₁ : 0 < C₁) {j : ℕ}
    (h2 : j ≤ 2 * M - 1) :
    heightH N (symmR M r) (2 * M - 1 - j) = -heightH N (symmR M r) j := by
  have hN : (N : ℝ) ≠ 0 := by
    have := h.one_le_card hC₁
    positivity
  have e : ∑ k ∈ Finset.Icc 1 (2 * M - 1 - j), (symmR M r k : ℝ) =
      N - ∑ k ∈ Finset.Icc 1 j, (symmR M r k : ℝ) := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast h.sum_symmR_add h2
  simp only [heightH, e]
  field_simp
  ring

/-- `h_{2M-j} = -h_j`. -/
theorem Admissible.heighth_symm (h : Admissible C₁ C₂ N M r) (hC₁ : 0 < C₁) {j : ℕ} (h1 : 1 ≤ j)
    (h2 : j ≤ 2 * M - 1) :
    heighth N (symmR M r) (2 * M - j) = -heighth N (symmR M r) j := by
  have a : 2 * M - j = 2 * M - 1 - (j - 1) := by omega
  have b : 2 * M - j - 1 = 2 * M - 1 - j := by omega
  rw [heighth_eq_mid (by omega : 1 ≤ 2 * M - j), heighth_eq_mid h1, b, h.heightH_symm' hC₁ h2, a,
    h.heightH_symm' hC₁ (by omega)]
  ring

/-- `H_{2M-1-j} = -H_j`. -/
theorem Admissible.heightH_symm (h : Admissible C₁ C₂ N M r) (hC₁ : 0 < C₁) {j : ℕ}
    (h2 : j ≤ 2 * M - 1) :
    heightH N (symmR M r) (2 * M - 1 - j) = -heightH N (symmR M r) j := by
  exact h.heightH_symm' hC₁ h2

/-- (12) for the heights `h_j`, `1 ≤ j ≤ M`. -/
theorem Admissible.heighth_bounds (h : Admissible C₁ C₂ N M r) {j : ℕ}
    (h1 : 1 ≤ j) (h2 : j ≤ M) :
    1 - C₂ * j ^ 2 / N ≤ heighth N (symmR M r) j ∧
      heighth N (symmR M r) j ≤ 1 - C₁ * j ^ 2 / N := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  obtain ⟨s1, s2⟩ := h.sum_bounds (by omega : k ≤ M)
  have hm : k + 1 ∈ Finset.Icc 1 M := Finset.mem_Icc.2 ⟨h1, h2⟩
  have r1 := h.le_r _ hm
  have r2 := h.r_le _ hm
  have e : heighth N r (k + 1) =
      1 - (2 * ∑ i ∈ Finset.Icc 1 k, (r i : ℝ) + r (k + 1)) / N := by
    rw [heighth, Nat.add_sub_cancel]; ring
  have l : C₁ * ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * ∑ i ∈ Finset.Icc 1 k, (r i : ℝ) + r (k + 1) := by
    push_cast at r1 ⊢; linarith
  have u : 2 * ∑ i ∈ Finset.Icc 1 k, (r i : ℝ) + r (k + 1) ≤ C₂ * ((k + 1 : ℕ) : ℝ) ^ 2 := by
    push_cast at r2 ⊢; linarith
  have l' := div_le_div_of_nonneg_right l (Nat.cast_nonneg (α := ℝ) N)
  have u' := div_le_div_of_nonneg_right u (Nat.cast_nonneg (α := ℝ) N)
  rw [heighth_symmR N r h2, e]
  constructor <;> linarith

/-- (12) for the heights `H_j`, `0 ≤ j ≤ M`. -/
theorem Admissible.heightH_bounds (h : Admissible C₁ C₂ N M r) {j : ℕ}
    (h2 : j ≤ M) :
    1 - C₂ * (j * (j + 1)) / N ≤ heightH N (symmR M r) j ∧
      heightH N (symmR M r) j ≤ 1 - C₁ * (j * (j + 1)) / N := by
  obtain ⟨s1, s2⟩ := h.sum_bounds h2
  have e : heightH N r j = 1 - (2 * ∑ i ∈ Finset.Icc 1 j, (r i : ℝ)) / N := by
    rw [heightH]; ring
  have l : C₁ * (j * (j + 1)) ≤ 2 * ∑ i ∈ Finset.Icc 1 j, (r i : ℝ) := by linarith
  have u : 2 * ∑ i ∈ Finset.Icc 1 j, (r i : ℝ) ≤ C₂ * (j * (j + 1)) := by linarith
  have l' := div_le_div_of_nonneg_right l (Nat.cast_nonneg (α := ℝ) N)
  have u' := div_le_div_of_nonneg_right u (Nat.cast_nonneg (α := ℝ) N)
  rw [heightH_symmR N r h2, e]
  constructor <;> linarith

/-- (13) for the heights `h_{2M-j}`, `1 ≤ j ≤ M`. -/
theorem Admissible.heighth_bounds' (h : Admissible C₁ C₂ N M r) (hC₁ : 0 < C₁) {j : ℕ}
    (h1 : 1 ≤ j) (h2 : j ≤ M) :
    -1 + C₁ * j ^ 2 / N ≤ heighth N (symmR M r) (2 * M - j) ∧
      heighth N (symmR M r) (2 * M - j) ≤ -1 + C₂ * j ^ 2 / N := by
  have hM := h.one_le
  obtain ⟨a, b⟩ := h.heighth_bounds h1 h2
  rw [h.heighth_symm hC₁ h1 (by omega)]
  constructor <;> linarith

/-- (13) for the heights `H_{2M-j}`, `1 ≤ j ≤ M`. -/
theorem Admissible.heightH_bounds' (h : Admissible C₁ C₂ N M r) (hC₁ : 0 < C₁) {j : ℕ}
    (h1 : 1 ≤ j) (h2 : j ≤ M) :
    -1 + C₁ * (j * (j - 1)) / N ≤ heightH N (symmR M r) (2 * M - j) ∧
      heightH N (symmR M r) (2 * M - j) ≤ -1 + C₂ * (j * (j - 1)) / N := by
  have hM := h.one_le
  obtain ⟨a, b⟩ := h.heightH_bounds (by omega : j - 1 ≤ M)
  have e : 2 * M - j = 2 * M - 1 - (j - 1) := by omega
  have c : ((j - 1 : ℕ) : ℝ) * (((j - 1 : ℕ) : ℝ) + 1) = j * (j - 1) := by
    rw [Nat.cast_sub h1]; push_cast; ring
  rw [c] at a b
  rw [e, h.heightH_symm hC₁ (by omega)]
  constructor <;> linarith

/-- The heights `H_j` decrease. -/
theorem Admissible.heightH_lt (h : Admissible C₁ C₂ N M r) (hC₁ : 0 < C₁) {i j : ℕ}
    (hij : i < j) (h2 : j ≤ 2 * M - 1) :
    heightH N (symmR M r) j < heightH N (symmR M r) i := by
  have hN : (0 : ℝ) < N := by
    have := h.one_le_card hC₁
    positivity
  have pos : ∀ k ∈ Finset.Icc 1 j, (0 : ℝ) < symmR M r k := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    have hm : 1 ≤ min k (2 * M - k) := by omega
    exact lt_of_lt_of_le (mul_pos hC₁ (by exact_mod_cast hm))
      (h.symmR_bounds hk.1 (hk.2.trans h2)).1
  have hs : ∑ k ∈ Finset.Icc 1 i, (symmR M r k : ℝ) < ∑ k ∈ Finset.Icc 1 j, (symmR M r k : ℝ) := by
    have hj : j ∈ Finset.Icc 1 j := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
    exact Finset.sum_lt_sum_of_subset (Finset.Icc_subset_Icc_right hij.le) hj
      (by simp only [Finset.mem_Icc]; omega) (pos j hj) fun k hk _ ↦ (pos k hk).le
  unfold heightH
  gcongr

private theorem Admissible.heightH_anti (h : Admissible C₁ C₂ N M r) (hC₁ : 0 < C₁) {i j : ℕ}
    (hij : i ≤ j) (h2 : j ≤ 2 * M - 1) :
    heightH N (symmR M r) j ≤ heightH N (symmR M r) i := by
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (h.heightH_lt hC₁ hlt h2).le

private theorem Admissible.heightH_last (h : Admissible C₁ C₂ N M r) (hC₁ : 0 < C₁) :
    heightH N (symmR M r) (2 * M - 1) = -1 := by
  have := h.heightH_symm hC₁ (j := 0) (Nat.zero_le _)
  rwa [Nat.sub_zero, heightH_zero] at this

private theorem Admissible.heightH_mem_Icc (h : Admissible C₁ C₂ N M r) (hC₁ : 0 < C₁) {j : ℕ}
    (h2 : j ≤ 2 * M - 1) : heightH N (symmR M r) j ∈ Icc (-1 : ℝ) 1 := by
  constructor
  · rw [← h.heightH_last hC₁]
    exact h.heightH_anti hC₁ h2 le_rfl
  · rw [← heightH_zero N (symmR M r)]
    exact h.heightH_anti hC₁ (Nat.zero_le _) h2

/-- `H_j < h_j < H_{j-1}`. -/
private theorem Admissible.heighth_between (h : Admissible C₁ C₂ N M r) (hC₁ : 0 < C₁) {j : ℕ}
    (h1 : 1 ≤ j) (h2 : j ≤ 2 * M - 1) :
    heightH N (symmR M r) j < heighth N (symmR M r) j ∧
      heighth N (symmR M r) j < heightH N (symmR M r) (j - 1) := by
  have a := h.heightH_lt hC₁ (by omega : j - 1 < j) h2
  have b := heighth_eq_mid (N := N) (r := symmR M r) h1
  constructor <;> linarith

/-- The heights `h_j` are in `(-1, 1)`. -/
theorem Admissible.heighth_mem (h : Admissible C₁ C₂ N M r) (hC₁ : 0 < C₁) {j : ℕ} (h1 : 1 ≤ j)
    (h2 : j ≤ 2 * M - 1) : heighth N (symmR M r) j ∈ Ioo (-1 : ℝ) 1 := by
  obtain ⟨a, b⟩ := h.heighth_between hC₁ h1 h2
  exact ⟨(h.heightH_mem_Icc hC₁ h2).1.trans_lt a,
    b.trans_le (h.heightH_mem_Icc hC₁ (by omega)).2⟩

/-- The heights `H_j`, `1 ≤ j ≤ 2M-2`, are in `(-1, 1)`. -/
theorem Admissible.heightH_mem (h : Admissible C₁ C₂ N M r) (hC₁ : 0 < C₁) {j : ℕ} (h1 : 1 ≤ j)
    (h2 : j ≤ 2 * M - 2) : heightH N (symmR M r) j ∈ Ioo (-1 : ℝ) 1 := by
  have a := h.heightH_lt hC₁ (by omega : 0 < j) (by omega)
  have b := h.heightH_lt hC₁ (by omega : j < 2 * M - 1) le_rfl
  rw [heightH_zero] at a
  rw [h.heightH_last hC₁] at b
  exact ⟨b, a⟩

/-- Every point of the sphere is in a band `B_ℓ`. -/
theorem Admissible.exists_mem_band (h : Admissible C₁ C₂ N M r) (hC₁ : 0 < C₁) (p : S2) :
    ∃ l ∈ Finset.Icc 1 (2 * M - 1),
      p ∈ band (heightH N (symmR M r) l) (heightH N (symmR M r) (l - 1)) := by
  have hM := h.one_le
  have hc := height_mem p
  have ex : ∃ j, 1 ≤ j ∧ heightH N (symmR M r) j ≤ (p : E3) 2 :=
    ⟨2 * M - 1, by omega, by rw [h.heightH_last hC₁]; exact hc.1⟩
  classical
  obtain ⟨l1, l2⟩ := Nat.find_spec ex
  have l3 : Nat.find ex ≤ 2 * M - 1 :=
    Nat.find_le ⟨by omega, by rw [h.heightH_last hC₁]; exact hc.1⟩
  refine ⟨Nat.find ex, Finset.mem_Icc.2 ⟨l1, l3⟩, l2, ?_⟩
  rcases l1.eq_or_lt with e | e
  · rw [← e, Nat.sub_self, heightH_zero]
    exact hc.2
  · have := Nat.find_min ex (by omega : Nat.find ex - 1 < Nat.find ex)
    rw [not_and] at this
    exact (not_le.1 (this (by omega))).le

/-! ### Lemmas 4.2 and 4.3 -/

private theorem Admissible.le_const (h : Admissible C₁ C₂ N M r) : C₁ ≤ C₂ := by
  have hm : 1 ∈ Finset.Icc 1 M := Finset.mem_Icc.2 ⟨le_rfl, h.one_le⟩
  simpa using (h.le_r 1 hm).trans (h.r_le 1 hm)

/-- The numbers `1 - h_j²` for `j ≤ M`. -/
private theorem Admissible.one_sub_heighth_sq (h : Admissible C₁ C₂ N M r) (hC₁ : 0 < C₁) {j : ℕ}
    (h1 : 1 ≤ j) (h2 : j ≤ M) :
    C₁ * ((j : ℝ) ^ 2 / N) ≤ 1 - heighth N (symmR M r) j ^ 2 ∧
      1 - heighth N (symmR M r) j ^ 2 ≤ 2 * C₂ * ((j : ℝ) ^ 2 / N) := by
  have hM := h.one_le
  obtain ⟨a, b⟩ := h.heighth_bounds h1 h2
  rw [mul_div_assoc] at a b
  have h0 : 0 ≤ heighth N (symmR M r) j := by
    have s := h.heighth_symm hC₁ (j := M) hM (by omega)
    rw [show 2 * M - M = M by omega] at s
    rcases h2.eq_or_lt with rfl | hlt
    · linarith
    · have c := (h.heighth_between hC₁ h1 (by omega)).1
      have d := h.heightH_anti hC₁ (show j ≤ M - 1 by omega) (by omega)
      have e := (h.heighth_between hC₁ hM (by omega)).2
      linarith
  have h3 := (h.heighth_mem hC₁ h1 (by omega)).2
  constructor
  · nlinarith
  · nlinarith

/-- `H_j ≥ 0` for `j < M`. -/
private theorem Admissible.heightH_nonneg (h : Admissible C₁ C₂ N M r) (hC₁ : 0 < C₁) {j : ℕ}
    (h2 : j < M) : 0 ≤ heightH N (symmR M r) j := by
  have s := h.heightH_symm hC₁ (j := M - 1) (by omega)
  rw [show 2 * M - 1 - (M - 1) = M by omega] at s
  have a := h.heightH_lt hC₁ (show M - 1 < M by omega) (by omega)
  have b := h.heightH_anti hC₁ (show j ≤ M - 1 by omega) (by omega)
  linarith

private theorem Admissible.one_sub_heightH_sq_of_lt (h : Admissible C₁ C₂ N M r) (hC₁ : 0 < C₁)
    {j : ℕ} (h2 : j < M) :
    C₁ * (j * (j + 1) / N) ≤ 1 - heightH N (symmR M r) j ^ 2 ∧
      1 - heightH N (symmR M r) j ^ 2 ≤ 2 * C₂ * (j * (j + 1) / N) := by
  obtain ⟨a, b⟩ := h.heightH_bounds h2.le
  rw [mul_div_assoc] at a b
  have h0 := h.heightH_nonneg hC₁ h2
  have h3 := (h.heightH_mem_Icc hC₁ (show j ≤ 2 * M - 1 by omega)).2
  constructor
  · nlinarith
  · nlinarith

/-- The numbers `1 - h_j²` and `1 - H_j²` are comparable to `m²/N`. -/
private theorem Admissible.one_sub_sq_core (h : Admissible C₁ C₂ N M r) (hC₁ : 0 < C₁) {j m : ℕ}
    (h1 : 1 ≤ j) (h2 : j ≤ 2 * M - 1) (hm : m = min j (2 * M - j)) :
    (C₁ / 2 * ((m : ℝ) ^ 2 / N) ≤ 1 - heighth N (symmR M r) j ^ 2 ∧
      1 - heighth N (symmR M r) j ^ 2 ≤ 4 * C₂ * ((m : ℝ) ^ 2 / N)) ∧
    (j ≤ 2 * M - 2 → C₁ / 2 * ((m : ℝ) ^ 2 / N) ≤ 1 - heightH N (symmR M r) j ^ 2 ∧
      1 - heightH N (symmR M r) j ^ 2 ≤ 4 * C₂ * ((m : ℝ) ^ 2 / N)) := by
  have hC₂ : 0 < C₂ := hC₁.trans_le h.le_const
  have hE : 0 ≤ (m : ℝ) ^ 2 / N := by positivity
  constructor
  · have key : C₁ * ((m : ℝ) ^ 2 / N) ≤ 1 - heighth N (symmR M r) j ^ 2 ∧
        1 - heighth N (symmR M r) j ^ 2 ≤ 2 * C₂ * ((m : ℝ) ^ 2 / N) := by
      rcases le_or_gt j M with hj | hj
      · obtain rfl : m = j := by omega
        exact h.one_sub_heighth_sq hC₁ h1 hj
      · obtain rfl : m = 2 * M - j := by omega
        have s := h.heighth_symm hC₁ h1 h2
        have k := h.one_sub_heighth_sq hC₁ (j := 2 * M - j) (by omega) (by omega)
        rwa [s, neg_sq] at k
    constructor <;> nlinarith [key.1, key.2]
  · intro h3
    rcases lt_or_ge j M with hj | hj
    · obtain rfl : m = j := by omega
      obtain ⟨a, b⟩ := h.one_sub_heightH_sq_of_lt hC₁ hj
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast h1
      have c : (m : ℝ) ^ 2 / N ≤ m * (m + 1) / N := by gcongr; nlinarith
      have d : (m : ℝ) * (m + 1) / N ≤ 2 * ((m : ℝ) ^ 2 / N) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)
      constructor <;> nlinarith
    · obtain ⟨i, hi⟩ : ∃ i, i = 2 * M - 1 - j := ⟨_, rfl⟩
      obtain rfl : m = i + 1 := by omega
      have s := h.heightH_symm hC₁ h2
      rw [← hi] at s
      obtain ⟨a, b⟩ := h.one_sub_heightH_sq_of_lt hC₁ (j := i) (by omega)
      rw [s, neg_sq] at a b
      have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
      have c : ((i + 1 : ℕ) : ℝ) ^ 2 / N ≤ 2 * ((i : ℝ) * (i + 1) / N) := by
        rw [← mul_div_assoc]; gcongr; push_cast; nlinarith
      have d : (i : ℝ) * (i + 1) / N ≤ ((i + 1 : ℕ) : ℝ) ^ 2 / N := by
        gcongr; push_cast; nlinarith
      constructor <;> nlinarith

/-- `1 - t² ≲ m²/N` for the heights `t` in the band `B_j`. -/
private theorem Admissible.one_sub_sq_band (h : Admissible C₁ C₂ N M r) (hC₁ : 0 < C₁) {j m : ℕ}
    (h1 : 1 ≤ j) (h2 : j ≤ 2 * M - 1) (hm : m = min j (2 * M - j)) {t : ℝ}
    (ht : t ∈ Icc (heightH N (symmR M r) j) (heightH N (symmR M r) (j - 1))) :
    1 - t ^ 2 ≤ 16 * C₂ * ((m : ℝ) ^ 2 / N) := by
  have hC₂ : 0 < C₂ := hC₁.trans_le h.le_const
  have hE : 0 ≤ (m : ℝ) ^ 2 / N := by positivity
  have hN : (0 : ℝ) < N := by exact_mod_cast h.one_le_card hC₁
  rcases lt_trichotomy j M with hj | hj | hj
  · have a := h.heightH_nonneg hC₁ hj
    have b := ((h.one_sub_sq_core hC₁ h1 h2 hm).2 (by omega)).2
    have c : heightH N (symmR M r) j ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ a ht.1 2
    nlinarith
  · obtain rfl : m = M := by omega
    have a : 1 ≤ C₂ * ((m : ℝ) ^ 2 / N) := by
      rw [← mul_div_assoc, one_le_div hN]
      exact h.sq_bounds.2
    nlinarith [sq_nonneg t]
  · have s := h.heightH_symm hC₁ (j := 2 * M - j) (by omega)
    rw [show 2 * M - 1 - (2 * M - j) = j - 1 by omega] at s
    have a := h.heightH_nonneg hC₁ (show 2 * M - j < M by omega)
    have b := ((h.one_sub_sq_core hC₁ (j := j - 1) (m := m + 1) (by omega) (by omega)
      (by omega)).2 (by omega)).2
    have c : heightH N (symmR M r) (j - 1) ^ 2 ≤ t ^ 2 := by
      have := pow_le_pow_left₀ (by linarith : 0 ≤ -heightH N (symmR M r) (j - 1))
        (neg_le_neg ht.2) 2
      simpa using this
    have d : ((m + 1 : ℕ) : ℝ) ^ 2 / N ≤ 4 * ((m : ℝ) ^ 2 / N) := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      rw [← mul_div_assoc]; gcongr; push_cast; nlinarith
    nlinarith

private theorem sqrt_bounds {K x : ℝ} {m N : ℕ} (hK : 0 < K) (a : K⁻¹ * ((m : ℝ) ^ 2 / N) ≤ x)
    (b : x ≤ K * ((m : ℝ) ^ 2 / N)) :
    (√K)⁻¹ * (m / √N) ≤ √x ∧ √x ≤ √K * (m / √N) := by
  have e : (m : ℝ) / √N = √((m : ℝ) ^ 2 / N) := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  rw [e, ← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.2 hK.le), ← Real.sqrt_mul hK.le]
  exact ⟨Real.sqrt_le_sqrt a, Real.sqrt_le_sqrt b⟩

/-- The three estimates of `exists_one_sub_sq_bounds`, with an explicit constant. -/
private theorem Admissible.one_sub_sq_const (h : Admissible C₁ C₂ N M r) (hC₁ : 0 < C₁) {K : ℝ}
    (hK : 2 / C₁ + 16 * max C₂ C₁ = K) :
    (∀ j ∈ Finset.Icc 1 (2 * M - 1),
      K⁻¹ * (((min j (2 * M - j) : ℕ) : ℝ) ^ 2 / N) ≤ 1 - heighth N (symmR M r) j ^ 2 ∧
        1 - heighth N (symmR M r) j ^ 2 ≤ K * (((min j (2 * M - j) : ℕ) : ℝ) ^ 2 / N)) ∧
    (∀ j ∈ Finset.Icc 1 (2 * M - 2),
      K⁻¹ * (((min j (2 * M - j) : ℕ) : ℝ) ^ 2 / N) ≤ 1 - heightH N (symmR M r) j ^ 2 ∧
        1 - heightH N (symmR M r) j ^ 2 ≤ K * (((min j (2 * M - j) : ℕ) : ℝ) ^ 2 / N)) ∧
    (∀ j ∈ Finset.Icc 1 (2 * M - 1),
      ∀ t ∈ Icc (heightH N (symmR M r) j) (heightH N (symmR M r) (j - 1)),
        1 - t ^ 2 ≤ K * (((min j (2 * M - j) : ℕ) : ℝ) ^ 2 / N)) := by
  have hC₂ : 0 < C₂ := hC₁.trans_le h.le_const
  rw [max_eq_left h.le_const] at hK
  have h2C : 0 < 2 / C₁ := by positivity
  have k1 : K⁻¹ ≤ C₁ / 2 := by
    rw [← inv_div]
    exact inv_anti₀ h2C (by linarith)
  have k2 : 4 * C₂ ≤ K := by linarith
  have k3 : 16 * C₂ ≤ K := by linarith
  have weak : ∀ {E x : ℝ}, 0 ≤ E → C₁ / 2 * E ≤ x ∧ x ≤ 4 * C₂ * E →
      K⁻¹ * E ≤ x ∧ x ≤ K * E := fun hE hx ↦
    ⟨(mul_le_mul_of_nonneg_right k1 hE).trans hx.1,
      hx.2.trans (mul_le_mul_of_nonneg_right k2 hE)⟩
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj t ht ↦ ?_⟩ <;> rw [Finset.mem_Icc] at hj
  · exact weak (by positivity) (h.one_sub_sq_core hC₁ hj.1 hj.2 rfl).1
  · exact weak (by positivity) ((h.one_sub_sq_core hC₁ hj.1 (by omega) rfl).2 hj.2)
  · exact (h.one_sub_sq_band hC₁ hj.1 hj.2 rfl ht).trans
      (mul_le_mul_of_nonneg_right k3 (by positivity))

private theorem const_pos (hC₁ : 0 < C₁) (C₂ : ℝ) : 0 < 2 / C₁ + 16 * max C₂ C₁ := by
  have : 0 < max C₂ C₁ := lt_max_of_lt_right hC₁
  positivity

private theorem quot_bounds {s R a b C D n : ℝ} {m : ℕ} (hm : 1 ≤ m) (ha : 0 ≤ a) (hC : 0 < C)
    (s1 : a * (m / n) ≤ s) (s2 : s ≤ b * (m / n)) (R1 : C * m ≤ R) (R2 : R ≤ D * m)
    (hn : 0 ≤ n) : a / D / n ≤ s / R ∧ s / R ≤ b / C / n := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hR : 0 < R := (mul_pos hC hm0).trans_le R1
  have hs : 0 ≤ s := (mul_nonneg ha (div_nonneg hm0.le hn)).trans s1
  constructor
  · have e : a / D / n = a * (m / n) / (D * m) := by field_simp
    rw [e]
    exact div_le_div₀ hs s1 hR R2
  · have e : b / C / n = b * (m / n) / (C * m) := by field_simp
    rw [e]
    exact div_le_div₀ (hs.trans s2) s2 (mul_pos hC hm0) R1

/-- **Lemma 4.2.** -/
theorem lemma4_2 (hC₁ : 0 < C₁) (C₂ : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (r : ℕ → ℕ),
    Admissible C₁ C₂ N M r →
    (∀ j ∈ Finset.Icc 1 (2 * M - 1),
      K⁻¹ / √N ≤ √(1 - heighth N (symmR M r) j ^ 2) / symmR M r j ∧
        √(1 - heighth N (symmR M r) j ^ 2) / symmR M r j ≤ K / √N) ∧
    (∀ j ∈ Finset.Icc 1 (2 * M - 2),
      K⁻¹ / √N ≤ √(1 - heightH N (symmR M r) j ^ 2) / symmR M r j ∧
        √(1 - heightH N (symmR M r) j ^ 2) / symmR M r j ≤ K / √N) := by
  set K₀ := 2 / C₁ + 16 * max C₂ C₁ with hK₀
  have h0 : 0 < K₀ := const_pos hC₁ C₂
  set D := max C₂ C₁
  have hD : 0 < D := lt_max_of_lt_right hC₁
  have hs : 0 < √K₀ := Real.sqrt_pos.2 h0
  have hKpos : 0 < √K₀ * (D + C₁⁻¹) := by positivity
  refine ⟨_, hKpos, fun N M r h ↦ ?_⟩
  obtain ⟨p1, p2, -⟩ := h.one_sub_sq_const hC₁ hK₀.symm
  have key : ∀ j ∈ Finset.Icc 1 (2 * M - 1), ∀ x : ℝ,
      K₀⁻¹ * (((min j (2 * M - j) : ℕ) : ℝ) ^ 2 / N) ≤ x ∧
        x ≤ K₀ * (((min j (2 * M - j) : ℕ) : ℝ) ^ 2 / N) →
      (√K₀ * (D + C₁⁻¹))⁻¹ / √N ≤ √x / symmR M r j ∧
        √x / symmR M r j ≤ √K₀ * (D + C₁⁻¹) / √N := by
    intro j hj x hx
    rw [Finset.mem_Icc] at hj
    obtain ⟨s1, s2⟩ := sqrt_bounds h0 hx.1 hx.2
    obtain ⟨R1, R2⟩ := h.symmR_bounds hj.1 hj.2
    have R3 : (symmR M r j : ℝ) ≤ D * (min j (2 * M - j) : ℕ) :=
      R2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
    obtain ⟨q1, q2⟩ := quot_bounds (by omega) (inv_nonneg.2 hs.le) hC₁ s1 s2 R1 R3
      (Real.sqrt_nonneg _)
    refine ⟨le_trans ?_ q1, q2.trans ?_⟩
    · gcongr ?_ / _
      rw [div_eq_mul_inv, ← mul_inv]
      gcongr
      exact le_add_of_nonneg_right (inv_nonneg.2 hC₁.le)
    · gcongr ?_ / _
      rw [div_eq_mul_inv]
      gcongr
      exact le_add_of_nonneg_left hD.le
  exact ⟨fun j hj ↦ key j hj _ (p1 j hj), fun j hj ↦
    key j (Finset.Icc_subset_Icc_right (by omega) hj) _ (p2 j hj)⟩

private theorem ratio_bounds {K L E a b : ℝ} (hK : 0 < K) (hL : 1 ≤ L) (hE : 0 < E)
    (ha : K⁻¹ * E ≤ a ∧ a ≤ K * E) (hb : K⁻¹ * E / L ≤ b ∧ b ≤ L * (K * E)) :
    (L * K ^ 2)⁻¹ ≤ a / b ∧ a / b ≤ L * K ^ 2 := by
  have : 0 < L := one_pos.trans_le hL
  have h1 : 0 < K⁻¹ * E / L := by positivity
  have hb0 : 0 < b := h1.trans_le hb.1
  have ha0 : 0 ≤ a := (by positivity : (0 : ℝ) ≤ K⁻¹ * E).trans ha.1
  constructor
  · have e : (L * K ^ 2)⁻¹ = K⁻¹ * E / (L * (K * E)) := by field_simp
    rw [e]
    exact div_le_div₀ ha0 ha.1 hb0 hb.2
  · have e : L * K ^ 2 = K * E / (K⁻¹ * E / L) := by field_simp
    rw [e]
    exact div_le_div₀ (ha0.trans ha.2) ha.2 h1 hb.1

/-- **Lemma 4.2**, the consequences for the quotients. -/
theorem lemma4_2_div (hC₁ : 0 < C₁) (C₂ : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (r : ℕ → ℕ),
    Admissible C₁ C₂ N M r →
    (∀ j ∈ Finset.Icc 1 (2 * M - 2),
      K⁻¹ ≤ (1 - heighth N (symmR M r) j ^ 2) / (1 - heightH N (symmR M r) j ^ 2) ∧
        (1 - heighth N (symmR M r) j ^ 2) / (1 - heightH N (symmR M r) j ^ 2) ≤ K) ∧
    (∀ j ∈ Finset.Icc 2 (2 * M - 1),
      K⁻¹ ≤ (1 - heighth N (symmR M r) j ^ 2) / (1 - heightH N (symmR M r) (j - 1) ^ 2) ∧
        (1 - heighth N (symmR M r) j ^ 2) / (1 - heightH N (symmR M r) (j - 1) ^ 2) ≤ K) := by
  set K₀ := 2 / C₁ + 16 * max C₂ C₁ with hK₀
  have h0 : 0 < K₀ := const_pos hC₁ C₂
  refine ⟨4 * K₀ ^ 2, by positivity, fun N M r h ↦ ?_⟩
  obtain ⟨p1, p2, -⟩ := h.one_sub_sq_const hC₁ hK₀.symm
  have hN : (0 : ℝ) < N := by exact_mod_cast h.one_le_card hC₁
  have pos : ∀ j ∈ Finset.Icc 1 (2 * M - 1),
      0 < ((min j (2 * M - j) : ℕ) : ℝ) ^ 2 / N := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj
    have : 0 < min j (2 * M - j) := by omega
    positivity
  constructor
  · intro j hj
    have hj' : j ∈ Finset.Icc 1 (2 * M - 1) := Finset.Icc_subset_Icc_right (by omega) hj
    obtain ⟨a, b⟩ := ratio_bounds h0 le_rfl (pos j hj') (p1 j hj')
      (by simpa only [div_one, one_mul] using p2 j hj)
    rw [one_mul] at a b
    have c : K₀ ^ 2 ≤ 4 * K₀ ^ 2 := by nlinarith
    exact ⟨(inv_anti₀ (by positivity) c).trans a, b.trans c⟩
  · intro j hj
    rw [Finset.mem_Icc] at hj
    have hj' : j ∈ Finset.Icc 1 (2 * M - 1) := Finset.mem_Icc.2 ⟨by omega, hj.2⟩
    have hj1 : j - 1 ∈ Finset.Icc 1 (2 * M - 2) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    set m := min j (2 * M - j)
    set m' := min (j - 1) (2 * M - (j - 1)) with hm'
    have c1 : (m' : ℝ) ≤ 2 * m := by exact_mod_cast (show m' ≤ 2 * m by omega)
    have c2 : (m : ℝ) ≤ 2 * m' := by exact_mod_cast (show m ≤ 2 * m' by omega)
    have d1 : (m' : ℝ) ^ 2 / N ≤ 4 * ((m : ℝ) ^ 2 / N) := by
      rw [← mul_div_assoc]; gcongr
      nlinarith [(Nat.cast_nonneg m' : (0 : ℝ) ≤ m')]
    have d2 : (m : ℝ) ^ 2 / N / 4 ≤ (m' : ℝ) ^ 2 / N := by
      rw [div_right_comm]; gcongr
      nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    obtain ⟨a, b⟩ := p2 _ hj1
    rw [← hm'] at a b
    refine ratio_bounds h0 (by norm_num : (1 : ℝ) ≤ 4) (pos j hj') (p1 j hj') ⟨?_, ?_⟩
    · rw [mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left d2 (inv_nonneg.2 h0.le)).trans a
    · rw [mul_left_comm]
      exact b.trans (mul_le_mul_of_nonneg_left d1 h0.le)

/-- **Lemma 4.2**, in terms of `m = min(j, 2M-j)`: the numbers `1 - h_j²` and `1 - H_j²` are
comparable to `m²/N`, and `1 - t² ≲ m²/N` for the heights `t` in the band `B_j`. -/
theorem exists_one_sub_sq_bounds (hC₁ : 0 < C₁) (C₂ : ℝ) : ∃ K : ℝ, 0 < K ∧
    ∀ (N M : ℕ) (r : ℕ → ℕ), Admissible C₁ C₂ N M r →
    (∀ j ∈ Finset.Icc 1 (2 * M - 1),
      K⁻¹ * (((min j (2 * M - j) : ℕ) : ℝ) ^ 2 / N) ≤ 1 - heighth N (symmR M r) j ^ 2 ∧
        1 - heighth N (symmR M r) j ^ 2 ≤ K * (((min j (2 * M - j) : ℕ) : ℝ) ^ 2 / N)) ∧
    (∀ j ∈ Finset.Icc 1 (2 * M - 2),
      K⁻¹ * (((min j (2 * M - j) : ℕ) : ℝ) ^ 2 / N) ≤ 1 - heightH N (symmR M r) j ^ 2 ∧
        1 - heightH N (symmR M r) j ^ 2 ≤ K * (((min j (2 * M - j) : ℕ) : ℝ) ^ 2 / N)) ∧
    (∀ j ∈ Finset.Icc 1 (2 * M - 1),
      ∀ t ∈ Icc (heightH N (symmR M r) j) (heightH N (symmR M r) (j - 1)),
        1 - t ^ 2 ≤ K * (((min j (2 * M - j) : ℕ) : ℝ) ^ 2 / N)) := by
  exact ⟨_, const_pos hC₁ C₂, fun N M r h ↦ h.one_sub_sq_const hC₁ rfl⟩

/-- The two bounds of Lemma 4.3, from the estimates of the heights. -/
private theorem parDist_bounds {K₀ D R x y : ℝ} {m N : ℕ} (h0 : 0 < K₀) (hC₁ : 0 < C₁)
    (hD : 0 < D) (hN : (0 : ℝ) < N) (hm : (0 : ℝ) < m) (R1 : C₁ * m ≤ R) (R3 : R ≤ D * m)
    (hx : x ∈ Icc (-1 : ℝ) 1) (hyI : y ∈ Icc (-1 : ℝ) 1)
    (sy : (√K₀)⁻¹ * (m / √N) ≤ √(1 - y ^ 2)) (hd : |y - x| = R / N)
    (b : 1 - y * x ≤ K₀ * ((m : ℝ) ^ 2 / N)) :
    (√K₀ * (2 * D + C₁⁻¹))⁻¹ / √N ≤ parDist x y ∧
      parDist x y ≤ √K₀ * (2 * D + C₁⁻¹) / √N := by
  have hs : 0 < √K₀ := Real.sqrt_pos.2 h0
  have : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN
  have hP : 0 ≤ parDist x (y) := Real.sqrt_nonneg _
  constructor
  · have a := abs_sub_le_parDist_mul hx hyI
    have c : √(1 - y * x) ≤ √K₀ * (m / √N) := by
      refine (Real.sqrt_le_sqrt b).trans_eq ?_
      rw [Real.sqrt_mul h0.le, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hm.le]
    have d : C₁ * m / N ≤ parDist x (y) * (√K₀ * (m / √N)) := by
      refine le_trans ?_ (a.trans (mul_le_mul_of_nonneg_left c hP)) |>.trans_eq rfl
      rw [hd]; gcongr
    have e : C₁ * m / N = C₁ / √K₀ / √N * (√K₀ * (m / √N)) := by
      field_simp
      rw [Real.sq_sqrt hN.le]
    rw [e] at d
    refine le_trans ?_ (le_of_mul_le_mul_right d (by positivity))
    gcongr ?_ / _
    rw [div_eq_mul_inv, mul_inv, mul_comm C₁]
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hs.le)) rfl
    exact (inv_le_comm₀ (by positivity : (0 : ℝ) < 2 * D + C₁⁻¹) hC₁).2
      (le_add_of_nonneg_left (a := C₁⁻¹) (mul_nonneg zero_le_two hD.le))
  · have a := parDist_mul_le hx hyI
    rw [hd] at a
    have b : parDist x (y) * ((√K₀)⁻¹ * (m / √N)) ≤
        2 * (D * m / N) := by
      refine le_trans (mul_le_mul_of_nonneg_left
        (sy.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))) hP) (a.trans ?_)
      gcongr
    have e : 2 * (D * m / N) = 2 * D * √K₀ / √N * ((√K₀)⁻¹ * (m / √N)) := by
      field_simp
      rw [Real.sq_sqrt hN.le]
    rw [e] at b
    refine (le_of_mul_le_mul_right b (by positivity)).trans ?_
    gcongr ?_ / _
    rw [mul_comm]
    gcongr
    exact le_add_of_nonneg_right (inv_nonneg.2 hC₁.le)

private theorem Admissible.exists_sq_le_mul (h : Admissible C₁ C₂ N M r) (hC₁ : 0 < C₁) {j : ℕ}
    (h1 : 1 ≤ j) (h2 : j ≤ 2 * M - 1) {x : ℝ}
    (hx : x = heightH N (symmR M r) (j - 1) ∨ x = heightH N (symmR M r) j) :
    ∃ t ∈ Icc (heightH N (symmR M r) j) (heightH N (symmR M r) (j - 1)),
      t ^ 2 ≤ x * heighth N (symmR M r) j := by
  obtain ⟨b1, b2⟩ := h.heighth_between hC₁ h1 h2
  have hxI : x ∈ Icc (heightH N (symmR M r) j) (heightH N (symmR M r) (j - 1)) := by
    rcases hx with rfl | rfl
    · exact ⟨(b1.trans b2).le, le_rfl⟩
    · exact ⟨le_rfl, (b1.trans b2).le⟩
  have hyI : heighth N (symmR M r) j ∈
      Icc (heightH N (symmR M r) j) (heightH N (symmR M r) (j - 1)) := ⟨b1.le, b2.le⟩
  rcases lt_trichotomy j M with hlt | rfl | hgt
  · have z := h.heightH_nonneg hC₁ hlt
    rcases le_total x (heighth N (symmR M r) j) with hle | hle
    · exact ⟨x, hxI, by nlinarith [hxI.1]⟩
    · exact ⟨_, hyI, by nlinarith [hyI.1]⟩
  · have s := h.heighth_symm hC₁ h1 h2
    rw [show 2 * j - j = j by omega] at s
    have y0 : heighth N (symmR j r) j = 0 := by linarith
    exact ⟨_, hyI, by simp [y0]⟩
  · have s := h.heightH_symm hC₁ (j := 2 * M - j) (by omega)
    rw [show 2 * M - 1 - (2 * M - j) = j - 1 by omega] at s
    have z := h.heightH_nonneg hC₁ (show 2 * M - j < M by omega)
    rcases le_total x (heighth N (symmR M r) j) with hle | hle
    · exact ⟨_, hyI, by nlinarith [hyI.2]⟩
    · exact ⟨x, hxI, by nlinarith [hxI.2]⟩

/-- **Lemma 4.3.** -/
theorem lemma4_3 (hC₁ : 0 < C₁) (C₂ : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (r : ℕ → ℕ),
    Admissible C₁ C₂ N M r → ∀ j ∈ Finset.Icc 1 (2 * M - 1),
    (K⁻¹ / √N ≤ parDist (heightH N (symmR M r) (j - 1)) (heighth N (symmR M r) j) ∧
      parDist (heightH N (symmR M r) (j - 1)) (heighth N (symmR M r) j) ≤ K / √N) ∧
    (K⁻¹ / √N ≤ parDist (heightH N (symmR M r) j) (heighth N (symmR M r) j) ∧
      parDist (heightH N (symmR M r) j) (heighth N (symmR M r) j) ≤ K / √N) := by
  set K₀ := 2 / C₁ + 16 * max C₂ C₁ with hK₀
  have h0 : 0 < K₀ := const_pos hC₁ C₂
  set D := max C₂ C₁
  have hD : 0 < D := lt_max_of_lt_right hC₁
  have : 0 < √K₀ := Real.sqrt_pos.2 h0
  have hKpos : 0 < √K₀ * (2 * D + C₁⁻¹) := by positivity
  refine ⟨_, hKpos, fun N M r h j hj ↦ ?_⟩
  obtain ⟨p1, -, p3⟩ := h.one_sub_sq_const hC₁ hK₀.symm
  have hj' := Finset.mem_Icc.1 hj
  have hN : (0 : ℝ) < N := by exact_mod_cast h.one_le_card hC₁
  have : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN
  obtain ⟨R1, R2⟩ := h.symmR_bounds (N := N) hj'.1 hj'.2
  have R3 : (symmR M r j : ℝ) ≤ D * (min j (2 * M - j) : ℕ) :=
    R2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  have hm : (0 : ℝ) < (min j (2 * M - j) : ℕ) := by
    have : 0 < min j (2 * M - j) := by omega
    exact_mod_cast this
  set m : ℝ := ((min j (2 * M - j) : ℕ) : ℝ) with hmdef
  obtain ⟨y1, y2⟩ := p1 j hj
  rw [← hmdef] at y1 y2
  have sy := (sqrt_bounds h0 y1 y2).1
  have hy := h.heighth_mem hC₁ hj'.1 hj'.2
  have key : ∀ x : ℝ, x = heightH N (symmR M r) (j - 1) ∨ x = heightH N (symmR M r) j →
      x ∈ Icc (-1 : ℝ) 1 → |heighth N (symmR M r) j - x| = symmR M r j / N →
      (√K₀ * (2 * D + C₁⁻¹))⁻¹ / √N ≤ parDist x (heighth N (symmR M r) j) ∧
        parDist x (heighth N (symmR M r) j) ≤ √K₀ * (2 * D + C₁⁻¹) / √N := by
    intro x hxH hx hd
    obtain ⟨t, ht, htx⟩ := h.exists_sq_le_mul hC₁ hj'.1 hj'.2 hxH
    have b : 1 - heighth N (symmR M r) j * x ≤ K₀ * (m ^ 2 / N) := by
      have := p3 j hj t ht
      rw [← hmdef] at this
      rw [mul_comm]; linarith
    exact parDist_bounds h0 hC₁ hD hN hm R1 R3 hx (Ioo_subset_Icc_self hy) sy hd b
  obtain ⟨b1, b2⟩ := h.heighth_between hC₁ hj'.1 hj'.2
  obtain ⟨a1, a2⟩ := heighth_add_sub (N := N) (r := symmR M r) hj'.1
  have : (0 : ℝ) ≤ symmR M r j / N := by positivity
  refine ⟨key _ (Or.inl rfl) (h.heightH_mem_Icc hC₁ (by omega)) ?_,
    key _ (Or.inr rfl) (h.heightH_mem_Icc hC₁ hj'.2) ?_⟩
  · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

/-! ### The numbers of points -/

/-- The integers `r̃_j/6` are symmetric. -/
theorem sixth_symm (r : ℕ → ℕ) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 2 * M - 1) :
    sixth M r (2 * M - j) = sixth M r j := by
  have e : (2 * M - j = 1 ∨ 2 * M - j = 2 * M - 1) ↔ (j = 1 ∨ j = 2 * M - 1) := by omega
  simp only [sixth, e, symmR_symm h1 h2]

/-- The numbers of points of the parallels `Q_{h_j}` are symmetric. -/
theorem nMid_symm (r : ℕ → ℕ) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 2 * M - 1) :
    nMid M r (2 * M - j) = nMid M r j := by simp only [nMid, sixth_symm r h1 h2, symmR_symm h1 h2]

/-- The numbers of points of the parallels `Q_{H_j}` are symmetric. -/
theorem nEdge_symm (r : ℕ → ℕ) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 2 * M - 2) :
    nEdge M r (2 * M - 1 - j) = nEdge M r j := by
  have a : 2 * M - 1 - j = 2 * M - (j + 1) := by omega
  have b : 2 * M - (j + 1) + 1 = 2 * M - j := by omega
  rw [nEdge, a, b, sixth_symm r (by omega) (by omega), sixth_symm r h1 (by omega), nEdge, add_comm]

private theorem six_mul_sixth_le (M : ℕ) (r : ℕ → ℕ) (j : ℕ) : 6 * sixth M r j ≤ symmR M r j := by
  unfold sixth
  split_ifs <;> omega

private theorem nMid_add_two_mul_sixth (M : ℕ) (r : ℕ → ℕ) (j : ℕ) :
    nMid M r j + 2 * sixth M r j = symmR M r j := by
  have := six_mul_sixth_le M r j
  unfold nMid
  omega

private theorem le_twelve_mul_sixth {j : ℕ} (hj : sixth M r j ≠ 0) :
    symmR M r j ≤ 12 * sixth M r j := by
  unfold sixth at hj ⊢
  split_ifs at hj ⊢ <;> omega

private theorem card_arith {K₀ D w : ℝ} {m n : ℕ} (h0 : 0 < K₀) (hC₁ : 0 < C₁) (hD : 0 < D)
    (w1 : (√K₀)⁻¹ * m ≤ w) (w2 : w ≤ √K₀ * m) (n1 : C₁ / 24 * m ≤ n) (n2 : (n : ℝ) ≤ D * m) :
    w ≤ √K₀ * (D + 24 / C₁) * n ∧ (n : ℝ) ≤ √K₀ * (D + 24 / C₁) * w := by
  have hs : 0 < √K₀ := Real.sqrt_pos.2 h0
  set K := √K₀ * (D + 24 / C₁) with hK
  have hw : 0 ≤ w := le_trans (by positivity) w1
  constructor
  · have a : (m : ℝ) ≤ 24 / C₁ * n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hC₁]; linarith
    calc w ≤ √K₀ * m := w2
      _ ≤ √K₀ * (24 / C₁ * n) := by gcongr
      _ ≤ √K₀ * ((D + 24 / C₁) * n) := by
        gcongr; exact le_add_of_nonneg_left hD.le
      _ = K * n := by rw [hK, mul_assoc]
  · have a : (m : ℝ) ≤ √K₀ * w := by rwa [inv_mul_le_iff₀ hs] at w1
    calc (n : ℝ) ≤ D * m := n2
      _ ≤ D * (√K₀ * w) := by gcongr
      _ ≤ (D + 24 / C₁) * (√K₀ * w) := by
        gcongr; exact le_add_of_nonneg_right (by positivity)
      _ = K * w := by rw [hK]; ring

/-- The numbers of points of the parallels are comparable to `√N √(1 - h²)`, and there is at least
one point in each parallel `Q_{h_j}`. -/
theorem exists_card_bounds (hC₁ : 0 < C₁) (C₂ : ℝ) : ∃ K : ℝ, 0 < K ∧
    ∀ (N M : ℕ) (r : ℕ → ℕ), Admissible C₁ C₂ N M r →
    (∀ j ∈ Finset.Icc 1 (2 * M - 1), 1 ≤ nMid M r j ∧
      √N * √(1 - heighth N (symmR M r) j ^ 2) ≤ K * nMid M r j ∧
        nMid M r j ≤ K * (√N * √(1 - heighth N (symmR M r) j ^ 2))) ∧
    (∀ j ∈ Finset.Icc 1 (2 * M - 2), nEdge M r j ≠ 0 →
      √N * √(1 - heightH N (symmR M r) j ^ 2) ≤ K * nEdge M r j ∧
        nEdge M r j ≤ K * (√N * √(1 - heightH N (symmR M r) j ^ 2))) := by
  set K₀ := 2 / C₁ + 16 * max C₂ C₁ with hK₀
  have h0 : 0 < K₀ := const_pos hC₁ C₂
  set D := max C₂ C₁
  have hD : 0 < D := lt_max_of_lt_right hC₁
  have : 0 < √K₀ := Real.sqrt_pos.2 h0
  have hKpos : 0 < √K₀ * (D + 24 / C₁) := by positivity
  refine ⟨_, hKpos, fun N M r h ↦ ?_⟩
  obtain ⟨p1, p2, -⟩ := h.one_sub_sq_const hC₁ hK₀.symm
  have hN : (0 : ℝ) < N := by exact_mod_cast h.one_le_card hC₁
  have hn : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN
  have scaled : ∀ (m : ℕ) (x : ℝ), K₀⁻¹ * ((m : ℝ) ^ 2 / N) ≤ x → x ≤ K₀ * ((m : ℝ) ^ 2 / N) →
      (√K₀)⁻¹ * m ≤ √N * √x ∧ √N * √x ≤ √K₀ * m := by
    intro m x a b
    obtain ⟨s1, s2⟩ := sqrt_bounds h0 a b
    have e : ∀ c : ℝ, c * m = √N * (c * (m / √N)) := fun c ↦ by field_simp
    rw [e, e (√K₀)]
    exact ⟨mul_le_mul_of_nonneg_left s1 hn.le, mul_le_mul_of_nonneg_left s2 hn.le⟩
  have R : ∀ j, 1 ≤ j → j ≤ 2 * M - 1 → C₁ * (min j (2 * M - j) : ℕ) ≤ symmR M r j ∧
      (symmR M r j : ℝ) ≤ D * (min j (2 * M - j) : ℕ) := fun j a b ↦
    ⟨(h.symmR_bounds a b).1, (h.symmR_bounds a b).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))⟩
  constructor
  · intro j hj
    have hj' := Finset.mem_Icc.1 hj
    obtain ⟨R1, R2⟩ := R j hj'.1 hj'.2
    have e := nMid_add_two_mul_sixth M r j
    have f := six_mul_sixth_le M r j
    have hm : (1 : ℝ) ≤ (min j (2 * M - j) : ℕ) := by
      exact_mod_cast (show 1 ≤ min j (2 * M - j) by omega)
    have hR : 1 ≤ symmR M r j := by
      have : (0 : ℝ) < symmR M r j := (mul_pos hC₁ (one_pos.trans_le hm)).trans_le R1
      exact_mod_cast this
    have n1 : (2 : ℝ) * symmR M r j ≤ 3 * nMid M r j := by
      exact_mod_cast (show 2 * symmR M r j ≤ 3 * nMid M r j by omega)
    have n2 : (nMid M r j : ℝ) ≤ symmR M r j := by
      exact_mod_cast (show nMid M r j ≤ symmR M r j by omega)
    obtain ⟨y1, y2⟩ := p1 j hj
    obtain ⟨w1, w2⟩ := scaled _ _ y1 y2
    refine ⟨by omega, card_arith h0 hC₁ hD w1 w2 ?_ (n2.trans R2)⟩
    have := mul_nonneg hC₁.le (zero_le_one.trans hm)
    linarith
  · intro j hj hne
    have hj' := Finset.mem_Icc.1 hj
    obtain ⟨R1, R2⟩ := R j hj'.1 (by omega)
    obtain ⟨R3, R4⟩ := R (j + 1) (by omega) (by omega)
    set m := min j (2 * M - j) with hm
    set m' := min (j + 1) (2 * M - (j + 1))
    have c1 : (m' : ℝ) ≤ 2 * m := by exact_mod_cast (show m' ≤ 2 * m by omega)
    have c2 : (m : ℝ) ≤ 2 * m' := by exact_mod_cast (show m ≤ 2 * m' by omega)
    have f := six_mul_sixth_le M r j
    have g := six_mul_sixth_le M r (j + 1)
    have n2 : (nEdge M r j : ℝ) ≤ D * m := by
      have a : (6 : ℝ) * nEdge M r j ≤ symmR M r j + symmR M r (j + 1) := by
        exact_mod_cast (show 6 * nEdge M r j ≤ symmR M r j + symmR M r (j + 1) by
          unfold nEdge; omega)
      have b := mul_le_mul_of_nonneg_left c1 hD.le
      have := mul_nonneg hD.le (Nat.cast_nonneg (α := ℝ) m)
      linarith
    have n1 : C₁ / 24 * m ≤ nEdge M r j := by
      have a : ∀ k, sixth M r k ≠ 0 → sixth M r k ≤ nEdge M r j →
          (symmR M r k : ℝ) ≤ 12 * nEdge M r j := fun k hk hle ↦ by
        exact_mod_cast (le_twelve_mul_sixth hk).trans (Nat.mul_le_mul_left 12 hle)
      have b := mul_le_mul_of_nonneg_left c2 hC₁.le
      have := mul_nonneg hC₁.le (Nat.cast_nonneg (α := ℝ) m)
      have := mul_nonneg hC₁.le (Nat.cast_nonneg (α := ℝ) m')
      by_cases hz : sixth M r j = 0
      · have := a (j + 1) (by unfold nEdge at hne; omega) (by unfold nEdge; omega)
        linarith
      · have := a j hz (by unfold nEdge; omega)
        linarith
    obtain ⟨y1, y2⟩ := p2 j hj
    rw [← hm] at y1 y2
    obtain ⟨w1, w2⟩ := scaled _ _ y1 y2
    exact card_arith h0 hC₁ hD w1 w2 n1 n2

/-! ### The set of points -/

/-- Different points of `𝒫_N` have distance at least `c/√N`, also for the enumeration by parallels:
two points of one parallel. -/
theorem exists_separation_same (hC₁ : 0 < C₁) (C₂ : ℝ) : ∃ c : ℝ, 0 < c ∧
    ∀ (N M : ℕ) (r : ℕ → ℕ), Admissible C₁ C₂ N M r → ∀ α : ℝ,
    (∀ j ∈ Finset.Icc 1 (2 * M - 1), ∀ i < nMid M r j, ∀ k < nMid M r j, i ≠ k →
      c / √N ≤ ‖gamma (heighth N (symmR M r) j) (α + 2 * Real.pi * i / nMid M r j) -
        gamma (heighth N (symmR M r) j) (α + 2 * Real.pi * k / nMid M r j)‖) ∧
    (∀ j ∈ Finset.Icc 1 (2 * M - 2), ∀ i < nEdge M r j, ∀ k < nEdge M r j, i ≠ k →
      c / √N ≤ ‖gamma (heightH N (symmR M r) j) (α + 2 * Real.pi * i / nEdge M r j) -
        gamma (heightH N (symmR M r) j) (α + 2 * Real.pi * k / nEdge M r j)‖) := by
  obtain ⟨K, hK, hb⟩ := exists_card_bounds hC₁ C₂
  refine ⟨4 / K, by positivity, fun N M r h α ↦ ?_⟩
  obtain ⟨b1, b2⟩ := hb N M r h
  have hn : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast h.one_le_card hC₁)
  have key : ∀ (x : ℝ), x ∈ Icc (-1 : ℝ) 1 → ∀ A : ℕ, (A : ℝ) ≤ K * (√N * √(1 - x ^ 2)) →
      ∀ i < A, ∀ k < A, i ≠ k → 4 / K / √N ≤
        ‖gamma x (α + 2 * Real.pi * i / A) - gamma x (α + 2 * Real.pi * k / A)‖ := by
    intro x hx A hA i hi k hk hik
    have hA0 : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
    have sinb : 2 / (A : ℝ) ≤ |Real.sin (Real.pi * ((i : ℝ) - k) / A)| := by
      obtain ⟨d, hd1, hd2, hd⟩ : ∃ d : ℕ, 1 ≤ d ∧ d < A ∧
          |Real.sin (Real.pi * ((i : ℝ) - k) / A)| = |Real.sin (Real.pi * d / A)| := by
        rcases le_total k i with hle | hle
        · refine ⟨i - k, by omega, by omega, ?_⟩
          rw [Nat.cast_sub hle]
        · refine ⟨k - i, by omega, by omega, ?_⟩
          rw [Nat.cast_sub hle, ← abs_neg, ← Real.sin_neg]
          congr 2; ring
      obtain ⟨e, he1, he2, he⟩ : ∃ e : ℕ, 1 ≤ e ∧ 2 * e ≤ A ∧
          Real.sin (Real.pi * d / A) = Real.sin (Real.pi * e / A) := by
        rcases le_total (2 * d) A with hle | hle
        · exact ⟨d, hd1, hle, rfl⟩
        · refine ⟨A - d, by omega, by omega, ?_⟩
          rw [← Real.sin_pi_sub, Nat.cast_sub hd2.le]
          congr 1; field_simp
      rw [hd, he]
      refine le_trans ?_ (le_abs_self _)
      have e1 : (1 : ℝ) ≤ e := by exact_mod_cast he1
      have e2 : 2 * (e : ℝ) ≤ A := by exact_mod_cast he2
      refine le_trans ?_ (Real.mul_le_sin (by positivity) ?_)
      · have : 2 / Real.pi * (Real.pi * e / A) = 2 * e / A := by
          field_simp
        rw [this]
        gcongr; linarith
      · rw [div_le_iff₀ hA0]
        nlinarith [Real.pi_pos]
    have e : (α + 2 * Real.pi * i / A - (α + 2 * Real.pi * k / A)) / 2 =
        Real.pi * ((i : ℝ) - k) / A := by ring
    rw [norm_gamma_sub_same hx, e]
    have a : 4 / K / √N ≤ 2 * √(1 - x ^ 2) * (2 / A) := by
      rw [div_div, show 2 * √(1 - x ^ 2) * (2 / (A : ℝ)) = 4 * √(1 - x ^ 2) / A by ring,
        div_le_div_iff₀ (by positivity) hA0]
      linarith
    exact a.trans (mul_le_mul_of_nonneg_left sinb (by positivity))
  constructor
  · intro j hj i hi k hk hik
    have hj' := Finset.mem_Icc.1 hj
    exact key _ (Ioo_subset_Icc_self (h.heighth_mem hC₁ hj'.1 hj'.2)) _ (b1 j hj).2.2 i hi k hk hik
  · intro j hj i hi k hk hik
    have hj' := Finset.mem_Icc.1 hj
    exact key _ (Ioo_subset_Icc_self (h.heightH_mem hC₁ hj'.1 hj'.2)) _
      (b2 j hj (by omega)).2 i hi k hk hik

/-- Different parallels have distance at least `c/√N`. -/
theorem exists_separation_parallels (hC₁ : 0 < C₁) (C₂ : ℝ) : ∃ c : ℝ, 0 < c ∧
    ∀ (N M : ℕ) (r : ℕ → ℕ), Admissible C₁ C₂ N M r →
    (∀ j ∈ Finset.Icc 1 (2 * M - 1), ∀ k ∈ Finset.Icc 1 (2 * M - 1), j ≠ k →
      c / √N ≤ parDist (heighth N (symmR M r) j) (heighth N (symmR M r) k)) ∧
    (∀ j ∈ Finset.Icc 1 (2 * M - 2), ∀ k ∈ Finset.Icc 1 (2 * M - 2), j ≠ k →
      c / √N ≤ parDist (heightH N (symmR M r) j) (heightH N (symmR M r) k)) ∧
    (∀ j ∈ Finset.Icc 1 (2 * M - 1), ∀ k ∈ Finset.Icc 1 (2 * M - 2),
      c / √N ≤ parDist (heighth N (symmR M r) j) (heightH N (symmR M r) k)) := by
  obtain ⟨K, hK, l⟩ := lemma4_3 hC₁ C₂
  refine ⟨K⁻¹, inv_pos.2 hK, fun N M r h ↦ ?_⟩
  have L := l N M r h
  have Hm : ∀ j ≤ 2 * M - 1, heightH N (symmR M r) j ∈ Icc (-1 : ℝ) 1 := fun j hj ↦
    h.heightH_mem_Icc hC₁ hj
  have btw : ∀ j, 1 ≤ j → j ≤ 2 * M - 1 → _ := fun j a b ↦ h.heighth_between (j := j) hC₁ a b
  have anti : ∀ i j, i ≤ j → j ≤ 2 * M - 1 → _ := fun i j a b ↦
    h.heightH_anti (i := i) (j := j) hC₁ a b
  refine ⟨fun j hj k hk hjk ↦ ?_, fun j hj k hk hjk ↦ ?_, fun j hj k hk ↦ ?_⟩ <;>
    rw [Finset.mem_Icc] at hj hk
  · wlog hlt : j < k generalizing j k
    · rw [parDist_comm]
      exact this k hk j hj hjk.symm (by omega)
    refine (L j (Finset.mem_Icc.2 hj)).2.1.trans ?_
    rw [parDist_comm (heightH N (symmR M r) j)]
    have a := (btw j hj.1 hj.2).1
    have b := (btw k hk.1 hk.2).2
    have c := anti j (k - 1) (by omega) (by omega)
    exact parDist_mono (h.heighth_mem hC₁ hk.1 hk.2).1.le (by linarith) a.le le_rfl
      (h.heighth_mem hC₁ hj.1 hj.2).2.le
  · wlog hlt : j < k generalizing j k
    · rw [parDist_comm]
      exact this k hk j hj hjk.symm (by omega)
    have hj1 : j + 1 ∈ Finset.Icc 1 (2 * M - 1) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have a := (L (j + 1) hj1).1.1
    rw [Nat.add_sub_cancel] at a
    refine a.trans ?_
    have b := btw (j + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at b
    have c := anti (j + 1) k (by omega) (by omega)
    exact parDist_mono (Hm k (by omega)).1 (c.trans b.1.le) b.2.le le_rfl (Hm j (by omega)).2
  · rcases le_or_gt j k with hle | hlt
    · refine (L j (Finset.mem_Icc.2 hj)).2.1.trans ?_
      rw [parDist_comm (heightH N (symmR M r) j)]
      exact parDist_mono (Hm k (by omega)).1 (anti j k hle (by omega)) (btw j hj.1 hj.2).1.le
        le_rfl (h.heighth_mem hC₁ hj.1 hj.2).2.le
    · refine (L j (Finset.mem_Icc.2 hj)).1.1.trans ?_
      rw [parDist_comm (heighth N (symmR M r) j)]
      exact parDist_mono (h.heighth_mem hC₁ hj.1 hj.2).1.le le_rfl (btw j hj.1 hj.2).2.le
        (anti k (j - 1) (by omega) (by omega)) (Hm k (by omega)).2

/-- Points of bands that are not neighbours have distance at least `c/√N`. -/
theorem exists_separation_bands (hC₁ : 0 < C₁) (C₂ : ℝ) : ∃ c : ℝ, 0 < c ∧
    ∀ (N M : ℕ) (r : ℕ → ℕ), Admissible C₁ C₂ N M r →
    ∀ l ∈ Finset.Icc 1 (2 * M - 1), ∀ j ∈ Finset.Icc 1 (2 * M - 1), (j + 2 ≤ l ∨ l + 2 ≤ j) →
    ∀ p ∈ band (heightH N (symmR M r) l) (heightH N (symmR M r) (l - 1)),
    ∀ q ∈ band (heightH N (symmR M r) j) (heightH N (symmR M r) (j - 1)),
      c / √N ≤ ‖(p : E3) - q‖ := by
  obtain ⟨K, hK, L⟩ := lemma4_3 hC₁ C₂
  refine ⟨K⁻¹, inv_pos.2 hK, fun N M r h l hl j hj hlj p hp q hq ↦ ?_⟩
  wlog hlt : l + 2 ≤ j generalizing l j p q
  · rw [norm_sub_rev]
    exact this j hj l hl hlj.symm q hq p hp (by omega)
  rw [Finset.mem_Icc] at hl hj
  have hl1 : l + 1 ∈ Finset.Icc 1 (2 * M - 1) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have a := (L N M r h (l + 1) hl1).1.1
  have b := h.heighth_between hC₁ (j := l + 1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at a b
  have c := h.heightH_anti hC₁ (i := l + 1) (j := j - 1) (by omega) (by omega)
  obtain ⟨φ, -, ep⟩ := exists_eq_gamma p
  obtain ⟨θ, -, eq⟩ := exists_eq_gamma q
  refine a.trans (le_trans ?_ (le_of_le_of_eq (parDist_le (height_mem p) (height_mem q) φ θ)
    (by rw [← ep, ← eq])))
  exact parDist_mono (height_mem q).1 (hq.2.trans (c.trans b.1.le)) b.2.le hp.1 (height_mem p).2

private theorem gamma_height (x θ : ℝ) : gamma x θ 2 = x := by
  simp [gamma]

private theorem mem_points {α β : ℕ → ℝ} {q : E3} (hq : q ∈ points N M r α β) :
    (∃ j ∈ Finset.Icc 1 (2 * M - 1), ∃ i < nMid M r j,
      gamma (heighth N (symmR M r) j) (α j + 2 * Real.pi * i / nMid M r j) = q) ∨
    ∃ j ∈ Finset.Icc 1 (2 * M - 2), ∃ i < nEdge M r j,
      gamma (heightH N (symmR M r) j) (β j + 2 * Real.pi * i / nEdge M r j) = q := by
  simpa only [points, circlePts, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_range] using hq

/-- The points of `𝒫_N` are in the sphere. -/
theorem Admissible.norm_of_mem_points (h : Admissible C₁ C₂ N M r) (hC₁ : 0 < C₁) {α β : ℕ → ℝ}
    {q : E3} (hq : q ∈ points N M r α β) : ‖q‖ = 1 := by
  rcases mem_points hq with ⟨j, hj, i, -, rfl⟩ | ⟨j, hj, i, -, rfl⟩ <;>
    rw [Finset.mem_Icc] at hj
  · exact norm_gamma (Ioo_subset_Icc_self (h.heighth_mem hC₁ hj.1 hj.2)) _
  · exact norm_gamma (Ioo_subset_Icc_self (h.heightH_mem hC₁ hj.1 hj.2)) _

/-- The heights `h_j` and `H_j` are all different. -/
private theorem Admissible.heights_ne (h : Admissible C₁ C₂ N M r) (hC₁ : 0 < C₁) :
    (∀ j ∈ Finset.Icc 1 (2 * M - 1), ∀ k ∈ Finset.Icc 1 (2 * M - 1), j ≠ k →
      heighth N (symmR M r) j ≠ heighth N (symmR M r) k) ∧
    (∀ j ∈ Finset.Icc 1 (2 * M - 2), ∀ k ∈ Finset.Icc 1 (2 * M - 2), j ≠ k →
      heightH N (symmR M r) j ≠ heightH N (symmR M r) k) ∧
    (∀ j ∈ Finset.Icc 1 (2 * M - 1), ∀ k ∈ Finset.Icc 1 (2 * M - 2),
      heighth N (symmR M r) j ≠ heightH N (symmR M r) k) := by
  obtain ⟨c, hc, sep⟩ := exists_separation_parallels hC₁ C₂
  obtain ⟨s1, s2, s3⟩ := sep N M r h
  have hn : 0 < c / √N :=
    div_pos hc (Real.sqrt_pos.2 (by exact_mod_cast h.one_le_card hC₁))
  have key : ∀ x y : ℝ, x ∈ Icc (-1 : ℝ) 1 → c / √N ≤ parDist x y → x ≠ y := by
    rintro x y hx hxy rfl
    have := parDist_le hx hx 0 0
    rw [sub_self, norm_zero] at this
    linarith
  have mem : ∀ j ∈ Finset.Icc 1 (2 * M - 1), heighth N (symmR M r) j ∈ Icc (-1 : ℝ) 1 :=
    fun j hj ↦ Ioo_subset_Icc_self
      (h.heighth_mem hC₁ (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2)
  refine ⟨fun j hj k hk hjk ↦ key _ _ (mem j hj) (s1 j hj k hk hjk),
    fun j hj k hk hjk ↦ key _ _ ?_ (s2 j hj k hk hjk),
    fun j hj k hk ↦ key _ _ (mem j hj) (s3 j hj k hk)⟩
  exact h.heightH_mem_Icc hC₁ (by rw [Finset.mem_Icc] at hj; omega)

/-- A sum over `𝒫_N` is the sum over the parallels. -/
theorem Admissible.sum_points (h : Admissible C₁ C₂ N M r) (hC₁ : 0 < C₁) (α β : ℕ → ℝ)
    {G : Type*} [AddCommMonoid G] (F : E3 → G) :
    ∑ q ∈ points N M r α β, F q =
      ∑ j ∈ Finset.Icc 1 (2 * M - 1), ∑ i ∈ Finset.range (nMid M r j),
          F (gamma (heighth N (symmR M r) j) (α j + 2 * Real.pi * i / nMid M r j)) +
        ∑ j ∈ Finset.Icc 1 (2 * M - 2), ∑ i ∈ Finset.range (nEdge M r j),
          F (gamma (heightH N (symmR M r) j) (β j + 2 * Real.pi * i / nEdge M r j)) := by
  obtain ⟨c, hc, sep⟩ := exists_separation_same hC₁ C₂
  have hn : 0 < c / √N :=
    div_pos hc (Real.sqrt_pos.2 (by exact_mod_cast h.one_le_card hC₁))
  obtain ⟨s1, s2, s3⟩ := h.heights_ne hC₁
  have circ : ∀ (x a : ℝ) (n : ℕ), (∀ i < n, ∀ k < n, i ≠ k →
      c / √N ≤ ‖gamma x (a + 2 * Real.pi * i / n) - gamma x (a + 2 * Real.pi * k / n)‖) →
      ∑ q ∈ circlePts x n a, F q =
        ∑ i ∈ Finset.range n, F (gamma x (a + 2 * Real.pi * i / n)) := by
    intro x a n hs
    classical
    rw [circlePts, Finset.sum_image]
    intro i hi k hk e
    by_contra hik
    have := hs i (Finset.mem_range.1 hi) k (Finset.mem_range.1 hk) hik
    dsimp only at e
    rw [e, sub_self, norm_zero] at this
    linarith
  have height : ∀ (x a : ℝ) (n : ℕ), ∀ q ∈ circlePts x n a, q 2 = x := by
    intro x a n q hq
    classical
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
    exact gamma_height _ _
  have disj : ∀ (x y a b : ℝ) (n m : ℕ), x ≠ y →
      Disjoint (circlePts x n a) (circlePts y m b) := fun x y a b n m hxy ↦
    Finset.disjoint_left.2 fun q hx hy ↦ hxy ((height _ _ _ q hx).symm.trans (height _ _ _ q hy))
  classical
  rw [points, Finset.sum_union, Finset.sum_biUnion, Finset.sum_biUnion]
  · congr 1
    · exact Finset.sum_congr rfl fun j hj ↦ circ _ _ _ ((sep N M r h (α j)).1 j hj)
    · exact Finset.sum_congr rfl fun j hj ↦ circ _ _ _ ((sep N M r h (β j)).2 j hj)
  · exact fun j hj k hk hjk ↦ disj _ _ _ _ _ _ (s2 j hj k hk hjk)
  · exact fun j hj k hk hjk ↦ disj _ _ _ _ _ _ (s1 j hj k hk hjk)
  · rw [Finset.disjoint_biUnion_left]
    intro j hj
    rw [Finset.disjoint_biUnion_right]
    exact fun k hk ↦ disj _ _ _ _ _ _ (s3 j hj k hk)

private theorem sum_Icc_shift (f : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, f (j + 1) + f 1 = ∑ j ∈ Finset.Icc 1 (n + 1), f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n),
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 (n + 1)), ← ih]
    ring

/-- The set `𝒫_N` has `N` points. -/
theorem Admissible.card_points (h : Admissible C₁ C₂ N M r) (hC₁ : 0 < C₁) (α β : ℕ → ℝ) :
    (points N M r α β).card = N := by
  have hM := h.one_le
  have c := h.sum_points hC₁ α β (fun _ ↦ 1)
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at c
  have first : sixth M r 1 = 0 := ite_eq_left (Or.inl rfl)
  have last : sixth M r (2 * M - 1) = 0 := ite_eq_left (Or.inr rfl)
  have e1 : ∑ j ∈ Finset.Icc 1 (2 * M - 1), nMid M r j +
      2 * ∑ j ∈ Finset.Icc 1 (2 * M - 1), sixth M r j = N := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← h.sum_symmR]
    exact Finset.sum_congr rfl fun j _ ↦ nMid_add_two_mul_sixth M r j
  have e2 : ∑ j ∈ Finset.Icc 1 (2 * M - 2), nEdge M r j =
      2 * ∑ j ∈ Finset.Icc 1 (2 * M - 1), sixth M r j := by
    simp only [nEdge, Finset.sum_add_distrib]
    have a := sum_Icc_shift (sixth M r) (2 * M - 2)
    rw [first, add_zero, show 2 * M - 2 + 1 = 2 * M - 1 by omega] at a
    have b : ∑ j ∈ Finset.Icc 1 (2 * M - 2), sixth M r j =
        ∑ j ∈ Finset.Icc 1 (2 * M - 1), sixth M r j := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun j hj hj' ↦ ?_
      rw [Finset.mem_Icc] at hj hj'
      obtain rfl : j = 2 * M - 1 := by omega
      exact last
    omega
  omega

/-- **Section 4.1**: the sets `𝒫_N` are uniformly separated. -/
theorem points_separated (hC₁ : 0 < C₁) (C₂ : ℝ) : ∃ c : ℝ, 0 < c ∧
    ∀ (N M : ℕ) (r : ℕ → ℕ) (α β : ℕ → ℝ), Admissible C₁ C₂ N M r →
    ∀ p ∈ points N M r α β, ∀ q ∈ points N M r α β, p ≠ q → c / √N ≤ ‖p - q‖ := by
  obtain ⟨c1, h1, sep1⟩ := exists_separation_same hC₁ C₂
  obtain ⟨c2, h2, sep2⟩ := exists_separation_parallels hC₁ C₂
  refine ⟨min c1 c2, lt_min h1 h2, fun N M r α β h p hp q hq hpq ↦ ?_⟩
  obtain ⟨p1, p2, p3⟩ := sep2 N M r h
  have m1 : min c1 c2 / √N ≤ c1 / √N := by gcongr; exact min_le_left _ _
  have m2 : min c1 c2 / √N ≤ c2 / √N := by gcongr; exact min_le_right _ _
  have hm : ∀ j ∈ Finset.Icc 1 (2 * M - 1), heighth N (symmR M r) j ∈ Icc (-1 : ℝ) 1 :=
    fun j hj ↦ Ioo_subset_Icc_self
      (h.heighth_mem hC₁ (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2)
  have Hm : ∀ j ∈ Finset.Icc 1 (2 * M - 2), heightH N (symmR M r) j ∈ Icc (-1 : ℝ) 1 :=
    fun j hj ↦ Ioo_subset_Icc_self
      (h.heightH_mem hC₁ (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2)
  have far : ∀ x y φ θ : ℝ, x ∈ Icc (-1 : ℝ) 1 → y ∈ Icc (-1 : ℝ) 1 → c2 / √N ≤ parDist x y →
      min c1 c2 / √N ≤ ‖gamma x φ - gamma y θ‖ := fun x y φ θ hx hy hxy ↦
    m2.trans (hxy.trans (parDist_le hx hy φ θ))
  rcases mem_points hp with ⟨j, hj, i, hi, rfl⟩ | ⟨j, hj, i, hi, rfl⟩ <;>
    rcases mem_points hq with ⟨k, hk, l, hl, rfl⟩ | ⟨k, hk, l, hl, rfl⟩
  · rcases eq_or_ne j k with rfl | hjk
    · have hil : i ≠ l := by rintro rfl; exact hpq rfl
      exact m1.trans ((sep1 N M r h (α j)).1 j hj i hi l hl hil)
    · exact far _ _ _ _ (hm j hj) (hm k hk) (p1 j hj k hk hjk)
  · exact far _ _ _ _ (hm j hj) (Hm k hk) (p3 j hj k hk)
  · refine far _ _ _ _ (Hm j hj) (hm k hk) ?_
    rw [parDist_comm]
    exact p3 k hk j hj
  · rcases eq_or_ne j k with rfl | hjk
    · have hil : i ≠ l := by rintro rfl; exact hpq rfl
      exact m1.trans ((sep1 N M r h (β j)).2 j hj i hi l hl hil)
    · exact far _ _ _ _ (Hm j hj) (Hm k hk) (p2 j hj k hk hjk)

/-- **Section 4.1** and the first statement of Theorem 1.11: the sets `𝒫_N` are relatively
dense. -/
theorem points_dense (hC₁ : 0 < C₁) (C₂ : ℝ) : ∃ K : ℝ, 0 < K ∧
    ∀ (N M : ℕ) (r : ℕ → ℕ) (α β : ℕ → ℝ), Admissible C₁ C₂ N M r →
    ∀ p : S2, infDist (p : E3) (points N M r α β) ≤ K / √N := by
  obtain ⟨K₁, hK₁, cb⟩ := exists_card_bounds hC₁ C₂
  obtain ⟨K₃, hK₃, L⟩ := lemma4_3 hC₁ C₂
  refine ⟨K₃ + K₁ * Real.pi, by positivity, fun N M r α β h p ↦ ?_⟩
  obtain ⟨l, hl, hp⟩ := h.exists_mem_band hC₁ p
  have hl' := Finset.mem_Icc.1 hl
  have hn : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast h.one_le_card hC₁)
  have hy := Ioo_subset_Icc_self (h.heighth_mem hC₁ hl'.1 hl'.2)
  have hc := height_mem p
  obtain ⟨φ, -, ep⟩ := exists_eq_gamma p
  obtain ⟨hA, hw, -⟩ := (cb N M r h).1 l hl
  obtain ⟨i, hi, hd⟩ := exists_norm_gamma_sub_le hy hA (α l) φ
  have hq : gamma (heighth N (symmR M r) l) (α l + 2 * Real.pi * i / nMid M r l) ∈
      points N M r α β := by
    classical
    exact Finset.mem_union_left _ (Finset.mem_biUnion.2
      ⟨l, hl, Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩⟩)
  have d1 : parDist ((p : E3) 2) (heighth N (symmR M r) l) ≤ K₃ / √N := by
    rcases le_total (heighth N (symmR M r) l) ((p : E3) 2) with hle | hle
    · refine le_trans ?_ (L N M r h l hl).1.2
      exact parDist_mono hy.1 le_rfl hle hp.2 (h.heightH_mem_Icc hC₁ (by omega)).2
    · refine le_trans ?_ (L N M r h l hl).2.2
      rw [parDist_comm, parDist_comm (heightH N (symmR M r) l)]
      exact parDist_mono (h.heightH_mem_Icc hC₁ hl'.2).1 hp.1 hle le_rfl hy.2
  have d2 : ‖(p : E3) - gamma (heighth N (symmR M r) l) φ‖ =
      parDist ((p : E3) 2) (heighth N (symmR M r) l) := by
    have a := norm_gamma_sub_sq' hc hy φ φ
    rw [← ep, sub_self, zero_div, Real.sin_zero] at a
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at a
    exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 a
  have d3 : √(1 - heighth N (symmR M r) l ^ 2) * Real.pi / nMid M r l ≤ K₁ * Real.pi / √N := by
    have hA0 : (0 : ℝ) < nMid M r l := by exact_mod_cast hA
    rw [div_le_div_iff₀ hA0 hn]
    have := mul_le_mul_of_nonneg_right hw Real.pi_pos.le
    linarith
  refine (infDist_le_dist_of_mem hq).trans ?_
  rw [dist_eq_norm, add_div]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (gamma (heighth N (symmR M r) l) φ) _).trans
    (add_le_add (d2.le.trans d1) (hd.trans d3))

end OptimalCondition
