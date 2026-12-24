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

/-- `C₁ M² ≤ N ≤ C₂ M²`. -/
theorem Admissible.sq_bounds (h : Admissible C₁ C₂ N M r) :
    C₁ * M ^ 2 ≤ N ∧ (N : ℝ) ≤ C₂ * M ^ 2 := by
  sorry

/-- `r_{2M-j} = r_j`. -/
theorem symmR_symm {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 2 * M - 1) :
    symmR M r (2 * M - j) = symmR M r j := by
  sorry

/-- The size of the symmetric sequence. -/
theorem Admissible.symmR_bounds (h : Admissible C₁ C₂ N M r) {j : ℕ} (h1 : 1 ≤ j)
    (h2 : j ≤ 2 * M - 1) :
    C₁ * (min j (2 * M - j) : ℕ) ≤ symmR M r j ∧
      (symmR M r j : ℝ) ≤ C₂ * (min j (2 * M - j) : ℕ) := by
  sorry

/-- `N = r₁ + ⋯ + r_{2M-1}`. -/
theorem Admissible.sum_symmR (h : Admissible C₁ C₂ N M r) :
    ∑ j ∈ Finset.Icc 1 (2 * M - 1), symmR M r j = N := by
  sorry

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
      rw [symmR, if_pos (by omega)]
  rw [heighth, heighth, e, symmR, if_pos h]

/-- `H₀ = 1`. -/
theorem heightH_zero (N : ℕ) (r : ℕ → ℕ) : heightH N r 0 = 1 := by
  sorry

/-- `h_j + r_j/N = H_{j-1}` and `h_j - r_j/N = H_j`. -/
theorem heighth_add_sub {j : ℕ} (h1 : 1 ≤ j) :
    heighth N r j + r j / N = heightH N r (j - 1) ∧
      heighth N r j - r j / N = heightH N r j := by
  sorry

/-- `h_{2M-j} = -h_j`. -/
theorem Admissible.heighth_symm (h : Admissible C₁ C₂ N M r) (hC₁ : 0 < C₁) {j : ℕ} (h1 : 1 ≤ j)
    (h2 : j ≤ 2 * M - 1) :
    heighth N (symmR M r) (2 * M - j) = -heighth N (symmR M r) j := by
  sorry

/-- `H_{2M-1-j} = -H_j`. -/
theorem Admissible.heightH_symm (h : Admissible C₁ C₂ N M r) (hC₁ : 0 < C₁) {j : ℕ}
    (h2 : j ≤ 2 * M - 1) :
    heightH N (symmR M r) (2 * M - 1 - j) = -heightH N (symmR M r) j := by
  sorry

/-- (12) for the heights `h_j`, `1 ≤ j ≤ M`. -/
theorem Admissible.heighth_bounds (h : Admissible C₁ C₂ N M r) {j : ℕ}
    (h1 : 1 ≤ j) (h2 : j ≤ M) :
    1 - C₂ * j ^ 2 / N ≤ heighth N (symmR M r) j ∧
      heighth N (symmR M r) j ≤ 1 - C₁ * j ^ 2 / N := by
  sorry

/-- (12) for the heights `H_j`, `0 ≤ j ≤ M`. -/
theorem Admissible.heightH_bounds (h : Admissible C₁ C₂ N M r) {j : ℕ}
    (h2 : j ≤ M) :
    1 - C₂ * (j * (j + 1)) / N ≤ heightH N (symmR M r) j ∧
      heightH N (symmR M r) j ≤ 1 - C₁ * (j * (j + 1)) / N := by
  sorry

/-- (13) for the heights `h_{2M-j}`, `1 ≤ j ≤ M`. -/
theorem Admissible.heighth_bounds' (h : Admissible C₁ C₂ N M r) (hC₁ : 0 < C₁) {j : ℕ}
    (h1 : 1 ≤ j) (h2 : j ≤ M) :
    -1 + C₁ * j ^ 2 / N ≤ heighth N (symmR M r) (2 * M - j) ∧
      heighth N (symmR M r) (2 * M - j) ≤ -1 + C₂ * j ^ 2 / N := by
  sorry

/-- (13) for the heights `H_{2M-j}`, `1 ≤ j ≤ M`. -/
theorem Admissible.heightH_bounds' (h : Admissible C₁ C₂ N M r) (hC₁ : 0 < C₁) {j : ℕ}
    (h1 : 1 ≤ j) (h2 : j ≤ M) :
    -1 + C₁ * (j * (j - 1)) / N ≤ heightH N (symmR M r) (2 * M - j) ∧
      heightH N (symmR M r) (2 * M - j) ≤ -1 + C₂ * (j * (j - 1)) / N := by
  sorry

/-- The heights `H_j` decrease. -/
theorem Admissible.heightH_lt (h : Admissible C₁ C₂ N M r) (hC₁ : 0 < C₁) {i j : ℕ}
    (hij : i < j) (h2 : j ≤ 2 * M - 1) :
    heightH N (symmR M r) j < heightH N (symmR M r) i := by
  sorry

/-- The heights `h_j` are in `(-1, 1)`. -/
theorem Admissible.heighth_mem (h : Admissible C₁ C₂ N M r) (hC₁ : 0 < C₁) {j : ℕ} (h1 : 1 ≤ j)
    (h2 : j ≤ 2 * M - 1) : heighth N (symmR M r) j ∈ Ioo (-1 : ℝ) 1 := by
  sorry

/-- The heights `H_j`, `1 ≤ j ≤ 2M-2`, are in `(-1, 1)`. -/
theorem Admissible.heightH_mem (h : Admissible C₁ C₂ N M r) (hC₁ : 0 < C₁) {j : ℕ} (h1 : 1 ≤ j)
    (h2 : j ≤ 2 * M - 2) : heightH N (symmR M r) j ∈ Ioo (-1 : ℝ) 1 := by
  sorry

/-- Every point of the sphere is in a band `B_ℓ`. -/
theorem Admissible.exists_mem_band (h : Admissible C₁ C₂ N M r) (hC₁ : 0 < C₁) (p : S2) :
    ∃ l ∈ Finset.Icc 1 (2 * M - 1),
      p ∈ band (heightH N (symmR M r) l) (heightH N (symmR M r) (l - 1)) := by
  sorry

/-! ### Lemmas 4.2 and 4.3 -/

/-- **Lemma 4.2.** -/
theorem lemma4_2 (hC₁ : 0 < C₁) (C₂ : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (r : ℕ → ℕ),
    Admissible C₁ C₂ N M r →
    (∀ j ∈ Finset.Icc 1 (2 * M - 1),
      K⁻¹ / √N ≤ √(1 - heighth N (symmR M r) j ^ 2) / symmR M r j ∧
        √(1 - heighth N (symmR M r) j ^ 2) / symmR M r j ≤ K / √N) ∧
    (∀ j ∈ Finset.Icc 1 (2 * M - 2),
      K⁻¹ / √N ≤ √(1 - heightH N (symmR M r) j ^ 2) / symmR M r j ∧
        √(1 - heightH N (symmR M r) j ^ 2) / symmR M r j ≤ K / √N) := by
  sorry

/-- **Lemma 4.2**, the consequences for the quotients. -/
theorem lemma4_2_div (hC₁ : 0 < C₁) (C₂ : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (r : ℕ → ℕ),
    Admissible C₁ C₂ N M r →
    (∀ j ∈ Finset.Icc 1 (2 * M - 2),
      K⁻¹ ≤ (1 - heighth N (symmR M r) j ^ 2) / (1 - heightH N (symmR M r) j ^ 2) ∧
        (1 - heighth N (symmR M r) j ^ 2) / (1 - heightH N (symmR M r) j ^ 2) ≤ K) ∧
    (∀ j ∈ Finset.Icc 2 (2 * M - 1),
      K⁻¹ ≤ (1 - heighth N (symmR M r) j ^ 2) / (1 - heightH N (symmR M r) (j - 1) ^ 2) ∧
        (1 - heighth N (symmR M r) j ^ 2) / (1 - heightH N (symmR M r) (j - 1) ^ 2) ≤ K) := by
  sorry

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
  sorry

/-- **Lemma 4.3.** -/
theorem lemma4_3 (hC₁ : 0 < C₁) (C₂ : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (r : ℕ → ℕ),
    Admissible C₁ C₂ N M r → ∀ j ∈ Finset.Icc 1 (2 * M - 1),
    (K⁻¹ / √N ≤ parDist (heightH N (symmR M r) (j - 1)) (heighth N (symmR M r) j) ∧
      parDist (heightH N (symmR M r) (j - 1)) (heighth N (symmR M r) j) ≤ K / √N) ∧
    (K⁻¹ / √N ≤ parDist (heightH N (symmR M r) j) (heighth N (symmR M r) j) ∧
      parDist (heightH N (symmR M r) j) (heighth N (symmR M r) j) ≤ K / √N) := by
  sorry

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
  sorry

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
  sorry

/-- Different parallels have distance at least `c/√N`. -/
theorem exists_separation_parallels (hC₁ : 0 < C₁) (C₂ : ℝ) : ∃ c : ℝ, 0 < c ∧
    ∀ (N M : ℕ) (r : ℕ → ℕ), Admissible C₁ C₂ N M r →
    (∀ j ∈ Finset.Icc 1 (2 * M - 1), ∀ k ∈ Finset.Icc 1 (2 * M - 1), j ≠ k →
      c / √N ≤ parDist (heighth N (symmR M r) j) (heighth N (symmR M r) k)) ∧
    (∀ j ∈ Finset.Icc 1 (2 * M - 2), ∀ k ∈ Finset.Icc 1 (2 * M - 2), j ≠ k →
      c / √N ≤ parDist (heightH N (symmR M r) j) (heightH N (symmR M r) k)) ∧
    (∀ j ∈ Finset.Icc 1 (2 * M - 1), ∀ k ∈ Finset.Icc 1 (2 * M - 2),
      c / √N ≤ parDist (heighth N (symmR M r) j) (heightH N (symmR M r) k)) := by
  sorry

/-- Points of bands that are not neighbours have distance at least `c/√N`. -/
theorem exists_separation_bands (hC₁ : 0 < C₁) (C₂ : ℝ) : ∃ c : ℝ, 0 < c ∧
    ∀ (N M : ℕ) (r : ℕ → ℕ), Admissible C₁ C₂ N M r →
    ∀ l ∈ Finset.Icc 1 (2 * M - 1), ∀ j ∈ Finset.Icc 1 (2 * M - 1), (j + 2 ≤ l ∨ l + 2 ≤ j) →
    ∀ p ∈ band (heightH N (symmR M r) l) (heightH N (symmR M r) (l - 1)),
    ∀ q ∈ band (heightH N (symmR M r) j) (heightH N (symmR M r) (j - 1)),
      c / √N ≤ ‖(p : E3) - q‖ := by
  sorry

/-- The points of `𝒫_N` are in the sphere. -/
theorem Admissible.norm_of_mem_points (h : Admissible C₁ C₂ N M r) (hC₁ : 0 < C₁) {α β : ℕ → ℝ}
    {q : E3} (hq : q ∈ points N M r α β) : ‖q‖ = 1 := by
  sorry

/-- A sum over `𝒫_N` is the sum over the parallels. -/
theorem Admissible.sum_points (h : Admissible C₁ C₂ N M r) (hC₁ : 0 < C₁) (α β : ℕ → ℝ)
    {G : Type*} [AddCommMonoid G] (F : E3 → G) :
    ∑ q ∈ points N M r α β, F q =
      ∑ j ∈ Finset.Icc 1 (2 * M - 1), ∑ i ∈ Finset.range (nMid M r j),
          F (gamma (heighth N (symmR M r) j) (α j + 2 * Real.pi * i / nMid M r j)) +
        ∑ j ∈ Finset.Icc 1 (2 * M - 2), ∑ i ∈ Finset.range (nEdge M r j),
          F (gamma (heightH N (symmR M r) j) (β j + 2 * Real.pi * i / nEdge M r j)) := by
  sorry

/-- The set `𝒫_N` has `N` points. -/
theorem Admissible.card_points (h : Admissible C₁ C₂ N M r) (hC₁ : 0 < C₁) (α β : ℕ → ℝ) :
    (points N M r α β).card = N := by
  sorry

/-- **Section 4.1**: the sets `𝒫_N` are uniformly separated. -/
theorem points_separated (hC₁ : 0 < C₁) (C₂ : ℝ) : ∃ c : ℝ, 0 < c ∧
    ∀ (N M : ℕ) (r : ℕ → ℕ) (α β : ℕ → ℝ), Admissible C₁ C₂ N M r →
    ∀ p ∈ points N M r α β, ∀ q ∈ points N M r α β, p ≠ q → c / √N ≤ ‖p - q‖ := by
  sorry

/-- **Section 4.1** and the first statement of Theorem 1.11: the sets `𝒫_N` are relatively
dense. -/
theorem points_dense (hC₁ : 0 < C₁) (C₂ : ℝ) : ∃ K : ℝ, 0 < K ∧
    ∀ (N M : ℕ) (r : ℕ → ℕ) (α β : ℕ → ℝ), Admissible C₁ C₂ N M r →
    ∀ p : S2, infDist (p : E3) (points N M r α β) ≤ K / √N := by
  sorry

end OptimalCondition
