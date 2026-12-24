/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalCondition.PointsToParallel

/-!
# Parallels that are close to the point (Lemmas 6.3 and 6.4)

`A` equidistributed points in the parallel `Q_h`, where `A` is comparable to `√N √(1 - h²)`. In the
paper the parallel is one of those of `𝒫_N`; only this comparison is used, and Lemma 6.4
needs only the lower bound for `A`. Lemma 6.3 is proved for
every parallel at distance at most `K/√N` of `p`, and not only for the parallel that contains the
point of `𝒫_N` closest to `p`: this is needed in the proof of Theorem 1.11 (see `NOTEBOOK.md`).
-/

public section

open MeasureTheory Set

namespace OptimalCondition

/-- `∫ max 0 (-log (c |x|)) ≤ 2 / c` on every interval. -/
private lemma integral_neg_log_le {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ ↦ max 0 (-Real.log (c * |x|))) ∧
      ∫ x, max 0 (-Real.log (c * |x|)) = 2 / c := by
  have e : (fun x : ℝ ↦ max 0 (-Real.log (c * |x|))) =
      (Icc (-c⁻¹) c⁻¹).indicator fun x ↦ -Real.log (c * x) := by
    funext x
    have hlog : Real.log (c * |x|) = Real.log (c * x) := by
      rw [← abs_of_pos hc, ← abs_mul, Real.log_abs, abs_of_pos hc]
    have h0 : 0 ≤ c * |x| := by positivity
    have hmem : x ∈ Icc (-c⁻¹) c⁻¹ ↔ c * |x| ≤ 1 := by
      rw [mem_Icc, ← abs_le, inv_eq_one_div, le_div_iff₀' hc]
    by_cases hx : x ∈ Icc (-c⁻¹) c⁻¹
    · rw [indicator_of_mem hx, ← hlog, max_eq_right]
      exact neg_nonneg.2 (Real.log_nonpos h0 (hmem.1 hx))
    · rw [indicator_of_notMem hx, max_eq_left]
      exact neg_nonpos.2 (Real.log_nonneg (le_of_not_ge fun h ↦ hx (hmem.2 h)))
  have hle : -c⁻¹ ≤ c⁻¹ := by
    have : 0 < c⁻¹ := inv_pos.2 hc
    linarith
  have hi : IntervalIntegrable (fun x ↦ -Real.log (c * x)) volume (-c⁻¹) c⁻¹ := by
    have := (intervalIntegral.intervalIntegrable_log' (a := -1) (b := 1)).comp_mul_left (c := c)
    simpa [neg_div, one_div, Pi.neg_def] using this.neg
  rw [e]
  refine ⟨(integrable_indicator_iff measurableSet_Icc).2
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hle).1 hi), ?_⟩
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hle, intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_mul_left Real.log hc.ne', mul_neg,
    mul_inv_cancel₀ hc.ne', integral_log, Real.log_neg_eq_log, Real.log_one, smul_eq_mul]
  ring

/-- `|sin (x/2)|` is at least the distance of `x ∈ [-2π, 2π]` to `{-2π, 0, 2π}` divided by `π`. -/
private lemma exists_le_abs_sin_half {x : ℝ} (hx : |x| ≤ 2 * Real.pi) :
    ∃ k ∈ ({-1, 0, 1} : Finset ℤ), |x - 2 * Real.pi * k| / Real.pi ≤ |Real.sin (x / 2)| := by
  have hπ := Real.pi_pos
  have jordan : ∀ y : ℝ, |y| ≤ Real.pi → |y| / Real.pi ≤ |Real.sin (y / 2)| := by
    intro y hy
    have := Real.mul_abs_le_abs_sin (x := y / 2)
      (by rw [abs_div, abs_two]; linarith)
    refine le_trans (le_of_eq ?_) this
    rw [abs_div, abs_two]; ring
  rw [abs_le] at hx
  by_cases h1 : x < -Real.pi
  · refine ⟨-1, by simp, ?_⟩
    have := jordan (x + 2 * Real.pi) (by rw [abs_le]; constructor <;> linarith)
    rw [show (x + 2 * Real.pi) / 2 = x / 2 + Real.pi by ring, Real.sin_add_pi, abs_neg] at this
    simpa using this
  by_cases h2 : Real.pi < x
  · refine ⟨1, by simp, ?_⟩
    have := jordan (x - 2 * Real.pi) (by rw [abs_le]; constructor <;> linarith)
    rw [show (x - 2 * Real.pi) / 2 = x / 2 - Real.pi by ring, Real.sin_sub_pi, abs_neg] at this
    simpa using this
  · refine ⟨0, by simp, ?_⟩
    simpa using jordan x (abs_le.2 ⟨not_lt.1 h1, not_lt.1 h2⟩)

/-- The estimate **(S)**: the negative part of `log (A |sin ((φ - θ)/2)|)` has a bounded mean
value on every arc of angle `2π/A`. -/
private lemma integral_neg_log_sin_le {A : ℕ} (hA : 1 ≤ A) (φ a : ℝ) :
    ∃ G : ℝ → ℝ, IntervalIntegrable G volume a (a + 2 * Real.pi / A) ∧
      (∫ θ in a..a + 2 * Real.pi / A, G θ) ≤ 6 * Real.pi / A ∧ (∀ θ, 0 ≤ G θ) ∧
      ∀ θ ∈ Icc a (a + 2 * Real.pi / A), Real.sin ((φ - θ) / 2) ≠ 0 →
        -Real.log (A * |Real.sin ((φ - θ) / 2)|) ≤ G θ := by
  have hπ := Real.pi_pos
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  set c : ℝ := A / Real.pi with hc
  have hc0 : 0 < c := by positivity
  set f : ℝ → ℝ := fun x ↦ max 0 (-Real.log (c * |x|)) with hf
  have hfi := (integral_neg_log_le hc0).1
  -- reduce to an arc whose left end is in `[φ - π - π/A, φ + π - π/A)`
  set n : ℤ := toIcoDiv Real.two_pi_pos (φ - Real.pi - Real.pi / A) a
  set b : ℝ := a - n • (2 * Real.pi)
  have hbmem : b ∈ Ico (φ - Real.pi - Real.pi / A) (φ - Real.pi - Real.pi / A + 2 * Real.pi) :=
    sub_toIcoDiv_zsmul_mem_Ico Real.two_pi_pos _ a
  set G : ℝ → ℝ := fun θ ↦ ∑ k ∈ ({-1, 0, 1} : Finset ℤ),
    f (θ - n • (2 * Real.pi) - φ - 2 * Real.pi * k) with hG
  have hGi : ∀ k : ℤ, Integrable fun θ ↦ f (θ - n • (2 * Real.pi) - φ - 2 * Real.pi * k) := by
    intro k
    have := hfi.comp_sub_right (n • (2 * Real.pi) + φ + 2 * Real.pi * k)
    refine this.congr (.of_forall fun θ ↦ ?_)
    simp only [hf]; ring_nf
  refine ⟨G, (integrable_finsetSum _ fun k _ ↦ hGi k).intervalIntegrable, ?_,
    fun θ ↦ Finset.sum_nonneg fun k _ ↦ le_max_left _ _, fun θ hθ hs ↦ ?_⟩
  · have hab : a ≤ a + 2 * Real.pi / A := le_add_of_nonneg_right (by positivity)
    have h1 : ∀ k : ℤ, (∫ θ in a..a + 2 * Real.pi / A,
        f (θ - n • (2 * Real.pi) - φ - 2 * Real.pi * k)) ≤ 2 * Real.pi / A := by
      intro k
      rw [intervalIntegral.integral_of_le hab]
      refine (setIntegral_le_integral (hGi k) (.of_forall fun θ ↦ le_max_left _ _)).trans_eq ?_
      have e : (fun θ ↦ f (θ - n • (2 * Real.pi) - φ - 2 * Real.pi * k)) =
          fun θ ↦ f (θ - (n • (2 * Real.pi) + φ + 2 * Real.pi * k)) := by
        funext θ; ring_nf
      rw [e, integral_sub_right_eq_self f, (integral_neg_log_le hc0).2, hc]
      field_simp
    simp only [hG]
    rw [intervalIntegral.integral_finsetSum fun k _ ↦ (hGi k).intervalIntegrable]
    refine (Finset.sum_le_sum fun k _ ↦ h1 k).trans_eq ?_
    rw [Finset.sum_const, show ({-1, 0, 1} : Finset ℤ).card = 3 from rfl, nsmul_eq_mul]
    push_cast; ring
  set x : ℝ := θ - n • (2 * Real.pi) - φ with hx
  have hxb : |x| ≤ 2 * Real.pi := by
    have h1 : Real.pi / A ≤ Real.pi := div_le_self hπ.le hA1
    have h2 : 2 * Real.pi / A = 2 * (Real.pi / A) := by ring
    rw [abs_le]
    constructor <;> linarith [hθ.1, hθ.2, hbmem.1, hbmem.2]
  have hsin : |Real.sin ((φ - θ) / 2)| = |Real.sin (x / 2)| := by
    have e : (φ - θ) / 2 = -(x / 2 + n * Real.pi) := by rw [hx, zsmul_eq_mul]; ring
    rw [e, Real.sin_neg, abs_neg, Real.sin_add_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]
  obtain ⟨k, hk, hle⟩ := exists_le_abs_sin_half hxb
  have hs0 : 0 < |Real.sin (x / 2)| := hsin ▸ abs_pos.2 hs
  have hy : x - 2 * Real.pi * k ≠ 0 := by
    intro e
    rw [show x / 2 = k * Real.pi by linarith, Real.sin_int_mul_pi] at hs0
    simp at hs0
  have h1 : c * |x - 2 * Real.pi * k| ≤ A * |Real.sin (x / 2)| := by
    have := mul_le_mul_of_nonneg_left hle hA0.le
    refine le_trans (le_of_eq ?_) this
    rw [hc]; ring
  have h2 := Real.log_le_log (mul_pos hc0 (abs_pos.2 hy)) h1
  rw [hsin]
  exact (neg_le_neg h2).trans ((le_max_right 0 _).trans (Finset.single_le_sum
    (f := fun k : ℤ ↦ f (x - 2 * Real.pi * k)) (fun k _ ↦ le_max_left _ _) hk))

/-- The sine of half the angle between two of the `A` points, in terms of the cyclic distance of
the indices. -/
private lemma abs_sin_cyclic {A i i₀ : ℕ} (hi₀ : i₀ < A) :
    |Real.sin (Real.pi * ((i : ℝ) - i₀) / A)| =
      Real.sin (Real.pi * (min ((i + A - i₀) % A) (A - (i + A - i₀) % A) : ℕ) / A) := by
  have hA : 0 < A := by omega
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  set j := (i + A - i₀) % A with hj
  have hjA : j < A := Nat.mod_lt _ hA
  set q := (i + A - i₀) / A with hq
  have e : (i : ℝ) - i₀ = j + ((q : ℤ) - 1 : ℤ) * A := by
    have h1 : j + q * A = i + A - i₀ := by rw [hj, hq, mul_comm]; exact Nat.mod_add_div _ _
    have h2 : ((j + q * A : ℕ) : ℝ) = (i : ℝ) + A - i₀ := by
      rw [h1, Nat.cast_sub (by omega)]; push_cast; ring
    push_cast at h2 ⊢; linarith
  have e2 : Real.pi * ((i : ℝ) - i₀) / A = Real.pi * j / A + ((q : ℤ) - 1 : ℤ) * Real.pi := by
    rw [e]; field_simp
  have h0 : 0 ≤ Real.sin (Real.pi * j / A) := by
    refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    rw [div_le_iff₀ hA0]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hjA.le) Real.pi_pos.le
  rw [e2, Real.sin_add_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul, abs_of_nonneg h0]
  rcases min_choice j (A - j) with h | h
  · rw [h]
  · rw [h, Nat.cast_sub hjA.le, mul_sub, sub_div, mul_div_cancel_right₀ _ hA0.ne',
      Real.sin_pi_sub]

/-- The sum of the inverse squares of the cyclic distances to `i₀` is bounded. -/
private lemma sum_inv_sq_cyclic_le {A i₀ : ℕ} (hi₀ : i₀ < A) :
    ∑ i ∈ (Finset.range A).erase i₀,
      (((min ((i + A - i₀) % A) (A - (i + A - i₀) % A) : ℕ) : ℝ) ^ 2)⁻¹ ≤ 4 := by
  have hA : 0 < A := by omega
  set f : ℕ → ℝ := fun j ↦ (((min j (A - j) : ℕ) : ℝ) ^ 2)⁻¹ with hf
  have hmod : ∀ i < A, (i + A - i₀) % A = if i₀ ≤ i then i - i₀ else i + A - i₀ := by
    intro i hi
    split_ifs with h
    · rw [show i + A - i₀ = i - i₀ + A by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  have hmod' : ∀ j < A, (j + i₀) % A = if j + i₀ < A then j + i₀ else j + i₀ - A := by
    intro j hj
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have e : ∑ i ∈ (Finset.range A).erase i₀, f ((i + A - i₀) % A) = ∑ j ∈ Finset.Ioo 0 A, f j := by
    refine Finset.sum_nbij' (fun i ↦ (i + A - i₀) % A) (fun j ↦ (j + i₀) % A) ?_ ?_ ?_ ?_
      fun _ _ ↦ rfl
    · intro i hi
      simp only [Finset.mem_erase, Finset.mem_range] at hi
      simp only [Finset.mem_Ioo, hmod i hi.2]
      split_ifs <;> omega
    · intro j hj
      simp only [Finset.mem_Ioo] at hj
      simp only [Finset.mem_erase, Finset.mem_range, hmod' j hj.2]
      split_ifs <;> omega
    · intro i hi
      simp only [Finset.mem_erase, Finset.mem_range] at hi
      rw [hmod i hi.2]
      split_ifs
      all_goals rw [hmod' _ (by omega)]; split_ifs <;> omega
    · intro j hj
      simp only [Finset.mem_Ioo] at hj
      rw [hmod' j hj.2]
      split_ifs
      all_goals rw [hmod _ (by omega)]; split_ifs <;> omega
  have hsq : ∑ j ∈ Finset.Ioo 0 A, ((j : ℝ) ^ 2)⁻¹ ≤ 2 := by
    refine (sum_Ioo_inv_sq_le (α := ℝ) 0 A).trans_eq ?_
    norm_num
  have hrefl : ∑ j ∈ Finset.Ioo 0 A, (((A - j : ℕ) : ℝ) ^ 2)⁻¹ =
      ∑ j ∈ Finset.Ioo 0 A, ((j : ℝ) ^ 2)⁻¹ := by
    refine Finset.sum_nbij' (A - ·) (A - ·) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
    all_goals intro j hj; simp only [Finset.mem_Ioo] at hj ⊢; omega
  calc _ = ∑ j ∈ Finset.Ioo 0 A, f j := e
    _ ≤ ∑ j ∈ Finset.Ioo 0 A, (((j : ℝ) ^ 2)⁻¹ + (((A - j : ℕ) : ℝ) ^ 2)⁻¹) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        simp only [hf]
        rcases min_choice j (A - j) with h | h <;> rw [h]
        · exact le_add_of_nonneg_right (by positivity)
        · exact le_add_of_nonneg_left (by positivity)
    _ ≤ 4 := by rw [Finset.sum_add_distrib, hrefl]; linarith

/-- The inequality **(27)**: the integral of `log (√N |p - q|)` over the arc of a point is bounded
linearly in the cyclic distance `k`, if `|p - q| ≤ M (1+k)/√N` in the arc. -/
private lemma abs_arc_add_log_le {N A : ℕ} {h φ a K B : ℝ} {p : E3} (hA : 1 ≤ A)
    (hK : 0 < K) (hN : 0 < √N)
    (hAv : (A : ℝ) ≤ K * (√N * √(1 - h ^ 2)))
    (hi : IntervalIntegrable (fun θ ↦ Real.log ‖p - gamma h θ‖) volume a (a + 2 * Real.pi / A))
    (hup : ∀ θ ∈ Icc a (a + 2 * Real.pi / A), √N * ‖p - gamma h θ‖ ≤ B) (hB : 0 ≤ B)
    (hlow : ∀ θ, √(1 - h ^ 2) * |Real.sin ((φ - θ) / 2)| ≤ ‖p - gamma h θ‖) :
    |A / (2 * Real.pi) * (∫ θ in a..a + 2 * Real.pi / A, Real.log ‖p - gamma h θ‖) +
      Real.log √N| ≤ B + |Real.log K| + 3 := by
  have hπ := Real.pi_pos
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  have hv : 0 < √(1 - h ^ 2) := by
    refine (Real.sqrt_nonneg _).lt_of_ne fun e ↦ ?_
    rw [← e, mul_zero, mul_zero] at hAv
    exact absurd hAv (not_le.2 hA0)
  have hab : a ≤ a + 2 * Real.pi / A := le_add_of_nonneg_right (by positivity)
  obtain ⟨G, hGi, hGint, hG0, hG⟩ := integral_neg_log_sin_le hA φ a
  have hae : ∀ᵐ θ : ℝ, Real.sin ((φ - θ) / 2) ≠ 0 := by
    have : {θ : ℝ | Real.sin ((φ - θ) / 2) = 0}.Countable := by
      refine (countable_range fun n : ℤ ↦ φ - 2 * (n * Real.pi)).mono fun θ hθ ↦ ?_
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hθ
      exact ⟨n, by simp only; linarith⟩
    exact this.ae_notMem volume
  have key : ‖∫ θ in a..a + 2 * Real.pi / A, (Real.log ‖p - gamma h θ‖ + Real.log √N)‖ ≤
      ∫ θ in a..a + 2 * Real.pi / A, (B + |Real.log K| + G θ) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hab ?_ (intervalIntegrable_const.add hGi)
    filter_upwards [hae] with θ hs hθ
    have hθ' := Ioc_subset_Icc_self hθ
    have hs0 : 0 < |Real.sin ((φ - θ) / 2)| := abs_pos.2 hs
    have hg : 0 < ‖p - gamma h θ‖ := (mul_pos hv hs0).trans_le (hlow θ)
    have h1 : A * |Real.sin ((φ - θ) / 2)| / K ≤ √N * ‖p - gamma h θ‖ := by
      rw [div_le_iff₀ hK]
      calc (A : ℝ) * |Real.sin ((φ - θ) / 2)|
          ≤ K * (√N * √(1 - h ^ 2)) * |Real.sin ((φ - θ) / 2)| :=
            mul_le_mul_of_nonneg_right hAv hs0.le
        _ = √N * (√(1 - h ^ 2) * |Real.sin ((φ - θ) / 2)|) * K := by ring
        _ ≤ √N * ‖p - gamma h θ‖ * K :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hlow θ) hN.le) hK.le
    have h2 := Real.log_le_log (div_pos (mul_pos hA0 hs0) hK) h1
    rw [Real.log_div (mul_pos hA0 hs0).ne' hK.ne', Real.log_mul hN.ne' hg.ne'] at h2
    have h3 := (Real.log_le_self (mul_pos hN hg).le).trans (hup θ hθ')
    rw [Real.log_mul hN.ne' hg.ne'] at h3
    have h4 := hG θ hθ' hs
    have h5 := le_abs_self (Real.log K)
    have h6 := abs_nonneg (Real.log K)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hG0 θ]
  rw [intervalIntegral.integral_add hi intervalIntegrable_const,
    intervalIntegral.integral_add intervalIntegrable_const hGi,
    intervalIntegral.integral_const, intervalIntegral.integral_const, Real.norm_eq_abs,
    add_sub_cancel_left, smul_eq_mul, smul_eq_mul] at key
  have hk : 0 < (A : ℝ) / (2 * Real.pi) := by positivity
  have key' := mul_le_mul_of_nonneg_left (key.trans (add_le_add le_rfl hGint)) hk.le
  rw [← abs_of_pos hk, ← abs_mul, abs_of_pos hk] at key'
  refine le_of_eq_of_le (congrArg abs ?_) (key'.trans_eq ?_)
  · field_simp
  · field_simp
    ring

/-- The midpoint rule for the logarithm in an arc of angle `2π/A` where `|p - q| ≥ m > 0`. -/
private lemma abs_arc_sub_log_le {A : ℕ} {h c m : ℝ} {p : S2} (hA : 1 ≤ A)
    (hh : h ∈ Icc (-1 : ℝ) 1) (hm : 0 < m)
    (hlow : ∀ θ ∈ Icc (c - Real.pi / A) (c + Real.pi / A), m ≤ ‖(p : E3) - gamma h θ‖) :
    |A / (2 * Real.pi) *
        (∫ θ in (c - Real.pi / A)..(c + Real.pi / A), Real.log ‖(p : E3) - gamma h θ‖) -
      Real.log ‖(p : E3) - gamma h c‖| ≤
      (2 * Real.pi / A) ^ 2 *
        ((√(1 - (p : E3) 2 ^ 2) * √(1 - h ^ 2) + 2 * (1 - h ^ 2)) / m ^ 2) / 24 := by
  have := Real.pi_pos
  have : (0 : ℝ) < A := by exact_mod_cast hA
  have hlen : c + Real.pi / A - (c - Real.pi / A) = 2 * Real.pi / A := by ring
  have hmid : (c - Real.pi / A + (c + Real.pi / A)) / 2 = c := by ring
  have hlt : c - Real.pi / A < c + Real.pi / A := by
    have : 0 < Real.pi / A := by positivity
    linarith
  set F : ℝ → ℝ := fun θ ↦ Real.log ‖(p : E3) - gamma h θ‖ with hF
  set S := (√(1 - (p : E3) 2 ^ 2) * √(1 - h ^ 2) + 2 * (1 - h ^ 2)) / m ^ 2
  have hne : ∀ x ∈ Icc (c - Real.pi / A) (c + Real.pi / A), (p : E3) ≠ gamma h x := by
    intro x hx e
    have := hlow x hx
    rw [← e, sub_self, norm_zero] at this
    exact absurd this (not_le.2 hm)
  have hFs : ContDiffOn ℝ 2 F (Icc (c - Real.pi / A) (c + Real.pi / A)) := fun x hx ↦
    (contDiffAt_log_norm_sub_gamma (hne x hx) 2).contDiffWithinAt
  have h2 : ∀ x ∈ Icc (c - Real.pi / A) (c + Real.pi / A),
      |iteratedDerivWithin 2 F (Icc (c - Real.pi / A) (c + Real.pi / A)) x| ≤ S := by
    intro x hx
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hlt)
      (contDiffAt_log_norm_sub_gamma (hne x hx) 2) hx]
    refine (abs_iteratedDeriv_two_le p hh (hne x hx)).trans ?_
    have h1 : 0 ≤ 1 - h ^ 2 := by nlinarith [hh.1, hh.2]
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hm 2)
      (pow_le_pow_left₀ hm.le (hlow x hx) 2)
  have := midpoint_rule hlt hFs h2
  rw [hlen, hmid] at this
  have hk : 0 < (A : ℝ) / (2 * Real.pi) := by positivity
  have h4 := mul_le_mul_of_nonneg_left this hk.le
  rw [← abs_of_pos hk, ← abs_mul, abs_of_pos hk] at h4
  refine le_of_eq_of_le (congrArg abs ?_) (h4.trans_eq ?_)
  · simp only [hF]; field_simp
  · field_simp

/-- The far points are far from `p`: `|p - qᵢ| ≥ 2k/(K√N)`. -/
private lemma two_mul_div_le_of_closest {K v s : ℝ} {N A k : ℕ} {p x y : E3} (hK : 0 < K)
    (hN : 0 < √N) (hv : 0 ≤ v) (hA : (0 : ℝ) < A) (hvA : 1 / √N ≤ K * (v / A))
    (hs0 : 0 ≤ Real.pi * k / A) (hs1 : Real.pi * k / A ≤ Real.pi / 2) (hs : s = Real.pi * k / A)
    (hxy : ‖x - y‖ = 2 * v * Real.sin s) (hclose : ‖p - y‖ ≤ ‖p - x‖) :
    2 * k / (K * √N) ≤ ‖p - x‖ := by
  have := Real.pi_pos
  have h1 := Real.mul_le_sin (hs ▸ hs0) (hs ▸ hs1)
  have h2 : ‖x - y‖ ≤ 2 * ‖p - x‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub x p y
    rw [norm_sub_rev x p] at this
    linarith
  rw [hxy] at h2
  have h3 : 2 * v * (2 * k / A) ≤ 2 * ‖p - x‖ := by
    refine le_trans (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ h1) (by positivity)) h2
    rw [hs]; field_simp
  have h4 : (k : ℝ) * (1 / √N) ≤ k * (K * (v / A)) :=
    mul_le_mul_of_nonneg_left hvA (Nat.cast_nonneg _)
  rw [div_le_iff₀ (mul_pos hK hN)]
  have h5 := mul_le_mul_of_nonneg_right h3 (mul_pos hK hN).le
  have h6 := mul_le_mul_of_nonneg_right h4 hN.le
  rw [mul_assoc, one_div_mul_cancel hN.ne', mul_one] at h6
  have e : 2 * v * (2 * k / A) * (K * √N) = 4 * (k * (K * (v / A)) * √N) := by
    field_simp; ring
  rw [e] at h5
  linarith

/-- The upper bound `√N |p - q| ≤ 3πK (1 + k)` in the arc of the point with cyclic distance `k`. -/
private lemma sqrt_mul_add_le {K v D x y : ℝ} {N A k : ℕ} (hK : 0 < K) (hN : 0 < √N) (hv : 0 ≤ v)
    (hvA : v / A ≤ K / √N) (hD : D ≤ K / √N) (hs : 0 ≤ Real.pi * k / A)
    (hy : y ≤ D + v * Real.pi / A) (hx : x ≤ y + 2 * v * Real.sin (Real.pi * k / A)) :
    √N * (x + v * Real.pi / A) ≤ 3 * Real.pi * K * (1 + k) := by
  have hπ := Real.pi_pos
  have hvπ : v * Real.pi / A ≤ Real.pi * (K / √N) := by
    rw [mul_comm v, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hvA hπ.le
  have h3 : 2 * v * Real.sin (Real.pi * k / A) ≤ 2 * Real.pi * k * (K / √N) := by
    refine (mul_le_mul_of_nonneg_left (Real.sin_le hs) (by positivity)).trans ?_
    have e : 2 * v * (Real.pi * k / A) = 2 * Real.pi * k * (v / A) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hvA (by positivity)
  have h4 : x + v * Real.pi / A ≤ (1 + 2 * Real.pi + 2 * Real.pi * k) * K / √N := by
    have e : (1 + 2 * Real.pi + 2 * Real.pi * k) * K / √N =
        K / √N + Real.pi * (K / √N) + Real.pi * (K / √N) + 2 * Real.pi * k * (K / √N) := by
      ring
    linarith
  rw [le_div_iff₀' hN] at h4
  refine h4.trans ?_
  have : 0 ≤ (Real.pi - 1) * K := mul_nonneg (by linarith [Real.pi_gt_three]) hK.le
  have : 0 ≤ Real.pi * K * k := by positivity
  linarith

/-- The cyclic distance of two different indices is positive. -/
private lemma one_le_cyclic {A i i₀ : ℕ} (hi : i < A) (hi₀ : i₀ < A) (hne : i ≠ i₀) :
    1 ≤ min ((i + A - i₀) % A) (A - (i + A - i₀) % A) := by
  have h1 : (i + A - i₀) % A < A := Nat.mod_lt _ (by omega)
  have h2 : (i + A - i₀) % A ≠ 0 := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show i + A - i₀ = i - i₀ + A by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      omega
  omega

/-- For a parallel at distance `≤ K/√N` of `p`, `√(1-c²)` is bounded by `(1+K²) √(1-h²)`. -/
private lemma sqrt_one_sub_sq_le_of_near {c h K v : ℝ} {N A : ℕ} (hc : c ∈ Icc (-1 : ℝ) 1)
    (hh : h ∈ Icc (-1 : ℝ) 1) (hK : 0 < K) (hA : 1 ≤ A) (hv : v = √(1 - h ^ 2))
    (hvA : 1 / √N ≤ K * (v / A)) (hD : parDist c h ≤ K / √N) :
    √(1 - c ^ 2) ≤ (1 + K ^ 2) * v := by
  have hv0 : 0 ≤ v := hv ▸ Real.sqrt_nonneg _
  have h4 := (le_abs_self _).trans (abs_sqrt_sub_sqrt_le hc hh)
  have h5 : K / √N ≤ K ^ 2 * v := by
    have h6 : v / A ≤ v := div_le_self hv0 (by exact_mod_cast hA)
    have h7 := hvA.trans (mul_le_mul_of_nonneg_left h6 hK.le)
    have h8 := mul_le_mul_of_nonneg_left h7 hK.le
    rw [mul_one_div] at h8
    exact h8.trans_eq (by ring)
  rw [← hv] at h4
  linarith

/-- The points with a bounded cyclic distance: `log |p - q|` differs from the mean value over the
arc by a bounded quantity. -/
private lemma abs_log_sub_le {K x J B B' : ℝ} {N k : ℕ} (hK : 0 < K) (hN : 0 < √N)
    (hk : (1 : ℝ) ≤ k) (hx : 2 * k / (K * √N) ≤ x) (hup : √N * x ≤ B)
    (hJ : |J + Real.log √N| ≤ B') :
    |Real.log x - J| ≤ B + |Real.log K| + B' := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have h1 : 1 / K ≤ √N * x := by
    rw [div_le_iff₀ (mul_pos hK hN)] at hx
    rw [div_le_iff₀ hK]
    have : √N * x * K = x * (K * √N) := by ring
    linarith
  have h2 := Real.log_le_log (by positivity) h1
  rw [one_div, Real.log_inv] at h2
  have h3 := Real.log_le_self (mul_pos hN hx0).le
  have h5 : |Real.log (√N * x)| ≤ B + |Real.log K| := by
    have := le_abs_self (Real.log K)
    have := abs_nonneg (Real.log K)
    have : 0 ≤ B := (mul_pos hN hx0).le.trans hup
    rw [abs_le]; constructor <;> linarith
  have e : Real.log x - J = Real.log (√N * x) - (J + Real.log √N) := by
    rw [Real.log_mul hN.ne' hx0.ne']; ring
  rw [e]
  exact (abs_sub _ _).trans (add_le_add h5 hJ)

/-- The bound `K'/k²` of the error of the midpoint rule in the arcs of the far points. -/
private lemma far_term_le {K u v w k : ℝ} {N A : ℕ} (hK : 0 < K) (hN : 0 < √N) (hA : (0 : ℝ) < A)
    (hk : 0 < k) (hv : 0 ≤ v) (hu : u ≤ (1 + K ^ 2) * v) (hAv : (A : ℝ) ≤ K * (√N * v))
    (hvA : √N * v ≤ K * A) (hw : w = v ^ 2) :
    (2 * Real.pi / A) ^ 2 * ((u * v + 2 * w) / (k / (K * √N)) ^ 2) / 24 * k ^ 2 ≤
      Real.pi ^ 2 / 6 * (3 + K ^ 2) * K ^ 4 := by
  have hv0 : 0 < v := by
    refine hv.lt_of_ne fun e ↦ ?_
    rw [← e, mul_zero, mul_zero] at hAv
    exact absurd hAv (not_le.2 hA)
  have hS : u * v + 2 * w ≤ (3 + K ^ 2) * v ^ 2 := by
    have := mul_le_mul_of_nonneg_right hu hv
    rw [hw]; linarith
  have hvN : v * √N / A ≤ K := by
    rw [div_le_iff₀ hA]; linarith
  have hk3 : k ≠ 0 := hk.ne'
  calc _ = Real.pi ^ 2 / 6 * (u * v + 2 * w) * (K ^ 2 * (√N) ^ 2 / (A : ℝ) ^ 2) := by
        field_simp; ring
    _ ≤ Real.pi ^ 2 / 6 * ((3 + K ^ 2) * v ^ 2) * (K ^ 2 * (√N) ^ 2 / (A : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS (by positivity)) (by positivity)
    _ = Real.pi ^ 2 / 6 * (3 + K ^ 2) * K ^ 2 * (v * √N / A) ^ 2 := by ring
    _ ≤ Real.pi ^ 2 / 6 * (3 + K ^ 2) * K ^ 2 * K ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hvN 2) (by positivity)
    _ = _ := by ring

/-- In the arc of angle `2π/A` around `c` the distance to `p` varies at most `π √(1-h²)/A`. -/
private lemma norm_sub_gamma_arc (p : E3) {h : ℝ} (hh : h ∈ Icc (-1 : ℝ) 1) {A : ℕ} {c t : ℝ}
    (ht : t ∈ Icc (c - Real.pi / A) (c + Real.pi / A)) :
    ‖p - gamma h t‖ ≤ ‖p - gamma h c‖ + √(1 - h ^ 2) * Real.pi / A ∧
      ‖p - gamma h c‖ - √(1 - h ^ 2) * Real.pi / A ≤ ‖p - gamma h t‖ := by
  have h1 : ‖gamma h c - gamma h t‖ ≤ √(1 - h ^ 2) * Real.pi / A := by
    refine (norm_gamma_sub_same_le hh _ _).trans ?_
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (Real.sqrt_nonneg _) <;>
      linarith [ht.1, ht.2]
  have h2 := norm_sub_le_norm_sub_add_norm_sub p (gamma h c) (gamma h t)
  have h3 := norm_sub_le_norm_sub_add_norm_sub p (gamma h t) (gamma h c)
  rw [norm_sub_rev (gamma h t)] at h3
  constructor <;> linarith

/-- The constant of the errors `O(1/k²)` in Lemma 6.3. -/
private noncomputable def nearConst (K : ℝ) : ℝ :=
  (2 * (3 * Real.pi * K * (1 + Real.pi * K ^ 2)) + 2 * |Real.log K| + 3) *
    (Real.pi * K ^ 2) ^ 2 + Real.pi ^ 2 / 6 * (3 + K ^ 2) * K ^ 4

/-- The points with `i ≠ i₀`: the error of the arc of the point with cyclic distance `k` is
`O(1/k²)`. -/
private lemma abs_log_sub_arc_le {K h c v J : ℝ} {N A k : ℕ} {p : S2} (hK : 0 < K)
    (hh : h ∈ Icc (-1 : ℝ) 1) (hN : 0 < √N) (hA : 1 ≤ A) (hk : 1 ≤ k) (hv : v = √(1 - h ^ 2))
    (hvA' : v / A ≤ K / √N) (hu : √(1 - (p : E3) 2 ^ 2) ≤ (1 + K ^ 2) * v)
    (hAv : (A : ℝ) ≤ K * (√N * v)) (hvA : √N * v ≤ K * A)
    (hfar : 2 * k / (K * √N) ≤ ‖(p : E3) - gamma h c‖)
    (hup : √N * (‖(p : E3) - gamma h c‖ + v * Real.pi / A) ≤ 3 * Real.pi * K * (1 + k))
    (hJ : J = A / (2 * Real.pi) *
      ∫ t in (c - Real.pi / A)..(c + Real.pi / A), Real.log ‖(p : E3) - gamma h t‖)
    (h27 : |J + Real.log √N| ≤ 3 * Real.pi * K * (1 + k) + |Real.log K| + 3) :
    |Real.log ‖(p : E3) - gamma h c‖ - J| ≤ nearConst K * ((k : ℝ) ^ 2)⁻¹ := by
  have := Real.pi_pos
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  have hv0 : 0 ≤ v := hv ▸ Real.sqrt_nonneg _
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hk2, nearConst]
  by_cases hcase : (k : ℝ) ≤ Real.pi * K ^ 2
  · have h4 : √N * ‖(p : E3) - gamma h c‖ ≤ 3 * Real.pi * K * (1 + k) := by
      refine le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) hN.le) hup
      positivity
    have h6 : |Real.log ‖(p : E3) - gamma h c‖ - J| ≤
        2 * (3 * Real.pi * K * (1 + Real.pi * K ^ 2)) + 2 * |Real.log K| + 3 := by
      refine (abs_log_sub_le hK hN hk1 hfar h4 h27).trans ?_
      have : 3 * Real.pi * K * (1 + k) ≤ 3 * Real.pi * K * (1 + Real.pi * K ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hcase) (by positivity)
      linarith
    refine (mul_le_mul h6 (pow_le_pow_left₀ (Nat.cast_nonneg _) hcase 2) hk2.le
      (by positivity)).trans ?_
    exact le_add_of_nonneg_right (by positivity)
  · have h1 : v * Real.pi / A ≤ (k : ℝ) / (K * √N) := by
      have hvπ : v * Real.pi / A ≤ Real.pi * (K / √N) := by
        rw [mul_comm v, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hvA' (by positivity)
      refine hvπ.trans ?_
      rw [← mul_div_assoc, div_le_div_iff₀ hN (mul_pos hK hN)]
      have := mul_le_mul_of_nonneg_right (not_le.1 hcase).le hN.le
      linarith
    have h2 : ∀ t ∈ Icc (c - Real.pi / A) (c + Real.pi / A),
        (k : ℝ) / (K * √N) ≤ ‖(p : E3) - gamma h t‖ := by
      intro t ht
      have h3 := (norm_sub_gamma_arc (p : E3) hh ht).2
      rw [← hv] at h3
      have e : 2 * (k : ℝ) / (K * √N) = k / (K * √N) + k / (K * √N) := by ring
      linarith
    have h3 := abs_arc_sub_log_le (p := p) hA hh (by positivity) h2
    rw [abs_sub_comm, ← hJ, ← hv] at h3
    refine (mul_le_mul_of_nonneg_right h3 hk2.le).trans
      ((far_term_le (u := √(1 - (p : E3) 2 ^ 2)) (v := v) hK hN hA0 (by linarith) hv0
        hu hAv hvA ?_).trans (le_add_of_nonneg_left (by positivity)))
    rw [hv, Real.sq_sqrt (by nlinarith [hh.1, hh.2])]

/-- The distance of the points of indices `i` and `i₀` in terms of their cyclic distance. -/
private lemma norm_sub_gamma_cyclic {h : ℝ} (hh : h ∈ Icc (-1 : ℝ) 1) {A i₀ : ℕ} (α : ℝ)
    (hi₀ : i₀ < A) (i : ℕ) :
    ‖gamma h (α + 2 * Real.pi * i / A) - gamma h (α + 2 * Real.pi * i₀ / A)‖ =
      2 * √(1 - h ^ 2) *
        Real.sin (Real.pi * (min ((i + A - i₀) % A) (A - (i + A - i₀) % A) : ℕ) / A) := by
  rw [norm_gamma_sub_same hh, ← abs_sin_cyclic hi₀]
  congr 3
  ring

/-- `π k/A ∈ [0, π/2]` for a cyclic distance `k`. -/
private lemma pi_mul_cyclic_div_mem {A : ℕ} (hA : 1 ≤ A) (j : ℕ) :
    Real.pi * (min (j % A) (A - j % A) : ℕ) / A ∈ Icc 0 (Real.pi / 2) := by
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  have : 2 * min (j % A) (A - j % A) ≤ A := by omega
  have : 2 * ((min (j % A) (A - j % A) : ℕ) : ℝ) ≤ A := by exact_mod_cast this
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ hA0 two_pos]
  nlinarith [Real.pi_pos]

/-- **Lemma 6.3.** If `p` is at distance at most `K/√N` of `Q_h` and `q_{i₀}` is a closest point to
`p` among the `A` points of the parallel, then the sum of `log |p - qᵢ|` over the other points is
`A f_p(h) + log √N + O(1)`. -/
theorem lemma6_3 {K : ℝ} (hK : 0 < K) : ∃ K' : ℝ, 0 < K' ∧
    ∀ (N A : ℕ) (h α : ℝ) (p : S2) (i₀ : ℕ), h ∈ Icc (-1 : ℝ) 1 →
    √N * √(1 - h ^ 2) ≤ K * A → A ≤ K * (√N * √(1 - h ^ 2)) →
    (∃ θ, ‖(p : E3) - gamma h θ‖ ≤ K / √N) → i₀ < A →
    (∀ i < A, ‖(p : E3) - gamma h (α + 2 * Real.pi * i₀ / A)‖ ≤
      ‖(p : E3) - gamma h (α + 2 * Real.pi * i / A)‖) →
    |∑ i ∈ (Finset.range A).erase i₀,
        Real.log ‖(p : E3) - gamma h (α + 2 * Real.pi * i / A)‖ -
      A * meanLog p h - Real.log √N| ≤ K' := by
  have := Real.pi_pos
  set M := 3 * Real.pi * K
  have hC0 : 0 < nearConst K := by unfold nearConst; positivity
  refine ⟨4 * nearConst K + (M + |Real.log K| + 3), by positivity, ?_⟩
  intro N A h α p i₀ hh hvA hAv hnear hi₀ hclose
  have hA : 1 ≤ A := by omega
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  set v := √(1 - h ^ 2) with hv
  have hNv : 0 < √N * v := by
    refine (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).lt_of_ne fun e ↦ ?_
    rw [← e, mul_zero] at hAv
    exact absurd hAv (not_le.2 hA0)
  have hN : 0 < √(N : ℝ) := (Real.sqrt_nonneg _).lt_of_ne fun e ↦ by simp [← e] at hNv
  have hv0 : 0 < v := pos_of_mul_pos_right hNv hN.le
  set c := (p : E3) 2 with hc
  have hc' : c ∈ Icc (-1 : ℝ) 1 := height_mem p
  obtain ⟨φ, -, hφ⟩ := exists_eq_gamma p
  rw [← hc] at hφ
  set g : ℝ → ℝ := fun θ ↦ ‖(p : E3) - gamma h θ‖ with hg
  set D := parDist c h
  have hgφ : g φ = D := by simp only [hg, hφ]; exact parDist_eq hc' hh φ
  have hDg : ∀ θ, D ≤ g θ := fun θ ↦ by simp only [hg, hφ]; exact parDist_le hc' hh φ θ
  have hDK : D ≤ K / √N := hnear.elim fun t ht ↦ (hDg t).trans ht
  have hvA' : v / A ≤ K / √N := by
    rw [div_le_div_iff₀ hA0 hN]; linarith
  have hvA'' : 1 / √N ≤ K * (v / A) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hN hA0]; linarith
  set θ : ℕ → ℝ := fun i ↦ α + 2 * Real.pi * i / A
  set k : ℕ → ℕ := fun i ↦ min ((i + A - i₀) % A) (A - (i + A - i₀) % A) with hk
  have hk0 : k i₀ = 0 := by
    simp only [hk, Nat.add_sub_cancel_left, Nat.mod_self, Nat.zero_min]
  have hqq : ∀ i, ‖gamma h (θ i) - gamma h (θ i₀)‖ = 2 * v * Real.sin (Real.pi * k i / A) :=
    norm_sub_gamma_cyclic hh α hi₀
  have hkA : ∀ i, Real.pi * k i / A ∈ Icc 0 (Real.pi / 2) := fun i ↦
    pi_mul_cyclic_div_mem hA _
  have hfar : ∀ i < A, 2 * k i / (K * √N) ≤ g (θ i) := fun i hi ↦
    two_mul_div_le_of_closest hK hN hv0.le hA0 hvA'' (hkA i).1 (hkA i).2 rfl (hqq i) (hclose i hi)
  have hup : ∀ i, √N * (g (θ i) + v * Real.pi / A) ≤ M * (1 + k i) := by
    intro i
    obtain ⟨j, hj, hjle⟩ := exists_norm_gamma_sub_le hh hA α φ
    have h0 : g (θ i₀) ≤ D + v * Real.pi / A :=
      (hclose j hj).trans ((norm_sub_le_norm_sub_add_norm_sub (p : E3) (gamma h φ) _).trans
        (add_le_add (le_of_eq hgφ) hjle))
    have h2 := norm_sub_le_norm_sub_add_norm_sub (p : E3) (gamma h (θ i₀)) (gamma h (θ i))
    rw [norm_sub_rev (gamma h (θ i₀)), hqq] at h2
    exact sqrt_mul_add_le hK hN hv0.le hvA' hDK (hkA i).1 h0 h2
  have hlow : ∀ t, v * |Real.sin ((φ - t) / 2)| ≤ g t := by
    intro t
    have h1 := norm_sub_le_norm_sub_add_norm_sub (gamma h φ) p (gamma h t)
    have e : ‖(p : E3) - gamma h φ‖ = D := hgφ
    rw [norm_sub_rev (gamma h φ) p, norm_gamma_sub_same hh, e, ← hv] at h1
    have h2 := hDg t
    simp only [hg] at h2 ⊢
    linarith
  set J : ℕ → ℝ := fun i ↦ A / (2 * Real.pi) *
    ∫ t in (θ i - Real.pi / A)..(θ i + Real.pi / A), Real.log (g t) with hJ
  have h27 : ∀ i, |J i + Real.log √N| ≤ M * (1 + k i) + |Real.log K| + 3 := by
    intro i
    have e : θ i + Real.pi / A = θ i - Real.pi / A + 2 * Real.pi / A := by ring
    simp only [hJ, e, hg]
    refine abs_arc_add_log_le hA hK hN hAv
      (intervalIntegrable_log_norm_sub_gamma p hh _ _) (fun t ht ↦ ?_) (by positivity) hlow
    rw [← e] at ht
    exact (mul_le_mul_of_nonneg_left (norm_sub_gamma_arc (p : E3) hh ht).1 hN.le).trans (hup i)
  have hu : √(1 - c ^ 2) ≤ (1 + K ^ 2) * v :=
    sqrt_one_sub_sq_le_of_near hc' hh hK hA hv hvA'' hDK
  have hterm : ∀ i ∈ (Finset.range A).erase i₀,
      |Real.log (g (θ i)) - J i| ≤ nearConst K * ((k i : ℝ) ^ 2)⁻¹ := by
    intro i hi
    rw [Finset.mem_erase, Finset.mem_range] at hi
    exact abs_log_sub_arc_le hK hh hN hA (one_le_cyclic hi.2 hi₀ hi.1) hv hvA' hu hAv hvA
      (hfar i hi.2) (hup i) rfl (h27 i)
  have hsum : ∑ i ∈ (Finset.range A).erase i₀, |Real.log (g (θ i)) - J i| ≤ 4 * nearConst K := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum, mul_comm 4]
    exact mul_le_mul_of_nonneg_left (sum_inv_sq_cyclic_le hi₀) hC0.le
  have hAf : A * meanLog p h = J i₀ + ∑ i ∈ (Finset.range A).erase i₀, J i := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_range.2 hi₀)]
    exact natCast_mul_meanLog_eq_sum p hh hA α
  have e : ∑ i ∈ (Finset.range A).erase i₀, Real.log (g (θ i)) - A * meanLog p h -
      Real.log √N = ∑ i ∈ (Finset.range A).erase i₀, (Real.log (g (θ i)) - J i) -
        (J i₀ + Real.log √N) := by
    rw [hAf, Finset.sum_sub_distrib]; ring
  have h0 := h27 i₀
  rw [hk0, Nat.cast_zero, add_zero, mul_one] at h0
  refine (congrArg abs e).trans_le ?_
  exact (abs_sub _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans hsum) h0)

/-- The term with `1/|p - q|` in Lemma 6.4. -/
private lemma term_one_le {K δ v I : ℝ} {N A : ℕ} (hK : 0 < K) (hδ : 0 < δ)
    (hA : 1 ≤ A) (hv : 0 ≤ v) (hvA : √N * v ≤ K * A) (hI : I ≤ 2 * Real.pi * (√N / δ)) :
    v * I / (A : ℝ) ^ 2 ≤ 2 * Real.pi * K / δ := by
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hvN : v * √N / A ≤ K := by
    rw [div_le_iff₀ hA0]; linarith
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hI hv) (by positivity)).trans ?_
  have e : v * (2 * Real.pi * (√N / δ)) / (A : ℝ) ^ 2 =
      2 * Real.pi / δ * (v * √N / A) / A := by ring
  rw [e, div_le_iff₀ hA0]
  have e2 : 2 * Real.pi * K / δ * A = 2 * Real.pi / δ * (K * A) := by ring
  rw [e2]
  exact mul_le_mul_of_nonneg_left (hvN.trans (le_mul_of_one_le_right hK.le hA1)) (by positivity)

/-- The term with `1/|p - q|³` in Lemma 6.4. -/
private lemma term_three_le {K δ u v R I : ℝ} {N A : ℕ} (hδ : 0 < δ) (hN : 0 < √N)
    (hA : (0 : ℝ) < A) (hu : 0 ≤ u) (hv : 0 < v) (hvA : √N * v ≤ K * A)
    (hR : R = v ^ 2 * (6 * u + 8 * v)) (hI0 : 0 ≤ I)
    (hI : I ≤ √N / δ * (Real.pi / (δ * (u + v) / (2 * √N)))) :
    R * I / (A : ℝ) ^ 2 ≤ 16 * Real.pi * K ^ 2 / δ ^ 2 := by
  have : 0 < u + v := add_pos_of_nonneg_of_pos hu hv
  have hvN : v * √N / A ≤ K := by
    rw [div_le_iff₀ hA]; linarith
  have h5 : R ≤ v ^ 2 * (8 * (u + v)) := by
    rw [hR]; exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have h6 := mul_le_mul h5 hI hI0 (by positivity)
  refine (div_le_div_of_nonneg_right h6 (by positivity)).trans ?_
  have e : v ^ 2 * (8 * (u + v)) * (√N / δ * (Real.pi / (δ * (u + v) / (2 * √N)))) /
      (A : ℝ) ^ 2 = 16 * Real.pi / δ ^ 2 * (v * √N / A) ^ 2 := by
    field_simp; ring
  rw [e]
  have e2 : 16 * Real.pi * K ^ 2 / δ ^ 2 = 16 * Real.pi / δ ^ 2 * K ^ 2 := by ring
  rw [e2]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hvN 2) (by positivity)

/-- **Lemma 6.4.** If `p` is at distance at least `δ/√N` of `Q_h`, then the sum of `log |p - qᵢ|` is
`A f_p(h) + O(1)`. -/
theorem lemma6_4 {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) : ∃ K' : ℝ, 0 < K' ∧
    ∀ (N A : ℕ) (h α : ℝ) (p : S2), 1 ≤ N → 1 ≤ A → h ∈ Ioo (-1 : ℝ) 1 →
    √N * √(1 - h ^ 2) ≤ K * A →
    (∀ θ, δ / √N ≤ ‖(p : E3) - gamma h θ‖) →
    |∑ i ∈ Finset.range A, Real.log ‖(p : E3) - gamma h (α + 2 * Real.pi * i / A)‖ -
      A * meanLog p h| ≤ K' := by
  have hπ := Real.pi_pos
  obtain ⟨K₅, hK₅, H⟩ := lemma5_2 (δ := δ / K) (div_pos hδ hK)
  refine ⟨K₅ * (2 * Real.pi * K / δ + 16 * Real.pi * K ^ 2 / δ ^ 2), by positivity, ?_⟩
  intro N A h α p hN1 hA hh hvA hfar
  have hh' : h ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hh
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  have : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hN : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN1)
  set v := √(1 - h ^ 2) with hv
  have hv0 : 0 < v := Real.sqrt_pos.2 (by nlinarith [hh.1, hh.2])
  set c := (p : E3) 2 with hc
  have hc' : c ∈ Icc (-1 : ℝ) 1 := height_mem p
  set u := √(1 - c ^ 2) with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  set g : ℝ → ℝ := fun θ ↦ ‖(p : E3) - gamma h θ‖ with hg
  have hg0 : ∀ θ, 0 < g θ := fun θ ↦ (div_pos hδ hN).trans_le (hfar θ)
  have hsep : ∀ θ, δ / K * v / A ≤ g θ := by
    intro θ
    refine le_trans ?_ (hfar θ)
    rw [div_mul_eq_mul_div, div_div, div_le_div_iff₀ (mul_pos hK hA0) hN]
    have := mul_le_mul_of_nonneg_left hvA hδ.le
    linarith
  refine (H p h A α hh hA hsep).trans ?_
  change K₅ / (A : ℝ) ^ 2 * (v * (∫ θ in 0..2 * Real.pi, 1 / g θ) +
    bigR c h * ∫ θ in 0..2 * Real.pi, 1 / g θ ^ 3) ≤ _
  obtain ⟨φ, -, hφ⟩ := exists_eq_gamma p
  rw [← hc] at hφ
  set D := parDist c h with hD
  have hDfar : δ / √N ≤ D := by
    refine (hfar φ).trans_eq ?_
    rw [hφ]
    exact parDist_eq hc' hh' φ
  have hne : h ≠ c := by
    intro e
    have h1 : g φ = 0 := by simp only [hg, hφ, e, sub_self, norm_zero]
    exact (hg0 φ).ne' h1
  have hhc : δ * (u + v) / (2 * √N) ≤ |h - c| := by
    have h1 := parDist_mul_le hc' hh'
    have h2 := mul_le_mul_of_nonneg_right hDfar (add_nonneg hu0 hv0.le)
    rw [← hD, ← hu, ← hv] at h1
    have e : δ * (u + v) / (2 * √N) = δ / √N * (u + v) / 2 := by ring
    linarith
  have hgc : Continuous g :=
    (continuous_const.sub (continuous_gamma.comp (Continuous.prodMk_right h))).norm
  have hi : ∀ n : ℕ, IntervalIntegrable (fun θ ↦ 1 / g θ ^ n) volume 0 (2 * Real.pi) := fun n ↦
    (continuous_const.div (hgc.pow n) fun θ ↦ (pow_pos (hg0 θ) n).ne').intervalIntegrable _ _
  have hinv : ∀ θ, 1 / g θ ≤ √N / δ := by
    intro θ
    rw [← one_div_div δ]
    exact one_div_le_one_div_of_le (div_pos hδ hN) (hfar θ)
  have h1 : ∫ θ in 0..2 * Real.pi, 1 / g θ ≤ 2 * Real.pi * (√N / δ) := by
    have := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ ↦ √N / δ)
      Real.two_pi_pos.le (by simpa using hi 1) intervalIntegrable_const fun θ _ ↦ hinv θ
    rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at this
  have h2 : ∫ θ in 0..2 * Real.pi, 1 / g θ ^ 2 = Real.pi / |h - c| := by
    have := lemma5_4 p hh' hne
    rw [← hc] at this
    have h3 : |h - c| ≠ 0 := abs_ne_zero.2 (sub_ne_zero.2 hne)
    simp only [hg]
    field_simp at this ⊢
    linarith
  have h3 : ∫ θ in 0..2 * Real.pi, 1 / g θ ^ 3 ≤ √N / δ * (Real.pi / |h - c|) := by
    rw [← h2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le (hi 3) ((hi 2).const_mul _)
      fun θ _ ↦ ?_
    have e : 1 / g θ ^ 3 = 1 / g θ * (1 / g θ ^ 2) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (hinv θ) (by positivity)
  have hR : bigR c h = v ^ 2 * (6 * u + 8 * v) := by
    have e : 1 - h ^ 2 = v ^ 2 := (Real.sq_sqrt (by nlinarith [hh.1, hh.2])).symm
    rw [bigR, ← hu, ← hv, e]; ring
  have : 0 ≤ bigR c h := by rw [hR]; positivity
  have T1 := term_one_le (A := A) (N := N) hK hδ hA hv0.le hvA h1
  have T2 := term_three_le (N := N) (A := A) hδ hN hA0 hu0 hv0 hvA hR
    (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦ by
      have := hg0 θ; positivity)
    (h3.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hπ.le (by have := add_pos_of_nonneg_of_pos hu0 hv0; positivity)
        hhc) (by positivity)))
  calc _ = K₅ * (v * (∫ θ in 0..2 * Real.pi, 1 / g θ) / (A : ℝ) ^ 2 +
        bigR c h * (∫ θ in 0..2 * Real.pi, 1 / g θ ^ 3) / (A : ℝ) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add T1 T2) hK₅.le

end OptimalCondition
