/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import OptimalCondition.Defs

/-!
# The error of the midpoint and Simpson rules (Appendix A)

Lemmas A.1 and A.2 of the paper: the classical midpoint and Simpson rules, and the midpoint rule
with the correction term `(b - a)² / 24 ∫ f''`.
-/

public section

open MeasureTheory Set intervalIntegral

namespace OptimalCondition

/-! ### Auxiliary lemmas -/

/-- If `E 0 = 0` and `|E' t| ≤ C tⁿ`, then `|E t| ≤ C tⁿ⁺¹ / (n+1)`. -/
private theorem abs_le_of_abs_deriv_le {E E' : ℝ → ℝ} {L C : ℝ} (n : ℕ) (h0 : E 0 = 0)
    (hc : ContinuousOn E (Icc 0 L)) (hd : ∀ t ∈ Ioo 0 L, HasDerivAt E (E' t) t)
    (hb : ∀ t ∈ Ioo 0 L, |E' t| ≤ C * t ^ n) :
    ∀ t ∈ Icc 0 L, |E t| ≤ C / (n + 1) * t ^ (n + 1) := by
  intro t ht
  have hB (x : ℝ) : HasDerivAt (fun t : ℝ ↦ C / (n + 1) * t ^ (n + 1)) (C * x ^ n) x := by
    refine ((hasDerivAt_pow (n + 1) x).const_mul (C / (n + 1))).congr_deriv ?_
    rw [Nat.add_sub_cancel]
    push_cast
    field_simp
  have hBc : ContinuousOn (fun t : ℝ ↦ C / (n + 1) * t ^ (n + 1)) (Icc 0 L) :=
    Continuous.continuousOn (by fun_prop)
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, ht.1.trans ht.2⟩
  have hmono (g g' : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 L))
      (hg' : ∀ x ∈ Ioo 0 L, HasDerivAt g (g' x) x) (hpos : ∀ x ∈ Ioo 0 L, 0 ≤ g' x) :
      g 0 ≤ g t := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g') (convex_Icc 0 L) hg ?_ ?_ h0L ht ht.1
    · intro x hx
      rw [interior_Icc] at hx ⊢
      exact (hg' x hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact hpos x hx
  have h1 := hmono _ _ (hBc.sub hc) (fun x hx ↦ (hB x).sub (hd x hx))
    fun x hx ↦ by linarith [(abs_le.1 (hb x hx)).2]
  have h2 := hmono _ _ (hBc.add hc) (fun x hx ↦ (hB x).add (hd x hx))
    fun x hx ↦ by linarith [(abs_le.1 (hb x hx)).1]
  simp only [Pi.sub_apply, Pi.add_apply, h0, zero_pow (Nat.succ_ne_zero n), mul_zero,
    sub_zero, add_zero] at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable {f : ℝ → ℝ} {a b : ℝ}

/-- The derivatives within `[a, b]` are continuous. -/
private theorem continuousOn_deriv {n k : ℕ} (hab : a < b) (hf : ContDiffOn ℝ n f (Icc a b))
    (hk : k ≤ n) : ContinuousOn (iteratedDerivWithin k f (Icc a b)) (Icc a b) :=
  hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hk) (uniqueDiffOn_Icc hab)

/-- Inside `(a, b)` the derivatives within `[a, b]` are the ordinary ones. -/
private theorem hasDerivAt_deriv {n k : ℕ} (hab : a < b) (hf : ContDiffOn ℝ n f (Icc a b))
    (hk : k < n) {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt (iteratedDerivWithin k f (Icc a b))
      (iteratedDerivWithin (k + 1) f (Icc a b) x) x := by
  have hd := hf.differentiableOn_iteratedDerivWithin (m := k) (by exact_mod_cast hk)
    (uniqueDiffOn_Icc hab) x (Ioo_subset_Icc_self hx)
  rw [iteratedDerivWithin_succ]
  exact hd.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hx.1 hx.2)

/-- `t ↦ g(m+t)` and `t ↦ g(m-t)` are continuous for `0 ≤ t ≤ (b-a)/2`. -/
private theorem continuousOn_shift {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) :
    ContinuousOn (fun t ↦ g ((a + b) / 2 + t)) (Icc 0 ((b - a) / 2)) ∧
      ContinuousOn (fun t ↦ g ((a + b) / 2 - t)) (Icc 0 ((b - a) / 2)) :=
  ⟨hg.comp (by fun_prop) fun t ht ↦ ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩,
    hg.comp (by fun_prop) fun t ht ↦ ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩⟩

/-- The derivatives of `t ↦ f⁽ᵏ⁾(m+t)` and `t ↦ f⁽ᵏ⁾(m-t)`. -/
private theorem hasDerivAt_shift {n k : ℕ} (hab : a < b) (hf : ContDiffOn ℝ n f (Icc a b))
    (hk : k < n) {t : ℝ} (ht : t ∈ Ioo 0 ((b - a) / 2)) :
    HasDerivAt (fun t ↦ iteratedDerivWithin k f (Icc a b) ((a + b) / 2 + t))
        (iteratedDerivWithin (k + 1) f (Icc a b) ((a + b) / 2 + t)) t ∧
      HasDerivAt (fun t ↦ iteratedDerivWithin k f (Icc a b) ((a + b) / 2 - t))
        (-iteratedDerivWithin (k + 1) f (Icc a b) ((a + b) / 2 - t)) t :=
  ⟨(hasDerivAt_deriv hab hf hk
      ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩).comp_const_add _ _,
    (hasDerivAt_deriv hab hf hk
      ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩).comp_const_sub _ _⟩

/-- `|f⁽ᵏ⁾(m+t) - f⁽ᵏ⁾(m-t)| ≤ 2Kt` if `|f⁽ᵏ⁺¹⁾| ≤ K`. -/
private theorem abs_shift_sub_le {n k : ℕ} {K : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ n f (Icc a b)) (hk : k < n)
    (hK : ∀ x ∈ Icc a b, |iteratedDerivWithin (k + 1) f (Icc a b) x| ≤ K) :
    ∀ t ∈ Icc 0 ((b - a) / 2),
      |iteratedDerivWithin k f (Icc a b) ((a + b) / 2 + t) -
        iteratedDerivWithin k f (Icc a b) ((a + b) / 2 - t)| ≤ 2 * K * t := by
  intro t ht
  have hc := continuousOn_shift (continuousOn_deriv hab hf hk.le)
  have := abs_le_of_abs_deriv_le 0 (C := 2 * K) (L := (b - a) / 2)
    (E := fun t ↦ iteratedDerivWithin k f (Icc a b) ((a + b) / 2 + t) -
        iteratedDerivWithin k f (Icc a b) ((a + b) / 2 - t))
    (E' := fun t ↦ iteratedDerivWithin (k + 1) f (Icc a b) ((a + b) / 2 + t) +
        iteratedDerivWithin (k + 1) f (Icc a b) ((a + b) / 2 - t))
    (by simp) (hc.1.sub hc.2)
    (fun s hs ↦ by
      have h := hasDerivAt_shift hab hf hk hs
      exact (h.1.sub h.2).congr_deriv (by ring))
    (fun s hs ↦ by
      have h1 := hK ((a + b) / 2 + s) ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
      have h2 := hK ((a + b) / 2 - s) ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
      rw [pow_zero, mul_one]
      exact (abs_add_le _ _).trans (by linarith)) t ht
  simpa using this

/-- The integral `∫_{m-t}^{m+t} g`, as a function of `t`. -/
private theorem integral_shift {g : ℝ → ℝ} (hab : a < b) (hg : ContinuousOn g (Icc a b)) :
    ContinuousOn (fun t ↦ ∫ x in ((a + b) / 2 - t)..((a + b) / 2 + t), g x)
        (Icc 0 ((b - a) / 2)) ∧
      ∀ t ∈ Ioo 0 ((b - a) / 2),
        HasDerivAt (fun t ↦ ∫ x in ((a + b) / 2 - t)..((a + b) / 2 + t), g x)
          (g ((a + b) / 2 + t) + g ((a + b) / 2 - t)) t := by
  set G : ℝ → ℝ := IccExtend hab.le ((Icc a b).domRestrict g) with hG
  have hGc : Continuous G := hg.domRestrict.Icc_extend'
  have hGg : ∀ x ∈ Icc a b, G x = g x := fun x hx ↦ by
    rw [hG, IccExtend_of_mem _ _ hx, domRestrict_apply]
  set P : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, G y with hP
  have hPd (x : ℝ) : HasDerivAt P (G x) x := (hGc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun x ↦ (hPd x).continuousAt
  have heq : EqOn (fun t ↦ ∫ x in ((a + b) / 2 - t)..((a + b) / 2 + t), g x)
      (fun t ↦ P ((a + b) / 2 + t) - P ((a + b) / 2 - t)) (Icc 0 ((b - a) / 2)) := by
    intro t ht
    simp only [hP]
    rw [integral_interval_sub_left (hGc.intervalIntegrable _ _) (hGc.intervalIntegrable _ _)]
    refine integral_congr fun x hx ↦ (hGg x ?_).symm
    rw [uIcc_of_le (by linarith [ht.1])] at hx
    exact ⟨by linarith [hx.1, ht.2], by linarith [hx.2, ht.2]⟩
  refine ⟨(Continuous.continuousOn (by fun_prop)).congr heq, fun t ht ↦ ?_⟩
  have h1 : (a + b) / 2 + t ∈ Icc a b := ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  have h2 : (a + b) / 2 - t ∈ Icc a b := ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  have hd := ((hPd _).comp_const_add ((a + b) / 2) t).sub ((hPd _).comp_const_sub ((a + b) / 2) t)
  rw [hGg _ h1, hGg _ h2, sub_neg_eq_add] at hd
  exact hd.congr_of_eventuallyEq
    (heq.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2))

/-- **Lemma A.1**, midpoint rule. -/
theorem midpoint_rule {f : ℝ → ℝ} {a b K : ℝ} (hab : a < b) (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hK : ∀ x ∈ Icc a b, |iteratedDerivWithin 2 f (Icc a b) x| ≤ K) :
    |(∫ x in a..b, f x) - (b - a) * f ((a + b) / 2)| ≤ (b - a) ^ 3 * K / 24 := by
  set L := (b - a) / 2 with hL
  set m := (a + b) / 2 with hm
  have hLmem : L ∈ Icc 0 L := ⟨by linarith, le_rfl⟩
  have hf0 : ContinuousOn f (Icc a b) := hf.continuousOn
  have hF := integral_shift hab hf0
  have e1 : m - L = a := by rw [hm, hL]; ring
  have e2 : m + L = b := by rw [hm, hL]; ring
  have hc := continuousOn_shift hf0
  have h2 := abs_shift_sub_le (k := 1) hab hf (by norm_num) hK
  have h1 := abs_le_of_abs_deriv_le 1 (C := 2 * K) (L := L)
    (E := fun t ↦ f (m + t) + f (m - t) - 2 * f m)
    (E' := fun t ↦ iteratedDerivWithin 1 f (Icc a b) (m + t) -
      iteratedDerivWithin 1 f (Icc a b) (m - t))
    (by simp [two_mul]) ((hc.1.add hc.2).sub continuousOn_const)
    (fun t ht ↦ by
      have h := hasDerivAt_shift hab hf (k := 0) (by norm_num) ht
      simp only [iteratedDerivWithin_zero] at h
      exact ((h.1.add h.2).sub_const _).congr_deriv (by ring))
    (fun t ht ↦ by simpa using h2 t (Ioo_subset_Icc_self ht))
  have h0 := abs_le_of_abs_deriv_le 2 (C := K) (L := L)
    (E := fun t ↦ (∫ x in (m - t)..(m + t), f x) - 2 * t * f m)
    (E' := fun t ↦ f (m + t) + f (m - t) - 2 * f m)
    (by simp) (hF.1.sub (Continuous.continuousOn (by fun_prop)))
    (fun t ht ↦ ((hF.2 t ht).sub (((hasDerivAt_id t).const_mul 2).mul_const (f m))).congr_deriv
      (by ring))
    (fun t ht ↦ (h1 t (Ioo_subset_Icc_self ht)).trans_eq (by push_cast; ring)) L hLmem
  have e3 : 2 * L = b - a := by rw [hL]; ring
  simp only [e1, e2, e3] at h0
  refine h0.trans_eq ?_
  rw [hL]
  push_cast
  ring

/-- **Lemma A.1**, Simpson rule. -/
theorem simpson_rule {f : ℝ → ℝ} {a b K : ℝ} (hab : a < b) (hf : ContDiffOn ℝ 4 f (Icc a b))
    (hK : ∀ x ∈ Icc a b, |iteratedDerivWithin 4 f (Icc a b) x| ≤ K) :
    |(∫ x in a..b, f x) - (b - a) / 6 * (f a + 4 * f ((a + b) / 2) + f b)| ≤
      (b - a) ^ 5 * K / 2880 := by
  set L := (b - a) / 2 with hL
  set m := (a + b) / 2 with hm
  have hLmem : L ∈ Icc 0 L := ⟨by linarith, le_rfl⟩
  have hf0 : ContinuousOn f (Icc a b) := hf.continuousOn
  have hF := integral_shift hab hf0
  have e1 : m - L = a := by rw [hm, hL]; ring
  have e2 : m + L = b := by rw [hm, hL]; ring
  have hc0 := continuousOn_shift hf0
  have hc1 := continuousOn_shift (continuousOn_deriv hab hf (k := 1) (by norm_num))
  have hc2 := continuousOn_shift (continuousOn_deriv hab hf (k := 2) (by norm_num))
  have h4 := abs_shift_sub_le (k := 3) hab hf (by norm_num) hK
  set f1 := iteratedDerivWithin 1 f (Icc a b) with hf1
  set f2 := iteratedDerivWithin 2 f (Icc a b) with hf2
  have hd0 (t : ℝ) (ht : t ∈ Ioo 0 L) : HasDerivAt (fun t ↦ f (m + t)) (f1 (m + t)) t ∧
      HasDerivAt (fun t ↦ f (m - t)) (-f1 (m - t)) t := by
    simpa only [iteratedDerivWithin_zero] using hasDerivAt_shift hab hf (k := 0) (by norm_num) ht
  have hd1 (t : ℝ) (ht : t ∈ Ioo 0 L) := hasDerivAt_shift hab hf (k := 1) (by norm_num) ht
  have hd2 (t : ℝ) (ht : t ∈ Ioo 0 L) := hasDerivAt_shift hab hf (k := 2) (by norm_num) ht
  have hid (t : ℝ) : HasDerivAt (fun t : ℝ ↦ t / 3) (1 / 3) t := (hasDerivAt_id t).div_const 3
  have hidc : ContinuousOn (fun t : ℝ ↦ t / 3) (Icc 0 L) := Continuous.continuousOn (by fun_prop)
  have h2 := abs_le_of_abs_deriv_le 2 (C := 2 * K / 3) (L := L)
    (E := fun t ↦ 1 / 3 * (f1 (m + t) - f1 (m - t)) - t / 3 * (f2 (m + t) + f2 (m - t)))
    (E' := fun t ↦ -(t / 3) * (iteratedDerivWithin 3 f (Icc a b) (m + t) -
      iteratedDerivWithin 3 f (Icc a b) (m - t)))
    (by simp) ((continuousOn_const.mul (hc1.1.sub hc1.2)).sub (hidc.mul (hc2.1.add hc2.2)))
    (fun t ht ↦ ((((hd1 t ht).1.sub (hd1 t ht).2).const_mul (1 / 3 : ℝ)).sub
      ((hid t).mul ((hd2 t ht).1.add (hd2 t ht).2))).congr_deriv
        (by simp only [Pi.add_apply, ← hm, ← hf2, Nat.reduceAdd]; ring))
    (fun t ht ↦ by
      have h3 : 0 ≤ t / 3 := by linarith [ht.1]
      rw [abs_mul, abs_neg, abs_of_nonneg h3]
      exact (mul_le_mul_of_nonneg_left (h4 t (Ioo_subset_Icc_self ht)) h3).trans_eq (by ring))
  have h1 := abs_le_of_abs_deriv_le 3 (C := 2 * K / 9) (L := L)
    (E := fun t ↦
      2 / 3 * (f (m + t) + f (m - t)) - 4 / 3 * f m - t / 3 * (f1 (m + t) - f1 (m - t)))
    (E' := fun t ↦ 1 / 3 * (f1 (m + t) - f1 (m - t)) - t / 3 * (f2 (m + t) + f2 (m - t)))
    (by simp only [add_zero, sub_zero]; ring)
    (((continuousOn_const.mul (hc0.1.add hc0.2)).sub continuousOn_const).sub
      (hidc.mul (hc1.1.sub hc1.2)))
    (fun t ht ↦ (((((hd0 t ht).1.add (hd0 t ht).2).const_mul (2 / 3 : ℝ)).sub_const _).sub
      ((hid t).mul ((hd1 t ht).1.sub (hd1 t ht).2))).congr_deriv
        (by simp only [Pi.sub_apply, ← hm, ← hf1, ← hf2, Nat.reduceAdd]; ring))
    (fun t ht ↦ (h2 t (Ioo_subset_Icc_self ht)).trans_eq (by push_cast; ring))
  have h0 := abs_le_of_abs_deriv_le 4 (C := K / 18) (L := L)
    (E := fun t ↦ (∫ x in (m - t)..(m + t), f x) - t / 3 * (f (m - t) + 4 * f m + f (m + t)))
    (E' := fun t ↦
      2 / 3 * (f (m + t) + f (m - t)) - 4 / 3 * f m - t / 3 * (f1 (m + t) - f1 (m - t)))
    (by simp) (hF.1.sub (hidc.mul ((hc0.2.add continuousOn_const).add hc0.1)))
    (fun t ht ↦ ((hF.2 t ht).sub ((hid t).mul
      (((hd0 t ht).2.add_const (4 * f m)).add (hd0 t ht).1))).congr_deriv (by
        simp only [Pi.add_apply, ← hm]; ring))
    (fun t ht ↦ (h1 t (Ioo_subset_Icc_self ht)).trans_eq (by push_cast; ring)) L hLmem
  have e3 : L / 3 = (b - a) / 6 := by rw [hL]; ring
  simp only [e1, e2, e3] at h0
  refine h0.trans_eq ?_
  rw [hL]
  push_cast
  ring

/-- **Lemma A.2**, the midpoint rule with a correction term. -/
theorem corrected_midpoint_rule {f : ℝ → ℝ} {a b K : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 3 f (Icc a b))
    (hK : ∀ x ∈ Icc a b, |iteratedDerivWithin 3 f (Icc a b) x| ≤ K) :
    |(∫ x in a..b, f x) - (b - a) * f ((a + b) / 2) -
        (b - a) ^ 2 / 24 * ∫ x in a..b, iteratedDerivWithin 2 f (Icc a b) x| ≤
      (b - a) ^ 4 * K / 64 := by
  set L := (b - a) / 2 with hL
  set m := (a + b) / 2 with hm
  have hLmem : L ∈ Icc 0 L := ⟨by linarith, le_rfl⟩
  have hf0 : ContinuousOn f (Icc a b) := hf.continuousOn
  have hF := integral_shift hab hf0
  have e1 : m - L = a := by rw [hm, hL]; ring
  have e2 : m + L = b := by rw [hm, hL]; ring
  have hc0 := continuousOn_shift hf0
  have hc1 := continuousOn_shift (continuousOn_deriv hab hf (k := 1) (by norm_num))
  have hg2 := continuousOn_deriv hab hf (k := 2) (by norm_num)
  have hc2 := continuousOn_shift hg2
  have hF2 := integral_shift hab hg2
  set f1 := iteratedDerivWithin 1 f (Icc a b)
  set f2 := iteratedDerivWithin 2 f (Icc a b) with hf2
  have hd0 (t : ℝ) (ht : t ∈ Ioo 0 L) : HasDerivAt (fun t ↦ f (m + t)) (f1 (m + t)) t ∧
      HasDerivAt (fun t ↦ f (m - t)) (-f1 (m - t)) t := by
    simpa only [iteratedDerivWithin_zero] using hasDerivAt_shift hab hf (k := 0) (by norm_num) ht
  have hd1 (t : ℝ) (ht : t ∈ Ioo 0 L) := hasDerivAt_shift hab hf (k := 1) (by norm_num) ht
  have hd2 (t : ℝ) (ht : t ∈ Ioo 0 L) := hasDerivAt_shift hab hf (k := 2) (by norm_num) ht
  have h3 := abs_le_of_abs_deriv_le 0 (C := 2 * K) (L := L)
    (E := fun t ↦ f2 (m + t) + f2 (m - t) - 2 * f2 m)
    (E' := fun t ↦ iteratedDerivWithin 3 f (Icc a b) (m + t) -
      iteratedDerivWithin 3 f (Icc a b) (m - t))
    (by simp [two_mul]) ((hc2.1.add hc2.2).sub continuousOn_const)
    (fun t ht ↦ (((hd2 t ht).1.add (hd2 t ht).2).sub_const _).congr_deriv (by ring))
    (fun t ht ↦ by
      have k1 := hK (m + t) ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
      have k2 := hK (m - t) ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
      rw [pow_zero, mul_one]
      exact (abs_sub _ _).trans (by linarith))
  have hG := abs_le_of_abs_deriv_le 1 (C := 2 * K) (L := L)
    (E := fun t ↦ (∫ x in (m - t)..(m + t), f2 x) - 2 * t * f2 m)
    (E' := fun t ↦ f2 (m + t) + f2 (m - t) - 2 * f2 m)
    (by simp) (hF2.1.sub (Continuous.continuousOn (by fun_prop)))
    (fun t ht ↦ ((hF2.2 t ht).sub (((hasDerivAt_id t).const_mul 2).mul_const (f2 m))).congr_deriv
      (by ring))
    (fun t ht ↦ (h3 t (Ioo_subset_Icc_self ht)).trans_eq (by simp)) L hLmem
  have h2 := abs_le_of_abs_deriv_le 1 (C := 2 * K) (L := L)
    (E := fun t ↦ f1 (m + t) - f1 (m - t) - 2 * t * f2 m)
    (E' := fun t ↦ f2 (m + t) + f2 (m - t) - 2 * f2 m)
    (by simp) ((hc1.1.sub hc1.2).sub (Continuous.continuousOn (by fun_prop)))
    (fun t ht ↦ (((hd1 t ht).1.sub (hd1 t ht).2).sub
      (((hasDerivAt_id t).const_mul 2).mul_const (f2 m))).congr_deriv
        (by simp only [← hm, ← hf2, Nat.reduceAdd]; ring))
    (fun t ht ↦ (h3 t (Ioo_subset_Icc_self ht)).trans_eq (by simp))
  have h1 := abs_le_of_abs_deriv_le 2 (C := K) (L := L)
    (E := fun t ↦ f (m + t) + f (m - t) - 2 * f m - f2 m * t ^ 2)
    (E' := fun t ↦ f1 (m + t) - f1 (m - t) - 2 * t * f2 m)
    (by simp [two_mul])
    (((hc0.1.add hc0.2).sub continuousOn_const).sub (Continuous.continuousOn (by fun_prop)))
    (fun t ht ↦ ((((hd0 t ht).1.add (hd0 t ht).2).sub_const _).sub
      ((hasDerivAt_pow 2 t).const_mul (f2 m))).congr_deriv (by push_cast; ring))
    (fun t ht ↦ (h2 t (Ioo_subset_Icc_self ht)).trans_eq (by push_cast; ring))
  have h0 := abs_le_of_abs_deriv_le 3 (C := K / 3) (L := L)
    (E := fun t ↦ (∫ x in (m - t)..(m + t), f x) - 2 * t * f m - f2 m * t ^ 3 / 3)
    (E' := fun t ↦ f (m + t) + f (m - t) - 2 * f m - f2 m * t ^ 2)
    (by simp) ((hF.1.sub (Continuous.continuousOn (by fun_prop))).sub
      (Continuous.continuousOn (by fun_prop)))
    (fun t ht ↦ (((hF.2 t ht).sub (((hasDerivAt_id t).const_mul 2).mul_const (f m))).sub
      (((hasDerivAt_pow 3 t).const_mul (f2 m)).div_const 3)).congr_deriv (by push_cast; ring))
    (fun t ht ↦ (h1 t (Ioo_subset_Icc_self ht)).trans_eq (by push_cast; ring)) L hLmem
  have e3 : 2 * L = b - a := by rw [hL]; ring
  simp only [e1, e2] at h0 hG
  have key : (∫ x in a..b, f x) - (b - a) * f m - (b - a) ^ 2 / 24 * ∫ x in a..b, f2 x =
      ((∫ x in a..b, f x) - 2 * L * f m - f2 m * L ^ 3 / 3) -
        L ^ 2 / 6 * ((∫ x in a..b, f2 x) - 2 * L * f2 m) := by
    rw [← e3]; ring
  have hL6 : 0 ≤ L ^ 2 / 6 := by positivity
  rw [key]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hL6]
  refine (add_le_add h0 (mul_le_mul_of_nonneg_left hG hL6)).trans_eq ?_
  rw [hL]
  push_cast
  ring

end OptimalCondition
