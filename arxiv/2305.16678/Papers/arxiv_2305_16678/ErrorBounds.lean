module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prit Pritam Paikaray, Sanghamitra Beuria,
   Nigam Chandra Parida, "Numerical Approximation of Stochastic Volterra-Fredholm Integral
   Equation using Walsh Function", arXiv:2305.16678, https://arxiv.org/abs/2305.16678. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16678.WalshProperties

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 5 Error Bounds: Walsh Approximation Convergence

This module formalizes Theorems 5.1 (`\label{fin}`, `main.tex:287-289`) and 5.2
(`\label{Thk}`, `main.tex:302-304`) from Paikaray, Beuria, and Parida (`arXiv:2305.16678`):

* **Dyadic endpoint counterexamples** (`theorem_5_1_dyadic_endpoint_counterexample`,
  `theorem_5_2_dyadic_endpoint_counterexample`): since Definition 2.1 sets `sgn(0) = 0`, we have
  `w_n(0) = 0` for all `n ≥ 1`, so for the `1`-Lipschitz function `f(t) = t` (resp. `k(s, t) = s`),
  `|f(0) - f_m(0)| = 1 / 2` (resp. `|k(0, 0) - k_m(0, 0)| = 1 / 2`) for every `m = 2^k`.
* **Theorem 5.1**: for Lipschitz `f`, `|f(t) - f_m(t)| ≤ C h` (`h = 2⁻ᵏ`) at every
  non-dyadic `t ∈ [0, 1)` (`theorem_5_1_pointwise_of_mem_Ioo`), hence `a.e.` on `[0, 1)`
  (`theorem_5_1_ae`), in `L²([0, 1))` (`theorem_5_1_l2`), and in `L²(P)` for stochastic `f`
  (`theorem_5_1_stochastic`).
* **Theorem 5.2**: for Euclidean Lipschitz `k` on `[0, 1]²`,
  `|k(x, y) - k_m(x, y)| ≤ √2 L h` at every non-dyadic `(x, y) ∈ [0, 1)²`
  (`theorem_5_2_pointwise_of_mem_Ioo`), hence `a.e.` on `[0, 1)²` (`theorem_5_2_ae`), in
  `L²([0, 1)²)` (`theorem_5_2_l2`), and in `L²(P)` for stochastic `k` (`theorem_5_2_stochastic`).
-/

public section

noncomputable section

open MeasureTheory Finset Set

namespace Papers.arxiv_2305_16678

/-! ### Regularity and Interval Integrability from Lipschitz Conditions -/

lemma continuousOn_Icc_of_lipschitz {f : ℝ → ℝ} {C : ℝ}
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |f s - f t| ≤ C * |s - t|) :
    ContinuousOn f (Icc (0 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]
  intro s hs ε hε
  set M : ℝ := max C 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  refine ⟨ε / M, div_pos hε hM, fun t ht hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  calc |f t - f s| ≤ C * |t - s| := hf t ht s hs
    _ ≤ M * |t - s| := mul_le_mul_of_nonneg_right (le_max_left C 1) (abs_nonneg _)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hdist hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

lemma intervalIntegrable_of_lipschitzOn_Icc {f : ℝ → ℝ} {C : ℝ}
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |f s - f t| ≤ C * |s - t|)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable f volume a b := by
  have hcont := continuousOn_Icc_of_lipschitz hf
  apply ContinuousOn.intervalIntegrable
  refine hcont.mono ?_
  intro x hx
  rw [Set.mem_uIcc] at hx
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨le_trans ha.1 h1, le_trans h2 hb.2⟩
  · exact ⟨le_trans hb.1 h1, le_trans h2 ha.2⟩

lemma intervalIntegrable_2D_inner_of_lipschitz {K : ℝ → ℝ → ℝ} {L : ℝ}
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |K s t - K x y| ≤ L * Real.sqrt ((s - x) ^ 2 + (t - y) ^ 2)) :
    ∀ s ∈ Icc (0 : ℝ) 1, IntervalIntegrable (fun t ↦ K s t) volume 0 1 := by
  intro s hs
  refine intervalIntegrable_of_lipschitzOn_Icc (C := L) ?_
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  intro t₁ ht₁ t₂ ht₂
  have h := hK s hs t₁ ht₁ s hs t₂ ht₂
  simpa [sub_self, Real.sqrt_sq_eq_abs] using h

lemma intervalIntegrable_2D_outer_of_lipschitz {K : ℝ → ℝ → ℝ} {L : ℝ}
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |K s t - K x y| ≤ L * Real.sqrt ((s - x) ^ 2 + (t - y) ^ 2)) :
    ∀ k j : ℕ, j < 2 ^ k → IntervalIntegrable
      (fun s ↦ ∫ t in ((j : ℝ) / ((2 ^ k : ℕ) : ℝ))..(((j + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)),
        K s t) volume 0 1 := by
  intro k j hj
  set a : ℝ := (j : ℝ) / ((2 ^ k : ℕ) : ℝ)
  set b : ℝ := ((j + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)
  have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) (by positivity)
  have ha_mem : a ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
    rw [div_le_one (by positivity)]; exact_mod_cast hj.le⟩
  have hb_mem : b ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
    rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_le_of_lt hj⟩
  have hinner : ∀ s ∈ Icc (0 : ℝ) 1, IntervalIntegrable (fun t ↦ K s t) volume a b := fun s hs ↦
    (intervalIntegrable_2D_inner_of_lipschitz hK s hs).mono_set (by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), Set.uIcc_of_le hab]
      exact Set.Icc_subset_Icc ha_mem.1 hb_mem.2)
  refine intervalIntegrable_of_lipschitzOn_Icc (C := L * (b - a)) ?_
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  intro s₁ hs₁ s₂ hs₂
  rw [← intervalIntegral.integral_sub (hinner s₁ hs₁) (hinner s₂ hs₂)]
  have hnorm : |∫ t in a..b, (K s₁ t - K s₂ t)| ≤ ∫ t in a..b, |K s₁ t - K s₂ t| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (f := fun t ↦ K s₁ t - K s₂ t) hab
  have hpt : ∀ t ∈ Icc a b, |K s₁ t - K s₂ t| ≤ L * |s₁ - s₂| := fun t ht ↦ by
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨le_trans ha_mem.1 ht.1, le_trans ht.2 hb_mem.2⟩
    have h := hK s₁ hs₁ t ht01 s₂ hs₂ t ht01
    simpa [sub_self, Real.sqrt_sq_eq_abs] using h
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ L * |s₁ - s₂|) volume a b :=
    intervalIntegrable_const
  have hint_abs : IntervalIntegrable (fun t ↦ |K s₁ t - K s₂ t|) volume a b :=
    ((hinner s₁ hs₁).sub (hinner s₂ hs₂)).abs
  have hmono := intervalIntegral.integral_mono_on hab hint_abs hint_const hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  calc |∫ t in a..b, (K s₁ t - K s₂ t)| ≤ ∫ t in a..b, |K s₁ t - K s₂ t| := hnorm
    _ ≤ (b - a) * (L * |s₁ - s₂|) := hmono
    _ = L * (b - a) * |s₁ - s₂| := by ring

/-! ### Dyadic Grid Null-Set and Evaluation Helpers -/

lemma ae_not_dyadic_Ico (k : ℕ) :
    ∀ᵐ t ∂(volume.restrict (Ico (0 : ℝ) 1)),
      ∃ j : ℕ, j < 2 ^ k ∧
        t ∈ Ioo ((j : ℝ) / ((2 ^ k : ℕ) : ℝ)) (((j + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)) := by
  have hfin : ∀ᵐ t : ℝ, ∀ r : ℕ, t ≠ (r : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
    rw [ae_all_iff]; intro r; rw [ae_iff]; simp
  have hmem : ∀ᵐ t ∂(volume.restrict (Ico (0 : ℝ) 1)), t ∈ Ico (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ico
  filter_upwards [ae_restrict_of_ae hfin, hmem] with t ht_ne ht
  have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (by
    have h0 := ht_ne 0
    simp only [Nat.cast_zero, zero_div] at h0
    exact h0.symm)
  have hpow : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  set j : ℕ := ⌊t * ((2 ^ k : ℕ) : ℝ)⌋₊
  have hj_lt : j < 2 ^ k := (Nat.floor_lt (mul_nonneg ht.1 hpow.le)).mpr (by nlinarith [ht.2])
  refine ⟨j, hj_lt, ?_⟩
  constructor
  · have hle : (j : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ t :=
      (div_le_iff₀ hpow).mpr (Nat.floor_le (mul_nonneg ht.1 hpow.le))
    exact lt_of_le_of_ne hle (ht_ne j).symm
  · rw [lt_div_iff₀ hpow, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one (t * ((2 ^ k : ℕ) : ℝ))

@[simp] lemma walsh_zero_eval_pos_order {n : ℕ} (hn : 0 < n) : walsh n 0 = 0 := by
  rw [walsh_def]
  have hbit : ∃ p ∈ Finset.range (Nat.log2 n + 1), n.testBit p = true := by
    refine ⟨Nat.log2 n, Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
    have h1 : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le hn.ne'
    have h2 : n < 2 ^ (Nat.log2 n + 1) := (Nat.log2_lt hn.ne').mp (Nat.lt_succ_self _)
    have hdiv : n / 2 ^ Nat.log2 n = 1 := by
      rw [pow_succ] at h2
      have : 1 ≤ n / 2 ^ Nat.log2 n := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
      have : n / 2 ^ Nat.log2 n < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
      omega
    simp [hdiv]
  obtain ⟨p, hp_mem, hp_bit⟩ := hbit
  refine Finset.prod_eq_zero hp_mem ?_
  simp [hp_bit, rademacher_succ, signReal_zero]

/-! ### Theorem 5.1 (`\label{fin}`, `main.tex:287-289`) -/

/-- **Dyadic endpoint counterexample to Theorem 5.1 (`main.tex:287-289`,
`README.md#formalization-notes`)**:
under Definition 2.1 (`sgn(0) = 0`), `w_n(0) = 0` for all `n ≥ 1`. Consequently, the
`1`-Lipschitz function `f(t) = t` (`f ∈ L²([0, 1))`) satisfies `|f(0) - f_m(0)| = 1 / 2` for
every `m = 2^k` (`k : ℕ`), so the pointwise error bound fails at the dyadic endpoint `t = 0`. -/
theorem theorem_5_1_dyadic_endpoint_counterexample :
    let f : ℝ → ℝ := fun t ↦ t
    (∀ s t : ℝ, |f s - f t| ≤ 1 * |s - t|) ∧
      MemLp f 2 (volume.restrict (Ico (0 : ℝ) 1)) ∧
      ∀ k : ℕ, |f 0 - walshApprox (2 ^ k) f 0| = 1 / 2 := by
  intro f
  refine ⟨fun s t ↦ by simp [f], ?_, fun k ↦ ?_⟩
  · refine MemLp.of_bound continuous_id.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2.le
  · have hm : 0 < 2 ^ k := by positivity
    rw [walshApprox_def, Finset.sum_eq_single 0]
    · have h0 : walshCoeff f 0 = 1 / 2 := by
        rw [walshCoeff_def]
        simp_rw [walsh_zero, mul_one, f]
        rw [integral_id]
        norm_num
      rw [h0, walsh_zero, mul_one]
      norm_num [f]
    · intro i _ hi0
      rw [walsh_zero_eval_pos_order (Nat.pos_of_ne_zero hi0), mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr hm) h

/-- **Theorem 5.1 pointwise on non-dyadic subintervals**:
if `f` is `C`-Lipschitz on `[0, 1]` (`0 ≤ C`), then on every open dyadic subinterval
`(j / 2^k, (j + 1) / 2^k)` (`j < 2^k`), `|f(t) - f_m(t)| ≤ C * 2⁻ᵏ`. -/
theorem theorem_5_1_pointwise_of_mem_Ioo {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |f s - f t| ≤ C * |s - t|)
    {k j : ℕ} (hj : j < 2 ^ k) {t : ℝ}
    (ht : t ∈ Ioo ((j : ℝ) / ((2 ^ k : ℕ) : ℝ)) (((j + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ))) :
    |f t - walshApprox (2 ^ k) f t| ≤ C * ((2 ^ k : ℕ) : ℝ)⁻¹ := by
  set a : ℝ := (j : ℝ) / ((2 ^ k : ℕ) : ℝ)
  set b : ℝ := ((j + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)
  have hm_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hm_pos.le
  have ha0 : 0 ≤ a := by positivity
  have hb1 : b ≤ 1 := by rw [div_le_one hm_pos]; exact_mod_cast Nat.succ_le_of_lt hj
  have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨le_trans ha0 ht.1.le, le_trans ht.2.le hb1⟩
  have hf_int : IntervalIntegrable f volume 0 1 :=
    intervalIntegrable_of_lipschitzOn_Icc hf ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hf_ab : IntervalIntegrable f volume a b :=
    intervalIntegrable_of_lipschitzOn_Icc hf ⟨ha0, le_trans hab hb1⟩ ⟨le_trans ha0 hab, hb1⟩
  have hba : b - a = ((2 ^ k : ℕ) : ℝ)⁻¹ := by
    dsimp only [a, b]; push_cast; field_simp; ring
  have hm_ba : ((2 ^ k : ℕ) : ℝ) * (b - a) = 1 := by
    rw [hba, mul_inv_cancel₀ hm_pos.ne']
  rw [walshApprox_eq_dyadic_avg hj hf_int ht]
  have hconst : f t = ((2 ^ k : ℕ) : ℝ) * ∫ _ in a..b, f t := by
    rw [intervalIntegral.integral_const, smul_eq_mul, ← mul_assoc, hm_ba, one_mul]
  conv_lhs => arg 1; arg 1; rw [hconst]
  rw [← mul_sub, ← intervalIntegral.integral_sub intervalIntegrable_const hf_ab, abs_mul,
    abs_of_pos hm_pos]
  have hnorm : |∫ s in a..b, (f t - f s)| ≤ ∫ s in a..b, |f t - f s| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (f := fun s ↦ f t - f s) hab
  have hpt : ∀ s ∈ Icc a b, |f t - f s| ≤ C * ((2 ^ k : ℕ) : ℝ)⁻¹ := fun s hs ↦ by
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨le_trans ha0 hs.1, le_trans hs.2 hb1⟩
    have hts : |t - s| ≤ ((2 ^ k : ℕ) : ℝ)⁻¹ := by
      rw [abs_sub_le_iff, ← hba]
      constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
    exact (hf t ht01 s hs01).trans (mul_le_mul_of_nonneg_left hts hC)
  have hmono := intervalIntegral.integral_mono_on hab
    ((intervalIntegrable_const.sub hf_ab).abs) intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, hba] at hmono
  calc ((2 ^ k : ℕ) : ℝ) * |∫ s in a..b, (f t - f s)|
      ≤ ((2 ^ k : ℕ) : ℝ) * ∫ s in a..b, |f t - f s| :=
        mul_le_mul_of_nonneg_left hnorm hm_pos.le
    _ ≤ ((2 ^ k : ℕ) : ℝ) * (((2 ^ k : ℕ) : ℝ)⁻¹ * (C * ((2 ^ k : ℕ) : ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_left hmono hm_pos.le
    _ = C * ((2 ^ k : ℕ) : ℝ)⁻¹ := by
        rw [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul]

/-- **Theorem 5.1 almost everywhere on `[0, 1)`**:
`|f(t) - f_m(t)| ≤ C * 2⁻ᵏ` for Lebesgue-almost every `t ∈ [0, 1)`. -/
theorem theorem_5_1_ae {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |f s - f t| ≤ C * |s - t|) (k : ℕ) :
    ∀ᵐ t ∂(volume.restrict (Ico (0 : ℝ) 1)),
      |f t - walshApprox (2 ^ k) f t| ≤ C * ((2 ^ k : ℕ) : ℝ)⁻¹ := by
  filter_upwards [ae_not_dyadic_Ico k] with t ⟨j, hj, ht⟩
  exact theorem_5_1_pointwise_of_mem_Ioo hC hf hj ht

/-- **Theorem 5.1 in `L²([0, 1))`**:
`∫_{[0, 1)} |f(t) - f_m(t)|² dt ≤ (C * 2⁻ᵏ)²`. -/
theorem theorem_5_1_l2 {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |f s - f t| ≤ C * |s - t|) (k : ℕ) :
    ∫ t in Ico (0 : ℝ) 1, (f t - walshApprox (2 ^ k) f t) ^ 2 ≤
      (C * ((2 ^ k : ℕ) : ℝ)⁻¹) ^ 2 := by
  have hm_f : ContinuousOn f (Ico 0 1) :=
    (continuousOn_Icc_of_lipschitz hf).mono Ico_subset_Icc_self
  have hm_w : Measurable (walshApprox (2 ^ k) f) := by
    have : walshApprox (2 ^ k) f = fun t ↦ ∑ i ∈ Finset.range (2 ^ k), walshCoeff f i * walsh i t :=
      funext (walshApprox_def (2 ^ k) f)
    rw [this]
    exact Finset.measurable_sum _ fun i _ ↦ (measurable_walsh i).const_mul _
  have haes : AEStronglyMeasurable (fun t ↦ (f t - walshApprox (2 ^ k) f t) ^ 2)
      (volume.restrict (Ico (0 : ℝ) 1)) :=
    (((hm_f.aestronglyMeasurable measurableSet_Ico).sub
      hm_w.aestronglyMeasurable).pow 2)
  have hfin_Ico : volume (Ico (0 : ℝ) 1) < ⊤ := by simp
  have hconst_int : Integrable (fun _ : ℝ ↦ (C * ((2 ^ k : ℕ) : ℝ)⁻¹) ^ 2)
      (volume.restrict (Ico (0 : ℝ) 1)) :=
    integrableOn_const (hs := hfin_Ico.ne)
  have hle_ae : ∀ᵐ t ∂(volume.restrict (Ico (0 : ℝ) 1)),
      (f t - walshApprox (2 ^ k) f t) ^ 2 ≤ (C * ((2 ^ k : ℕ) : ℝ)⁻¹) ^ 2 := by
    filter_upwards [theorem_5_1_ae hC hf k] with t ht
    simpa only [sq_abs] using sq_le_sq' (by
      have := abs_nonneg (f t - walshApprox (2 ^ k) f t)
      linarith [abs_le.mp ht]) (abs_le.mp ht).2
  have hlhs_int : Integrable (fun t ↦ (f t - walshApprox (2 ^ k) f t) ^ 2)
      (volume.restrict (Ico (0 : ℝ) 1)) :=
    hconst_int.mono' haes (by
      filter_upwards [hle_ae] with t ht
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact ht)
  have hmono := integral_mono_ae hlhs_int hconst_int hle_ae
  simpa [Measure.real] using hmono

/-- **Theorem 5.1 in `L²(P)` for stochastic processes**:
if `f : ℝ → Ω → ℝ` has `P`-a.s. `C`-Lipschitz paths on `[0, 1]` and measurable error at a
non-dyadic `t ∈ (j / 2^k, (j + 1) / 2^k)`, then `‖f(t) - f_m(t)‖₂ ≤ C * 2⁻ᵏ`. -/
theorem theorem_5_1_stochastic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℝ → Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf_lip : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |f s ω - f t ω| ≤ C * |s - t|)
    {k j : ℕ} (hj : j < 2 ^ k) {t : ℝ}
    (ht : t ∈ Ioo ((j : ℝ) / ((2 ^ k : ℕ) : ℝ)) (((j + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)))
    (hm_err : AEStronglyMeasurable (fun ω ↦ f t ω - walshApproxProc (2 ^ k) f t ω) P) :
    l2Norm P (fun ω ↦ f t ω - walshApproxProc (2 ^ k) f t ω) ≤ C * ((2 ^ k : ℕ) : ℝ)⁻¹ := by
  have hsq_ae : ∀ᵐ ω ∂P,
      (f t ω - walshApproxProc (2 ^ k) f t ω) ^ 2 ≤ (C * ((2 ^ k : ℕ) : ℝ)⁻¹) ^ 2 := by
    filter_upwards [hf_lip] with ω hω
    have hpt := theorem_5_1_pointwise_of_mem_Ioo hC hω hj ht
    rw [walshApproxProc_apply]
    simpa only [sq_abs] using sq_le_sq' (by linarith [abs_le.mp hpt]) (abs_le.mp hpt).2
  have hconst_int : Integrable (fun _ : Ω ↦ (C * ((2 ^ k : ℕ) : ℝ)⁻¹) ^ 2) P :=
    integrable_const _
  have hlhs_int : Integrable (fun ω ↦ (f t ω - walshApproxProc (2 ^ k) f t ω) ^ 2) P :=
    hconst_int.mono' (hm_err.pow 2) (by
      filter_upwards [hsq_ae] with ω hω
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hω)
  have hint_le : ∫ ω, (f t ω - walshApproxProc (2 ^ k) f t ω) ^ 2 ∂P ≤
      (C * ((2 ^ k : ℕ) : ℝ)⁻¹) ^ 2 := by
    simpa using integral_mono_ae hlhs_int hconst_int hsq_ae
  rw [l2Norm_def]
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg hC (by positivity), hint_le⟩

/-! ### Theorem 5.2 (`\label{Thk}`, `main.tex:302-304`) -/

/-- **Dyadic endpoint counterexample to Theorem 5.2 (`main.tex:302-304`,
`README.md#formalization-notes`)**:
the `1`-Lipschitz kernel `k(s, t) = s` satisfies `|k(0, 0) - k_m(0, 0)| = 1 / 2` for every
`m = 2^k` because `w_n(0) = 0` for all `n ≥ 1`. -/
theorem theorem_5_2_dyadic_endpoint_counterexample :
    let K : ℝ → ℝ → ℝ := fun s _ ↦ s
    (∀ s t x y : ℝ, |K s t - K x y| ≤ 1 * Real.sqrt ((s - x) ^ 2 + (t - y) ^ 2)) ∧
      ∀ k : ℕ, |K 0 0 - walshApprox2D (2 ^ k) K 0 0| = 1 / 2 := by
  intro K
  refine ⟨fun s t x y ↦ ?_, fun k ↦ ?_⟩
  · simp only [K, one_mul]
    calc |s - x| = Real.sqrt ((s - x) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((s - x) ^ 2 + (t - y) ^ 2) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  · have hm : 0 < 2 ^ k := by positivity
    rw [walshApprox2D_def, Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · have h00 : walshCoeff2D K 0 0 = 1 / 2 := by
          rw [walshCoeff2D_def]
          simp_rw [walsh_zero, mul_one, K, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
            one_mul, integral_id]
          norm_num
        rw [h00, walsh_zero, mul_one, mul_one]
        norm_num [K]
      · intro j _ hj0
        rw [walsh_zero_eval_pos_order (Nat.pos_of_ne_zero hj0), mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr hm) h
    · intro i _ hi0
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [walsh_zero_eval_pos_order (Nat.pos_of_ne_zero hi0), mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_range.mpr hm) h

/-- **Theorem 5.2 pointwise on non-dyadic subsquares**:
if `K` is Euclidean `L`-Lipschitz on `[0, 1]²` (`0 ≤ L`), then on every open dyadic subsquare
`(a / 2^k, (a + 1) / 2^k) × (b / 2^k, (b + 1) / 2^k)` (`a, b < 2^k`),
`|K(x, y) - K_m(x, y)| ≤ √2 L 2⁻ᵏ`. -/
theorem theorem_5_2_pointwise_of_mem_Ioo {K : ℝ → ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |K s t - K x y| ≤ L * Real.sqrt ((s - x) ^ 2 + (t - y) ^ 2))
    {k a b : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k) {x y : ℝ}
    (hx : x ∈ Ioo ((a : ℝ) / ((2 ^ k : ℕ) : ℝ)) (((a + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)))
    (hy : y ∈ Ioo ((b : ℝ) / ((2 ^ k : ℕ) : ℝ)) (((b + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ))) :
    |K x y - walshApprox2D (2 ^ k) K x y| ≤ Real.sqrt 2 * L * ((2 ^ k : ℕ) : ℝ)⁻¹ := by
  set a₀ : ℝ := (a : ℝ) / ((2 ^ k : ℕ) : ℝ)
  set a₁ : ℝ := ((a + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)
  set b₀ : ℝ := (b : ℝ) / ((2 ^ k : ℕ) : ℝ)
  set b₁ : ℝ := ((b + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)
  have hm_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have ha_le : a₀ ≤ a₁ := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ a) hm_pos.le
  have hb_le : b₀ ≤ b₁ := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ b) hm_pos.le
  have ha_len : a₁ - a₀ = ((2 ^ k : ℕ) : ℝ)⁻¹ := by dsimp [a₀, a₁]; push_cast; field_simp; ring
  have hb_len : b₁ - b₀ = ((2 ^ k : ℕ) : ℝ)⁻¹ := by dsimp [b₀, b₁]; push_cast; field_simp; ring
  have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by positivity) hx.1.le,
    le_trans hx.2.le (by rw [div_le_one hm_pos]; exact_mod_cast Nat.succ_le_of_lt ha)⟩
  have hy01 : y ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by positivity) hy.1.le,
    le_trans hy.2.le (by rw [div_le_one hm_pos]; exact_mod_cast Nat.succ_le_of_lt hb)⟩
  have hK_inner := intervalIntegrable_2D_inner_of_lipschitz hK
  have hK_outer := intervalIntegrable_2D_outer_of_lipschitz hK k
  have hdiff_inner : ∀ s ∈ Icc a₀ a₁,
      IntervalIntegrable (fun t ↦ K x y - K s t) volume b₀ b₁ := fun s hs ↦ by
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by positivity) hs.1,
      le_trans hs.2 (by rw [div_le_one hm_pos]; exact_mod_cast Nat.succ_le_of_lt ha)⟩
    refine intervalIntegrable_const.sub ((hK_inner s hs01).mono_set (by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), Set.uIcc_of_le hb_le]
      exact Set.Icc_subset_Icc (by positivity)
        (by rw [div_le_one hm_pos]; exact_mod_cast Nat.succ_le_of_lt hb)))
  have houter_int :
      IntervalIntegrable (fun s ↦ ∫ t in b₀..b₁, K s t) volume a₀ a₁ :=
    (hK_outer b hb).mono_set (by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), Set.uIcc_of_le ha_le]
      exact Set.Icc_subset_Icc (by positivity)
        (by rw [div_le_one hm_pos]; exact_mod_cast Nat.succ_le_of_lt ha))
  have hm2_inv : (((2 ^ k : ℕ) : ℝ) ^ 2) * (a₁ - a₀) * (b₁ - b₀) = 1 := by
    rw [ha_len, hb_len]
    field_simp [hm_pos.ne']
  rw [walshApprox2D_eq_dyadic_avg ha hb hK_inner hK_outer hx hy]
  have hK_const : K x y =
      (((2 ^ k : ℕ) : ℝ) ^ 2) * ∫ s in a₀..a₁, ∫ _ in b₀..b₁, K x y := by
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, hm2_inv, one_mul]
  conv_lhs => arg 1; arg 1; rw [hK_const]
  have hsub_eq :
      (∫ s in a₀..a₁, ∫ _ in b₀..b₁, K x y) - ∫ s in a₀..a₁, ∫ t in b₀..b₁, K s t =
      ∫ s in a₀..a₁, (∫ _ in b₀..b₁, K x y) - ∫ t in b₀..b₁, K s t :=
    (intervalIntegral.integral_sub intervalIntegrable_const houter_int).symm
  rw [← mul_sub, hsub_eq, abs_mul, abs_of_pos (sq_pos_of_pos hm_pos)]
  have hbd : ∀ s ∈ Icc a₀ a₁,
      |(∫ _ in b₀..b₁, K x y) - ∫ t in b₀..b₁, K s t| ≤
        Real.sqrt 2 * L * (((2 ^ k : ℕ) : ℝ)⁻¹) ^ 2 := fun s hs ↦ by
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by positivity) hs.1,
      le_trans hs.2 (by rw [div_le_one hm_pos]; exact_mod_cast Nat.succ_le_of_lt ha)⟩
    have hK_sb : IntervalIntegrable (fun t ↦ K s t) volume b₀ b₁ :=
      (hK_inner s hs01).mono_set (by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), Set.uIcc_of_le hb_le]
        exact Set.Icc_subset_Icc (by positivity)
          (by rw [div_le_one hm_pos]; exact_mod_cast Nat.succ_le_of_lt hb))
    rw [← intervalIntegral.integral_sub intervalIntegrable_const hK_sb]
    have hn : |∫ t in b₀..b₁, (K x y - K s t)| ≤ ∫ t in b₀..b₁, |K x y - K s t| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (f := fun t ↦ K x y - K s t) hb_le
    have hpt : ∀ t ∈ Icc b₀ b₁,
        |K x y - K s t| ≤ Real.sqrt 2 * L * ((2 ^ k : ℕ) : ℝ)⁻¹ := fun t ht ↦ by
      have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by positivity) ht.1,
        le_trans ht.2 (by rw [div_le_one hm_pos]; exact_mod_cast Nat.succ_le_of_lt hb)⟩
      have hxs : |x - s| ≤ ((2 ^ k : ℕ) : ℝ)⁻¹ := by
        rw [abs_sub_le_iff, ← ha_len]; constructor <;> linarith [hx.1, hx.2, hs.1, hs.2]
      have hyt : |y - t| ≤ ((2 ^ k : ℕ) : ℝ)⁻¹ := by
        rw [abs_sub_le_iff, ← hb_len]; constructor <;> linarith [hy.1, hy.2, ht.1, ht.2]
      have hsq_le : (x - s) ^ 2 + (y - t) ^ 2 ≤ 2 * (((2 ^ k : ℕ) : ℝ)⁻¹) ^ 2 := by
        have h1 : (x - s) ^ 2 ≤ (((2 ^ k : ℕ) : ℝ)⁻¹) ^ 2 := by
          simpa only [sq_abs] using sq_le_sq' (by linarith [abs_le.mp hxs]) (abs_le.mp hxs).2
        have h2 : (y - t) ^ 2 ≤ (((2 ^ k : ℕ) : ℝ)⁻¹) ^ 2 := by
          simpa only [sq_abs] using sq_le_sq' (by linarith [abs_le.mp hyt]) (abs_le.mp hyt).2
        linarith
      have hrt : Real.sqrt ((x - s) ^ 2 + (y - t) ^ 2) ≤ Real.sqrt 2 * ((2 ^ k : ℕ) : ℝ)⁻¹ := by
        calc Real.sqrt ((x - s) ^ 2 + (y - t) ^ 2)
            ≤ Real.sqrt (2 * (((2 ^ k : ℕ) : ℝ)⁻¹) ^ 2) := Real.sqrt_le_sqrt hsq_le
          _ = Real.sqrt 2 * Real.sqrt ((((2 ^ k : ℕ) : ℝ)⁻¹) ^ 2) :=
              Real.sqrt_mul (by positivity) _
          _ = Real.sqrt 2 * ((2 ^ k : ℕ) : ℝ)⁻¹ := by
              rw [Real.sqrt_sq (by positivity)]
      calc |K x y - K s t|
          ≤ L * Real.sqrt ((x - s) ^ 2 + (y - t) ^ 2) := hK x hx01 y hy01 s hs01 t ht01
        _ ≤ L * (Real.sqrt 2 * ((2 ^ k : ℕ) : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hrt hL
        _ = Real.sqrt 2 * L * ((2 ^ k : ℕ) : ℝ)⁻¹ := by ring
    have hmono := intervalIntegral.integral_mono_on hb_le ((hdiff_inner s hs).abs)
      intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, hb_len] at hmono
    calc |∫ t in b₀..b₁, (K x y - K s t)| ≤ ∫ t in b₀..b₁, |K x y - K s t| := hn
      _ ≤ ((2 ^ k : ℕ) : ℝ)⁻¹ * (Real.sqrt 2 * L * ((2 ^ k : ℕ) : ℝ)⁻¹) := hmono
      _ = Real.sqrt 2 * L * (((2 ^ k : ℕ) : ℝ)⁻¹) ^ 2 := by ring
  have houter_abs :
      |∫ s in a₀..a₁, ((∫ _ in b₀..b₁, K x y) - ∫ t in b₀..b₁, K s t)| ≤
        ∫ s in a₀..a₁, |(∫ _ in b₀..b₁, K x y) - ∫ t in b₀..b₁, K s t| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm
        (f := fun s ↦ (∫ _ in b₀..b₁, K x y) - ∫ t in b₀..b₁, K s t) ha_le
  have houter_mono := intervalIntegral.integral_mono_on ha_le
    ((intervalIntegrable_const.sub houter_int).abs) intervalIntegrable_const hbd
  conv_rhs at houter_mono => rw [intervalIntegral.integral_const, smul_eq_mul, ha_len]
  calc ((2 ^ k : ℕ) : ℝ) ^ 2 *
        |∫ s in a₀..a₁, ((∫ _ in b₀..b₁, K x y) - ∫ t in b₀..b₁, K s t)|
      ≤ ((2 ^ k : ℕ) : ℝ) ^ 2 *
          ∫ s in a₀..a₁, |(∫ _ in b₀..b₁, K x y) - ∫ t in b₀..b₁, K s t| :=
        mul_le_mul_of_nonneg_left houter_abs (sq_nonneg _)
    _ ≤ ((2 ^ k : ℕ) : ℝ) ^ 2 *
          (((2 ^ k : ℕ) : ℝ)⁻¹ * (Real.sqrt 2 * L * (((2 ^ k : ℕ) : ℝ)⁻¹) ^ 2)) :=
        mul_le_mul_of_nonneg_left houter_mono (sq_nonneg _)
    _ = Real.sqrt 2 * L * ((2 ^ k : ℕ) : ℝ)⁻¹ := by
        field_simp [hm_pos.ne']

private lemma ae_prod_fst_of_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure ν] {S : Set α}
    (hμ : ∀ᵐ x ∂μ, x ∈ S) : ∀ᵐ p ∂(μ.prod ν), p.1 ∈ S := by
  rw [ae_iff, show {p : α × β | p.1 ∉ S} = Sᶜ ×ˢ Set.univ by ext ⟨a, b⟩; simp,
    Measure.prod_prod]
  have h0 : μ Sᶜ = 0 := by simpa only [Set.compl_def, ae_iff] using hμ
  rw [h0, zero_mul]

private lemma ae_prod_snd_of_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {S : Set β}
    (hν : ∀ᵐ y ∂ν, y ∈ S) : ∀ᵐ p ∂(μ.prod ν), p.2 ∈ S := by
  rw [ae_iff, show {p : α × β | p.2 ∉ S} = Set.univ ×ˢ Sᶜ by ext ⟨a, b⟩; simp,
    Measure.prod_prod]
  have h0 : ν Sᶜ = 0 := by simpa only [Set.compl_def, ae_iff] using hν
  rw [h0, mul_zero]

/-- **Theorem 5.2 almost everywhere on `[0, 1)²`**:
`|K(x, y) - K_m(x, y)| ≤ √2 L 2⁻ᵏ` for Lebesgue-almost every `(x, y) ∈ [0, 1)²`. -/
theorem theorem_5_2_ae {K : ℝ → ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |K s t - K x y| ≤ L * Real.sqrt ((s - x) ^ 2 + (t - y) ^ 2)) (k : ℕ) :
    ∀ᵐ p ∂((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Ico (0 : ℝ) 1))),
      |K p.1 p.2 - walshApprox2D (2 ^ k) K p.1 p.2| ≤ Real.sqrt 2 * L * ((2 ^ k : ℕ) : ℝ)⁻¹ := by
  have : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) := ⟨by simp⟩
  set S_k : Set ℝ :=
    ⋃ a ∈ Finset.range (2 ^ k),
      Ioo ((a : ℝ) / ((2 ^ k : ℕ) : ℝ)) (((a + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ))
  have hS : ∀ᵐ x ∂(volume.restrict (Ico (0 : ℝ) 1)), x ∈ S_k := by
    filter_upwards [ae_not_dyadic_Ico k] with x ⟨a, ha, hx⟩
    exact Set.mem_biUnion (Finset.mem_range.mpr ha) hx
  have hfst : ∀ᵐ p ∂((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Ico (0 : ℝ) 1))),
      p.1 ∈ S_k := ae_prod_fst_of_ae hS
  have hsnd : ∀ᵐ p ∂((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Ico (0 : ℝ) 1))),
      p.2 ∈ S_k := ae_prod_snd_of_ae hS
  filter_upwards [hfst, hsnd] with p hp1 hp2
  obtain ⟨a, ha, hx⟩ := Set.mem_iUnion₂.mp hp1
  obtain ⟨b, hb, hy⟩ := Set.mem_iUnion₂.mp hp2
  exact theorem_5_2_pointwise_of_mem_Ioo hL hK
    (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hx hy

/-- **Theorem 5.2 in `L²([0, 1)²)`**:
`∫_{[0, 1)²} |K(x, y) - K_m(x, y)|² dx dy ≤ (√2 L 2⁻ᵏ)²`. -/
theorem theorem_5_2_l2 {K : ℝ → ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |K s t - K x y| ≤ L * Real.sqrt ((s - x) ^ 2 + (t - y) ^ 2)) (k : ℕ) :
    ∫ p : ℝ × ℝ, (K p.1 p.2 - walshApprox2D (2 ^ k) K p.1 p.2) ^ 2
        ∂((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Ico (0 : ℝ) 1))) ≤
      (Real.sqrt 2 * L * ((2 ^ k : ℕ) : ℝ)⁻¹) ^ 2 := by
  set μ : Measure (ℝ × ℝ) :=
    (volume.restrict (Set.Ico (0 : ℝ) 1)).prod (volume.restrict (Set.Ico (0 : ℝ) 1))
  have hm_k : ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2)
      (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) := by
    rw [Metric.continuousOn_iff]
    intro p hp ε hε
    set M : ℝ := Real.sqrt 2 * max L 1
    have hM : 0 < M := mul_pos (Real.sqrt_pos.mpr two_pos)
      (lt_of_lt_of_le zero_lt_one (le_max_right L 1))
    refine ⟨ε / M, div_pos hε hM, fun q hq hdist ↦ ?_⟩
    have hp1 : p.1 ∈ Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self hp.1
    have hp2 : p.2 ∈ Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self hp.2
    have hq1 : q.1 ∈ Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self hq.1
    have hq2 : q.2 ∈ Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self hq.2
    have h1 : |q.1 - p.1| < ε / M := lt_of_le_of_lt (le_max_left _ _) hdist
    have h2 : |q.2 - p.2| < ε / M := lt_of_le_of_lt (le_max_right _ _) hdist
    have hrt : Real.sqrt ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) < Real.sqrt 2 * (ε / M) := by
      have hsq : (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 < 2 * (ε / M) ^ 2 := by
        have ha : (q.1 - p.1) ^ 2 < (ε / M) ^ 2 := by
          simpa only [sq_abs] using sq_lt_sq' (by linarith [abs_lt.mp h1]) (abs_lt.mp h1).2
        have hb : (q.2 - p.2) ^ 2 < (ε / M) ^ 2 := by
          simpa only [sq_abs] using sq_lt_sq' (by linarith [abs_lt.mp h2]) (abs_lt.mp h2).2
        linarith
      calc Real.sqrt ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2)
          < Real.sqrt (2 * (ε / M) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq
        _ = Real.sqrt 2 * (ε / M) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (div_pos hε hM).le]
    rw [Real.dist_eq]
    calc |K q.1 q.2 - K p.1 p.2|
        ≤ L * Real.sqrt ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) := hK q.1 hq1 q.2 hq2 p.1 hp1 p.2 hp2
      _ ≤ max L 1 * Real.sqrt ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_left L 1) (Real.sqrt_nonneg _)
      _ < max L 1 * (Real.sqrt 2 * (ε / M)) :=
          mul_lt_mul_of_pos_left hrt (lt_of_lt_of_le zero_lt_one (le_max_right L 1))
      _ = ε := by dsimp [M]; field_simp [hM.ne']
  have hm_w : Measurable (fun p : ℝ × ℝ ↦ walshApprox2D (2 ^ k) K p.1 p.2) := by
    have hfun : (fun p : ℝ × ℝ ↦ walshApprox2D (2 ^ k) K p.1 p.2) =
        fun p ↦ ∑ i ∈ Finset.range (2 ^ k), ∑ j ∈ Finset.range (2 ^ k),
          walshCoeff2D K i j * walsh i p.1 * walsh j p.2 := funext fun p ↦ walshApprox2D_def _ _ _ _
    rw [hfun]
    exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      ((measurable_const.mul ((measurable_walsh i).comp measurable_fst)).mul
        ((measurable_walsh j).comp measurable_snd))
  have haes_k : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2) μ := by
    have h_meas_set : MeasurableSet (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) :=
      measurableSet_Ico.prod measurableSet_Ico
    have h_restr : μ = volume.restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) := by
      change (volume.restrict (Set.Ico (0 : ℝ) 1)).prod (volume.restrict (Set.Ico (0 : ℝ) 1)) =
        (volume : Measure (ℝ × ℝ)).restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1)
      rw [Measure.volume_eq_prod]
      exact Measure.prod_restrict (Set.Ico (0 : ℝ) 1) (Set.Ico (0 : ℝ) 1)
    rw [h_restr]
    exact hm_k.aestronglyMeasurable h_meas_set
  have haes : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ (K p.1 p.2 - walshApprox2D (2 ^ k) K p.1 p.2) ^ 2) μ :=
    (haes_k.sub hm_w.aestronglyMeasurable).pow 2
  have : IsFiniteMeasure μ := by
    constructor
    rw [← Set.univ_prod_univ]
    change ((volume.restrict (Set.Ico (0 : ℝ) 1)).prod
      (volume.restrict (Set.Ico (0 : ℝ) 1))) (Set.univ ×ˢ Set.univ) < ⊤
    rw [Measure.prod_prod]
    simp
  have hconst_int : Integrable (fun _ : ℝ × ℝ ↦ (Real.sqrt 2 * L * ((2 ^ k : ℕ) : ℝ)⁻¹) ^ 2) μ :=
    integrable_const _
  have hle_ae : ∀ᵐ p ∂μ,
      (K p.1 p.2 - walshApprox2D (2 ^ k) K p.1 p.2) ^ 2 ≤
        (Real.sqrt 2 * L * ((2 ^ k : ℕ) : ℝ)⁻¹) ^ 2 := by
    filter_upwards [theorem_5_2_ae hL hK k] with p hp
    simpa only [sq_abs] using sq_le_sq' (by linarith [abs_le.mp hp]) (abs_le.mp hp).2
  have hlhs_int : Integrable
      (fun p : ℝ × ℝ ↦ (K p.1 p.2 - walshApprox2D (2 ^ k) K p.1 p.2) ^ 2) μ :=
    hconst_int.mono' haes (by
      filter_upwards [hle_ae] with p hp
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hp)
  have hmono := integral_mono_ae hlhs_int hconst_int hle_ae
  have hμ_univ : μ.real Set.univ = 1 := by
    rw [Measure.real, ← Set.univ_prod_univ, show μ =
      (volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Ico (0 : ℝ) 1)) from rfl,
      Measure.prod_prod]
    simp
  simpa [hμ_univ] using hmono

/-- **Theorem 5.2 in `L²(P)` for stochastic kernels**:
if `K : ℝ → ℝ → Ω → ℝ` has `P`-a.s. Euclidean `L`-Lipschitz paths on `[0, 1]²` and measurable
error at non-dyadic `(x, y)`, then `‖K(x, y) - K_m(x, y)‖₂ ≤ √2 L 2⁻ᵏ`. -/
theorem theorem_5_2_stochastic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℝ → ℝ → Ω → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hK_lip : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |K s t ω - K x y ω| ≤ L * Real.sqrt ((s - x) ^ 2 + (t - y) ^ 2))
    {k a b : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k) {x y : ℝ}
    (hx : x ∈ Ioo ((a : ℝ) / ((2 ^ k : ℕ) : ℝ)) (((a + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)))
    (hy : y ∈ Ioo ((b : ℝ) / ((2 ^ k : ℕ) : ℝ)) (((b + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)))
    (hm_err : AEStronglyMeasurable (fun ω ↦ K x y ω - walshApprox2DProc (2 ^ k) K x y ω) P) :
    l2Norm P (fun ω ↦ K x y ω - walshApprox2DProc (2 ^ k) K x y ω) ≤
      Real.sqrt 2 * L * ((2 ^ k : ℕ) : ℝ)⁻¹ := by
  have hsq_ae : ∀ᵐ ω ∂P,
      (K x y ω - walshApprox2DProc (2 ^ k) K x y ω) ^ 2 ≤
        (Real.sqrt 2 * L * ((2 ^ k : ℕ) : ℝ)⁻¹) ^ 2 := by
    filter_upwards [hK_lip] with ω hω
    have hpt := theorem_5_2_pointwise_of_mem_Ioo hL hω ha hb hx hy
    rw [walshApprox2DProc_apply]
    simpa only [sq_abs] using sq_le_sq' (by linarith [abs_le.mp hpt]) (abs_le.mp hpt).2
  have hconst_int : Integrable (fun _ : Ω ↦ (Real.sqrt 2 * L * ((2 ^ k : ℕ) : ℝ)⁻¹) ^ 2) P :=
    integrable_const _
  have hlhs_int : Integrable (fun ω ↦ (K x y ω - walshApprox2DProc (2 ^ k) K x y ω) ^ 2) P :=
    hconst_int.mono' (hm_err.pow 2) (by
      filter_upwards [hsq_ae] with ω hω
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hω)
  have hint_le : ∫ ω, (K x y ω - walshApprox2DProc (2 ^ k) K x y ω) ^ 2 ∂P ≤
      (Real.sqrt 2 * L * ((2 ^ k : ℕ) : ℝ)⁻¹) ^ 2 := by
    simpa using integral_mono_ae hlhs_int hconst_int hsq_ae
  rw [l2Norm_def]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hint_le⟩

end Papers.arxiv_2305_16678

end
