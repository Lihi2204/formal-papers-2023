module

/- Source paper attribution (adapted work): Adapted from Lukas Schoug, "Scaling properties of a
   random Yule tree embedded in R^D", arXiv:2312.05182, https://arxiv.org/abs/2312.05182.
   Copyright (c) 2023 Lukas Schoug, CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Sec. 5).
   Modifications: AI-generated Lean 4 formalization adapted from preprint; no endorsement
   implied. -/

public import Papers.arxiv_2312_05182.LengthArea

/-!
# Domain Characterization and Removable-Singularity Extension for Lemma 2.3

This module complements `Papers.arxiv_2312_05182.LengthArea` with:

- `Papers.arxiv_2312_05182.mgf_yuleTotalLength_eq_inv_one_sub`: the exact MGF value
  $(1 - \lambda t)^{-1}$ at the removable singularity $x = \lambda$ when $\lambda t < 1$;
- `Papers.arxiv_2312_05182.integrable_exp_mul_yuleTotalLength_iff`: the exact necessary and
  sufficient condition `0 < (x - lam) * (x * Real.exp ((lam - x) * t) - lam) ∨`
  `(x = lam ∧ lam * t < 1)` for $\mathbb{E}[e^{x \mathcal{L}_\lambda(t)}] < \infty$ in
  Lemma 2.3 (`arXiv:2312.05182`, `random_tree_mprf_revised.tex`, lines 211–220).
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2312_05182

private lemma exists_gt_mgfDomain_of_mul_lt_one' {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t)
    (hlt : lam * t < 1) :
    ∃ x₁ > lam, 0 < (x₁ - lam) * (x₁ * Real.exp ((lam - x₁) * t) - lam) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact ⟨lam + 1, by linarith, by norm_num⟩
  · let δ := (1 - lam * t) / (2 * t)
    have hδ : 0 < δ := div_pos (sub_pos.mpr hlt) (by positivity)
    refine ⟨lam + δ, by linarith, mul_pos (by linarith) ?_⟩
    have hexp : 1 - δ * t ≤ Real.exp ((lam - (lam + δ)) * t) := by
      rw [show (lam - (lam + δ)) * t = -(δ * t) by ring]
      linarith [Real.add_one_le_exp (-(δ * t))]
    have hdt : δ * t = (1 - lam * t) / 2 := by dsimp [δ]; field_simp [ht_pos.ne']
    nlinarith

private lemma mgfDomain_of_lt_of_mul_le_one {lam t y : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t)
    (hlt : lam * t ≤ 1) (hy : y < lam) :
    0 < (y - lam) * (y * Real.exp ((lam - y) * t) - lam) := by
  refine mul_pos_of_neg_of_neg (sub_neg.mpr hy) (sub_neg.mpr ?_)
  by_cases hy0 : y ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hy0 (Real.exp_nonneg _)).trans_lt hlam
  · push Not at hy0
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simpa using hy
    · have hu_pos : 0 < (lam - y) * t := mul_pos (sub_pos.mpr hy) ht_pos
      have hu_lt : (lam - y) * t < 1 := by nlinarith
      have hexp_inv : 1 - (lam - y) * t < (Real.exp ((lam - y) * t))⁻¹ := by
        rw [← Real.exp_neg]; linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hu_pos.ne')]
      have hexp_lt : Real.exp ((lam - y) * t) < (1 - (lam - y) * t)⁻¹ := by
        rw [← one_div, lt_div_iff₀ (by linarith)]
        rw [← one_div, lt_div_iff₀ (Real.exp_pos _)] at hexp_inv
        linarith
      have hmul : y * Real.exp ((lam - y) * t) < y / (1 - (lam - y) * t) := by
        rw [div_eq_mul_inv]; exact mul_lt_mul_of_pos_left hexp_lt hy0
      have hle_lam : y / (1 - (lam - y) * t) ≤ lam := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [mul_pos (sub_pos.mpr hy) ht_pos]
      exact hmul.trans_le hle_lam

private noncomputable def mgfFormula' (lam x t : ℝ) : ℝ :=
  (x - lam) / (x * Real.exp ((lam - x) * t) - lam)

private lemma mgfFormula'_pos {lam t x : ℝ}
    (hdom : 0 < (x - lam) * (x * Real.exp ((lam - x) * t) - lam)) :
    0 < mgfFormula' lam x t := by
  rcases mul_pos_iff.mp hdom with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact div_pos h1 h2
  · exact div_pos_of_neg_of_neg h1 h2

/-- **Lemma 2.3 (MGF at `x = lam` when `lam * t < 1`)**: continuous extension of the MGF
formula at the removable singularity `x = lam`. -/
theorem mgf_yuleTotalLength_eq_inv_one_sub (D : ℕ) [NeZero D] {lam t : ℝ}
    (hlam : 0 < lam) (ht : 0 ≤ t) (hlt : lam * t < 1) :
    ∫ ω, Real.exp (lam * yuleTotalLength D t ω) ∂(yuleMeasure D lam) = (1 - lam * t)⁻¹ := by
  let P := yuleMeasure D lam
  obtain ⟨x₁, hx₁, hdom₁⟩ := exists_gt_mgfDomain_of_mul_lt_one' hlam ht hlt
  let seq : ℕ → ℝ := fun n ↦ lam - (lam / 2) / ((n : ℝ) + 1)
  have hseq_lt : ∀ n, seq n < lam := fun n ↦ by
    dsimp [seq]; linarith [div_pos (half_pos hlam) (by positivity : (0 : ℝ) < n + 1)]
  have hseq_tend : Tendsto seq atTop (𝓝 lam) := by
    have h0 : Tendsto (fun n : ℕ ↦ (lam / 2) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [seq] using tendsto_const_nhds.sub h0
  have h_dom_conv : Tendsto (fun n : ℕ ↦ ∫ ω, Real.exp (seq n * yuleTotalLength D t ω) ∂P) atTop
      (𝓝 (∫ ω, Real.exp (lam * yuleTotalLength D t ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ Real.exp (x₁ * yuleTotalLength D t ω))
      (fun n ↦ (Real.measurable_exp.comp
        (measurable_const.mul (measurable_yuleTotalLength D t))).aestronglyMeasurable)
      (integrable_exp_mul_yuleTotalLength D hlam ht (Or.inl hdom₁))
      (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
    · rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ((hseq_lt n).le.trans hx₁.le)
        (yuleTotalLength_nonneg D t ω))
    · exact (Real.continuous_exp.tendsto _).comp (hseq_tend.mul_const _)
  have h_eval : (fun n : ℕ ↦ ∫ ω, Real.exp (seq n * yuleTotalLength D t ω) ∂P) =
      fun n : ℕ ↦ mgfFormula' lam (seq n) t := funext fun n ↦
    mgf_yuleTotalLength D hlam ht (mgfDomain_of_lt_of_mul_le_one hlam ht hlt.le (hseq_lt n))
  have h_deriv : HasDerivAt (fun y : ℝ ↦ y * Real.exp ((lam - y) * t) - lam)
      (1 - lam * t) lam := by
    have hd := (hasDerivAt_id lam).mul
      (((hasDerivAt_const lam lam).fun_sub (hasDerivAt_id lam)).mul_const t).exp
    refine (hd.sub_const lam).congr_deriv ?_
    simp; ring
  have h_lim_f : Tendsto (fun y : ℝ ↦ mgfFormula' lam y t) (𝓝[≠] lam) (𝓝 (1 - lam * t)⁻¹) := by
    have h_slope : Tendsto (fun y : ℝ ↦ (y * Real.exp ((lam - y) * t) - lam) / (y - lam))
        (𝓝[≠] lam) (𝓝 (1 - lam * t)) :=
      h_deriv.tendsto_slope.congr fun y ↦ by
        simp [slope_def_module, smul_eq_mul, div_eq_inv_mul, sub_self, zero_mul, Real.exp_zero]
    exact (h_slope.inv₀ (sub_ne_zero.mpr hlt.ne')).congr fun y ↦ by simp [mgfFormula', inv_div]
  have h_lim_seq : Tendsto (fun n : ℕ ↦ mgfFormula' lam (seq n) t) atTop (𝓝 (1 - lam * t)⁻¹) :=
    h_lim_f.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hseq_tend, Eventually.of_forall fun n ↦ (hseq_lt n).ne⟩)
  rw [h_eval] at h_dom_conv
  exact tendsto_nhds_unique h_dom_conv h_lim_seq

private lemma exists_lt_mgfFormula_of_Icc {lam t a b M : ℝ}
    (hab : a < b) (hfa : 0 < (a - lam) * (a * Real.exp ((lam - a) * t) - lam))
    (hfb : (b - lam) * (b * Real.exp ((lam - b) * t) - lam) ≤ 0)
    (hne : ∀ z ∈ Icc a b, z ≠ lam) :
    ∃ y ≤ b, 0 < (y - lam) * (y * Real.exp ((lam - y) * t) - lam) ∧ M < mgfFormula' lam y t := by
  let g : ℝ → ℝ := fun z ↦ z * Real.exp ((lam - z) * t) - lam
  let f : ℝ → ℝ := fun z ↦ (z - lam) * g z
  have hg_cont : Continuous g := by fun_prop
  have hf_cont : Continuous f := (continuous_id.sub continuous_const).mul hg_cont
  let S : Set ℝ := {z ∈ Icc a b | f z ≤ 0}
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le hf_cont continuous_const)
  have hS_ne : S.Nonempty := ⟨b, ⟨hab.le, le_rfl⟩, hfb⟩
  have hS_bdd : BddBelow S := ⟨a, fun _ hw ↦ hw.1.1⟩
  let y₀ : ℝ := sInf S
  have hy₀_mem : y₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hy₀_gt : a < y₀ := lt_of_le_of_ne hy₀_mem.1.1 (fun h ↦ by linarith [h ▸ hy₀_mem.2, hfa])
  have hf_pos : ∀ z ∈ Ico a y₀, 0 < f z := fun z hz ↦ by
    by_contra hle; push Not at hle
    exact absurd (csInf_le hS_bdd ⟨⟨hz.1, hz.2.le.trans hy₀_mem.1.2⟩, hle⟩) (not_le.mpr hz.2)
  have hy₀_nonneg : 0 ≤ f y₀ := by
    let zn : ℕ → ℝ := fun n ↦ max a (y₀ - (y₀ - a) / ((n : ℝ) + 2))
    have hzn_mem : ∀ n, zn n ∈ Ico a y₀ := fun n ↦ by
      have hpos : 0 < (y₀ - a) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hy₀_gt) (by positivity)
      have hlt : (y₀ - a) / ((n : ℝ) + 2) < y₀ - a :=
        div_lt_self (sub_pos.mpr hy₀_gt) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact ⟨le_max_left _ _, max_lt hy₀_gt (by linarith)⟩
    have hzn_tend : Tendsto zn atTop (𝓝 y₀) := by
      have h0 : Tendsto (fun n : ℕ ↦ (y₀ - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have ht1 : Tendsto (fun n : ℕ ↦ y₀ - (y₀ - a) / ((n : ℝ) + 2)) atTop (𝓝 y₀) := by
        simpa using tendsto_const_nhds.sub h0
      have hmax := (tendsto_const_nhds (x := a)).max ht1
      rwa [max_eq_right hy₀_gt.le] at hmax
    exact ge_of_tendsto (hf_cont.continuousAt.tendsto.comp hzn_tend)
      (Eventually.of_forall fun n ↦ (hf_pos _ (hzn_mem n)).le)
  have hgy₀ : g y₀ = 0 := by
    have hfy₀ : (y₀ - lam) * g y₀ = 0 := le_antisymm hy₀_mem.2 hy₀_nonneg
    exact (mul_eq_zero.mp hfy₀).resolve_left (sub_ne_zero.mpr (hne y₀ hy₀_mem.1))
  let K : ℝ := max M 0 + 1
  have hK : 0 < K := by positivity
  have hne_lam : 0 < |y₀ - lam| := abs_pos.mpr (sub_ne_zero.mpr (hne y₀ hy₀_mem.1))
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.continuousAt_iff.mp
    (continuousAt_id.sub continuousAt_const : ContinuousAt (fun z : ℝ ↦ z - lam) y₀)
    (|y₀ - lam| / 2) (half_pos hne_lam)
  obtain ⟨δ₂, hδ₂, hsub₂⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt
    (|y₀ - lam| / (2 * K)) (by positivity)
  let δ := min ((y₀ - a) / 2) (min (δ₁ / 2) (δ₂ / 2))
  have hδ : 0 < δ :=
    lt_min (half_pos (sub_pos.mpr hy₀_gt)) (lt_min (half_pos hδ₁) (half_pos hδ₂))
  let y := y₀ - δ
  have hy_mem : y ∈ Ico a y₀ :=
    ⟨by dsimp [y, δ]; linarith [min_le_left ((y₀ - a) / 2) (min (δ₁ / 2) (δ₂ / 2))],
     sub_lt_self y₀ hδ⟩
  have hdist : dist y y₀ < min δ₁ δ₂ := by
    rw [Real.dist_eq, abs_of_neg (by linarith [hy_mem.2])]
    exact lt_min
      (by dsimp [y, δ]; linarith [min_le_right ((y₀ - a) / 2) (min (δ₁ / 2) (δ₂ / 2)),
        min_le_left (δ₁ / 2) (δ₂ / 2)])
      (by dsimp [y, δ]; linarith [min_le_right ((y₀ - a) / 2) (min (δ₁ / 2) (δ₂ / 2)),
        min_le_right (δ₁ / 2) (δ₂ / 2)])
  have hnum : |y₀ - lam| / 2 < |y - lam| := by
    have h1 := hsub₁ (hdist.trans_le (min_le_left _ _))
    rw [Real.dist_eq, abs_sub_comm] at h1
    change |(y₀ - lam) - (y - lam)| < |y₀ - lam| / 2 at h1
    linarith [abs_sub_abs_le_abs_sub (y₀ - lam) (y - lam)]
  have hden : |g y| < |y₀ - lam| / (2 * K) := by
    have h2 := hsub₂ (hdist.trans_le (min_le_right _ _))
    simpa [Real.dist_eq, hgy₀] using h2
  have hfy_pos : 0 < f y := hf_pos y hy_mem
  have hm_pos : 0 < mgfFormula' lam y t := mgfFormula'_pos hfy_pos
  have hmgf_eq : mgfFormula' lam y t = |y - lam| / |g y| := by
    rw [← abs_div]; exact (abs_of_pos hm_pos).symm
  have hgy_pos : 0 < |g y| := abs_pos.mpr (right_ne_zero_of_mul hfy_pos.ne')
  have hgt_K : K < mgfFormula' lam y t := by
    rw [hmgf_eq, lt_div_iff₀ hgy_pos]
    calc K * |g y| < K * (|y₀ - lam| / (2 * K)) := mul_lt_mul_of_pos_left hden hK
      _ = |y₀ - lam| / 2 := by field_simp [hK.ne']
      _ < |y - lam| := hnum
  exact ⟨y, hy_mem.2.le.trans hy₀_mem.1.2, hfy_pos,
    hgt_K.trans_le' (by dsimp [K]; linarith [le_max_left M 0])⟩

/-- **Lemma 2.3 (exact exponential-moment integrability characterization)**:
for `D ≥ 1`, `0 < lam`, `0 ≤ t`, and `x : ℝ`, `ω ↦ Real.exp (x * yuleTotalLength D t ω)` is
integrable under `yuleMeasure D lam` if and only if
`0 < (x - lam) * (x * Real.exp ((lam - x) * t) - lam) ∨ (x = lam ∧ lam * t < 1)`. -/
theorem integrable_exp_mul_yuleTotalLength_iff (D : ℕ) [NeZero D] {lam t x : ℝ}
    (hlam : 0 < lam) (ht : 0 ≤ t) :
    Integrable (fun ω ↦ Real.exp (x * yuleTotalLength D t ω)) (yuleMeasure D lam) ↔
      0 < (x - lam) * (x * Real.exp ((lam - x) * t) - lam) ∨ (x = lam ∧ lam * t < 1) := by
  refine ⟨fun hint ↦ ?_, integrable_exp_mul_yuleTotalLength D hlam ht⟩
  by_contra hnot
  have ht_pos : 0 < t := lt_of_le_of_ne ht fun h ↦ by
    subst h; by_cases hx : x = lam
    · exact hnot (Or.inr ⟨hx, by simp⟩)
    · exact hnot (Or.inl (by simp [sub_ne_zero.mpr hx]))
  let M : ℝ := ∫ ω, Real.exp (x * yuleTotalLength D t ω) ∂(yuleMeasure D lam)
  have hcontra : ∀ {y : ℝ}, y ≤ x →
      0 < (y - lam) * (y * Real.exp ((lam - y) * t) - lam) → M < mgfFormula' lam y t → False :=
    fun hy_le hy_dom hy_gt ↦ by
      have hle := integral_mono (integrable_exp_mul_yuleTotalLength D hlam ht (Or.inl hy_dom)) hint
        fun ω ↦ Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right hy_le (yuleTotalLength_nonneg D t ω))
      rw [mgf_yuleTotalLength D hlam ht hy_dom] at hle
      exact absurd hle (not_le.mpr hy_gt)
  rcases lt_trichotomy (lam * t) 1 with hlt | heq | hgt
  · have hx_gt : lam < x := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hlt_x
      · exact hnot (Or.inr ⟨rfl, hlt⟩)
      · exact hnot (Or.inl (mgfDomain_of_lt_of_mul_le_one hlam ht hlt.le hlt_x))
    let η := min ((x - lam) / 2) ((1 - lam * t) / (2 * t))
    have hη : 0 < η :=
      lt_min (half_pos (sub_pos.mpr hx_gt)) (div_pos (sub_pos.mpr hlt) (by positivity))
    let a := lam + η
    have ha_lt : a < x := by
      dsimp [a, η]; linarith [min_le_left ((x - lam) / 2) ((1 - lam * t) / (2 * t))]
    have ha_dom : 0 < (a - lam) * (a * Real.exp ((lam - a) * t) - lam) := by
      have hexp : 1 - η * t ≤ Real.exp ((lam - a) * t) := by
        rw [show (lam - a) * t = -(η * t) by dsimp [a]; ring]
        linarith [Real.add_one_le_exp (-(η * t))]
      have hηt : η * t ≤ (1 - lam * t) / 2 := by
        calc η * t ≤ ((1 - lam * t) / (2 * t)) * t :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) ht_pos.le
          _ = (1 - lam * t) / 2 := by field_simp [ht_pos.ne']
      refine mul_pos (by linarith) ?_
      have : (lam + η) * (1 - η * t) - lam = η * (1 - lam * t - η * t) := by ring
      nlinarith
    have hx_le : (x - lam) * (x * Real.exp ((lam - x) * t) - lam) ≤ 0 :=
      not_lt.mp fun h ↦ hnot (Or.inl h)
    obtain ⟨y, hy_le, hy_dom, hy_gt⟩ := exists_lt_mgfFormula_of_Icc ha_lt ha_dom hx_le
      fun z hz ↦ ne_of_gt (lt_of_lt_of_le (by linarith) hz.1)
    exact hcontra hy_le hy_dom hy_gt
  · have hx_ge : lam ≤ x := by
      by_contra hlt_x; push Not at hlt_x
      exact hnot (Or.inl (mgfDomain_of_lt_of_mul_le_one hlam ht heq.le hlt_x))
    let δ := min (lam / 2) (lam / (max M 0 + 1))
    have hδ : 0 < δ := lt_min (half_pos hlam) (div_pos hlam (by positivity))
    have hy_lt : lam - δ < lam := by linarith
    have hy_dom := mgfDomain_of_lt_of_mul_le_one hlam ht heq.le hy_lt
    have hexp : 1 + δ * t ≤ Real.exp ((lam - (lam - δ)) * t) := by
      simpa [sub_sub_cancel, add_comm] using Real.add_one_le_exp (δ * t)
    have hdt : δ * t = δ / lam := by
      calc δ * t = δ * (lam * t) / lam := by field_simp [hlam.ne']
        _ = δ / lam := by rw [heq, mul_one]
    have hden_neg : (lam - δ) * Real.exp ((lam - (lam - δ)) * t) - lam < 0 :=
      (mul_pos_iff.mp hy_dom).elim (fun ⟨h1, _⟩ ↦ by linarith) And.right
    have hD_pos : 0 < lam - (lam - δ) * Real.exp ((lam - (lam - δ)) * t) := by linarith
    have hD_le : lam - (lam - δ) * Real.exp ((lam - (lam - δ)) * t) ≤ δ ^ 2 / lam := by
      have h1 : (lam - δ) * (1 + δ * t) ≤ (lam - δ) * Real.exp ((lam - (lam - δ)) * t) :=
        mul_le_mul_of_nonneg_left hexp
          (by dsimp [δ]; linarith [min_le_left (lam / 2) (lam / (max M 0 + 1))])
      have h2 : lam - (lam - δ) * (1 + δ / lam) = δ ^ 2 / lam := by field_simp [hlam.ne']; ring
      rw [hdt] at h1; linarith [h1, h2]
    have hmgf_gt : M < mgfFormula' lam (lam - δ) t := by
      have h_eq : mgfFormula' lam (lam - δ) t =
          δ / (lam - (lam - δ) * Real.exp ((lam - (lam - δ)) * t)) := by
        dsimp only [mgfFormula']; rw [show lam - δ - lam = -δ by ring, neg_div, ← div_neg]
        congr 1; ring
      have h_ge_lam_div : lam / δ ≤ δ / (lam - (lam - δ) * Real.exp ((lam - (lam - δ)) * t)) := by
        rw [div_le_div_iff₀ hδ hD_pos]
        calc lam * (lam - (lam - δ) * Real.exp ((lam - (lam - δ)) * t))
            ≤ lam * (δ ^ 2 / lam) := mul_le_mul_of_nonneg_left hD_le hlam.le
          _ = δ * δ := by field_simp [hlam.ne']
      have h_ge_K : max M 0 + 1 ≤ lam / δ := by
        rw [le_div_iff₀ hδ]
        have hδ_le : δ ≤ lam / (max M 0 + 1) := min_le_right _ _
        calc (max M 0 + 1) * δ ≤ (max M 0 + 1) * (lam / (max M 0 + 1)) := by gcongr
          _ = lam := by field_simp
      linarith [le_max_left M 0]
    exact hcontra (hy_lt.le.trans hx_ge) hy_dom hmgf_gt
  · have hx_pos : 0 < x := by
      by_contra hx0; push Not at hx0
      exact hnot (Or.inl (mul_pos_of_neg_of_neg (by linarith)
        (by linarith [mul_nonpos_of_nonpos_of_nonneg hx0 (Real.exp_nonneg ((lam - x) * t))])))
    let b := min x (1 / t)
    have hb_pos : 0 < b := lt_min hx_pos (one_div_pos.mpr ht_pos)
    have hb_lt : b < lam := (min_le_right x (1 / t)).trans_lt (by rw [div_lt_iff₀ ht_pos]; linarith)
    have hfa : 0 < ((0 : ℝ) - lam) * ((0 : ℝ) * Real.exp ((lam - 0) * t) - lam) := by
      simpa using mul_self_pos.mpr hlam.ne'
    have hfb : (b - lam) * (b * Real.exp ((lam - b) * t) - lam) ≤ 0 := by
      dsimp only [b]
      by_cases hbx : x ≤ 1 / t
      · rw [min_eq_left hbx]; exact not_lt.mp fun h ↦ hnot (Or.inl h)
      · rw [min_eq_right (not_le.mp hbx).le]
        have hlt1 : lam * t < Real.exp (lam * t - 1) := by
          linarith [Real.add_one_lt_exp (sub_ne_zero.mpr hgt.ne')]
        have hden : lam < (1 / t) * Real.exp ((lam - 1 / t) * t) := by
          rw [one_div, mul_comm, ← div_eq_mul_inv, lt_div_iff₀ ht_pos, sub_mul,
            inv_mul_cancel₀ ht_pos.ne']
          exact hlt1
        exact (mul_neg_of_neg_of_pos (sub_neg.mpr (by rw [div_lt_iff₀ ht_pos]; linarith))
          (sub_pos.mpr hden)).le
    obtain ⟨y, hy_le, hy_dom, hy_gt⟩ := exists_lt_mgfFormula_of_Icc hb_pos hfa hfb
      fun z hz ↦ (hz.2.trans_lt hb_lt).ne
    exact hcontra (hy_le.trans (min_le_left _ _)) hy_dom hy_gt

end Papers.arxiv_2312_05182
