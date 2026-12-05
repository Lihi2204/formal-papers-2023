module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Chen, Yeshwanth Cherapanamjeri,
   "Statistical Barriers to Affine-equivariant Estimation", arXiv:2310.10758,
   https://arxiv.org/abs/2310.10758v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Bousquet

import PaperLib.Probability.LogSobolev.Entropy

/-!
# Bousquet Empirical-Process Concentration Auxiliary Results

Formalizes Bousquet's empirical-process MGF, Bennett-rate, and Bernstein-rate concentration
inequalities (`thm:bousequet_thm`) from Appendix Section `sec:aux` of Zihao Chen and Yeshwanth
Cherapanamjeri, *Statistical Barriers to Affine-equivariant Estimation* (`arXiv:2310.10758v1`).

- `bousquet_mgf_and_tail_le`, `bousquet_tail_le_of_iid`: Bousquet's empirical process MGF bound,
  Bennett-rate tail inequality, and Bernstein-rate tail inequality (`thm:bousequet_thm`) under
  both non-identical and i.i.d. independent `L²` components satisfying the one-sided bound
  `f j x ≤ 1` with finite wimpy variance.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

open MeasureTheory Real Set Filter ProbabilityTheory
open scoped Topology BigOperators

namespace Papers.arxiv_2310_10758

public section

/-! ### Bousquet's MGF, Bennett-rate, and Bernstein-rate inequalities (`thm:bousequet_thm`) -/

private lemma measurable_finset_sup' {S ι : Type*} [MeasurableSpace S]
    (J : Finset ι) (hJ : J.Nonempty) {h : ι → S → ℝ} (hh : ∀ j ∈ J, Measurable (h j)) :
    Measurable (fun x ↦ J.sup' hJ (fun j ↦ h j x)) := by
  convert Finset.measurable_sup' (s := J) hJ (f := h) hh using 1; ext x; simp [Finset.sup'_apply]

private lemma measurable_piecewise_finset {S ι : Type*} [MeasurableSpace S]
    (J : Finset ι) {k : S → ι} (hk_mem : ∀ x, k x ∈ J)
    (hk_meas : ∀ j ∈ J, MeasurableSet {x | k x = j})
    {g : ι → S → ℝ} (hg : ∀ j ∈ J, Measurable (g j)) :
    Measurable (fun x ↦ g (k x) x) := by
  classical
  have heq : (fun x ↦ g (k x) x) =
      fun x ↦ ∑ j ∈ J, Set.indicator {y | k y = j} (g j) x := by
    ext x; rw [Finset.sum_eq_single (k x)]
    · simp
    · intro j _ hne; simp [Set.indicator_of_notMem, Ne.symm hne]
    · intro h; exact absurd (hk_mem x) h
  rw [heq]; exact Finset.measurable_sum J (fun j hj ↦ (hg j hj).indicator (hk_meas j hj))

private lemma integrable_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {g : Ω → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ ω, |g ω| ≤ C) :
    Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hC ω)

private lemma integrable_exp_of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {g : Ω → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ ω, g ω ≤ C)
    {c : ℝ} (hc : 0 ≤ c) : Integrable (fun ω ↦ Real.exp (c * g ω)) μ :=
  integrable_of_abs_le ((hg.const_mul c).exp) (C := Real.exp (c * C)) fun ω ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hC ω) hc)

private lemma integral_exp_pos_of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ ω, g ω ≤ C)
    {c : ℝ} (hc : 0 ≤ c) : 0 < ∫ ω, Real.exp (c * g ω) ∂μ := by
  refine (integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) (integrable_exp_of_le hg hC hc)).mpr ?_
  have hsupp : Function.support (fun ω ↦ Real.exp (c * g ω)) = Set.univ := by
    ext ω; simp [Real.exp_ne_zero]
  rw [hsupp, measure_univ]; exact zero_lt_one

private lemma log_integral_exp_centered_le_bennettPhi_upper {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Ω → ℝ} (hD_meas : Measurable D)
    (hD_mem : MemLp D 2 μ) (hD_mean : ∫ ω, D ω ∂μ = 0) {b lam : ℝ} (hb : 0 < b)
    (hlam : 0 ≤ lam) (hD_le : ∀ ω, D ω ≤ b) :
    Real.log (∫ ω, Real.exp (lam * D ω) ∂μ) ≤
      (bennettPhi (lam * b) / b ^ 2) * ∫ ω, D ω ^ 2 ∂μ := by
  have hD_int : Integrable D μ := hD_mem.integrable one_le_two
  have hD2_int : Integrable (fun ω ↦ D ω ^ 2) μ := hD_mem.integrable_sq
  have h1_int : Integrable (fun ω ↦ 1 + lam * D ω) μ :=
    (integrable_const 1).add (hD_int.const_mul lam)
  have h1 : ∫ ω, Real.exp (lam * D ω) ∂μ ≤
      ∫ ω, ((1 + lam * D ω) + (bennettPhi (lam * b) / b ^ 2) * D ω ^ 2) ∂μ :=
    integral_mono (integrable_exp_of_le hD_meas hD_le hlam)
      (h1_int.add (hD2_int.const_mul _)) fun ω ↦
        exp_mul_le_one_add_mul_add_bennettPhi hb hlam (hD_le ω)
  rw [integral_add h1_int (hD2_int.const_mul _),
    integral_add (integrable_const 1) (hD_int.const_mul lam), integral_const,
    probReal_univ, one_smul, integral_const_mul, integral_const_mul, hD_mean, mul_zero,
    add_zero] at h1
  linarith [Real.log_le_sub_one_of_pos (integral_exp_pos_of_le (μ := μ) hD_meas hD_le hlam)]

private lemma log_integral_exp_sub_const_upper {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY_meas : Measurable Y)
    {C : ℝ} (hY_le : ∀ ω, Y ω ≤ C) {γ : ℝ} (hγ : 0 ≤ γ) (c : ℝ) :
    Real.log (∫ ω, Real.exp (γ * (Y ω - c)) ∂μ) =
      Real.log (∫ ω, Real.exp (γ * Y ω) ∂μ) - γ * c := by
  have heq : ∫ ω, Real.exp (γ * (Y ω - c)) ∂μ =
      Real.exp (-(γ * c)) * ∫ ω, Real.exp (γ * Y ω) ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by
      dsimp only; rw [← Real.exp_add]; congr 1; ring)
  rw [heq, Real.log_mul (Real.exp_ne_zero _)
    (integral_exp_pos_of_le (μ := μ) hY_meas hY_le hγ).ne', Real.log_exp]; ring

private lemma measureReal_ge_le_exp_of_log_mgf_upper {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY_meas : Measurable Y)
    {C : ℝ} (hY_le : ∀ ω, Y ω ≤ C) {lam u M : ℝ} (hlam : 0 < lam)
    (hmgf : Real.log (∫ ω, Real.exp (lam * Y ω) ∂μ) ≤ M) :
    μ.real {ω | u ≤ Y ω} ≤ Real.exp (-(lam * u - M)) := by
  have hsub : {ω | u ≤ Y ω} ⊆ {ω | Real.exp (lam * u) ≤ Real.exp (lam * Y ω)} :=
    fun ω hω ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hlam.le)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω ↦ (Real.exp_pos _).le)
    (integrable_exp_of_le (μ := μ) hY_meas hY_le hlam.le) (Real.exp (lam * u))
  have hle : Real.exp (lam * u) * μ.real {ω | u ≤ Y ω} ≤ ∫ ω, Real.exp (lam * Y ω) ∂μ :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans hmarkov
  have hexp_le : ∫ ω, Real.exp (lam * Y ω) ∂μ ≤ Real.exp M :=
    (Real.log_le_iff_le_exp (integral_exp_pos_of_le (μ := μ) hY_meas hY_le hlam.le)).mp hmgf
  calc μ.real {ω | u ≤ Y ω}
      ≤ Real.exp (-(lam * u)) * ∫ ω, Real.exp (lam * Y ω) ∂μ := by
          rw [Real.exp_neg]; exact (le_inv_mul_iff₀ (Real.exp_pos _)).mpr hle
    _ ≤ Real.exp (-(lam * u)) * Real.exp M :=
          mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le
    _ = Real.exp (-(lam * u - M)) := by rw [← Real.exp_add]; congr 1; ring

private lemma memLp_finset_sup'_affine {S ι : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsFiniteMeasure μ] (J : Finset ι) (hJ : J.Nonempty)
    {c : ι → ℝ} {β : ℝ} {g : ι → S → ℝ}
    (hg : ∀ j ∈ J, Measurable (g j)) (hmem : ∀ j ∈ J, MemLp (g j) 2 μ) :
    MemLp (fun x ↦ J.sup' hJ (fun j ↦ c j + β * g j x)) 2 μ := by
  have hdom : MemLp (fun x ↦ ∑ j ∈ J, (|c j| + |β| * |g j x|)) 2 μ := by
    refine memLp_finsetSum J fun j hj ↦ ?_
    have hc : MemLp (fun _ : S ↦ |c j|) 2 μ := memLp_const |c j|
    have hg_abs : MemLp (fun x ↦ |β| * |g j x|) 2 μ :=
      show MemLp (|β| • |g j|) 2 μ from (hmem j hj).abs.const_smul |β|
    exact hc.add hg_abs
  refine hdom.mono' (measurable_finset_sup' J hJ fun j hj ↦
    measurable_const.add (measurable_const.mul (hg j hj))).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  obtain ⟨j₀, hj₀, heq⟩ := Finset.exists_mem_eq_sup' hJ (fun j ↦ c j + β * g j x)
  rw [Real.norm_eq_abs, heq]
  have h1 : |c j₀ + β * g j₀ x| ≤ |c j₀| + |β| * |g j₀ x| := by
    have := abs_add_le (c j₀) (β * g j₀ x); rwa [abs_mul] at this
  exact h1.trans (Finset.single_le_sum (f := fun j ↦ |c j| + |β| * |g j x|)
    (fun j _ ↦ by positivity) hj₀)

private lemma integrable_finset_sup'_affine {S ι : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsFiniteMeasure μ] (J : Finset ι) (hJ : J.Nonempty)
    {c : ι → ℝ} {β : ℝ} {g : ι → S → ℝ}
    (hg : ∀ j ∈ J, Measurable (g j)) (hint : ∀ j ∈ J, Integrable (g j) μ) :
    Integrable (fun x ↦ J.sup' hJ (fun j ↦ c j + β * g j x)) μ := by
  have hdom : Integrable (fun x ↦ ∑ j ∈ J, (|c j| + |β| * |g j x|)) μ :=
    integrable_finsetSum J fun j hj ↦
      (integrable_const |c j|).add ((hint j hj).abs.const_mul |β|)
  refine hdom.mono' (measurable_finset_sup' J hJ fun j hj ↦
    measurable_const.add (measurable_const.mul (hg j hj))).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  obtain ⟨j₀, hj₀, heq⟩ := Finset.exists_mem_eq_sup' hJ (fun j ↦ c j + β * g j x)
  rw [Real.norm_eq_abs, heq]
  have h1 : |c j₀ + β * g j₀ x| ≤ |c j₀| + |β| * |g j₀ x| := by
    have := abs_add_le (c j₀) (β * g j₀ x); rwa [abs_mul] at this
  exact h1.trans (Finset.single_le_sum (f := fun j ↦ |c j| + |β| * |g j x|)
    (fun j _ ↦ by positivity) hj₀)

private lemma abs_mul_log_le_of_nonneg_le {u C : ℝ} (hu : 0 ≤ u) (huC : u ≤ C) :
    |u * Real.log u| ≤ max 1 (C * |Real.log C|) := by
  by_cases hu0 : u = 0
  · subst hu0; simp
  · have hpos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    by_cases hu1 : u ≤ 1
    · rw [abs_mul, abs_of_nonneg hu, abs_of_nonpos (Real.log_nonpos hu hu1)]
      have h1 : -Real.log u ≤ u⁻¹ := by
        have := Real.add_one_le_exp (-(Real.log u))
        rw [Real.exp_neg, Real.exp_log hpos] at this; linarith
      exact (mul_le_mul_of_nonneg_left h1 hu |>.trans_eq (mul_inv_cancel₀ hpos.ne')).trans
        (le_max_left _ _)
    · push Not at hu1
      have h1C : 1 ≤ C := le_trans hu1.le huC
      rw [abs_mul, abs_of_nonneg hu, abs_of_nonneg (Real.log_nonneg hu1.le)]
      exact (mul_le_mul huC (Real.log_le_log hpos huC) (Real.log_nonneg hu1.le)
        (by linarith) |>.trans_eq (by rw [abs_of_nonneg (Real.log_nonneg h1C)])).trans
        (le_max_right _ _)

private lemma one_step_upper_mgf {S ι : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsProbabilityMeasure μ] (J : Finset ι) (hJ : J.Nonempty)
    {s : ι → ℝ} {f : ι → S → ℝ} (hf : ∀ j ∈ J, Measurable (f j))
    (hmem : ∀ j ∈ J, MemLp (f j) 2 μ)
    (hupper : ∀ j ∈ J, ∀ x, f j x ≤ 1) (hmean : ∀ j ∈ J, ∫ x, f j x ∂μ = 0)
    {lam : ℝ} (hlam : 0 < lam) :
    let v : ι → ℝ := fun j ↦ ∫ x, (f j x) ^ 2 ∂μ
    let c₁ : ℝ := bennettPhi lam / lam
    let c₂ : ℝ := 1 + 2 * c₁
    Real.log (∫ x, Real.exp (lam * J.sup' hJ (fun j ↦ s j + f j x)) ∂μ) ≤
      lam * ∫ x, J.sup' hJ (fun j ↦ s j + c₁ * v j + c₂ * f j x) ∂μ := by
  classical
  intro v c₁ c₂
  let Y : S → ℝ := fun x ↦ J.sup' hJ (fun j ↦ s j + f j x)
  let W : S → ℝ := fun x ↦ J.sup' hJ (fun j ↦ s j + c₁ * v j + c₂ * f j x)
  obtain ⟨k, hk_mem, hk_meas, hk_eq⟩ := exists_measurable_finset_argmax J hJ
    (h := fun j x ↦ s j + f j x) (fun j hj ↦ measurable_const.add (hf j hj))
  have hY_meas : Measurable Y :=
    measurable_finset_sup' J hJ (fun j hj ↦ measurable_const.add (hf j hj))
  have hY_mem : MemLp Y 2 μ := by
    simpa only [one_mul] using memLp_finset_sup'_affine (c := s) (β := 1) J hJ hf hmem
  have hY_int : Integrable Y μ := hY_mem.integrable one_le_two
  have hY_le : ∀ x, Y x ≤ J.sup' hJ s + 1 := fun x ↦ Finset.sup'_le hJ _ fun j hj ↦
    add_le_add (Finset.le_sup' s hj) (hupper j hj x)
  have hW_int : Integrable W μ :=
    (memLp_finset_sup'_affine (c := fun j ↦ s j + c₁ * v j) (β := c₂) J hJ hf hmem).integrable
      one_le_two
  let c : ℝ := ∫ y, Y y ∂μ
  let D : S → ℝ := fun x ↦ Y x - c
  have hf_int : ∀ j ∈ J, Integrable (f j) μ := fun j hj ↦ (hmem j hj).integrable one_le_two
  have hf2_int : ∀ j ∈ J, Integrable (fun x ↦ (f j x) ^ 2) μ := fun j hj ↦
    (hmem j hj).integrable_sq
  have hvk_int : Integrable (fun x ↦ v (k x)) μ :=
    integrable_of_abs_le (measurable_piecewise_finset J hk_mem hk_meas (g := fun j _ ↦ v j)
      (fun j _ ↦ measurable_const)) (C := J.sup' hJ (fun j ↦ |v j|)) fun x ↦
        Finset.le_sup' (fun j ↦ |v j|) (hk_mem x)
  have hfk_int : Integrable (fun x ↦ f (k x) x) μ :=
    (integrable_finsetSum J fun j hj ↦ (hf_int j hj).abs).mono'
      (measurable_piecewise_finset J hk_mem hk_meas hf).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]
        exact Finset.single_le_sum (f := fun j ↦ |f j x|) (fun _ _ ↦ abs_nonneg _) (hk_mem x))
  let p : ι → ℝ := fun j ↦ μ.real {y | k y = j}
  have hp_nonneg : ∀ j, 0 ≤ p j := fun _ ↦ measureReal_nonneg
  have hp_sum : ∑ j ∈ J, p j = 1 := by
    have hunion : (⋃ j ∈ J, {y | k y = j}) = Set.univ := by ext y; simp [hk_mem y]
    have hdisj : Set.PairwiseDisjoint (J : Set ι) (fun j ↦ {y | k y = j}) :=
      fun _ _ _ _ hij ↦ Set.disjoint_left.mpr fun _ hyi hyj ↦ hij (hyi.symm.trans hyj)
    rw [← measureReal_biUnion_finset hdisj (fun j hj ↦ hk_meas j hj), hunion, probReal_univ]
  have hint_const_k : ∀ (g : ι → ℝ), ∫ y, g (k y) ∂μ = ∑ j ∈ J, p j * g j := fun g ↦ by
    have heq : (fun y ↦ g (k y)) =
        fun y ↦ ∑ j ∈ J, Set.indicator {z | k z = j} (fun _ ↦ g j) y := by
      ext y; rw [Finset.sum_eq_single (k y)]
      · simp
      · intro j _ hne; simp [Set.indicator_of_notMem, Ne.symm hne]
      · intro h; exact absurd (hk_mem y) h
    rw [heq, integral_finsetSum _ (fun j hj ↦ (integrable_const _).indicator (hk_meas j hj))]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [integral_indicator_const _ (hk_meas j hj), smul_eq_mul]
  let A : ℝ := ∫ y, f (k y) y ∂μ
  let Bfn : S → ℝ := fun x ↦ ∑ j ∈ J, p j * f j x
  have hlower : ∀ x, 0 ≤ D x - Bfn x + A := fun x ↦ by
    have hf_kx_int : Integrable (fun y ↦ f (k y) x) μ :=
      integrable_of_abs_le (measurable_piecewise_finset J hk_mem hk_meas
        (fun j _ ↦ measurable_const (a := f j x))) (C := ∑ j ∈ J, |f j x|) fun y ↦
          Finset.single_le_sum (f := fun j ↦ |f j x|) (fun _ _ ↦ abs_nonneg _) (hk_mem y)
    have hint_le := integral_mono (hY_int.sub (integrable_const (Y x)))
      (hfk_int.sub hf_kx_int) fun y ↦ by
        change Y y - Y x ≤ f (k y) y - f (k y) x
        have hle := Finset.le_sup' (fun j ↦ s j + f j x) (hk_mem y)
        dsimp only [Y]; linarith [hk_eq y]
    change ∫ y, (Y y - Y x) ∂μ ≤ ∫ y, (f (k y) y - f (k y) x) ∂μ at hint_le
    rw [integral_sub hY_int (integrable_const _), integral_const, probReal_univ, one_smul]
      at hint_le
    rw [integral_sub hfk_int hf_kx_int, hint_const_k (fun j ↦ f j x)] at hint_le
    dsimp only [D, A, Bfn, c]; linarith
  have hD_le1 : ∀ x, D x ≤ 1 := fun x ↦ by
    obtain ⟨j₀, hj₀, hY_eq⟩ := Finset.exists_mem_eq_sup' hJ (fun j ↦ s j + f j x)
    have h1 := integral_mono ((integrable_const (s j₀)).add (hf_int j₀ hj₀)) hY_int
      (fun y ↦ Finset.le_sup' (fun j ↦ s j + f j y) hj₀)
    change ∫ y, (s j₀ + f j₀ y) ∂μ ≤ ∫ y, Y y ∂μ at h1
    rw [integral_add (integrable_const _) (hf_int j₀ hj₀), integral_const, probReal_univ,
      one_smul, hmean j₀ hj₀, add_zero] at h1
    dsimp only [D, Y]; rw [hY_eq]; linarith [hupper j₀ hj₀ x]
  have hB_mem : MemLp Bfn 2 μ := memLp_finsetSum J fun j hj ↦
    show MemLp (p j • f j) 2 μ from (hmem j hj).const_smul (p j)
  have hB_int : Integrable Bfn μ := hB_mem.integrable one_le_two
  have hB2_int : Integrable (fun x ↦ Bfn x ^ 2) μ := hB_mem.integrable_sq
  have hD_mem : MemLp D 2 μ := hY_mem.sub (memLp_const c)
  have hD_int : Integrable D μ := hD_mem.integrable one_le_two
  have hD2_int : Integrable (fun x ↦ D x ^ 2) μ := hD_mem.integrable_sq
  have hD0 : ∫ x, D x ∂μ = 0 := by
    rw [integral_sub hY_int (integrable_const c), integral_const, probReal_univ, one_smul]
    simp [Y, c]
  have hB0 : ∫ x, Bfn x ∂μ = 0 := by
    rw [integral_finsetSum _ (fun j hj ↦ (hf_int j hj).const_mul (p j))]
    exact Finset.sum_eq_zero fun j hj ↦ by rw [integral_const_mul, hmean j hj, mul_zero]
  have hB2_le : ∫ x, Bfn x ^ 2 ∂μ ≤ ∫ y, v (k y) ∂μ := by
    calc ∫ x, Bfn x ^ 2 ∂μ
        ≤ ∫ x, ∑ j ∈ J, p j * (f j x) ^ 2 ∂μ := integral_mono hB2_int
            (integrable_finsetSum J fun j hj ↦ (hf2_int j hj).const_mul (p j)) fun x ↦ by
            simpa [Bfn, smul_eq_mul] using (even_two.convexOn_pow (𝕜 := ℝ)).map_sum_le (t := J)
              (w := p) (p := fun j ↦ f j x) (fun j _ ↦ hp_nonneg j) hp_sum (fun _ _ ↦ trivial)
      _ = ∑ j ∈ J, p j * v j := by
          rw [integral_finsetSum _ (fun j hj ↦ (hf2_int j hj).const_mul (p j))]
          exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
      _ = ∫ y, v (k y) ∂μ := (hint_const_k v).symm
  have h1_int : Integrable (fun x ↦ Bfn x ^ 2 + 2 * D x) μ := hB2_int.add (hD_int.const_mul 2)
  have h2_int : Integrable (fun x ↦ Bfn x ^ 2 + 2 * D x - 2 * Bfn x) μ :=
    h1_int.sub (hB_int.const_mul 2)
  have h3_int : Integrable (fun x ↦ 2 * A * (1 - D x)) μ :=
    ((integrable_const 1).sub hD_int).const_mul (2 * A)
  have hfinal := integral_mono hD2_int (h2_int.add h3_int) fun x ↦ by
    change D x ^ 2 ≤ (Bfn x ^ 2 + 2 * D x - 2 * Bfn x) + 2 * A * (1 - D x)
    have h3 := mul_nonneg (hlower x) (sub_nonneg.mpr (hD_le1 x))
    nlinarith [sq_nonneg (Bfn x - D x)]
  change ∫ x, D x ^ 2 ∂μ ≤
    ∫ x, (Bfn x ^ 2 + 2 * D x - 2 * Bfn x) + 2 * A * (1 - D x) ∂μ at hfinal
  rw [integral_add h2_int h3_int, integral_sub h1_int (hB_int.const_mul 2),
    integral_add hB2_int (hD_int.const_mul 2), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_sub (integrable_const 1) hD_int, integral_const,
    probReal_univ, one_smul, hD0, hB0] at hfinal
  have hvar : ∫ x, D x ^ 2 ∂μ ≤ ∫ x, (v (k x) + 2 * f (k x) x) ∂μ := by
    rw [integral_add hvk_int (hfk_int.const_mul 2), integral_const_mul]
    dsimp only [A] at hfinal; linarith
  have hlogD := log_integral_exp_centered_le_bennettPhi_upper (μ := μ) (D := D)
    (hY_meas.sub measurable_const) hD_mem hD0 zero_lt_one hlam.le hD_le1
  simp only [mul_one, one_pow, div_one] at hlogD
  have hlog_le := hlogD.trans (mul_le_mul_of_nonneg_left hvar (bennettPhi_nonneg lam))
  have hlogY := log_integral_exp_sub_const_upper (μ := μ) hY_meas hY_le hlam.le c
  have hvkfk_int : Integrable (fun x ↦ v (k x) + 2 * f (k x) x) μ :=
    (hvk_int.add (hfk_int.const_mul 2)).congr (ae_of_all _ fun _ ↦ rfl)
  have hc1_int : Integrable (fun x ↦ c₁ * (v (k x) + 2 * f (k x) x)) μ :=
    hvkfk_int.const_mul c₁
  have hYW : ∫ x, (Y x + c₁ * (v (k x) + 2 * f (k x) x)) ∂μ ≤ ∫ x, W x ∂μ :=
    integral_mono ((hY_int.add hc1_int).congr (ae_of_all _ fun _ ↦ rfl)) hW_int fun x ↦ by
      have heq : Y x + c₁ * (v (k x) + 2 * f (k x) x) =
          s (k x) + c₁ * v (k x) + c₂ * f (k x) x := by
        dsimp only [Y, c₂]; rw [← hk_eq x]; ring
      rw [heq]; exact Finset.le_sup' (fun j ↦ s j + c₁ * v j + c₂ * f j x) (hk_mem x)
  rw [integral_add hY_int hc1_int, integral_const_mul] at hYW
  have hstep := mul_le_mul_of_nonneg_left hYW hlam.le
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hlam.ne'] at hstep
  change Real.log (∫ x, Real.exp (lam * Y x) ∂μ) ≤ lam * ∫ x, W x ∂μ
  dsimp only [D, c] at hlog_le hlogY hstep ⊢; linarith

private lemma dual_entropy_induction_pi {S ι : Type*} [MeasurableSpace S]
    (J : Finset ι) (hJ : J.Nonempty)
    {f : ι → S → ℝ} (hf : ∀ j ∈ J, Measurable (f j))
    (hupper : ∀ j ∈ J, ∀ x, f j x ≤ 1) {γ α β : ℝ} (hγ : 0 ≤ γ) (n : ℕ)
    (μ : Fin n → Measure S) [∀ i, IsProbabilityMeasure (μ i)]
    (hmem : ∀ i, ∀ j ∈ J, MemLp (f j) 2 (μ i))
    (hstep : ∀ (i : Fin n) (s : ι → ℝ),
      Real.log (∫ y, Real.exp (γ * J.sup' hJ (fun j ↦ s j + f j y)) ∂(μ i)) ≤
        γ * ∫ y, J.sup' hJ
          (fun j ↦ s j + α * (∫ z, (f j z) ^ 2 ∂(μ i)) + β * f j y) ∂(μ i))
    {g : (Fin n → S) → ℝ} (hg_meas : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    {C : ℝ} (hg_bdd : ∀ x, g x ≤ C) (hg_int1 : ∫ x, g x ∂(Measure.pi μ) = 1) (s : ι → ℝ) :
    γ * ∫ x, g x * J.sup' hJ (fun j ↦ s j + ∑ i, f j (x i)) ∂(Measure.pi μ) -
        (Measure.pi μ).entropy g ≤
      γ * ∫ x, J.sup' hJ (fun j ↦ s j + α * (∑ i, ∫ z, (f j z) ^ 2 ∂(μ i)) +
          β * ∑ i, f j (x i)) ∂(Measure.pi μ) := by
  induction n generalizing s with
  | zero =>
    have hP_ent : 0 ≤ (Measure.pi μ).entropy g := Measure.entropy_nonneg (ae_of_all _ hg0)
      (integrable_of_abs_le hg_meas fun x ↦ by rw [abs_of_nonneg (hg0 x)]; exact hg_bdd x)
      (integrable_of_abs_le (hg_meas.mul hg_meas.log) fun x ↦
        abs_mul_log_le_of_nonneg_le (hg0 x) (hg_bdd x))
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero, integral_mul_const,
      hg_int1, one_mul, integral_const, probReal_univ, one_smul]
    linarith
  | succ n ih =>
    let μ₀ : Measure S := μ 0
    let μ' : Fin n → Measure S := fun k ↦ μ k.succ
    let P' : Measure (Fin n → S) := Measure.pi μ'
    let e : (Fin n → S) × S ≃ᵐ (Fin (n + 1) → S) := MeasurableEquiv.prodComm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ S) 0).symm
    have hmp : MeasurePreserving e (P'.prod μ₀) (Measure.pi μ) :=
      (measurePreserving_piFinSuccAbove μ 0).symm.comp Measure.measurePreserving_swap
    have he_sum : ∀ (h : S → ℝ) (x' : Fin n → S) (y : S),
        ∑ i : Fin (n + 1), h (e (x', y) i) = h y + ∑ k : Fin n, h (x' k) := fun h x' y ↦ by
      rw [Fin.sum_univ_succ]; simp [e, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodComm]
    let g' : (Fin n → S) × S → ℝ := g ∘ e
    have hg'_meas : Measurable g' := hg_meas.comp e.measurable
    have hg'0 : ∀ p, 0 ≤ g' p := fun p ↦ hg0 (e p)
    have hg'_bdd : ∀ p, g' p ≤ C := fun p ↦ hg_bdd (e p)
    have hC0 : 0 ≤ C := by
      have := MeasureTheory.nonempty_of_isProbabilityMeasure (Measure.pi μ)
      exact (hg0 (Classical.arbitrary _)).trans (hg_bdd _)
    have hg'_int : Integrable g' (P'.prod μ₀) :=
      integrable_of_abs_le hg'_meas fun p ↦ by rw [abs_of_nonneg (hg'0 p)]; exact hg'_bdd p
    have hg'log_int : Integrable (fun p ↦ g' p * Real.log (g' p)) (P'.prod μ₀) :=
      integrable_of_abs_le (hg'_meas.mul hg'_meas.log) fun p ↦
        abs_mul_log_le_of_nonneg_le (hg'0 p) (hg'_bdd p)
    have hent_eq : (Measure.pi μ).entropy g = (P'.prod μ₀).entropy g' :=
      (hmp.entropy_comp hg_meas.aestronglyMeasurable
        (hg_meas.mul hg_meas.log).aestronglyMeasurable).symm
    let G : (Fin n → S) → ℝ := fun x' ↦ ∫ y, g' (x', y) ∂μ₀
    have hchain := Measure.entropy_prod_eq_add hg'0 hg'_int hg'log_int
    have hG_meas : Measurable G :=
      (show StronglyMeasurable (Function.uncurry fun x' y ↦ g' (x', y)) from
        hg'_meas.stronglyMeasurable).integral_prod_right.measurable
    have hG0 : ∀ x', 0 ≤ G x' := fun x' ↦ integral_nonneg fun y ↦ hg'0 (x', y)
    have hG_bdd : ∀ x', G x' ≤ C := fun x' ↦ by
      have hg_sl : Integrable (fun y ↦ g' (x', y)) μ₀ :=
        integrable_of_abs_le (hg'_meas.comp (measurable_const.prodMk measurable_id)) fun y ↦ by
          rw [abs_of_nonneg (hg'0 _)]; exact hg'_bdd _
      simpa [G] using integral_mono hg_sl (integrable_const C) (fun y ↦ hg'_bdd (x', y))
    have hG_int1 : ∫ x', G x' ∂P' = 1 := by
      rw [← integral_prod _ hg'_int]; simpa [g', hg_int1] using hmp.integral_comp' g
    have hsum_meas : ∀ j ∈ J, Measurable fun p : (Fin n → S) × S ↦ ∑ k : Fin n, f j (p.1 k) :=
      fun j hj ↦ Finset.measurable_sum _ fun k _ ↦
        (hf j hj).comp ((measurable_pi_apply k).comp measurable_fst)
    have hf_snd_int : ∀ j ∈ J,
        Integrable (fun p : (Fin n → S) × S ↦ f j p.2) (P'.prod μ₀) := fun j hj ↦
      measurePreserving_snd.integrable_comp_of_integrable ((hmem 0 j hj).integrable one_le_two)
    have hf_fst_int : ∀ k : Fin n, ∀ j ∈ J,
        Integrable (fun p : (Fin n → S) × S ↦ f j (p.1 k)) (P'.prod μ₀) := fun k j hj ↦
      ((measurePreserving_eval μ' k).comp measurePreserving_fst).integrable_comp_of_integrable
        ((hmem k.succ j hj).integrable one_le_two)
    let Z_prod : (Fin n → S) × S → ℝ := fun p ↦
      J.sup' hJ (fun j ↦ s j + ∑ k : Fin n, f j (p.1 k) + f j p.2)
    have hZ_meas : Measurable Z_prod := measurable_finset_sup' J hJ fun j hj ↦
      (measurable_const.add (hsum_meas j hj)).add ((hf j hj).comp measurable_snd)
    have hZ_int : Integrable Z_prod (P'.prod μ₀) := by
      have h := integrable_finset_sup'_affine (μ := P'.prod μ₀) (c := s) (β := 1)
        (g := fun j p ↦ ∑ k : Fin n, f j (p.1 k) + f j p.2) J hJ
        (fun j hj ↦ (hsum_meas j hj).add ((hf j hj).comp measurable_snd))
        (fun j hj ↦ (integrable_finsetSum _ fun k _ ↦ hf_fst_int k j hj).add (hf_snd_int j hj))
      simpa only [one_mul, ← add_assoc] using h
    have hgZ_int : Integrable (fun p ↦ g' p * Z_prod p) (P'.prod μ₀) :=
      (hZ_int.abs.const_mul C).mono' (hg'_meas.mul hZ_meas).aestronglyMeasurable
        (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg'0 p)]
          exact mul_le_mul_of_nonneg_right (hg'_bdd p) (abs_nonneg _))
    have hlhs_int_eq : ∫ x, g x * J.sup' hJ (fun j ↦ s j + ∑ i, f j (x i)) ∂(Measure.pi μ) =
        ∫ x', ∫ y, g' (x', y) * Z_prod (x', y) ∂μ₀ ∂P' := by
      rw [← hmp.integral_comp' (fun x ↦ g x * J.sup' hJ (fun j ↦ s j + ∑ i, f j (x i))),
        ← integral_prod _ hgZ_int]
      refine integral_congr_ae (ae_of_all _ fun ⟨x', y⟩ ↦ ?_)
      dsimp only [g', Z_prod, Function.comp_apply]; congr 1
      exact Finset.sup'_congr hJ rfl fun j _ ↦ by rw [he_sum (f j) x' y]; ring
    let H : (Fin n → S) × S → ℝ := fun p ↦
      J.sup' hJ (fun j ↦ s j + ∑ k : Fin n, f j (p.1 k) + α * (∫ z, (f j z) ^ 2 ∂μ₀) + β * f j p.2)
    have hH_meas : Measurable H := measurable_finset_sup' J hJ fun j hj ↦
      ((measurable_const.add (hsum_meas j hj)).add measurable_const).add
        (measurable_const.mul ((hf j hj).comp measurable_snd))
    have hH_int : Integrable H (P'.prod μ₀) := by
      have h := integrable_finset_sup'_affine (μ := P'.prod μ₀)
        (c := fun j ↦ s j + α * ∫ z, (f j z) ^ 2 ∂μ₀) (β := 1)
        (g := fun j p ↦ ∑ k : Fin n, f j (p.1 k) + β * f j p.2) J hJ
        (fun j hj ↦ (hsum_meas j hj).add (measurable_const.mul ((hf j hj).comp measurable_snd)))
        (fun j hj ↦ (integrable_finsetSum _ fun k _ ↦ hf_fst_int k j hj).add
          ((hf_snd_int j hj).const_mul β))
      convert h using 1; ext p; refine Finset.sup'_congr hJ rfl fun j _ ↦ by ring
    have hGH_int : Integrable (fun p : (Fin n → S) × S ↦ G p.1 * H p) (P'.prod μ₀) :=
      (hH_int.abs.const_mul C).mono'
        ((hG_meas.comp measurable_fst).mul hH_meas).aestronglyMeasurable
        (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG0 p.1)]
          exact mul_le_mul_of_nonneg_right (hG_bdd p.1) (abs_nonneg _))
    have hfiber : ∀ x' : Fin n → S,
        γ * (∫ y, g' (x', y) * Z_prod (x', y) ∂μ₀) - μ₀.entropy (fun y ↦ g' (x', y)) ≤
          γ * (G x' * ∫ y, H (x', y) ∂μ₀) := fun x' ↦ by
      have hsl : Measurable fun y : S ↦ g' (x', y) :=
        hg'_meas.comp (measurable_const.prodMk measurable_id)
      have hZsl : Measurable fun y : S ↦ Z_prod (x', y) :=
        hZ_meas.comp (measurable_const.prodMk measurable_id)
      have hZsl_int : Integrable (fun y ↦ Z_prod (x', y)) μ₀ := by
        simpa only [one_mul] using integrable_finset_sup'_affine (μ := μ₀)
          (c := fun j ↦ s j + ∑ k : Fin n, f j (x' k)) (β := 1) J hJ hf
          (fun j hj ↦ (hmem 0 j hj).integrable one_le_two)
      have hZsl_le : ∀ y, Z_prod (x', y) ≤ J.sup' hJ (fun j ↦ s j + ∑ k : Fin n, f j (x' k)) + 1 :=
        fun y ↦ Finset.sup'_le hJ _ fun j hj ↦
          add_le_add (Finset.le_sup' (fun j ↦ s j + ∑ k : Fin n, f j (x' k)) hj) (hupper j hj y)
      have hdv := Measure.integral_mul_sub_mul_log_integral_exp_le_entropy
        (ae_of_all _ fun y ↦ hg'0 (x', y))
        (integrable_of_abs_le hsl fun y ↦ by rw [abs_of_nonneg (hg'0 _)]; exact hg'_bdd _)
        (integrable_of_abs_le (hsl.mul hsl.log) fun y ↦
          abs_mul_log_le_of_nonneg_le (hg'0 (x', y)) (hg'_bdd _))
        ((hZsl_int.abs.const_mul (C * |γ|)).mono'
          (hsl.mul (hZsl.const_mul γ)).aestronglyMeasurable
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg'0 _), abs_mul]
            exact (mul_le_mul (hg'_bdd _) (le_rfl) (by positivity) hC0).trans_eq (by ring)))
        (integrable_exp_of_le (μ := μ₀) hZsl hZsl_le hγ)
      have hmul_u : ∫ y, g' (x', y) * (γ * Z_prod (x', y)) ∂μ₀ =
          γ * ∫ y, g' (x', y) * Z_prod (x', y) ∂μ₀ := by
        rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
      have h1G := mul_le_mul_of_nonneg_left
        (hstep 0 (fun j ↦ s j + ∑ k : Fin n, f j (x' k))) (hG0 x')
      rw [hmul_u] at hdv; dsimp only [G, Z_prod, H, μ₀] at hdv h1G ⊢; linarith
    have hlhs1 := hgZ_int.integral_prod_left.const_mul γ
    have hlhs2 := Measure.integrable_entropy_prod_right hg'0 hg'_int hg'log_int
    have hrhs1 : Integrable (fun x' ↦ γ * (G x' * ∫ y, H (x', y) ∂μ₀)) P' :=
      (hGH_int.integral_prod_left.congr (ae_of_all _ fun x' ↦ by
        dsimp only; rw [integral_const_mul])).const_mul γ
    have hint_fiber := integral_mono (hlhs1.sub hlhs2) hrhs1 hfiber
    change ∫ x', (γ * ∫ y, g' (x', y) * Z_prod (x', y) ∂μ₀) -
        μ₀.entropy (fun y ↦ g' (x', y)) ∂P' ≤
      ∫ x', γ * (G x' * ∫ y, H (x', y) ∂μ₀) ∂P' at hint_fiber
    rw [integral_sub hlhs1 hlhs2, integral_const_mul, integral_const_mul] at hint_fiber
    have hswap : ∫ x', G x' * ∫ y, H (x', y) ∂μ₀ ∂P' = ∫ y, ∫ x', G x' * H (x', y) ∂P' ∂μ₀ := by
      rw [show (fun x' ↦ G x' * ∫ y, H (x', y) ∂μ₀) = fun x' ↦ ∫ y, G x' * H (x', y) ∂μ₀ from
        funext fun x' ↦ (integral_const_mul _ _).symm]
      exact integral_integral_swap hGH_int
    let R_prod : (Fin n → S) × S → ℝ := fun p ↦
      J.sup' hJ (fun j ↦ s j + α * (∑ i : Fin (n + 1), ∫ z, (f j z) ^ 2 ∂(μ i)) +
        β * ∑ i : Fin (n + 1), f j (e p i))
    have hstep_y : ∀ y : S, γ * (∫ x', G x' * H (x', y) ∂P') - P'.entropy G ≤
        γ * ∫ x', R_prod (x', y) ∂P' := fun y ↦ by
      let sy : ι → ℝ := fun j ↦ s j + α * (∫ z, (f j z) ^ 2 ∂μ₀) + β * f j y
      have hih := ih μ' (fun k j hj ↦ hmem k.succ j hj) (fun k s' ↦ hstep k.succ s')
        hG_meas hG0 hG_bdd hG_int1 sy
      have hH_eq : ∀ x', H (x', y) = J.sup' hJ (fun j ↦ sy j + ∑ k : Fin n, f j (x' k)) :=
        fun x' ↦ Finset.sup'_congr hJ rfl fun j _ ↦ by dsimp only [sy]; ring
      have hR_eq : ∀ x', J.sup' hJ (fun j ↦ sy j + α * (∑ k : Fin n, ∫ z, (f j z) ^ 2 ∂(μ' k)) +
          β * ∑ k : Fin n, f j (x' k)) = R_prod (x', y) := fun x' ↦
        Finset.sup'_congr hJ rfl fun j _ ↦ by
          rw [Fin.sum_univ_succ (f := fun i ↦ ∫ z, (f j z) ^ 2 ∂(μ i)), he_sum (f j) x' y]
          dsimp only [sy, μ₀, μ']; ring
      simp_rw [hH_eq, ← hR_eq]; exact hih
    have hR_int : Integrable R_prod (P'.prod μ₀) :=
      integrable_finset_sup'_affine (μ := P'.prod μ₀)
        (c := fun j ↦ s j + α * ∑ i : Fin (n + 1), ∫ z, (f j z) ^ 2 ∂(μ i)) (β := β) J hJ
        (fun j hj ↦ Finset.measurable_sum _ fun i _ ↦
          (hf j hj).comp ((measurable_pi_apply i).comp e.measurable))
        (fun j hj ↦ integrable_finsetSum _ fun i _ ↦
          ((measurePreserving_eval μ i).comp hmp).integrable_comp_of_integrable
            ((hmem i j hj).integrable one_le_two))
    have hy1 := hGH_int.integral_prod_right.const_mul γ
    have hint_y := integral_mono (hy1.sub (integrable_const (P'.entropy G)))
      (hR_int.integral_prod_right.const_mul γ) hstep_y
    change ∫ y, (γ * ∫ x', G x' * H (x', y) ∂P') - P'.entropy G ∂μ₀ ≤
      ∫ y, γ * ∫ x', R_prod (x', y) ∂P' ∂μ₀ at hint_y
    rw [integral_sub hy1 (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_const_mul] at hint_y
    have hrhs_eq : ∫ y, ∫ x', R_prod (x', y) ∂P' ∂μ₀ =
        ∫ x, J.sup' hJ (fun j ↦ s j + α * (∑ i, ∫ z, (f j z) ^ 2 ∂(μ i)) +
          β * ∑ i, f j (x i)) ∂(Measure.pi μ) := by
      rw [← integral_integral_swap hR_int, ← integral_prod _ hR_int]
      exact hmp.integral_comp' (fun x ↦ J.sup' hJ (fun j ↦ s j +
        α * (∑ i, ∫ z, (f j z) ^ 2 ∂(μ i)) + β * ∑ i, f j (x i)))
    rw [hlhs_int_eq, hent_eq, hchain, ← hrhs_eq]; rw [hswap] at hint_fiber; linarith

private lemma bousquet_finset_log_mgf {Ω S ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → S} (hX : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ)
    (J : Finset ι) (hJ : J.Nonempty) {f : ι → S → ℝ}
    (hf : ∀ j ∈ J, Measurable (f j)) (hmem : ∀ j ∈ J, ∀ i, MemLp (fun ω ↦ f j (X i ω)) 2 μ)
    (hupper : ∀ j ∈ J, ∀ x, f j x ≤ 1) (hmean : ∀ j ∈ J, ∀ i, ∫ ω, f j (X i ω) ∂μ = 0)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    let Z : Ω → ℝ := fun ω ↦ J.sup' hJ (fun j ↦ ∑ i, f j (X i ω))
    let σsq : ℝ := J.sup' hJ (fun j ↦ ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ)
    let ν : ℝ := 2 * ∫ ω, Z ω ∂μ + σsq
    Real.log (∫ ω, Real.exp (lam * (Z ω - ∫ ω', Z ω' ∂μ)) ∂μ) ≤ ν * bennettPhi lam := by
  intro Z σsq ν
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · simp
  · have hZ_meas : Measurable Z := measurable_finset_sup' J hJ fun j hj ↦
      Finset.measurable_sum _ fun i _ ↦ (hf j hj).comp (hX i)
    have hZ_le : ∀ ω, Z ω ≤ (n : ℝ) := fun ω ↦ Finset.sup'_le hJ _ fun j hj ↦
      (Finset.sum_le_sum fun i _ ↦ hupper j hj (X i ω)).trans_eq (by simp)
    let νm : Fin n → Measure S := fun i ↦ μ.map (X i)
    have : ∀ i, IsProbabilityMeasure (νm i) := fun i ↦
      ⟨by rw [Measure.map_apply (hX i) MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have hν_mem : ∀ i, ∀ j ∈ J, MemLp (f j) 2 (νm i) := fun i j hj ↦
      (memLp_map_measure_iff (hf j hj).aestronglyMeasurable (hX i).aemeasurable).mpr
        (hmem j hj i)
    let Φ : Ω → (Fin n → S) := fun ω i ↦ X i ω
    have hmp : MeasurePreserving Φ μ (Measure.pi νm) :=
      ⟨measurable_pi_iff.mpr hX,
        (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hX i).aemeasurable)).mp h_indep⟩
    have hν_mean : ∀ j ∈ J, ∀ i, ∫ x, f j x ∂(νm i) = 0 := fun j hj i ↦ by
      dsimp only [νm]; rw [integral_map (hX i).aemeasurable (hf j hj).aestronglyMeasurable]
      exact hmean j hj i
    let P := Measure.pi νm
    let Zpi : (Fin n → S) → ℝ := fun x ↦ J.sup' hJ (fun j ↦ ∑ i, f j (x i))
    have hZpi_meas : Measurable Zpi := measurable_finset_sup' J hJ fun j hj ↦
      Finset.measurable_sum _ fun i _ ↦ (hf j hj).comp (measurable_pi_apply i)
    have hZpi_le : ∀ x, Zpi x ≤ (n : ℝ) := fun x ↦ Finset.sup'_le hJ _ fun j hj ↦
      (Finset.sum_le_sum fun i _ ↦ hupper j hj (x i)).trans_eq (by simp)
    have hZpi_int : Integrable Zpi P := by
      simpa only [zero_add, one_mul] using integrable_finset_sup'_affine (μ := P)
        (c := fun _ ↦ (0 : ℝ)) (β := 1) (g := fun j x ↦ ∑ i, f j (x i)) J hJ
        (fun j hj ↦ Finset.measurable_sum _ fun i _ ↦ (hf j hj).comp (measurable_pi_apply i))
        (fun j hj ↦ integrable_finsetSum _ fun i _ ↦
          show Integrable (fun x ↦ f j (x i)) P from
            (measurePreserving_eval νm i).integrable_comp_of_integrable
              ((hν_mem i j hj).integrable one_le_two))
    have hexp_int := integrable_exp_of_le (μ := P) hZpi_meas hZpi_le hlam
    let L : ℝ := ∫ x, Real.exp (lam * Zpi x) ∂P
    have hL_pos : 0 < L := integral_exp_pos_of_le (μ := P) hZpi_meas hZpi_le hlam
    let g : (Fin n → S) → ℝ := fun x ↦ Real.exp (lam * Zpi x) / L
    have hg_meas : Measurable g := (hZpi_meas.const_mul lam |>.exp).div_const L
    have hg0 : ∀ x, 0 ≤ g x := fun x ↦ div_nonneg (Real.exp_pos _).le hL_pos.le
    have hg_bdd : ∀ x, g x ≤ Real.exp (lam * (n : ℝ)) / L := fun x ↦
      div_le_div_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hZpi_le x) hlam)) hL_pos.le
    have hg_int1 : ∫ x, g x ∂P = 1 := by rw [integral_div]; exact div_self hL_pos.ne'
    have hgZ_int : Integrable (fun x ↦ g x * Zpi x) P :=
      (hZpi_int.abs.const_mul (Real.exp (lam * (n : ℝ)) / L)).mono'
        (hg_meas.mul hZpi_meas).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg0 x)]
          exact mul_le_mul_of_nonneg_right (hg_bdd x) (abs_nonneg _))
    have hent_eq : P.entropy g = lam * (∫ x, g x * Zpi x ∂P) - Real.log L := by
      rw [Measure.entropy_def, hg_int1, Real.log_one, mul_zero, sub_zero]
      have hpt : (fun x ↦ g x * Real.log (g x)) =
          fun x ↦ lam * (g x * Zpi x) - Real.log L * g x := by
        ext x; dsimp only [g]; rw [Real.log_div (Real.exp_ne_zero _) hL_pos.ne', Real.log_exp]; ring
      rw [hpt, integral_sub (hgZ_int.const_mul lam)
        ((hexp_int.div_const L).const_mul (Real.log L)),
        integral_const_mul, integral_const_mul, hg_int1, mul_one]
    let c₁ : ℝ := bennettPhi lam / lam
    let c₂ : ℝ := 1 + 2 * c₁
    have hc₁0 : 0 ≤ c₁ := div_nonneg (bennettPhi_nonneg _) hlam_pos.le
    have hc₂0 : 0 ≤ c₂ := by linarith
    have hdual := dual_entropy_induction_pi J hJ hf hupper hlam n νm hν_mem (α := c₁)
      (β := c₂) (fun i s' ↦ one_step_upper_mgf J hJ hf (hν_mem i) hupper
        (fun j hj ↦ hν_mean j hj i) hlam_pos) hg_meas hg0 hg_bdd hg_int1 (fun _ ↦ 0)
    simp only [zero_add] at hdual
    have hlog_pi : Real.log L ≤ lam * ∫ x, J.sup' hJ (fun j ↦ c₁ * (∑ i, ∫ z, (f j z) ^ 2 ∂(νm i)) +
        c₂ * ∑ i, f j (x i)) ∂P := by
      rw [hent_eq] at hdual; linarith
    have hEZ_eq : ∫ ω, Z ω ∂μ = ∫ y, Zpi y ∂P := by
      change ∫ ω, Z ω ∂μ = ∫ y, Zpi y ∂(Measure.pi νm)
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hZpi_meas.aestronglyMeasurable]
    have hσ_eq : σsq = J.sup' hJ (fun j ↦ ∑ i, ∫ z, (f j z) ^ 2 ∂(νm i)) :=
      Finset.sup'_congr hJ rfl fun j hj ↦ Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [νm]
        rw [integral_map (hX i).aemeasurable ((hf j hj).pow_const 2).aestronglyMeasurable]
    have hL_eq : L = ∫ ω, Real.exp (lam * Z ω) ∂μ := by
      change ∫ x, Real.exp (lam * Zpi x) ∂(Measure.pi νm) = ∫ ω, Real.exp (lam * Z ω) ∂μ
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        ((hZpi_meas.const_mul lam).exp).aestronglyMeasurable]
    have h1_int : Integrable (fun x ↦ J.sup' hJ (fun j ↦ c₁ * (∑ i, ∫ z, (f j z) ^ 2 ∂(νm i)) +
        c₂ * ∑ i, f j (x i))) P :=
      integrable_finset_sup'_affine (μ := P)
        (c := fun j ↦ c₁ * ∑ i, ∫ z, (f j z) ^ 2 ∂(νm i)) (β := c₂) J hJ
        (fun j hj ↦ Finset.measurable_sum _ fun i _ ↦ (hf j hj).comp (measurable_pi_apply i))
        (fun j hj ↦ integrable_finsetSum _ fun i _ ↦
          (measurePreserving_eval νm i).integrable_comp_of_integrable
            ((hν_mem i j hj).integrable one_le_two))
    have hrhs_le : ∫ x, J.sup' hJ (fun j ↦ c₁ * (∑ i, ∫ z, (f j z) ^ 2 ∂(νm i)) +
        c₂ * ∑ i, f j (x i)) ∂P ≤ c₁ * σsq + c₂ * ∫ y, Zpi y ∂P := by
      have h2 := integral_mono h1_int ((integrable_const (c₁ * σsq)).add (hZpi_int.const_mul c₂))
        fun x ↦ Finset.sup'_le hJ _ fun j hj ↦ add_le_add
          (mul_le_mul_of_nonneg_left
            (hσ_eq ▸ Finset.le_sup' (fun k ↦ ∑ i, ∫ z, (f k z) ^ 2 ∂(νm i)) hj) hc₁0)
          (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k ↦ ∑ i, f k (x i)) hj) hc₂0)
      change _ ≤ ∫ x, (c₁ * σsq + c₂ * Zpi x) ∂P at h2
      rwa [integral_add (integrable_const _) (hZpi_int.const_mul c₂), integral_const,
        probReal_univ, one_smul, integral_const_mul] at h2
    rw [log_integral_exp_sub_const_upper (μ := μ) hZ_meas hZ_le hlam (∫ ω', Z ω' ∂μ),
      ← hL_eq, hEZ_eq]
    have hstep := mul_le_mul_of_nonneg_left hrhs_le hlam_pos.le
    have hcalc : lam * (c₁ * σsq + c₂ * ∫ y, Zpi y ∂P) - lam * ∫ y, Zpi y ∂P =
        (2 * ∫ y, Zpi y ∂P + σsq) * bennettPhi lam := by
      dsimp only [c₂]
      calc lam * (c₁ * σsq + (1 + 2 * c₁) * ∫ y, Zpi y ∂P) - lam * ∫ y, Zpi y ∂P
          = (lam * c₁) * (2 * ∫ y, Zpi y ∂P + σsq) := by ring
        _ = (2 * ∫ y, Zpi y ∂P + σsq) * bennettPhi lam := by
            rw [mul_div_cancel₀ _ hlam_pos.ne']; ring
    dsimp only [ν]; rw [hEZ_eq]; linarith [hlog_pi, hstep, hcalc]

/-- **Bousquet's empirical process concentration inequality** (`thm:bousequet_thm`): for mutually
independent measurable random variables `X : Fin n → Ω → S` and a countable nonempty family of
centered measurable `L²` functions `f : ι → S → ℝ` satisfying the one-sided upper bound
`f j x ≤ 1` with finite wimpy variance, the supremum `Z = ⨆ j, ∑ i, f j (X i)` and variance
parameter `ν = 2 * E[Z] + σ²` satisfy Bousquet's logarithmic MGF bound, Bennett-rate upper-tail
bound, and Bernstein-rate upper-tail bound. -/
theorem bousquet_mgf_and_tail_le {Ω S ι : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → S}
    (hX : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ) [Countable ι] [Nonempty ι]
    {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j))
    (hmem : ∀ j i, MemLp (fun ω ↦ f j (X i ω)) 2 μ)
    (hσ_bddAbove : BddAbove (range fun j ↦ ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ))
    (hupper : ∀ j x, f j x ≤ 1) (hmean : ∀ j i, ∫ ω, f j (X i ω) ∂μ = 0) :
    let Z : Ω → ℝ := fun ω ↦ ⨆ j, ∑ i, f j (X i ω)
    let σsq : ℝ := ⨆ j, ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ
    let ν : ℝ := 2 * ∫ ω, Z ω ∂μ + σsq
    (∀ lam ≥ 0,
      Real.log (∫ ω, Real.exp (lam * (Z ω - ∫ ω', Z ω' ∂μ)) ∂μ) ≤ ν * bennettPhi lam) ∧
      (∀ t ≥ 0,
        μ.real {ω | ∫ ω', Z ω' ∂μ + t ≤ Z ω} ≤ Real.exp (-ν * bennettRate (t / ν))) ∧
      (∀ t ≥ 0,
        μ.real {ω | ∫ ω', Z ω' ∂μ + t ≤ Z ω} ≤ Real.exp (-(t ^ 2 / (2 * (ν + t / 3))))) ∧
      (∀ t ≥ 0, 0 < ν →
        Real.exp (-ν * bennettRate (t / ν)) ≤ Real.exp (-(t ^ 2 / (2 * (ν + t / 3))))) := by
  classical
  intro Z σsq ν
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  have hsum_le : ∀ ω j, ∑ i, f j (X i ω) ≤ (n : ℝ) := fun ω j ↦
    (Finset.sum_le_sum fun i _ ↦ hupper j (X i ω)).trans_eq (by simp)
  have hZ_bddAbove : ∀ ω, BddAbove (range fun j ↦ ∑ i, f j (X i ω)) := fun ω ↦
    ⟨(n : ℝ), by rintro _ ⟨j, rfl⟩; exact hsum_le ω j⟩
  have hZ_meas : Measurable Z :=
    Measurable.iSup fun j ↦ Finset.measurable_sum _ fun i _ ↦ (hf j).comp (hX i)
  have hZ_le : ∀ ω, Z ω ≤ (n : ℝ) := fun ω ↦ ciSup_le (hsum_le ω)
  have h0_int : ∀ j, Integrable (fun ω ↦ ∑ i, f j (X i ω)) μ := fun j ↦
    integrable_finsetSum _ fun i _ ↦ (hmem j i).integrable one_le_two
  have hZ_int : Integrable Z μ :=
    ((h0_int (e 0)).abs.add (integrable_const (n : ℝ))).mono' hZ_meas.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, Pi.add_apply, abs_le]
        have hlo := le_ciSup (hZ_bddAbove ω) (e 0)
        have hhi := hZ_le ω
        have habs : 0 ≤ |∑ i, f (e 0) (X i ω)| := abs_nonneg _
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        constructor <;> linarith [neg_le_abs (∑ i, f (e 0) (X i ω))])
  have hEZ_nonneg : 0 ≤ ∫ ω, Z ω ∂μ := by
    have h0 : ∫ ω, ∑ i, f (e 0) (X i ω) ∂μ = 0 := by
      rw [integral_finsetSum _ fun i _ ↦ (hmem (e 0) i).integrable one_le_two]
      simp [hmean]
    rw [← h0]; exact integral_mono (h0_int (e 0)) hZ_int fun ω ↦ le_ciSup (hZ_bddAbove ω) (e 0)
  have hσ_nonneg : 0 ≤ σsq :=
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _).trans
      (le_ciSup hσ_bddAbove (e 0))
  have hν_nonneg : 0 ≤ ν := by dsimp only [ν]; linarith
  have hmgf : ∀ lam ≥ 0,
      Real.log (∫ ω, Real.exp (lam * (Z ω - ∫ ω', Z ω' ∂μ)) ∂μ) ≤ ν * bennettPhi lam := by
    intro lam hlam
    let J : ℕ → Finset ι := fun k ↦ (Finset.range (k + 1)).image e
    have hJk : ∀ k, (J k).Nonempty := fun k ↦
      ⟨e 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos k), rfl⟩⟩
    have hJ_mono : Monotone J := fun _ _ h ↦
      Finset.image_subset_image (Finset.range_mono (by omega))
    let Zk : ℕ → Ω → ℝ := fun k ω ↦ (J k).sup' (hJk k) (fun j ↦ ∑ i, f j (X i ω))
    let σk : ℕ → ℝ := fun k ↦ (J k).sup' (hJk k) (fun j ↦ ∑ i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ)
    have hZk_mono : ∀ ω, Monotone (fun k ↦ Zk k ω) := fun ω _ _ h ↦
      Finset.sup'_mono _ (hJ_mono h) _
    have hZk_le : ∀ ω k, Zk k ω ≤ Z ω := fun ω k ↦
      Finset.sup'_le _ _ fun j _ ↦ le_ciSup (hZ_bddAbove ω) j
    have hZk_tendsto : ∀ ω, Tendsto (fun k ↦ Zk k ω) atTop (nhds (Z ω)) := fun ω ↦ by
      have hsup : ⨆ k, Zk k ω = Z ω := le_antisymm (ciSup_le fun k ↦ hZk_le ω k)
        (ciSup_le fun j ↦ by
          obtain ⟨k, rfl⟩ := he j
          exact (Finset.le_sup' (fun j ↦ ∑ i, f j (X i ω))
            (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), rfl⟩)).trans
            (le_ciSup ⟨Z ω, by rintro _ ⟨m, rfl⟩; exact hZk_le ω m⟩ k))
      rw [← hsup]
      exact tendsto_atTop_ciSup (hZk_mono ω) ⟨Z ω, by rintro _ ⟨m, rfl⟩; exact hZk_le ω m⟩
    have hZk_meas : ∀ k, Measurable (Zk k) := fun k ↦
      measurable_finset_sup' (J k) (hJk k) fun j _ ↦
        Finset.measurable_sum _ fun i _ ↦ (hf j).comp (hX i)
    have h0_mem_J : ∀ k, e 0 ∈ J k := fun k ↦
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos k), rfl⟩
    have hZk_int : ∀ k, Integrable (Zk k) μ := fun k ↦ by
      simpa only [zero_add, one_mul] using integrable_finset_sup'_affine (μ := μ)
        (c := fun _ ↦ (0 : ℝ)) (β := 1) (g := fun j ω ↦ ∑ i, f j (X i ω)) (J k) (hJk k)
        (fun j _ ↦ Finset.measurable_sum _ fun i _ ↦ (hf j).comp (hX i))
        (fun j _ ↦ h0_int j)
    have hEZ_tendsto : Tendsto (fun k ↦ ∫ ω, Zk k ω ∂μ) atTop (nhds (∫ ω, Z ω ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun ω ↦ |∑ i, f (e 0) (X i ω)| + (n : ℝ))
        (fun k ↦ (hZk_meas k).aestronglyMeasurable) ((h0_int (e 0)).abs.add (integrable_const _))
        (fun k ↦ ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_le]
          have hlo : ∑ i, f (e 0) (X i ω) ≤ Zk k ω :=
            Finset.le_sup' (fun j ↦ ∑ i, f j (X i ω)) (h0_mem_J k)
          have hhi : Zk k ω ≤ (n : ℝ) := (hZk_le ω k).trans (hZ_le ω)
          have habs : 0 ≤ |∑ i, f (e 0) (X i ω)| := abs_nonneg _
          have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          constructor <;> linarith [neg_le_abs (∑ i, f (e 0) (X i ω))])
        (ae_of_all _ hZk_tendsto)
    have hEZk_nonneg : ∀ k, 0 ≤ ∫ ω, Zk k ω ∂μ := fun k ↦ by
      have h0 : ∫ ω, ∑ i, f (e 0) (X i ω) ∂μ = 0 := by
        rw [integral_finsetSum _ fun i _ ↦ (hmem (e 0) i).integrable one_le_two]
        simp [hmean]
      rw [← h0]; exact integral_mono (h0_int (e 0)) (hZk_int k)
        fun ω ↦ Finset.le_sup' (fun j ↦ ∑ i, f j (X i ω)) (h0_mem_J k)
    have hexp_tendsto : Tendsto (fun k ↦ ∫ ω, Real.exp (lam * (Zk k ω - ∫ ω', Zk k ω' ∂μ)) ∂μ)
        atTop (nhds (∫ ω, Real.exp (lam * (Z ω - ∫ ω', Z ω' ∂μ)) ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp (lam * (n : ℝ)))
        (fun k ↦ ((hZk_meas k |>.sub measurable_const |>.const_mul lam).exp).aestronglyMeasurable)
        (integrable_const _)
        (fun k ↦ ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hlam)
          linarith [(hZk_le ω k).trans (hZ_le ω), hEZk_nonneg k])
        (ae_of_all _ fun ω ↦ Real.continuous_exp.continuousAt.tendsto.comp
          (tendsto_const_nhds.mul ((hZk_tendsto ω).sub hEZ_tendsto)))
    have hL_pos : 0 < ∫ ω, Real.exp (lam * (Z ω - ∫ ω', Z ω' ∂μ)) ∂μ :=
      integral_exp_pos_of_le (μ := μ) (hZ_meas.sub measurable_const)
        (C := (n : ℝ) - ∫ ω', Z ω' ∂μ) (fun ω ↦ sub_le_sub_right (hZ_le ω) _) hlam
    have hlog_tendsto : Tendsto
        (fun k ↦ Real.log (∫ ω, Real.exp (lam * (Zk k ω - ∫ ω', Zk k ω' ∂μ)) ∂μ))
        atTop (nhds (Real.log (∫ ω, Real.exp (lam * (Z ω - ∫ ω', Z ω' ∂μ)) ∂μ))) :=
      (Real.continuousAt_log hL_pos.ne').tendsto.comp hexp_tendsto
    have hEZ_mono : Monotone (fun k ↦ ∫ ω, Zk k ω ∂μ) := fun _ _ h ↦
      integral_mono (hZk_int _) (hZk_int _) fun ω ↦ hZk_mono ω h
    have hEZk_le : ∀ k, ∫ ω, Zk k ω ∂μ ≤ ∫ ω, Z ω ∂μ := fun k ↦
      ge_of_tendsto hEZ_tendsto (eventually_atTop.mpr ⟨k, fun m hm ↦ hEZ_mono hm⟩)
    have hσk_le : ∀ k, σk k ≤ σsq := fun k ↦ Finset.sup'_le _ _ fun j _ ↦ le_ciSup hσ_bddAbove j
    refine le_of_tendsto hlog_tendsto (Eventually.of_forall fun k ↦ ?_)
    have hk_mgf := bousquet_finset_log_mgf hX h_indep (J k) (hJk k) (fun j _ ↦ hf j)
      (fun j _ i ↦ hmem j i) (fun j _ x ↦ hupper j x) (fun j _ i ↦ hmean j i) hlam
    refine hk_mgf.trans (mul_le_mul_of_nonneg_right ?_ (bennettPhi_nonneg lam))
    dsimp only [ν]; linarith [hEZk_le k, hσk_le k]
  have hnull_zero : ν = 0 → ∀ t > 0, μ.real {ω | ∫ ω', Z ω' ∂μ + t ≤ Z ω} = 0 := by
    intro hν0 t ht_pos
    have hEZ0 : ∫ ω, Z ω ∂μ = 0 := by dsimp only [ν] at hν0; linarith
    have hσ0 : σsq = 0 := by dsimp only [ν] at hν0; linarith
    have hZ_ae0 : Z =ᵐ[μ] 0 := by
      have hf_ae0 : ∀ j i, (fun ω ↦ f j (X i ω)) =ᵐ[μ] 0 := fun j i ↦ by
        have hf2_le : ∫ ω, (f j (X i ω)) ^ 2 ∂μ ≤ 0 :=
          ((Finset.single_le_sum (f := fun k ↦ ∫ ω, (f j (X k ω)) ^ 2 ∂μ)
            (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans
            (le_ciSup hσ_bddAbove j)).trans hσ0.le
        have hf2_eq0 : ∫ ω, (f j (X i ω)) ^ 2 ∂μ = 0 :=
          le_antisymm hf2_le (integral_nonneg fun _ ↦ sq_nonneg _)
        have hae := (integral_eq_zero_iff_of_nonneg_ae
          (ae_of_all _ fun _ ↦ sq_nonneg _) (hmem j i).integrable_sq).mp hf2_eq0
        exact hae.mono fun ω hω ↦ sq_eq_zero_iff.mp hω
      have h_all : ∀ᵐ ω ∂μ, ∀ j, ∑ i, f j (X i ω) = 0 := by
        rw [ae_all_iff]; intro j
        have h_i : ∀ᵐ ω ∂μ, ∀ i, f j (X i ω) = 0 := by rw [ae_all_iff]; exact hf_ae0 j
        exact h_i.mono fun ω hω ↦ Finset.sum_eq_zero fun i _ ↦ hω i
      exact h_all.mono fun ω hω ↦ by simp [Z, hω]
    have hnull : μ {ω | ∫ ω', Z ω' ∂μ + t ≤ Z ω} = 0 :=
      measure_mono_null (fun ω (hω : ∫ ω', Z ω' ∂μ + t ≤ Z ω) ↦ by
        intro h0; simp only [Pi.zero_apply] at h0; linarith) (ae_iff.1 hZ_ae0)
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
  have hbennett : ∀ t ≥ 0,
      μ.real {ω | ∫ ω', Z ω' ∂μ + t ≤ Z ω} ≤ Real.exp (-ν * bennettRate (t / ν)) := by
    intro t ht
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp
    · rcases hν_nonneg.eq_or_lt with hν0 | hν_pos
      · rw [hnull_zero hν0.symm t ht_pos]; exact (Real.exp_pos _).le
      · let u := t / ν
        have hu_pos : 0 < u := div_pos ht_pos hν_pos
        let lam := Real.log (1 + u)
        have hlam_pos : 0 < lam := Real.log_pos (by linarith)
        have hset : {ω | ∫ ω', Z ω' ∂μ + t ≤ Z ω} = {ω | t ≤ Z ω - ∫ ω', Z ω' ∂μ} := by
          ext ω; change ∫ ω', Z ω' ∂μ + t ≤ Z ω ↔ t ≤ Z ω - ∫ ω', Z ω' ∂μ
          exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
        rw [hset]
        have htail := measureReal_ge_le_exp_of_log_mgf_upper (μ := μ)
          (Y := fun ω ↦ Z ω - ∫ ω', Z ω' ∂μ) (C := (n : ℝ) - ∫ ω', Z ω' ∂μ) (u := t)
          (hZ_meas.sub measurable_const) (fun ω ↦ sub_le_sub_right (hZ_le ω) _) hlam_pos
          (hmgf lam hlam_pos.le)
        refine htail.trans_eq (congrArg Real.exp ?_)
        have hmul : t = ν * u := (mul_div_cancel₀ t hν_pos.ne').symm
        have hdual := mul_sub_bennettPhi_log_one_add (u := u) (by linarith)
        rw [hmul]; dsimp only [lam]
        calc -(Real.log (1 + u) * (ν * u) - ν * bennettPhi (Real.log (1 + u)))
            = -ν * (Real.log (1 + u) * u - bennettPhi (Real.log (1 + u))) := by ring
          _ = -ν * bennettRate u := by rw [hdual]
          _ = -ν * bennettRate ((ν * u) / ν) := by rw [mul_div_cancel_left₀ u hν_pos.ne']
  have hcomp : ∀ t ≥ 0, 0 < ν →
      Real.exp (-ν * bennettRate (t / ν)) ≤ Real.exp (-(t ^ 2 / (2 * (ν + t / 3)))) := by
    intro t ht hν_pos
    have hrate := bernstein_rate_le_bennettRate (div_nonneg ht hν_pos.le)
    refine Real.exp_le_exp.mpr ?_
    have h1 : ν * ((t / ν) ^ 2 / (2 * (1 + (t / ν) / 3))) ≤ ν * bennettRate (t / ν) :=
      mul_le_mul_of_nonneg_left hrate hν_pos.le
    have halg : ν * ((t / ν) ^ 2 / (2 * (1 + (t / ν) / 3))) = t ^ 2 / (2 * (ν + t / 3)) := by
      have hden1 : 2 * (1 + (t / ν) / 3) ≠ 0 := by positivity
      have hden2 : 2 * (ν + t / 3) ≠ 0 := by positivity
      field_simp [hν_pos.ne', hden1, hden2]
    rw [halg] at h1; linarith
  refine ⟨hmgf, hbennett, fun t ht ↦ ?_, hcomp⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · rcases hν_nonneg.eq_or_lt with hν0 | hν_pos
    · rw [hnull_zero hν0.symm t ht_pos]; exact (Real.exp_pos _).le
    · exact (hbennett t ht).trans (hcomp t ht hν_pos)

/-- Specialization of `bousquet_mgf_and_tail_le` to identically distributed independent components
with common marginal distribution `D = μ.map (X i)`, expressing the wimpy variance as
`σ² = n * ⨆ j, ∫ x, (f j x) ^ 2 ∂D`. -/
theorem bousquet_tail_le_of_iid {Ω S ι : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Measure S} {n : ℕ} {X : Fin n → Ω → S}
    (hX : ∀ i, Measurable (X i)) (h_indep : iIndepFun X μ) (hiid : ∀ i, μ.map (X i) = D)
    [Countable ι] [Nonempty ι] {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j))
    (hmem : ∀ j, MemLp (f j) 2 D)
    (hσ_bddAbove : BddAbove (range fun j ↦ ∫ x, (f j x) ^ 2 ∂D))
    (hupper : ∀ j x, f j x ≤ 1) (hmean : ∀ j, ∫ x, f j x ∂D = 0) :
    let Z : Ω → ℝ := fun ω ↦ ⨆ j, ∑ i, f j (X i ω)
    let σsq : ℝ := (n : ℝ) * ⨆ j, ∫ x, (f j x) ^ 2 ∂D
    let ν : ℝ := 2 * ∫ ω, Z ω ∂μ + σsq
    (∀ lam ≥ 0,
      Real.log (∫ ω, Real.exp (lam * (Z ω - ∫ ω', Z ω' ∂μ)) ∂μ) ≤ ν * bennettPhi lam) ∧
      (∀ t ≥ 0,
        μ.real {ω | ∫ ω', Z ω' ∂μ + t ≤ Z ω} ≤ Real.exp (-ν * bennettRate (t / ν))) ∧
      (∀ t ≥ 0,
        μ.real {ω | ∫ ω', Z ω' ∂μ + t ≤ Z ω} ≤ Real.exp (-(t ^ 2 / (2 * (ν + t / 3))))) ∧
      (∀ t ≥ 0, 0 < ν →
        Real.exp (-ν * bennettRate (t / ν)) ≤ Real.exp (-(t ^ 2 / (2 * (ν + t / 3))))) := by
  have hmem' : ∀ j i, MemLp (fun ω ↦ f j (X i ω)) 2 μ := fun j i ↦ by
    change MemLp (f j ∘ X i) 2 μ
    rw [← memLp_map_measure_iff (by rw [hiid i]; exact (hf j).aestronglyMeasurable)
      (hX i).aemeasurable, hiid i]
    exact hmem j
  have hmean' : ∀ j i, ∫ ω, f j (X i ω) ∂μ = 0 := fun j i ↦ by
    rw [← integral_map (hX i).aemeasurable (hf j).aestronglyMeasurable, hiid i]; exact hmean j
  have hvar' : ∀ j i, ∫ ω, (f j (X i ω)) ^ 2 ∂μ = ∫ x, (f j x) ^ 2 ∂D := fun j i ↦ by
    rw [← integral_map (hX i).aemeasurable ((hf j).pow_const 2).aestronglyMeasurable, hiid i]
  have hσ_bdd' : BddAbove (range fun j ↦ ∑ i : Fin n, ∫ ω, (f j (X i ω)) ^ 2 ∂μ) := by
    obtain ⟨M, hM⟩ := hσ_bddAbove
    refine ⟨(n : ℝ) * M, ?_⟩
    rintro _ ⟨j, rfl⟩
    simp_rw [hvar', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hM ⟨j, rfl⟩) (Nat.cast_nonneg n)
  have hσ_eq : (⨆ j, ∑ i : Fin n, ∫ ω, (f j (X i ω)) ^ 2 ∂μ) =
      (n : ℝ) * ⨆ j, ∫ x, (f j x) ^ 2 ∂D := by
    simp_rw [hvar', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Real.mul_iSup_of_nonneg (Nat.cast_nonneg n)]
  simpa [hσ_eq] using bousquet_mgf_and_tail_le hX h_indep hf hmem' hσ_bdd' hupper hmean'

end

end Papers.arxiv_2310_10758
