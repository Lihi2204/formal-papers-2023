module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yin, Bayu Jayawardhana, Stephan Trenn,
   "Contraction analysis of time-varying DAE systems via auxiliary ODE systems",
   arXiv:2312.06180 (v1), https://arxiv.org/abs/2312.06180. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06180.VariationalEquivalence

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Auxiliary ODE Parameter Threshold, Weighted Jacobian Contraction, and Riccati Criterion

Formalizes Section III-B (Proposition III.3 `\label{proposition2}`, Theorem III.4
`\label{theorem1}`, and Remark III.5 `\label{remark2}` / `\label{ric}`) of Yin, Jayawardhana,
and Trenn (*Contraction analysis of time-varying DAE systems via auxiliary ODE systems*,
arXiv:2312.06180v1) under standard Lean axioms.

## Main declarations and source correspondence

* `ieeecolor.tex` (`arXiv:2312.06180v1`):
  - Proposition III.3 (`\label{proposition2}`, `\label{auxode11}`–`\label{auxode14}`, Footnote 2,
    lines 655–760) ↔ `variation_of_constants_isAuxiliaryODESolution`,
    `norm_l1LinearPropagator_symm_le_of_lower_bound`,
    `norm_l1LinearPropagator_le_of_variational_exp_stable`, `norm_alg_sens_comp_propagator_le`,
    `auxiliaryODE_exp_decay_of_variational_exp_stable`,
    `TimeVaryingDAE.not_isVariationalUGES_and_not_isContracting_of_auxiliaryODE_unstable`,
    `exam3DAE_auxiliaryODE_gamma_four_from_prop2`.
  - Total time derivatives (line 596) and Theorem III.4 (`\label{j1}`, lines 771–876) ↔
    `TimeVaryingDAE.totalDerivMatrix`, `TimeVaryingDAE.dJacGw`, `TimeVaryingDAE.dJacGz`,
    `TimeVaryingDAE.weightedAuxiliaryJacobianAt`,
    `TimeVaryingDAE.hasDerivAt_totalDerivMatrix_of_isSolution`,
    `TimeVaryingDAE.isVariationalUGES_of_weightedAuxiliaryJacobian_lpLogNorm_le`,
    `TimeVaryingDAE.isContracting_of_weightedAuxiliaryJacobian_lpLogNorm_le`,
    `TimeVaryingDAE.isContracting_of_lpLogNorm_weightedAuxiliaryJacobianAt_le`.
  - Remark III.5 (`\label{remark2}`, lines 891–911) ↔
    `hasDerivAt_transpose_mul_self`, `auxiliaryODEMatrix_transpose_eq`,
    `lpLogNorm_two_weightedAuxiliaryJacobian_le_iff_riccati`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2312_06180/Counterexamples.lean` for
the factor $\underline{c}^{-1}$ in line 737, initial-sensitivity factor $1 + K_0$ in Footnote 2,
two-time weight condition $\|M(t)^{-1}\|_q \|M(t_0)\|_q \le C_M$ in Theorem III.4, and negative
lower-block signs and factor $-2\beta P(t)$ in `\label{ric}`.
-/

public section

namespace Papers.arxiv_2312_06180

open Filter Function MeasureTheory Matrix Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Private continuity, calculus, and propagator helpers -/

private lemma hasDerivAt_linear_ext_left {k : Type*} [NormedAddCommGroup k] [NormedSpace ℝ k]
    {ξ : ℝ → k} {t₀ : ℝ} {d₀ : k} (hright : HasDerivWithinAt ξ d₀ (Ici t₀) t₀) :
    HasDerivAt (fun t ↦ if t₀ ≤ t then ξ t else ξ t₀ + (t - t₀) • d₀) d₀ t₀ := by
  let ξ_ext : ℝ → k := fun t ↦ if t₀ ≤ t then ξ t else ξ t₀ + (t - t₀) • d₀
  have h_r : HasDerivWithinAt ξ_ext d₀ (Ici t₀) t₀ :=
    hright.congr (fun t (ht : t₀ ≤ t) ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h)
      (ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h)
  have h_l : HasDerivWithinAt ξ_ext d₀ (Iic t₀) t₀ := by
    have hlin : HasDerivAt (fun t : ℝ ↦ ξ t₀ + (t - t₀) • d₀) d₀ t₀ := by
      simpa using (((hasDerivAt_id t₀).sub_const t₀).smul_const d₀).const_add (ξ t₀)
    refine hlin.hasDerivWithinAt.congr (fun t (ht : t ≤ t₀) ↦ ?_) (by simp [ξ_ext])
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp [ξ_ext]
    · exact ite_eq_right_iff.mpr fun h ↦ absurd hlt (not_lt.mpr h)
  have hu := h_r.union h_l; rwa [Ici_union_Iic, hasDerivWithinAt_univ] at hu

private lemma continuousOn_matrix_mulVec {α k l : Type*} [TopologicalSpace α] [Fintype l]
    {S : Set α} {M : α → Matrix k l ℝ} {v : α → l → ℝ}
    (hM : ContinuousOn M S) (hv : ContinuousOn v S) : ContinuousOn (fun t ↦ M t *ᵥ v t) S := by
  refine continuousOn_pi.mpr fun i ↦ ?_; simp only [mulVec, dotProduct]
  exact continuousOn_finsetSum Finset.univ fun j _ ↦
    (continuousOn_pi.mp (continuousOn_pi.mp hM i) j).mul (continuousOn_pi.mp hv j)

private lemma continuousOn_matrix_mul {α k l r : Type*} [TopologicalSpace α] [Fintype l]
    {S : Set α} {M : α → Matrix k l ℝ} {N : α → Matrix l r ℝ}
    (hM : ContinuousOn M S) (hN : ContinuousOn N S) : ContinuousOn (fun t ↦ M t * N t) S := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_; simp only [Matrix.mul_apply]
  exact continuousOn_finsetSum Finset.univ fun u _ ↦
    (continuousOn_pi.mp (continuousOn_pi.mp hM i) u).mul
      (continuousOn_pi.mp (continuousOn_pi.mp hN u) j)

private lemma continuousOn_inv_and_reducedVariationalMatrix {n m : Type*} [Fintype m]
    [DecidableEq m] {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {E : ℝ → Matrix m n ℝ}
    {F : ℝ → Matrix m m ℝ} {t₀ : ℝ} (hA : ContinuousOn A (Ici t₀)) (hB : ContinuousOn B (Ici t₀))
    (hE : ContinuousOn E (Ici t₀)) (hF : ContinuousOn F (Ici t₀))
    (hF_unit : ∀ t ≥ t₀, IsUnit (F t).det) :
    ContinuousOn (fun s ↦ (F s)⁻¹) (Ici t₀) ∧
    ContinuousOn (reducedVariationalMatrix A B E F) (Ici t₀) := by
  have hFinv : ContinuousOn (fun s ↦ (F s)⁻¹) (Ici t₀) := fun s hs ↦
    continuousWithinAt_matrix_inv (hF s hs) (hF_unit s hs)
  rw [reducedVariationalMatrix_def]
  exact ⟨hFinv, hA.sub (continuousOn_matrix_mul (continuousOn_matrix_mul hB hFinv) hE)⟩

private lemma meas_and_integrableOn_of_continuousOn_Icc {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    AEStronglyMeasurable f (volume.restrict (Icc a b)) ∧
    IntegrableOn (fun s ↦ ‖f s‖) (Icc a b) volume :=
  ⟨hf.aestronglyMeasurable (μ := volume) measurableSet_Icc,
    (continuous_norm.comp_continuousOn hf).integrableOn_compact (μ := volume) isCompact_Icc⟩

private lemma hasDerivAt_matrix_mul {k l r : Type*} [Finite k] [Fintype l] [Finite r]
    {M : ℝ → Matrix k l ℝ} {dM : Matrix k l ℝ} {N : ℝ → Matrix l r ℝ} {dN : Matrix l r ℝ}
    {t : ℝ} (hM : HasDerivAt M dM t) (hN : HasDerivAt N dN t) :
    HasDerivAt (fun s ↦ M s * N s) (dM * N t + M t * dN) t := by
  cases nonempty_fintype k; cases nonempty_fintype r
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  exact (HasDerivAt.fun_sum fun u _ ↦ (hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i) u).mul
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hN u) j)).congr_deriv
    (by simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib])

private lemma norm_intervalIntegral_le_of_exp_neg_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} {t₀ t M a : ℝ} (ht : t₀ ≤ t) (ha : 0 < a) (hM : 0 ≤ M)
    (hg_cont : ContinuousOn g (Icc t₀ t))
    (hg_le : ∀ s ∈ Icc t₀ t, ‖g s‖ ≤ M * Real.exp (-a * s)) :
    ‖∫ s in t₀..t, g s‖ ≤ M * (Real.exp (-a * t₀) / a) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun r ↦ -(Real.exp (-a * r) / a)) (Real.exp (-a * s)) s :=
    fun s ↦ ((((hasDerivAt_id' s).const_mul (-a)).congr_deriv (mul_one _)).exp.div_const
      a).neg.congr_deriv (by field_simp [ha.ne'])
  have hexp_int : (∫ s in t₀..t, Real.exp (-a * s)) ≤ Real.exp (-a * t₀) / a := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      (Continuous.intervalIntegrable (by fun_prop) t₀ t)]
    linarith [div_pos (Real.exp_pos (-a * t)) ha]
  refine ((intervalIntegral.norm_integral_le_integral_norm ht).trans
    (intervalIntegral.integral_mono_on ht
      ((continuous_norm.comp_continuousOn hg_cont).intervalIntegrable_of_Icc ht)
      (Continuous.intervalIntegrable (by fun_prop) t₀ t) hg_le)).trans ?_
  rw [intervalIntegral.integral_const_mul]; exact mul_le_mul_of_nonneg_left hexp_int hM

private lemma hasDerivWithinAt_l1LinearPropagator_Ici {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {A_clm : ℝ → E →L[ℝ] E} {t₀ r : ℝ}
    (hA_cont : ContinuousOn A_clm (Ici t₀)) (hr : t₀ ≤ r) :
    HasDerivWithinAt (fun s ↦ ODE.l1LinearPropagator A_clm s t₀)
      (A_clm r ∘L ODE.l1LinearPropagator A_clm r t₀) (Ici t₀) r := by
  let b := r + 1; have ht₀b : t₀ ≤ b := (by linarith); have hr_lt : r < b := (by linarith)
  have hA_icc : ContinuousOn A_clm (Icc t₀ b) := hA_cont.mono Icc_subset_Ici_self
  obtain ⟨hA_meas, hA_norm⟩ := meas_and_integrableOn_of_continuousOn_Icc hA_icc
  let U : ℝ → E →L[ℝ] E := fun s ↦ ODE.l1LinearPropagator A_clm s t₀
  have hU_cont : ContinuousOn U (Icc t₀ b) := by
    simpa only [uIcc_of_le ht₀b] using (ODE.absolutelyContinuousOnInterval_l1LinearPropagator
      ht₀b hA_meas hA_norm (left_mem_Icc.mpr ht₀b)).continuousOn
  let F : ℝ → E →L[ℝ] E := fun τ ↦ A_clm τ ∘L U τ
  have hF_cont : ContinuousOn F (Icc t₀ b) :=
    isBoundedBilinearMap_comp.continuous.comp_continuousOn (hA_icc.prodMk hU_cont)
  have hU_eq : ∀ u ∈ Icc t₀ b, U u = 1 + ∫ τ in t₀..u, F τ := by
    have hvol := ODE.l1LinearPropagator_eq_one_add_intervalIntegral
      (s := t₀) (t := b) (by rwa [uIcc_of_le ht₀b]) (by rwa [uIcc_of_le ht₀b])
    rwa [uIcc_of_le ht₀b] at hvol
  rcases eq_or_lt_of_le hr with rfl | hlt
  · have hmem_ge : Icc t₀ b ∈ 𝓝[≥] t₀ :=
      mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hr_lt, fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩
    have hftc := intervalIntegral.integral_hasDerivWithinAt_right (s := Ici t₀) (t := Ioi t₀)
      IntervalIntegrable.refl ⟨Ioo t₀ b, Ioo_mem_nhdsGT hr_lt,
        (hF_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
      ((hF_cont t₀ ⟨le_rfl, ht₀b⟩).mono_left
        ((nhdsWithin_mono t₀ Ioi_subset_Ici_self).trans (nhdsWithin_le_iff.mpr hmem_ge)))
    refine (((hasDerivWithinAt_const t₀ (Ici t₀) (1 : E →L[ℝ] E)).add hftc).congr_deriv
      (zero_add _)).congr_of_eventuallyEq ?_ (hU_eq t₀ ⟨le_rfl, ht₀b⟩)
    filter_upwards [hmem_ge] with u hu using hU_eq u hu
  · have hftc := intervalIntegral.integral_hasDerivAt_right
      ((hF_cont.mono (Icc_subset_Icc_right hr_lt.le)).intervalIntegrable_of_Icc hr)
      ⟨Ioo t₀ b, Ioo_mem_nhds hlt hr_lt,
        (hF_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
      (hF_cont.continuousAt (Icc_mem_nhds hlt hr_lt))
    refine ((((hasDerivAt_const r (1 : E →L[ℝ] E)).add hftc).congr_deriv
      (zero_add _)).congr_of_eventuallyEq ?_).hasDerivWithinAt
    filter_upwards [Ioo_mem_nhds hlt hr_lt] with u hu using hU_eq u (Ioo_subset_Icc_self hu)

private lemma continuousOn_l1LinearPropagator_symm_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {A_clm : ℝ → E →L[ℝ] E} {t₀ t : ℝ} (ht : t₀ ≤ t)
    (hA_icc : ContinuousOn A_clm (Icc t₀ t)) :
    ContinuousOn (fun s ↦ ODE.l1LinearPropagator A_clm t₀ s) (Icc t₀ t) := by
  obtain ⟨hA_meas, hA_norm⟩ := meas_and_integrableOn_of_continuousOn_Icc hA_icc
  let S : ℝ → E →L[ℝ] E := fun r ↦ ODE.l1LinearPropagator A_clm r t₀
  have hS_cont : ContinuousOn S (Icc t₀ t) := by
    simpa only [uIcc_of_le ht] using (ODE.absolutelyContinuousOnInterval_l1LinearPropagator
      ht hA_meas hA_norm (left_mem_Icc.mpr ht)).continuousOn
  let mkUnit : ∀ s ∈ Icc t₀ t, (E →L[ℝ] E)ˣ := fun s hs ↦
    ⟨S s, ODE.l1LinearPropagator A_clm t₀ s,
      ODE.l1LinearPropagator_comp_swap
        (hA_meas.mono_set (by rw [uIcc_comm, uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2))
        (hA_norm.mono_set (by rw [uIcc_comm, uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)),
      ODE.l1LinearPropagator_comp_swap
        (hA_meas.mono_set (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2))
        (hA_norm.mono_set (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2))⟩
  have hinv_cont : ContinuousOn (fun s ↦ Ring.inverse (S s)) (Icc t₀ t) := fun s hs ↦ by
    have hca : ContinuousAt Ring.inverse (S s) := NormedRing.inverse_continuousAt (mkUnit s hs)
    exact hca.comp_continuousWithinAt (hS_cont s hs)
  exact hinv_cont.congr fun s hs ↦ (Ring.inverse_unit (mkUnit s hs)).symm

private lemma variation_of_constants_factored
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {E : ℝ → Matrix m n ℝ} {F : ℝ → Matrix m m ℝ} {dE : ℝ → Matrix m n ℝ} {dF : ℝ → Matrix m m ℝ}
    {γ t₀ t : ℝ} {ξ_γ : ℝ → n → ℝ} {ν_γ : ℝ → m → ℝ}
    (hA_cont : ContinuousOn A (Ici t₀)) (hB_cont : ContinuousOn B (Ici t₀))
    (hE_cont : ContinuousOn E (Ici t₀)) (hF_cont : ContinuousOn F (Ici t₀))
    (hF_unit : ∀ s ≥ t₀, IsUnit (F s).det)
    (hdE : ∀ s ≥ t₀, HasDerivAt E (dE s) s) (hdF : ∀ s ≥ t₀, HasDerivAt F (dF s) s)
    (hsol : IsAuxiliaryODESolution A B E F dE dF γ t₀ ξ_γ ν_γ) (ht : t₀ ≤ t) :
    let A_clm := fun s ↦ Matrix.toLpCLM p (reducedVariationalMatrix A B E F s)
    let Φ := ODE.l1LinearPropagator A_clm
    let q₀ : m → ℝ := E t₀ *ᵥ ξ_γ t₀ + F t₀ *ᵥ ν_γ t₀
    let b := fun s ↦ Real.exp (-γ * (s - t₀)) • WithLp.toLp p ((B s * (F s)⁻¹) *ᵥ q₀)
    ContinuousOn (fun s ↦ Φ t₀ s (b s)) (Icc t₀ t) ∧
    WithLp.toLp p (ξ_γ t) = Φ t t₀ (WithLp.toLp p (ξ_γ t₀) + ∫ s in t₀..t, Φ t₀ s (b s)) := by
  intro A_clm Φ q₀ b
  obtain ⟨hFinv_cont, hAred_cont⟩ :=
    continuousOn_inv_and_reducedVariationalMatrix hA_cont hB_cont hE_cont hF_cont hF_unit
  have hAclm_ici : ContinuousOn A_clm (Ici t₀) :=
    (Matrix.continuous_toLpCLM p).comp_continuousOn hAred_cont
  have hA_icc : ContinuousOn A_clm (Icc t₀ t) := hAclm_ici.mono Icc_subset_Ici_self
  obtain ⟨hA_meas, hA_norm⟩ := meas_and_integrableOn_of_continuousOn_Icc hA_icc
  let e_lp := (PiLp.continuousLinearEquiv p ℝ (fun _ : n ↦ ℝ)).symm
  have hb_cont : ContinuousOn b (Icc t₀ t) :=
    (Continuous.continuousOn (by fun_prop : Continuous fun s ↦ Real.exp (-γ * (s - t₀)))).smul
      (e_lp.continuous.comp_continuousOn (continuousOn_matrix_mulVec
        ((continuousOn_matrix_mul hB_cont hFinv_cont).mono Icc_subset_Ici_self)
        continuousOn_const))
  let g : ℝ → WithLp p (n → ℝ) := fun s ↦ Φ t₀ s (b s)
  have hg_cont : ContinuousOn g (Icc t₀ t) :=
    isBoundedBilinearMap_apply.continuous.comp_continuousOn
      ((continuousOn_l1LinearPropagator_symm_Icc ht hA_icc).prodMk hb_cont)
  refine ⟨hg_cont, ?_⟩
  rcases eq_or_lt_of_le ht with rfl | _
  · simp [Φ, ODE.l1LinearPropagator_self]
  let S : ℝ → WithLp p (n → ℝ) →L[ℝ] WithLp p (n → ℝ) := fun r ↦ Φ r t₀
  have hS_cont : ContinuousOn S (Icc t₀ t) := by
    simpa only [uIcc_of_le ht] using (ODE.absolutelyContinuousOnInterval_l1LinearPropagator
      ht hA_meas hA_norm (left_mem_Icc.mpr ht)).continuousOn
  let I : ℝ → WithLp p (n → ℝ) := fun r ↦ WithLp.toLp p (ξ_γ t₀) + ∫ s in t₀..r, g s
  have hI_cont : ContinuousOn I (Icc t₀ t) := continuousOn_const.add (by
    simpa only [uIcc_of_le ht] using
      (IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral'
        (hg_cont.intervalIntegrable_of_Icc ht)
        (by rw [uIcc_of_le ht]; exact left_mem_Icc.mpr ht)).continuousOn)
  have hI_deriv : ∀ r ∈ Ioo t₀ t, HasDerivAt I (g r) r := fun r hr ↦ by
    have hftc := intervalIntegral.integral_hasDerivAt_right
      ((hg_cont.mono (Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le)
      ⟨Ioo t₀ t, Ioo_mem_nhds hr.1 hr.2,
        (hg_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
      (hg_cont.continuousAt (Icc_mem_nhds hr.1 hr.2))
    exact ((hasDerivAt_const r (WithLp.toLp p (ξ_γ t₀))).add hftc).congr_deriv (zero_add _)
  let w : ℝ → WithLp p (n → ℝ) := fun r ↦ S r (I r)
  have hw_cont : ContinuousOn w (Icc t₀ t) :=
    isBoundedBilinearMap_apply.continuous.comp_continuousOn (hS_cont.prodMk hI_cont)
  have hw_deriv : ∀ r ∈ Ioo t₀ t, HasDerivAt w (A_clm r (w r) + b r) r := fun r hr ↦ by
    have hSr : HasDerivAt S (A_clm r ∘L S r) r :=
      (hasDerivWithinAt_l1LinearPropagator_Ici hAclm_ici hr.1.le).hasDerivAt (Ici_mem_nhds hr.1)
    refine (hSr.clm_apply (hI_deriv r hr)).congr_deriv ?_
    have hsub_r : uIcc r t₀ ⊆ Icc t₀ t := by
      rw [uIcc_comm, uIcc_of_le hr.1.le]; exact Icc_subset_Icc_right hr.2.le
    have hSr_cancel : S r (g r) = b r := by
      simpa [S, Φ, g] using congrArg (fun L ↦ L (b r)) (ODE.l1LinearPropagator_comp_swap
        (A := A_clm) (s := r) (t := t₀) (hA_meas.mono_set hsub_r) (hA_norm.mono_set hsub_r))
    simp [w, hSr_cancel]
  let x : ℝ → WithLp p (n → ℝ) := fun r ↦ WithLp.toLp p (ξ_γ r)
  have hx_deriv : ∀ r ≥ t₀, HasDerivAt x (A_clm r (x r) + b r) r := fun r hr ↦ by
    have hred := hasDerivAt_reduced_add_residual_of_isAuxiliaryODESolution hF_unit hsol r hr
    have hres := residual_eq_exp_smul_of_isAuxiliaryODESolution hF_unit hdE hdF hsol r hr
    have hrhs : reducedVariationalMatrix A B E F r *ᵥ ξ_γ r +
        (B r * (F r)⁻¹) *ᵥ (E r *ᵥ ξ_γ r + F r *ᵥ ν_γ r) =
        reducedVariationalMatrix A B E F r *ᵥ ξ_γ r +
          Real.exp (-γ * (r - t₀)) • ((B r * (F r)⁻¹) *ᵥ q₀) := by rw [hres, mulVec_smul]
    exact (e_lp.hasFDerivAt.comp_hasDerivAt r (hrhs ▸ hred)).congr_deriv (by
      ext i; simp only [A_clm, x, b, e_lp, Matrix.toLpCLM_apply, Pi.add_apply, Pi.smul_apply,
        WithLp.ofLp_add, WithLp.ofLp_smul]; rfl)
  let δ : ℝ → WithLp p (n → ℝ) := fun r ↦ x r - w r
  have hδ_cont : ContinuousOn δ (Icc t₀ t) :=
    (show ContinuousOn x (Icc t₀ t) from fun r hr ↦
      (hx_deriv r hr.1).continuousAt.continuousWithinAt).sub hw_cont
  have hδ'_cont : ContinuousOn (fun r ↦ A_clm r (δ r)) (Icc t₀ t) :=
    isBoundedBilinearMap_apply.continuous.comp_continuousOn (hA_icc.prodMk hδ_cont)
  have hδ_deriv_oo : ∀ r ∈ Ioo t₀ t, HasDerivAt δ (A_clm r (δ r)) r := fun r hr ↦
    ((hx_deriv r hr.1.le).sub (hw_deriv r hr)).congr_deriv (by simp [δ, map_sub])
  have hδ_ac : AbsolutelyContinuousOnInterval δ t₀ t :=
    ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable (s := ∅)
      (by simpa only [uIcc_of_le ht] using hδ_cont) countable_empty
      (fun r hr ↦ hδ_deriv_oo r (by simpa only [min_eq_left ht, max_eq_right ht, sdiff_empty]
        using hr))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
        (hδ'_cont.integrableOn_compact isCompact_Icc))
  have hδ_ae : ∀ᵐ r ∂volume.restrict (uIcc t₀ t), HasDerivAt δ (A_clm r (δ r)) r := by
    rw [uIcc_of_le ht]
    have hae_oo : ∀ᵐ r ∂volume.restrict (Ioo t₀ t), HasDerivAt δ (A_clm r (δ r)) r := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using hδ_deriv_oo r hr
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hae_oo
  have hδ_eq := ODE.eq_l1LinearPropagator_apply_of_ae_hasDerivAt
    (by rwa [uIcc_of_le ht]) (by rwa [uIcc_of_le ht]) hδ_ac hδ_ae
  rw [show δ t₀ = 0 from by simp [δ, x, w, S, I, Φ, ODE.l1LinearPropagator_self], map_zero]
    at hδ_eq
  exact sub_eq_zero.mp hδ_eq

private lemma norm_sumElim_propagator_alg_sens_le
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {E : ℝ → Matrix m n ℝ} {F : ℝ → Matrix m m ℝ} {t₀ c' α' K₀ : ℝ}
    (hA_cont : ContinuousOn A (Ici t₀)) (hB_cont : ContinuousOn B (Ici t₀))
    (hE_cont : ContinuousOn E (Ici t₀)) (hF_cont : ContinuousOn F (Ici t₀))
    (hF_unit : ∀ t ≥ t₀, IsUnit (F t).det) (hc' : 0 < c')
    (hK₀_bd : ‖LinearMap.toContinuousLinearMap (Matrix.toLpLin p p ((F t₀)⁻¹ * E t₀))‖ ≤ K₀)
    (hvar_stable : ∀ ξ ν, IsVariationalDAESolution A B E F t₀ ξ ν → ∀ t ≥ t₀,
      ‖WithLp.toLp p (Sum.elim (ξ t) (ν t))‖ ≤
        c' * Real.exp (-α' * t) * ‖WithLp.toLp p (Sum.elim (ξ t₀) (ν t₀))‖)
    {t : ℝ} (ht : t ≥ t₀) (x : WithLp p (n → ℝ)) :
    let A_clm := fun s ↦ Matrix.toLpCLM p (reducedVariationalMatrix A B E F s)
    let ξ_t := (ODE.l1LinearPropagator A_clm t t₀ x).ofLp
    ‖WithLp.toLp p (Sum.elim ξ_t (-((F t)⁻¹ * E t) *ᵥ ξ_t))‖ ≤
      c' * (1 + K₀) * Real.exp (-α' * t) * ‖x‖ := by
  intro A_clm ξ_t
  obtain ⟨_, hAred_cont⟩ :=
    continuousOn_inv_and_reducedVariationalMatrix hA_cont hB_cont hE_cont hF_cont hF_unit
  have hAclm_cont : ContinuousOn A_clm (Ici t₀) :=
    (Matrix.continuous_toLpCLM p).comp_continuousOn hAred_cont
  let ev := (PiLp.continuousLinearEquiv p ℝ (fun _ : n ↦ ℝ)).toContinuousLinearMap
  let ξ_raw : ℝ → n → ℝ := fun r ↦ (ODE.l1LinearPropagator A_clm r t₀ x).ofLp
  let d₀ : n → ℝ := reducedVariationalMatrix A B E F t₀ *ᵥ ξ_raw t₀
  let ξ : ℝ → n → ℝ := fun r ↦ if t₀ ≤ r then ξ_raw r else ξ_raw t₀ + (r - t₀) • d₀
  let ν : ℝ → m → ℝ := fun r ↦ -((F r)⁻¹ * E r) *ᵥ ξ r
  have hξ_ici : ∀ r ≥ t₀, ξ r = ξ_raw r := fun r hr ↦ ite_eq_left_iff.mpr fun h ↦ absurd hr h
  have hsol : IsVariationalDAESolution A B E F t₀ ξ ν := by
    rw [isVariationalDAESolution_iff]; intro r hr
    have hprop_x := (ContinuousLinearMap.apply ℝ (WithLp p (n → ℝ)) x).hasFDerivAt
      |>.comp_hasDerivWithinAt r (hasDerivWithinAt_l1LinearPropagator_Ici hAclm_cont hr)
    have hraw_within : HasDerivWithinAt ξ_raw
        (reducedVariationalMatrix A B E F r *ᵥ ξ_raw r) (Ici t₀) r :=
      (ev.hasFDerivAt.comp_hasDerivWithinAt r hprop_x).congr_deriv (by
        ext i; simp [ev, A_clm, ξ_raw, sub_mulVec])
    have hξ_deriv : HasDerivAt ξ (reducedVariationalMatrix A B E F r *ᵥ ξ r) r := by
      rcases eq_or_lt_of_le hr with rfl | hlt
      · simpa only [ξ, d₀, hξ_ici t₀ le_rfl] using hasDerivAt_linear_ext_left hraw_within
      · have h_open := (hraw_within.mono Ioi_subset_Ici_self).congr
          (fun s (hs : t₀ < s) ↦ hξ_ici s hs.le) (hξ_ici r hr)
        rw [← hξ_ici r hr] at h_open; exact h_open.hasDerivAt (Ioi_mem_nhds hlt)
    refine ⟨hξ_deriv.congr_deriv ?_, ?_⟩
    · dsimp only [ν]; rw [reducedVariationalMatrix_apply, sub_mulVec, neg_mulVec, mulVec_neg,
        mulVec_mulVec, Matrix.mul_assoc, sub_eq_add_neg]
    · dsimp only [ν]; rw [neg_mulVec, mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc,
        mul_nonsing_inv _ (hF_unit r hr), Matrix.one_mul, add_neg_cancel]
  have hinit_le : ‖WithLp.toLp p (Sum.elim (ξ t₀) (ν t₀))‖ ≤ (1 + K₀) * ‖x‖ := by
    have hξ0 : WithLp.toLp p (ξ t₀) = x := by
      ext i; simp [hξ_ici t₀ le_rfl, ξ_raw, ODE.l1LinearPropagator_self]
    let S₀ := LinearMap.toContinuousLinearMap (Matrix.toLpLin p p ((F t₀)⁻¹ * E t₀))
    have hν0 : ‖WithLp.toLp p (ν t₀)‖ ≤ K₀ * ‖x‖ := by
      rw [show WithLp.toLp p (ν t₀) = -S₀ x from by ext j; simp [S₀, ν, ← hξ0, neg_mulVec],
        norm_neg]
      exact (S₀.le_opNorm x).trans (mul_le_mul_of_nonneg_right hK₀_bd (norm_nonneg x))
    have hsum := norm_toLp_sumElim_le_add p (ξ t₀) (ν t₀); rw [hξ0] at hsum; linarith
  rw [show WithLp.toLp p (Sum.elim ξ_t (-((F t)⁻¹ * E t) *ᵥ ξ_t)) =
      WithLp.toLp p (Sum.elim (ξ t) (ν t)) from by simp only [ν, hξ_ici t ht, ξ_raw, ξ_t]]
  exact (hvar_stable ξ ν hsol t ht).trans
    ((mul_le_mul_of_nonneg_left hinit_le (mul_nonneg hc'.le (Real.exp_nonneg _))).trans_eq
      (by ring))

/-! ### 1. Proposition III.3: Parameter Lower Bound for Auxiliary ODE -/

/-- **Backward propagator norm bound from forward lower exponential bound**. -/
theorem norm_l1LinearPropagator_symm_le_of_lower_bound {n : Type*} [Fintype n]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {A_clm : ℝ → WithLp p (n → ℝ) →L[ℝ] WithLp p (n → ℝ)}
    {s t c_low α_bar : ℝ} (hst : s ≤ t) (hc_low : 0 < c_low)
    (hA_meas : AEStronglyMeasurable A_clm (volume.restrict (Icc s t)))
    (hA_norm : IntegrableOn (fun τ ↦ ‖A_clm τ‖) (Icc s t))
    (hlow : ∀ v : WithLp p (n → ℝ),
      c_low * Real.exp (-α_bar * (t - s)) * ‖v‖ ≤ ‖ODE.l1LinearPropagator A_clm t s v‖) :
    ‖ODE.l1LinearPropagator A_clm s t‖ ≤ c_low⁻¹ * Real.exp (α_bar * (t - s)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  let v := ODE.l1LinearPropagator A_clm s t w
  have hv_back : ODE.l1LinearPropagator A_clm t s v = w := by
    have hc := congrArg (fun L ↦ L w) (ODE.l1LinearPropagator_comp_swap (A := A_clm) (s := t)
      (t := s) (by rwa [uIcc_comm, uIcc_of_le hst]) (by rwa [uIcc_comm, uIcc_of_le hst]))
    simpa [v] using hc
  have h1 := hlow v; rw [hv_back] at h1
  have hmul := mul_le_mul_of_nonneg_left h1
    (show 0 ≤ c_low⁻¹ * Real.exp (α_bar * (t - s)) by positivity)
  have hcancel : c_low⁻¹ * Real.exp (α_bar * (t - s)) *
      (c_low * Real.exp (-α_bar * (t - s)) * ‖v‖) = ‖v‖ := by
    rw [show c_low⁻¹ * Real.exp (α_bar * (t - s)) * (c_low * Real.exp (-α_bar * (t - s)) * ‖v‖) =
        (c_low⁻¹ * c_low) *
          (Real.exp (α_bar * (t - s)) * Real.exp (-α_bar * (t - s))) * ‖v‖ by ring,
      inv_mul_cancel₀ hc_low.ne', ← Real.exp_add,
      show α_bar * (t - s) + -α_bar * (t - s) = 0 by ring, Real.exp_zero, mul_one, one_mul]
  linarith

section Proposition3
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **Variation-of-constants representation for the auxiliary ODE**. -/
theorem variation_of_constants_isAuxiliaryODESolution (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {E : ℝ → Matrix m n ℝ} {F : ℝ → Matrix m m ℝ}
    {dE : ℝ → Matrix m n ℝ} {dF : ℝ → Matrix m m ℝ} {γ t₀ : ℝ} {ξ_γ : ℝ → n → ℝ} {ν_γ : ℝ → m → ℝ}
    (hA_cont : ContinuousOn A (Ici t₀)) (hB_cont : ContinuousOn B (Ici t₀))
    (hE_cont : ContinuousOn E (Ici t₀)) (hF_cont : ContinuousOn F (Ici t₀))
    (hF_unit : ∀ t ≥ t₀, IsUnit (F t).det)
    (hdE : ∀ t ≥ t₀, HasDerivAt E (dE t) t) (hdF : ∀ t ≥ t₀, HasDerivAt F (dF t) t)
    (hsol : IsAuxiliaryODESolution A B E F dE dF γ t₀ ξ_γ ν_γ) :
    let A_clm : ℝ → WithLp p (n → ℝ) →L[ℝ] WithLp p (n → ℝ) :=
      fun s ↦ Matrix.toLpCLM p (reducedVariationalMatrix A B E F s)
    let Φ := ODE.l1LinearPropagator A_clm
    let q₀ : m → ℝ := E t₀ *ᵥ ξ_γ t₀ + F t₀ *ᵥ ν_γ t₀
    ∀ t ≥ t₀, WithLp.toLp p (ξ_γ t) = Φ t t₀ (WithLp.toLp p (ξ_γ t₀)) +
      ∫ s in t₀..t, Φ t s (Real.exp (-γ * (s - t₀)) • WithLp.toLp p ((B s * (F s)⁻¹) *ᵥ q₀)) := by
  intro A_clm Φ q₀ t ht
  obtain ⟨hg_cont, hfac⟩ := variation_of_constants_factored p hA_cont hB_cont hE_cont hF_cont
    hF_unit hdE hdF hsol ht
  let b := fun s ↦ Real.exp (-γ * (s - t₀)) • WithLp.toLp p ((B s * (F s)⁻¹) *ᵥ q₀)
  change ContinuousOn (fun s ↦ Φ t₀ s (b s)) (Icc t₀ t) at hg_cont
  change WithLp.toLp p (ξ_γ t) = Φ t t₀ (WithLp.toLp p (ξ_γ t₀) + ∫ s in t₀..t, Φ t₀ s (b s))
    at hfac
  obtain ⟨_, hAred_cont⟩ :=
    continuousOn_inv_and_reducedVariationalMatrix hA_cont hB_cont hE_cont hF_cont hF_unit
  obtain ⟨hA_meas, hA_norm⟩ := meas_and_integrableOn_of_continuousOn_Icc
    ((Matrix.continuous_toLpCLM p).comp_continuousOn (hAred_cont.mono Icc_subset_Ici_self))
  rw [hfac, map_add, ← (Φ t t₀).intervalIntegral_comp_comm (hg_cont.intervalIntegrable_of_Icc ht)]
  congr 1; exact intervalIntegral.integral_congr fun s hs ↦ congrArg (fun L ↦ L (b s))
    (ODE.l1LinearPropagator_comp ht hA_meas hA_norm (uIcc_of_le ht ▸ hs)
      (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht))

/-- **Reduced variational propagator bound from variational DAE exponential stability**. -/
theorem norm_l1LinearPropagator_le_of_variational_exp_stable (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {E : ℝ → Matrix m n ℝ} {F : ℝ → Matrix m m ℝ}
    {t₀ c' α' K₀ : ℝ} (hA_cont : ContinuousOn A (Ici t₀)) (hB_cont : ContinuousOn B (Ici t₀))
    (hE_cont : ContinuousOn E (Ici t₀)) (hF_cont : ContinuousOn F (Ici t₀))
    (hF_unit : ∀ t ≥ t₀, IsUnit (F t).det) (hc' : 0 < c') (hK₀ : 0 ≤ K₀)
    (hK₀_bd : ‖LinearMap.toContinuousLinearMap (Matrix.toLpLin p p ((F t₀)⁻¹ * E t₀))‖ ≤ K₀)
    (hvar_stable : ∀ ξ ν, IsVariationalDAESolution A B E F t₀ ξ ν → ∀ t ≥ t₀,
      ‖WithLp.toLp p (Sum.elim (ξ t) (ν t))‖ ≤
        c' * Real.exp (-α' * t) * ‖WithLp.toLp p (Sum.elim (ξ t₀) (ν t₀))‖) :
    let A_clm : ℝ → WithLp p (n → ℝ) →L[ℝ] WithLp p (n → ℝ) :=
      fun s ↦ Matrix.toLpCLM p (reducedVariationalMatrix A B E F s)
    ∀ t ≥ t₀, ‖ODE.l1LinearPropagator A_clm t t₀‖ ≤ c' * (1 + K₀) * Real.exp (-α' * t) := by
  intro A_clm t ht; refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  exact (norm_toLp_left_le_norm_toLp_sumElim p (ODE.l1LinearPropagator A_clm t t₀ x).ofLp _).trans
    (norm_sumElim_propagator_alg_sens_le p hA_cont hB_cont hE_cont hF_cont hF_unit
      hc' hK₀_bd hvar_stable ht x)

/-- **Algebraic sensitivity propagator bound from variational DAE exponential stability**. -/
theorem norm_alg_sens_comp_propagator_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {E : ℝ → Matrix m n ℝ} {F : ℝ → Matrix m m ℝ}
    {t₀ c' α' K₀ : ℝ} (hA_cont : ContinuousOn A (Ici t₀)) (hB_cont : ContinuousOn B (Ici t₀))
    (hE_cont : ContinuousOn E (Ici t₀)) (hF_cont : ContinuousOn F (Ici t₀))
    (hF_unit : ∀ t ≥ t₀, IsUnit (F t).det) (hc' : 0 < c') (hK₀ : 0 ≤ K₀)
    (hK₀_bd : ‖LinearMap.toContinuousLinearMap (Matrix.toLpLin p p ((F t₀)⁻¹ * E t₀))‖ ≤ K₀)
    (hvar_stable : ∀ ξ ν, IsVariationalDAESolution A B E F t₀ ξ ν → ∀ t ≥ t₀,
      ‖WithLp.toLp p (Sum.elim (ξ t) (ν t))‖ ≤
        c' * Real.exp (-α' * t) * ‖WithLp.toLp p (Sum.elim (ξ t₀) (ν t₀))‖) :
    let A_clm : ℝ → WithLp p (n → ℝ) →L[ℝ] WithLp p (n → ℝ) :=
      fun s ↦ Matrix.toLpCLM p (reducedVariationalMatrix A B E F s)
    ∀ t ≥ t₀, ‖LinearMap.toContinuousLinearMap (Matrix.toLpLin p p ((F t)⁻¹ * E t)) ∘L
      ODE.l1LinearPropagator A_clm t t₀‖ ≤ c' * (1 + K₀) * Real.exp (-α' * t) := by
  intro A_clm t ht; refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hbd := norm_sumElim_propagator_alg_sens_le p hA_cont hB_cont hE_cont hF_cont hF_unit
    hc' hK₀_bd hvar_stable ht x
  dsimp only at hbd; let ξ_t := (ODE.l1LinearPropagator A_clm t t₀ x).ofLp
  rw [show (LinearMap.toContinuousLinearMap (Matrix.toLpLin p p ((F t)⁻¹ * E t)) ∘L
      ODE.l1LinearPropagator A_clm t t₀) x = -WithLp.toLp p (-((F t)⁻¹ * E t) *ᵥ ξ_t) from by
    ext j; simp [ξ_t, neg_mulVec], norm_neg]
  exact (norm_toLp_right_le_norm_toLp_sumElim p ξ_t _).trans hbd

/-- **Parameter threshold for exponential stability of the auxiliary ODE**: under two-sided
reduced propagator bounds ($0 < \underline{\alpha} \le \overline{\alpha}$), growth bounds
$\|B(t)\|_p \le k_f e^{l_f t}$ and $\|F(t)^{-1}\|_p \le k_g e^{l_g t}$, variational DAE decay at
rate $\alpha'$, and $\gamma > \max\{l_g, l_g + l_f\} + \overline{\alpha}$, every auxiliary ODE
solution satisfies $\xi_\gamma(t) \to 0$ at rate $\underline{\alpha}$ and full-state decay at rate
$\alpha'$. -/
theorem auxiliaryODE_exp_decay_of_variational_exp_stable [Nonempty n] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {E : ℝ → Matrix m n ℝ} {F : ℝ → Matrix m m ℝ}
    {dE : ℝ → Matrix m n ℝ} {dF : ℝ → Matrix m m ℝ}
    {t₀ c_low c_high α_low α_high k_f k_g l_f l_g c' α' γ : ℝ}
    (hA_cont : ContinuousOn A (Ici t₀)) (hB_cont : ContinuousOn B (Ici t₀))
    (hE_cont : ContinuousOn E (Ici t₀)) (hF_cont : ContinuousOn F (Ici t₀))
    (hF_unit : ∀ t ≥ t₀, IsUnit (F t).det)
    (hdE : ∀ t ≥ t₀, HasDerivAt E (dE t) t) (hdF : ∀ t ≥ t₀, HasDerivAt F (dF t) t)
    (hc_low : 0 < c_low) (hc_high : 0 < c_high) (hα_low : 0 < α_low) (hα_lh : α_low ≤ α_high)
    (hk_f : 0 < k_f) (hk_g : 0 < k_g) (hc' : 0 < c')
    (hprop_bounds :
      let A_clm : ℝ → WithLp p (n → ℝ) →L[ℝ] WithLp p (n → ℝ) :=
        fun s ↦ Matrix.toLpCLM p (reducedVariationalMatrix A B E F s)
      ∀ s ≥ t₀, ∀ t ≥ s, ∀ v : WithLp p (n → ℝ),
        c_low * Real.exp (-α_high * (t - s)) * ‖v‖ ≤ ‖ODE.l1LinearPropagator A_clm t s v‖ ∧
        ‖ODE.l1LinearPropagator A_clm t s v‖ ≤ c_high * Real.exp (-α_low * (t - s)) * ‖v‖)
    (hB_bound : ∀ t ≥ t₀,
      ‖LinearMap.toContinuousLinearMap (Matrix.toLpLin p p (B t))‖ ≤ k_f * Real.exp (l_f * t))
    (hFinv_bound : ∀ t ≥ t₀, ‖Matrix.toLpCLM p (F t)⁻¹‖ ≤ k_g * Real.exp (l_g * t))
    (hvar_stable : ∀ ξ ν, IsVariationalDAESolution A B E F t₀ ξ ν → ∀ t ≥ t₀,
      ‖WithLp.toLp p (Sum.elim (ξ t) (ν t))‖ ≤
        c' * Real.exp (-α' * t) * ‖WithLp.toLp p (Sum.elim (ξ t₀) (ν t₀))‖)
    (hγ : max l_g (l_g + l_f) + α_high < γ) :
    ∃ C > 0, ∀ ξ_γ ν_γ, IsAuxiliaryODESolution A B E F dE dF γ t₀ ξ_γ ν_γ →
      Tendsto (fun t ↦ WithLp.toLp p (ξ_γ t)) atTop (𝓝 0) ∧
      ∀ t ≥ t₀,
        ‖WithLp.toLp p (ξ_γ t)‖ ≤
          C * Real.exp (-α_low * (t - t₀)) * ‖WithLp.toLp p (Sum.elim (ξ_γ t₀) (ν_γ t₀))‖ ∧
        ‖WithLp.toLp p (Sum.elim (ξ_γ t) (ν_γ t))‖ ≤
          C * Real.exp (-α' * t) * ‖WithLp.toLp p (Sum.elim (ξ_γ t₀) (ν_γ t₀))‖ := by
  let A_clm := fun s ↦ Matrix.toLpCLM p (reducedVariationalMatrix A B E F s)
  let Φ := ODE.l1LinearPropagator A_clm
  obtain ⟨_, hAred_cont⟩ :=
    continuousOn_inv_and_reducedVariationalMatrix hA_cont hB_cont hE_cont hF_cont hF_unit
  let E₀_clm := LinearMap.toContinuousLinearMap (Matrix.toLpLin p p (E t₀))
  let K_EF := ‖E₀_clm‖ + ‖Matrix.toLpCLM p (F t₀)‖
  let K₀ := ‖LinearMap.toContinuousLinearMap (Matrix.toLpLin p p ((F t₀)⁻¹ * E t₀))‖
  have htop_prop := norm_l1LinearPropagator_le_of_variational_exp_stable p hA_cont hB_cont
    hE_cont hF_cont hF_unit hc' (norm_nonneg _) le_rfl hvar_stable
  have hsens_prop := norm_alg_sens_comp_propagator_le p hA_cont hB_cont hE_cont hF_cont hF_unit
    hc' (norm_nonneg _) le_rfl hvar_stable
  have hα'_le_high : α' ≤ α_high := by
    obtain ⟨i₀⟩ := ‹Nonempty n›
    let v : WithLp p (n → ℝ) := WithLp.toLp p (Pi.single i₀ (1 : ℝ))
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun h ↦ by
      have hi := congrArg (fun u : WithLp p (n → ℝ) ↦ u.ofLp i₀) h; simp [v] at hi
    let M₀ := c_low⁻¹ * (c' * (1 + K₀)) * Real.exp (-α_high * t₀)
    have hM₀_pos : 0 < M₀ := by positivity
    by_contra! hgt
    let δ := α' - α_high; have hδ_pos : 0 < δ := sub_pos.mpr hgt
    let T := max t₀ ((Real.log M₀ + 1) / δ); have hT_ge : t₀ ≤ T := le_max_left _ _
    have hmul := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_right ((hprop_bounds t₀ le_rfl T
      hT_ge v).1.trans (((Φ T t₀).le_opNorm v).trans (mul_le_mul_of_nonneg_right
        (htop_prop T hT_ge) (norm_nonneg v)))) hv_pos)
      (show 0 ≤ c_low⁻¹ * Real.exp (α_high * (T - t₀)) by positivity)
    have hlhs_one : c_low⁻¹ * Real.exp (α_high * (T - t₀)) *
        (c_low * Real.exp (-α_high * (T - t₀))) = 1 := by
      rw [show c_low⁻¹ * Real.exp (α_high * (T - t₀)) *
          (c_low * Real.exp (-α_high * (T - t₀))) = (c_low⁻¹ * c_low) *
          (Real.exp (α_high * (T - t₀)) * Real.exp (-α_high * (T - t₀))) by ring,
        inv_mul_cancel₀ hc_low.ne', ← Real.exp_add,
        show α_high * (T - t₀) + -α_high * (T - t₀) = 0 by ring, Real.exp_zero, mul_one]
    have hrhs_M : c_low⁻¹ * Real.exp (α_high * (T - t₀)) *
        (c' * (1 + K₀) * Real.exp (-α' * T)) = Real.exp (-δ * T) * M₀ := by
      dsimp only [M₀, δ]
      have hexp_eq : Real.exp (α_high * (T - t₀)) * Real.exp (-α' * T) =
          Real.exp (-(α' - α_high) * T) * Real.exp (-α_high * t₀) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      linear_combination c_low⁻¹ * (c' * (1 + K₀)) * hexp_eq
    rw [hlhs_one, hrhs_M] at hmul
    have hlog_le : -Real.log M₀ ≤ -δ * T := by
      rw [← Real.log_inv]; exact (Real.log_le_iff_le_exp (inv_pos.mpr hM₀_pos)).mpr
        ((inv_le_iff_one_le_mul₀ hM₀_pos).mpr hmul)
    have hδT_ge : Real.log M₀ + 1 ≤ δ * T := by
      have := mul_le_mul_of_nonneg_left (le_max_right t₀ ((Real.log M₀ + 1) / δ)) hδ_pos.le
      rwa [mul_div_cancel₀ _ hδ_pos.ne'] at this
    linarith
  have ha1_pos : 0 < γ - α_low - (l_f + l_g) := (by linarith [le_max_right l_g (l_g + l_f)])
  have ha2_pos : 0 < γ - α_high - (l_f + l_g) := (by linarith [le_max_right l_g (l_g + l_f)])
  have ha3_pos : 0 < γ - l_g - α' := by linarith [le_max_left l_g (l_g + l_f)]
  let a₁ := γ - α_low - (l_f + l_g); let a₂ := γ - α_high - (l_f + l_g)
  let C_u := 1 + c_low⁻¹ * k_f * k_g * Real.exp ((γ - α_high) * t₀) *
    (Real.exp (-a₂ * t₀) / a₂) * K_EF
  let C_low := c_high * (1 + k_f * k_g * Real.exp ((γ - α_low) * t₀) *
    (Real.exp (-a₁ * t₀) / a₁) * K_EF)
  let C_ξ := c' * (1 + K₀) * C_u
  let C_ν1 := k_g * Real.exp (γ * t₀) * Real.exp (-(γ - l_g - α') * t₀) * K_EF
  let C_tot := C_low + 2 * C_ξ + C_ν1
  refine ⟨C_tot, by positivity, fun ξ_γ ν_γ hsol ↦ ?_⟩
  let x₀ := WithLp.toLp p (Sum.elim (ξ_γ t₀) (ν_γ t₀))
  let q₀ : m → ℝ := E t₀ *ᵥ ξ_γ t₀ + F t₀ *ᵥ ν_γ t₀
  have hξ₀_le := norm_toLp_left_le_norm_toLp_sumElim p (ξ_γ t₀) (ν_γ t₀)
  have hq₀_le : ‖WithLp.toLp p q₀‖ ≤ K_EF * ‖x₀‖ := by
    rw [show WithLp.toLp p q₀ = E₀_clm (WithLp.toLp p (ξ_γ t₀)) +
        Matrix.toLpCLM p (F t₀) (WithLp.toLp p (ν_γ t₀)) from by
      ext j; simp [q₀, E₀_clm, Matrix.toLpCLM_apply]]
    exact ((norm_add_le _ _).trans (add_le_add
      ((E₀_clm.le_opNorm _).trans (mul_le_mul_of_nonneg_left hξ₀_le (norm_nonneg _)))
      (((Matrix.toLpCLM p (F t₀)).le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (norm_toLp_right_le_norm_toLp_sumElim p (ξ_γ t₀) (ν_γ t₀)) (norm_nonneg _))))).trans_eq
      (by simp only [K_EF]; ring)
  let b := fun s ↦ Real.exp (-γ * (s - t₀)) • WithLp.toLp p ((B s * (F s)⁻¹) *ᵥ q₀)
  have hb_norm : ∀ s ≥ t₀, ‖b s‖ ≤ k_f * k_g * Real.exp (γ * t₀) *
      Real.exp ((l_f + l_g - γ) * s) * ‖WithLp.toLp p q₀‖ := fun s hs ↦ by
    let B_clm := LinearMap.toContinuousLinearMap (Matrix.toLpLin p p (B s))
    have hBF : ‖WithLp.toLp p ((B s * (F s)⁻¹) *ᵥ q₀)‖ ≤
        (k_f * Real.exp (l_f * s)) * ((k_g * Real.exp (l_g * s)) * ‖WithLp.toLp p q₀‖) := by
      rw [show WithLp.toLp p ((B s * (F s)⁻¹) *ᵥ q₀) =
          B_clm (Matrix.toLpCLM p (F s)⁻¹ (WithLp.toLp p q₀)) from by
        ext i; simp [B_clm, Matrix.toLpCLM_apply, mulVec_mulVec]]
      exact (B_clm.le_opNorm _).trans ((mul_le_mul (hB_bound s hs)
        ((Matrix.toLpCLM p (F s)⁻¹).le_opNorm _) (norm_nonneg _) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hFinv_bound s hs) (norm_nonneg _))
          (by positivity)))
    dsimp only [b]; rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine (mul_le_mul_of_nonneg_left hBF (Real.exp_nonneg _)).trans_eq ?_
    have hexp_id : Real.exp (-γ * (s - t₀)) * Real.exp (l_f * s) * Real.exp (l_g * s) =
        Real.exp (γ * t₀) * Real.exp ((l_f + l_g - γ) * s) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linear_combination k_f * k_g * ‖WithLp.toLp p q₀‖ * hexp_id
  have hmain : ∀ t ≥ t₀, ‖WithLp.toLp p (ξ_γ t)‖ ≤ C_tot * Real.exp (-α_low * (t - t₀)) * ‖x₀‖ ∧
      ‖WithLp.toLp p (Sum.elim (ξ_γ t) (ν_γ t))‖ ≤ C_tot * Real.exp (-α' * t) * ‖x₀‖ := by
    intro t ht
    obtain ⟨hg_cont, hfac⟩ := variation_of_constants_factored p hA_cont hB_cont hE_cont hF_cont
      hF_unit hdE hdF hsol ht
    obtain ⟨hA_meas, hA_norm⟩ := meas_and_integrableOn_of_continuousOn_Icc
      ((Matrix.continuous_toLpCLM p).comp_continuousOn (hAred_cont.mono Icc_subset_Ici_self))
    have hξ_low : ‖WithLp.toLp p (ξ_γ t)‖ ≤ C_low * Real.exp (-α_low * (t - t₀)) * ‖x₀‖ := by
      have hvoc := variation_of_constants_isAuxiliaryODESolution p hA_cont hB_cont hE_cont hF_cont
        hF_unit hdE hdF hsol t ht
      have hfwd_cont : ContinuousOn (fun s ↦ Φ t s (b s)) (Icc t₀ t) :=
        ((Φ t t₀).continuous.comp_continuousOn hg_cont).congr fun s hs ↦ (congrArg
          (fun L ↦ L (b s)) (ODE.l1LinearPropagator_comp ht hA_meas hA_norm hs
            (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht))).symm
      have hterm1 := ((hprop_bounds t₀ le_rfl t ht _).2).trans
        (mul_le_mul_of_nonneg_left hξ₀_le (by positivity))
      let M₁ := c_high * k_f * k_g * Real.exp ((γ - α_low) * t₀) *
        Real.exp (-α_low * (t - t₀)) * ‖WithLp.toLp p q₀‖
      have hterm2_pt : ∀ s ∈ Icc t₀ t, ‖Φ t s (b s)‖ ≤ M₁ * Real.exp (-a₁ * s) := fun s hs ↦ by
        refine ((hprop_bounds s hs.1 t hs.2 _).2.trans
          (mul_le_mul_of_nonneg_left (hb_norm s hs.1) (by positivity))).trans_eq ?_
        dsimp only [M₁, a₁]
        have hexp_eq : Real.exp (-α_low * (t - s)) * Real.exp (γ * t₀) *
            Real.exp ((l_f + l_g - γ) * s) = Real.exp ((γ - α_low) * t₀) *
              Real.exp (-α_low * (t - t₀)) * Real.exp (-(γ - α_low - (l_f + l_g)) * s) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        linear_combination c_high * k_f * k_g * ‖WithLp.toLp p q₀‖ * hexp_eq
      have hint := norm_intervalIntegral_le_of_exp_neg_mul ht ha1_pos (by positivity) hfwd_cont
        hterm2_pt
      have hq := mul_le_mul_of_nonneg_left hq₀_le (show 0 ≤ c_high * k_f * k_g *
        Real.exp ((γ - α_low) * t₀) * (Real.exp (-a₁ * t₀) / a₁) *
          Real.exp (-α_low * (t - t₀)) by positivity)
      rw [hvoc]; refine (norm_add_le _ _).trans ?_; dsimp only [C_low, M₁] at hint ⊢; linarith
    let u : WithLp p (n → ℝ) := WithLp.toLp p (ξ_γ t₀) + ∫ s in t₀..t, Φ t₀ s (b s)
    let M₂ := c_low⁻¹ * k_f * k_g * Real.exp ((γ - α_high) * t₀) * ‖WithLp.toLp p q₀‖
    have hg_pt : ∀ s ∈ Icc t₀ t, ‖Φ t₀ s (b s)‖ ≤ M₂ * Real.exp (-a₂ * s) := fun s hs ↦ by
      have hback := norm_l1LinearPropagator_symm_le_of_lower_bound p hs.1 hc_low
        (hA_meas.mono_set (Icc_subset_Icc_right hs.2))
        (hA_norm.mono_set (Icc_subset_Icc_right hs.2))
        (fun v ↦ (hprop_bounds t₀ le_rfl s hs.1 v).1)
      refine (((Φ t₀ s).le_opNorm (b s)).trans
        (mul_le_mul hback (hb_norm s hs.1) (norm_nonneg _) (by positivity))).trans_eq ?_
      dsimp only [M₂, a₂]
      have hexp_eq : Real.exp (α_high * (s - t₀)) * Real.exp (γ * t₀) *
          Real.exp ((l_f + l_g - γ) * s) = Real.exp ((γ - α_high) * t₀) *
            Real.exp (-(γ - α_high - (l_f + l_g)) * s) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      linear_combination c_low⁻¹ * k_f * k_g * ‖WithLp.toLp p q₀‖ * hexp_eq
    have hu_le : ‖u‖ ≤ C_u * ‖x₀‖ := by
      have hint := norm_intervalIntegral_le_of_exp_neg_mul
        ht ha2_pos (by positivity) hg_cont hg_pt
      have hq := mul_le_mul_of_nonneg_left hq₀_le (show 0 ≤ c_low⁻¹ * k_f * k_g *
        Real.exp ((γ - α_high) * t₀) * (Real.exp (-a₂ * t₀) / a₂) by positivity)
      refine (norm_add_le _ _).trans ?_; dsimp only [C_u, M₂] at hint ⊢; linarith
    have hξ_α' : ‖WithLp.toLp p (ξ_γ t)‖ ≤ C_ξ * Real.exp (-α' * t) * ‖x₀‖ := by
      rw [hfac]; exact (((Φ t t₀).le_opNorm u).trans (mul_le_mul (htop_prop t ht) hu_le
        (norm_nonneg _) (by positivity))).trans_eq (by dsimp only [C_ξ]; ring)
    have hsens_ξ :
        ‖WithLp.toLp p (((F t)⁻¹ * E t) *ᵥ ξ_γ t)‖ ≤ C_ξ * Real.exp (-α' * t) * ‖x₀‖ := by
      let L_t := LinearMap.toContinuousLinearMap (Matrix.toLpLin p p ((F t)⁻¹ * E t))
      have hL_eq : L_t (WithLp.toLp p (ξ_γ t)) = WithLp.toLp p (((F t)⁻¹ * E t) *ᵥ ξ_γ t) := by
        ext j; simp [L_t, mulVec_mulVec]
      rw [← hL_eq, show L_t (WithLp.toLp p (ξ_γ t)) = (L_t ∘L Φ t t₀) u from congrArg L_t hfac]
      exact (((L_t ∘L Φ t t₀).le_opNorm u).trans (mul_le_mul (hsens_prop t ht) hu_le
        (norm_nonneg _) (by positivity))).trans_eq (by dsimp only [C_ξ]; ring)
    have hν_eq :
        ν_γ t = Real.exp (-γ * (t - t₀)) • ((F t)⁻¹ *ᵥ q₀) - ((F t)⁻¹ * E t) *ᵥ ξ_γ t := by
      have hmul := congrArg ((F t)⁻¹ *ᵥ ·)
        (residual_eq_exp_smul_of_isAuxiliaryODESolution hF_unit hdE hdF hsol t ht)
      rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul _ (hF_unit t ht), one_mulVec,
        mulVec_smul] at hmul; exact eq_sub_of_add_eq' hmul
    have hν_term1 : ‖WithLp.toLp p (Real.exp (-γ * (t - t₀)) • ((F t)⁻¹ *ᵥ q₀))‖ ≤
        C_ν1 * Real.exp (-α' * t) * ‖x₀‖ := by
      have heq : WithLp.toLp p (Real.exp (-γ * (t - t₀)) • ((F t)⁻¹ *ᵥ q₀)) =
          Real.exp (-γ * (t - t₀)) • Matrix.toLpCLM p (F t)⁻¹ (WithLp.toLp p q₀) := by
        ext j; simp [Matrix.toLpCLM_apply]
      have hexp_le : Real.exp ((l_g - γ) * t) ≤
          Real.exp (-(γ - l_g - α') * t₀) * Real.exp (-α' * t) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [ha3_pos.le])
      have hexp_id : Real.exp (-γ * (t - t₀)) * Real.exp (l_g * t) =
          Real.exp (γ * t₀) * Real.exp ((l_g - γ) * t) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc ‖WithLp.toLp p (Real.exp (-γ * (t - t₀)) • ((F t)⁻¹ *ᵥ q₀))‖
        _ = Real.exp (-γ * (t - t₀)) * ‖Matrix.toLpCLM p (F t)⁻¹ (WithLp.toLp p q₀)‖ := by
            rw [heq, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
        _ ≤ Real.exp (-γ * (t - t₀)) * ((k_g * Real.exp (l_g * t)) * (K_EF * ‖x₀‖)) :=
            mul_le_mul_of_nonneg_left (((Matrix.toLpCLM p (F t)⁻¹).le_opNorm _).trans
              (mul_le_mul (hFinv_bound t ht) hq₀_le (norm_nonneg _) (by positivity)))
              (Real.exp_nonneg _)
        _ = (k_g * Real.exp (γ * t₀) * K_EF * ‖x₀‖) * Real.exp ((l_g - γ) * t) := by
            linear_combination k_g * K_EF * ‖x₀‖ * hexp_id
        _ ≤ (k_g * Real.exp (γ * t₀) * K_EF * ‖x₀‖) *
              (Real.exp (-(γ - l_g - α') * t₀) * Real.exp (-α' * t)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = C_ν1 * Real.exp (-α' * t) * ‖x₀‖ := by dsimp only [C_ν1]; ring
    have hν_α' : ‖WithLp.toLp p (ν_γ t)‖ ≤ (C_ν1 + C_ξ) * Real.exp (-α' * t) * ‖x₀‖ := by
      rw [show WithLp.toLp p (ν_γ t) =
        WithLp.toLp p (Real.exp (-γ * (t - t₀)) • ((F t)⁻¹ *ᵥ q₀)) -
          WithLp.toLp p (((F t)⁻¹ * E t) *ᵥ ξ_γ t) from by rw [hν_eq]; ext j; simp]
      exact (norm_sub_le _ _).trans (by linarith)
    have hCl_nn : 0 ≤ C_low := (by positivity); have hCξ_nn : 0 ≤ C_ξ := (by positivity)
    have hCν_nn : 0 ≤ C_ν1 := by positivity
    exact ⟨hξ_low.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show C_low ≤ C_tot by dsimp only [C_tot]; linarith) (Real.exp_nonneg _))
        (norm_nonneg x₀)),
      ((norm_toLp_sumElim_le_add p (ξ_γ t) (ν_γ t)).trans (by linarith)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (show 2 * C_ξ + C_ν1 ≤ C_tot by dsimp only [C_tot]; linarith) (Real.exp_nonneg _))
          (norm_nonneg x₀))⟩
  refine ⟨?_, hmain⟩
  have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-α_low * (t - t₀))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα_low)
      (tendsto_id.atTop_add tendsto_const_nhds))
  exact squeeze_zero_norm' (eventually_ge_atTop t₀ |>.mono fun t ht ↦ (hmain t ht).1)
    (by simpa using (h1.const_mul C_tot).mul_const ‖x₀‖)

/-- **Contrapositive instability transfer from the auxiliary ODE**. -/
theorem TimeVaryingDAE.not_isVariationalUGES_and_not_isContracting_of_auxiliaryODE_unstable
    [Nonempty n] (sys : TimeVaryingDAE n m) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {t₀ c_low c_high α_low α_high k_f k_g l_f l_g γ : ℝ}
    {w : ℝ → n → ℝ} {z : ℝ → m → ℝ} {dE : ℝ → Matrix m n ℝ} {dF : ℝ → Matrix m m ℝ}
    (hwz : sys.IsSolution t₀ w z)
    (hA_cont : ContinuousOn (fun s ↦ sys.jacFw s (w s) (z s)) (Ici t₀))
    (hB_cont : ContinuousOn (fun s ↦ sys.jacFz s (w s) (z s)) (Ici t₀))
    (hE_cont : ContinuousOn (fun s ↦ sys.jacGw s (w s) (z s)) (Ici t₀))
    (hF_cont : ContinuousOn (fun s ↦ sys.jacGz s (w s) (z s)) (Ici t₀))
    (hF_unit : ∀ t ≥ t₀, IsUnit (sys.jacGz t (w t) (z t)).det)
    (hdE : ∀ t ≥ t₀, HasDerivAt (fun s ↦ sys.jacGw s (w s) (z s)) (dE t) t)
    (hdF : ∀ t ≥ t₀, HasDerivAt (fun s ↦ sys.jacGz s (w s) (z s)) (dF t) t)
    (hc_low : 0 < c_low) (hc_high : 0 < c_high) (hα_low : 0 < α_low) (hα_lh : α_low ≤ α_high)
    (hk_f : 0 < k_f) (hk_g : 0 < k_g)
    (hprop_bounds :
      let A_clm := fun s ↦ Matrix.toLpCLM p (reducedVariationalMatrix
        (fun r ↦ sys.jacFw r (w r) (z r)) (fun r ↦ sys.jacFz r (w r) (z r))
        (fun r ↦ sys.jacGw r (w r) (z r)) (fun r ↦ sys.jacGz r (w r) (z r)) s)
      ∀ s ≥ t₀, ∀ t ≥ s, ∀ v : WithLp p (n → ℝ),
        c_low * Real.exp (-α_high * (t - s)) * ‖v‖ ≤ ‖ODE.l1LinearPropagator A_clm t s v‖ ∧
        ‖ODE.l1LinearPropagator A_clm t s v‖ ≤ c_high * Real.exp (-α_low * (t - s)) * ‖v‖)
    (hB_bound : ∀ t ≥ t₀,
      ‖LinearMap.toContinuousLinearMap (Matrix.toLpLin p p (sys.jacFz t (w t) (z t)))‖ ≤
        k_f * Real.exp (l_f * t))
    (hFinv_bound : ∀ t ≥ t₀,
      ‖Matrix.toLpCLM p (sys.jacGz t (w t) (z t))⁻¹‖ ≤ k_g * Real.exp (l_g * t))
    (hγ : max l_g (l_g + l_f) + α_high < γ)
    (haux_unstable : ¬ ∃ C > 0, ∃ α > 0, ∀ ξ_γ ν_γ,
      IsAuxiliaryODESolution
        (fun s ↦ sys.jacFw s (w s) (z s)) (fun s ↦ sys.jacFz s (w s) (z s))
        (fun s ↦ sys.jacGw s (w s) (z s)) (fun s ↦ sys.jacGz s (w s) (z s))
        dE dF γ t₀ ξ_γ ν_γ → ∀ t ≥ t₀,
          ‖WithLp.toLp p (Sum.elim (ξ_γ t) (ν_γ t))‖ ≤
            C * Real.exp (-α * t) * ‖WithLp.toLp p (Sum.elim (ξ_γ t₀) (ν_γ t₀))‖) :
    ¬ sys.IsVariationalUGES p t₀ ∧
    ((∀ t ≥ t₀, ∀ w' z', IsUnit (sys.jacGz t w' z').det) →
      ContDiff ℝ 1 (fun q : ℝ × (n → ℝ) × (m → ℝ) ↦ sys.f q.1 q.2.1 q.2.2) →
      ContDiff ℝ 1 (fun q : ℝ × (n → ℝ) × (m → ℝ) ↦ sys.g q.1 q.2.1 q.2.2) →
      ∀ {φ : ℝ → (n → ℝ) → (n → ℝ)} {ψ : ℝ → (n → ℝ) → (m → ℝ)},
        (∀ w₀, φ t₀ w₀ = w₀) → (∀ w₀, sys.IsSolution t₀ (fun t ↦ φ t w₀) (fun t ↦ ψ t w₀)) →
        (∀ w' z', sys.IsSolution t₀ w' z' → ∀ t ≥ t₀, w' t = φ t (w' t₀) ∧ z' t = ψ t (w' t₀)) →
        ContDiff ℝ 1 (Function.uncurry φ) → ContDiff ℝ 1 (Function.uncurry ψ) →
        ¬ sys.IsContracting p t₀) := by
  have hnot_uges : ¬ sys.IsVariationalUGES p t₀ := fun huges ↦ by
    obtain ⟨c', hc', α', hα', hvar⟩ := (TimeVaryingDAE.isVariationalUGES_iff sys p t₀).mp huges
    obtain ⟨C, hC, hdec⟩ := auxiliaryODE_exp_decay_of_variational_exp_stable p hA_cont hB_cont
      hE_cont hF_cont hF_unit hdE hdF hc_low hc_high hα_low hα_lh hk_f hk_g hc' hprop_bounds
      hB_bound hFinv_bound
      (fun ξ ν hs ↦ hvar w z hwz ξ ν ((sys.isVariationalSolutionAlong_iff t₀ w z ξ ν).mpr hs)) hγ
    exact haux_unstable ⟨C, hC, α', hα', fun ξ_γ ν_γ hsol t ht ↦ ((hdec ξ_γ ν_γ hsol).2 t ht).2⟩
  exact ⟨hnot_uges, fun hidx hf hg _ _ hinit hsol huniq hφ hψ hcontr ↦
    hnot_uges (sys.isVariationalUGES_of_isContracting p hcontr hidx hf hg hinit hsol huniq hφ hψ)⟩

end Proposition3

section Exam3Prop2Instantiation

private lemma fin1_toMatrix'_fderiv {F : (Fin 1 → ℝ) → (Fin 1 → ℝ)} {x : Fin 1 → ℝ} {c : ℝ}
    (hF : HasDerivAt (fun s : ℝ ↦ F (fun _ ↦ s) 0) c (x 0)) :
    LinearMap.toMatrix' (fderiv ℝ F x).toLinearMap = Matrix.of fun _ _ ↦ c := by
  let pr0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have heq : F = fun y _ ↦ F (fun _ ↦ y 0) 0 := by
    ext y i; rw [Subsingleton.elim i 0]; congr 1; ext j; rw [Subsingleton.elim j 0]
  rw [heq]; have hc0 := hF.comp_hasFDerivAt x pr0.hasFDerivAt
  have hcomp : HasFDerivAt (fun y : Fin 1 → ℝ ↦ F (fun _ ↦ y 0) 0) (c • pr0) x :=
    hc0.congr_fderiv (by ext y; simp [pr0])
  rw [(hasFDerivAt_pi.mpr fun _ ↦ hcomp).fderiv]
  ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [pr0, LinearMap.toMatrix'_apply]

private lemma exam3DAE_jac_eq (t : ℝ) (w z : Fin 1 → ℝ) :
    exam3DAE.jacFw t w z = 0 ∧ exam3DAE.jacFz t w z = (Matrix.of fun _ _ ↦ -2 * Real.exp t) ∧
    exam3DAE.jacGw t w z = (Matrix.of fun _ _ ↦ Real.exp (-t)) ∧
    exam3DAE.jacGz t w z = (Matrix.of fun _ _ ↦ -1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [TimeVaryingDAE.jacFw_def, fin1_toMatrix'_fderiv (c := 0)]
    · ext; simp
    · simpa [exam3DAE_f] using hasDerivAt_const (w 0) (-2 * Real.exp t * z 0)
  · rw [TimeVaryingDAE.jacFz_def]; refine fin1_toMatrix'_fderiv ?_
    simpa [exam3DAE_f] using
      ((hasDerivAt_id' (z 0)).const_mul (-2 * Real.exp t)).congr_deriv (mul_one _)
  · rw [TimeVaryingDAE.jacGw_def]; refine fin1_toMatrix'_fderiv ?_
    simpa [exam3DAE_g] using
      (((hasDerivAt_id' (w 0)).const_mul (Real.exp (-t))).sub_const (z 0)).congr_deriv (mul_one _)
  · rw [TimeVaryingDAE.jacGz_def]; refine fin1_toMatrix'_fderiv ?_
    simpa [exam3DAE_g] using (hasDerivAt_id' (z 0)).const_sub (Real.exp (-t) * w 0)

/-- **Concrete instantiation of the auxiliary ODE parameter threshold on `exam3DAE` at
$\gamma = 4 > 3$**. -/
theorem exam3DAE_auxiliaryODE_gamma_four_from_prop2 (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (w z : ℝ → Fin 1 → ℝ) :
    let A := fun s ↦ exam3DAE.jacFw s (w s) (z s); let B := fun s ↦ exam3DAE.jacFz s (w s) (z s)
    let E := fun s ↦ exam3DAE.jacGw s (w s) (z s); let F := fun s ↦ exam3DAE.jacGz s (w s) (z s)
    let dE : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun s ↦ Matrix.of fun _ _ ↦ -Real.exp (-s)
    let dF : ℝ → Matrix (Fin 1) (Fin 1) ℝ := 0
    ∃ C > 0, ∀ ξ_γ ν_γ, IsAuxiliaryODESolution A B E F dE dF 4 0 ξ_γ ν_γ →
      Tendsto (fun t ↦ WithLp.toLp p (ξ_γ t)) atTop (𝓝 0) ∧
      ∀ t ≥ 0,
        ‖WithLp.toLp p (ξ_γ t)‖ ≤
          C * Real.exp (-2 * (t - 0)) * ‖WithLp.toLp p (Sum.elim (ξ_γ 0) (ν_γ 0))‖ ∧
        ‖WithLp.toLp p (Sum.elim (ξ_γ t) (ν_γ t))‖ ≤
          C * Real.exp (-2 * t) * ‖WithLp.toLp p (Sum.elim (ξ_γ 0) (ν_γ 0))‖ := by
  intro A B E F dE dF
  have hA_eq : A = 0 := funext fun s ↦ (exam3DAE_jac_eq s (w s) (z s)).1
  have hB_eq : B = fun s ↦ Matrix.of fun _ _ ↦ -2 * Real.exp s :=
    funext fun s ↦ (exam3DAE_jac_eq s (w s) (z s)).2.1
  have hE_eq : E = fun s ↦ Matrix.of fun _ _ ↦ Real.exp (-s) :=
    funext fun s ↦ (exam3DAE_jac_eq s (w s) (z s)).2.2.1
  have hF_eq : F = fun _ ↦ Matrix.of fun _ _ ↦ -1 :=
    funext fun s ↦ (exam3DAE_jac_eq s (w s) (z s)).2.2.2
  have hFinv : ∀ s : ℝ, (F s)⁻¹ = Matrix.of fun _ _ ↦ (-1 : ℝ) := fun s ↦ by
    rw [hF_eq]; apply Matrix.inv_eq_right_inv
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [Matrix.mul_apply]
  have hF_unit : ∀ t ≥ (0 : ℝ), IsUnit (F t).det := fun t _ ↦ by
    rw [hF_eq, Matrix.det_fin_one]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hAred_eq : reducedVariationalMatrix A B E F =
      fun _ ↦ (-2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext s i j; rw [reducedVariationalMatrix_apply, Subsingleton.elim i 0, Subsingleton.elim j 0,
      hFinv s, hA_eq, hB_eq, hE_eq]
    simp only [Pi.zero_apply, Matrix.zero_apply, Matrix.sub_apply, zero_sub, Matrix.mul_apply,
      Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Matrix.of_apply, Finset.sum_singleton,
      mul_neg, neg_mul, neg_neg, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero]; ring
  have hprop_bounds :
      let A_clm := fun s ↦ Matrix.toLpCLM p (reducedVariationalMatrix A B E F s)
      ∀ s ≥ (0 : ℝ), ∀ t ≥ s, ∀ v : WithLp p (Fin 1 → ℝ),
        1 * Real.exp (-2 * (t - s)) * ‖v‖ ≤ ‖ODE.l1LinearPropagator A_clm t s v‖ ∧
        ‖ODE.l1LinearPropagator A_clm t s v‖ ≤ 1 * Real.exp (-2 * (t - s)) * ‖v‖ := by
    intro A_clm s _ t hst v; dsimp only [A_clm]
    have hAclm_eq : A_clm = fun _ ↦ (-2 : ℝ) • ContinuousLinearMap.id ℝ _ := by
      ext τ x i
      rw [show A_clm τ = Matrix.toLpCLM p ((-2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) from
        by simp only [A_clm, hAred_eq], Matrix.toLpCLM_smul, Matrix.toLpCLM_one]; rfl
    let y : ℝ → WithLp p (Fin 1 → ℝ) := fun τ ↦ Real.exp (-2 * (τ - s)) • v
    have hy_deriv : ∀ τ : ℝ, HasDerivAt y (A_clm τ (y τ)) τ := fun τ ↦ by
      have hexp := ((((hasDerivAt_id' τ).sub_const s).const_mul (-2)).congr_deriv (mul_one _)).exp
      refine (hexp.smul_const v).congr_deriv ?_; rw [hAclm_eq]; simp [y, smul_smul, mul_comm]
    have hrep := ODE.eq_l1LinearPropagator_apply_of_ae_hasDerivAt
      (hAclm_eq ▸ aestronglyMeasurable_const)
      (hAclm_eq ▸ integrableOn_const (hs := isCompact_uIcc.measure_lt_top.ne))
      (ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable (s := ∅)
        (fun τ _ ↦ (hy_deriv τ).continuousAt.continuousWithinAt) countable_empty
        (fun τ _ ↦ hy_deriv τ) (Continuous.intervalIntegrable (by rw [hAclm_eq]; fun_prop) s t))
      (Filter.Eventually.of_forall hy_deriv)
    rw [show y s = v by simp [y]] at hrep
    rw [← hrep, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), one_mul]
    exact ⟨le_rfl, le_rfl⟩
  have hB_bound : ∀ t ≥ (0 : ℝ),
      ‖LinearMap.toContinuousLinearMap (Matrix.toLpLin p p (B t))‖ ≤ 2 * Real.exp (1 * t) := by
    intro t _; refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    rw [show LinearMap.toContinuousLinearMap (Matrix.toLpLin p p (B t)) x =
        (-2 * Real.exp t) • x from by
      ext i; rw [Subsingleton.elim i 0, hB_eq]; simp [mulVec, dotProduct],
      norm_smul, Real.norm_eq_abs, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0),
      abs_of_pos (Real.exp_pos t), one_mul]; linarith
  have hFinv_bound : ∀ t ≥ (0 : ℝ), ‖Matrix.toLpCLM p (F t)⁻¹‖ ≤ 1 * Real.exp (0 * t) := by
    intro t _; refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    rw [show Matrix.toLpCLM p (F t)⁻¹ x = -x from by
      ext i; rw [Subsingleton.elim i 0, hFinv t]; simp [Matrix.toLpCLM_apply, mulVec, dotProduct],
      norm_neg]; simp
  have hvar_stable : ∀ ξ ν, IsVariationalDAESolution A B E F 0 ξ ν → ∀ t ≥ 0,
      ‖WithLp.toLp p (Sum.elim (ξ t) (ν t))‖ ≤
        2 * Real.exp (-2 * t) * ‖WithLp.toLp p (Sum.elim (ξ 0) (ν 0))‖ := by
    intro ξ ν hsol t ht
    let ξ_ex : ℝ → Fin 1 → ℝ := fun r _ ↦ ξ 0 0 * Real.exp (-2 * r)
    let ν_ex : ℝ → Fin 1 → ℝ := fun r _ ↦ ξ 0 0 * Real.exp (-3 * r)
    have hsol_ex : IsVariationalDAESolution A B E F 0 ξ_ex ν_ex := by
      have hex3 := (TimeVaryingDAE.isSolution_iff exam3DAE 0 ξ_ex ν_ex).mp
        (isSolution_exam3DAE (ξ 0 0))
      rw [isVariationalDAESolution_iff]; intro r hr; obtain ⟨hdr, hgr⟩ := hex3 r hr
      refine ⟨hdr.congr_deriv ?_, ?_⟩
      · ext i; rw [Subsingleton.elim i 0, hA_eq, hB_eq]; simp [exam3DAE_f, mulVec, dotProduct]
      · ext i; rw [Subsingleton.elim i 0, hE_eq, hF_eq]
        simpa [exam3DAE_g, mulVec, dotProduct, sub_eq_add_neg] using congrFun hgr 0
    obtain ⟨hξ_eq, hν_eq⟩ := isVariationalDAESolution_eq_of_eq_init hsol hsol_ex hF_unit
      (hAred_eq ▸ continuousOn_const) (by ext i; rw [Subsingleton.elim i 0]; simp [ξ_ex]) t ht
    have hξ_smul : WithLp.toLp p (ξ t) = Real.exp (-2 * t) • WithLp.toLp p (ξ 0) := by
      rw [hξ_eq]; ext i; rw [Subsingleton.elim i 0]; simp [ξ_ex, mul_comm]
    have hν_smul : WithLp.toLp p (ν t) = Real.exp (-3 * t) • WithLp.toLp p (ξ 0) := by
      rw [hν_eq]; ext i; rw [Subsingleton.elim i 0]; simp [ν_ex, mul_comm]
    have hexp32 : Real.exp (-3 * t) ≤ Real.exp (-2 * t) := Real.exp_le_exp.mpr (by linarith)
    refine ((norm_toLp_sumElim_le_add p (ξ t) (ν t)).trans ?_).trans (mul_le_mul_of_nonneg_left
      (norm_toLp_left_le_norm_toLp_sumElim p (ξ 0) (ν 0)) (by positivity))
    rw [hξ_smul, hν_smul, norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.norm_of_nonneg (Real.exp_nonneg _)]; nlinarith [norm_nonneg (WithLp.toLp p (ξ 0))]
  exact auxiliaryODE_exp_decay_of_variational_exp_stable p (hA_eq ▸ continuousOn_const)
    (hB_eq ▸ continuousOn_pi.mpr fun _ ↦ continuousOn_pi.mpr fun _ ↦ by fun_prop)
    (hE_eq ▸ continuousOn_pi.mpr fun _ ↦ continuousOn_pi.mpr fun _ ↦ by fun_prop)
    (hF_eq ▸ continuousOn_const) hF_unit
    (fun t _ ↦ hE_eq ▸ hasDerivAt_pi.mpr fun _ ↦
      hasDerivAt_pi.mpr fun _ ↦ ((hasDerivAt_neg t).exp).congr_deriv (by simp [dE]))
    (fun t _ ↦ hF_eq ▸ hasDerivAt_pi.mpr fun _ ↦ hasDerivAt_pi.mpr fun _ ↦ hasDerivAt_const t _)
    zero_lt_one zero_lt_one (by norm_num) le_rfl (by norm_num) zero_lt_one (by norm_num)
    hprop_bounds hB_bound hFinv_bound hvar_stable (by norm_num)

end Exam3Prop2Instantiation

/-! ### 2. State-Space Total Derivatives and Theorem III.4 -/

section StateSpaceTotalDerivAndTheorem1
open scoped Matrix.Norms.Elementwise
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **Intrinsic total time derivative of a matrix field along an index-1 DAE**. -/
noncomputable def TimeVaryingDAE.totalDerivMatrix {k l : Type*}
    (sys : TimeVaryingDAE n m) (H : ℝ → (n → ℝ) → (m → ℝ) → Matrix k l ℝ)
    (t : ℝ) (w : n → ℝ) (z : m → ℝ) : Matrix k l ℝ :=
  fderiv ℝ (fun q : ℝ × (n → ℝ) × (m → ℝ) ↦ H q.1 q.2.1 q.2.2) (t, w, z)
    (1, (sys.f t w z, sys.algVel t w z))

/-- Definitional unfolding of `TimeVaryingDAE.totalDerivMatrix`. -/
theorem TimeVaryingDAE.totalDerivMatrix_def {k l : Type*}
    (sys : TimeVaryingDAE n m) (H : ℝ → (n → ℝ) → (m → ℝ) → Matrix k l ℝ) :
    sys.totalDerivMatrix H = fun t w z ↦ fderiv ℝ
      (fun q : ℝ × (n → ℝ) × (m → ℝ) ↦ H q.1 q.2.1 q.2.2) (t, w, z)
      (1, (sys.f t w z, sys.algVel t w z)) := by rfl

@[simp, grind =]
theorem TimeVaryingDAE.totalDerivMatrix_apply {k l : Type*}
    (sys : TimeVaryingDAE n m) (H : ℝ → (n → ℝ) → (m → ℝ) → Matrix k l ℝ)
    (t : ℝ) (w : n → ℝ) (z : m → ℝ) :
    sys.totalDerivMatrix H t w z = fderiv ℝ
      (fun q : ℝ × (n → ℝ) × (m → ℝ) ↦ H q.1 q.2.1 q.2.2) (t, w, z)
      (1, (sys.f t w z, sys.algVel t w z)) := by rfl

/-- **Intrinsic total derivative $\frac{\mathrm{d}}{\mathrm{d}t}(\partial g / \partial w)$**. -/
noncomputable def TimeVaryingDAE.dJacGw (sys : TimeVaryingDAE n m)
    (t : ℝ) (w : n → ℝ) (z : m → ℝ) : Matrix m n ℝ := sys.totalDerivMatrix sys.jacGw t w z

/-- Definitional unfolding of `TimeVaryingDAE.dJacGw`. -/
theorem TimeVaryingDAE.dJacGw_def (sys : TimeVaryingDAE n m) :
    sys.dJacGw = sys.totalDerivMatrix sys.jacGw := by rfl

@[simp, grind =]
theorem TimeVaryingDAE.dJacGw_apply (sys : TimeVaryingDAE n m) (t : ℝ) (w : n → ℝ) (z : m → ℝ) :
    sys.dJacGw t w z = sys.totalDerivMatrix sys.jacGw t w z := by rfl

/-- **Intrinsic total derivative $\frac{\mathrm{d}}{\mathrm{d}t}(\partial g / \partial z)$**. -/
noncomputable def TimeVaryingDAE.dJacGz (sys : TimeVaryingDAE n m)
    (t : ℝ) (w : n → ℝ) (z : m → ℝ) : Matrix m m ℝ := sys.totalDerivMatrix sys.jacGz t w z

/-- Definitional unfolding of `TimeVaryingDAE.dJacGz`. -/
theorem TimeVaryingDAE.dJacGz_def (sys : TimeVaryingDAE n m) :
    sys.dJacGz = sys.totalDerivMatrix sys.jacGz := by rfl

@[simp, grind =]
theorem TimeVaryingDAE.dJacGz_apply (sys : TimeVaryingDAE n m) (t : ℝ) (w : n → ℝ) (z : m → ℝ) :
    sys.dJacGz t w z = sys.totalDerivMatrix sys.jacGz t w z := by rfl

/-- **State-space weighted auxiliary Jacobian $J_M(t, w, z)$** without trajectory callbacks. -/
noncomputable def TimeVaryingDAE.weightedAuxiliaryJacobianAt (sys : TimeVaryingDAE n m) (γ : ℝ)
    (M : ℝ → (n → ℝ) → (m → ℝ) → Matrix (n ⊕ m) (n ⊕ m) ℝ)
    (t : ℝ) (w : n → ℝ) (z : m → ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  let C := γ • sys.jacGw t w z + sys.dJacGw t w z + sys.jacGw t w z * sys.jacFw t w z
  let D := γ • sys.jacGz t w z + sys.dJacGz t w z + sys.jacGw t w z * sys.jacFz t w z
  let A_aux := Matrix.fromBlocks (sys.jacFw t w z) (sys.jacFz t w z)
    (-(sys.jacGz t w z)⁻¹ * C) (-(sys.jacGz t w z)⁻¹ * D)
  sys.totalDerivMatrix M t w z * (M t w z)⁻¹ + M t w z * A_aux * (M t w z)⁻¹

/-- Definitional unfolding of `TimeVaryingDAE.weightedAuxiliaryJacobianAt`. -/
theorem TimeVaryingDAE.weightedAuxiliaryJacobianAt_def (sys : TimeVaryingDAE n m) (γ : ℝ)
    (M : ℝ → (n → ℝ) → (m → ℝ) → Matrix (n ⊕ m) (n ⊕ m) ℝ) :
    sys.weightedAuxiliaryJacobianAt γ M = fun t w z ↦
      let C := γ • sys.jacGw t w z + sys.dJacGw t w z + sys.jacGw t w z * sys.jacFw t w z
      let D := γ • sys.jacGz t w z + sys.dJacGz t w z + sys.jacGw t w z * sys.jacFz t w z
      let A_aux := Matrix.fromBlocks (sys.jacFw t w z) (sys.jacFz t w z)
        (-(sys.jacGz t w z)⁻¹ * C) (-(sys.jacGz t w z)⁻¹ * D)
      sys.totalDerivMatrix M t w z * (M t w z)⁻¹ + M t w z * A_aux * (M t w z)⁻¹ := by rfl

@[simp, grind =]
theorem TimeVaryingDAE.weightedAuxiliaryJacobianAt_apply (sys : TimeVaryingDAE n m) (γ : ℝ)
    (M : ℝ → (n → ℝ) → (m → ℝ) → Matrix (n ⊕ m) (n ⊕ m) ℝ) (t : ℝ) (w : n → ℝ) (z : m → ℝ) :
    sys.weightedAuxiliaryJacobianAt γ M t w z =
      let C := γ • sys.jacGw t w z + sys.dJacGw t w z + sys.jacGw t w z * sys.jacFw t w z
      let D := γ • sys.jacGz t w z + sys.dJacGz t w z + sys.jacGw t w z * sys.jacFz t w z
      let A_aux := Matrix.fromBlocks (sys.jacFw t w z) (sys.jacFz t w z)
        (-(sys.jacGz t w z)⁻¹ * C) (-(sys.jacGz t w z)⁻¹ * D)
      sys.totalDerivMatrix M t w z * (M t w z)⁻¹ + M t w z * A_aux * (M t w z)⁻¹ := by rfl

/-- **Chain-rule identity for `TimeVaryingDAE.totalDerivMatrix` along a DAE solution**. -/
theorem TimeVaryingDAE.hasDerivAt_totalDerivMatrix_of_isSolution {k l : Type*}
    [Finite k] [Finite l] (sys : TimeVaryingDAE n m)
    {H : ℝ → (n → ℝ) → (m → ℝ) → Matrix k l ℝ} {t₀ t : ℝ} {w : ℝ → n → ℝ} {z : ℝ → m → ℝ}
    (ht : t ≥ t₀) (hsol : sys.IsSolution t₀ w z) (hz_diff : DifferentiableAt ℝ z t)
    (hg_diff : DifferentiableAt ℝ (fun q : ℝ × (n → ℝ) × (m → ℝ) ↦ sys.g q.1 q.2.1 q.2.2)
      (t, w t, z t))
    (hunit : IsUnit (sys.jacGz t (w t) (z t)).det)
    (hH_diff : DifferentiableAt ℝ (fun q : ℝ × (n → ℝ) × (m → ℝ) ↦ H q.1 q.2.1 q.2.2)
      (t, w t, z t)) :
    HasDerivAt (fun s ↦ H s (w s) (z s)) (sys.totalDerivMatrix H t (w t) (z t)) t := by
  cases nonempty_fintype k; cases nonempty_fintype l
  rw [TimeVaryingDAE.totalDerivMatrix_apply]
  exact HasFDerivAt.comp_hasDerivAt t hH_diff.hasFDerivAt ((hasDerivAt_id' t).prodMk
    (((TimeVaryingDAE.isSolution_iff sys t₀ w z).mp hsol t ht).1.prodMk
      (sys.hasDerivAt_algVel_of_isSolution ht hsol hz_diff hg_diff hunit)))

/-- **Variational UGES via the weighted auxiliary Jacobian**. -/
theorem TimeVaryingDAE.isVariationalUGES_of_weightedAuxiliaryJacobian_lpLogNorm_le
    (sys : TimeVaryingDAE n m) (q : ℝ≥0∞) [Fact (1 ≤ q)] {t₀ : ℝ}
    {dE : (ℝ → n → ℝ) → (ℝ → m → ℝ) → ℝ → Matrix m n ℝ}
    {dF : (ℝ → n → ℝ) → (ℝ → m → ℝ) → ℝ → Matrix m m ℝ}
    (hEF : ∀ w z, sys.IsSolution t₀ w z → ∀ t ≥ t₀,
      IsUnit (sys.jacGz t (w t) (z t)).det ∧
      HasDerivAt (fun s ↦ sys.jacGw s (w s) (z s)) (dE w z t) t ∧
      HasDerivAt (fun s ↦ sys.jacGz s (w s) (z s)) (dF w z t) t)
    {M dM : (ℝ → n → ℝ) → (ℝ → m → ℝ) → ℝ → Matrix (n ⊕ m) (n ⊕ m) ℝ}
    {γ β C_M : ℝ} (hγ : 0 ≤ γ) (hβ : 0 < β) (hCM : 0 < C_M)
    (hM_unit : ∀ w z, sys.IsSolution t₀ w z → ∀ t ≥ t₀, IsUnit (M w z t).det)
    (hM_deriv : ∀ w z, sys.IsSolution t₀ w z → ∀ t ≥ t₀, HasDerivAt (M w z) (dM w z t) t)
    (hJ_cont : ∀ w z, sys.IsSolution t₀ w z →
      ContinuousOn (weightedAuxiliaryJacobian
        (fun s ↦ sys.jacFw s (w s) (z s)) (fun s ↦ sys.jacFz s (w s) (z s))
        (fun s ↦ sys.jacGw s (w s) (z s)) (fun s ↦ sys.jacGz s (w s) (z s))
        (dE w z) (dF w z) γ (M w z) (dM w z)) (Ici t₀))
    (hJ_log : ∀ w z, sys.IsSolution t₀ w z → ∀ t ≥ t₀,
      Matrix.lpLogNorm q (weightedAuxiliaryJacobian
        (fun s ↦ sys.jacFw s (w s) (z s)) (fun s ↦ sys.jacFz s (w s) (z s))
        (fun s ↦ sys.jacGw s (w s) (z s)) (fun s ↦ sys.jacGz s (w s) (z s))
        (dE w z) (dF w z) γ (M w z) (dM w z) t) ≤ -β)
    (hM_cond : ∀ w z, sys.IsSolution t₀ w z → ∀ t ≥ t₀,
      ‖Matrix.toLpCLM q (M w z t)⁻¹‖ * ‖Matrix.toLpCLM q (M w z t₀)‖ ≤ C_M) :
    sys.IsVariationalUGES q t₀ := by
  refine sys.isVariationalUGES_of_auxiliaryODE_uges q hEF
    ⟨γ, hγ, C_M * Real.exp (β * t₀), mul_pos hCM (Real.exp_pos _), β, hβ,
      fun w z hwz ξ_γ ν_γ haux t ht ↦ ?_⟩
  simpa only [show C_M * Real.exp (β * t₀) * Real.exp (-β * t) = C_M * Real.exp (-β * (t - t₀))
      by rw [mul_assoc, ← Real.exp_add]; congr 2; ring] using
    (auxiliaryODE_exp_decay_of_lpLogNorm_le q haux (hM_unit w z hwz)
      (hM_deriv w z hwz) (hJ_cont w z hwz) (hJ_log w z hwz) (hM_cond w z hwz) t ht).2

/-- **Trajectory-level contraction via the weighted auxiliary Jacobian**. -/
theorem TimeVaryingDAE.isContracting_of_weightedAuxiliaryJacobian_lpLogNorm_le
    (sys : TimeVaryingDAE n m) (q : ℝ≥0∞) [Fact (1 ≤ q)] {t₀ K₀ : ℝ}
    (hf_smooth : ContDiff ℝ 1 (fun p : ℝ × (n → ℝ) × (m → ℝ) ↦ sys.f p.1 p.2.1 p.2.2))
    (hg_diff : ∀ t ≥ t₀, Differentiable ℝ (fun p : (n → ℝ) × (m → ℝ) ↦ sys.g t p.1 p.2))
    {φ : ℝ → (n → ℝ) → (n → ℝ)} {ψ : ℝ → (n → ℝ) → (m → ℝ)}
    (hφ_init : ∀ w₀, φ t₀ w₀ = w₀)
    (hφ_sol : ∀ w₀, sys.IsSolution t₀ (fun t ↦ φ t w₀) (fun t ↦ ψ t w₀))
    (hφ_uniq : ∀ w z, sys.IsSolution t₀ w z → ∀ t ≥ t₀, w t = φ t (w t₀) ∧ z t = ψ t (w t₀))
    (hφ_smooth : ContDiff ℝ 1 (Function.uncurry φ))
    (hψ_smooth : ContDiff ℝ 1 (Function.uncurry ψ)) (hK₀ : 0 ≤ K₀)
    (hinit_sens : ∀ w₀, IsUnit (sys.jacGz t₀ w₀ (ψ t₀ w₀)).det ∧
      ‖LinearMap.toContinuousLinearMap
        (Matrix.toLpLin q q ((sys.jacGz t₀ w₀ (ψ t₀ w₀))⁻¹ * sys.jacGw t₀ w₀ (ψ t₀ w₀)))‖ ≤ K₀)
    {dE : (ℝ → n → ℝ) → (ℝ → m → ℝ) → ℝ → Matrix m n ℝ}
    {dF : (ℝ → n → ℝ) → (ℝ → m → ℝ) → ℝ → Matrix m m ℝ}
    (hEF : ∀ w z, sys.IsSolution t₀ w z → ∀ t ≥ t₀,
      IsUnit (sys.jacGz t (w t) (z t)).det ∧
      HasDerivAt (fun s ↦ sys.jacGw s (w s) (z s)) (dE w z t) t ∧
      HasDerivAt (fun s ↦ sys.jacGz s (w s) (z s)) (dF w z t) t)
    {M dM : (ℝ → n → ℝ) → (ℝ → m → ℝ) → ℝ → Matrix (n ⊕ m) (n ⊕ m) ℝ}
    {γ β C_M : ℝ} (hγ : 0 ≤ γ) (hβ : 0 < β) (hCM : 0 < C_M)
    (hM_unit : ∀ w z, sys.IsSolution t₀ w z → ∀ t ≥ t₀, IsUnit (M w z t).det)
    (hM_deriv : ∀ w z, sys.IsSolution t₀ w z → ∀ t ≥ t₀, HasDerivAt (M w z) (dM w z t) t)
    (hJ_cont : ∀ w z, sys.IsSolution t₀ w z →
      ContinuousOn (weightedAuxiliaryJacobian
        (fun s ↦ sys.jacFw s (w s) (z s)) (fun s ↦ sys.jacFz s (w s) (z s))
        (fun s ↦ sys.jacGw s (w s) (z s)) (fun s ↦ sys.jacGz s (w s) (z s))
        (dE w z) (dF w z) γ (M w z) (dM w z)) (Ici t₀))
    (hJ_log : ∀ w z, sys.IsSolution t₀ w z → ∀ t ≥ t₀,
      Matrix.lpLogNorm q (weightedAuxiliaryJacobian
        (fun s ↦ sys.jacFw s (w s) (z s)) (fun s ↦ sys.jacFz s (w s) (z s))
        (fun s ↦ sys.jacGw s (w s) (z s)) (fun s ↦ sys.jacGz s (w s) (z s))
        (dE w z) (dF w z) γ (M w z) (dM w z) t) ≤ -β)
    (hM_cond : ∀ w z, sys.IsSolution t₀ w z → ∀ t ≥ t₀,
      ‖Matrix.toLpCLM q (M w z t)⁻¹‖ * ‖Matrix.toLpCLM q (M w z t₀)‖ ≤ C_M) :
    sys.IsContracting q t₀ :=
  sys.isContracting_of_isVariationalUGES q
    (sys.isVariationalUGES_of_weightedAuxiliaryJacobian_lpLogNorm_le q hEF hγ hβ hCM
      hM_unit hM_deriv hJ_cont hJ_log hM_cond)
    hf_smooth hg_diff hφ_init hφ_sol hφ_uniq hφ_smooth hψ_smooth hK₀ hinit_sens

private lemma contDiff_partial_matrix_dir {k : Type*} [Fintype k]
    {h : ℝ → (n → ℝ) → (m → ℝ) → (k → ℝ)} {r : ℕ∞}
    (hh : ContDiff ℝ (r + 1) (fun q : ℝ × (n → ℝ) × (m → ℝ) ↦ h q.1 q.2.1 q.2.2)) :
    ContDiff ℝ r (fun q : ℝ × (n → ℝ) × (m → ℝ) ↦
      LinearMap.toMatrix' (fderiv ℝ (fun w' ↦ h q.1 w' q.2.2) q.2.1).toLinearMap) ∧
    ContDiff ℝ r (fun q : ℝ × (n → ℝ) × (m → ℝ) ↦
      LinearMap.toMatrix' (fderiv ℝ (fun z' ↦ h q.1 q.2.1 z') q.2.2).toLinearMap) := by
  have hdiff := hh.differentiable (by positivity)
  have hdf := hh.contDiff_fderiv_apply (m := r) le_rfl
  constructor <;> refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ ?_
  · have heq : (fun q : ℝ × (n → ℝ) × (m → ℝ) ↦
        LinearMap.toMatrix' (fderiv ℝ (fun w' ↦ h q.1 w' q.2.2) q.2.1).toLinearMap i j) =
        fun q ↦ (fderiv ℝ (fun p : ℝ × (n → ℝ) × (m → ℝ) ↦ h p.1 p.2.1 p.2.2) q
          (0, (Pi.single j 1, 0))) i := by
      ext q; have hc := (hdiff q).hasFDerivAt.comp q.2.1
        ((hasFDerivAt_const (𝕜 := ℝ) q.1 q.2.1).prodMk
          ((hasFDerivAt_id (𝕜 := ℝ) q.2.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) q.2.2 _)))
      change HasFDerivAt (fun w' ↦ h q.1 w' q.2.2) _ q.2.1 at hc
      rw [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, hc.fderiv]; simp
    rw [heq]; exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : k ↦ ℝ) i).contDiff.comp
      (hdf.comp (contDiff_id.prodMk contDiff_const))
  · have heq : (fun q : ℝ × (n → ℝ) × (m → ℝ) ↦
        LinearMap.toMatrix' (fderiv ℝ (fun z' ↦ h q.1 q.2.1 z') q.2.2).toLinearMap i j) =
        fun q ↦ (fderiv ℝ (fun p : ℝ × (n → ℝ) × (m → ℝ) ↦ h p.1 p.2.1 p.2.2) q
          (0, (0, Pi.single j 1))) i := by
      ext q; have hc := (hdiff q).hasFDerivAt.comp q.2.2
        ((hasFDerivAt_const (𝕜 := ℝ) q.1 q.2.2).prodMk
          ((hasFDerivAt_const (𝕜 := ℝ) q.2.1 _).prodMk (hasFDerivAt_id (𝕜 := ℝ) q.2.2)))
      change HasFDerivAt (fun z' ↦ h q.1 q.2.1 z') _ q.2.2 at hc
      rw [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, hc.fderiv]; simp
    rw [heq]; exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : k ↦ ℝ) i).contDiff.comp
      (hdf.comp (contDiff_id.prodMk contDiff_const))

private lemma continuousOn_totalDerivMatrix_along {k l : Type*} [Fintype k] [Fintype l]
    {sys : TimeVaryingDAE n m} {H : ℝ → (n → ℝ) → (m → ℝ) → Matrix k l ℝ}
    {t₀ : ℝ} {wf : ℝ → n → ℝ} {zf : ℝ → m → ℝ}
    (hH : ContDiff ℝ 1 (fun p : ℝ × (n → ℝ) × (m → ℝ) ↦ H p.1 p.2.1 p.2.2))
    (hcurve : Continuous (fun s : ℝ ↦ (s, (wf s, zf s))))
    (hf_c : ContinuousOn (fun s ↦ sys.f s (wf s) (zf s)) (Ici t₀))
    (halg_c : ContinuousOn (fun s ↦ sys.algVel s (wf s) (zf s)) (Ici t₀)) :
    ContinuousOn (fun s ↦ sys.totalDerivMatrix H s (wf s) (zf s)) (Ici t₀) :=
  (hH.contDiff_fderiv_apply (m := 0) le_rfl).continuous.comp_continuousOn
    (hcurve.continuousOn.prodMk ((continuousOn_const (c := (1 : ℝ))).prodMk (hf_c.prodMk halg_c)))

/-- **State-space weighted matrix measure contraction criterion**: for an index-1 DAE with $C^1$
vector field $f$, $C^2$ algebraic constraint $g$, $C^1$ global flow $(\varphi, \psi)$, bounded
initial algebraic sensitivity, and a $C^1$ invertible weighting matrix field $M(t, w, z)$
satisfying $\|M(t, w(t), z(t))^{-1}\|_q \|M(t_0, w(t_0), z(t_0))\|_q \le C_M$ and
$\mu_q(J_M(t, w(t), z(t))) \le -\beta < 0$ along all solutions, `sys` is $\ell^q$-contracting. -/
theorem TimeVaryingDAE.isContracting_of_lpLogNorm_weightedAuxiliaryJacobianAt_le
    (sys : TimeVaryingDAE n m) (q : ℝ≥0∞) [Fact (1 ≤ q)] {t₀ K₀ : ℝ}
    (hindex1 : ∀ t ≥ t₀, ∀ w z, IsUnit (sys.jacGz t w z).det)
    (hf_smooth : ContDiff ℝ 1 (fun p : ℝ × (n → ℝ) × (m → ℝ) ↦ sys.f p.1 p.2.1 p.2.2))
    (hg_smooth : ContDiff ℝ 2 (fun p : ℝ × (n → ℝ) × (m → ℝ) ↦ sys.g p.1 p.2.1 p.2.2))
    {φ : ℝ → (n → ℝ) → (n → ℝ)} {ψ : ℝ → (n → ℝ) → (m → ℝ)}
    (hφ_init : ∀ w₀, φ t₀ w₀ = w₀)
    (hφ_sol : ∀ w₀, sys.IsSolution t₀ (fun t ↦ φ t w₀) (fun t ↦ ψ t w₀))
    (hφ_uniq : ∀ w z, sys.IsSolution t₀ w z → ∀ t ≥ t₀, w t = φ t (w t₀) ∧ z t = ψ t (w t₀))
    (hφ_smooth : ContDiff ℝ 1 (Function.uncurry φ))
    (hψ_smooth : ContDiff ℝ 1 (Function.uncurry ψ)) (hK₀ : 0 ≤ K₀)
    (hinit_sens : ∀ w₀,
      ‖LinearMap.toContinuousLinearMap
        (Matrix.toLpLin q q ((sys.jacGz t₀ w₀ (ψ t₀ w₀))⁻¹ * sys.jacGw t₀ w₀ (ψ t₀ w₀)))‖ ≤ K₀)
    {M : ℝ → (n → ℝ) → (m → ℝ) → Matrix (n ⊕ m) (n ⊕ m) ℝ}
    (hM_smooth : ContDiff ℝ 1 (fun p : ℝ × (n → ℝ) × (m → ℝ) ↦ M p.1 p.2.1 p.2.2))
    {γ β C_M : ℝ} (hβ : 0 < β) (hCM : 0 < C_M) (hM_unit : ∀ t ≥ t₀, ∀ w z, IsUnit (M t w z).det)
    (hJ_log : ∀ w z, sys.IsSolution t₀ w z → ∀ t ≥ t₀,
      Matrix.lpLogNorm q (sys.weightedAuxiliaryJacobianAt γ M t (w t) (z t)) ≤ -β)
    (hM_cond : ∀ w z, sys.IsSolution t₀ w z → ∀ t ≥ t₀,
      ‖Matrix.toLpCLM q (M t (w t) (z t))⁻¹‖ * ‖Matrix.toLpCLM q (M t₀ (w t₀) (z t₀))‖ ≤ C_M) :
    sys.IsContracting q t₀ := by
  have hg_c1 : ContDiff ℝ 1 (fun p : ℝ × (n → ℝ) × (m → ℝ) ↦ sys.g p.1 p.2.1 p.2.2) :=
    hg_smooth.of_le (by norm_num)
  have hg_diff_all := hg_c1.differentiable one_ne_zero
  obtain ⟨hjacFw_cd, hjacFz_cd⟩ := contDiff_partial_matrix_dir (r := 0) hf_smooth
  obtain ⟨hjacGw_cd, hjacGz_cd⟩ := contDiff_partial_matrix_dir (r := 1) hg_smooth
  have hjacGt_cont : Continuous (fun p : ℝ × (n → ℝ) × (m → ℝ) ↦ sys.jacGt p.1 p.2.1 p.2.2) := by
    have hdf := (hg_c1.contDiff_fderiv_apply (m := 0) le_rfl).continuous
    have heq : (fun p : ℝ × (n → ℝ) × (m → ℝ) ↦ sys.jacGt p.1 p.2.1 p.2.2) =
        fun p ↦ fderiv ℝ (fun q : ℝ × (n → ℝ) × (m → ℝ) ↦ sys.g q.1 q.2.1 q.2.2) p (1, 0) := by
      ext p i; have hc := HasFDerivAt.comp_hasDerivAt p.1 (hg_diff_all p).hasFDerivAt
        ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
      change HasDerivAt (fun s ↦ sys.g s p.2.1 p.2.2) _ p.1 at hc
      rw [TimeVaryingDAE.jacGt_def, hc.deriv]
    rw [heq]; exact hdf.comp (continuous_id.prodMk continuous_const)
  have huges : sys.IsVariationalUGES q t₀ := by
    rw [TimeVaryingDAE.isVariationalUGES_iff]
    refine ⟨C_M * Real.exp (β * t₀), mul_pos hCM (Real.exp_pos _), β, hβ,
      fun w z hwz ξ ν hξν t ht ↦ ?_⟩
    let w₀ := w t₀; let wf : ℝ → n → ℝ := fun s ↦ φ s w₀; let zf : ℝ → m → ℝ := fun s ↦ ψ s w₀
    have hwf_sol : sys.IsSolution t₀ wf zf := hφ_sol w₀
    have hzf_c1 : ContDiff ℝ 1 zf :=
      hψ_smooth.comp ((contDiff_id (𝕜 := ℝ) (E := ℝ)).prodMk (contDiff_const (c := w₀)))
    have hzf_diff : ∀ s : ℝ, DifferentiableAt ℝ zf s := hzf_c1.differentiable one_ne_zero
    have hcurve_cont : Continuous (fun s : ℝ ↦ (s, (wf s, zf s))) := continuous_id.prodMk
      ((hφ_smooth.continuous.comp (continuous_id.prodMk continuous_const)).prodMk
        hzf_c1.continuous)
    let A := fun s ↦ sys.jacFw s (wf s) (zf s); let B := fun s ↦ sys.jacFz s (wf s) (zf s)
    let E := fun s ↦ sys.jacGw s (wf s) (zf s); let F := fun s ↦ sys.jacGz s (wf s) (zf s)
    let dE := fun s ↦ sys.dJacGw s (wf s) (zf s); let dF := fun s ↦ sys.dJacGz s (wf s) (zf s)
    let Mw := fun s ↦ M s (wf s) (zf s); let dMw := fun s ↦ sys.totalDerivMatrix M s (wf s) (zf s)
    have hF_u : ∀ s ≥ t₀, IsUnit (F s).det := fun s hs ↦ hindex1 s hs (wf s) (zf s)
    have hjacGw_c1 : ContDiff ℝ 1 (fun p : ℝ × (n → ℝ) × (m → ℝ) ↦ sys.jacGw p.1 p.2.1 p.2.2) :=
      by simp_rw [TimeVaryingDAE.jacGw_def]; exact hjacGw_cd
    have hjacGz_c1 : ContDiff ℝ 1 (fun p : ℝ × (n → ℝ) × (m → ℝ) ↦ sys.jacGz p.1 p.2.1 p.2.2) :=
      by simp_rw [TimeVaryingDAE.jacGz_def]; exact hjacGz_cd
    have hEF_f : ∀ s ≥ t₀, IsUnit (F s).det ∧ HasDerivAt E (dE s) s ∧ HasDerivAt F (dF s) s :=
      fun s hs ↦ ⟨hF_u s hs,
        sys.hasDerivAt_totalDerivMatrix_of_isSolution hs hwf_sol (hzf_diff s) (hg_diff_all _)
          (hF_u s hs) (hjacGw_c1.differentiable one_ne_zero _),
        sys.hasDerivAt_totalDerivMatrix_of_isSolution hs hwf_sol (hzf_diff s) (hg_diff_all _)
          (hF_u s hs) (hjacGz_c1.differentiable one_ne_zero _)⟩
    have hM_u : ∀ s ≥ t₀, IsUnit (Mw s).det := fun s hs ↦ hM_unit s hs (wf s) (zf s)
    have hM_d : ∀ s ≥ t₀, HasDerivAt Mw (dMw s) s := fun s hs ↦
      sys.hasDerivAt_totalDerivMatrix_of_isSolution hs hwf_sol (hzf_diff s) (hg_diff_all _)
        (hF_u s hs) (hM_smooth.differentiable one_ne_zero _)
    have hA_c : ContinuousOn A (Ici t₀) := by
      simp_rw [A, TimeVaryingDAE.jacFw_def]
      exact (hjacFw_cd.continuous.comp hcurve_cont).continuousOn
    have hB_c : ContinuousOn B (Ici t₀) := by
      simp_rw [B, TimeVaryingDAE.jacFz_def]
      exact (hjacFz_cd.continuous.comp hcurve_cont).continuousOn
    have hE_c : ContinuousOn E (Ici t₀) := (hjacGw_c1.continuous.comp hcurve_cont).continuousOn
    have hF_c : ContinuousOn F (Ici t₀) := (hjacGz_c1.continuous.comp hcurve_cont).continuousOn
    have hMw_c : ContinuousOn Mw (Ici t₀) := (hM_smooth.continuous.comp hcurve_cont).continuousOn
    have hf_c : ContinuousOn (fun s ↦ sys.f s (wf s) (zf s)) (Ici t₀) :=
      (hf_smooth.continuous.comp hcurve_cont).continuousOn
    have hFinv_c : ContinuousOn (fun s ↦ -(F s)⁻¹) (Ici t₀) :=
      ContinuousOn.neg fun s hs ↦ continuousWithinAt_matrix_inv (hF_c s hs) (hF_u s hs)
    have halg_cont : ContinuousOn (fun s ↦ sys.algVel s (wf s) (zf s)) (Ici t₀) := by
      simp_rw [TimeVaryingDAE.algVel_apply]
      exact continuousOn_matrix_mulVec hFinv_c
        ((hjacGt_cont.comp hcurve_cont).continuousOn.add (continuousOn_matrix_mulVec hE_c hf_c))
    have hJ_cont_f :
        ContinuousOn (weightedAuxiliaryJacobian A B E F dE dF γ Mw dMw) (Ici t₀) := by
      rw [weightedAuxiliaryJacobian_def]
      have hMinv_c : ContinuousOn (fun s ↦ (Mw s)⁻¹) (Ici t₀) := fun s hs ↦
        continuousWithinAt_matrix_inv (hMw_c s hs) (hM_u s hs)
      have hFC := continuousOn_matrix_mul hFinv_c
        (show ContinuousOn (auxiliaryBlockC E dE A γ) (Ici t₀) from by
          rw [auxiliaryBlockC_def]; exact (((continuousOn_const (c := γ)).smul hE_c).add
            (continuousOn_totalDerivMatrix_along hjacGw_c1 hcurve_cont hf_c halg_cont)).add
            (continuousOn_matrix_mul hE_c hA_c))
      have hFD := continuousOn_matrix_mul hFinv_c
        (show ContinuousOn (auxiliaryBlockD F dF E B γ) (Ici t₀) from by
          rw [auxiliaryBlockD_def]; exact (((continuousOn_const (c := γ)).smul hF_c).add
            (continuousOn_totalDerivMatrix_along hjacGz_c1 hcurve_cont hf_c halg_cont)).add
            (continuousOn_matrix_mul hE_c hB_c))
      have hAaux_c : ContinuousOn (auxiliaryODEMatrix A B E F dE dF γ) (Ici t₀) :=
        continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ by
          rcases i with (i | i) <;> rcases j with (j | j)
          · simpa [auxiliaryODEMatrix_apply] using continuousOn_pi.mp (continuousOn_pi.mp hA_c i) j
          · simpa [auxiliaryODEMatrix_apply] using continuousOn_pi.mp (continuousOn_pi.mp hB_c i) j
          · simpa [auxiliaryODEMatrix_apply] using continuousOn_pi.mp (continuousOn_pi.mp hFC i) j
          · simpa [auxiliaryODEMatrix_apply] using continuousOn_pi.mp (continuousOn_pi.mp hFD i) j
      exact (continuousOn_matrix_mul
        (continuousOn_totalDerivMatrix_along hM_smooth hcurve_cont hf_c halg_cont) hMinv_c).add
        (continuousOn_matrix_mul (continuousOn_matrix_mul hMw_c hAaux_c) hMinv_c)
    have hvar_wf : IsVariationalDAESolution A B E F t₀ ξ ν := by
      rw [TimeVaryingDAE.isVariationalSolutionAlong_iff, isVariationalDAESolution_iff] at hξν
      rw [isVariationalDAESolution_iff]; intro s hs; obtain ⟨hws, hzs⟩ := hφ_uniq w z hwz s hs
      dsimp only [A, B, E, F, wf, zf, w₀]; rw [← hws, ← hzs]; exact hξν s hs
    obtain ⟨heq_ν, _, haux_all⟩ := isVariationalDAESolution_canon_alg hEF_f hvar_wf
    dsimp only at heq_ν
    simpa only [heq_ν t ht, heq_ν t₀ le_rfl, show C_M * Real.exp (β * t₀) * Real.exp (-β * t) =
        C_M * Real.exp (-β * (t - t₀)) by rw [mul_assoc, ← Real.exp_add]; congr 2; ring] using
      (auxiliaryODE_exp_decay_of_lpLogNorm_le q (haux_all γ) hM_u hM_d hJ_cont_f (fun s hs ↦ by
        rw [weightedAuxiliaryJacobian_apply, auxiliaryODEMatrix_apply, auxiliaryBlockC_apply,
          auxiliaryBlockD_apply, ← TimeVaryingDAE.weightedAuxiliaryJacobianAt_apply]
        exact hJ_log wf zf hwf_sol s hs) (hM_cond wf zf hwf_sol) t ht).2
  exact sys.isContracting_of_isVariationalUGES q huges hf_smooth
    (fun s _ ↦ hg_diff_all.comp ((differentiable_const s).prodMk differentiable_id))
    hφ_init hφ_sol hφ_uniq hφ_smooth hψ_smooth hK₀
    fun w₀ ↦ ⟨hindex1 t₀ le_rfl w₀ (ψ t₀ w₀), hinit_sens w₀⟩

end StateSpaceTotalDerivAndTheorem1

/-! ### 3. Remark III.5: Product Rule and Riccati Criterion -/

/-- **Product rule for $P(t) = M(t)^\top M(t)$**. -/
theorem hasDerivAt_transpose_mul_self {k : Type*} [Fintype k]
    {M : ℝ → Matrix k k ℝ} {dM : Matrix k k ℝ} {t : ℝ} (hM : HasDerivAt M dM t) :
    HasDerivAt (fun s ↦ (M s)ᵀ * M s) (dMᵀ * M t + (M t)ᵀ * dM) t :=
  hasDerivAt_matrix_mul (hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦
    ((hasDerivAt_pi).mp ((hasDerivAt_pi).mp hM j)) i) hM

/-- **Block transpose of the auxiliary ODE matrix**. -/
theorem auxiliaryODEMatrix_transpose_eq {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ) (E : ℝ → Matrix m n ℝ) (F : ℝ → Matrix m m ℝ)
    (dE : ℝ → Matrix m n ℝ) (dF : ℝ → Matrix m m ℝ) (γ t : ℝ) :
    (auxiliaryODEMatrix A B E F dE dF γ t)ᵀ =
      Matrix.fromBlocks (A t)ᵀ (-((F t)⁻¹ * auxiliaryBlockC E dE A γ t)ᵀ)
        (B t)ᵀ (-((F t)⁻¹ * auxiliaryBlockD F dF E B γ t)ᵀ) := by
  rw [auxiliaryODEMatrix_apply, Matrix.neg_mul, Matrix.neg_mul, Matrix.fromBlocks_transpose,
    Matrix.transpose_neg, Matrix.transpose_neg]

/-- **Differential Riccati characterization of the Euclidean weighted matrix measure bound**:
for $q = 2$ and $P(t) = M(t)^\top M(t)$ with $\dot{P}(t) = \dot{M}(t)^\top M(t) +
M(t)^\top \dot{M}(t)$ and invertible $M(t)$, $\mu_2(J_M(t)) \le -\beta$ is equivalent to
$A_{\mathrm{aux}}(t)^\top P(t) + P(t) A_{\mathrm{aux}}(t) + \dot{P}(t) \le -2\beta P(t)$. -/
theorem lpLogNorm_two_weightedAuxiliaryJacobian_le_iff_riccati
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Nonempty (n ⊕ m)]
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ) (E : ℝ → Matrix m n ℝ) (F : ℝ → Matrix m m ℝ)
    (dE : ℝ → Matrix m n ℝ) (dF : ℝ → Matrix m m ℝ)
    (γ : ℝ) (M dM : ℝ → Matrix (n ⊕ m) (n ⊕ m) ℝ) (t β : ℝ) (hM_unit : IsUnit (M t).det) :
    let P : Matrix (n ⊕ m) (n ⊕ m) ℝ := (M t)ᵀ * M t
    let dP : Matrix (n ⊕ m) (n ⊕ m) ℝ := (dM t)ᵀ * M t + (M t)ᵀ * dM t
    let A_aux : Matrix (n ⊕ m) (n ⊕ m) ℝ := auxiliaryODEMatrix A B E F dE dF γ t
    Matrix.lpLogNorm 2 (weightedAuxiliaryJacobian A B E F dE dF γ M dM t) ≤ -β ↔
      ∀ x : n ⊕ m → ℝ,
        x ⬝ᵥ ((A_auxᵀ * P + P * A_aux + dP) *ᵥ x) ≤ (-2 * β) * (x ⬝ᵥ (P *ᵥ x)) := by
  intro P dP A_aux; let J := weightedAuxiliaryJacobian A B E F dE dF γ M dM t
  rw [lpLogNorm_two_le_iff_inner_le J (-β)]
  have hinner_eq : ∀ y : EuclideanSpace ℝ (n ⊕ m),
      ⟪y, Matrix.toLpCLM 2 J y⟫_ℝ = y.ofLp ⬝ᵥ (J *ᵥ y.ofLp) := fun y ↦ by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpCLM_apply, dotProduct, mul_comm]
  have hnorm_eq : ∀ y : EuclideanSpace ℝ (n ⊕ m), ‖y‖ ^ 2 = y.ofLp ⬝ᵥ y.ofLp := fun y ↦ by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, dotProduct]
  have hquad_id : ∀ x : n ⊕ m → ℝ,
      let y : EuclideanSpace ℝ (n ⊕ m) := WithLp.toLp 2 (M t *ᵥ x)
      2 * ⟪y, Matrix.toLpCLM 2 J y⟫_ℝ = x ⬝ᵥ ((A_auxᵀ * P + P * A_aux + dP) *ᵥ x) ∧
      ‖y‖ ^ 2 = x ⬝ᵥ (P *ᵥ x) := by
    intro x y; have hy : y.ofLp = M t *ᵥ x := rfl
    have hJy : J *ᵥ (M t *ᵥ x) = (dM t + M t * A_aux) *ᵥ x := by
      dsimp only [J]
      rw [weightedAuxiliaryJacobian_apply, add_mulVec, mulVec_mulVec, mulVec_mulVec,
        Matrix.mul_assoc (dM t), nonsing_inv_mul _ hM_unit, Matrix.mul_one,
        Matrix.mul_assoc (M t * A_aux), nonsing_inv_mul _ hM_unit, Matrix.mul_one, ← add_mulVec]
    have h1 : (M t *ᵥ x) ⬝ᵥ ((dM t + M t * A_aux) *ᵥ x) =
        x ⬝ᵥ (((M t)ᵀ * (dM t + M t * A_aux)) *ᵥ x) := by
      rw [← vecMul_transpose (M t) x, ← dotProduct_mulVec, mulVec_mulVec]
    have h2 : ((dM t + M t * A_aux) *ᵥ x) ⬝ᵥ (M t *ᵥ x) =
        x ⬝ᵥ (((dM t + M t * A_aux)ᵀ * M t) *ᵥ x) := by
      rw [← vecMul_transpose (dM t + M t * A_aux) x, ← dotProduct_mulVec, mulVec_mulVec]
    have hmat : (M t)ᵀ * (dM t + M t * A_aux) + (dM t + M t * A_aux)ᵀ * M t =
        A_auxᵀ * P + P * A_aux + dP := by
      dsimp only [P, dP]; rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_add,
        Matrix.add_mul, Matrix.mul_assoc (M t)ᵀ, Matrix.mul_assoc A_auxᵀ]; abel
    refine ⟨?_, ?_⟩
    · rw [hinner_eq, hy, hJy, show 2 * ((M t *ᵥ x) ⬝ᵥ ((dM t + M t * A_aux) *ᵥ x)) =
        (M t *ᵥ x) ⬝ᵥ ((dM t + M t * A_aux) *ᵥ x) + ((dM t + M t * A_aux) *ᵥ x) ⬝ᵥ (M t *ᵥ x) by
          rw [dotProduct_comm ((dM t + M t * A_aux) *ᵥ x)]; ring,
        h1, h2, ← dotProduct_add, ← add_mulVec, hmat]
    · rw [hnorm_eq, hy]; symm
      dsimp only [P]; rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  constructor
  · intro h y; obtain ⟨h1, h2⟩ := hquad_id y
    have hy := h (WithLp.toLp 2 (M t *ᵥ y)); dsimp only at h1 h2; rw [h2] at hy; linarith
  · intro h y; let x : n ⊕ m → ℝ := (M t)⁻¹ *ᵥ y.ofLp; obtain ⟨h1, h2⟩ := hquad_id x
    rw [show WithLp.toLp 2 (M t *ᵥ x) = y from by
      ext i; exact congrFun (by dsimp only [x]; rw [mulVec_mulVec, mul_nonsing_inv _ hM_unit,
        one_mulVec]) i] at h1 h2
    have hx := h x; rw [← h2] at hx; linarith

end Papers.arxiv_2312_06180
