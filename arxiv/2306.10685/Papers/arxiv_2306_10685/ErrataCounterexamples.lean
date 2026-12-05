module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dixi Wang, Cheng Yu, "Learning operators
   for identifying weak solutions to the Navier-Stokes equations", arXiv:2306.10685,
   https://arxiv.org/abs/2306.10685. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10685.Galerkin

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Counterexamples for Energy, Output Basis, and Lipschitz Errata (`arXiv:2306.10685`)

This module formalizes the genuine-carrier counterexamples and disproofs documented under
`## Formalization Notes` in `Papers/arxiv-2306.10685/README.md` for `arXiv:2306.10685v1`
(`lop83.tex`), strictly under the standing assumptions of the paper:

1. **Erratum 1 (`lop83.tex:612`, Def. 2.2 eq. (4))**: Exact single-mode Stokes shear decay
   `exactSingleModeDecay` satisfies `IsWeakNS` and the repaired `IsEnergyInequality`, yet violates
   `IsEnergyInequalityLiteral` (which integrates over `[0, T]` instead of `[0, t]`).
2. **Erratum 2 (`lop83.tex:670-696`, eqs. (9)–(10), Lemma 2.3)**: Time-independent literal output
   encoder/decoder `encoderYLiteral`, `decoderYLiteral` fail to be 1-Lipschitz for `1 < T`, and
   admit nonzero time-varying `y ∈ Y d T` orthogonal to the entire range of `decoderYLiteral`.
3. **Erratum 3 (`lop83.tex:983,1000,1205,1302`, Remarks 3.2–3.3)**: Omitting the `(ν, T)` prefactor
   before `exp(C R²)` or `exp(C R⁴ λ_{m-1})` fails on exact single-mode Leray-Hopf/Galerkin
   solutions for arbitrarily small `R > 0`.

See `Papers/arxiv-2306.10685/ErrataGalerkinInvariance.lean` for Erratum 4 and
`Papers/arxiv-2306.10685/ErrataLearningBounds.lean` for Errata 5–6.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Real UnitAddTorus

namespace Papers.arxiv_2306_10685

/-! ### 1. Erratum 1: Exact Single-Mode Decay and Literal Energy Inequality (`lop83.tex:612`) -/

section Erratum1

/-- Exact single-mode Stokes shear decay $u(t) = a e^{-\nu \lambda_0 t} w_0 \in V$. -/
def exactSingleModeDecay (d : ℕ) (hd : 2 ≤ d) (ν : ℝ) (a : ℝ) (t : ℝ) : V d :=
  (a * Real.exp (-ν * UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) 0 * t)) •
    UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) 0

/-- Definitional unfolding of `exactSingleModeDecay`. -/
theorem exactSingleModeDecay_def (d : ℕ) (hd : 2 ≤ d) (ν a t : ℝ) :
    exactSingleModeDecay d hd ν a t =
      (a * Real.exp (-ν * UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) 0 * t)) •
        UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) 0 := by
  rfl

private theorem continuous_exactSingleModeDecay (d : ℕ) (hd : 2 ≤ d) (ν a : ℝ) :
    Continuous (exactSingleModeDecay d hd ν a) := by
  have hc : Continuous (fun t : ℝ ↦
      a * Real.exp (-ν * UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) 0 * t)) := by
    fun_prop
  exact hc.smul continuous_const

private theorem memLp_exactSingleModeDecay (d : ℕ) (hd : 2 ≤ d) (ν T a : ℝ) :
    MemLp (exactSingleModeDecay d hd ν a) 2 (timeMeasure T) := by
  have hcont := continuous_exactSingleModeDecay d hd ν a
  have hbdd : ∃ C, ∀ t ∈ Set.Icc (0 : ℝ) T, ‖exactSingleModeDecay d hd ν a t‖ ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
    exact ⟨C, hC⟩
  obtain ⟨C, hC⟩ := hbdd
  refine MemLp.of_bound hcont.aestronglyMeasurable C ?_
  rw [timeMeasure_def]
  exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ hC t (Set.Ioc_subset_Icc_self ht)

private theorem memLp_top_exactSingleModeDecay_toL2 (d : ℕ) (hd : 2 ≤ d) (ν T a : ℝ) :
    MemLp (fun t ↦ (exactSingleModeDecay d hd ν a t).toL2) ∞ (timeMeasure T) := by
  have hcont : Continuous (fun t ↦ (exactSingleModeDecay d hd ν a t).toL2) :=
    (UnitAddTorus.PeriodicSolenoidalH1.toL2 (d := d) (L := 2 * Real.pi)).continuous.comp
      (continuous_exactSingleModeDecay d hd ν a)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  refine memLp_top_of_bound hcont.aestronglyMeasurable C ?_
  rw [timeMeasure_def]
  exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ hC t (Set.Ioc_subset_Icc_self ht)

private theorem exists_mem_Icc_toScaledTorus (d : ℕ) (z : UnitAddTorus (Fin d)) :
    ∃ x : Fin d → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) ∧
      UnitAddTorus.toScaledTorus d (2 * Real.pi) x = z := by
  let x : Fin d → ℝ := fun i ↦ 2 * Real.pi * (AddCircle.equivIco (1 : ℝ) 0 (z i)).1
  refine ⟨x, fun i ↦ ?_, funext fun i ↦ ?_⟩
  · have hmem := (AddCircle.equivIco (1 : ℝ) 0 (z i)).2
    simp only [Set.mem_Ico, zero_add] at hmem
    exact ⟨mul_nonneg Real.two_pi_pos.le hmem.1, by nlinarith [hmem.2, Real.two_pi_pos]⟩
  · simp only [x, UnitAddTorus.toScaledTorus_apply,
      mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
    exact (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply (z i)

private theorem hasDerivAt_prod_const {d : ℕ} (r : ℝ) (x : Fin d → ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) r := by
  rw [hasDerivAt_iff_hasFDerivAt]
  exact ((hasDerivAt_id r).hasFDerivAt.prodMk
    (hasDerivAt_const r x).hasFDerivAt).congr_fderiv (by ext t <;> simp)

private theorem hasDerivAt_dtSlice_phi {d : ℕ} {T : ℝ}
    {φ : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hφ : IsSmoothDivFreeTestField d T φ)
    (t : ℝ) (z : UnitAddTorus (Fin d)) (i : Fin d) :
    HasDerivAt (fun s ↦ φ s z i) (deriv (fun r ↦ φ r z i) t) t := by
  have hφ1 := ((isSmoothDivFreeTestField_def d T φ).1 hφ).1
  obtain ⟨x, _, rfl⟩ := exists_mem_Icc_toScaledTorus d z
  have hd : DifferentiableAt ℝ
      (fun s ↦ φ s (UnitAddTorus.toScaledTorus d (2 * Real.pi) x) i) t :=
    ((hφ1 i).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) t
  exact hd.hasDerivAt

private theorem continuous_dtSlice_on_prod {d : ℕ} {T : ℝ}
    {φ : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hφ : IsSmoothDivFreeTestField d T φ)
    (i : Fin d) (a b : ℝ) :
    ∃ M ≥ 0, ∀ r ∈ Set.Icc a b, ∀ z : UnitAddTorus (Fin d),
      ‖deriv (fun s ↦ φ s z i) r‖ ≤ M := by
  have hφ1 := ((isSmoothDivFreeTestField_def d T φ).1 hφ).1
  let K : Set (ℝ × (Fin d → ℝ)) :=
    Set.Icc a b ×ˢ Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) (2 * Real.pi))
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  let g : ℝ × (Fin d → ℝ) → ℝ :=
    fun p ↦ fderiv ℝ (fun q : ℝ × (Fin d → ℝ) ↦
      φ q.1 (UnitAddTorus.toScaledTorus d (2 * Real.pi) q.2) i) p (1, 0)
  have hg_cont : Continuous g :=
    (((hφ1 i).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).continuous
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg_cont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun r hr z ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := exists_mem_Icc_toScaledTorus d z
  have hderiv_eq : deriv (fun s ↦ φ s (UnitAddTorus.toScaledTorus d (2 * Real.pi) x) i) r =
      g (r, x) := by
    have hf := ((hφ1 i).differentiable (by simp) (r, x)).hasFDerivAt
    exact (hf.comp_hasDerivAt r (hasDerivAt_prod_const r x)).deriv
  rw [hderiv_eq]
  exact (hM (r, x) ⟨hr, fun j _ ↦ hx j⟩).trans (le_max_left M 0)

private theorem hasDerivAt_inner_fluctSliceV_L2 {d : ℕ} {T : ℝ}
    {φ : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hφ : IsSmoothDivFreeTestField d T φ)
    (u : V d) (t : ℝ) :
    HasDerivAt (fun r ↦ ⟪u.toL2, (hφ.fluctSliceV r).toL2⟫_ℝ)
      ⟪u.toL2, (hφ.fluctDtSliceV t).toL2⟫_ℝ t := by
  have hφ1 := ((isSmoothDivFreeTestField_def d T φ).1 hφ).1
  simp_rw [hφ.inner_fluctSliceV_L2_eq u.toL2, hφ.inner_fluctDtSliceV_eq u]
  refine HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ ?_
  let μ := UnitAddTorus.periodicBoxMeasure d (2 * Real.pi)
  let g : UnitAddTorus (Fin d) → ℝ := (u.toL2.comp i : UnitAddTorus (Fin d) → ℝ)
  have hg_int : Integrable g μ := (Lp.memLp (u.toL2.comp i)).integrable one_le_two
  obtain ⟨M, _, hM⟩ := continuous_dtSlice_on_prod hφ i (t - 1) (t + 1)
  have hphi_cont (r : ℝ) : Continuous (fun z ↦ φ r z i) := by
    refine TauCeti.UnitAddTorus.continuous_of_contDiff_torusLift ?_
    refine ContDiff.of_le (n := (⊤ : ℕ∞)) ?_ (by simp)
    rw [← UnitAddTorus.isSmoothPeriodicTorus_iff_contDiff_torusLift Real.two_pi_pos.ne',
      UnitAddTorus.isSmoothPeriodicTorus_iff]
    exact (hφ1 i).comp (contDiff_const.prodMk contDiff_id)
  have hdt_cont : Continuous (fun z ↦ deriv (fun s ↦ φ s z i) t) := by
    refine TauCeti.UnitAddTorus.continuous_of_contDiff_torusLift ?_
    refine ContDiff.of_le (n := (⊤ : ℕ∞)) ?_ (by simp)
    rw [← UnitAddTorus.isSmoothPeriodicTorus_iff_contDiff_torusLift Real.two_pi_pos.ne',
      UnitAddTorus.isSmoothPeriodicTorus_iff]
    have hL : (fun x : Fin d → ℝ ↦
          deriv (fun s ↦ φ s (UnitAddTorus.toScaledTorus d (2 * Real.pi) x) i) t) =
        fun x ↦ fderiv ℝ (fun q : ℝ × (Fin d → ℝ) ↦
          φ q.1 (UnitAddTorus.toScaledTorus d (2 * Real.pi) q.2) i) (t, x) (1, 0) := by
      funext x
      have hf := ((hφ1 i).differentiable (by simp) (t, x)).hasFDerivAt
      exact (hf.comp_hasDerivAt t (hasDerivAt_prod_const t x)).deriv
    rw [hL]
    exact (((hφ1 i).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).comp
      (contDiff_const.prodMk contDiff_id)
  have hF_meas : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (fun z ↦ g z * φ r z i) μ :=
    Filter.Eventually.of_forall fun r ↦
      hg_int.aestronglyMeasurable.mul (hphi_cont r).aestronglyMeasurable
  have hF_int : Integrable (fun z ↦ g z * φ t z i) μ := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hphi_cont t).continuousOn
    exact (hg_int.bdd_mul (hphi_cont t).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ hC z (mem_univ z))).congr
      (Filter.Eventually.of_forall fun z ↦ mul_comm _ _)
  have hF'_meas : AEStronglyMeasurable (fun z ↦ g z * deriv (fun s ↦ φ s z i) t) μ :=
    hg_int.aestronglyMeasurable.mul hdt_cont.aestronglyMeasurable
  have hbound : ∀ᵐ z ∂μ, ∀ r ∈ Metric.ball t 1,
      ‖g z * deriv (fun s ↦ φ s z i) r‖ ≤ M * ‖g z‖ :=
    Filter.Eventually.of_forall fun z r hr ↦ by
      rw [Metric.mem_ball, Real.dist_eq] at hr
      have hrIcc : r ∈ Set.Icc (t - 1) (t + 1) := by
        have := abs_lt.1 hr; exact ⟨by linarith, by linarith⟩
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM r hrIcc z) (norm_nonneg (g z))
  have hdiff : ∀ᵐ z ∂μ, ∀ r ∈ Metric.ball t 1,
      HasDerivAt (fun s ↦ g z * φ s z i) (g z * deriv (fun s ↦ φ s z i) r) r :=
    Filter.Eventually.of_forall fun z r _ ↦
      (hasDerivAt_dtSlice_phi hφ r z i).const_mul (g z)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t one_pos)
    hF_meas hF_int hF'_meas hbound (hg_int.norm.const_mul M) hdiff).2

private theorem continuous_inner_fluctDtSliceV_L2 {d : ℕ} {T : ℝ}
    {φ : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hφ : IsSmoothDivFreeTestField d T φ)
    (w : V d) :
    Continuous (fun t ↦ ⟪w.toL2, (hφ.fluctDtSliceV t).toL2⟫_ℝ) := by
  have hφ1 := ((isSmoothDivFreeTestField_def d T φ).1 hφ).1
  simp_rw [hφ.inner_fluctDtSliceV_eq w]
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  rw [continuous_iff_continuousAt]
  intro t
  let μ := UnitAddTorus.periodicBoxMeasure d (2 * Real.pi)
  let g : UnitAddTorus (Fin d) → ℝ := (w.toL2.comp i : UnitAddTorus (Fin d) → ℝ)
  have hg_int : Integrable g μ := (Lp.memLp (w.toL2.comp i)).integrable one_le_two
  obtain ⟨M, _, hM⟩ := continuous_dtSlice_on_prod hφ i (t - 1) (t + 1)
  have hdt_cont_z (r : ℝ) : Continuous (fun z ↦ deriv (fun s ↦ φ s z i) r) := by
    refine TauCeti.UnitAddTorus.continuous_of_contDiff_torusLift ?_
    refine ContDiff.of_le (n := (⊤ : ℕ∞)) ?_ (by simp)
    rw [← UnitAddTorus.isSmoothPeriodicTorus_iff_contDiff_torusLift Real.two_pi_pos.ne',
      UnitAddTorus.isSmoothPeriodicTorus_iff]
    have hL : (fun x : Fin d → ℝ ↦
          deriv (fun s ↦ φ s (UnitAddTorus.toScaledTorus d (2 * Real.pi) x) i) r) =
        fun x ↦ fderiv ℝ (fun q : ℝ × (Fin d → ℝ) ↦
          φ q.1 (UnitAddTorus.toScaledTorus d (2 * Real.pi) q.2) i) (r, x) (1, 0) := by
      funext x
      have hf := ((hφ1 i).differentiable (by simp) (r, x)).hasFDerivAt
      exact (hf.comp_hasDerivAt r (hasDerivAt_prod_const r x)).deriv
    rw [hL]
    exact (((hφ1 i).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).comp
      (contDiff_const.prodMk contDiff_id)
  have hdt_cont_t (z : UnitAddTorus (Fin d)) :
      ContinuousAt (fun r ↦ deriv (fun s ↦ φ s z i) r) t := by
    obtain ⟨x, _, rfl⟩ := exists_mem_Icc_toScaledTorus d z
    have hL : (fun r : ℝ ↦
          deriv (fun s ↦ φ s (UnitAddTorus.toScaledTorus d (2 * Real.pi) x) i) r) =
        fun r ↦ fderiv ℝ (fun q : ℝ × (Fin d → ℝ) ↦
          φ q.1 (UnitAddTorus.toScaledTorus d (2 * Real.pi) q.2) i) (r, x) (1, 0) := by
      funext r
      have hf := ((hφ1 i).differentiable (by simp) (r, x)).hasFDerivAt
      exact (hf.comp_hasDerivAt r (hasDerivAt_prod_const r x)).deriv
    rw [hL]
    exact ((((hφ1 i).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).comp
      (contDiff_id.prodMk contDiff_const)).continuous.continuousAt
  refine continuousAt_of_dominated (bound := fun z ↦ M * ‖g z‖) ?_ ?_ (hg_int.norm.const_mul M) ?_
  · exact Filter.Eventually.of_forall fun r ↦
      hg_int.aestronglyMeasurable.mul (hdt_cont_z r).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds t one_pos] with r hr
    refine Filter.Eventually.of_forall fun z ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at hr
    have hrIcc : r ∈ Set.Icc (t - 1) (t + 1) := by
      have := abs_lt.1 hr; exact ⟨by linarith, by linarith⟩
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM r hrIcc z) (norm_nonneg (g z))
  · exact Filter.Eventually.of_forall fun z ↦ continuousAt_const.mul (hdt_cont_t z)

/-- Exact single-mode Stokes decay is a distributional weak Navier-Stokes solution (`IsWeakNS`). -/
theorem isWeakNS_exactSingleModeDecay (d : ℕ) (hd : 2 ≤ d) (ν : ℝ) {T : ℝ} (_hT : 0 < T)
    (a : ℝ) :
    IsWeakNS d ν T (a • UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) 0)
      (exactSingleModeDecay d hd ν a) := by
  rw [isWeakNS_iff_stokesForm]
  refine ⟨memLp_exactSingleModeDecay d hd ν T a, memLp_top_exactSingleModeDecay_toL2 d hd ν T a,
    fun φ hφ ↦ ?_⟩
  let lam0 : ℝ := UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) 0
  let w₀ : V d := UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) 0
  let c : ℝ → ℝ := fun t ↦ a * Real.exp (-ν * lam0 * t)
  let g : ℝ → ℝ := fun t ↦ ⟪w₀.toL2, (hφ.fluctSliceV t).toL2⟫_ℝ
  let g' : ℝ → ℝ := fun t ↦ ⟪w₀.toL2, (hφ.fluctDtSliceV t).toL2⟫_ℝ
  have hu_eq (t : ℝ) : exactSingleModeDecay d hd ν a t = c t • w₀ := rfl
  have hconv (t : ℝ) :
      UnitAddTorus.stokesConvective (exactSingleModeDecay d hd ν a t)
        (exactSingleModeDecay d hd ν a t) (hφ.fluctSliceV t) = 0 := by
    rw [hu_eq, UnitAddTorus.stokesConvective_smul_left, UnitAddTorus.stokesConvective_smul_mid,
      UnitAddTorus.stokesConvective_stokesEigenbasisH1_self, mul_zero, mul_zero]
  have hvisc (t : ℝ) : ⟪exactSingleModeDecay d hd ν a t, hφ.fluctSliceV t⟫_ℝ =
      c t * lam0 * g t := by
    rw [hu_eq, inner_smul_left, conj_trivial, UnitAddTorus.inner_stokesEigenbasisH1_left]
    dsimp only [g, w₀]
    rw [UnitAddTorus.stokesEigenbasisH1_toL2]
    ring
  have hdt (t : ℝ) : ⟪(exactSingleModeDecay d hd ν a t).toL2, (hφ.fluctDtSliceV t).toL2⟫_ℝ =
      c t * g' t := by
    rw [hu_eq, map_smul, inner_smul_left, conj_trivial]
  have hc_deriv (t : ℝ) : HasDerivAt c (-ν * lam0 * c t) t := by
    have h1 : HasDerivAt (fun r : ℝ ↦ -ν * lam0 * r) (-ν * lam0) t := by
      simpa using (hasDerivAt_id t).const_mul (-ν * lam0)
    have h2 : HasDerivAt (fun r : ℝ ↦ Real.exp (-ν * lam0 * r))
        (Real.exp (-ν * lam0 * t) * (-ν * lam0)) t := h1.exp
    simpa [c, mul_assoc, mul_left_comm, mul_comm] using h2.const_mul a
  have hg_deriv (t : ℝ) : HasDerivAt g (g' t) t := hasDerivAt_inner_fluctSliceV_L2 hφ w₀ t
  have hprod_deriv (t : ℝ) :
      HasDerivAt (fun r ↦ c r * g r) (-ν * lam0 * c t * g t + c t * g' t) t :=
    (hc_deriv t).mul (hg_deriv t)
  have hcont_g : Continuous g := continuous_iff_continuousAt.2 fun t ↦ (hg_deriv t).continuousAt
  have hcont_g' : Continuous g' := continuous_inner_fluctDtSliceV_L2 hφ w₀
  have hcont_c : Continuous c := by dsimp [c]; fun_prop
  have hint_prod : IntervalIntegrable (fun t ↦ -ν * lam0 * c t * g t + c t * g' t) volume 0 T :=
    (((continuous_const.mul hcont_c).mul hcont_g).add (hcont_c.mul hcont_g')).intervalIntegrable 0 T
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hprod_deriv t) hint_prod
  have hzeroT : g T = 0 := by
    obtain ⟨δ, hδ, hvan⟩ := ((isSmoothDivFreeTestField_def d T φ).1 hφ).2.1
    have hfl : hφ.fluctSliceV T = 0 := hφ.fluctSliceV_eq_zero_of_forall (hvan T (by linarith))
    simp [g, hfl]
  have hint1 : IntervalIntegrable (fun t ↦ c t * g' t) volume 0 T :=
    (hcont_c.mul hcont_g').intervalIntegrable 0 T
  have hint2 : IntervalIntegrable (fun t ↦ c t * lam0 * g t) volume 0 T :=
    ((hcont_c.mul continuous_const).mul hcont_g).intervalIntegrable 0 T
  have hsplit : (∫ t in (0 : ℝ)..T, (-ν * lam0 * c t * g t + c t * g' t)) =
      -ν * (∫ t in (0 : ℝ)..T, c t * lam0 * g t) + ∫ t in (0 : ℝ)..T, c t * g' t := by
    have heq : (fun t ↦ -ν * lam0 * c t * g t + c t * g' t) =
        fun t ↦ (-ν) * (c t * lam0 * g t) + c t * g' t := funext fun t ↦ by ring
    rw [heq, intervalIntegral.integral_add (hint2.const_mul (-ν)) hint1,
      intervalIntegral.integral_const_mul]
  have hcg0 : c 0 * g 0 =
      ⟪a • UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) 0, (hφ.fluctSliceV 0).toL2⟫_ℝ := by
    simp only [c, g, mul_zero, Real.exp_zero, mul_one, inner_smul_left, conj_trivial, w₀,
      UnitAddTorus.stokesEigenbasisH1_toL2]
  rw [hzeroT, mul_zero, zero_sub, hcg0] at hftc
  simp_rw [hdt, hconv, hvisc, intervalIntegral.integral_zero, add_zero]
  linarith [hftc, hsplit]

/-- Exact time-integral of `‖exactSingleModeDecay d hd ν a t‖^2` on `[0, t]`. -/
theorem integral_norm_sq_exactSingleModeDecay (d : ℕ) (hd : 2 ≤ d) {ν : ℝ} (hν : 0 < ν)
    (a t : ℝ) :
    ∫ s in (0 : ℝ)..t, ‖exactSingleModeDecay d hd ν a s‖ ^ 2 =
      a ^ 2 * (1 - Real.exp (-2 * ν * UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) 0 * t)) /
        (2 * ν) := by
  let lam0 : ℝ := UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) 0
  have hnorm_sq (s : ℝ) : ‖exactSingleModeDecay d hd ν a s‖ ^ 2 =
      a ^ 2 * lam0 * Real.exp (-2 * ν * lam0 * s) := by
    rw [exactSingleModeDecay_def, norm_smul, mul_pow, UnitAddTorus.norm_sq_stokesEigenbasisH1,
      Real.norm_eq_abs, sq_abs, mul_pow, ← Real.exp_nat_mul]
    have hexp : (2 : ℕ) * (-ν * lam0 * s) = -2 * ν * lam0 * s := by push_cast; ring
    rw [hexp]; ring
  simp_rw [hnorm_sq]
  let F : ℝ → ℝ := fun s ↦ -(a ^ 2 / (2 * ν)) * Real.exp (-2 * ν * lam0 * s)
  have hF_deriv (s : ℝ) : HasDerivAt F (a ^ 2 * lam0 * Real.exp (-2 * ν * lam0 * s)) s := by
    have h1 : HasDerivAt (fun r : ℝ ↦ -2 * ν * lam0 * r) (-2 * ν * lam0) s := by
      simpa using (hasDerivAt_id s).const_mul (-2 * ν * lam0)
    have h2 : HasDerivAt (fun r : ℝ ↦ Real.exp (-2 * ν * lam0 * r))
        (Real.exp (-2 * ν * lam0 * s) * (-2 * ν * lam0)) s := h1.exp
    have h3 := h2.const_mul (-(a ^ 2 / (2 * ν)))
    refine h3.congr_deriv ?_
    field_simp [hν.ne']
  have hcont : Continuous (fun s : ℝ ↦ a ^ 2 * lam0 * Real.exp (-2 * ν * lam0 * s)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF_deriv s)
    (hcont.intervalIntegrable 0 t)]
  dsimp [F]
  rw [mul_zero, Real.exp_zero, mul_one]
  ring

/-- `exactSingleModeDecay` satisfies the repaired Leray-Hopf energy inequality (with equality). -/
theorem isEnergyInequality_exactSingleModeDecay (d : ℕ) (hd : 2 ≤ d) {ν : ℝ} (hν : 0 < ν)
    (T a : ℝ) :
    IsEnergyInequality d ν T (a • UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) 0)
      (exactSingleModeDecay d hd ν a) := by
  rw [isEnergyInequality_def]
  intro t _
  let lam0 : ℝ := UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) 0
  have hw₀_norm : ‖UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) 0‖ = 1 :=
    (UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi)).orthonormal.1 0
  have hl2 (s : ℝ) : ‖(exactSingleModeDecay d hd ν a s).toL2‖ ^ 2 =
      a ^ 2 * Real.exp (-2 * ν * lam0 * s) := by
    rw [exactSingleModeDecay_def, map_smul, UnitAddTorus.stokesEigenbasisH1_toL2, norm_smul,
      hw₀_norm, mul_one, Real.norm_eq_abs, sq_abs, mul_pow, ← Real.exp_nat_mul]
    have hexp : (2 : ℕ) * (-ν * lam0 * s) = -2 * ν * lam0 * s := by push_cast; ring
    rw [hexp]
  have hu₀ : ‖a • UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) 0‖ ^ 2 = a ^ 2 := by
    rw [norm_smul, hw₀_norm, mul_one, Real.norm_eq_abs, sq_abs]
  rw [hl2 t, hu₀, integral_norm_sq_exactSingleModeDecay d hd hν a t]
  have hEq : (1 / 2 : ℝ) * (a ^ 2 * Real.exp (-2 * ν * lam0 * t)) +
      ν * (a ^ 2 * (1 - Real.exp (-2 * ν * lam0 * t)) / (2 * ν)) = (1 / 2 : ℝ) * a ^ 2 := by
    field_simp [hν.ne']; ring
  linarith

/-- Erratum 1 (`lop83.tex:612`, Def. 2.2 eq. (4)): every nonzero `exactSingleModeDecay` violates
the literal energy inequality with fixed upper integration limit `T`. -/
theorem not_isEnergyInequalityLiteral_exactSingleModeDecay (d : ℕ) (hd : 2 ≤ d)
    {ν T a : ℝ} (hν : 0 < ν) (hT : 0 < T) (ha : a ≠ 0) :
    ¬ IsEnergyInequalityLiteral d ν T (a • UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) 0)
      (exactSingleModeDecay d hd ν a) := by
  rw [isEnergyInequalityLiteral_def]
  intro hlit
  have h0 := hlit 0 ⟨le_rfl, hT.le⟩
  let lam0 : ℝ := UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) 0
  have hlam0 : 0 < lam0 := UnitAddTorus.stokesEigenvalue_pos d hd Real.two_pi_pos.ne' 0
  have hw₀_norm : ‖UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) 0‖ = 1 :=
    (UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi)).orthonormal.1 0
  have hnorm0 : ‖(exactSingleModeDecay d hd ν a 0).toL2‖ ^ 2 = a ^ 2 := by
    rw [exactSingleModeDecay_def, mul_zero, Real.exp_zero, mul_one, map_smul,
      UnitAddTorus.stokesEigenbasisH1_toL2, norm_smul, hw₀_norm, mul_one, Real.norm_eq_abs, sq_abs]
  have hu₀ : ‖a • UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) 0‖ ^ 2 = a ^ 2 := by
    rw [norm_smul, hw₀_norm, mul_one, Real.norm_eq_abs, sq_abs]
  rw [hnorm0, hu₀, integral_norm_sq_exactSingleModeDecay d hd hν a T] at h0
  have hexp_lt : Real.exp (-2 * ν * lam0 * T) < 1 := by
    rw [Real.exp_lt_one_iff]
    have hpos : 0 < 2 * ν * lam0 * T := by positivity
    linarith
  have hdiss_pos : 0 < ν * (a ^ 2 * (1 - Real.exp (-2 * ν * lam0 * T)) / (2 * ν)) := by
    have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    have h1 : 0 < 1 - Real.exp (-2 * ν * lam0 * T) := sub_pos.2 hexp_lt
    positivity
  linarith

end Erratum1

/-! ### 2. Erratum 2: Time-Independent Literal Output Encoder/Decoder (`lop83.tex:670-696`) -/

section Erratum2

private theorem timeMeasure_real_Ioc {T : ℝ} (hT : 0 ≤ T) :
    (timeMeasure T).real (Set.Ioc 0 T) = T := by
  rw [Measure.real_def, timeMeasure_def, Measure.restrict_apply measurableSet_Ioc, Set.inter_self,
    Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT]

private theorem inner_constTimeY {d : ℕ} {T : ℝ} (hT : 0 ≤ T) (v w : V d) :
    ⟪constTimeY d T v, constTimeY d T w⟫_ℝ = T * ⟪v, w⟫_ℝ := by
  rw [constTimeY_def, constTimeY_def,
    L2.inner_indicatorConstLp_indicatorConstLp measurableSet_Ioc measurableSet_Ioc
      (measure_lt_top (timeMeasure T) (Set.Ioc 0 T)).ne
      (measure_lt_top (timeMeasure T) (Set.Ioc 0 T)).ne,
    Set.inter_self, timeMeasure_real_Ioc hT, smul_eq_mul]

/-- Erratum 2 (`lop83.tex:671,683`): `encoderYLiteral` is not 1-Lipschitz whenever `1 < T` and
`1 ≤ dY`. -/
theorem not_lipschitzWith_one_encoderYLiteral (d : ℕ) (hd : 2 ≤ d) {T : ℝ} (hT : 1 < T)
    {dY : ℕ} (hdY : 1 ≤ dY) :
    ¬ LipschitzWith 1 (encoderYLiteral d hd T dY) := by
  intro hlip
  let w₀ : V d := UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) 0
  let y : Y d T := constTimeY d T w₀
  have hT0 : 0 ≤ T := by linarith
  have hnorm_sq : ‖y‖ ^ 2 = T * UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_constTimeY hT0, real_inner_self_eq_norm_sq,
      UnitAddTorus.norm_sq_stokesEigenbasisH1]
  have hlam0 : 1 ≤ UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) 0 :=
    UnitAddTorus.one_le_stokesEigenvalue_two_pi d hd 0
  have hgt1 : 1 < ‖y‖ ^ 2 := by rw [hnorm_sq]; nlinarith
  have hdist := hlip.dist_le_mul y 0
  have hzero : encoderYLiteral d hd T dY 0 = 0 := by
    ext i; simp [encoderYLiteral_apply]
  rw [NNReal.coe_one, one_mul, hzero, dist_zero_right, dist_zero_right] at hdist
  have hcoord : ‖y‖ ^ 2 ≤ ‖encoderYLiteral d hd T dY y‖ := by
    have h1 := PiLp.norm_apply_le (encoderYLiteral d hd T dY y) ⟨0, hdY⟩
    rw [encoderYLiteral_apply, Real.norm_eq_abs] at h1
    change |⟪y, y⟫_ℝ| ≤ _ at h1
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at h1
    exact h1
  have hy_le : ‖y‖ ^ 2 ≤ ‖y‖ := hcoord.trans hdist
  nlinarith [norm_nonneg y]

/-- Erratum 2 (`lop83.tex:672,683`): `decoderYLiteral` is not 1-Lipschitz whenever `1 < T` and
`1 ≤ dY`. -/
theorem not_lipschitzWith_one_decoderYLiteral (d : ℕ) (hd : 2 ≤ d) {T : ℝ} (hT : 1 < T)
    {dY : ℕ} (hdY : 1 ≤ dY) :
    ¬ LipschitzWith 1 (decoderYLiteral d hd T dY) := by
  intro hlip
  let b : EuclideanSpace ℝ (Fin dY) := EuclideanSpace.single ⟨0, hdY⟩ (1 : ℝ)
  have hdist := hlip.dist_le_mul b 0
  have hzero : decoderYLiteral d hd T dY 0 = 0 := by
    simp [decoderYLiteral_def]
  have hb_norm : ‖b‖ = 1 := by simp [b]
  have hdec : decoderYLiteral d hd T dY b =
      constTimeY d T (UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) 0) := by
    rw [decoderYLiteral_def, Finset.sum_eq_single ⟨0, hdY⟩]
    · simp [b]
    · intro i _ hi
      have : b i = 0 := by simp [b, hi]
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [NNReal.coe_one, one_mul, hzero, dist_zero_right, dist_zero_right, hb_norm, hdec] at hdist
  have hT0 : 0 ≤ T := by linarith
  have hnorm_sq : ‖constTimeY d T (UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) 0)‖ ^ 2 =
      T * UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_constTimeY hT0, real_inner_self_eq_norm_sq,
      UnitAddTorus.norm_sq_stokesEigenbasisH1]
  have hlam0 : 1 ≤ UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) 0 :=
    UnitAddTorus.one_le_stokesEigenvalue_two_pi d hd 0
  nlinarith [norm_nonneg (constTimeY d T (UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) 0))]

/-- Erratum 2 (`lop83.tex:670-696`): for every `T > 0`, there exists a nonzero time-varying
`y ∈ Y d T` orthogonal to the range of `decoderYLiteral d hd T dY` for every `dY : ℕ`. -/
theorem exists_nonconstant_Y_orth_range_decoderYLiteral (d : ℕ) (hd : 2 ≤ d)
    {T : ℝ} (hT : 0 < T) :
    ∃ y : Y d T, y ≠ 0 ∧ ∀ (dY : ℕ) (b : EuclideanSpace ℝ (Fin dY)),
      ⟪y, decoderYLiteral d hd T dY b⟫_ℝ = 0 := by
  let I₁ : Set ℝ := Set.Ioc 0 (T / 2)
  let I₂ : Set ℝ := Set.Ioc (T / 2) T
  have hI₁ : MeasurableSet I₁ := measurableSet_Ioc
  have hI₂ : MeasurableSet I₂ := measurableSet_Ioc
  have hI₁_lt : timeMeasure T I₁ ≠ (∞ : ℝ≥0∞) := (measure_lt_top (timeMeasure T) I₁).ne
  have hI₂_lt : timeMeasure T I₂ ≠ (∞ : ℝ≥0∞) := (measure_lt_top (timeMeasure T) I₂).ne
  let w₀ : V d := UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) 0
  let f₁ : Y d T := indicatorConstLp 2 hI₁ hI₁_lt w₀
  let f₂ : Y d T := indicatorConstLp 2 hI₂ hI₂_lt w₀
  have hI₁_sub : I₁ ⊆ Set.Ioc 0 T := fun t ht ↦ ⟨ht.1, ht.2.trans (by linarith)⟩
  have hI₂_sub : I₂ ⊆ Set.Ioc 0 T := fun t ht ↦ ⟨lt_trans (by positivity) ht.1, ht.2⟩
  have hmeas₁ : (timeMeasure T).real I₁ = T / 2 := by
    rw [Measure.real_def, timeMeasure_def, Measure.restrict_apply hI₁,
      Set.inter_eq_left.2 hI₁_sub, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by positivity)]
  have hmeas₂ : (timeMeasure T).real I₂ = T / 2 := by
    rw [Measure.real_def, timeMeasure_def, Measure.restrict_apply hI₂,
      Set.inter_eq_left.2 hI₂_sub, Real.volume_Ioc,
      show T - T / 2 = T / 2 by ring, ENNReal.toReal_ofReal (by positivity)]
  have hdisj : I₁ ∩ I₂ = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun t ht ↦ by linarith [ht.1.2, ht.2.1]
  have horth_f : ⟪f₁, f₂⟫_ℝ = 0 := by
    rw [L2.inner_indicatorConstLp_indicatorConstLp hI₁ hI₂ hI₁_lt hI₂_lt, hdisj]
    simp
  have hne : f₁ - f₂ ≠ 0 := by
    intro h0
    have hsq : ‖f₁ - f₂‖ ^ 2 = 0 := by rw [h0, norm_zero, zero_pow (by norm_num)]
    rw [norm_sub_sq_real, horth_f, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      L2.inner_indicatorConstLp_indicatorConstLp hI₁ hI₁ hI₁_lt hI₁_lt,
      L2.inner_indicatorConstLp_indicatorConstLp hI₂ hI₂ hI₂_lt hI₂_lt,
      Set.inter_self, Set.inter_self, hmeas₁, hmeas₂,
      real_inner_self_eq_norm_sq, UnitAddTorus.norm_sq_stokesEigenbasisH1] at hsq
    have hlam0 : 0 < UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) 0 :=
      UnitAddTorus.stokesEigenvalue_pos d hd Real.two_pi_pos.ne' 0
    have hpos : 0 < T * UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) 0 := mul_pos hT hlam0
    simp only [smul_eq_mul] at hsq
    linarith
  refine ⟨f₁ - f₂, hne, fun dY b ↦ ?_⟩
  rw [decoderYLiteral_def, inner_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [inner_smul_right, inner_sub_left, constTimeY_def,
    L2.inner_indicatorConstLp_indicatorConstLp hI₁ measurableSet_Ioc hI₁_lt
      (measure_lt_top (timeMeasure T) (Set.Ioc 0 T)).ne,
    L2.inner_indicatorConstLp_indicatorConstLp hI₂ measurableSet_Ioc hI₂_lt
      (measure_lt_top (timeMeasure T) (Set.Ioc 0 T)).ne,
    Set.inter_eq_left.2 hI₁_sub, Set.inter_eq_left.2 hI₂_sub, hmeas₁, hmeas₂, sub_self, mul_zero]

end Erratum2

/-! ### 3. Erratum 3: Omitted `(ν, T)` Prefactor (`lop83.tex:983,1000,1205,1302`) -/

section Erratum3

/-- For single-mode initial data `a • w₀`, the `m`-mode Galerkin ODE (`m ≥ 1`) has the exact
exponential decay trajectory on mode `0` and `0` on modes `k > 0`. -/
theorem exactSingleModeDecay_eq_galerkinCoeffSol (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3)
    {ν T : ℝ} (hν : 0 ≤ ν) (hT : 0 ≤ T) {m : ℕ} (hm : 1 ≤ m) (a : ℝ) :
    ∀ t ∈ Set.Icc 0 T,
      galerkinCoeffSol d hd hd3 ν T hT m
        (a • UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) 0) t =
        (a * Real.exp (-ν * UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) 0 * t)) •
          EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ) := by
  let lam0 : ℝ := UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) 0
  let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)
  let c : ℝ → ℝ := fun t ↦ a * Real.exp (-ν * lam0 * t)
  let x : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ c t • e₀
  have hsum_x (t : ℝ) : galerkinBasisSumV d hd m (x t) = exactSingleModeDecay d hd ν a t := by
    rw [galerkinBasisSumV_def, Finset.sum_eq_single ⟨0, hm⟩]
    · simp [x, c, e₀, exactSingleModeDecay_def, lam0]
    · intro k _ hk
      have h0 : x t k = 0 := by simp [x, e₀, PiLp.smul_apply, hk]
      simp [h0]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hx_cont : ContinuousOn x (Set.Icc 0 T) := by
    have hc : Continuous c := by dsimp [c]; fun_prop
    exact (hc.smul continuous_const).continuousOn
  have hx0 : x 0 = encoderH d hd m (a • UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) 0) := by
    ext k
    rw [encoderH_apply, inner_smul_left, conj_trivial]
    have horth := (orthonormal_iff_ite.1
      (UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi)).orthonormal) 0 k.1
    rw [horth]
    by_cases hk : k = ⟨0, hm⟩
    · subst hk; simp [x, c, e₀]
    · have hk' : (0 : ℕ) ≠ k.1 := fun h ↦ hk (Fin.ext h.symm)
      simp [x, e₀, PiLp.smul_apply, hk, hk']
  have hx_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt x (galerkinCoeffField d hd ν m (x t)) (Set.Icc 0 T) t := fun t _ ↦ by
    have hc_deriv : HasDerivAt c (-ν * lam0 * c t) t := by
      have h1 : HasDerivAt (fun r : ℝ ↦ -ν * lam0 * r) (-ν * lam0) t := by
        simpa using (hasDerivAt_id t).const_mul (-ν * lam0)
      simpa [c, mul_assoc, mul_left_comm, mul_comm] using (h1.exp).const_mul a
    have hfield : galerkinCoeffField d hd ν m (x t) = (-ν * lam0 * c t) • e₀ := by
      ext k
      rw [galerkinCoeffField_apply, hsum_x t, exactSingleModeDecay_def,
        UnitAddTorus.stokesConvective_smul_left, UnitAddTorus.stokesConvective_smul_mid,
        UnitAddTorus.stokesConvective_stokesEigenbasisH1_self, mul_zero, mul_zero, sub_zero]
      by_cases hk : k = ⟨0, hm⟩
      · subst hk; simp [x, c, e₀, lam0]
      · simp [x, e₀, PiLp.smul_apply, hk]
    rw [hfield]
    exact (hc_deriv.smul_const e₀).hasDerivWithinAt
  have heq := eqOn_galerkinCoeffSol_of_hasDerivWithinAt d hd hd3 hν hT m
    (a • UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) 0) hx_cont hx0 hx_deriv
  intro t ht
  exact (heq ht).symm

/-- Witness of `(ν, T)` satisfying the amplification condition `2ν < 1 - exp(-2νT)` of Erratum 3
(`ν = 1/4, T = 4`). -/
theorem exists_nu_T_prefactor_violation :
    ∃ ν > 0, ∃ T > 0, 2 * ν < 1 - Real.exp (-2 * ν * T) := by
  refine ⟨1 / 4, by norm_num, 4, by norm_num, ?_⟩
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hexp_pos : 0 < Real.exp 2 := Real.exp_pos 2
  have hinv : Real.exp (-2 : ℝ) ≤ 1 / 3 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h3
  have heq : -2 * (1 / 4 : ℝ) * 4 = -2 := by norm_num
  rw [heq]
  linarith

/-- Erratum 3 (`lop83.tex:983,1000,1205,1302`, Remarks 3.2–3.3): whenever
`2ν < 1 - exp(-2νT)`, for every `C : ℝ` and every Galerkin order `m ≥ 1`, there exist `R > 0`
and initial data `u₀, v₀ ∈ closedBall 0 R` whose exact Leray-Hopf and `m`-mode Galerkin solutions
in `Y d T` violate both `exp(C R²)` and `exp(C R⁴ λ_{m-1})` without a `(ν, T)` prefactor. -/
theorem disproof_lipschitz_without_prefactor (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3)
    {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) (hamp : 2 * ν < 1 - Real.exp (-2 * ν * T))
    {m : ℕ} (hm : 1 ≤ m) (C : ℝ) :
    ∃ R > 0, ∃ u₀ v₀ : H d,
      u₀ ∈ Metric.closedBall (0 : H d) R ∧
      v₀ ∈ Metric.closedBall (0 : H d) R ∧
      ∃ (uY vY : Y d T),
        IsLerayHopfWeakSol d ν T u₀ (exactSingleModeDecay d hd ν R) ∧
        IsLerayHopfWeakSol d ν T v₀ (exactSingleModeDecay d hd ν 0) ∧
        (∀ t ∈ Set.Icc 0 T,
          galerkinBasisSumV d hd m (galerkinCoeffSol d hd hd3 ν T hT.le m u₀ t) =
            exactSingleModeDecay d hd ν R t ∧
          galerkinBasisSumV d hd m (galerkinCoeffSol d hd hd3 ν T hT.le m v₀ t) =
            exactSingleModeDecay d hd ν 0 t) ∧
        ((uY : ℝ → V d) =ᵐ[timeMeasure T] exactSingleModeDecay d hd ν R) ∧
        ((vY : ℝ → V d) =ᵐ[timeMeasure T] exactSingleModeDecay d hd ν 0) ∧
        Real.exp (C * R ^ 2) * ‖u₀ - v₀‖ < ‖uY - vY‖ ∧
        Real.exp (C * R ^ 4 * UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) (m - 1)) *
            ‖u₀ - v₀‖ < ‖uY - vY‖ := by
  let lam0 : ℝ := UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) 0
  let lamM : ℝ := UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) (m - 1)
  have hlam0 : 1 ≤ lam0 := UnitAddTorus.one_le_stokesEigenvalue_two_pi d hd 0
  have hexp_le : Real.exp (-2 * ν * lam0 * T) ≤ Real.exp (-2 * ν * T) :=
    Real.exp_le_exp.2 (by nlinarith [mul_pos hν hT])
  let α : ℝ := (1 - Real.exp (-2 * ν * lam0 * T)) / (2 * ν)
  have hα_gt : 1 < α := by
    rw [one_lt_div (by positivity)]
    linarith
  have hlog_pos : 0 < Real.log α := Real.log_pos hα_gt
  let K : ℝ := max (|C| * 2) (|C| * lamM * 2) + 1
  have hK_pos : 0 < K := by
    have hlamM : 0 ≤ lamM := (UnitAddTorus.stokesEigenvalue_pos d hd Real.two_pi_pos.ne' (m - 1)).le
    positivity
  let R : ℝ := min 1 (Real.sqrt (Real.log α / (2 * K)))
  have hR_pos : 0 < R := lt_min one_pos (Real.sqrt_pos.2 (div_pos hlog_pos (by positivity)))
  have hR_le1 : R ≤ 1 := min_le_left _ _
  have hR_sq_le : R ^ 2 ≤ Real.log α / (2 * K) := by
    calc R ^ 2 ≤ (Real.sqrt (Real.log α / (2 * K))) ^ 2 :=
          pow_le_pow_left₀ hR_pos.le (min_le_right _ _) 2
      _ = Real.log α / (2 * K) := Real.sq_sqrt (div_nonneg hlog_pos.le (by positivity))
  have hR4_le : R ^ 4 ≤ R ^ 2 := by
    have : R ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg R]
  have hexp1_sq : (Real.exp (C * R ^ 2)) ^ 2 < α := by
    rw [← Real.exp_nat_mul, show (2 : ℕ) * (C * R ^ 2) = 2 * C * R ^ 2 by push_cast; ring,
      ← Real.exp_log (lt_trans zero_lt_one hα_gt), Real.exp_lt_exp]
    have h1 : 2 * C * R ^ 2 ≤ (|C| * 2) * R ^ 2 := by
      have := le_abs_self C; nlinarith [sq_nonneg R]
    have h2 : (|C| * 2) * R ^ 2 < K * R ^ 2 := by
      have : |C| * 2 < K := by dsimp [K]; linarith [le_max_left (|C| * 2) (|C| * lamM * 2)]
      exact mul_lt_mul_of_pos_right this (sq_pos_of_pos hR_pos)
    have h3 : K * R ^ 2 ≤ Real.log α / 2 := by
      calc K * R ^ 2 ≤ K * (Real.log α / (2 * K)) := mul_le_mul_of_nonneg_left hR_sq_le hK_pos.le
        _ = Real.log α / 2 := by field_simp [hK_pos.ne']
    linarith
  have hexp2_sq : (Real.exp (C * R ^ 4 * lamM)) ^ 2 < α := by
    have hlamM : 0 ≤ lamM := (UnitAddTorus.stokesEigenvalue_pos d hd Real.two_pi_pos.ne' (m - 1)).le
    rw [← Real.exp_nat_mul, show (2 : ℕ) * (C * R ^ 4 * lamM) = 2 * C * lamM * R ^ 4 by
      push_cast; ring, ← Real.exp_log (lt_trans zero_lt_one hα_gt), Real.exp_lt_exp]
    have h1 : 2 * C * lamM * R ^ 4 ≤ (|C| * lamM * 2) * R ^ 2 := by
      have hC := le_abs_self C
      have ha : 2 * C * lamM * R ^ 4 ≤ (|C| * lamM * 2) * R ^ 4 := by
        nlinarith [mul_nonneg hlamM (pow_nonneg hR_pos.le 4)]
      exact ha.trans (mul_le_mul_of_nonneg_left hR4_le (by positivity))
    have h2 : (|C| * lamM * 2) * R ^ 2 < K * R ^ 2 := by
      have : |C| * lamM * 2 < K := by dsimp [K]; linarith [le_max_right (|C| * 2) (|C| * lamM * 2)]
      exact mul_lt_mul_of_pos_right this (sq_pos_of_pos hR_pos)
    have h3 : K * R ^ 2 ≤ Real.log α / 2 := by
      calc K * R ^ 2 ≤ K * (Real.log α / (2 * K)) := mul_le_mul_of_nonneg_left hR_sq_le hK_pos.le
        _ = Real.log α / 2 := by field_simp [hK_pos.ne']
    linarith
  let u₀ : H d := R • UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) 0
  let v₀ : H d := 0
  have hw₀_norm : ‖UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) 0‖ = 1 :=
    (UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi)).orthonormal.1 0
  have hu₀_norm : ‖u₀‖ = R := by
    rw [norm_smul, hw₀_norm, mul_one, Real.norm_of_nonneg hR_pos.le]
  let hu_mem := memLp_exactSingleModeDecay d hd ν T R
  let hv_mem := memLp_exactSingleModeDecay d hd ν T 0
  let uY : Y d T := hu_mem.toLp (exactSingleModeDecay d hd ν R)
  let vY : Y d T := hv_mem.toLp (exactSingleModeDecay d hd ν 0)
  have hvY_zero : vY = 0 := by
    refine Lp.ext (Filter.EventuallyEq.trans hv_mem.coeFn_toLp ?_)
    refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero (V d) 2 (timeMeasure T)).symm
    exact Eventually.of_forall fun t ↦ by simp [exactSingleModeDecay_def]
  have huY_sq : ‖uY‖ ^ 2 = R ^ 2 * α := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcongr : ∫ t, ⟪(uY : ℝ → V d) t, (uY : ℝ → V d) t⟫_ℝ ∂(timeMeasure T) =
        ∫ t, ‖exactSingleModeDecay d hd ν R t‖ ^ 2 ∂(timeMeasure T) :=
      integral_congr_ae (hu_mem.coeFn_toLp.mono fun t ht ↦ by
        dsimp only; rw [ht, real_inner_self_eq_norm_sq])
    rw [hcongr, timeMeasure_def, ← intervalIntegral.integral_of_le hT.le,
      integral_norm_sq_exactSingleModeDecay d hd hν R T]
    dsimp [α, lam0]; ring
  refine ⟨R, hR_pos, u₀, v₀, ?_, ?_, uY, vY, ?_, ?_, ?_, hu_mem.coeFn_toLp, hv_mem.coeFn_toLp,
    ?_, ?_⟩
  · rw [mem_closedBall, dist_zero_right, hu₀_norm]
  · rw [mem_closedBall, dist_zero_right, norm_zero]; exact hR_pos.le
  · rw [isLerayHopfWeakSol_def]
    exact ⟨isWeakNS_exactSingleModeDecay d hd ν hT R,
      isEnergyInequality_exactSingleModeDecay d hd hν T R⟩
  · have hv₀ : v₀ = (0 : ℝ) • UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) 0 := by
      simp [v₀]
    rw [hv₀, isLerayHopfWeakSol_def]
    exact ⟨isWeakNS_exactSingleModeDecay d hd ν hT 0,
      isEnergyInequality_exactSingleModeDecay d hd hν T 0⟩
  · intro t ht
    have hgalR := exactSingleModeDecay_eq_galerkinCoeffSol d hd hd3 hν.le hT.le hm R t ht
    have hgal0 := exactSingleModeDecay_eq_galerkinCoeffSol d hd hd3 hν.le hT.le hm 0 t ht
    rw [zero_smul] at hgal0
    refine ⟨?_, ?_⟩
    · rw [hgalR, galerkinBasisSumV_def, Finset.sum_eq_single ⟨0, hm⟩]
      · simp [exactSingleModeDecay_def]
      · intro k _ hk; simp [PiLp.smul_apply, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [hgal0, galerkinBasisSumV_def, Finset.sum_eq_single ⟨0, hm⟩]
      · simp [exactSingleModeDecay_def]
      · intro k _ hk; simp
      · intro h; exact absurd (Finset.mem_univ _) h
  · rw [sub_zero, hvY_zero, sub_zero, hu₀_norm]
    have hsq : (Real.exp (C * R ^ 2) * R) ^ 2 < ‖uY‖ ^ 2 := by
      rw [mul_pow, huY_sq]; nlinarith [sq_pos_of_pos hR_pos]
    nlinarith [norm_nonneg uY, mul_pos (Real.exp_pos (C * R ^ 2)) hR_pos]
  · rw [sub_zero, hvY_zero, sub_zero, hu₀_norm]
    have hsq : (Real.exp (C * R ^ 4 * lamM) * R) ^ 2 < ‖uY‖ ^ 2 := by
      rw [mul_pow, huY_sq]; nlinarith [sq_pos_of_pos hR_pos]
    nlinarith [norm_nonneg uY, mul_pos (Real.exp_pos (C * R ^ 4 * lamM)) hR_pos]

end Erratum3

end Papers.arxiv_2306_10685
