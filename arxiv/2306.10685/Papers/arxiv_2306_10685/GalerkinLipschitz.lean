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

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Galerkin Solution Operators, Invariance, and Quantitative Lipschitz Bounds (`arXiv:2306.10685`)

This module completes Sections 3.1–3.2 (`lop83.tex:843-1008`) of `arXiv:2306.10685`:

* `galerkinSol` and `galerkinSolOp`: the `V`-valued Galerkin trajectory $u^m(t)$ and its
  $Y = L^2(0, T; V)$ solution operator $\Psi^m$.
* `galerkinSol_energy_eq`, `isEnergyInequality_galerkinSol`, `norm_galerkinSolOp_le`: the exact
  $m$-dimensional energy equality and uniform $L^2(0, T; V)$ bound (`eq. (18)`).
* `galerkinSol_weak_identity`, `isLerayHopfWeakSol_galerkinSol_of_invariant`,
  `IsConvectivelyInvariantModeSet`, `galerkinSol_eq_higher_of_invariant`,
  `isLerayHopfWeakSol_galerkinSol_of_invariantModeSet`: exact projected weak identity and
  convective invariance criteria for finite-mode Leray-Hopf weak solutions.
* `galerkinSol_two_diff_bound`, `exists_lipschitzOnWith_galerkinSolOp_two`,
  `galerkinSol_three_diff_bound`, `exists_lipschitzOnWith_galerkinSolOp_three`: Lemma 3.1
  (`ICNS:lips`) in dimensions $d = 2$ (uniform in $m$ and $T$) and $d = 3$ (exponential in
  $R^4 \lambda_{m-1} / \nu^4$, uniform in $T$).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Real UnitAddTorus

namespace Papers.arxiv_2306_10685

/-! ### 1. Galerkin Trajectory `galerkinSol` and Solution Operator `galerkinSolOp` -/

section GalerkinSolutionOperator

private theorem continuous_galerkinBasisSumV (d : ℕ) (hd : 2 ≤ d) (m : ℕ) :
    Continuous (galerkinBasisSumV d hd m) := by
  have heq : galerkinBasisSumV d hd m =
      fun c ↦ ∑ i : Fin m, c i • UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) i.1 := by
    funext c; exact galerkinBasisSumV_def d hd m c
  rw [heq]
  exact continuous_finsetSum Finset.univ fun i _ ↦
    (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).smul continuous_const

/-- The $m$-mode Galerkin velocity trajectory $u^m(t) = \sum_{k < m} d^m_k(t) w_k \in V$
(`lop83.tex:851`). -/
def galerkinSol (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3) (ν T : ℝ) (hT : 0 ≤ T) (m : ℕ)
    (u₀ : H d) (t : ℝ) : V d :=
  galerkinBasisSumV d hd m (galerkinCoeffSol d hd hd3 ν T hT m u₀ t)

/-- Definitional unfolding of `galerkinSol`. -/
theorem galerkinSol_def (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3) (ν T : ℝ) (hT : 0 ≤ T) (m : ℕ)
    (u₀ : H d) (t : ℝ) :
    galerkinSol d hd hd3 ν T hT m u₀ t =
      galerkinBasisSumV d hd m (galerkinCoeffSol d hd hd3 ν T hT m u₀ t) := by
  rfl

/-- `galerkinSol` depends on `u₀` only through `projH d hd m u₀`. -/
theorem galerkinSol_projH (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3) (ν T : ℝ) (hT : 0 ≤ T) (m : ℕ)
    (u₀ : H d) (t : ℝ) :
    galerkinSol d hd hd3 ν T hT m (projH d hd m u₀) t =
      galerkinSol d hd hd3 ν T hT m u₀ t := by
  simp only [galerkinSol_def, galerkinCoeffSol_projH]

/-- Initial value of `galerkinSol` in `H d`: `(u^m 0).toL2 = projH d hd m u₀`. -/
@[simp]
theorem galerkinSol_zero_toL2 (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3) (ν T : ℝ) (hT : 0 ≤ T)
    (m : ℕ) (u₀ : H d) :
    (galerkinSol d hd hd3 ν T hT m u₀ 0).toL2 = projH d hd m u₀ := by
  rw [galerkinSol_def, galerkinBasisSumV_toL2, galerkinCoeffSol_zero, projH_def]

/-- Continuity of `galerkinSol` on `[0, T]` with values in `V d`. -/
theorem continuousOn_galerkinSol (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3) (ν T : ℝ) (hT : 0 ≤ T)
    (m : ℕ) (u₀ : H d) :
    ContinuousOn (galerkinSol d hd hd3 ν T hT m u₀) (Set.Icc 0 T) :=
  (continuous_galerkinBasisSumV d hd m).comp_continuousOn
    (continuousOn_galerkinCoeffSol d hd hd3 ν T hT m u₀)

/-- `galerkinSol` belongs to $L^2(0, T; V)$. -/
theorem memLp_galerkinSol_two (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3) (ν T : ℝ) (hT : 0 ≤ T)
    (m : ℕ) (u₀ : H d) :
    MemLp (galerkinSol d hd hd3 ν T hT m u₀) 2 (timeMeasure T) := by
  have hcont := continuousOn_galerkinSol d hd hd3 ν T hT m u₀
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hmeas : AEStronglyMeasurable (galerkinSol d hd hd3 ν T hT m u₀) (timeMeasure T) := by
    rw [timeMeasure_def]
    exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  refine MemLp.of_bound hmeas C ?_
  rw [timeMeasure_def]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact hC t (Set.Ioc_subset_Icc_self ht)

/-- `t ↦ (galerkinSol ... t).toL2` belongs to $L^\infty(0, T; H)$. -/
theorem memLp_galerkinSol_top (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3) (ν T : ℝ) (hT : 0 ≤ T)
    (m : ℕ) (u₀ : H d) :
    MemLp (fun t ↦ (galerkinSol d hd hd3 ν T hT m u₀ t).toL2) ∞ (timeMeasure T) := by
  have heq : (fun t ↦ (galerkinSol d hd hd3 ν T hT m u₀ t).toL2) =
      fun t ↦ decoderH d hd m (galerkinCoeffSol d hd hd3 ν T hT m u₀ t) := by
    funext t; rw [galerkinSol_def, galerkinBasisSumV_toL2]
  rw [heq]
  have hcont : ContinuousOn (fun t ↦ decoderH d hd m (galerkinCoeffSol d hd hd3 ν T hT m u₀ t))
      (Set.Icc 0 T) :=
    (lipschitzWith_decoderH d hd m).continuous.comp_continuousOn
      (continuousOn_galerkinCoeffSol d hd hd3 ν T hT m u₀)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hmeas : AEStronglyMeasurable
      (fun t ↦ decoderH d hd m (galerkinCoeffSol d hd hd3 ν T hT m u₀ t)) (timeMeasure T) := by
    rw [timeMeasure_def]
    exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  refine memLp_top_of_bound hmeas C ?_
  rw [timeMeasure_def]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact hC t (Set.Ioc_subset_Icc_self ht)

/-- The $m$-mode Galerkin solution operator $\Psi^m : H \to Y = L^2(0, T; V)$
(`lop83.tex:913`). -/
def galerkinSolOp (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3) (ν T : ℝ) (hT : 0 ≤ T) (m : ℕ)
    (u₀ : H d) : Y d T :=
  (memLp_galerkinSol_two d hd hd3 ν T hT m u₀).toLp (galerkinSol d hd hd3 ν T hT m u₀)

/-- Definitional unfolding of `galerkinSolOp`. -/
theorem galerkinSolOp_def (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3) (ν T : ℝ) (hT : 0 ≤ T) (m : ℕ)
    (u₀ : H d) :
    galerkinSolOp d hd hd3 ν T hT m u₀ =
      (memLp_galerkinSol_two d hd hd3 ν T hT m u₀).toLp (galerkinSol d hd hd3 ν T hT m u₀) := by
  rfl

/-- Almost-everywhere representative of `galerkinSolOp` on `timeMeasure T`. -/
theorem galerkinSolOp_coeFn_ae (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3) (ν T : ℝ) (hT : 0 ≤ T)
    (m : ℕ) (u₀ : H d) :
    (galerkinSolOp d hd hd3 ν T hT m u₀ : ℝ → V d) =ᵐ[timeMeasure T]
      galerkinSol d hd hd3 ν T hT m u₀ :=
  (memLp_galerkinSol_two d hd hd3 ν T hT m u₀).coeFn_toLp

/-- `galerkinSolOp` depends on `u₀` only through `projH d hd m u₀`. -/
theorem galerkinSolOp_projH (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3) (ν T : ℝ) (hT : 0 ≤ T) (m : ℕ)
    (u₀ : H d) :
    galerkinSolOp d hd hd3 ν T hT m (projH d hd m u₀) =
      galerkinSolOp d hd hd3 ν T hT m u₀ := by
  refine Lp.ext ?_
  filter_upwards [galerkinSolOp_coeFn_ae d hd hd3 ν T hT m (projH d hd m u₀),
    galerkinSolOp_coeFn_ae d hd hd3 ν T hT m u₀] with t ht₁ ht₂
  rw [ht₁, ht₂, galerkinSol_projH]

/-- Squared $Y$-norm of `galerkinSolOp` expressed as a time integral over `[0, T]`. -/
theorem norm_sq_galerkinSolOp_eq (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3) (ν T : ℝ) (hT : 0 ≤ T)
    (m : ℕ) (u₀ : H d) :
    ‖galerkinSolOp d hd hd3 ν T hT m u₀‖ ^ 2 =
      ∫ t in (0 : ℝ)..T, ‖galerkinSol d hd hd3 ν T hT m u₀ t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le hT,
    ← timeMeasure_def]
  refine integral_congr_ae ?_
  filter_upwards [galerkinSolOp_coeFn_ae d hd hd3 ν T hT m u₀] with t ht
  rw [ht, real_inner_self_eq_norm_sq]

/-- Squared $Y$-distance between two Galerkin solutions expressed as a time integral. -/
theorem norm_sq_galerkinSolOp_sub_eq (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3) (ν T : ℝ) (hT : 0 ≤ T)
    (m : ℕ) (u₀ v₀ : H d) :
    ‖galerkinSolOp d hd hd3 ν T hT m u₀ - galerkinSolOp d hd hd3 ν T hT m v₀‖ ^ 2 =
      ∫ t in (0 : ℝ)..T,
        ‖galerkinSol d hd hd3 ν T hT m u₀ t - galerkinSol d hd hd3 ν T hT m v₀ t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le hT,
    ← timeMeasure_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (galerkinSolOp d hd hd3 ν T hT m u₀)
      (galerkinSolOp d hd hd3 ν T hT m v₀),
    galerkinSolOp_coeFn_ae d hd hd3 ν T hT m u₀,
    galerkinSolOp_coeFn_ae d hd hd3 ν T hT m v₀] with t hsub ht₁ ht₂
  rw [hsub, Pi.sub_apply, ht₁, ht₂, real_inner_self_eq_norm_sq]

end GalerkinSolutionOperator

/-! ### 2. Exact Galerkin Energy Equality and A Priori Bounds (`lop83.tex:878-895`) -/

section GalerkinEnergy

/-- Exact $m$-dimensional Galerkin energy equality on `[0, T]` (`lop83.tex:880`). -/
theorem galerkinSol_energy_eq (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3) {ν T : ℝ} (hν : 0 ≤ ν)
    (hT : 0 ≤ T) (m : ℕ) (u₀ : H d) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (1 / 2 : ℝ) * ‖(galerkinSol d hd hd3 ν T hT m u₀ t).toL2‖ ^ 2 +
        ν * ∫ s in (0 : ℝ)..t, ‖galerkinSol d hd hd3 ν T hT m u₀ s‖ ^ 2 =
      (1 / 2 : ℝ) * ‖projH d hd m u₀‖ ^ 2 := by
  let c := galerkinCoeffSol d hd hd3 ν T hT m u₀
  have hcont_f : ContinuousOn (fun r ↦ (1 / 2 : ℝ) * ‖c r‖ ^ 2) (Set.Icc 0 t) :=
    (continuousOn_const.mul
      (((continuousOn_galerkinCoeffSol d hd hd3 ν T hT m u₀).norm).pow 2)).mono
      (Set.Icc_subset_Icc_right ht.2)
  have hderiv : ∀ s ∈ Set.Ioo 0 t,
      HasDerivAt (fun r ↦ (1 / 2 : ℝ) * ‖c r‖ ^ 2)
        (-ν * ‖galerkinSol d hd hd3 ν T hT m u₀ s‖ ^ 2) s := fun s hs ↦ by
    have hd_c := hasDerivAt_galerkinCoeffSol d hd hd3 hν hT m u₀ ⟨hs.1, hs.2.trans_le ht.2⟩
    have hd_sq := hd_c.norm_sq.const_mul (1 / 2 : ℝ)
    convert hd_sq using 1
    rw [inner_self_galerkinCoeffField d hd hd3 ν m (c s), galerkinSol_def]
    ring
  have hint : IntervalIntegrable (fun s ↦ -ν * ‖galerkinSol d hd hd3 ν T hT m u₀ s‖ ^ 2)
      volume 0 t :=
    ((continuousOn_const.mul
      (((continuousOn_galerkinSol d hd hd3 ν T hT m u₀).norm).pow 2)).mono
      (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont_f hderiv hint
  rw [intervalIntegral.integral_const_mul] at hftc
  have ht_norm : ‖(galerkinSol d hd hd3 ν T hT m u₀ t).toL2‖ = ‖c t‖ :=
    norm_galerkinBasisSumV_toL2 d hd m (c t)
  have h0_norm : ‖projH d hd m u₀‖ = ‖c 0‖ := by
    rw [projH_def, norm_decoderH]
    dsimp only [c]
    rw [galerkinCoeffSol_zero]
  rw [ht_norm, h0_norm]
  linarith

/-- Every Galerkin solution satisfies the Leray-Hopf energy inequality (`eq. (18)`). -/
theorem isEnergyInequality_galerkinSol (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3) {ν T : ℝ}
    (hν : 0 ≤ ν) (hT : 0 ≤ T) (m : ℕ) (u₀ : H d) :
    IsEnergyInequality d ν T u₀ (galerkinSol d hd hd3 ν T hT m u₀) := by
  rw [isEnergyInequality_def]
  intro t ht
  rw [galerkinSol_energy_eq d hd hd3 hν hT m u₀ ht]
  have hle : ‖projH d hd m u₀‖ ^ 2 ≤ ‖u₀‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_projH_le d hd m u₀) 2
  linarith

/-- Uniform $L^2(0, T; V)$ bound `‖galerkinSolOp ... u₀‖ ≤ (1 / √(2ν)) ‖u₀‖` (`lop83.tex:915`). -/
theorem norm_galerkinSolOp_le (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3) {ν T : ℝ} (hν : 0 < ν)
    (hT : 0 ≤ T) (m : ℕ) (u₀ : H d) :
    ‖galerkinSolOp d hd hd3 ν T hT m u₀‖ ≤ (1 / Real.sqrt (2 * ν)) * ‖u₀‖ := by
  have hE := (isEnergyInequality_def _ _ _ _ _).1
    (isEnergyInequality_galerkinSol d hd hd3 hν.le hT m u₀) T (Set.right_mem_Icc.2 hT)
  have hint : ν * ‖galerkinSolOp d hd hd3 ν T hT m u₀‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u₀‖ ^ 2 := by
    rw [norm_sq_galerkinSolOp_eq]
    linarith [sq_nonneg ‖(galerkinSol d hd hd3 ν T hT m u₀ T).toL2‖]
  have hsq : ‖galerkinSolOp d hd hd3 ν T hT m u₀‖ ^ 2 ≤ ((1 / Real.sqrt (2 * ν)) * ‖u₀‖) ^ 2 := by
    rw [mul_pow, one_div, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * ν)]
    have h2ν : (0 : ℝ) < 2 * ν := by positivity
    rw [← div_eq_inv_mul, le_div_iff₀ h2ν]
    linarith
  nlinarith [norm_nonneg (galerkinSolOp d hd hd3 ν T hT m u₀),
    show 0 ≤ (1 / Real.sqrt (2 * ν)) * ‖u₀‖ by positivity]

end GalerkinEnergy

/-! ### 3. Projected Weak Identity and Convective Invariance Criteria -/

section ProjectedWeakIdentity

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

private theorem hasDerivAt_inner_fluctSliceV {d : ℕ} {T : ℝ}
    {φ : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hφ : IsSmoothDivFreeTestField d T φ)
    (w : V d) (t : ℝ) :
    HasDerivAt (fun r ↦ ⟪w.toL2, (hφ.fluctSliceV r).toL2⟫_ℝ)
      ⟪w.toL2, (hφ.fluctDtSliceV t).toL2⟫_ℝ t := by
  have hφ1 := ((isSmoothDivFreeTestField_def d T φ).1 hφ).1
  simp_rw [hφ.inner_fluctSliceV_L2_eq w.toL2, hφ.inner_fluctDtSliceV_eq w]
  have hcomp (i : Fin d) : HasDerivAt
      (fun r ↦ ∫ z, (w.toL2.comp i : UnitAddTorus (Fin d) → ℝ) z * φ r z i
        ∂(UnitAddTorus.periodicBoxMeasure d (2 * Real.pi)))
      (∫ z, (w.toL2.comp i : UnitAddTorus (Fin d) → ℝ) z * deriv (fun s ↦ φ s z i) t
        ∂(UnitAddTorus.periodicBoxMeasure d (2 * Real.pi))) t := by
    let μ := UnitAddTorus.periodicBoxMeasure d (2 * Real.pi)
    let g : UnitAddTorus (Fin d) → ℝ := (w.toL2.comp i : UnitAddTorus (Fin d) → ℝ)
    have hg_int : Integrable g μ := (Lp.memLp (w.toL2.comp i)).integrable one_le_two
    have hg_meas : AEStronglyMeasurable g μ := hg_int.aestronglyMeasurable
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
      Filter.Eventually.of_forall fun r ↦ hg_meas.mul (hphi_cont r).aestronglyMeasurable
    have hF_int : Integrable (fun z ↦ g z * φ t z i) μ := by
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hphi_cont t).continuousOn
      exact (hg_int.bdd_mul (hphi_cont t).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z ↦ hC z (mem_univ z))).congr
        (Filter.Eventually.of_forall fun z ↦ mul_comm _ _)
    have hF'_meas : AEStronglyMeasurable (fun z ↦ g z * deriv (fun s ↦ φ s z i) t) μ :=
      hg_meas.mul hdt_cont.aestronglyMeasurable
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
  exact HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hcomp i

private theorem continuous_inner_fluctDtSliceV {d : ℕ} {T : ℝ}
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

private theorem galerkinProjH1_eq_galerkinBasisSumV (d : ℕ) (hd : 2 ≤ d) (m : ℕ) (v : V d) :
    UnitAddTorus.galerkinProjH1 d hd (2 * Real.pi) m v =
      galerkinBasisSumV d hd m (encoderH d hd m v.toL2) := by
  rw [UnitAddTorus.galerkinProjH1_apply_eq, galerkinBasisSumV_def, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [encoderH_apply, real_inner_comm]

private theorem inner_galerkinBasisSumV_right (d : ℕ) (hd : 2 ≤ d) (m : ℕ)
    (c : EuclideanSpace ℝ (Fin m)) (v : V d) :
    ⟪galerkinBasisSumV d hd m c, v⟫_ℝ =
      ⟪galerkinBasisSumV d hd m c, galerkinBasisSumV d hd m (encoderH d hd m v.toL2)⟫_ℝ := by
  calc ⟪galerkinBasisSumV d hd m c, v⟫_ℝ
      = ∑ k : Fin m, ⟪c k • UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) k.1, v⟫_ℝ := by
        rw [galerkinBasisSumV_def, sum_inner]
    _ = ∑ k : Fin m, UnitAddTorus.stokesEigenvalue d hd (2 * Real.pi) k.1 *
          (c k * encoderH d hd m v.toL2 k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [inner_smul_left, conj_trivial, UnitAddTorus.inner_stokesEigenbasisH1_left,
          encoderH_apply, real_inner_comm (UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) k.1)
            v.toL2]
        ring
    _ = ⟪galerkinBasisSumV d hd m c,
          galerkinBasisSumV d hd m (encoderH d hd m v.toL2)⟫_ℝ := by
        rw [inner_galerkinBasisSumV_eq]

private theorem inner_galerkinBasisSumV_toL2_right (d : ℕ) (hd : 2 ≤ d) (m : ℕ)
    (c : EuclideanSpace ℝ (Fin m)) (x : H d) :
    ⟪(galerkinBasisSumV d hd m c).toL2, x⟫_ℝ = ⟪c, encoderH d hd m x⟫_ℝ := by
  rw [galerkinBasisSumV_toL2, decoderH_def, sum_inner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_smul_left, conj_trivial, encoderH_apply, RCLike.inner_apply, conj_trivial,
    real_inner_comm x (UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) k.1)]
  ring

/-- Exact projected weak identity satisfied by the $m$-mode Galerkin solution on `[0, T]`. -/
theorem galerkinSol_weak_identity (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3) {ν T : ℝ} (hν : 0 ≤ ν)
    (hT : 0 ≤ T) (m : ℕ) (u₀ : H d) {φ : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    (hφ : IsSmoothDivFreeTestField d T φ) :
    -(∫ t in (0 : ℝ)..T,
        ⟪(galerkinSol d hd hd3 ν T hT m u₀ t).toL2, (hφ.fluctDtSliceV t).toL2⟫_ℝ) +
      (∫ t in (0 : ℝ)..T,
        UnitAddTorus.stokesConvective (galerkinSol d hd hd3 ν T hT m u₀ t)
          (galerkinSol d hd hd3 ν T hT m u₀ t)
          (UnitAddTorus.galerkinProjH1 d hd (2 * Real.pi) m (hφ.fluctSliceV t))) +
      ν * (∫ t in (0 : ℝ)..T,
        ⟪galerkinSol d hd hd3 ν T hT m u₀ t, hφ.fluctSliceV t⟫_ℝ) =
      ⟪projH d hd m u₀, (hφ.fluctSliceV 0).toL2⟫_ℝ := by
  let c := galerkinCoeffSol d hd hd3 ν T hT m u₀
  let η : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ encoderH d hd m (hφ.fluctSliceV t).toL2
  let η' : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ encoderH d hd m (hφ.fluctDtSliceV t).toL2
  have hdecomp (y : EuclideanSpace ℝ (Fin m)) :
      y = ∑ k : Fin m, y k • EuclideanSpace.single k (1 : ℝ) := by
    ext i; simp [Pi.single_apply]
  have hη_deriv (t : ℝ) : HasDerivAt η (η' t) t := by
    have hcomp (k : Fin m) : HasDerivAt (fun r ↦ η r k) (η' t k) t := by
      have hw := hasDerivAt_inner_fluctSliceV hφ
        (UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) k.1) t
      simp only [UnitAddTorus.stokesEigenbasisH1_toL2] at hw
      convert hw using 1
      · funext r
        simp only [η, encoderH_apply]
        exact real_inner_comm _ _
      · simp only [η', encoderH_apply]
        exact real_inner_comm _ _
    have hf : η = fun r ↦ ∑ k : Fin m, (η r k) • EuclideanSpace.single k (1 : ℝ) :=
      funext fun r ↦ hdecomp (η r)
    rw [hf, hdecomp (η' t)]
    exact HasDerivAt.fun_sum fun k _ ↦ (hcomp k).smul_const _
  have hη_cont : Continuous η :=
    continuous_iff_continuousAt.2 fun t ↦ (hη_deriv t).continuousAt
  have hη'_cont : Continuous η' := by
    have hf : η' = fun t ↦ ∑ k : Fin m, (η' t k) • EuclideanSpace.single k (1 : ℝ) :=
      funext fun t ↦ hdecomp (η' t)
    rw [hf]
    refine continuous_finsetSum Finset.univ fun k _ ↦ ?_
    have hc := continuous_inner_fluctDtSliceV hφ
      (UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) k.1)
    simp only [UnitAddTorus.stokesEigenbasisH1_toL2] at hc
    have hkc : Continuous (fun t ↦ η' t k) := by
      convert hc using 1
      funext t
      simp only [η', encoderH_apply]
      exact real_inner_comm _ _
    exact hkc.smul continuous_const
  have hcont_pair : ContinuousOn (fun t ↦ ⟪c t, η t⟫_ℝ) (Set.Icc 0 T) :=
    (continuousOn_galerkinCoeffSol d hd hd3 ν T hT m u₀).inner hη_cont.continuousOn
  have hcont_t1 : ContinuousOn (fun t ↦
      ⟪(galerkinSol d hd hd3 ν T hT m u₀ t).toL2, (hφ.fluctDtSliceV t).toL2⟫_ℝ) (Set.Icc 0 T) := by
    have heq : (fun t ↦ ⟪(galerkinSol d hd hd3 ν T hT m u₀ t).toL2,
        (hφ.fluctDtSliceV t).toL2⟫_ℝ) = fun t ↦ ⟪c t, η' t⟫_ℝ :=
      funext fun t ↦ inner_galerkinBasisSumV_toL2_right d hd m (c t) (hφ.fluctDtSliceV t).toL2
    rw [heq]
    exact (continuousOn_galerkinCoeffSol d hd hd3 ν T hT m u₀).inner hη'_cont.continuousOn
  have hcont_t2 : ContinuousOn (fun t ↦
      UnitAddTorus.stokesConvective (galerkinSol d hd hd3 ν T hT m u₀ t)
        (galerkinSol d hd hd3 ν T hT m u₀ t)
        (UnitAddTorus.galerkinProjH1 d hd (2 * Real.pi) m (hφ.fluctSliceV t))) (Set.Icc 0 T) := by
    have heq : (fun t ↦ UnitAddTorus.stokesConvective (galerkinSol d hd hd3 ν T hT m u₀ t)
        (galerkinSol d hd hd3 ν T hT m u₀ t)
        (UnitAddTorus.galerkinProjH1 d hd (2 * Real.pi) m (hφ.fluctSliceV t))) =
        fun t ↦ -ν * ⟪galerkinBasisSumV d hd m (c t), galerkinBasisSumV d hd m (η t)⟫_ℝ -
          ⟪galerkinCoeffField d hd ν m (c t), η t⟫_ℝ := by
      funext t
      rw [galerkinProjH1_eq_galerkinBasisSumV, galerkinSol_def]
      linarith [inner_galerkinCoeffField d hd hd3 ν m (c t) (η t)]
    rw [heq]
    refine (continuousOn_const.mul ?_).sub ?_
    · exact ((continuous_galerkinBasisSumV d hd m).comp_continuousOn
        (continuousOn_galerkinCoeffSol d hd hd3 ν T hT m u₀)).inner
        ((continuous_galerkinBasisSumV d hd m).comp_continuousOn hη_cont.continuousOn)
    · exact ((continuous_galerkinCoeffField d hd hd3 ν m).comp_continuousOn
        (continuousOn_galerkinCoeffSol d hd hd3 ν T hT m u₀)).inner hη_cont.continuousOn
  have hcont_t3 : ContinuousOn (fun t ↦
      ⟪galerkinSol d hd hd3 ν T hT m u₀ t, hφ.fluctSliceV t⟫_ℝ) (Set.Icc 0 T) := by
    have heq : (fun t ↦ ⟪galerkinSol d hd hd3 ν T hT m u₀ t, hφ.fluctSliceV t⟫_ℝ) =
        fun t ↦ ⟪galerkinBasisSumV d hd m (c t), galerkinBasisSumV d hd m (η t)⟫_ℝ :=
      funext fun t ↦ inner_galerkinBasisSumV_right d hd m (c t) (hφ.fluctSliceV t)
    rw [heq]
    exact ((continuous_galerkinBasisSumV d hd m).comp_continuousOn
      (continuousOn_galerkinCoeffSol d hd hd3 ν T hT m u₀)).inner
      ((continuous_galerkinBasisSumV d hd m).comp_continuousOn hη_cont.continuousOn)
  have hderiv : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (fun r ↦ ⟪c r, η r⟫_ℝ)
        (⟪(galerkinSol d hd hd3 ν T hT m u₀ t).toL2, (hφ.fluctDtSliceV t).toL2⟫_ℝ -
          UnitAddTorus.stokesConvective (galerkinSol d hd hd3 ν T hT m u₀ t)
            (galerkinSol d hd hd3 ν T hT m u₀ t)
            (UnitAddTorus.galerkinProjH1 d hd (2 * Real.pi) m (hφ.fluctSliceV t)) -
          ν * ⟪galerkinSol d hd hd3 ν T hT m u₀ t, hφ.fluctSliceV t⟫_ℝ) t := fun t ht ↦ by
    have hd_pair := (hasDerivAt_galerkinCoeffSol d hd hd3 hν hT m u₀ ht).inner ℝ (hη_deriv t)
    convert hd_pair using 1
    simp only [galerkinSol_def]
    rw [inner_galerkinCoeffField d hd hd3 ν m (c t) (η t),
      ← inner_galerkinBasisSumV_toL2_right d hd m (c t) (hφ.fluctDtSliceV t).toL2,
      galerkinProjH1_eq_galerkinBasisSumV d hd m (hφ.fluctSliceV t),
      inner_galerkinBasisSumV_right d hd m (c t) (hφ.fluctSliceV t)]
    ring
  have hint1 := hcont_t1.intervalIntegrable_of_Icc (μ := volume) hT
  have hint2 := hcont_t2.intervalIntegrable_of_Icc (μ := volume) hT
  have hint3 := hcont_t3.intervalIntegrable_of_Icc (μ := volume) hT
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hcont_pair hderiv
    ((hint1.sub hint2).sub (hint3.const_mul ν))
  rw [intervalIntegral.integral_sub (hint1.sub hint2) (hint3.const_mul ν),
    intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul] at hftc
  have hT_zero : η T = 0 := by
    obtain ⟨δ, hδ, hzero⟩ := ((isSmoothDivFreeTestField_def d T φ).1 hφ).2.1
    have hfluct : hφ.fluctSliceV T = 0 :=
      hφ.fluctSliceV_eq_zero_of_forall (hzero T (by linarith))
    ext k
    simp [η, encoderH_apply, hfluct]
  have h0_eq : ⟪c 0, η 0⟫_ℝ = ⟪projH d hd m u₀, (hφ.fluctSliceV 0).toL2⟫_ℝ := by
    rw [← inner_galerkinBasisSumV_toL2_right d hd m (c 0) (hφ.fluctSliceV 0).toL2,
      galerkinBasisSumV_toL2]
    dsimp only [c]
    rw [galerkinCoeffSol_zero, projH_def]
  rw [hT_zero, inner_zero_right, h0_eq] at hftc
  linarith

/-- If `u₀` lies in the $m$-mode subspace and the convective residual orthogonal to the $m$-mode
subspace vanishes along $u^m$, then `galerkinSol` is a Leray-Hopf weak solution. -/
theorem isLerayHopfWeakSol_galerkinSol_of_invariant (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3)
    {ν T : ℝ} (hν : 0 ≤ ν) (hT : 0 ≤ T) (m : ℕ) {u₀ : H d} (hu₀ : IsLowDimInit d hd m u₀)
    (hinv : ∀ t ∈ Set.Icc 0 T, ∀ v : V d,
      UnitAddTorus.stokesConvective (galerkinSol d hd hd3 ν T hT m u₀ t)
        (galerkinSol d hd hd3 ν T hT m u₀ t)
        (v - UnitAddTorus.galerkinProjH1 d hd (2 * Real.pi) m v) = 0) :
    IsLerayHopfWeakSol d ν T u₀ (galerkinSol d hd hd3 ν T hT m u₀) := by
  rw [isLerayHopfWeakSol_def]
  refine ⟨?_, isEnergyInequality_galerkinSol d hd hd3 hν hT m u₀⟩
  rw [isWeakNS_iff_stokesForm]
  refine ⟨memLp_galerkinSol_two d hd hd3 ν T hT m u₀,
    memLp_galerkinSol_top d hd hd3 ν T hT m u₀, fun φ hφ ↦ ?_⟩
  have hid := galerkinSol_weak_identity d hd hd3 hν hT m u₀ hφ
  rw [(isLowDimInit_iff_projH_eq d hd m u₀).1 hu₀] at hid
  have hconv_eq :
      (∫ t in (0 : ℝ)..T,
        UnitAddTorus.stokesConvective (galerkinSol d hd hd3 ν T hT m u₀ t)
          (galerkinSol d hd hd3 ν T hT m u₀ t)
          (UnitAddTorus.galerkinProjH1 d hd (2 * Real.pi) m (hφ.fluctSliceV t))) =
      ∫ t in (0 : ℝ)..T,
        UnitAddTorus.stokesConvective (galerkinSol d hd hd3 ν T hT m u₀ t)
          (galerkinSol d hd hd3 ν T hT m u₀ t) (hφ.fluctSliceV t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT] at ht
    have h0 := hinv t ht (hφ.fluctSliceV t)
    rw [UnitAddTorus.stokesConvective_sub_right hd3] at h0
    linarith
  rwa [hconv_eq] at hid

/-- A finite set of Stokes eigenmode indices `I` is convectively invariant if all pairwise
convective interactions among modes in `I` are orthogonal to every mode outside `I`. -/
def IsConvectivelyInvariantModeSet (d : ℕ) (hd : 2 ≤ d) (I : Finset ℕ) : Prop :=
  ∀ j ∈ I, ∀ l ∈ I, ∀ k : ℕ, k ∉ I →
    UnitAddTorus.stokesConvective
      (UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) j)
      (UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) l)
      (UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) k) = 0

/-- Definitional unfolding of `IsConvectivelyInvariantModeSet`. -/
theorem isConvectivelyInvariantModeSet_def (d : ℕ) (hd : 2 ≤ d) (I : Finset ℕ) :
    IsConvectivelyInvariantModeSet d hd I ↔
      ∀ j ∈ I, ∀ l ∈ I, ∀ k : ℕ, k ∉ I →
        UnitAddTorus.stokesConvective
          (UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) j)
          (UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) l)
          (UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) k) = 0 := by
  rfl

private theorem inner_stokesEigenbasis_eq_zero_of_not_mem (d : ℕ) (hd : 2 ≤ d) (I : Finset ℕ)
    {u₀ : H d} (hu₀ : u₀ ∈ Submodule.span ℝ
      (UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) '' (I : Set ℕ)))
    {k : ℕ} (hk : k ∉ I) :
    ⟪u₀, UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) k⟫_ℝ = 0 := by
  refine Submodule.span_induction (p := fun x _ ↦
      ⟪x, UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) k⟫_ℝ = 0) ?_ ?_ ?_ ?_ hu₀
  · rintro _ ⟨j, hj, rfl⟩
    have hne : j ≠ k := fun h ↦ hk (h ▸ hj)
    have horth := (UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi)).orthonormal
    simpa [hne] using (orthonormal_iff_ite.1 horth) j k
  · simp
  · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
  · intro a x _ hx; rw [inner_smul_left, hx, mul_zero]

private theorem stokesConvective_galerkinBasisSumV_eq_zero_of_support (d : ℕ) (hd : 2 ≤ d)
    (hd3 : d ≤ 3) {I : Finset ℕ} (hI : IsConvectivelyInvariantModeSet d hd I) (m : ℕ)
    {c : EuclideanSpace ℝ (Fin m)} (hc : ∀ i : Fin m, i.1 ∉ I → c i = 0) {k : ℕ} (hk : k ∉ I) :
    UnitAddTorus.stokesConvective (galerkinBasisSumV d hd m c) (galerkinBasisSumV d hd m c)
      (UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) k) = 0 := by
  have hsum_left : ∀ (s : Finset (Fin m)) (u : Fin m → V d) (v w : V d),
      UnitAddTorus.stokesConvective (∑ i ∈ s, u i) v w =
        ∑ i ∈ s, UnitAddTorus.stokesConvective (u i) v w := by
    intro s u v w
    classical
    induction s using Finset.induction_on with
    | empty => simp [UnitAddTorus.stokesConvective_zero_left]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        UnitAddTorus.stokesConvective_add_left hd3, ih]
  have hsum_mid : ∀ (s : Finset (Fin m)) (u : V d) (v : Fin m → V d) (w : V d),
      UnitAddTorus.stokesConvective u (∑ i ∈ s, v i) w =
        ∑ i ∈ s, UnitAddTorus.stokesConvective u (v i) w := by
    intro s u v w
    classical
    induction s using Finset.induction_on with
    | empty => simp [UnitAddTorus.stokesConvective_zero_mid]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        UnitAddTorus.stokesConvective_add_mid hd3, ih]
  rw [galerkinBasisSumV_def, hsum_left]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [UnitAddTorus.stokesConvective_smul_left, hsum_mid]
  by_cases hj : j.1 ∈ I
  · rw [Finset.sum_eq_zero fun l _ ↦ ?_, mul_zero]
    rw [UnitAddTorus.stokesConvective_smul_mid]
    by_cases hl : l.1 ∈ I
    · rw [hI j.1 hj l.1 hl k hk, mul_zero]
    · rw [hc l hl, zero_mul]
  · rw [hc j hj, zero_mul]

/-- Mode invariance: along a convectively invariant mode set `I`, all Galerkin coefficients
outside `I` remain identically zero on `[0, T]`. -/
theorem galerkinCoeffSol_eq_zero_of_not_mem_invariantModeSet (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3)
    {ν T : ℝ} (hν : 0 ≤ ν) (hT : 0 ≤ T) {I : Finset ℕ}
    (hI : IsConvectivelyInvariantModeSet d hd I) (D : ℕ) {u₀ : H d}
    (hu₀ : u₀ ∈ Submodule.span ℝ
      (UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) '' (I : Set ℕ)))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) {k : Fin D} (hk : k.1 ∉ I) :
    galerkinCoeffSol d hd hd3 ν T hT D u₀ t k = 0 := by
  let c := galerkinCoeffSol d hd hd3 ν T hT D u₀
  let projI : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin D ↦ if i.1 ∈ I then x i else 0
        map_add' := fun x y ↦ by ext i; by_cases hi : i.1 ∈ I <;> simp [hi]
        map_smul' := fun r x ↦ by ext i; by_cases hi : i.1 ∈ I <;> simp [hi] }
  let projC : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D) :=
    ContinuousLinearMap.id ℝ _ - projI
  have hprojI_apply (x : EuclideanSpace ℝ (Fin D)) (i : Fin D) :
      projI x i = if i.1 ∈ I then x i else 0 := rfl
  have hprojC_apply (x : EuclideanSpace ℝ (Fin D)) (i : Fin D) :
      projC x i = if i.1 ∈ I then 0 else x i := by
    change x i - projI x i = _
    rw [hprojI_apply]; by_cases hi : i.1 ∈ I <;> simp [hi]
  have hprojI_norm (x : EuclideanSpace ℝ (Fin D)) : ‖projI x‖ ≤ ‖x‖ := by
    have hsq : ‖projI x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      change ‖projI x i‖ ^ 2 ≤ ‖x i‖ ^ 2
      rw [hprojI_apply]
      split_ifs <;> simp [sq_nonneg]
    nlinarith [norm_nonneg (projI x), norm_nonneg x]
  let R : ℝ := ‖encoderH d hd D u₀‖
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_galerkinCoeffField d hd hd3 ν D R
  let f : ℝ → ℝ := fun r ↦ Real.exp (-2 * (L : ℝ) * r) * ‖projC (c r)‖ ^ 2
  have hcont_c := continuousOn_galerkinCoeffSol d hd hd3 ν T hT D u₀
  have hcont_f : ContinuousOn f (Set.Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (((projC.continuous.comp_continuousOn hcont_c).norm).pow 2)
  have hanti : AntitoneOn f (Set.Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hcont_f
      (f' := fun r ↦ Real.exp (-2 * (L : ℝ) * r) *
        (2 * ⟪projC (c r), projC (galerkinCoeffField d hd ν D (c r))⟫_ℝ -
          2 * (L : ℝ) * ‖projC (c r)‖ ^ 2))
      (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · have hrIcc : r ∈ Set.Icc 0 T := interior_subset hr
      have hd_exp : HasDerivWithinAt (fun s ↦ Real.exp (-2 * (L : ℝ) * s))
          (Real.exp (-2 * (L : ℝ) * r) * (-2 * (L : ℝ))) (interior (Set.Icc 0 T)) r := by
        have h1 : HasDerivAt (fun s ↦ -2 * (L : ℝ) * s) (-2 * (L : ℝ)) r := by
          simpa using (hasDerivAt_id r).const_mul (-2 * (L : ℝ))
        exact h1.exp.hasDerivWithinAt
      have hd_c := ((hasDerivWithinAt_galerkinCoeffSol d hd hd3 hν hT D u₀ hrIcc).mono
        interior_subset)
      have hd_pC := (projC.hasFDerivAt.comp_hasDerivWithinAt r hd_c).norm_sq
      have hd_mul : HasDerivWithinAt
          (fun s ↦ Real.exp (-2 * (L : ℝ) * s) * ‖(projC ∘ c) s‖ ^ 2)
          (Real.exp (-2 * (L : ℝ) * r) *
            (2 * ⟪projC (c r), projC (galerkinCoeffField d hd ν D (c r))⟫_ℝ -
              2 * (L : ℝ) * ‖projC (c r)‖ ^ 2))
          (interior (Set.Icc 0 T)) r :=
        (hd_exp.mul hd_pC).congr_deriv (by dsimp only [Function.comp_apply, c]; ring)
      exact hd_mul
    · have hrIcc : r ∈ Set.Icc 0 T := interior_subset hr
      have hc_mem : c r ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) R := by
        rw [mem_closedBall, dist_zero_right]
        exact norm_galerkinCoeffSol_le d hd hd3 hν hT D u₀ hrIcc
      have ha_mem : projI (c r) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) R := by
        rw [mem_closedBall, dist_zero_right]
        exact (hprojI_norm (c r)).trans (norm_galerkinCoeffSol_le d hd hd3 hν hT D u₀ hrIcc)
      have horth : ⟪projC (c r), projC (galerkinCoeffField d hd ν D (projI (c r)))⟫_ℝ = 0 := by
        rw [PiLp.inner_apply]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        change ⟪projC (c r) i, projC (galerkinCoeffField d hd ν D (projI (c r))) i⟫_ℝ = 0
        rw [hprojC_apply, hprojC_apply]
        by_cases hi : i.1 ∈ I
        · simp [hi]
        · simp only [hi, ↓reduceIte, galerkinCoeffField_apply, hprojI_apply, mul_zero, zero_sub]
          have h0 := stokesConvective_galerkinBasisSumV_eq_zero_of_support d hd hd3 hI D
            (c := projI (c r)) (fun j hj ↦ by
              rw [hprojI_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]) hi
          simp [h0]
      have hsub_inner :
          ⟪projC (c r), projC (galerkinCoeffField d hd ν D (c r))⟫_ℝ =
            ⟪projC (c r), galerkinCoeffField d hd ν D (c r) -
              galerkinCoeffField d hd ν D (projI (c r))⟫_ℝ := by
        have h1 : ⟪projC (c r), projC (galerkinCoeffField d hd ν D (c r))⟫_ℝ =
            ⟪projC (c r), projC (galerkinCoeffField d hd ν D (c r) -
              galerkinCoeffField d hd ν D (projI (c r)))⟫_ℝ := by
          rw [map_sub, inner_sub_right, horth, sub_zero]
        rw [h1, PiLp.inner_apply, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change ⟪projC (c r) i, projC _ i⟫_ℝ = ⟪projC (c r) i, _⟫_ℝ
        rw [hprojC_apply, hprojC_apply]
        by_cases hi : i.1 ∈ I <;> simp [hi]
      have hlip : ‖galerkinCoeffField d hd ν D (c r) -
          galerkinCoeffField d hd ν D (projI (c r))‖ ≤ (L : ℝ) * ‖projC (c r)‖ := by
        have h := hL.dist_le_mul (c r) hc_mem (projI (c r)) ha_mem
        simpa only [dist_eq_norm, projC, sub_apply, ContinuousLinearMap.id_apply] using h
      have hle : ⟪projC (c r), projC (galerkinCoeffField d hd ν D (c r))⟫_ℝ ≤
          (L : ℝ) * ‖projC (c r)‖ ^ 2 := by
        rw [hsub_inner]
        calc ⟪projC (c r), galerkinCoeffField d hd ν D (c r) -
                galerkinCoeffField d hd ν D (projI (c r))⟫_ℝ
            ≤ ‖projC (c r)‖ * ‖galerkinCoeffField d hd ν D (c r) -
                galerkinCoeffField d hd ν D (projI (c r))‖ := real_inner_le_norm _ _
          _ ≤ ‖projC (c r)‖ * ((L : ℝ) * ‖projC (c r)‖) :=
              mul_le_mul_of_nonneg_left hlip (norm_nonneg _)
          _ = (L : ℝ) * ‖projC (c r)‖ ^ 2 := by ring
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hf0 : f 0 = 0 := by
    have hpC0 : projC (c 0) = 0 := by
      ext i
      rw [hprojC_apply]
      by_cases hi : i.1 ∈ I
      · simp [hi]
      · simp only [hi, ↓reduceIte, c, galerkinCoeffSol_zero, encoderH_apply]
        exact inner_stokesEigenbasis_eq_zero_of_not_mem d hd I hu₀ hi
    simp [f, hpC0]
  have hft_le : f t ≤ 0 := by
    simpa only [hf0] using hanti (Set.left_mem_Icc.2 hT) ht ht.1
  have hnorm0 : ‖projC (c t)‖ ^ 2 ≤ 0 := by
    have hexp := Real.exp_pos (-2 * (L : ℝ) * t)
    nlinarith [hft_le]
  have hpCt : projC (c t) = 0 := by
    have : ‖projC (c t)‖ = 0 := by nlinarith [norm_nonneg (projC (c t)), hnorm0]
    exact norm_eq_zero.1 this
  have hkt := congrArg (fun x : EuclideanSpace ℝ (Fin D) ↦ x k) hpCt
  simpa [hprojC_apply, hk] using hkt

/-- On a convectively invariant mode set `I ⊆ Finset.range D`, every higher Galerkin approximation
`m ≥ D` coincides identically with the `D`-mode Galerkin solution on `[0, T]`. -/
theorem galerkinSol_eq_higher_of_invariant (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3)
    {ν T : ℝ} (hν : 0 ≤ ν) (hT : 0 ≤ T) {I : Finset ℕ}
    (hI : IsConvectivelyInvariantModeSet d hd I) {D m : ℕ} (hID : I ⊆ Finset.range D)
    (hDm : D ≤ m) {u₀ : H d}
    (hu₀ : u₀ ∈ Submodule.span ℝ
      (UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) '' (I : Set ℕ)))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    galerkinSol d hd hd3 ν T hT m u₀ t = galerkinSol d hd hd3 ν T hT D u₀ t := by
  let pad : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun c ↦ WithLp.toLp 2 fun k : Fin m ↦ if h : k.1 < D then c ⟨k.1, h⟩ else 0
        map_add' := fun x y ↦ by
          ext k; simp only [PiLp.add_apply]; split_ifs <;> simp
        map_smul' := fun r x ↦ by
          ext k; simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
          split_ifs <;> simp }
  have hpad_apply (c : EuclideanSpace ℝ (Fin D)) (k : Fin m) :
      pad c k = if h : k.1 < D then c ⟨k.1, h⟩ else 0 := rfl
  have hpad_basis (c : EuclideanSpace ℝ (Fin D)) :
      galerkinBasisSumV d hd m (pad c) = galerkinBasisSumV d hd D c := by
    rw [galerkinBasisSumV_def, galerkinBasisSumV_def]
    let f : ℕ → V d := fun k ↦
      (if h : k < D then c ⟨k, h⟩ else 0) • UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) k
    have hm_sum : (∑ k : Fin m, (pad c) k •
        UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) k.1) =
        ∑ k ∈ Finset.range m, f k := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [f, hpad_apply]
    have hD_sum : (∑ k : Fin D, c k •
        UnitAddTorus.stokesEigenbasisH1 d hd (2 * Real.pi) k.1) =
        ∑ k ∈ Finset.range D, f k := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [f, k.2]
    rw [hm_sum, hD_sum]
    symm
    refine Finset.sum_subset (Finset.range_mono hDm) fun k _ hk ↦ ?_
    rw [Finset.mem_range] at hk
    simp [f, hk]
  let x : ℝ → EuclideanSpace ℝ (Fin m) :=
    fun s ↦ pad (galerkinCoeffSol d hd hd3 ν T hT D u₀ s)
  have hx_cont : ContinuousOn x (Set.Icc 0 T) :=
    pad.continuous.comp_continuousOn (continuousOn_galerkinCoeffSol d hd hd3 ν T hT D u₀)
  have hx0 : x 0 = encoderH d hd m u₀ := by
    ext k
    rw [show x 0 = pad (galerkinCoeffSol d hd hd3 ν T hT D u₀ 0) from rfl, hpad_apply]
    split_ifs with hk
    · simp [galerkinCoeffSol_zero, encoderH_apply]
    · have hnot : k.1 ∉ I := fun hmem ↦ hk (Finset.mem_range.1 (hID hmem))
      symm
      rw [encoderH_apply]
      exact inner_stokesEigenbasis_eq_zero_of_not_mem d hd I hu₀ hnot
  have hx_deriv : ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt x (galerkinCoeffField d hd ν m (x s)) (Set.Icc 0 T) s := fun s hs ↦ by
    have hd_x : HasDerivWithinAt x
        (pad (galerkinCoeffField d hd ν D (galerkinCoeffSol d hd hd3 ν T hT D u₀ s)))
        (Set.Icc 0 T) s :=
      pad.hasFDerivAt.comp_hasDerivWithinAt s
        (hasDerivWithinAt_galerkinCoeffSol d hd hd3 hν hT D u₀ hs)
    convert hd_x using 1
    ext k
    rw [galerkinCoeffField_apply, hpad_apply, hpad_basis]
    split_ifs with hk
    · rw [hpad_apply, dite_eq_left hk, galerkinCoeffField_apply]
    · rw [hpad_apply, dite_eq_right hk, mul_zero, zero_sub, neg_eq_zero]
      have hnot : k.1 ∉ I := fun hmem ↦ hk (Finset.mem_range.1 (hID hmem))
      exact stokesConvective_galerkinBasisSumV_eq_zero_of_support d hd hd3 hI D
        (fun i hi ↦ galerkinCoeffSol_eq_zero_of_not_mem_invariantModeSet d hd hd3 hν hT hI D
          hu₀ hs hi) hnot
  have heq := eqOn_galerkinCoeffSol_of_hasDerivWithinAt d hd hd3 hν hT m u₀ hx_cont hx0 hx_deriv ht
  rw [galerkinSol_def, galerkinSol_def, ← heq, ← hpad_basis]

/-- On a convectively invariant mode set `I ⊆ Finset.range D`, the `D`-mode Galerkin solution is
an exact Leray-Hopf weak solution of the Navier-Stokes equations. -/
theorem isLerayHopfWeakSol_galerkinSol_of_invariantModeSet (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3)
    {ν T : ℝ} (hν : 0 ≤ ν) (hT : 0 ≤ T) {I : Finset ℕ}
    (hI : IsConvectivelyInvariantModeSet d hd I) {D : ℕ} (hID : I ⊆ Finset.range D) {u₀ : H d}
    (hu₀ : u₀ ∈ Submodule.span ℝ
      (UnitAddTorus.stokesEigenbasis d hd (2 * Real.pi) '' (I : Set ℕ))) :
    IsLerayHopfWeakSol d ν T u₀ (galerkinSol d hd hd3 ν T hT D u₀) := by
  have hlow : IsLowDimInit d hd D u₀ := by
    rw [isLowDimInit_def, UnitAddTorus.galerkinSubspace_def]
    refine Submodule.span_mono (Set.image_mono ?_) hu₀
    intro k hk
    exact hID hk
  refine isLerayHopfWeakSol_galerkinSol_of_invariant d hd hd3 hν hT D hlow fun t ht v ↦ ?_
  let u := galerkinSol d hd hd3 ν T hT D u₀ t
  obtain ⟨C, hC, hconv⟩ := UnitAddTorus.exists_stokesConvective_norm_bound hd3 (2 * Real.pi)
  have hcont_b : Continuous (fun w : V d ↦ UnitAddTorus.stokesConvective u u w) := by
    refine Metric.continuous_iff.2 fun w ε hε ↦ ?_
    let M : ℝ := C * ‖u‖ * ‖u‖ + 1
    have hM : 0 < M := by positivity
    refine ⟨ε / M, div_pos hε hM, fun w' hw' ↦ ?_⟩
    rw [Real.dist_eq, ← UnitAddTorus.stokesConvective_sub_right hd3]
    calc |UnitAddTorus.stokesConvective u u (w' - w)|
        ≤ C * ‖u‖ * ‖u‖ * ‖w' - w‖ := hconv u u (w' - w)
      _ ≤ M * dist w' w := by
          rw [dist_eq_norm]
          exact mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _)
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hw' hM
      _ = ε := mul_div_cancel₀ ε hM.ne'
  have htend_v : Tendsto (fun N ↦ UnitAddTorus.galerkinProjH1 d hd (2 * Real.pi) N v -
      UnitAddTorus.galerkinProjH1 d hd (2 * Real.pi) D v) atTop
      (𝓝 (v - UnitAddTorus.galerkinProjH1 d hd (2 * Real.pi) D v)) :=
    (UnitAddTorus.tendsto_galerkinProjH1 d hd (2 * Real.pi) v).sub tendsto_const_nhds
  have htend_b : Tendsto (fun N ↦ UnitAddTorus.stokesConvective u u
      (UnitAddTorus.galerkinProjH1 d hd (2 * Real.pi) N v -
        UnitAddTorus.galerkinProjH1 d hd (2 * Real.pi) D v)) atTop
      (𝓝 (UnitAddTorus.stokesConvective u u
        (v - UnitAddTorus.galerkinProjH1 d hd (2 * Real.pi) D v))) :=
    (hcont_b.tendsto _).comp htend_v
  have hev : ∀ᶠ N in atTop, UnitAddTorus.stokesConvective u u
      (UnitAddTorus.galerkinProjH1 d hd (2 * Real.pi) N v -
        UnitAddTorus.galerkinProjH1 d hd (2 * Real.pi) D v) = 0 := by
    filter_upwards [Filter.eventually_ge_atTop D] with N hDN
    rw [UnitAddTorus.galerkinProjH1_apply_eq, UnitAddTorus.galerkinProjH1_apply_eq,
      ← Finset.sum_Ico_eq_sub _ hDN]
    have hsum_right : ∀ (s : Finset ℕ) (w : ℕ → V d),
        UnitAddTorus.stokesConvective u u (∑ k ∈ s, w k) =
          ∑ k ∈ s, UnitAddTorus.stokesConvective u u (w k) := by
      intro s w
      classical
      induction s using Finset.induction_on with
      | empty => simp [UnitAddTorus.stokesConvective_zero_right]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          UnitAddTorus.stokesConvective_add_right hd3, ih]
    rw [hsum_right]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    rw [UnitAddTorus.stokesConvective_smul_right]
    have hnot : k ∉ I := fun hmem ↦ not_lt.2 hk.1 (Finset.mem_range.1 (hID hmem))
    have h0 := stokesConvective_galerkinBasisSumV_eq_zero_of_support d hd hd3 hI D
      (fun i hi ↦ galerkinCoeffSol_eq_zero_of_not_mem_invariantModeSet d hd hd3 hν hT hI D
        hu₀ ht hi) hnot
    rw [show u = galerkinBasisSumV d hd D (galerkinCoeffSol d hd hd3 ν T hT D u₀ t) from rfl,
      h0, mul_zero]
  exact tendsto_nhds_unique htend_b (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

end ProjectedWeakIdentity

/-! ### 4. Lemma 3.1 (`ICNS:lips`): 2D and 3D Quantitative Lipschitz Bounds -/

section GalerkinLipschitzBounds

private theorem hasDerivWithinAt_intervalIntegral_of_continuousOn {T : ℝ} (hT : 0 ≤ T)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 T)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun r ↦ ∫ s in (0 : ℝ)..r, g s) (g t) (Set.Icc 0 T) t := by
  let gext : ℝ → ℝ := fun r ↦ g (Set.projIcc 0 T hT r)
  have hgext : Continuous gext :=
    hg.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun r ↦ (Set.projIcc 0 T hT r).2
  have hd : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, gext s) (gext t) t :=
    intervalIntegral.integral_hasDerivAt_right (hgext.intervalIntegrable 0 t)
      hgext.stronglyMeasurable.stronglyMeasurableAtFilter hgext.continuousAt
  have heq : ∀ r ∈ Set.Icc 0 T,
      (∫ s in (0 : ℝ)..r, g s) = ∫ s in (0 : ℝ)..r, gext s := fun r hr ↦ by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hr.1] at hs
    exact congrArg g (congrArg Subtype.val (Set.projIcc_of_mem hT ⟨hs.1, hs.2.trans hr.2⟩)).symm
  have hd' : HasDerivWithinAt (fun r ↦ ∫ s in (0 : ℝ)..r, g s) (gext t) (Set.Icc 0 T) t :=
    hd.hasDerivWithinAt.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall heq) (heq t ht)
  simpa only [gext, Set.projIcc_of_mem hT ht] using hd'

private theorem gronwall_energy_diff {T : ℝ} (hT : 0 ≤ T) {f f' g w : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 T))
    (hg_cont : ContinuousOn g (Set.Icc 0 T))
    (hw_cont : ContinuousOn w (Set.Icc 0 T))
    (hg_nn : ∀ r ∈ Set.Icc 0 T, 0 ≤ g r)
    (hw_nn : ∀ r ∈ Set.Icc 0 T, 0 ≤ w r)
    (hf_deriv : ∀ r ∈ Set.Icc 0 T, HasDerivWithinAt f (f' r) (Set.Icc 0 T) r)
    (hineq : ∀ r ∈ Set.Icc 0 T, f' r + g r ≤ w r * f r)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    f t + ∫ s in (0 : ℝ)..t, g s ≤ f 0 * Real.exp (∫ s in (0 : ℝ)..t, w s) := by
  let W : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, w s
  let G : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, g s
  let Φ : ℝ → ℝ := fun r ↦ Real.exp (-W r) * f r + Real.exp (-W t) * G r
  have hW_deriv (r : ℝ) (hr : r ∈ Set.Icc 0 T) :
      HasDerivWithinAt W (w r) (Set.Icc 0 T) r :=
    hasDerivWithinAt_intervalIntegral_of_continuousOn hT hw_cont hr
  have hG_deriv (r : ℝ) (hr : r ∈ Set.Icc 0 T) :
      HasDerivWithinAt G (g r) (Set.Icc 0 T) r :=
    hasDerivWithinAt_intervalIntegral_of_continuousOn hT hg_cont hr
  have hW_cont : ContinuousOn W (Set.Icc 0 T) := fun r hr ↦ (hW_deriv r hr).continuousWithinAt
  have hG_cont : ContinuousOn G (Set.Icc 0 T) := fun r hr ↦ (hG_deriv r hr).continuousWithinAt
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 t) :=
    (((Real.continuous_exp.comp_continuousOn hW_cont.neg).mul hf_cont).add
      (continuousOn_const.mul hG_cont)).mono hsub
  have hanti : AntitoneOn Φ (Set.Icc 0 t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hΦ_cont
      (f' := fun r ↦ Real.exp (-W r) * (f' r - w r * f r) + Real.exp (-W t) * g r)
      (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · have hrIcc : r ∈ Set.Icc 0 T := hsub (interior_subset hr)
      have hsub_int : interior (Set.Icc 0 t) ⊆ Set.Icc 0 T := interior_subset.trans hsub
      have hd_exp : HasDerivWithinAt (fun s ↦ Real.exp (-W s))
          (Real.exp (-W r) * -w r) (interior (Set.Icc 0 t)) r :=
        ((hW_deriv r hrIcc).neg.exp).mono hsub_int
      have hd_f : HasDerivWithinAt f (f' r) (interior (Set.Icc 0 t)) r :=
        (hf_deriv r hrIcc).mono hsub_int
      have hd_G : HasDerivWithinAt (fun s ↦ Real.exp (-W t) * G s)
          (Real.exp (-W t) * g r) (interior (Set.Icc 0 t)) r :=
        ((hG_deriv r hrIcc).const_mul (Real.exp (-W t))).mono hsub_int
      convert (hd_exp.mul hd_f).add hd_G using 1
      ring
    · have hr_t : r ∈ Set.Icc 0 t := interior_subset hr
      have hrIcc : r ∈ Set.Icc 0 T := hsub hr_t
      have hWr_le : W r ≤ W t := by
        have hint1 : IntervalIntegrable w volume 0 r :=
          (hw_cont.mono (Set.Icc_subset_Icc_right hrIcc.2)).intervalIntegrable_of_Icc hr_t.1
        have hint2 : IntervalIntegrable w volume r t :=
          (hw_cont.mono (Set.Icc_subset_Icc hr_t.1 ht.2)).intervalIntegrable_of_Icc hr_t.2
        have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
        have hnn : 0 ≤ ∫ s in r..t, w s :=
          intervalIntegral.integral_nonneg hr_t.2 fun s hs ↦
            hw_nn s ⟨hr_t.1.trans hs.1, hs.2.trans ht.2⟩
        dsimp only [W]
        linarith
      have hexp_le : Real.exp (-W t) ≤ Real.exp (-W r) :=
        Real.exp_le_exp.2 (neg_le_neg hWr_le)
      have h1 : Real.exp (-W r) * (f' r - w r * f r) ≤ Real.exp (-W r) * (-g r) :=
        mul_le_mul_of_nonneg_left (by linarith [hineq r hrIcc]) (Real.exp_pos _).le
      have h2 : Real.exp (-W t) * g r ≤ Real.exp (-W r) * g r :=
        mul_le_mul_of_nonneg_right hexp_le (hg_nn r hrIcc)
      linarith
  have hle : Φ t ≤ Φ 0 := hanti (Set.left_mem_Icc.2 ht.1) (Set.right_mem_Icc.2 ht.1) ht.1
  have hΦ0 : Φ 0 = f 0 := by simp [Φ, W, G]
  have hΦt : Φ t = Real.exp (-W t) * (f t + G t) := by dsimp only [Φ]; ring
  rw [hΦ0, hΦt] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (W t)).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_comm] at hmul
  exact hmul

private theorem hasDerivWithinAt_galerkinSol_diff_norm_sq (d : ℕ) (hd : 2 ≤ d) (hd3 : d ≤ 3)
    {ν T : ℝ} (hν : 0 ≤ ν) (hT : 0 ≤ T) (m : ℕ) (u₀ v₀ : H d) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt
      (fun s ↦ ‖(galerkinSol d hd hd3 ν T hT m u₀ s -
        galerkinSol d hd hd3 ν T hT m v₀ s).toL2‖ ^ 2)
      (-2 * ν * ‖galerkinSol d hd hd3 ν T hT m u₀ t -
          galerkinSol d hd hd3 ν T hT m v₀ t‖ ^ 2 -
        2 * UnitAddTorus.stokesConvective
          (galerkinSol d hd hd3 ν T hT m u₀ t - galerkinSol d hd hd3 ν T hT m v₀ t)
          (galerkinSol d hd hd3 ν T hT m u₀ t)
          (galerkinSol d hd hd3 ν T hT m u₀ t - galerkinSol d hd hd3 ν T hT m v₀ t))
      (Set.Icc 0 T) t := by
  let c₁ := galerkinCoeffSol d hd hd3 ν T hT m u₀
  let c₂ := galerkinCoeffSol d hd hd3 ν T hT m v₀
  have hfun : (fun s ↦ ‖(galerkinSol d hd hd3 ν T hT m u₀ s -
      galerkinSol d hd hd3 ν T hT m v₀ s).toL2‖ ^ 2) = fun s ↦ ‖c₁ s - c₂ s‖ ^ 2 := by
    funext s
    rw [galerkinSol_def, galerkinSol_def, ← galerkinBasisSumV_sub, norm_galerkinBasisSumV_toL2]
  rw [hfun]
  have hd_sub := ((hasDerivWithinAt_galerkinCoeffSol d hd hd3 hν hT m u₀ ht).sub
    (hasDerivWithinAt_galerkinCoeffSol d hd hd3 hν hT m v₀ ht)).norm_sq
  convert hd_sub using 1
  let u := galerkinBasisSumV d hd m (c₁ t)
  let v := galerkinBasisSumV d hd m (c₂ t)
  let h := galerkinBasisSumV d hd m (c₁ t - c₂ t)
  have hh : h = u - v := galerkinBasisSumV_sub d hd m (c₁ t) (c₂ t)
  have hinn : ⟪c₁ t - c₂ t, galerkinCoeffField d hd ν m (c₁ t) -
      galerkinCoeffField d hd ν m (c₂ t)⟫_ℝ =
      -ν * ‖u - v‖ ^ 2 - UnitAddTorus.stokesConvective (u - v) u (u - v) := by
    rw [real_inner_comm, inner_sub_left,
      inner_galerkinCoeffField d hd hd3 ν m (c₁ t) (c₁ t - c₂ t),
      inner_galerkinCoeffField d hd hd3 ν m (c₂ t) (c₁ t - c₂ t)]
    change (-ν * ⟪u, h⟫_ℝ - UnitAddTorus.stokesConvective u u h) -
        (-ν * ⟪v, h⟫_ℝ - UnitAddTorus.stokesConvective v v h) = _
    have hconv_diff : UnitAddTorus.stokesConvective u u h -
        UnitAddTorus.stokesConvective v v h =
        UnitAddTorus.stokesConvective (u - v) u (u - v) := by
      have h1 := UnitAddTorus.stokesConvective_sub_left hd3 u v u (u - v)
      have h2 := UnitAddTorus.stokesConvective_sub_mid hd3 v u v (u - v)
      have h3 : UnitAddTorus.stokesConvective v (u - v) (u - v) = 0 :=
        UnitAddTorus.stokesConvective_self hd3 v (u - v)
      rw [hh]
      linarith
    have hlin_diff : ⟪u, h⟫_ℝ - ⟪v, h⟫_ℝ = ‖u - v‖ ^ 2 := by
      rw [hh, ← inner_sub_left, real_inner_self_eq_norm_sq]
    rw [show (-ν * ⟪u, h⟫_ℝ - UnitAddTorus.stokesConvective u u h) -
        (-ν * ⟪v, h⟫_ℝ - UnitAddTorus.stokesConvective v v h) =
        -ν * (⟪u, h⟫_ℝ - ⟪v, h⟫_ℝ) -
          (UnitAddTorus.stokesConvective u u h - UnitAddTorus.stokesConvective v v h) by ring,
      hlin_diff, hconv_diff]
  dsimp only [c₁, c₂, u, v] at hinn
  change _ = 2 * ⟪c₁ t - c₂ t, galerkinCoeffField d hd ν m (c₁ t) -
      galerkinCoeffField d hd ν m (c₂ t)⟫_ℝ
  dsimp only [c₁, c₂]
  rw [hinn, galerkinSol_def, galerkinSol_def]
  ring

private theorem norm_projH_sub_le (d : ℕ) (hd : 2 ≤ d) (m : ℕ) (u₀ v₀ : H d) :
    ‖projH d hd m u₀ - projH d hd m v₀‖ ≤ ‖u₀ - v₀‖ := by
  rw [projH_eq_galerkinProj, projH_eq_galerkinProj, ← map_sub, ← projH_eq_galerkinProj]
  exact norm_projH_le d hd m (u₀ - v₀)

/-- 2D quantitative difference energy bound (`Lemma 3.1`, `lop83.tex:982`): uniform in `m` and
`T`. -/
theorem galerkinSol_two_diff_bound :
    ∃ C₂ > 0, ∀ {ν T R : ℝ} (_hν : 0 < ν) (hT : 0 ≤ T) (_hR : 0 ≤ R) (m : ℕ) {u₀ v₀ : H 2},
      ‖u₀‖ ≤ R → ∀ t ∈ Set.Icc 0 T,
        ‖(galerkinSol 2 (by norm_num) (by norm_num) ν T hT m u₀ t -
            galerkinSol 2 (by norm_num) (by norm_num) ν T hT m v₀ t).toL2‖ ^ 2 +
          ν * ∫ s in (0 : ℝ)..t,
            ‖galerkinSol 2 (by norm_num) (by norm_num) ν T hT m u₀ s -
              galerkinSol 2 (by norm_num) (by norm_num) ν T hT m v₀ s‖ ^ 2 ≤
          ‖projH 2 (by norm_num) m u₀ - projH 2 (by norm_num) m v₀‖ ^ 2 *
            Real.exp (C₂ * R ^ 2 / ν ^ 2) := by
  obtain ⟨C, hC, hconv⟩ := UnitAddTorus.exists_stokesConvective_self_bound_two (2 * Real.pi)
  refine ⟨C ^ 2 / 2, by positivity, fun {ν T R} hν hT hR m {u₀ v₀} hu₀ t ht ↦ ?_⟩
  let u := galerkinSol 2 (by norm_num) (by norm_num) ν T hT m u₀
  let v := galerkinSol 2 (by norm_num) (by norm_num) ν T hT m v₀
  let f : ℝ → ℝ := fun s ↦ ‖(u s - v s).toL2‖ ^ 2
  let f' : ℝ → ℝ := fun s ↦
    -2 * ν * ‖u s - v s‖ ^ 2 - 2 * UnitAddTorus.stokesConvective (u s - v s) (u s) (u s - v s)
  let g : ℝ → ℝ := fun s ↦ ν * ‖u s - v s‖ ^ 2
  let w : ℝ → ℝ := fun s ↦ (C ^ 2 / ν) * ‖u s‖ ^ 2
  have hf_cont : ContinuousOn f (Set.Icc 0 T) := by
    have hfun : f = fun s ↦ ‖galerkinCoeffSol 2 (by norm_num) (by norm_num) ν T hT m u₀ s -
        galerkinCoeffSol 2 (by norm_num) (by norm_num) ν T hT m v₀ s‖ ^ 2 := by
      funext s
      simp only [f, u, v, galerkinSol_def, ← galerkinBasisSumV_sub, norm_galerkinBasisSumV_toL2]
    rw [hfun]
    exact (((continuousOn_galerkinCoeffSol 2 (by norm_num) (by norm_num) ν T hT m u₀).sub
      (continuousOn_galerkinCoeffSol 2 (by norm_num) (by norm_num) ν T hT m v₀)).norm).pow 2
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    continuousOn_const.mul
      ((((continuousOn_galerkinSol 2 (by norm_num) (by norm_num) ν T hT m u₀).sub
        (continuousOn_galerkinSol 2 (by norm_num) (by norm_num) ν T hT m v₀)).norm).pow 2)
  have hw_cont : ContinuousOn w (Set.Icc 0 T) :=
    continuousOn_const.mul
      (((continuousOn_galerkinSol 2 (by norm_num) (by norm_num) ν T hT m u₀).norm).pow 2)
  have hineq : ∀ r ∈ Set.Icc 0 T, f' r + g r ≤ w r * f r := fun r _ ↦ by
    have hb : |UnitAddTorus.stokesConvective (u r - v r) (u r) (u r - v r)| ≤
        C * ‖(u r - v r).toL2‖ * ‖u r - v r‖ * ‖u r‖ := hconv (u r - v r) (u r)
    have hneg : -UnitAddTorus.stokesConvective (u r - v r) (u r) (u r - v r) ≤
        C * ‖(u r - v r).toL2‖ * ‖u r - v r‖ * ‖u r‖ := (neg_le_abs _).trans hb
    have hsq : 0 ≤ (ν * ‖u r - v r‖ - C * ‖u r‖ * ‖(u r - v r).toL2‖) ^ 2 := sq_nonneg _
    have hyoung : 2 * (C * ‖(u r - v r).toL2‖ * ‖u r - v r‖ * ‖u r‖) ≤
        ν * ‖u r - v r‖ ^ 2 + (C ^ 2 / ν) * ‖u r‖ ^ 2 * ‖(u r - v r).toL2‖ ^ 2 := by
      have hid : ν * (ν * ‖u r - v r‖ ^ 2 + (C ^ 2 / ν) * ‖u r‖ ^ 2 * ‖(u r - v r).toL2‖ ^ 2) =
          ν ^ 2 * ‖u r - v r‖ ^ 2 + C ^ 2 * ‖u r‖ ^ 2 * ‖(u r - v r).toL2‖ ^ 2 := by
        field_simp [hν.ne']
      have hmul : ν * (2 * (C * ‖(u r - v r).toL2‖ * ‖u r - v r‖ * ‖u r‖)) ≤
          ν * (ν * ‖u r - v r‖ ^ 2 + (C ^ 2 / ν) * ‖u r‖ ^ 2 * ‖(u r - v r).toL2‖ ^ 2) := by
        rw [hid]; nlinarith [hsq]
      exact le_of_mul_le_mul_left hmul hν
    dsimp only [f, f', g, w]
    linarith
  have hgron := gronwall_energy_diff hT hf_cont hg_cont hw_cont
    (fun r _ ↦ mul_nonneg hν.le (sq_nonneg _))
    (fun r _ ↦ mul_nonneg (div_nonneg (sq_nonneg C) hν.le) (sq_nonneg _))
    (fun r hr ↦ hasDerivWithinAt_galerkinSol_diff_norm_sq 2 (by norm_num) (by norm_num)
      hν.le hT m u₀ v₀ hr)
    hineq ht
  have hf0 : f 0 = ‖projH 2 (by norm_num) m u₀ - projH 2 (by norm_num) m v₀‖ ^ 2 := by
    simp only [f, u, v, map_sub, galerkinSol_zero_toL2]
  have hE := (isEnergyInequality_def _ _ _ _ _).1
    (isEnergyInequality_galerkinSol 2 (by norm_num) (by norm_num) hν.le hT m u₀) t ht
  have hRsq : ‖u₀‖ ^ 2 ≤ R ^ 2 := by
    calc ‖u₀‖ ^ 2 = ‖u₀‖ * ‖u₀‖ := sq _
      _ ≤ R * R := mul_le_mul hu₀ hu₀ (norm_nonneg u₀) hR
      _ = R ^ 2 := (sq R).symm
  have hint_u : ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2 ≤ R ^ 2 / (2 * ν) := by
    have h2ν : 0 < 2 * ν := by positivity
    rw [le_div_iff₀ h2ν]
    linarith [sq_nonneg ‖(u t).toL2‖]
  have hexp_arg : ∫ s in (0 : ℝ)..t, w s ≤ C ^ 2 / 2 * R ^ 2 / ν ^ 2 := by
    dsimp only [w]
    rw [intervalIntegral.integral_const_mul]
    calc (C ^ 2 / ν) * ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2
        ≤ (C ^ 2 / ν) * (R ^ 2 / (2 * ν)) :=
          mul_le_mul_of_nonneg_left hint_u (div_nonneg (sq_nonneg C) hν.le)
      _ = C ^ 2 / 2 * R ^ 2 / ν ^ 2 := by field_simp [hν.ne']
  rw [hf0, show (∫ s in (0 : ℝ)..t, g s) = ν * ∫ s in (0 : ℝ)..t, ‖u s - v s‖ ^ 2 from
    intervalIntegral.integral_const_mul ν _] at hgron
  exact hgron.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp_arg) (sq_nonneg _))

/-- Lemma 3.1 (`ICNS:lips`, 2D): uniform-in-`m` and uniform-in-`T` Lipschitz bound on
`galerkinSolOp` over `closedBall 0 R`, together with the sharp `projH` form. -/
theorem exists_lipschitzOnWith_galerkinSolOp_two :
    ∃ C₂ > 0, ∀ {ν T R : ℝ} (_hν : 0 < ν) (hT : 0 ≤ T) (_hR : 0 ≤ R) (m : ℕ),
      LipschitzOnWith ((1 / Real.sqrt ν) * Real.exp (C₂ * R ^ 2 / ν ^ 2)).toNNReal
        (galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT m)
        (Metric.closedBall (0 : H 2) R) ∧
      ∀ u₀ v₀ : H 2, ‖u₀‖ ≤ R → ‖v₀‖ ≤ R →
        ‖galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT m u₀ -
            galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT m v₀‖ ≤
          (1 / Real.sqrt ν) * Real.exp (C₂ * R ^ 2 / ν ^ 2) *
            ‖projH 2 (by norm_num) m u₀ - projH 2 (by norm_num) m v₀‖ := by
  obtain ⟨C₂, hC₂, hdiff⟩ := galerkinSol_two_diff_bound
  refine ⟨C₂ / 2, by positivity, fun {ν T R} hν hT hR m ↦ ?_⟩
  have hproj_bound : ∀ u₀ v₀ : H 2, ‖u₀‖ ≤ R → ‖v₀‖ ≤ R →
      ‖galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT m u₀ -
          galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT m v₀‖ ≤
        (1 / Real.sqrt ν) * Real.exp (C₂ / 2 * R ^ 2 / ν ^ 2) *
          ‖projH 2 (by norm_num) m u₀ - projH 2 (by norm_num) m v₀‖ := fun u₀ v₀ hu₀ _ ↦ by
    have hT_bound := hdiff hν hT hR m (v₀ := v₀) hu₀ T (Set.right_mem_Icc.2 hT)
    have hY : ν * ‖galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT m u₀ -
        galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT m v₀‖ ^ 2 ≤
        ‖projH 2 (by norm_num) m u₀ - projH 2 (by norm_num) m v₀‖ ^ 2 *
          Real.exp (C₂ * R ^ 2 / ν ^ 2) := by
      rw [norm_sq_galerkinSolOp_sub_eq]
      linarith [sq_nonneg ‖(galerkinSol 2 (by norm_num) (by norm_num) ν T hT m u₀ T -
        galerkinSol 2 (by norm_num) (by norm_num) ν T hT m v₀ T).toL2‖]
    have hsq : ‖galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT m u₀ -
        galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT m v₀‖ ^ 2 ≤
        ((1 / Real.sqrt ν) * Real.exp (C₂ / 2 * R ^ 2 / ν ^ 2) *
          ‖projH 2 (by norm_num) m u₀ - projH 2 (by norm_num) m v₀‖) ^ 2 := by
      rw [mul_pow, mul_pow, one_div, inv_pow, Real.sq_sqrt hν.le, ← Real.exp_nat_mul]
      have hexp : (2 : ℕ) * (C₂ / 2 * R ^ 2 / ν ^ 2) = C₂ * R ^ 2 / ν ^ 2 := by
        push_cast; ring
      rw [hexp, ← mul_le_mul_iff_right₀ hν]
      have hrhs : ν * (ν⁻¹ * Real.exp (C₂ * R ^ 2 / ν ^ 2) *
          ‖projH 2 (by norm_num) m u₀ - projH 2 (by norm_num) m v₀‖ ^ 2) =
          ‖projH 2 (by norm_num) m u₀ - projH 2 (by norm_num) m v₀‖ ^ 2 *
            Real.exp (C₂ * R ^ 2 / ν ^ 2) := by
        field_simp [hν.ne']
      rw [hrhs]
      linarith
    nlinarith [norm_nonneg (galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT m u₀ -
        galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT m v₀),
      show 0 ≤ (1 / Real.sqrt ν) * Real.exp (C₂ / 2 * R ^ 2 / ν ^ 2) *
        ‖projH 2 (by norm_num) m u₀ - projH 2 (by norm_num) m v₀‖ by positivity]
  refine ⟨LipschitzOnWith.of_dist_le_mul fun u₀ hu₀ v₀ hv₀ ↦ ?_, hproj_bound⟩
  rw [mem_closedBall, dist_zero_right] at hu₀ hv₀
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  exact (hproj_bound u₀ v₀ hu₀ hv₀).trans
    (mul_le_mul_of_nonneg_left (norm_projH_sub_le 2 (by norm_num) m u₀ v₀) (by positivity))

/-- 3D quantitative difference energy bound (`Lemma 3.1`, `lop83.tex:1000`): uniform in `T`,
exponential in $R^4 \lambda_{m-1} / \nu^4$ for `1 ≤ m`. -/
theorem galerkinSol_three_diff_bound :
    ∃ C₃ > 0, ∀ {ν T R : ℝ} (_hν : 0 < ν) (hT : 0 ≤ T) (_hR : 0 ≤ R) {m : ℕ} (_hm : 1 ≤ m)
      {u₀ v₀ : H 3}, ‖u₀‖ ≤ R → ∀ t ∈ Set.Icc 0 T,
        ‖(galerkinSol 3 (by norm_num) (by norm_num) ν T hT m u₀ t -
            galerkinSol 3 (by norm_num) (by norm_num) ν T hT m v₀ t).toL2‖ ^ 2 +
          ν * ∫ s in (0 : ℝ)..t,
            ‖galerkinSol 3 (by norm_num) (by norm_num) ν T hT m u₀ s -
              galerkinSol 3 (by norm_num) (by norm_num) ν T hT m v₀ s‖ ^ 2 ≤
          ‖projH 3 (by norm_num) m u₀ - projH 3 (by norm_num) m v₀‖ ^ 2 *
            Real.exp (C₃ * R ^ 4 *
              UnitAddTorus.stokesEigenvalue 3 (by norm_num) (2 * Real.pi) (m - 1) / ν ^ 4) := by
  obtain ⟨C, hC, hconv⟩ := UnitAddTorus.exists_stokesConvective_self_bound_three (2 * Real.pi)
  refine ⟨C ^ 2, by positivity, fun {ν T R} hν hT hR {m} hm {u₀ v₀} hu₀ t ht ↦ ?_⟩
  let u := galerkinSol 3 (by norm_num) (by norm_num) ν T hT m u₀
  let v := galerkinSol 3 (by norm_num) (by norm_num) ν T hT m v₀
  let f : ℝ → ℝ := fun s ↦ ‖(u s - v s).toL2‖ ^ 2
  let f' : ℝ → ℝ := fun s ↦
    -2 * ν * ‖u s - v s‖ ^ 2 - 2 * UnitAddTorus.stokesConvective (u s - v s) (u s) (u s - v s)
  let g : ℝ → ℝ := fun s ↦ ν * ‖u s - v s‖ ^ 2
  let w : ℝ → ℝ := fun s ↦ (2 * C ^ 2 / ν ^ 3) * ‖u s‖ ^ 4
  have hf_cont : ContinuousOn f (Set.Icc 0 T) := by
    have hfun : f = fun s ↦ ‖galerkinCoeffSol 3 (by norm_num) (by norm_num) ν T hT m u₀ s -
        galerkinCoeffSol 3 (by norm_num) (by norm_num) ν T hT m v₀ s‖ ^ 2 := by
      funext s
      simp only [f, u, v, galerkinSol_def, ← galerkinBasisSumV_sub, norm_galerkinBasisSumV_toL2]
    rw [hfun]
    exact (((continuousOn_galerkinCoeffSol 3 (by norm_num) (by norm_num) ν T hT m u₀).sub
      (continuousOn_galerkinCoeffSol 3 (by norm_num) (by norm_num) ν T hT m v₀)).norm).pow 2
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    continuousOn_const.mul
      ((((continuousOn_galerkinSol 3 (by norm_num) (by norm_num) ν T hT m u₀).sub
        (continuousOn_galerkinSol 3 (by norm_num) (by norm_num) ν T hT m v₀)).norm).pow 2)
  have hw_cont : ContinuousOn w (Set.Icc 0 T) :=
    continuousOn_const.mul
      (((continuousOn_galerkinSol 3 (by norm_num) (by norm_num) ν T hT m u₀).norm).pow 4)
  have hineq : ∀ r ∈ Set.Icc 0 T, f' r + g r ≤ w r * f r := fun r _ ↦ by
    let A := |UnitAddTorus.stokesConvective (u r - v r) (u r) (u r - v r)|
    let x := ‖(u r - v r).toL2‖
    let y := ‖u r - v r‖
    let z := ‖u r‖
    have hb : A ^ 2 ≤ C * x * y ^ 3 * z ^ 2 := hconv (u r - v r) (u r)
    have hsq_rhs : (2 * A) ^ 2 ≤ (ν * y ^ 2 + (2 * C ^ 2 / ν ^ 3) * z ^ 4 * x ^ 2) ^ 2 := by
      have hid : (ν * y ^ 2 + (2 * C ^ 2 / ν ^ 3) * z ^ 4 * x ^ 2) ^ 2 -
          4 * C * x * y ^ 3 * z ^ 2 =
          (ν * y ^ 2 - (2 * C / ν) * x * y * z ^ 2) ^ 2 +
            ((2 * C ^ 2 / ν ^ 3) * z ^ 4 * x ^ 2) ^ 2 := by
        field_simp [hν.ne']; ring
      have hge : 4 * C * x * y ^ 3 * z ^ 2 ≤
          (ν * y ^ 2 + (2 * C ^ 2 / ν ^ 3) * z ^ 4 * x ^ 2) ^ 2 := by
        nlinarith [hid, sq_nonneg (ν * y ^ 2 - (2 * C / ν) * x * y * z ^ 2),
          sq_nonneg ((2 * C ^ 2 / ν ^ 3) * z ^ 4 * x ^ 2)]
      linarith
    have hyoung : 2 * A ≤ ν * y ^ 2 + (2 * C ^ 2 / ν ^ 3) * z ^ 4 * x ^ 2 := by
      nlinarith [show 0 ≤ 2 * A by positivity,
        show 0 ≤ ν * y ^ 2 + (2 * C ^ 2 / ν ^ 3) * z ^ 4 * x ^ 2 by positivity]
    have hneg : -UnitAddTorus.stokesConvective (u r - v r) (u r) (u r - v r) ≤ A :=
      neg_le_abs _
    dsimp only [f, f', g, w, x, y, z] at hyoung ⊢
    linarith
  have hgron := gronwall_energy_diff hT hf_cont hg_cont hw_cont
    (fun r _ ↦ mul_nonneg hν.le (sq_nonneg _))
    (fun r _ ↦ mul_nonneg (div_nonneg (by positivity) (pow_nonneg hν.le 3))
      (pow_nonneg (norm_nonneg _) 4))
    (fun r hr ↦ hasDerivWithinAt_galerkinSol_diff_norm_sq 3 (by norm_num) (by norm_num)
      hν.le hT m u₀ v₀ hr)
    hineq ht
  have hf0 : f 0 = ‖projH 3 (by norm_num) m u₀ - projH 3 (by norm_num) m v₀‖ ^ 2 := by
    simp only [f, u, v, map_sub, galerkinSol_zero_toL2]
  let Λ : ℝ := UnitAddTorus.stokesEigenvalue 3 (by norm_num) (2 * Real.pi) (m - 1)
  have hΛ : 0 ≤ Λ := (UnitAddTorus.stokesEigenvalue_pos 3 (by norm_num) Real.two_pi_pos.ne' _).le
  have hRsq : ‖u₀‖ ^ 2 ≤ R ^ 2 := by
    calc ‖u₀‖ ^ 2 = ‖u₀‖ * ‖u₀‖ := sq _
      _ ≤ R * R := mul_le_mul hu₀ hu₀ (norm_nonneg u₀) hR
      _ = R ^ 2 := (sq R).symm
  have hu_sup : ∀ s ∈ Set.Icc 0 t, ‖u s‖ ^ 4 ≤ (Λ * R ^ 2) * ‖u s‖ ^ 2 := fun s hs ↦ by
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hinv := norm_galerkinBasisSumV_le_of_pos 3 (by norm_num) hm
      (galerkinCoeffSol 3 (by norm_num) (by norm_num) ν T hT m u₀ s)
    have hcoeff : ‖galerkinCoeffSol 3 (by norm_num) (by norm_num) ν T hT m u₀ s‖ ≤ R :=
      ((norm_galerkinCoeffSol_le 3 (by norm_num) (by norm_num) hν.le hT m u₀ hsT).trans
        (norm_encoderH_le 3 (by norm_num) m u₀)).trans hu₀
    have hu_le : ‖u s‖ ≤ Real.sqrt Λ * R :=
      hinv.trans (mul_le_mul_of_nonneg_left hcoeff (Real.sqrt_nonneg Λ))
    have hu_sq : ‖u s‖ ^ 2 ≤ Λ * R ^ 2 := by
      calc ‖u s‖ ^ 2 ≤ (Real.sqrt Λ * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu_le 2
        _ = Λ * R ^ 2 := by rw [mul_pow, Real.sq_sqrt hΛ]
    calc ‖u s‖ ^ 4 = ‖u s‖ ^ 2 * ‖u s‖ ^ 2 := by ring
      _ ≤ (Λ * R ^ 2) * ‖u s‖ ^ 2 := mul_le_mul_of_nonneg_right hu_sq (sq_nonneg _)
  have hint_u4 : ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 4 ≤ (Λ * R ^ 2) * ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2 := by
    have hint1 : IntervalIntegrable (fun s ↦ ‖u s‖ ^ 4) volume 0 t :=
      ((((continuousOn_galerkinSol 3 (by norm_num) (by norm_num) ν T hT m u₀).norm).pow 4).mono
        (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hint2 : IntervalIntegrable (fun s ↦ (Λ * R ^ 2) * ‖u s‖ ^ 2) volume 0 t :=
      ((continuousOn_const.mul
        (((continuousOn_galerkinSol 3 (by norm_num) (by norm_num) ν T hT m u₀).norm).pow 2)).mono
        (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    calc ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 4
        ≤ ∫ s in (0 : ℝ)..t, (Λ * R ^ 2) * ‖u s‖ ^ 2 :=
          intervalIntegral.integral_mono_on ht.1 hint1 hint2 hu_sup
      _ = (Λ * R ^ 2) * ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2 := intervalIntegral.integral_const_mul _ _
  have hE := (isEnergyInequality_def _ _ _ _ _).1
    (isEnergyInequality_galerkinSol 3 (by norm_num) (by norm_num) hν.le hT m u₀) t ht
  have hint_u2 : ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2 ≤ R ^ 2 / (2 * ν) := by
    have h2ν : 0 < 2 * ν := by positivity
    rw [le_div_iff₀ h2ν]
    linarith [sq_nonneg ‖(u t).toL2‖]
  have hexp_arg : ∫ s in (0 : ℝ)..t, w s ≤ C ^ 2 * R ^ 4 * Λ / ν ^ 4 := by
    dsimp only [w]
    rw [intervalIntegral.integral_const_mul]
    calc (2 * C ^ 2 / ν ^ 3) * ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 4
        ≤ (2 * C ^ 2 / ν ^ 3) * ((Λ * R ^ 2) * ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hint_u4 (by positivity)
      _ ≤ (2 * C ^ 2 / ν ^ 3) * ((Λ * R ^ 2) * (R ^ 2 / (2 * ν))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hint_u2 (mul_nonneg hΛ (sq_nonneg R))) (by positivity)
      _ = C ^ 2 * R ^ 4 * Λ / ν ^ 4 := by field_simp [hν.ne']
  rw [hf0, show (∫ s in (0 : ℝ)..t, g s) = ν * ∫ s in (0 : ℝ)..t, ‖u s - v s‖ ^ 2 from
    intervalIntegral.integral_const_mul ν _] at hgron
  exact hgron.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp_arg) (sq_nonneg _))

/-- Lemma 3.1 (`ICNS:lips`, 3D): uniform-in-`T` Lipschitz bound on `galerkinSolOp` over
`closedBall 0 R` for `1 ≤ m`, exponential in $R^4 \lambda_{m-1} / \nu^4$, together with the sharp
`projH` form. -/
theorem exists_lipschitzOnWith_galerkinSolOp_three :
    ∃ C₃ > 0, ∀ {ν T R : ℝ} (_hν : 0 < ν) (hT : 0 ≤ T) (_hR : 0 ≤ R) {m : ℕ} (_hm : 1 ≤ m),
      LipschitzOnWith
        ((1 / Real.sqrt ν) *
          Real.exp (C₃ * R ^ 4 *
            UnitAddTorus.stokesEigenvalue 3 (by norm_num) (2 * Real.pi) (m - 1) / ν ^ 4)).toNNReal
        (galerkinSolOp 3 (by norm_num) (by norm_num) ν T hT m)
        (Metric.closedBall (0 : H 3) R) ∧
      ∀ u₀ v₀ : H 3, ‖u₀‖ ≤ R → ‖v₀‖ ≤ R →
        ‖galerkinSolOp 3 (by norm_num) (by norm_num) ν T hT m u₀ -
            galerkinSolOp 3 (by norm_num) (by norm_num) ν T hT m v₀‖ ≤
          (1 / Real.sqrt ν) *
            Real.exp (C₃ * R ^ 4 *
              UnitAddTorus.stokesEigenvalue 3 (by norm_num) (2 * Real.pi) (m - 1) / ν ^ 4) *
            ‖projH 3 (by norm_num) m u₀ - projH 3 (by norm_num) m v₀‖ := by
  obtain ⟨C₃, hC₃, hdiff⟩ := galerkinSol_three_diff_bound
  refine ⟨C₃ / 2, by positivity, fun {ν T R} hν hT hR {m} hm ↦ ?_⟩
  let Λ : ℝ := UnitAddTorus.stokesEigenvalue 3 (by norm_num) (2 * Real.pi) (m - 1)
  have hproj_bound : ∀ u₀ v₀ : H 3, ‖u₀‖ ≤ R → ‖v₀‖ ≤ R →
      ‖galerkinSolOp 3 (by norm_num) (by norm_num) ν T hT m u₀ -
          galerkinSolOp 3 (by norm_num) (by norm_num) ν T hT m v₀‖ ≤
        (1 / Real.sqrt ν) * Real.exp (C₃ / 2 * R ^ 4 * Λ / ν ^ 4) *
          ‖projH 3 (by norm_num) m u₀ - projH 3 (by norm_num) m v₀‖ := fun u₀ v₀ hu₀ _ ↦ by
    have hT_bound := hdiff hν hT hR hm (v₀ := v₀) hu₀ T (Set.right_mem_Icc.2 hT)
    have hY : ν * ‖galerkinSolOp 3 (by norm_num) (by norm_num) ν T hT m u₀ -
        galerkinSolOp 3 (by norm_num) (by norm_num) ν T hT m v₀‖ ^ 2 ≤
        ‖projH 3 (by norm_num) m u₀ - projH 3 (by norm_num) m v₀‖ ^ 2 *
          Real.exp (C₃ * R ^ 4 * Λ / ν ^ 4) := by
      rw [norm_sq_galerkinSolOp_sub_eq]
      linarith [sq_nonneg ‖(galerkinSol 3 (by norm_num) (by norm_num) ν T hT m u₀ T -
        galerkinSol 3 (by norm_num) (by norm_num) ν T hT m v₀ T).toL2‖]
    have hsq : ‖galerkinSolOp 3 (by norm_num) (by norm_num) ν T hT m u₀ -
        galerkinSolOp 3 (by norm_num) (by norm_num) ν T hT m v₀‖ ^ 2 ≤
        ((1 / Real.sqrt ν) * Real.exp (C₃ / 2 * R ^ 4 * Λ / ν ^ 4) *
          ‖projH 3 (by norm_num) m u₀ - projH 3 (by norm_num) m v₀‖) ^ 2 := by
      rw [mul_pow, mul_pow, one_div, inv_pow, Real.sq_sqrt hν.le, ← Real.exp_nat_mul]
      have hexp : (2 : ℕ) * (C₃ / 2 * R ^ 4 * Λ / ν ^ 4) = C₃ * R ^ 4 * Λ / ν ^ 4 := by
        push_cast; ring
      rw [hexp, ← mul_le_mul_iff_right₀ hν]
      have hrhs : ν * (ν⁻¹ * Real.exp (C₃ * R ^ 4 * Λ / ν ^ 4) *
          ‖projH 3 (by norm_num) m u₀ - projH 3 (by norm_num) m v₀‖ ^ 2) =
          ‖projH 3 (by norm_num) m u₀ - projH 3 (by norm_num) m v₀‖ ^ 2 *
            Real.exp (C₃ * R ^ 4 * Λ / ν ^ 4) := by
        field_simp [hν.ne']
      rw [hrhs]
      linarith
    nlinarith [norm_nonneg (galerkinSolOp 3 (by norm_num) (by norm_num) ν T hT m u₀ -
        galerkinSolOp 3 (by norm_num) (by norm_num) ν T hT m v₀),
      show 0 ≤ (1 / Real.sqrt ν) * Real.exp (C₃ / 2 * R ^ 4 * Λ / ν ^ 4) *
        ‖projH 3 (by norm_num) m u₀ - projH 3 (by norm_num) m v₀‖ by positivity]
  refine ⟨LipschitzOnWith.of_dist_le_mul fun u₀ hu₀ v₀ hv₀ ↦ ?_, hproj_bound⟩
  rw [mem_closedBall, dist_zero_right] at hu₀ hv₀
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  exact (hproj_bound u₀ v₀ hu₀ hv₀).trans
    (mul_le_mul_of_nonneg_left (norm_projH_sub_le 3 (by norm_num) m u₀ v₀) (by positivity))

end GalerkinLipschitzBounds

end Papers.arxiv_2306_10685
