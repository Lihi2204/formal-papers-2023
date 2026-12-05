module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Alleaume, Miroslav Krstic,
   "Ensembles of Hyperbolic PDEs: Stabilization by Backstepping", arXiv:2307.13195 (v1),
   https://arxiv.org/abs/2307.13195, DOI: https://doi.org/10.1109/TAC.2024.3446723. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.HilbertSchmidt
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Core Definitions for Continuum Ensembles of Coupled Hyperbolic PDEs

This module defines the domains, Hilbert space carriers, integral and multiplication operators,
joint spatial-ensemble norm, and PDE / backstepping kernel equations for continuum ensembles of
coupled first-order hyperbolic PDEs on $(x, y) \in [0, 1]^2$.

## Main declarations

* `unitIcc`, `triDomain`, `isCompact_triDomain`, `nonempty_triDomain`: the spatial/ensemble
  interval $[0, 1]$ and triangular domain $\mathcal{T} = \{(x, \xi) : 0 \le \xi \le x \le 1\}$.
* `EnsembleL2`, `embedContinuousUnitIcc`: the real Hilbert space $E = L^2([0, 1]; \mathbb{R})$
  and canonical embedding of continuous functions on $[0, 1]$ into $E$.
* `ensembleIntegralOp`, `ensembleIntegralOpTranspose`, `inner_ensembleIntegralOp_eq_transpose`:
  the kernel integral operator $\boldsymbol{\Theta}(x)$ and its transpose $\boldsymbol{\Theta}^t(x)$
  on $E$, together with the adjoint identity $\langle a, \boldsymbol{\Theta}(x) b \rangle_E =
  \langle \boldsymbol{\Theta}^t(x) a, b \rangle_E$.
* `ensembleMultOp`, `ensembleMultOpInv`: the positive diagonal multiplication operator
  $\boldsymbol{L}(x)$ and its bounded inverse $\boldsymbol{L}(x)^{-1}$ on $E$.
* `AugmentedState`, `jointSpatialNorm`: the augmented Hilbert space $E^* = E \times \mathbb{R}$
  and the spatial-ensemble $L^2_{x,y}$ norm $\|(u, v)\|_{x,y}$.
* `IsOriginalEnsembleSystem`, `backsteppingBeta`, `backsteppingFeedback`,
  `IsTargetCascadeSystem`, `IsKernelPDESolution`, `IsScalarKernelPDESolution`:
  the open-loop plant, backstepping transformation and feedback law, target cascade PDE system,
  and kernel Goursat equations.

## Source correspondence

* `JOURNAL-paper-ensemble-backstepping.tex` (`arXiv:2307.13195v1`):
  - Section 2 (`\label{sec-model}`, eqs. (2)–(13)): `EnsembleL2`, `ensembleIntegralOp`,
    `ensembleIntegralOpTranspose`, `inner_ensembleIntegralOp_eq_transpose`, `ensembleMultOp`,
    `IsOriginalEnsembleSystem`.
  - Section 3 (`\label{sec-design}`, eqs. (14)–(38)): `triDomain`, `AugmentedState`,
    `jointSpatialNorm`, `backsteppingBeta`, `backsteppingFeedback`, `IsTargetCascadeSystem`,
    `IsKernelPDESolution`, `IsScalarKernelPDESolution`.

## Formalization Notes

* Eq. (29) (`\eqref{mkeq1}`, `JOURNAL-paper-ensemble-backstepping.tex`, line 370 of
  `arXiv:2307.13195v1`) writes $W(x, y)$ instead of $W(\xi, y)$; `IsScalarKernelPDESolution` uses
  the corrected $W(\xi, y)$ matching eq. (26) (`\eqref{keq2}`). See
  `README.md#formalization-notes`.
-/

public section

open Set MeasureTheory intervalIntegral
open scoped InnerProductSpace

namespace Papers.arxiv_2307_13195

/-! ### 1. Spatial-Ensemble Domains -/

/-- The normalized spatial and ensemble interval $[0, 1]$. -/
@[expose] def unitIcc : Set ℝ := Set.Icc (0 : ℝ) 1

@[simp, grind =]
theorem mem_unitIcc_iff {x : ℝ} : x ∈ unitIcc ↔ 0 ≤ x ∧ x ≤ 1 := Iff.rfl

theorem unitIcc_def : unitIcc = Set.Icc (0 : ℝ) 1 := rfl

theorem isCompact_unitIcc : IsCompact unitIcc := isCompact_Icc

theorem nonempty_unitIcc : unitIcc.Nonempty := ⟨0, le_rfl, zero_le_one⟩

theorem convex_unitIcc : Convex ℝ unitIcc := convex_Icc 0 1

theorem zero_mem_unitIcc : (0 : ℝ) ∈ unitIcc := ⟨le_rfl, zero_le_one⟩

theorem one_mem_unitIcc : (1 : ℝ) ∈ unitIcc := ⟨zero_le_one, le_rfl⟩

/-- The triangular domain $\mathcal{T} = \{(x, \xi) \in \mathbb{R}^2 : 0 \le \xi \le x \le 1\}$
supporting Volterra and backstepping kernels. -/
@[expose] def triDomain : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1}

@[simp, grind =]
theorem mem_triDomain_iff {p : ℝ × ℝ} : p ∈ triDomain ↔ 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1 := Iff.rfl

theorem triDomain_def : triDomain = {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1} := rfl

theorem triDomain_subset_prod : triDomain ⊆ unitIcc ×ˢ unitIcc := by
  rintro ⟨x, ξ⟩ ⟨h0, hξx, hx1⟩
  exact ⟨⟨h0.trans hξx, hx1⟩, ⟨h0, hξx.trans hx1⟩⟩

theorem isCompact_triDomain : IsCompact triDomain := by
  have hclosed : IsClosed triDomain := by
    have h1 : IsClosed {p : ℝ × ℝ | 0 ≤ p.2} := isClosed_le continuous_const continuous_snd
    have h2 : IsClosed {p : ℝ × ℝ | p.2 ≤ p.1} := isClosed_le continuous_snd continuous_fst
    have h3 : IsClosed {p : ℝ × ℝ | p.1 ≤ 1} := isClosed_le continuous_fst continuous_const
    exact h1.inter (h2.inter h3)
  exact (isCompact_unitIcc.prod isCompact_unitIcc).of_isClosed_subset hclosed triDomain_subset_prod

theorem nonempty_triDomain : triDomain.Nonempty := ⟨(0, 0), le_rfl, le_rfl, zero_le_one⟩

theorem diag_mem_triDomain {x : ℝ} (hx : x ∈ unitIcc) : (x, x) ∈ triDomain :=
  ⟨hx.1, le_rfl, hx.2⟩

theorem left_edge_mem_triDomain {x : ℝ} (hx : x ∈ unitIcc) : (x, 0) ∈ triDomain :=
  ⟨le_rfl, hx.1, hx.2⟩

theorem seg_mem_triDomain {x ξ s : ℝ} (hp : (x, ξ) ∈ triDomain) (hξs : ξ ≤ s) (hsx : s ≤ x) :
    (x, s) ∈ triDomain ∧ (s, ξ) ∈ triDomain :=
  ⟨⟨hp.1.trans hξs, hsx, hp.2.2⟩, ⟨hp.1, hξs, hsx.trans hp.2.2⟩⟩

/-! ### 2. Concrete Ensemble Hilbert Space $L^2([0, 1]; \mathbb{R})$ and Operators -/

/-- The canonical ensemble Hilbert space $E = L^2([0, 1]; \mathbb{R})$ equipped with the standard
inner product $\langle p, q \rangle_E = \int_0^1 p(y) q(y)\,dy$. -/
abbrev EnsembleL2 : Type := Lp ℝ 2 unitIccMeasure

private theorem memLp_unitIcc_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f unitIcc) :
    MemLp f 2 unitIccMeasure := by
  obtain ⟨M, hM⟩ := isCompact_unitIcc.exists_bound_of_continuousOn hf
  have hle : eLpNorm f 2 unitIccMeasure ≤
      unitIccMeasure univ ^ (ENNReal.toReal 2)⁻¹ * ENNReal.ofReal (max M 0) := by
    refine eLpNorm_le_of_ae_bound (hf.aestronglyMeasurable measurableSet_Icc) ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun y hy ↦ by
      simpa [Real.norm_eq_abs] using (hM y hy).trans (le_max_left M 0)
  have hmeas : unitIccMeasure univ = 1 :=
    show (volume.restrict (Set.Icc (0 : ℝ) 1)) univ = 1 by simp [Real.volume_Icc]
  rw [hmeas, ENNReal.one_rpow, one_mul] at hle
  exact lt_top_iff_ne_top.2 (lt_of_le_of_lt hle ENNReal.ofReal_lt_top).ne

private theorem memLp_unitIccProd_of_continuousOn {K : ℝ × ℝ → ℝ}
    (hK : ContinuousOn K (unitIcc ×ˢ unitIcc)) :
    MemLp K 2 (unitIccMeasure.prod unitIccMeasure) := by
  obtain ⟨M, hM⟩ := (isCompact_unitIcc.prod isCompact_unitIcc).exists_bound_of_continuousOn hK
  have hprod : unitIccMeasure.prod unitIccMeasure =
      (volume.prod volume).restrict (unitIcc ×ˢ unitIcc) :=
    Measure.prod_restrict unitIcc unitIcc
  have hle : eLpNorm K 2 (unitIccMeasure.prod unitIccMeasure) ≤
      (unitIccMeasure.prod unitIccMeasure) univ ^ (ENNReal.toReal 2)⁻¹ *
        ENNReal.ofReal (max M 0) := by
    rw [hprod]
    refine eLpNorm_le_of_ae_bound
      (hK.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)) ?_
    simp only [unitIcc, ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)]
    exact Filter.Eventually.of_forall fun q hq ↦ by
      simpa [Real.norm_eq_abs] using (hM q hq).trans (le_max_left M 0)
  have hmeas : (unitIccMeasure.prod unitIccMeasure) univ = 1 := by
    rw [← univ_prod_univ, Measure.prod_prod]
    change (volume.restrict (Set.Icc (0 : ℝ) 1)) univ *
      (volume.restrict (Set.Icc (0 : ℝ) 1)) univ = 1
    simp [Real.volume_Icc]
  rw [hmeas, ENNReal.one_rpow, one_mul] at hle
  exact lt_top_iff_ne_top.2 (lt_of_le_of_lt hle ENNReal.ofReal_lt_top).ne

/-- Embed a function continuous on $[0, 1]$ into `EnsembleL2`. -/
noncomputable def embedContinuousUnitIcc (f : ℝ → ℝ) (hf : ContinuousOn f unitIcc) :
    EnsembleL2 :=
  (memLp_unitIcc_of_continuousOn hf).toLp f

theorem coeFn_embedContinuousUnitIcc (f : ℝ → ℝ) (hf : ContinuousOn f unitIcc) :
    (embedContinuousUnitIcc f hf : ℝ → ℝ) =ᵐ[unitIccMeasure] f := by
  rw [embedContinuousUnitIcc]
  exact (memLp_unitIcc_of_continuousOn hf).coeFn_toLp

theorem inner_embedContinuousUnitIcc (f g : ℝ → ℝ)
    (hf : ContinuousOn f unitIcc) (hg : ContinuousOn g unitIcc) :
    ⟪embedContinuousUnitIcc f hf, embedContinuousUnitIcc g hg⟫_ℝ =
      ∫ y in (0 : ℝ)..1, f y * g y := by
  rw [L2.inner_def, intervalIntegral.integral_of_le zero_le_one,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_embedContinuousUnitIcc f hf,
    coeFn_embedContinuousUnitIcc g hg] with y hyf hyg
  rw [hyf, hyg]
  simp [mul_comm]

theorem norm_embedContinuousUnitIcc_le (f : ℝ → ℝ) (hf : ContinuousOn f unitIcc)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ y ∈ unitIcc, |f y| ≤ M) :
    ‖embedContinuousUnitIcc f hf‖ ≤ M := by
  rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_embedContinuousUnitIcc f hf)]
  have h1 : eLpNorm f 2 unitIccMeasure ≤
      unitIccMeasure univ ^ (ENNReal.toReal 2)⁻¹ * ENNReal.ofReal M := by
    refine eLpNorm_le_of_ae_bound (hf.aestronglyMeasurable measurableSet_Icc) ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun y hy ↦ by
      simpa [Real.norm_eq_abs] using hbound y hy
  have hmeas : unitIccMeasure univ = 1 :=
    show (volume.restrict (Set.Icc (0 : ℝ) 1)) univ = 1 by simp [Real.volume_Icc]
  rw [hmeas, ENNReal.one_rpow, one_mul] at h1
  have hne : eLpNorm f 2 unitIccMeasure ≠ ⊤ :=
    (lt_of_le_of_lt h1 ENNReal.ofReal_lt_top).ne
  exact ((ENNReal.toReal_le_toReal hne ENNReal.ofReal_ne_top).2 h1).trans (by simp [hM])

/-- Embed a continuous kernel $y \mapsto \theta(x, y, \eta)$ as an $L^2([0, 1]^2)$ kernel. -/
noncomputable def kernelSliceL2 (θ : ℝ → ℝ → ℝ → ℝ)
    (hθ : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ θ p.1 p.2.1 p.2.2)
      (unitIcc ×ˢ unitIcc ×ˢ unitIcc)) (x : ℝ) (hx : x ∈ unitIcc) :
    Lp ℝ 2 (unitIccMeasure.prod unitIccMeasure) :=
  have hcont : ContinuousOn (fun q : ℝ × ℝ ↦ θ x q.1 q.2) (unitIcc ×ˢ unitIcc) :=
    hθ.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hq ↦ ⟨hx, hq.1, hq.2⟩
  (memLp_unitIccProd_of_continuousOn hcont).toLp (fun q : ℝ × ℝ ↦ θ x q.1 q.2)

/-- The integral coupling operator $\boldsymbol{\Theta}(x) \in \mathcal{L}(E)$ defined by
$(\boldsymbol{\Theta}(x) a)(y) = \int_0^1 \theta(x, y, \eta) a(\eta)\,d\eta$. -/
noncomputable def ensembleIntegralOp (θ : ℝ → ℝ → ℝ → ℝ)
    (hθ : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ θ p.1 p.2.1 p.2.2)
      (unitIcc ×ˢ unitIcc ×ˢ unitIcc)) (x : ℝ) :
    EnsembleL2 →L[ℝ] EnsembleL2 := by
  classical
  exact if hx : x ∈ unitIcc then hilbertSchmidtIntegralCLM (kernelSliceL2 θ hθ x hx) else 0

/-- The transpose integral operator $\boldsymbol{\Theta}^t(x) \in \mathcal{L}(E)$ defined by
$(\boldsymbol{\Theta}^t(x) a)(y) = \int_0^1 \theta(x, \eta, y) a(\eta)\,d\eta$. -/
noncomputable def ensembleIntegralOpTranspose (θ : ℝ → ℝ → ℝ → ℝ)
    (hθ : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ θ p.1 p.2.1 p.2.2)
      (unitIcc ×ˢ unitIcc ×ˢ unitIcc)) (x : ℝ) :
    EnsembleL2 →L[ℝ] EnsembleL2 := by
  classical
  exact if hx : x ∈ unitIcc then
    hilbertSchmidtIntegralCLM (adjointKernelL2 (kernelSliceL2 θ hθ x hx))
  else 0

theorem inner_ensembleIntegralOp_eq_transpose (θ : ℝ → ℝ → ℝ → ℝ)
    (hθ : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ θ p.1 p.2.1 p.2.2)
      (unitIcc ×ˢ unitIcc ×ˢ unitIcc)) (x : ℝ) (a b : EnsembleL2) :
    ⟪a, ensembleIntegralOp θ hθ x b⟫_ℝ = ⟪ensembleIntegralOpTranspose θ hθ x a, b⟫_ℝ := by
  classical
  by_cases hx : x ∈ unitIcc
  · rw [ensembleIntegralOp, ensembleIntegralOpTranspose, dite_eq_left hx, dite_eq_left hx]
    rw [← adjoint_hilbertSchmidtIntegralCLM, ContinuousLinearMap.adjoint_inner_left]
  · simp [ensembleIntegralOp, ensembleIntegralOpTranspose, hx]

theorem coeFn_kernelSliceL2 (θ : ℝ → ℝ → ℝ → ℝ)
    (hθ : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ θ p.1 p.2.1 p.2.2)
      (unitIcc ×ˢ unitIcc ×ˢ unitIcc)) {x : ℝ} (hx : x ∈ unitIcc) :
    (kernelSliceL2 θ hθ x hx : ℝ × ℝ → ℝ) =ᵐ[unitIccMeasure.prod unitIccMeasure]
      fun q : ℝ × ℝ ↦ θ x q.1 q.2 := by
  have hcont : ContinuousOn (fun q : ℝ × ℝ ↦ θ x q.1 q.2) (unitIcc ×ˢ unitIcc) :=
    hθ.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hq ↦ ⟨hx, hq.1, hq.2⟩
  rw [kernelSliceL2]
  exact (memLp_unitIccProd_of_continuousOn hcont).coeFn_toLp

private theorem norm_lpProd_le_of_ae_continuousOn {K : Lp ℝ 2 (unitIccMeasure.prod unitIccMeasure)}
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (unitIcc ×ˢ unitIcc))
    (hae : (K : ℝ × ℝ → ℝ) =ᵐ[unitIccMeasure.prod unitIccMeasure] f) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ y ∈ unitIcc, ∀ η ∈ unitIcc, |f (y, η)| ≤ M) :
    ‖K‖ ≤ M := by
  rw [Lp.norm_def, eLpNorm_congr_ae hae]
  have hprod : unitIccMeasure.prod unitIccMeasure =
      (volume.prod volume).restrict (unitIcc ×ˢ unitIcc) :=
    Measure.prod_restrict unitIcc unitIcc
  have h1 : eLpNorm f 2 (unitIccMeasure.prod unitIccMeasure) ≤
      (unitIccMeasure.prod unitIccMeasure) univ ^ (ENNReal.toReal 2)⁻¹ * ENNReal.ofReal M := by
    rw [hprod]
    refine eLpNorm_le_of_ae_bound
      (hf.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)) ?_
    simp only [unitIcc, ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)]
    exact Filter.Eventually.of_forall fun q hq ↦ by
      simpa [Real.norm_eq_abs] using hbound q.1 hq.1 q.2 hq.2
  have hmeas : (unitIccMeasure.prod unitIccMeasure) univ = 1 := by
    rw [← univ_prod_univ, Measure.prod_prod]
    change (volume.restrict (Set.Icc (0 : ℝ) 1)) univ *
      (volume.restrict (Set.Icc (0 : ℝ) 1)) univ = 1
    simp [Real.volume_Icc]
  rw [hmeas, ENNReal.one_rpow, one_mul] at h1
  have hne : eLpNorm f 2 (unitIccMeasure.prod unitIccMeasure) ≠ ⊤ :=
    (lt_of_le_of_lt h1 ENNReal.ofReal_lt_top).ne
  exact ((ENNReal.toReal_le_toReal hne ENNReal.ofReal_ne_top).2 h1).trans (by simp [hM])

theorem coeFn_ensembleIntegralOp (θ : ℝ → ℝ → ℝ → ℝ)
    (hθ : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ θ p.1 p.2.1 p.2.2)
      (unitIcc ×ˢ unitIcc ×ˢ unitIcc)) {x : ℝ} (hx : x ∈ unitIcc) (a : EnsembleL2) :
    (ensembleIntegralOp θ hθ x a : ℝ → ℝ) =ᵐ[unitIccMeasure]
      fun y ↦ ∫ η in (0 : ℝ)..1, θ x y η * a η := by
  classical
  rw [ensembleIntegralOp, dite_eq_left hx]
  have hhs := coeFn_hilbertSchmidtIntegralCLM (kernelSliceL2 θ hθ x hx) a
  have hae := Measure.ae_ae_of_ae_prod (coeFn_kernelSliceL2 θ hθ hx)
  filter_upwards [hhs, hae] with y hy1 hy2
  rw [hy1, intervalIntegral.integral_of_le zero_le_one,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [hy2] with η hη
  rw [hη]

theorem coeFn_ensembleIntegralOpTranspose (θ : ℝ → ℝ → ℝ → ℝ)
    (hθ : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ θ p.1 p.2.1 p.2.2)
      (unitIcc ×ˢ unitIcc ×ˢ unitIcc)) {x : ℝ} (hx : x ∈ unitIcc) (a : EnsembleL2) :
    (ensembleIntegralOpTranspose θ hθ x a : ℝ → ℝ) =ᵐ[unitIccMeasure]
      fun y ↦ ∫ η in (0 : ℝ)..1, θ x η y * a η := by
  classical
  rw [ensembleIntegralOpTranspose, dite_eq_left hx]
  have hhs := coeFn_hilbertSchmidtIntegralCLM (adjointKernelL2 (kernelSliceL2 θ hθ x hx)) a
  have hadj : (adjointKernelL2 (kernelSliceL2 θ hθ x hx) : ℝ × ℝ → ℝ) =ᵐ[
        unitIccMeasure.prod unitIccMeasure] fun q : ℝ × ℝ ↦ θ x q.2 q.1 := by
    have h1 := coeFn_adjointKernelL2 (kernelSliceL2 θ hθ x hx)
    have h2 := (Measure.measurePreserving_swap (μ := unitIccMeasure)
      (ν := unitIccMeasure)).quasiMeasurePreserving.ae (coeFn_kernelSliceL2 θ hθ hx)
    filter_upwards [h1, h2] with q hq1 hq2
    simpa [starRingEnd_apply, star_trivial] using hq1.trans hq2
  have hae := Measure.ae_ae_of_ae_prod hadj
  filter_upwards [hhs, hae] with y hy1 hy2
  rw [hy1, intervalIntegral.integral_of_le zero_le_one,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [hy2] with η hη
  rw [hη]

theorem norm_ensembleIntegralOp_le (θ : ℝ → ℝ → ℝ → ℝ)
    (hθ : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ θ p.1 p.2.1 p.2.2)
      (unitIcc ×ˢ unitIcc ×ˢ unitIcc)) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ p ∈ unitIcc ×ˢ unitIcc ×ˢ unitIcc, |θ p.1 p.2.1 p.2.2| ≤ M) (x : ℝ) :
    ‖ensembleIntegralOp θ hθ x‖ ≤ M := by
  classical
  by_cases hx : x ∈ unitIcc
  · rw [ensembleIntegralOp, dite_eq_left hx]
    have hcont : ContinuousOn (fun q : ℝ × ℝ ↦ θ x q.1 q.2) (unitIcc ×ˢ unitIcc) :=
      hθ.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hq ↦ ⟨hx, hq.1, hq.2⟩
    exact (norm_hilbertSchmidtIntegralCLM_apply_le _).trans
      (norm_lpProd_le_of_ae_continuousOn hcont (coeFn_kernelSliceL2 θ hθ hx) hM
        fun y hy η hη ↦ hbound (x, y, η) ⟨hx, hy, hη⟩)
  · simp [ensembleIntegralOp, hx, hM]

theorem norm_ensembleIntegralOpTranspose_le (θ : ℝ → ℝ → ℝ → ℝ)
    (hθ : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ θ p.1 p.2.1 p.2.2)
      (unitIcc ×ˢ unitIcc ×ˢ unitIcc)) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ p ∈ unitIcc ×ˢ unitIcc ×ˢ unitIcc, |θ p.1 p.2.1 p.2.2| ≤ M) (x : ℝ) :
    ‖ensembleIntegralOpTranspose θ hθ x‖ ≤ M := by
  classical
  by_cases hx : x ∈ unitIcc
  · rw [ensembleIntegralOpTranspose, dite_eq_left hx]
    have hcont : ContinuousOn (fun q : ℝ × ℝ ↦ θ x q.1 q.2) (unitIcc ×ˢ unitIcc) :=
      hθ.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hq ↦ ⟨hx, hq.1, hq.2⟩
    refine (norm_hilbertSchmidtIntegralCLM_apply_le _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact norm_lpProd_le_of_ae_continuousOn hcont (coeFn_kernelSliceL2 θ hθ hx) hM
      fun y hy η hη ↦ hbound (x, y, η) ⟨hx, hy, hη⟩
  · simp [ensembleIntegralOpTranspose, hx, hM]

private theorem norm_kernelSliceL2_sub_le (θ : ℝ → ℝ → ℝ → ℝ)
    (hθ : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ θ p.1 p.2.1 p.2.2)
      (unitIcc ×ˢ unitIcc ×ˢ unitIcc)) {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ unitIcc) (hx₂ : x₂ ∈ unitIcc)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ y ∈ unitIcc, ∀ η ∈ unitIcc, |θ x₁ y η - θ x₂ y η| ≤ M) :
    ‖kernelSliceL2 θ hθ x₁ hx₁ - kernelSliceL2 θ hθ x₂ hx₂‖ ≤ M := by
  have hdiff : ((kernelSliceL2 θ hθ x₁ hx₁ - kernelSliceL2 θ hθ x₂ hx₂ :
        Lp ℝ 2 (unitIccMeasure.prod unitIccMeasure)) : ℝ × ℝ → ℝ) =ᵐ[
          unitIccMeasure.prod unitIccMeasure]
      fun q : ℝ × ℝ ↦ θ x₁ q.1 q.2 - θ x₂ q.1 q.2 := by
    filter_upwards [Lp.coeFn_sub (kernelSliceL2 θ hθ x₁ hx₁) (kernelSliceL2 θ hθ x₂ hx₂),
      coeFn_kernelSliceL2 θ hθ hx₁, coeFn_kernelSliceL2 θ hθ hx₂] with q hq h1 h2
    rw [hq, Pi.sub_apply, h1, h2]
  have hc1 : ContinuousOn (fun q : ℝ × ℝ ↦ θ x₁ q.1 q.2) (unitIcc ×ˢ unitIcc) :=
    hθ.comp (continuous_const.prodMk continuous_id).continuousOn fun q hq ↦ ⟨hx₁, hq.1, hq.2⟩
  have hc2 : ContinuousOn (fun q : ℝ × ℝ ↦ θ x₂ q.1 q.2) (unitIcc ×ˢ unitIcc) :=
    hθ.comp (continuous_const.prodMk continuous_id).continuousOn fun q hq ↦ ⟨hx₂, hq.1, hq.2⟩
  exact norm_lpProd_le_of_ae_continuousOn (hc1.sub hc2) hdiff hM hbound

theorem continuousOn_ensembleIntegralOp (θ : ℝ → ℝ → ℝ → ℝ)
    (hθ : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ θ p.1 p.2.1 p.2.2)
      (unitIcc ×ˢ unitIcc ×ˢ unitIcc)) :
    ContinuousOn (ensembleIntegralOp θ hθ) unitIcc := by
  classical
  rw [Metric.continuousOn_iff]
  intro x₀ hx₀ ε hε
  have hunif := (isCompact_unitIcc.prod (isCompact_unitIcc.prod
    isCompact_unitIcc)).uniformContinuousOn_of_continuous hθ
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.1 hunif (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun x hx hdist ↦ ?_⟩
  have h1 : ensembleIntegralOp θ hθ x =
      hilbertSchmidtIntegralCLM (kernelSliceL2 θ hθ x hx) := by
    rw [ensembleIntegralOp, dite_eq_left hx]
  have h2 : ensembleIntegralOp θ hθ x₀ =
      hilbertSchmidtIntegralCLM (kernelSliceL2 θ hθ x₀ hx₀) := by
    rw [ensembleIntegralOp, dite_eq_left hx₀]
  rw [dist_eq_norm, h1, h2, ← map_sub]
  refine (norm_hilbertSchmidtIntegralCLM_apply_le _).trans_lt ?_
  refine (norm_kernelSliceL2_sub_le θ hθ hx hx₀ (half_pos hε).le fun y hy η hη ↦ ?_).trans_lt
    (half_lt_self hε)
  have hpdist : dist (x, y, η) (x₀, y, η) < δ := by
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self]
    simpa [max_eq_left dist_nonneg] using hdist
  exact (Real.dist_eq _ _ ▸ hδ_unif (x, y, η) ⟨hx, hy, hη⟩ (x₀, y, η) ⟨hx₀, hy, hη⟩ hpdist).le

theorem continuousOn_ensembleIntegralOpTranspose (θ : ℝ → ℝ → ℝ → ℝ)
    (hθ : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ θ p.1 p.2.1 p.2.2)
      (unitIcc ×ˢ unitIcc ×ˢ unitIcc)) :
    ContinuousOn (ensembleIntegralOpTranspose θ hθ) unitIcc := by
  classical
  rw [Metric.continuousOn_iff]
  intro x₀ hx₀ ε hε
  have hunif := (isCompact_unitIcc.prod (isCompact_unitIcc.prod
    isCompact_unitIcc)).uniformContinuousOn_of_continuous hθ
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.1 hunif (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun x hx hdist ↦ ?_⟩
  have h1 : ensembleIntegralOpTranspose θ hθ x =
      hilbertSchmidtIntegralCLM (adjointKernelL2 (kernelSliceL2 θ hθ x hx)) := by
    rw [ensembleIntegralOpTranspose, dite_eq_left hx]
  have h2 : ensembleIntegralOpTranspose θ hθ x₀ =
      hilbertSchmidtIntegralCLM (adjointKernelL2 (kernelSliceL2 θ hθ x₀ hx₀)) := by
    rw [ensembleIntegralOpTranspose, dite_eq_left hx₀]
  rw [dist_eq_norm, h1, h2, ← map_sub, ← map_sub]
  refine (norm_hilbertSchmidtIntegralCLM_apply_le _).trans_lt ?_
  rw [LinearIsometryEquiv.norm_map]
  refine (norm_kernelSliceL2_sub_le θ hθ hx hx₀ (half_pos hε).le fun y hy η hη ↦ ?_).trans_lt
    (half_lt_self hε)
  have hpdist : dist (x, y, η) (x₀, y, η) < δ := by
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self]
    simpa [max_eq_left dist_nonneg] using hdist
  exact (Real.dist_eq _ _ ▸ hδ_unif (x, y, η) ⟨hx, hy, hη⟩ (x₀, y, η) ⟨hx₀, hy, hη⟩ hpdist).le

private theorem eLpNorm_mul_unitIcc_le {f : ℝ → ℝ} (hf : ContinuousOn f unitIcc)
    {M : ℝ} (hM : ∀ y ∈ unitIcc, ‖f y‖ ≤ M) (a : EnsembleL2) :
    eLpNorm (fun y ↦ f y * a y) 2 unitIccMeasure ≤
      ENNReal.ofReal (max M 0) * eLpNorm a 2 unitIccMeasure := by
  calc eLpNorm (fun y ↦ f y * a y) 2 unitIccMeasure
      ≤ eLpNorm (max M 0 • (a : ℝ → ℝ)) 2 unitIccMeasure := by
        refine eLpNorm_mono_ae
          ((hf.aestronglyMeasurable measurableSet_Icc).mul (Lp.aestronglyMeasurable a)) ?_
        rw [ae_restrict_iff' measurableSet_Icc]
        refine Filter.Eventually.of_forall fun y hy ↦ ?_
        rw [Pi.smul_apply, Real.norm_eq_abs, abs_mul, smul_eq_mul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (le_max_right M 0)]
        exact mul_le_mul_of_nonneg_right ((hM y hy).trans (le_max_left M 0)) (abs_nonneg _)
    _ = ENNReal.ofReal (max M 0) * eLpNorm a 2 unitIccMeasure := by
        rw [eLpNorm_const_smul (max M 0) (a : ℝ → ℝ) 2 unitIccMeasure,
          Real.eNorm_eq_ofReal_abs, abs_of_nonneg (le_max_right M 0)]

private theorem memLp_mul_unitIcc {f : ℝ → ℝ} (hf : ContinuousOn f unitIcc) (a : EnsembleL2) :
    MemLp (fun y ↦ f y * a y) 2 unitIccMeasure := by
  obtain ⟨M, hM⟩ := isCompact_unitIcc.exists_bound_of_continuousOn hf
  have ha := Lp.memLp a
  have hle := eLpNorm_mul_unitIcc_le hf hM a
  exact lt_top_iff_ne_top.2
    (lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha)).ne

private noncomputable def multCLMOfContinuous {f : ℝ → ℝ} (hf : ContinuousOn f unitIcc) :
    EnsembleL2 →L[ℝ] EnsembleL2 :=
  let L : EnsembleL2 →ₗ[ℝ] EnsembleL2 :=
    { toFun := fun a ↦ (memLp_mul_unitIcc hf a).toLp (fun y ↦ f y * a y)
      map_add' := fun a b ↦ by
        ext1
        filter_upwards [(memLp_mul_unitIcc hf (a + b)).coeFn_toLp,
          (memLp_mul_unitIcc hf a).coeFn_toLp, (memLp_mul_unitIcc hf b).coeFn_toLp,
          Lp.coeFn_add (memLp_mul_unitIcc hf a).toLp (memLp_mul_unitIcc hf b).toLp,
          Lp.coeFn_add a b] with y h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, mul_add]
      map_smul' := fun c a ↦ by
        ext1
        filter_upwards [(memLp_mul_unitIcc hf (c • a)).coeFn_toLp,
          (memLp_mul_unitIcc hf a).coeFn_toLp,
          Lp.coeFn_smul c (memLp_mul_unitIcc hf a).toLp,
          Lp.coeFn_smul c a] with y h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]
        ring }
  L.mkContinuous
    (max (Classical.choose (isCompact_unitIcc.exists_bound_of_continuousOn hf)) 0)
    fun a ↦ by
      set M := Classical.choose (isCompact_unitIcc.exists_bound_of_continuousOn hf)
      have hM : ∀ y ∈ unitIcc, ‖f y‖ ≤ M :=
        Classical.choose_spec (isCompact_unitIcc.exists_bound_of_continuousOn hf)
      change ‖(memLp_mul_unitIcc hf a).toLp (fun y ↦ f y * a y)‖ ≤ max M 0 * ‖a‖
      have hle := eLpNorm_mul_unitIcc_le hf hM a
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (memLp_mul_unitIcc hf a).coeFn_toLp]
      have htop : eLpNorm (fun y ↦ f y * a y) 2 unitIccMeasure ≠ ⊤ :=
        (lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (lt_top_iff_ne_top.2 (Lp.eLpNorm_ne_top a)))).ne
      have htr := (ENNReal.toReal_le_toReal htop
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top a))).2 hle
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_max_right M 0)] at htr
      exact htr

private theorem coeFn_multCLMOfContinuous {f : ℝ → ℝ} (hf : ContinuousOn f unitIcc)
    (a : EnsembleL2) :
    (multCLMOfContinuous hf a : ℝ → ℝ) =ᵐ[unitIccMeasure] fun y ↦ f y * a y := by
  rw [multCLMOfContinuous, LinearMap.mkContinuous_apply]
  exact (memLp_mul_unitIcc hf a).coeFn_toLp

/-- The diagonal multiplication operator $(\boldsymbol{L}(x) a)(y) = \lambda(x, y) a(y)$ on
$E = L^2([0, 1]; \mathbb{R})$. -/
noncomputable def ensembleMultOp (lam : ℝ → ℝ → ℝ)
    (hlam : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc)) (x : ℝ) :
    EnsembleL2 →L[ℝ] EnsembleL2 := by
  classical
  exact if hx : x ∈ unitIcc then
    multCLMOfContinuous (hlam.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy ↦ ⟨hx, hy⟩)
  else 0

theorem coeFn_ensembleMultOp (lam : ℝ → ℝ → ℝ)
    (hlam : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    {x : ℝ} (hx : x ∈ unitIcc) (a : EnsembleL2) :
    (ensembleMultOp lam hlam x a : ℝ → ℝ) =ᵐ[unitIccMeasure] fun y ↦ lam x y * a y := by
  classical
  have hfx : ContinuousOn (fun y ↦ lam x y) unitIcc :=
    hlam.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hx, hy⟩
  rw [ensembleMultOp, dite_eq_left hx]
  exact coeFn_multCLMOfContinuous hfx a

/-- The inverse multiplication operator $(\boldsymbol{L}(x)^{-1} a)(y) = \lambda(x, y)^{-1} a(y)$
when $\lambda > 0$ on $[0, 1]^2$. -/
noncomputable def ensembleMultOpInv (lam : ℝ → ℝ → ℝ)
    (hlam : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hpos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2) (x : ℝ) :
    EnsembleL2 →L[ℝ] EnsembleL2 :=
  ensembleMultOp (fun x' y' ↦ (lam x' y')⁻¹)
    (hlam.inv₀ fun p hp ↦ (hpos p hp).ne') x

theorem ensembleMultOp_comp_inv (lam : ℝ → ℝ → ℝ)
    (hlam : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hpos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2) {x : ℝ} (hx : x ∈ unitIcc)
    (a : EnsembleL2) :
    ensembleMultOp lam hlam x (ensembleMultOpInv lam hlam hpos x a) = a := by
  ext1
  have hinv := hlam.inv₀ fun p hp ↦ (hpos p hp).ne'
  have hcoe2 : (ensembleMultOpInv lam hlam hpos x a : ℝ → ℝ) =ᵐ[unitIccMeasure]
      fun y ↦ (lam x y)⁻¹ * a y := by
    rw [ensembleMultOpInv]
    exact coeFn_ensembleMultOp (fun x' y' ↦ (lam x' y')⁻¹) hinv hx a
  filter_upwards [coeFn_ensembleMultOp lam hlam hx (ensembleMultOpInv lam hlam hpos x a),
    hcoe2, ae_restrict_mem measurableSet_Icc] with y h1 h2 hy
  rw [h1, h2]
  have hne : lam x y ≠ 0 := (hpos (x, y) ⟨hx, hy⟩).ne'
  field_simp [hne]

theorem ensembleMultOpInv_comp (lam : ℝ → ℝ → ℝ)
    (hlam : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hpos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2) {x : ℝ} (hx : x ∈ unitIcc)
    (a : EnsembleL2) :
    ensembleMultOpInv lam hlam hpos x (ensembleMultOp lam hlam x a) = a := by
  ext1
  have hinv := hlam.inv₀ fun p hp ↦ (hpos p hp).ne'
  have hcoe1 : (ensembleMultOpInv lam hlam hpos x (ensembleMultOp lam hlam x a) : ℝ → ℝ)
      =ᵐ[unitIccMeasure] fun y ↦ (lam x y)⁻¹ * (ensembleMultOp lam hlam x a) y := by
    rw [ensembleMultOpInv]
    exact coeFn_ensembleMultOp (fun x' y' ↦ (lam x' y')⁻¹) hinv hx (ensembleMultOp lam hlam x a)
  filter_upwards [hcoe1, coeFn_ensembleMultOp lam hlam hx a,
    ae_restrict_mem measurableSet_Icc] with y h1 h2 hy
  rw [h1, h2]
  have hne : lam x y ≠ 0 := (hpos (x, y) ⟨hx, hy⟩).ne'
  field_simp [hne]

theorem inner_ensembleMultOpInv_selfAdjoint (lam : ℝ → ℝ → ℝ)
    (hlam : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hpos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2) {x : ℝ} (hx : x ∈ unitIcc)
    (a b : EnsembleL2) :
    ⟪a, ensembleMultOpInv lam hlam hpos x b⟫_ℝ = ⟪ensembleMultOpInv lam hlam hpos x a, b⟫_ℝ := by
  have hinv := hlam.inv₀ fun p hp ↦ (hpos p hp).ne'
  have hcoeb : (ensembleMultOpInv lam hlam hpos x b : ℝ → ℝ) =ᵐ[unitIccMeasure]
      fun y ↦ (lam x y)⁻¹ * b y := by
    rw [ensembleMultOpInv]
    exact coeFn_ensembleMultOp (fun x' y' ↦ (lam x' y')⁻¹) hinv hx b
  have hcoea : (ensembleMultOpInv lam hlam hpos x a : ℝ → ℝ) =ᵐ[unitIccMeasure]
      fun y ↦ (lam x y)⁻¹ * a y := by
    rw [ensembleMultOpInv]
    exact coeFn_ensembleMultOp (fun x' y' ↦ (lam x' y')⁻¹) hinv hx a
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hcoeb, hcoea] with y hb ha
  simp only [hb, ha, RCLike.inner_apply, starRingEnd_apply, star_trivial]
  ring

theorem inner_ensembleMultOpInv_nonneg (lam : ℝ → ℝ → ℝ)
    (hlam : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hpos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2) {x : ℝ} (hx : x ∈ unitIcc)
    (a : EnsembleL2) :
    0 ≤ ⟪a, ensembleMultOpInv lam hlam hpos x a⟫_ℝ := by
  have hinv := hlam.inv₀ fun p hp ↦ (hpos p hp).ne'
  have hcoea : (ensembleMultOpInv lam hlam hpos x a : ℝ → ℝ) =ᵐ[unitIccMeasure]
      fun y ↦ (lam x y)⁻¹ * a y := by
    rw [ensembleMultOpInv]
    exact coeFn_ensembleMultOp (fun x' y' ↦ (lam x' y')⁻¹) hinv hx a
  rw [L2.inner_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hcoea, ae_restrict_mem measurableSet_Icc] with y ha hy
  simp only [Pi.zero_apply, ha, RCLike.inner_apply, starRingEnd_apply, star_trivial]
  have hprod : (lam x y)⁻¹ * a y * a y = (lam x y)⁻¹ * (a y) ^ 2 := by ring
  rw [hprod]
  exact mul_nonneg (inv_nonneg.2 (hpos (x, y) ⟨hx, hy⟩).le) (sq_nonneg _)

theorem coeFn_ensembleMultOpInv (lam : ℝ → ℝ → ℝ)
    (hlam : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hpos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2) {x : ℝ} (hx : x ∈ unitIcc)
    (a : EnsembleL2) :
    (ensembleMultOpInv lam hlam hpos x a : ℝ → ℝ) =ᵐ[unitIccMeasure]
      fun y ↦ (lam x y)⁻¹ * a y :=
  coeFn_ensembleMultOp (fun x' y' ↦ (lam x' y')⁻¹)
    (hlam.inv₀ fun p hp ↦ (hpos p hp).ne') hx a

theorem inner_ensembleMultOp_selfAdjoint (lam : ℝ → ℝ → ℝ)
    (hlam : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    {x : ℝ} (hx : x ∈ unitIcc) (a b : EnsembleL2) :
    ⟪a, ensembleMultOp lam hlam x b⟫_ℝ = ⟪ensembleMultOp lam hlam x a, b⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ensembleMultOp lam hlam hx b, coeFn_ensembleMultOp lam hlam hx a]
    with y hb ha
  simp only [hb, ha, RCLike.inner_apply, starRingEnd_apply, star_trivial]
  ring

theorem inner_ensembleMultOpInv_ge_of_le (lam : ℝ → ℝ → ℝ)
    (hlam : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hpos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2) {M : ℝ} (hM : 0 < M)
    (hle : ∀ p ∈ unitIcc ×ˢ unitIcc, lam p.1 p.2 ≤ M) {x : ℝ} (hx : x ∈ unitIcc)
    (a : EnsembleL2) :
    M⁻¹ * ‖a‖ ^ 2 ≤ ⟪a, ensembleMultOpInv lam hlam hpos x a⟫_ℝ := by
  have hint : Integrable (fun y ↦ ⟪a y, a y⟫_ℝ) unitIccMeasure := L2.integrable_inner a a
  have hint_inv : Integrable (fun y ↦ ⟪a y, ensembleMultOpInv lam hlam hpos x a y⟫_ℝ)
      unitIccMeasure := L2.integrable_inner _ _
  have hsq : ‖a‖ ^ 2 = ∫ y, ⟪a y, a y⟫_ℝ ∂unitIccMeasure := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  rw [hsq, ← MeasureTheory.integral_const_mul, L2.inner_def]
  refine MeasureTheory.integral_mono_ae (hint.const_mul M⁻¹) hint_inv ?_
  have hcoea := coeFn_ensembleMultOpInv lam hlam hpos hx a
  have hae : (fun y ↦ M⁻¹ * ⟪a y, a y⟫_ℝ) ≤ᵐ[unitIccMeasure]
      fun y ↦ ⟪a y, ensembleMultOpInv lam hlam hpos x a y⟫_ℝ := by
    filter_upwards [hcoea, ae_restrict_mem measurableSet_Icc] with y ha hy
    simp only [ha, RCLike.inner_apply, starRingEnd_apply, star_trivial]
    have hinv_le : M⁻¹ ≤ (lam x y)⁻¹ := by
      rw [inv_le_inv₀ hM (hpos (x, y) ⟨hx, hy⟩)]
      exact hle (x, y) ⟨hx, hy⟩
    have hsq_nn : 0 ≤ a y * a y := mul_self_nonneg (a y)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hinv_le hsq_nn
  exact hae

theorem norm_ensembleMultOpInv_le (lam : ℝ → ℝ → ℝ)
    (hlam : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hpos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2) {m : ℝ} (hm : 0 < m)
    (hge : ∀ p ∈ unitIcc ×ˢ unitIcc, m ≤ lam p.1 p.2) {x : ℝ} (hx : x ∈ unitIcc) :
    ‖ensembleMultOpInv lam hlam hpos x‖ ≤ m⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hm.le) fun a ↦ ?_
  have hnorm_le : ‖ensembleMultOpInv lam hlam hpos x a‖ ^ 2 ≤ (m⁻¹ * ‖a‖) ^ 2 := by
    have hcoea := coeFn_ensembleMultOpInv lam hlam hpos hx a
    have h1 : ∫ y, ⟪ensembleMultOpInv lam hlam hpos x a y,
          ensembleMultOpInv lam hlam hpos x a y⟫_ℝ ∂unitIccMeasure ≤
        ∫ y, (m⁻¹) ^ 2 * ⟪a y, a y⟫_ℝ ∂unitIccMeasure := by
      refine MeasureTheory.integral_mono_ae
        (L2.integrable_inner _ _) ((L2.integrable_inner a a).const_mul _) ?_
      filter_upwards [hcoea, ae_restrict_mem measurableSet_Icc] with y ha hy
      simp only [ha, RCLike.inner_apply, starRingEnd_apply, star_trivial]
      have hinv_le : (lam x y)⁻¹ ≤ m⁻¹ := by
        rw [inv_le_inv₀ (hpos (x, y) ⟨hx, hy⟩) hm]
        exact hge (x, y) ⟨hx, hy⟩
      have hsq_le : ((lam x y)⁻¹) ^ 2 ≤ (m⁻¹) ^ 2 := by
        nlinarith [inv_nonneg.2 (hpos (x, y) ⟨hx, hy⟩).le]
      have hlhs : (lam x y)⁻¹ * a y * ((lam x y)⁻¹ * a y) = ((lam x y)⁻¹) ^ 2 * (a y * a y) := by
        ring
      rw [hlhs]
      exact mul_le_mul_of_nonneg_right hsq_le (mul_self_nonneg (a y))
    rw [MeasureTheory.integral_const_mul, ← L2.inner_def, ← L2.inner_def,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
    rwa [mul_pow]
  nlinarith [norm_nonneg (ensembleMultOpInv lam hlam hpos x a),
    mul_nonneg (inv_nonneg.2 hm.le) (norm_nonneg a)]

theorem norm_ensembleMultOp_le (lam : ℝ → ℝ → ℝ)
    (hlam : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc)) {M : ℝ}
    (hM : 0 ≤ M) (hbound : ∀ p ∈ unitIcc ×ˢ unitIcc, |lam p.1 p.2| ≤ M) (x : ℝ) :
    ‖ensembleMultOp lam hlam x‖ ≤ M := by
  classical
  by_cases hx : x ∈ unitIcc
  · refine ContinuousLinearMap.opNorm_le_bound _ hM fun a ↦ ?_
    have hfx : ContinuousOn (fun y ↦ lam x y) unitIcc :=
      hlam.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hx, hy⟩
    have hle := eLpNorm_mul_unitIcc_le hfx
      (fun y hy ↦ (Real.norm_eq_abs _).symm ▸ hbound (x, y) ⟨hx, hy⟩) a
    rw [max_eq_left hM] at hle
    have hcoea := coeFn_ensembleMultOp lam hlam hx a
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hcoea]
    have htop : eLpNorm (fun y ↦ lam x y * a y) 2 unitIccMeasure ≠ ⊤ :=
      (lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_top_iff_ne_top.2 (Lp.eLpNorm_ne_top a)))).ne
    have htr := (ENNReal.toReal_le_toReal htop
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top a))).2 hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] at htr
  · simp [ensembleMultOp, hx, hM]

private theorem norm_multCLMOfContinuous_sub_le {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ unitIcc) (hf₂ : ContinuousOn f₂ unitIcc) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ y ∈ unitIcc, |f₁ y - f₂ y| ≤ M) :
    ‖multCLMOfContinuous hf₁ - multCLMOfContinuous hf₂‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun a ↦ ?_
  have hcoea : ((multCLMOfContinuous hf₁ - multCLMOfContinuous hf₂) a : ℝ → ℝ) =ᵐ[unitIccMeasure]
      fun y ↦ (f₁ y - f₂ y) * a y := by
    filter_upwards [coeFn_multCLMOfContinuous hf₁ a, coeFn_multCLMOfContinuous hf₂ a,
      Lp.coeFn_sub (multCLMOfContinuous hf₁ a) (multCLMOfContinuous hf₂ a)] with y h1 h2 hsub
    change (multCLMOfContinuous hf₁ a - multCLMOfContinuous hf₂ a) y = (f₁ y - f₂ y) * a y
    rw [hsub, Pi.sub_apply, h1, h2]
    ring
  have hle := eLpNorm_mul_unitIcc_le (hf₁.sub hf₂)
    (fun y hy ↦ (Real.norm_eq_abs _).symm ▸ hbound y hy) a
  rw [max_eq_left hM] at hle
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hcoea]
  have htop : eLpNorm (fun y ↦ (f₁ y - f₂ y) * a y) 2 unitIccMeasure ≠ ⊤ :=
    (lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_top_iff_ne_top.2 (Lp.eLpNorm_ne_top a)))).ne
  have htr := (ENNReal.toReal_le_toReal htop
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top a))).2 hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] at htr

theorem continuousOn_ensembleMultOp (lam : ℝ → ℝ → ℝ)
    (hlam : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc)) :
    ContinuousOn (ensembleMultOp lam hlam) unitIcc := by
  classical
  rw [Metric.continuousOn_iff]
  intro x₀ hx₀ ε hε
  have hunif := (isCompact_unitIcc.prod isCompact_unitIcc).uniformContinuousOn_of_continuous hlam
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.1 hunif (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun x hx hdist ↦ ?_⟩
  rw [dist_eq_norm]
  have hfx : ContinuousOn (fun y ↦ lam x y) unitIcc :=
    hlam.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hx, hy⟩
  have hfx₀ : ContinuousOn (fun y ↦ lam x₀ y) unitIcc :=
    hlam.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hx₀, hy⟩
  have h1 : ensembleMultOp lam hlam x = multCLMOfContinuous hfx := by
    rw [ensembleMultOp, dite_eq_left hx]
  have h2 : ensembleMultOp lam hlam x₀ = multCLMOfContinuous hfx₀ := by
    rw [ensembleMultOp, dite_eq_left hx₀]
  rw [h1, h2]
  refine (norm_multCLMOfContinuous_sub_le hfx hfx₀ (half_pos hε).le fun y hy ↦ ?_).trans_lt
    (half_lt_self hε)
  have hpdist : dist (x, y) (x₀, y) < δ := by
    rw [Prod.dist_eq, dist_self]
    simpa [max_eq_left dist_nonneg] using hdist
  exact (Real.dist_eq _ _ ▸ hδ_unif (x, y) ⟨hx, hy⟩ (x₀, y) ⟨hx₀, hy⟩ hpdist).le

theorem continuousOn_ensembleMultOpInv (lam : ℝ → ℝ → ℝ)
    (hlam : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hpos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2) :
    ContinuousOn (ensembleMultOpInv lam hlam hpos) unitIcc :=
  continuousOn_ensembleMultOp (fun x' y' ↦ (lam x' y')⁻¹)
    (hlam.inv₀ fun p hp ↦ (hpos p hp).ne')

theorem exists_ensembleMultOp_extension_hasDerivAt
    (lam lam_x : ℝ → ℝ → ℝ) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hU_sub : unitIcc ×ˢ unitIcc ⊆ U)
    (hlam : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) U)
    (hlam_x : ContinuousOn (fun p : ℝ × ℝ ↦ lam_x p.1 p.2) U)
    (hderiv : ∀ p ∈ U, HasDerivAt (fun s ↦ lam s p.2) (lam_x p.1 p.2) p.1) :
    ∃ L_ext : ℝ → EnsembleL2 →L[ℝ] EnsembleL2,
      (∀ x ∈ unitIcc,
        L_ext x = ensembleMultOp lam (hlam.mono hU_sub) x) ∧
      (∀ x ∈ unitIcc,
        HasDerivAt L_ext (ensembleMultOp lam_x (hlam_x.mono hU_sub) x) x) := by
  classical
  obtain ⟨V₁, V₂, hV₁, _, hsub₁, hsub₂, hV_sub⟩ :=
    generalized_tube_lemma isCompact_unitIcc isCompact_unitIcc hU hU_sub
  obtain ⟨ε, hε, hthick⟩ := isCompact_unitIcc.exists_cthickening_subset_open hV₁ hsub₁
  set δ : ℝ := ε / 2
  have hδeq : δ = ε / 2 := rfl
  have hδ : 0 < δ := half_pos hε
  have hIoo_sub : ∀ x ∈ Ioo (-δ) (1 + δ), ∀ y ∈ unitIcc, (x, y) ∈ U := by
    intro x hx y hy
    refine hV_sub ⟨hthick ?_, hsub₂ hy⟩
    refine Metric.mem_cthickening_of_dist_le x (max 0 (min 1 x)) ε unitIcc
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩ ?_
    rw [Real.dist_eq, abs_le]
    rcases le_total x 0 with hx0 | hx0
    · have hproj : max 0 (min 1 x) = 0 := by
        rw [min_eq_right (hx0.trans zero_le_one), max_eq_left hx0]
      rw [hproj, sub_zero]
      exact ⟨by linarith [hx.1, hδeq], by linarith⟩
    · rcases le_total x 1 with hx1 | hx1
      · have hproj : max 0 (min 1 x) = x := by
          rw [min_eq_right hx1, max_eq_right hx0]
        rw [hproj, sub_self]
        exact ⟨by linarith, by positivity⟩
      · have hproj : max 0 (min 1 x) = 1 := by
          rw [min_eq_left hx1, max_eq_right zero_le_one]
        rw [hproj]
        exact ⟨by linarith, by linarith [hx.2, hδeq]⟩
  let L_ext : ℝ → EnsembleL2 →L[ℝ] EnsembleL2 := fun x ↦
    if hx : x ∈ Ioo (-δ) (1 + δ) then
      multCLMOfContinuous
        (hlam.comp (continuous_const.prodMk continuous_id).continuousOn (hIoo_sub x hx))
    else 0
  refine ⟨L_ext, fun x hx ↦ ?_, fun x₀ hx₀ ↦ ?_⟩
  · have hx_ioo : x ∈ Ioo (-δ) (1 + δ) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    dsimp only [L_ext]
    rw [dite_eq_left hx_ioo, ensembleMultOp, dite_eq_left hx]
  · rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have hx₀_ioo : x₀ ∈ Ioo (-δ) (1 + δ) := ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
    set r : ℝ := min (x₀ + δ) (1 + δ - x₀) / 2
    have hr : 0 < r := half_pos (lt_min (by linarith [hx₀.1]) (by linarith [hx₀.2]))
    have hball_sub : ∀ h, |h| ≤ r → x₀ + h ∈ Icc (x₀ - r) (x₀ + r) := fun h hh ↦
      ⟨by linarith [neg_abs_le h], by linarith [le_abs_self h]⟩
    have hIcc_ioo : Icc (x₀ - r) (x₀ + r) ⊆ Ioo (-δ) (1 + δ) := by
      intro x hx
      have hr1 : r ≤ (x₀ + δ) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      have hr2 : r ≤ (1 + δ - x₀) / 2 :=
        div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      exact ⟨by linarith [hx.1, hx₀.1], by linarith [hx.2, hx₀.2]⟩
    have hK_sub : Icc (x₀ - r) (x₀ + r) ×ˢ unitIcc ⊆ U :=
      fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ hIoo_sub x (hIcc_ioo hx) y hy
    have hunif := (isCompact_Icc.prod isCompact_unitIcc).uniformContinuousOn_of_continuous
      (hlam_x.mono hK_sub)
    obtain ⟨η, hη, hη_unif⟩ := Metric.uniformContinuousOn_iff.1 hunif c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hr hη)] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    have hhr : |h| ≤ r := (hh.trans_le (min_le_left _ _)).le
    have hhη : |h| < η := hh.trans_le (min_le_right _ _)
    have hx₀h_ioo : x₀ + h ∈ Ioo (-δ) (1 + δ) := hIcc_ioo (hball_sub h hhr)
    have hbound_y : ∀ y ∈ unitIcc, |lam (x₀ + h) y - lam x₀ y - h * lam_x x₀ y| ≤ c * |h| := by
      intro y hy
      let g : ℝ → ℝ := fun s ↦ lam s y - s * lam_x x₀ y
      have hg_deriv : ∀ s ∈ Set.uIcc x₀ (x₀ + h),
          ‖lam_x s y - lam_x x₀ y‖ ≤ c := fun s hs ↦ by
        have hs_icc : s ∈ Icc (x₀ - r) (x₀ + r) := by
          rcases mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨by linarith, h2.trans (hball_sub h hhr).2⟩
          · exact ⟨(hball_sub h hhr).1.trans h1, by linarith⟩
        have hs_dist : dist (s, y) (x₀, y) < η := by
          rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
          rcases mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg (sub_nonneg.2 h1)]
            exact (by linarith [le_abs_self h] : s - x₀ ≤ |h|).trans_lt hhη
          · rw [abs_of_nonpos (sub_nonpos.2 h2)]
            exact (by linarith [neg_abs_le h] : -(s - x₀) ≤ |h|).trans_lt hhη
        exact (Real.dist_eq _ _ ▸
          hη_unif (s, y) ⟨hs_icc, hy⟩ (x₀, y) ⟨⟨by linarith [hr], by linarith [hr]⟩, hy⟩
            hs_dist).le
      have hg_hasDeriv : ∀ s ∈ Set.uIcc x₀ (x₀ + h),
          HasDerivWithinAt g (lam_x s y - lam_x x₀ y) (Set.uIcc x₀ (x₀ + h)) s := by
        intro s hs
        have hs_mem : (s, y) ∈ U := hK_sub ⟨by
          rcases mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨by linarith, h2.trans (hball_sub h hhr).2⟩
          · exact ⟨(hball_sub h hhr).1.trans h1, by linarith⟩, hy⟩
        have hd1 : HasDerivAt (fun t ↦ lam t y) (lam_x s y) s := by
          simpa using hderiv (s, y) hs_mem
        have hd2 : HasDerivAt (fun t ↦ t * lam_x x₀ y) (lam_x x₀ y) s := by
          simpa using (hasDerivAt_id s).mul_const (lam_x x₀ y)
        exact (hd1.sub hd2).hasDerivWithinAt
      have hmvt : ‖g (x₀ + h) - g x₀‖ ≤ c * ‖(x₀ + h) - x₀‖ :=
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_hasDeriv hg_deriv
          (convex_uIcc x₀ (x₀ + h)) left_mem_uIcc right_mem_uIcc
      have hgeq : g (x₀ + h) - g x₀ = lam (x₀ + h) y - lam x₀ y - h * lam_x x₀ y := by
        dsimp only [g]; ring
      simpa [hgeq, Real.norm_eq_abs] using hmvt
    have hfxh : ContinuousOn (fun y ↦ lam (x₀ + h) y) unitIcc :=
      hlam.comp (continuous_const.prodMk continuous_id).continuousOn (hIoo_sub (x₀ + h) hx₀h_ioo)
    have hfx₀ : ContinuousOn (fun y ↦ lam x₀ y) unitIcc :=
      hlam.comp (continuous_const.prodMk continuous_id).continuousOn (hIoo_sub x₀ hx₀_ioo)
    have hfx' : ContinuousOn (fun y ↦ lam_x x₀ y) unitIcc :=
      (hlam_x.mono hU_sub).comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy ↦ ⟨hx₀, hy⟩
    have hnorm : ‖L_ext (x₀ + h) - L_ext x₀ - h • ensembleMultOp lam_x (hlam_x.mono hU_sub) x₀‖ ≤
        c * |h| := by
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc.le (abs_nonneg h)) fun a ↦ ?_
      have hcoea : ((L_ext (x₀ + h) - L_ext x₀ -
            h • ensembleMultOp lam_x (hlam_x.mono hU_sub) x₀) a : ℝ → ℝ) =ᵐ[unitIccMeasure]
          fun y ↦ (lam (x₀ + h) y - lam x₀ y - h * lam_x x₀ y) * a y := by
        have h1 : (L_ext (x₀ + h) a : ℝ → ℝ) =ᵐ[unitIccMeasure] fun y ↦ lam (x₀ + h) y * a y := by
          dsimp only [L_ext]; rw [dite_eq_left hx₀h_ioo]
          exact coeFn_multCLMOfContinuous hfxh a
        have h2 : (L_ext x₀ a : ℝ → ℝ) =ᵐ[unitIccMeasure] fun y ↦ lam x₀ y * a y := by
          dsimp only [L_ext]; rw [dite_eq_left hx₀_ioo]
          exact coeFn_multCLMOfContinuous hfx₀ a
        have h3 := coeFn_ensembleMultOp lam_x (hlam_x.mono hU_sub) hx₀ a
        filter_upwards [h1, h2, h3,
          Lp.coeFn_sub (L_ext (x₀ + h) a - L_ext x₀ a)
            (h • ensembleMultOp lam_x (hlam_x.mono hU_sub) x₀ a),
          Lp.coeFn_sub (L_ext (x₀ + h) a) (L_ext x₀ a),
          Lp.coeFn_smul h (ensembleMultOp lam_x (hlam_x.mono hU_sub) x₀ a)]
          with y hy1 hy2 hy3 hs1 hs2 hs3
        change (L_ext (x₀ + h) a - L_ext x₀ a -
            h • ensembleMultOp lam_x (hlam_x.mono hU_sub) x₀ a) y =
          (lam (x₀ + h) y - lam x₀ y - h * lam_x x₀ y) * a y
        rw [hs1, Pi.sub_apply, hs2, Pi.sub_apply, hs3, Pi.smul_apply, smul_eq_mul, hy1, hy2, hy3]
        ring
      have hcont_diff : ContinuousOn (fun y ↦ lam (x₀ + h) y - lam x₀ y - h * lam_x x₀ y)
          unitIcc := (hfxh.sub hfx₀).sub (continuousOn_const.mul hfx')
      have hle := eLpNorm_mul_unitIcc_le hcont_diff
        (fun y hy ↦ (Real.norm_eq_abs _).symm ▸ hbound_y y hy) a
      rw [max_eq_left (mul_nonneg hc.le (abs_nonneg h))] at hle
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hcoea]
      have htop : eLpNorm (fun y ↦ (lam (x₀ + h) y - lam x₀ y - h * lam_x x₀ y) * a y) 2
            unitIccMeasure ≠ ⊤ :=
        (lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (lt_top_iff_ne_top.2 (Lp.eLpNorm_ne_top a)))).ne
      have htr := (ENNReal.toReal_le_toReal htop
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top a))).2 hle
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hc.le (abs_nonneg h))] at htr
    simpa [Real.norm_eq_abs] using hnorm

/-! ### 3. Augmented Hilbert Space $E^* = E \times \mathbb{R}$ and Joint $L^2_{x,y}$ Norm -/

/-- The augmented Hilbert space $E^* = E \times \mathbb{R}$ with canonical Euclidean-Hilbert
product inner product $\langle (u_1, v_1), (u_2, v_2) \rangle_* = \langle u_1, u_2 \rangle_E +
v_1 v_2$ and norm $\|(u, v)\|_* = \sqrt{\|u\|_E^2 + v^2}$. -/
abbrev AugmentedState (E : Type*) : Type _ := WithLp 2 (E × ℝ)

/-- Construct an element of the augmented Hilbert space $E^* = E \times \mathbb{R}$. -/
def mkAugmented {E : Type*} (u : E) (v : ℝ) : AugmentedState E := WithLp.toLp 2 (u, v)

theorem mkAugmented_def {E : Type*} (u : E) (v : ℝ) :
    mkAugmented u v = WithLp.toLp 2 (u, v) := by
  rw [mkAugmented]

@[simp]
theorem mkAugmented_add {E : Type*} [AddCommGroup E] (u₁ u₂ : E) (v₁ v₂ : ℝ) :
    mkAugmented u₁ v₁ + mkAugmented u₂ v₂ = mkAugmented (u₁ + u₂) (v₁ + v₂) := by
  rw [mkAugmented, mkAugmented, mkAugmented, ← WithLp.toLp_add, Prod.mk_add_mk]

theorem ofLp_mkAugmented {E : Type*} (u : E) (v : ℝ) : (mkAugmented u v).ofLp = (u, v) := by
  rw [mkAugmented, WithLp.ofLp_toLp]

theorem norm_mkAugmented_sq {E : Type*} [NormedAddCommGroup E] (u : E) (v : ℝ) :
    ‖mkAugmented u v‖ ^ 2 = ‖u‖ ^ 2 + v ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp [mkAugmented, Real.norm_eq_abs, sq_abs]

theorem inner_mkAugmented {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u₁ u₂ : E) (v₁ v₂ : ℝ) :
    ⟪mkAugmented u₁ v₁, mkAugmented u₂ v₂⟫_ℝ = ⟪u₁, u₂⟫_ℝ + v₁ * v₂ := by
  rw [WithLp.prod_inner_apply]
  simp [mkAugmented, mul_comm]

/-- The joint spatial-ensemble $L^2_{x,y}$ norm
$\|(u, v)\|_{x,y} = \sqrt{\int_0^1 (\|u(x)\|_E^2 + v(x)^2)\,dx}$. -/
noncomputable def jointSpatialNorm {E : Type*} [NormedAddCommGroup E]
    (u : ℝ → E) (v : ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ x in (0 : ℝ)..1, (‖u x‖ ^ 2 + (v x) ^ 2))

theorem jointSpatialNorm_def {E : Type*} [NormedAddCommGroup E]
    (u : ℝ → E) (v : ℝ → ℝ) :
    jointSpatialNorm u v = Real.sqrt (∫ x in (0 : ℝ)..1, (‖u x‖ ^ 2 + (v x) ^ 2)) := by
  rw [jointSpatialNorm]

theorem jointSpatialNorm_nonneg {E : Type*} [NormedAddCommGroup E]
    (u : ℝ → E) (v : ℝ → ℝ) : 0 ≤ jointSpatialNorm u v :=
  Real.sqrt_nonneg _

theorem jointSpatialNorm_sq {E : Type*} [NormedAddCommGroup E]
    {u : ℝ → E} {v : ℝ → ℝ} :
    jointSpatialNorm u v ^ 2 = ∫ x in (0 : ℝ)..1, (‖u x‖ ^ 2 + (v x) ^ 2) := by
  refine Real.sq_sqrt ?_
  exact intervalIntegral.integral_nonneg zero_le_one fun x _ ↦
    add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem jointSpatialNorm_eq_augmented {E : Type*} [NormedAddCommGroup E]
    (u : ℝ → E) (v : ℝ → ℝ) :
    jointSpatialNorm u v = Real.sqrt (∫ x in (0 : ℝ)..1, ‖mkAugmented (u x) (v x)‖ ^ 2) := by
  simp only [jointSpatialNorm, norm_mkAugmented_sq]

/-! ### 4. Original Plant, Backstepping Transform, Target Cascade, and Kernel PDEs -/

section Equations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Classical $C^1$ solution predicate for the coupled hyperbolic PDE ensemble (eqs. (6)–(9)):
$u_t(t, x) + \boldsymbol{L}(x) u_x(t, x) = \boldsymbol{\Theta}(x) u(t, x) + W(x) v(t, x)$,
$v_t(t, x) - \mu(x) v_x(t, x) = \langle \Xi(x), u(t, x) \rangle_E$, with boundary conditions
$u(t, 0) = v(t, 0) \cdot q$ and $v(t, 1) = U(t)$ for $t \ge 0$ and $x \in [0, 1]$. -/
def IsOriginalEnsembleSystem
    (L_op Theta : ℝ → E →L[ℝ] E) (W Xi : ℝ → E) (mu : ℝ → ℝ) (q : E) (U : ℝ → ℝ)
    (u : ℝ → ℝ → E) (v : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, ∀ x ∈ unitIcc,
    ∃ ut ux vt vx,
      HasDerivAt (fun τ ↦ u τ x) ut t ∧
      HasDerivAt (fun ξ ↦ u t ξ) ux x ∧
      HasDerivAt (fun τ ↦ v τ x) vt t ∧
      HasDerivAt (fun ξ ↦ v t ξ) vx x ∧
      ut + L_op x ux = Theta x (u t x) + v t x • W x ∧
      vt - mu x * vx = ⟪Xi x, u t x⟫_ℝ) ∧
  (∀ t ≥ 0, u t 0 = v t 0 • q ∧ v t 1 = U t)

theorem isOriginalEnsembleSystem_iff
    (L_op Theta : ℝ → E →L[ℝ] E) (W Xi : ℝ → E) (mu : ℝ → ℝ) (q : E) (U : ℝ → ℝ)
    (u : ℝ → ℝ → E) (v : ℝ → ℝ → ℝ) :
    IsOriginalEnsembleSystem L_op Theta W Xi mu q U u v ↔
      (∀ t ≥ 0, ∀ x ∈ unitIcc,
        ∃ ut ux vt vx,
          HasDerivAt (fun τ ↦ u τ x) ut t ∧
          HasDerivAt (fun ξ ↦ u t ξ) ux x ∧
          HasDerivAt (fun τ ↦ v τ x) vt t ∧
          HasDerivAt (fun ξ ↦ v t ξ) vx x ∧
          ut + L_op x ux = Theta x (u t x) + v t x • W x ∧
          vt - mu x * vx = ⟪Xi x, u t x⟫_ℝ) ∧
      (∀ t ≥ 0, u t 0 = v t 0 • q ∧ v t 1 = U t) := by
  rw [IsOriginalEnsembleSystem]

/-- The backstepping transformation for the counter-convecting state (eqs. (20), (22)):
$\beta(t, x) = v(t, x) - \int_0^x (\langle k(x, \xi), u(t, \xi) \rangle_E +
\tilde{k}(x, \xi) v(t, \xi))\,d\xi$. -/
noncomputable def backsteppingBeta (k : ℝ → ℝ → E) (kTilde : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → E) (v : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  v t x - ∫ ξ in (0 : ℝ)..x, (⟪k x ξ, u t ξ⟫_ℝ + kTilde x ξ * v t ξ)

theorem backsteppingBeta_def (k : ℝ → ℝ → E) (kTilde : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → E) (v : ℝ → ℝ → ℝ) :
    backsteppingBeta k kTilde u v = fun t x ↦
      v t x - ∫ ξ in (0 : ℝ)..x, (⟪k x ξ, u t ξ⟫_ℝ + kTilde x ξ * v t ξ) := by
  ext t x; rw [backsteppingBeta]

theorem backsteppingBeta_apply (k : ℝ → ℝ → E) (kTilde : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → E) (v : ℝ → ℝ → ℝ) (t x : ℝ) :
    backsteppingBeta k kTilde u v t x =
      v t x - ∫ ξ in (0 : ℝ)..x, (⟪k x ξ, u t ξ⟫_ℝ + kTilde x ξ * v t ξ) := by
  rw [backsteppingBeta]

@[simp]
theorem backsteppingBeta_zero (k : ℝ → ℝ → E) (kTilde : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → E) (v : ℝ → ℝ → ℝ) (t : ℝ) :
    backsteppingBeta k kTilde u v t 0 = v t 0 := by
  simp [backsteppingBeta]

theorem backsteppingBeta_eq_augmented (k : ℝ → ℝ → E) (kTilde : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → E) (v : ℝ → ℝ → ℝ) (t x : ℝ) :
    backsteppingBeta k kTilde u v t x =
      v t x - ∫ ξ in (0 : ℝ)..x,
        ⟪mkAugmented (k x ξ) (kTilde x ξ), mkAugmented (u t ξ) (v t ξ)⟫_ℝ := by
  simp only [backsteppingBeta, inner_mkAugmented]

/-- The backstepping scalar boundary feedback control law (eq. (33)):
$U(t) = \int_0^1 \langle k^*(1, \xi), w(t, \xi) \rangle_*\,d\xi$. -/
noncomputable def backsteppingFeedback (k : ℝ → ℝ → E) (kTilde : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → E) (v : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..1, (⟪k 1 ξ, u t ξ⟫_ℝ + kTilde 1 ξ * v t ξ)

theorem backsteppingFeedback_def (k : ℝ → ℝ → E) (kTilde : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → E) (v : ℝ → ℝ → ℝ) :
    backsteppingFeedback k kTilde u v = fun t ↦
      ∫ ξ in (0 : ℝ)..1, (⟪k 1 ξ, u t ξ⟫_ℝ + kTilde 1 ξ * v t ξ) := by
  ext t; rw [backsteppingFeedback]

@[simp]
theorem backsteppingFeedback_apply (k : ℝ → ℝ → E) (kTilde : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → E) (v : ℝ → ℝ → ℝ) (t : ℝ) :
    backsteppingFeedback k kTilde u v t =
      ∫ ξ in (0 : ℝ)..1, (⟪k 1 ξ, u t ξ⟫_ℝ + kTilde 1 ξ * v t ξ) := by
  rw [backsteppingFeedback]

theorem backsteppingBeta_one_eq_zero_of_feedback {k : ℝ → ℝ → E} {kTilde : ℝ → ℝ → ℝ}
    {u : ℝ → ℝ → E} {v : ℝ → ℝ → ℝ} {t : ℝ}
    (hv1 : v t 1 = backsteppingFeedback k kTilde u v t) :
    backsteppingBeta k kTilde u v t 1 = 0 := by
  simp [backsteppingBeta, backsteppingFeedback, hv1]

/-- Classical $C^1$ solution predicate for the target cascade PDE system (eqs. (14)–(17)):
$\alpha_t(t, x) + \boldsymbol{L}(x) \alpha_x(t, x) = \boldsymbol{\Theta}(x) \alpha(t, x) +
W(x)\beta(t, x) + \int_0^x \kappa(x, \xi)\beta(t, \xi)\,d\xi +
\int_0^x \boldsymbol{C}(x, \xi)\alpha(t, \xi)\,d\xi$,
$\beta_t(t, x) - \mu(x)\beta_x(t, x) = 0$, with $\alpha(t, 0) = \beta(t, 0) \cdot q$ and
$\beta(t, 1) = 0$. -/
def IsTargetCascadeSystem
    (L_op Theta : ℝ → E →L[ℝ] E) (W : ℝ → E) (mu : ℝ → ℝ) (q : E)
    (kappa : ℝ → ℝ → E) (C_op : ℝ → ℝ → E →L[ℝ] E)
    (alpha : ℝ → ℝ → E) (beta : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, ∀ x ∈ unitIcc,
    ∃ at_ ax bt bx,
      HasDerivAt (fun τ ↦ alpha τ x) at_ t ∧
      HasDerivAt (fun ξ ↦ alpha t ξ) ax x ∧
      HasDerivAt (fun τ ↦ beta τ x) bt t ∧
      HasDerivAt (fun ξ ↦ beta t ξ) bx x ∧
      at_ + L_op x ax = Theta x (alpha t x) + beta t x • W x +
        (∫ ξ in (0 : ℝ)..x, beta t ξ • kappa x ξ) +
        (∫ ξ in (0 : ℝ)..x, C_op x ξ (alpha t ξ)) ∧
      bt - mu x * bx = 0) ∧
  (∀ t ≥ 0, alpha t 0 = beta t 0 • q ∧ beta t 1 = 0)

theorem isTargetCascadeSystem_iff
    (L_op Theta : ℝ → E →L[ℝ] E) (W : ℝ → E) (mu : ℝ → ℝ) (q : E)
    (kappa : ℝ → ℝ → E) (C_op : ℝ → ℝ → E →L[ℝ] E)
    (alpha : ℝ → ℝ → E) (beta : ℝ → ℝ → ℝ) :
    IsTargetCascadeSystem L_op Theta W mu q kappa C_op alpha beta ↔
      (∀ t ≥ 0, ∀ x ∈ unitIcc,
        ∃ at_ ax bt bx,
          HasDerivAt (fun τ ↦ alpha τ x) at_ t ∧
          HasDerivAt (fun ξ ↦ alpha t ξ) ax x ∧
          HasDerivAt (fun τ ↦ beta τ x) bt t ∧
          HasDerivAt (fun ξ ↦ beta t ξ) bx x ∧
          at_ + L_op x ax = Theta x (alpha t x) + beta t x • W x +
            (∫ ξ in (0 : ℝ)..x, beta t ξ • kappa x ξ) +
            (∫ ξ in (0 : ℝ)..x, C_op x ξ (alpha t ξ)) ∧
          bt - mu x * bx = 0) ∧
      (∀ t ≥ 0, alpha t 0 = beta t 0 • q ∧ beta t 1 = 0) := by
  rw [IsTargetCascadeSystem]

/-- The operator-valued kernel Goursat PDE system (eqs. (25)–(28)) on $\mathcal{T}$. -/
def IsKernelPDESolution
    (L_op L_deriv Theta_t : ℝ → E →L[ℝ] E) (W Xi : ℝ → E)
    (mu mu_deriv : ℝ → ℝ) (q : E)
    (k : ℝ → ℝ → E) (kTilde : ℝ → ℝ → ℝ) : Prop :=
  (∀ p ∈ triDomain,
    ∃ kx kxi kTx kTxi,
      HasDerivAt (fun s ↦ k s p.2) kx p.1 ∧
      HasDerivAt (fun s ↦ k p.1 s) kxi p.2 ∧
      HasDerivAt (fun s ↦ kTilde s p.2) kTx p.1 ∧
      HasDerivAt (fun s ↦ kTilde p.1 s) kTxi p.2 ∧
      mu p.1 • kx - L_op p.2 kxi =
        (L_deriv p.2 + Theta_t p.2) (k p.1 p.2) + kTilde p.1 p.2 • Xi p.2 ∧
      mu p.1 * kTx + mu p.2 * kTxi =
        -mu_deriv p.2 * kTilde p.1 p.2 + ⟪W p.2, k p.1 p.2⟫_ℝ) ∧
  (∀ x ∈ unitIcc,
    (L_op x + mu x • ContinuousLinearMap.id ℝ E) (k x x) = -Xi x ∧
    mu 0 * kTilde x 0 = ⟪q, L_op 0 (k x 0)⟫_ℝ)

theorem isKernelPDESolution_iff
    (L_op L_deriv Theta_t : ℝ → E →L[ℝ] E) (W Xi : ℝ → E)
    (mu mu_deriv : ℝ → ℝ) (q : E)
    (k : ℝ → ℝ → E) (kTilde : ℝ → ℝ → ℝ) :
    IsKernelPDESolution L_op L_deriv Theta_t W Xi mu mu_deriv q k kTilde ↔
      (∀ p ∈ triDomain,
        ∃ kx kxi kTx kTxi,
          HasDerivAt (fun s ↦ k s p.2) kx p.1 ∧
          HasDerivAt (fun s ↦ k p.1 s) kxi p.2 ∧
          HasDerivAt (fun s ↦ kTilde s p.2) kTx p.1 ∧
          HasDerivAt (fun s ↦ kTilde p.1 s) kTxi p.2 ∧
          mu p.1 • kx - L_op p.2 kxi =
            (L_deriv p.2 + Theta_t p.2) (k p.1 p.2) + kTilde p.1 p.2 • Xi p.2 ∧
          mu p.1 * kTx + mu p.2 * kTxi =
            -mu_deriv p.2 * kTilde p.1 p.2 + ⟪W p.2, k p.1 p.2⟫_ℝ) ∧
      (∀ x ∈ unitIcc,
        (L_op x + mu x • ContinuousLinearMap.id ℝ E) (k x x) = -Xi x ∧
        mu 0 * kTilde x 0 = ⟪q, L_op 0 (k x 0)⟫_ℝ) := by
  rw [IsKernelPDESolution]

end Equations

/-- The scalar-valued 3D prism kernel Goursat PDE system (eqs. (29)–(32)) on
$0 \le \xi \le x \le 1$, $y \in [0, 1]$. -/
def IsScalarKernelPDESolution
    (lam lam_x W Xi : ℝ → ℝ → ℝ) (θ3 : ℝ → ℝ → ℝ → ℝ)
    (mu mu_deriv q : ℝ → ℝ)
    (k : ℝ → ℝ → ℝ → ℝ) (kTilde : ℝ → ℝ → ℝ) : Prop :=
  (∀ p ∈ triDomain,
    ∃ kTx kTxi,
      HasDerivAt (fun s ↦ kTilde s p.2) kTx p.1 ∧
      HasDerivAt (fun s ↦ kTilde p.1 s) kTxi p.2 ∧
      mu p.1 * kTx + mu p.2 * kTxi =
        -mu_deriv p.2 * kTilde p.1 p.2 + ∫ y in (0 : ℝ)..1, W p.2 y * k p.1 p.2 y) ∧
  (∀ p ∈ triDomain, ∀ y ∈ unitIcc,
    ∃ kx kxi,
      HasDerivAt (fun s ↦ k s p.2 y) kx p.1 ∧
      HasDerivAt (fun s ↦ k p.1 s y) kxi p.2 ∧
      mu p.1 * kx - lam p.2 y * kxi =
        lam_x p.2 y * k p.1 p.2 y +
          (∫ η in (0 : ℝ)..1, θ3 p.2 η y * k p.1 p.2 η) +
          Xi p.2 y * kTilde p.1 p.2) ∧
  (∀ x ∈ unitIcc, ∀ y ∈ unitIcc,
    k x x y = -Xi x y / (lam x y + mu x)) ∧
  (∀ x ∈ unitIcc,
    kTilde x 0 = (1 / mu 0) * ∫ y in (0 : ℝ)..1, q y * lam 0 y * k x 0 y)

theorem isScalarKernelPDESolution_iff
    (lam lam_x W Xi : ℝ → ℝ → ℝ) (θ3 : ℝ → ℝ → ℝ → ℝ)
    (mu mu_deriv q : ℝ → ℝ)
    (k : ℝ → ℝ → ℝ → ℝ) (kTilde : ℝ → ℝ → ℝ) :
    IsScalarKernelPDESolution lam lam_x W Xi θ3 mu mu_deriv q k kTilde ↔
      (∀ p ∈ triDomain,
        ∃ kTx kTxi,
          HasDerivAt (fun s ↦ kTilde s p.2) kTx p.1 ∧
          HasDerivAt (fun s ↦ kTilde p.1 s) kTxi p.2 ∧
          mu p.1 * kTx + mu p.2 * kTxi =
            -mu_deriv p.2 * kTilde p.1 p.2 + ∫ y in (0 : ℝ)..1, W p.2 y * k p.1 p.2 y) ∧
      (∀ p ∈ triDomain, ∀ y ∈ unitIcc,
        ∃ kx kxi,
          HasDerivAt (fun s ↦ k s p.2 y) kx p.1 ∧
          HasDerivAt (fun s ↦ k p.1 s y) kxi p.2 ∧
          mu p.1 * kx - lam p.2 y * kxi =
            lam_x p.2 y * k p.1 p.2 y +
              (∫ η in (0 : ℝ)..1, θ3 p.2 η y * k p.1 p.2 η) +
              Xi p.2 y * kTilde p.1 p.2) ∧
      (∀ x ∈ unitIcc, ∀ y ∈ unitIcc,
        k x x y = -Xi x y / (lam x y + mu x)) ∧
      (∀ x ∈ unitIcc,
        kTilde x 0 = (1 / mu 0) * ∫ y in (0 : ℝ)..1, q y * lam 0 y * k x 0 y) := by
  rw [IsScalarKernelPDESolution]

end Papers.arxiv_2307_13195
