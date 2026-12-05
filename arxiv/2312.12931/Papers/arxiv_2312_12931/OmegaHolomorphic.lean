module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Moucha, "Spectral synthesis of the
   invariant Laplacian and complexified spherical harmonics", arXiv:2312.12931,
   https://arxiv.org/abs/2312.12931, DOI: https://doi.org/10.4064/sm240507-14-1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.Completion
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Papers.arxiv_2312_12931.OmegaExhaustion
public import TauCeti.Topology.ContinuousMap.CompactConvergence
public import TauCeti.Topology.ContinuousMap.Polynormable

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Compactness.CompactlyCoherentSpace
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Instances.OnePoint.RoundSphere

/-!
# Holomorphic Functions on $\Omega$ and Identity Principles

Formalization of the holomorphic function algebra $\mathcal{H}(\Omega)$, its Fr\'echet topology
of locally uniform convergence, the four holomorphic coordinate charts covering $\Omega$, the
entire coordinate embeddings $\Psi_1, \Psi_2 : \mathbb{C}^2 \to \Omega$, and the complex
two-variable identity principles (including along $\mathrm{L}_{\widehat{\mathbb{C}}}$ and
$\mathrm{L}_{\mathbb{D}}$) from Annika Moucha, *Spectral synthesis of the invariant Laplacian and
complexified spherical harmonics* (`arXiv:2312.12931`).

## Main declarations

* `Papers.arxiv_2312_12931.coeInvOmegaSet`, `coeInvProdOmega`, `invCoeProdOmega`,
  `chart00Fun`, `chart11Fun`, `chart01Fun`, `chart10Fun`.
* `Papers.arxiv_2312_12931.IsHolomorphicOmega`, `holomorphicFunctionsOmega`,
  `isClosed_holomorphicFunctionsOmega`,
  `hasSum_holomorphicFunctionsOmega_iff_tendstoLocallyUniformly`,
  `summable_holomorphicFunctionsOmega_of_norm_le`.
* `Papers.arxiv_2312_12931.Psi1`, `Psi2`, `contMDiff_psi1`, `contMDiff_psi2`,
  `differentiable_comp_psi1`, `differentiable_comp_psi2`.
* `Papers.arxiv_2312_12931.eqOn_zero_of_isPreconnected_of_eventuallyEq_zero`,
  `eq_zero_of_eventuallyEq_zero_omega`, `eq_zero_of_eqOn_rotDiagonal`,
  `eq_zero_of_eqOn_diagonal`, `eq_zero_of_eqOn_affine`.

## Source correspondence

* `\label{eq:Omega}` & Section 1 (`l.403–413`, `l.548`): `IsHolomorphicOmega`,
  `holomorphicFunctionsOmega`, `eq_zero_of_eqOn_rotDiagonal`, `eq_zero_of_eqOn_diagonal`.
* `\label{eq:OldSchauderCoeff}` (`l.661–670`, `l.853–855`): `Psi1`, `Psi2`,
  `differentiable_comp_psi1`, `differentiable_comp_psi2`.

## Formalization Notes

None.
-/

public section

open Filter Function Metric OnePoint Set TopologicalSpace UniformSpace
open scoped ComplexConjugate ContDiff Manifold Topology Uniformity

namespace Papers.arxiv_2312_12931

noncomputable section

/-! ### 1. Mixed charts covering `OmegaDomain` -/

/-- Off-diagonal domain `{(z, v) ∈ ℂ × ℂ | z ≠ v}` parametrizing `(z, 1/v)` and `(1/z, v)`
in `OmegaDomain`. -/
def coeInvOmegaSet : Set (ℂ × ℂ) := {p | p.1 ≠ p.2}

@[simp] theorem mem_coeInvOmegaSet_iff {p : ℂ × ℂ} : p ∈ coeInvOmegaSet ↔ p.1 ≠ p.2 := by
  rw [coeInvOmegaSet]; rfl

/-- `coeInvOmegaSet` is open in `ℂ × ℂ`. -/
theorem isOpen_coeInvOmegaSet : IsOpen coeInvOmegaSet := by
  have heq : coeInvOmegaSet = (Set.diagonal ℂ)ᶜ := by ext p; simp [coeInvOmegaSet]
  rw [heq]
  exact isClosed_diagonal.isOpen_compl

private theorem coe_invChart_symm_mem_omegaSet_iff {z v : ℂ} :
    ((z : OnePoint ℂ), OnePoint.invChart.symm v) ∈ omegaSet ↔ z ≠ v := by
  rw [mem_omegaSet_iff, ← invOnePoint_coe_eq_invChart_symm]
  exact not_congr ⟨fun h ↦ OnePoint.coe_injective (invOnePoint_injective (by simpa using h.symm)),
    fun h ↦ by simp [h]⟩

/-- Embed `(z, v) ∈ ℂ × ℂ` with `z ≠ v` into `OmegaDomain` via `(z, invChart.symm v)`. -/
def coeInvProdOmega (z v : ℂ) (hzv : z ≠ v) : OmegaDomain :=
  OmegaDomain.mk ((z : OnePoint ℂ), OnePoint.invChart.symm v)
    (coe_invChart_symm_mem_omegaSet_iff.mpr hzv)

@[simp] theorem val_coeInvProdOmega (z v : ℂ) (hzv : z ≠ v) :
    (coeInvProdOmega z v hzv : OnePoint ℂ × OnePoint ℂ) =
      ((z : OnePoint ℂ), OnePoint.invChart.symm v) := by
  rw [coeInvProdOmega, OmegaDomain.val_mk]

@[simp] theorem fst_coeInvProdOmega (z v : ℂ) (hzv : z ≠ v) :
    (coeInvProdOmega z v hzv).fst = (z : OnePoint ℂ) := by
  rw [coeInvProdOmega, OmegaDomain.fst_mk]

@[simp] theorem snd_coeInvProdOmega (z v : ℂ) (hzv : z ≠ v) :
    (coeInvProdOmega z v hzv).snd = OnePoint.invChart.symm v := by
  rw [coeInvProdOmega, OmegaDomain.snd_mk]

/-- Embed `(u, w) ∈ ℂ × ℂ` with `u ≠ w` into `OmegaDomain` via `(invChart.symm u, w)`. -/
def invCoeProdOmega (u w : ℂ) (huw : u ≠ w) : OmegaDomain :=
  omegaSwap (coeInvProdOmega w u huw.symm)

@[simp] theorem val_invCoeProdOmega (u w : ℂ) (huw : u ≠ w) :
    (invCoeProdOmega u w huw : OnePoint ℂ × OnePoint ℂ) =
      (OnePoint.invChart.symm u, (w : OnePoint ℂ)) := by
  rw [invCoeProdOmega, omegaSwap_apply, snd_coeInvProdOmega, fst_coeInvProdOmega]

@[simp] theorem fst_invCoeProdOmega (u w : ℂ) (huw : u ≠ w) :
    (invCoeProdOmega u w huw).fst = OnePoint.invChart.symm u := by
  rw [invCoeProdOmega, fst_omegaSwap, snd_coeInvProdOmega]

@[simp] theorem snd_invCoeProdOmega (u w : ℂ) (huw : u ≠ w) :
    (invCoeProdOmega u w huw).snd = (w : OnePoint ℂ) := by
  rw [invCoeProdOmega, snd_omegaSwap, fst_coeInvProdOmega]

private def defaultOmega : OmegaDomain := coeProdOmega 0 0 (by simp)

/-- Totalized `(0, 0)`-chart map `(z, w) ↦ (z, w)` on `affineOmegaSet`. -/
def chart00Fun (p : ℂ × ℂ) : OmegaDomain :=
  by classical exact if h : p.1 * p.2 ≠ 1 then coeProdOmega p.1 p.2 h else defaultOmega

/-- Totalized `(1, 1)`-chart map `(u, v) ↦ (1/u, 1/v)` on `affineOmegaSet`. -/
def chart11Fun (p : ℂ × ℂ) : OmegaDomain :=
  by classical exact if h : p.1 * p.2 ≠ 1 then invChartProdOmega p.1 p.2 h else defaultOmega

/-- Totalized `(0, 1)`-chart map `(z, v) ↦ (z, 1/v)` on `coeInvOmegaSet`. -/
def chart01Fun (p : ℂ × ℂ) : OmegaDomain :=
  by classical exact if h : p.1 ≠ p.2 then coeInvProdOmega p.1 p.2 h else defaultOmega

/-- Totalized `(1, 0)`-chart map `(u, w) ↦ (1/u, w)` on `coeInvOmegaSet`. -/
def chart10Fun (p : ℂ × ℂ) : OmegaDomain :=
  by classical exact if h : p.1 ≠ p.2 then invCoeProdOmega p.1 p.2 h else defaultOmega

@[simp] theorem chart00Fun_apply {p : ℂ × ℂ} (hp : p ∈ affineOmegaSet) :
    chart00Fun p = coeProdOmega p.1 p.2 (mem_affineOmegaSet_iff.mp hp) := by
  classical
  rw [chart00Fun]
  exact dite_eq_left_of_eq_true (eq_true (mem_affineOmegaSet_iff.mp hp))

@[simp] theorem chart11Fun_apply {p : ℂ × ℂ} (hp : p ∈ affineOmegaSet) :
    chart11Fun p = invChartProdOmega p.1 p.2 (mem_affineOmegaSet_iff.mp hp) := by
  classical
  rw [chart11Fun]
  exact dite_eq_left_of_eq_true (eq_true (mem_affineOmegaSet_iff.mp hp))

@[simp] theorem chart01Fun_apply {p : ℂ × ℂ} (hp : p ∈ coeInvOmegaSet) :
    chart01Fun p = coeInvProdOmega p.1 p.2 (mem_coeInvOmegaSet_iff.mp hp) := by
  classical
  rw [chart01Fun]
  exact dite_eq_left_of_eq_true (eq_true (mem_coeInvOmegaSet_iff.mp hp))

@[simp] theorem chart10Fun_apply {p : ℂ × ℂ} (hp : p ∈ coeInvOmegaSet) :
    chart10Fun p = invCoeProdOmega p.1 p.2 (mem_coeInvOmegaSet_iff.mp hp) := by
  classical
  rw [chart10Fun]
  exact dite_eq_left_of_eq_true (eq_true (mem_coeInvOmegaSet_iff.mp hp))

/-- `chart00Fun` is complex-analytic on `affineOmegaSet`. -/
theorem contMDiffOn_chart00Fun :
    ContMDiffOn 𝓘(ℂ, ℂ × ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω chart00Fun affineOmegaSet := by
  intro p hp
  refine (contMDiffAt_omegaDomain_of_coe contDiff_id.contDiffAt.contMDiffAt ?_).contMDiffWithinAt
  filter_upwards [isOpen_affineOmegaSet.mem_nhds hp] with q hq
  simp only [Function.comp_apply, chart00Fun_apply hq, val_coeProdOmega, id_eq]

/-- `chart11Fun` is complex-analytic on `affineOmegaSet`. -/
theorem contMDiffOn_chart11Fun :
    ContMDiffOn 𝓘(ℂ, ℂ × ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω chart11Fun affineOmegaSet := by
  intro p hp
  refine (contMDiffAt_omegaDomain_of_invChart
    contDiff_id.contDiffAt.contMDiffAt ?_).contMDiffWithinAt
  filter_upwards [isOpen_affineOmegaSet.mem_nhds hp] with q hq
  simp only [Function.comp_apply, chart11Fun_apply hq, val_invChartProdOmega, id_eq]

private theorem contMDiff_coeInvProd :
    ContMDiff 𝓘(ℂ, ℂ × ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun p : ℂ × ℂ ↦ ((p.1 : OnePoint ℂ), OnePoint.invChart.symm p.2)) :=
  (OnePoint.contMDiff_coe.comp contDiff_fst.contMDiff).prodMk
    (OnePoint.contMDiff_invChart_symm.comp contDiff_snd.contMDiff)

private theorem contMDiff_invCoeProd :
    ContMDiff 𝓘(ℂ, ℂ × ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun p : ℂ × ℂ ↦ (OnePoint.invChart.symm p.1, (p.2 : OnePoint ℂ))) :=
  (OnePoint.contMDiff_invChart_symm.comp contDiff_fst.contMDiff).prodMk
    (OnePoint.contMDiff_coe.comp contDiff_snd.contMDiff)

/-- `chart01Fun` is complex-analytic on `coeInvOmegaSet`. -/
theorem contMDiffOn_chart01Fun :
    ContMDiffOn 𝓘(ℂ, ℂ × ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω chart01Fun coeInvOmegaSet := by
  intro p hp
  have hg : (OmegaDomain.val ∘ chart01Fun) =ᶠ[𝓝 p]
      fun q : ℂ × ℂ ↦ ((q.1 : OnePoint ℂ), OnePoint.invChart.symm q.2) := by
    filter_upwards [isOpen_coeInvOmegaSet.mem_nhds hp] with q hq
    simp [chart01Fun_apply hq]
  have hc := (contMDiff_coeInvProd.contMDiffAt (x := p)).congr_of_eventuallyEq hg
  exact (OmegaDomain.contMDiffAt_val_comp_iff.mp hc).contMDiffWithinAt

/-- `chart10Fun` is complex-analytic on `coeInvOmegaSet`. -/
theorem contMDiffOn_chart10Fun :
    ContMDiffOn 𝓘(ℂ, ℂ × ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω chart10Fun coeInvOmegaSet := by
  intro p hp
  have hg : (OmegaDomain.val ∘ chart10Fun) =ᶠ[𝓝 p]
      fun q : ℂ × ℂ ↦ (OnePoint.invChart.symm q.1, (q.2 : OnePoint ℂ)) := by
    filter_upwards [isOpen_coeInvOmegaSet.mem_nhds hp] with q hq
    simp [chart10Fun_apply hq]
  have hc := (contMDiff_invCoeProd.contMDiffAt (x := p)).congr_of_eventuallyEq hg
  exact (OmegaDomain.contMDiffAt_val_comp_iff.mp hc).contMDiffWithinAt

/-- `chart00Fun` is continuous on `affineOmegaSet`. -/
theorem continuousOn_chart00Fun : ContinuousOn chart00Fun affineOmegaSet :=
  contMDiffOn_chart00Fun.continuousOn

/-- `chart11Fun` is continuous on `affineOmegaSet`. -/
theorem continuousOn_chart11Fun : ContinuousOn chart11Fun affineOmegaSet :=
  contMDiffOn_chart11Fun.continuousOn

/-- `chart01Fun` is continuous on `coeInvOmegaSet`. -/
theorem continuousOn_chart01Fun : ContinuousOn chart01Fun coeInvOmegaSet :=
  contMDiffOn_chart01Fun.continuousOn

/-- `chart10Fun` is continuous on `coeInvOmegaSet`. -/
theorem continuousOn_chart10Fun : ContinuousOn chart10Fun coeInvOmegaSet :=
  contMDiffOn_chart10Fun.continuousOn

/-! ### 2. Holomorphic functions on `OmegaDomain` and 4-chart characterization -/

/-- Holomorphicity of a function `F : OmegaDomain → ℂ` as complex differentiability on the
complex $2$-manifold `OmegaDomain`. -/
def IsHolomorphicOmega (F : OmegaDomain → ℂ) : Prop :=
  MDifferentiable (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) F

theorem isHolomorphicOmega_def (F : OmegaDomain → ℂ) :
    IsHolomorphicOmega F ↔ MDifferentiable (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) F := by
  rw [IsHolomorphicOmega]

private lemma omega_order_ne_zero : (ω : ℕ∞ω) ≠ 0 := by simp

/-- Holomorphicity on `OmegaDomain` coincides with `ContMDiff ω`. -/
theorem isHolomorphicOmega_iff_contMDiff {F : OmegaDomain → ℂ} :
    IsHolomorphicOmega F ↔ ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) ω F := by
  rw [isHolomorphicOmega_def]
  exact (TauCeti.contMDiff_iff_mdifferentiable (I := 𝓘(ℂ).prod 𝓘(ℂ)) (I' := 𝓘(ℂ))
    (M := OmegaDomain) (M' := ℂ) (f := F) omega_order_ne_zero).symm

/-- Every holomorphic function on `OmegaDomain` is continuous. -/
theorem IsHolomorphicOmega.continuous {F : OmegaDomain → ℂ} (hF : IsHolomorphicOmega F) :
    Continuous F := by
  rw [isHolomorphicOmega_def] at hF
  exact hF.continuous

/-- Every holomorphic function on `OmegaDomain` pulls back to a complex-differentiable function
on `affineOmegaSet` along `chart00Fun`. -/
theorem IsHolomorphicOmega.differentiableOn_chart00 {F : OmegaDomain → ℂ}
    (hF : IsHolomorphicOmega F) : DifferentiableOn ℂ (F ∘ chart00Fun) affineOmegaSet := by
  rw [isHolomorphicOmega_def] at hF
  exact mdifferentiableOn_iff_differentiableOn.mp
    (hF.comp_mdifferentiableOn (contMDiffOn_chart00Fun.mdifferentiableOn omega_order_ne_zero))

/-- Every holomorphic function on `OmegaDomain` pulls back to a complex-differentiable function
on `affineOmegaSet` along `chart11Fun`. -/
theorem IsHolomorphicOmega.differentiableOn_chart11 {F : OmegaDomain → ℂ}
    (hF : IsHolomorphicOmega F) : DifferentiableOn ℂ (F ∘ chart11Fun) affineOmegaSet := by
  rw [isHolomorphicOmega_def] at hF
  exact mdifferentiableOn_iff_differentiableOn.mp
    (hF.comp_mdifferentiableOn (contMDiffOn_chart11Fun.mdifferentiableOn omega_order_ne_zero))

/-- Every holomorphic function on `OmegaDomain` pulls back to a complex-differentiable function
on `coeInvOmegaSet` along `chart01Fun`. -/
theorem IsHolomorphicOmega.differentiableOn_chart01 {F : OmegaDomain → ℂ}
    (hF : IsHolomorphicOmega F) : DifferentiableOn ℂ (F ∘ chart01Fun) coeInvOmegaSet := by
  rw [isHolomorphicOmega_def] at hF
  exact mdifferentiableOn_iff_differentiableOn.mp
    (hF.comp_mdifferentiableOn (contMDiffOn_chart01Fun.mdifferentiableOn omega_order_ne_zero))

/-- Every holomorphic function on `OmegaDomain` pulls back to a complex-differentiable function
on `coeInvOmegaSet` along `chart10Fun`. -/
theorem IsHolomorphicOmega.differentiableOn_chart10 {F : OmegaDomain → ℂ}
    (hF : IsHolomorphicOmega F) : DifferentiableOn ℂ (F ∘ chart10Fun) coeInvOmegaSet := by
  rw [isHolomorphicOmega_def] at hF
  exact mdifferentiableOn_iff_differentiableOn.mp
    (hF.comp_mdifferentiableOn (contMDiffOn_chart10Fun.mdifferentiableOn omega_order_ne_zero))

private theorem mdifferentiableAt_of_chart_comp {F : OmegaDomain → ℂ} {p₀ : OmegaDomain}
    {chartInv : OmegaDomain → ℂ × ℂ} {chartMap : ℂ × ℂ → OmegaDomain} {U : Set (ℂ × ℂ)}
    (hU : IsOpen U) (hpU : chartInv p₀ ∈ U)
    (hinv : ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, ℂ × ℂ) ω chartInv p₀)
    (hleft : ∀ᶠ p in 𝓝 p₀, chartMap (chartInv p) = p)
    (hdiff : DifferentiableOn ℂ (F ∘ chartMap) U) :
    MDifferentiableAt (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) F p₀ := by
  have h1 : MDifferentiableAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) (F ∘ chartMap) (chartInv p₀) :=
    mdifferentiableAt_iff_differentiableAt.mpr (hdiff.differentiableAt (hU.mem_nhds hpU))
  have h2 : MDifferentiableAt (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) ((F ∘ chartMap) ∘ chartInv) p₀ :=
    h1.comp p₀ (hinv.mdifferentiableAt omega_order_ne_zero)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hleft] with p hp
  simp only [Function.comp_apply, hp]

private lemma coe_affineChart {x : OnePoint ℂ} (hx : x ≠ (∞ : OnePoint ℂ)) :
    ((OnePoint.affineChart x : ℂ) : OnePoint ℂ) = x := by
  rw [← OnePoint.affineChart_symm_apply]
  exact OnePoint.affineChart.left_inv (by simpa using hx)

/-- A function `F : OmegaDomain → ℂ` is holomorphic iff its pullbacks on the four canonical
coordinate charts are complex differentiable. -/
theorem isHolomorphicOmega_iff_charts {F : OmegaDomain → ℂ} :
    IsHolomorphicOmega F ↔
      DifferentiableOn ℂ (F ∘ chart00Fun) affineOmegaSet ∧
      DifferentiableOn ℂ (F ∘ chart11Fun) affineOmegaSet ∧
      DifferentiableOn ℂ (F ∘ chart01Fun) coeInvOmegaSet ∧
      DifferentiableOn ℂ (F ∘ chart10Fun) coeInvOmegaSet := by
  refine ⟨fun hF ↦ ⟨hF.differentiableOn_chart00, hF.differentiableOn_chart11,
    hF.differentiableOn_chart01, hF.differentiableOn_chart10⟩, fun ⟨h00, h11, h01, h10⟩ ↦ ?_⟩
  rw [isHolomorphicOmega_def]
  intro p₀
  by_cases hp1 : p₀.fst = (∞ : OnePoint ℂ) <;> by_cases hp2 : p₀.snd = (∞ : OnePoint ℂ)
  · have h1ne : p₀.fst ≠ ((0 : ℂ) : OnePoint ℂ) := by simp [hp1]
    have h2ne : p₀.snd ≠ ((0 : ℂ) : OnePoint ℂ) := by simp [hp2]
    refine mdifferentiableAt_of_chart_comp isOpen_affineOmegaSet
      (invChart_fst_mul_snd_ne_one h1ne h2ne)
      ((contMDiffAt_invChart_fst h1ne).prodMk_space (contMDiffAt_invChart_snd h2ne)) ?_ h11
    have ho1 : IsOpen {p : OmegaDomain | p.fst ≠ ((0 : ℂ) : OnePoint ℂ)} :=
      isOpen_ne.preimage OmegaDomain.continuous_fst
    have ho2 : IsOpen {p : OmegaDomain | p.snd ≠ ((0 : ℂ) : OnePoint ℂ)} :=
      isOpen_ne.preimage OmegaDomain.continuous_snd
    filter_upwards [(ho1.inter ho2).mem_nhds ⟨h1ne, h2ne⟩] with p ⟨hpa, hpb⟩
    have hm : (OnePoint.invChart p.fst, OnePoint.invChart p.snd) ∈ affineOmegaSet :=
      invChart_fst_mul_snd_ne_one hpa hpb
    rw [chart11Fun_apply hm]
    exact OmegaDomain.ext (invChart_symm_invChart_fst_snd hpa hpb)
  · have h1ne : p₀.fst ≠ ((0 : ℂ) : OnePoint ℂ) := by simp [hp1]
    have hdiff : OnePoint.invChart p₀.fst ≠ OnePoint.affineChart p₀.snd := by
      have : p₀.snd = ((OnePoint.affineChart p₀.snd : ℂ) : OnePoint ℂ) :=
        (coe_affineChart hp2).symm
      rw [hp1, OnePoint.invChart_infty]; intro h
      have h0 : p₀.snd = ((0 : ℂ) : OnePoint ℂ) := by rw [this, ← h]
      exact p₀.snd_ne_invOnePoint_fst (by rw [hp1, invOnePoint_infty, h0])
    refine mdifferentiableAt_of_chart_comp isOpen_coeInvOmegaSet hdiff
      ((contMDiffAt_invChart_fst h1ne).prodMk_space (contMDiffAt_affineChart_snd hp2)) ?_ h10
    have ho1 : IsOpen {p : OmegaDomain | p.fst ≠ ((0 : ℂ) : OnePoint ℂ)} :=
      isOpen_ne.preimage OmegaDomain.continuous_fst
    have ho2 : IsOpen {p : OmegaDomain | p.snd ≠ (∞ : OnePoint ℂ)} :=
      isOpen_ne.preimage OmegaDomain.continuous_snd
    filter_upwards [(ho1.inter ho2).mem_nhds ⟨h1ne, hp2⟩] with p ⟨hpa, hpb⟩
    have huw : OnePoint.invChart p.fst ≠ OnePoint.affineChart p.snd := by
      intro heq
      have ha : OnePoint.invChart.symm (OnePoint.invChart p.fst) = p.fst :=
        OnePoint.invChart.left_inv (by simpa using hpa)
      have hb : ((OnePoint.affineChart p.snd : ℂ) : OnePoint ℂ) = p.snd := coe_affineChart hpb
      apply p.fst_ne_invOnePoint_snd
      rw [← ha, ← invOnePoint_coe_eq_invChart_symm, invOnePoint_inj, ← hb, heq]
    rw [chart10Fun_apply huw]
    exact OmegaDomain.ext (Prod.ext (OnePoint.invChart.left_inv (by simpa using hpa))
      (coe_affineChart hpb))
  · have h2ne : p₀.snd ≠ ((0 : ℂ) : OnePoint ℂ) := by simp [hp2]
    have hdiff : OnePoint.affineChart p₀.fst ≠ OnePoint.invChart p₀.snd := by
      have : p₀.fst = ((OnePoint.affineChart p₀.fst : ℂ) : OnePoint ℂ) :=
        (coe_affineChart hp1).symm
      rw [hp2, OnePoint.invChart_infty]; intro h
      have h0 : p₀.fst = ((0 : ℂ) : OnePoint ℂ) := by rw [this, h]
      exact p₀.fst_ne_invOnePoint_snd (by rw [hp2, invOnePoint_infty, h0])
    refine mdifferentiableAt_of_chart_comp isOpen_coeInvOmegaSet hdiff
      ((contMDiffAt_affineChart_fst hp1).prodMk_space (contMDiffAt_invChart_snd h2ne)) ?_ h01
    have ho1 : IsOpen {p : OmegaDomain | p.fst ≠ (∞ : OnePoint ℂ)} :=
      isOpen_ne.preimage OmegaDomain.continuous_fst
    have ho2 : IsOpen {p : OmegaDomain | p.snd ≠ ((0 : ℂ) : OnePoint ℂ)} :=
      isOpen_ne.preimage OmegaDomain.continuous_snd
    filter_upwards [(ho1.inter ho2).mem_nhds ⟨hp1, h2ne⟩] with p ⟨hpa, hpb⟩
    have hzv : OnePoint.affineChart p.fst ≠ OnePoint.invChart p.snd := by
      intro heq
      have ha : ((OnePoint.affineChart p.fst : ℂ) : OnePoint ℂ) = p.fst := coe_affineChart hpa
      have hb : OnePoint.invChart.symm (OnePoint.invChart p.snd) = p.snd :=
        OnePoint.invChart.left_inv (by simpa using hpb)
      apply p.snd_ne_invOnePoint_fst
      rw [← hb, ← invOnePoint_coe_eq_invChart_symm, invOnePoint_inj, ← ha, heq]
    rw [chart01Fun_apply hzv]
    exact OmegaDomain.ext (Prod.ext (coe_affineChart hpa)
      (OnePoint.invChart.left_inv (by simpa using hpb)))
  · have haff : (OnePoint.affineChart p₀.fst, OnePoint.affineChart p₀.snd) ∈ affineOmegaSet := by
      have ha : ((OnePoint.affineChart p₀.fst : ℂ) : OnePoint ℂ) = p₀.fst := coe_affineChart hp1
      have hb : ((OnePoint.affineChart p₀.snd : ℂ) : OnePoint ℂ) = p₀.snd := coe_affineChart hp2
      rw [mem_affineOmegaSet_iff, ← mem_omegaSet_coe_coe_iff, ha, hb]
      exact p₀.mem_omegaSet
    refine mdifferentiableAt_of_chart_comp isOpen_affineOmegaSet haff
      ((contMDiffAt_affineChart_fst hp1).prodMk_space (contMDiffAt_affineChart_snd hp2)) ?_ h00
    have ho1 : IsOpen {p : OmegaDomain | p.fst ≠ (∞ : OnePoint ℂ)} :=
      isOpen_ne.preimage OmegaDomain.continuous_fst
    have ho2 : IsOpen {p : OmegaDomain | p.snd ≠ (∞ : OnePoint ℂ)} :=
      isOpen_ne.preimage OmegaDomain.continuous_snd
    filter_upwards [(ho1.inter ho2).mem_nhds ⟨hp1, hp2⟩] with p ⟨hpa, hpb⟩
    have ha : ((OnePoint.affineChart p.fst : ℂ) : OnePoint ℂ) = p.fst := coe_affineChart hpa
    have hb : ((OnePoint.affineChart p.snd : ℂ) : OnePoint ℂ) = p.snd := coe_affineChart hpb
    have hzw : OnePoint.affineChart p.fst * OnePoint.affineChart p.snd ≠ 1 := by
      rw [← mem_omegaSet_coe_coe_iff, ha, hb]; exact p.mem_omegaSet
    rw [chart00Fun_apply hzw]
    exact OmegaDomain.ext (Prod.ext ha hb)

/-- Precomposing a holomorphic function on `OmegaDomain` by `omegaSwap` preserves holomorphicity. -/
theorem IsHolomorphicOmega.comp_omegaSwap {F : OmegaDomain → ℂ} (hF : IsHolomorphicOmega F) :
    IsHolomorphicOmega (F ∘ omegaSwap) := by
  rw [isHolomorphicOmega_def] at hF ⊢
  exact fun p ↦ (hF (omegaSwap p)).comp p
    (omegaSwap.contMDiff.mdifferentiable omega_order_ne_zero p)

/-- Precomposing a holomorphic function on `OmegaDomain` by `omegaFlip` preserves holomorphicity. -/
theorem IsHolomorphicOmega.comp_omegaFlip {F : OmegaDomain → ℂ} (hF : IsHolomorphicOmega F) :
    IsHolomorphicOmega (F ∘ omegaFlip) := by
  rw [isHolomorphicOmega_def] at hF ⊢
  exact fun p ↦ (hF (omegaFlip p)).comp p
    (omegaFlip.contMDiff.mdifferentiable omega_order_ne_zero p)

/-- The $\mathbb{C}$-subalgebra $\mathcal{H}(\Omega)$ of holomorphic functions on $\Omega$
inside `C(OmegaDomain, ℂ)`. -/
def holomorphicFunctionsOmega : Subalgebra ℂ C(OmegaDomain, ℂ) where
  carrier := {F : C(OmegaDomain, ℂ) | IsHolomorphicOmega F}
  mul_mem' {F G} hF hG := by
    rw [Set.mem_ofPred_eq, isHolomorphicOmega_def] at hF hG ⊢
    exact fun p ↦ (hF p).mul (hG p)
  one_mem' := by rw [Set.mem_ofPred_eq, isHolomorphicOmega_def]; exact mdifferentiable_const
  add_mem' {F G} hF hG := by
    rw [Set.mem_ofPred_eq, isHolomorphicOmega_def] at hF hG ⊢
    exact fun p ↦ (hF p).add (hG p)
  zero_mem' := by rw [Set.mem_ofPred_eq, isHolomorphicOmega_def]; exact mdifferentiable_const
  algebraMap_mem' _ := by
    rw [Set.mem_ofPred_eq, isHolomorphicOmega_def]; exact mdifferentiable_const

@[simp] theorem mem_holomorphicFunctionsOmega_iff {F : C(OmegaDomain, ℂ)} :
    F ∈ holomorphicFunctionsOmega ↔ IsHolomorphicOmega F := by
  rw [holomorphicFunctionsOmega]; rfl

/-- Helper converting a holomorphic function `F : OmegaDomain → ℂ` into an element of
`holomorphicFunctionsOmega`. -/
def mkHolomorphicOmega {F : OmegaDomain → ℂ} (hF : IsHolomorphicOmega F) :
    holomorphicFunctionsOmega :=
  ⟨⟨F, hF.continuous⟩, mem_holomorphicFunctionsOmega_iff.mpr hF⟩

@[simp] theorem coe_mkHolomorphicOmega {F : OmegaDomain → ℂ} (hF : IsHolomorphicOmega F)
    (p : OmegaDomain) : ((mkHolomorphicOmega hF : C(OmegaDomain, ℂ)) p) = F p := by
  rw [mkHolomorphicOmega]; rfl

/-! ### 3. Fr\'echet space structure on `C(OmegaDomain, ℂ)` and `holomorphicFunctionsOmega` -/

/-- `OnePoint ℂ` is second countable (via the homeomorphism onto the round $2$-sphere). -/
theorem secondCountableTopology_onePoint_complex : SecondCountableTopology (OnePoint ℂ) :=
  OnePoint.homeomorphSphere.isEmbedding.secondCountableTopology

/-- `OmegaDomain` is locally compact. -/
instance instLocallyCompactSpaceOmegaDomain : LocallyCompactSpace OmegaDomain := by
  change LocallyCompactSpace omegaOpens
  exact omegaOpens.isOpen.locallyCompactSpace

/-- `OmegaDomain` is second countable. -/
instance instSecondCountableTopologyOmegaDomain : SecondCountableTopology OmegaDomain := by
  have := secondCountableTopology_onePoint_complex
  change SecondCountableTopology omegaOpens
  exact inferInstance

/-- `OmegaDomain` is $\sigma$-compact. -/
instance instSigmaCompactSpaceOmegaDomain : SigmaCompactSpace OmegaDomain := inferInstance

/-- `C(OmegaDomain, ℂ)` with the compact-open topology is a Fr\'echet space over `ℂ`. -/
instance instIsFrechetSpaceContinuousMapOmega : IsFrechetSpace ℂ C(OmegaDomain, ℂ) :=
  IsFrechetSpace.mk inferInstance inferInstance
    (UniformSpace.firstCountableTopology C(OmegaDomain, ℂ)) inferInstance inferInstance

/-- `holomorphicFunctionsOmega` is a closed subalgebra of `C(OmegaDomain, ℂ)`. -/
theorem isClosed_holomorphicFunctionsOmega :
    IsClosed (holomorphicFunctionsOmega : Set C(OmegaDomain, ℂ)) := by
  classical
  have hclose {U : Set (ℂ × ℂ)} (hU : IsOpen U) {c : ℂ × ℂ → OmegaDomain}
      (hc : ContinuousOn c U) :
      IsClosed {F : C(OmegaDomain, ℂ) | DifferentiableOn ℂ (fun p ↦ F (c p)) U} := by
    rw [← closure_subset_iff_isClosed]
    intro F hF x hx
    obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hU x hx
    let r : ℝ := R / 2
    have hr : 0 < r := half_pos hR
    have hballU : closedBall x r ⊆ U := (closedBall_subset_ball (half_lt_self hR)).trans hRU
    let K : Set OmegaDomain := c '' closedBall x r
    have hK : IsCompact K := (isCompact_closedBall x r).image_of_continuousOn (hc.mono hballU)
    let S : Set C(OmegaDomain, ℂ) := {G : C(OmegaDomain, ℂ) |
      DifferentiableOn ℂ (fun p ↦ G (c p)) U}
    have htend : TendstoUniformlyOn (fun (G : S) p ↦ (G.1 (c p))) (fun p ↦ F (c p))
        (comap Subtype.val (𝓝[S] F)) (ball x r) := by
      have hsub : Filter.Tendsto (Subtype.val : S → C(OmegaDomain, ℂ))
          (comap Subtype.val (𝓝[S] F)) (𝓝 F) := tendsto_comap.mono_right inf_le_left
      have hKtend := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn
        (α := OmegaDomain) (β := ℂ) |>.mp hsub K hK)
      intro u hu
      filter_upwards [hKtend u hu] with G hG p hp
      exact hG (c p) ⟨p, ball_subset_closedBall hp, rfl⟩
    have hne : Filter.NeBot (comap (Subtype.val : S → C(OmegaDomain, ℂ)) (𝓝[S] F)) := by
      rw [comap_neBot_iff]
      intro t ht
      obtain ⟨y, hyt, hyS⟩ :=
        (mem_closure_iff_nhdsWithin_neBot.mp hF).nonempty_of_mem (inter_mem ht self_mem_nhdsWithin)
      exact ⟨⟨y, hyS⟩, hyt⟩
    have hdiff_ball : DifferentiableOn ℂ (fun p ↦ F (c p)) (ball x r) :=
      htend.differentiableOn
        (Eventually.of_forall fun G ↦ G.2.mono (ball_subset_closedBall.trans hballU))
        isOpen_ball
    exact (hdiff_ball.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self hr))).differentiableWithinAt
  have heq : (holomorphicFunctionsOmega : Set C(OmegaDomain, ℂ)) =
      {F : C(OmegaDomain, ℂ) | DifferentiableOn ℂ (fun p ↦ F (chart00Fun p)) affineOmegaSet} ∩
      {F : C(OmegaDomain, ℂ) | DifferentiableOn ℂ (fun p ↦ F (chart11Fun p)) affineOmegaSet} ∩
      {F : C(OmegaDomain, ℂ) | DifferentiableOn ℂ (fun p ↦ F (chart01Fun p)) coeInvOmegaSet} ∩
      {F : C(OmegaDomain, ℂ) | DifferentiableOn ℂ (fun p ↦ F (chart10Fun p)) coeInvOmegaSet} := by
    ext F
    simp only [SetLike.mem_coe, mem_holomorphicFunctionsOmega_iff, isHolomorphicOmega_iff_charts,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  rw [heq]
  exact (((hclose isOpen_affineOmegaSet continuousOn_chart00Fun).inter
      (hclose isOpen_affineOmegaSet continuousOn_chart11Fun)).inter
      (hclose isOpen_coeInvOmegaSet continuousOn_chart01Fun)).inter
      (hclose isOpen_coeInvOmegaSet continuousOn_chart10Fun)

/-- `holomorphicFunctionsOmega` inherits a Fr\'echet space structure over `ℂ` as a closed
subspace of `C(OmegaDomain, ℂ)`. -/
instance instIsFrechetSpaceHolomorphicOmega : IsFrechetSpace ℂ holomorphicFunctionsOmega :=
  IsFrechetSpace.submodule_of_isClosed (S := holomorphicFunctionsOmega.toSubmodule)
    isClosed_holomorphicFunctionsOmega

private lemma coe_finset_sum_holomorphic {ι : Type*} (f : ι → holomorphicFunctionsOmega)
    (s : Finset ι) :
    ((∑ i ∈ s, f i : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) =
      ∑ i ∈ s, (f i : C(OmegaDomain, ℂ)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg ((f a : C(OmegaDomain, ℂ)) + ·) ih

/-- Unconditional convergence of a series `HasSum f F` in `holomorphicFunctionsOmega` is
equivalent to locally uniform convergence of its finite partial sums on `OmegaDomain`. -/
theorem hasSum_holomorphicFunctionsOmega_iff_tendstoLocallyUniformly {ι : Type*}
    (f : ι → holomorphicFunctionsOmega) (F : holomorphicFunctionsOmega) :
    HasSum f F ↔ TendstoLocallyUniformly
      (fun (s : Finset ι) (p : OmegaDomain) ↦ ∑ i ∈ s, ((f i : C(OmegaDomain, ℂ)) p))
      (F : C(OmegaDomain, ℂ)) atTop := by
  have h1 : HasSum f F ↔ Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, (f i : C(OmegaDomain, ℂ)))
      atTop (𝓝 (F : C(OmegaDomain, ℂ))) := by
    rw [HasSum, Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
    simp only [Function.comp_def, coe_finset_sum_holomorphic]
    rfl
  rw [h1, ContinuousMap.tendsto_iff_tendstoLocallyUniformly]
  simp only [ContinuousMap.coe_sum, Finset.sum_apply]

/-- Weierstrass M-test in `holomorphicFunctionsOmega`: if `∑ i, sup_K ‖f i‖ < ∞` on every compact
subset `K ⊆ OmegaDomain`, then `Summable f` in `holomorphicFunctionsOmega`. -/
theorem summable_holomorphicFunctionsOmega_of_norm_le {ι : Type*}
    (f : ι → holomorphicFunctionsOmega)
    (hf : ∀ K : Compacts OmegaDomain,
      ∃ b : ι → ℝ, Summable b ∧
        ∀ i (p : OmegaDomain), p ∈ K → ‖(f i : C(OmegaDomain, ℂ)) p‖ ≤ b i) :
    Summable f := by
  have hsumC : Summable (fun i ↦ (f i : C(OmegaDomain, ℂ))) := by
    refine ContinuousMap.summable_of_locally_summable_norm fun K ↦ ?_
    rcases (K : Set OmegaDomain).eq_empty_or_nonempty with hKe | ⟨p₀, hp₀⟩
    · have hzero : ∀ i, ‖(f i : C(OmegaDomain, ℂ)).restrict K‖ = 0 := fun i ↦ by
        rw [norm_eq_zero]
        ext ⟨p, hp⟩
        exact absurd (hKe ▸ hp) (Set.notMem_empty p)
      simp_rw [hzero]
      exact summable_zero
    · obtain ⟨b, hb, hle⟩ := hf K
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hb
      have hb0 : 0 ≤ b i := (norm_nonneg _).trans (hle i p₀ hp₀)
      rw [ContinuousMap.norm_le _ hb0]
      exact fun p ↦ hle i p.1 p.2
  have hlim : ∑' i, (f i : C(OmegaDomain, ℂ)) ∈
      (holomorphicFunctionsOmega : Set C(OmegaDomain, ℂ)) :=
    isClosed_holomorphicFunctionsOmega.mem_of_tendsto hsumC.hasSum
      (Eventually.of_forall fun s ↦ by
        rw [SetLike.mem_coe, ← coe_finset_sum_holomorphic]
        exact (∑ i ∈ s, f i).2)
  refine ⟨⟨_, hlim⟩, ?_⟩
  rw [HasSum, Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
  have hcoe : (fun s : Finset ι ↦ ((∑ i ∈ s, f i : holomorphicFunctionsOmega) :
      C(OmegaDomain, ℂ))) = fun s : Finset ι ↦ ∑ i ∈ s, (f i : C(OmegaDomain, ℂ)) :=
    funext fun s ↦ coe_finset_sum_holomorphic f s
  simpa only [HasSum, Function.comp_def, hcoe] using hsumC.hasSum

/-! ### 4. Entire coordinate embeddings $\Psi_1, \Psi_2 : \mathbb{C}^2 \to \Omega$ -/

/-- Second coordinate of $\Psi_1(z, w) = (z, w / (1 + z w))$ in `OnePoint ℂ`. -/
def psi1Snd (z w : ℂ) : OnePoint ℂ :=
  by classical exact if 1 + z * w = 0 then (∞ : OnePoint ℂ) else
    ((w / (1 + z * w) : ℂ) : OnePoint ℂ)

theorem psi1Snd_of_ne_zero {z w : ℂ} (h : 1 + z * w ≠ 0) :
    psi1Snd z w = ((w / (1 + z * w) : ℂ) : OnePoint ℂ) := by
  classical
  rw [psi1Snd]
  exact ite_eq_right_iff.mpr fun h' ↦ absurd h' h

theorem psi1Snd_of_eq_zero {z w : ℂ} (h : 1 + z * w = 0) :
    psi1Snd z w = (∞ : OnePoint ℂ) := by
  classical
  rw [psi1Snd]
  exact ite_eq_left_iff.mpr fun h' ↦ absurd h h'

theorem psi1Snd_eq_invChart_symm {z w : ℂ} (hw : w ≠ 0) :
    psi1Snd z w = OnePoint.invChart.symm ((1 + z * w) / w) := by
  by_cases h : 1 + z * w = 0
  · rw [psi1Snd_of_eq_zero h, h, zero_div, OnePoint.invChart_symm_zero]
  · rw [psi1Snd_of_ne_zero h, OnePoint.invChart_symm_of_ne_zero (div_ne_zero h hw), inv_div]

theorem coe_psi1Snd_mem_omegaSet (z w : ℂ) : ((z : OnePoint ℂ), psi1Snd z w) ∈ omegaSet := by
  by_cases h : 1 + z * w = 0
  · have hz : z ≠ 0 := fun hz0 ↦ by simp [hz0] at h
    rw [psi1Snd_of_eq_zero h, mem_omegaSet_coe_infty_iff]
    exact hz
  · rw [psi1Snd_of_ne_zero h, mem_omegaSet_coe_coe_iff]
    intro hmul
    apply h
    have h1 : z * w = 1 + z * w := by
      calc z * w = (z * (w / (1 + z * w))) * (1 + z * w) := by field_simp [h]
        _ = 1 * (1 + z * w) := by rw [hmul]
        _ = 1 + z * w := one_mul _
    have h01 : (1 : ℂ) = 0 := by linear_combination -h1
    exact absurd h01 one_ne_zero

/-- Entire map $\Psi_1(z, w) = (z, w / (1 + z w))$ from $\mathbb{C}^2$ into `OmegaDomain`. -/
def Psi1 (p : ℂ × ℂ) : OmegaDomain :=
  OmegaDomain.mk ((p.1 : OnePoint ℂ), psi1Snd p.1 p.2) (coe_psi1Snd_mem_omegaSet p.1 p.2)

/-- Entire map $\Psi_2(z, w) = (z / (1 + z w), w)$ from $\mathbb{C}^2$ into `OmegaDomain`. -/
def Psi2 (p : ℂ × ℂ) : OmegaDomain :=
  omegaSwap (Psi1 (p.2, p.1))

@[simp] theorem Psi1_apply_of_ne {z w : ℂ} (h : 1 + z * w ≠ 0) :
    Psi1 (z, w) = coeProdOmega z (w / (1 + z * w)) (by
      rw [← mem_omegaSet_coe_coe_iff, ← psi1Snd_of_ne_zero h]
      exact coe_psi1Snd_mem_omegaSet z w) := by
  rw [Psi1]
  exact OmegaDomain.ext (Prod.ext rfl (psi1Snd_of_ne_zero h))

theorem Psi1_zero_right (z : ℂ) :
    Psi1 (z, 0) = coeProdOmega z 0 (by simp) := by
  rw [Psi1_apply_of_ne (by simp)]
  simp

@[simp] theorem Psi2_apply_of_ne {z w : ℂ} (h : 1 + z * w ≠ 0) :
    Psi2 (z, w) = coeProdOmega (z / (1 + z * w)) w (by
      have hwz : 1 + w * z ≠ 0 := by rwa [mul_comm]
      have hdiv : z / (1 + z * w) = z / (1 + w * z) := by rw [mul_comm z w]
      rw [hdiv, ← mem_omegaSet_coe_coe_iff, mem_omegaSet_comm, ← psi1Snd_of_ne_zero hwz]
      exact coe_psi1Snd_mem_omegaSet w z) := by
  have hwz : 1 + w * z ≠ 0 := by rwa [mul_comm]
  rw [Psi2, Psi1_apply_of_ne hwz]
  exact OmegaDomain.ext (by
    simp only [omegaSwap_apply, val_coeProdOmega, fst_coeProdOmega, snd_coeProdOmega,
      mul_comm w z])

/-- `Psi1` is complex-analytic on all of `ℂ × ℂ`. -/
theorem contMDiff_psi1 : ContMDiff 𝓘(ℂ, ℂ × ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω Psi1 := by
  intro p₀
  rw [← OmegaDomain.contMDiffAt_val_comp_iff]
  have hval : OmegaDomain.val ∘ Psi1 =
      fun p : ℂ × ℂ ↦ ((p.1 : OnePoint ℂ), psi1Snd p.1 p.2) := by
    ext p <;> rfl
  rw [hval]
  have hfst : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ω (fun p : ℂ × ℂ ↦ (p.1 : OnePoint ℂ)) p₀ :=
    (OnePoint.contMDiff_coe.comp contDiff_fst.contMDiff).contMDiffAt
  have hsnd : ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ω (fun p : ℂ × ℂ ↦ psi1Snd p.1 p.2) p₀ := by
    by_cases h : 1 + p₀.1 * p₀.2 = 0
    · have hw₀ : p₀.2 ≠ 0 := fun hwz ↦ by simp [hwz] at h
      have ho : IsOpen {p : ℂ × ℂ | p.2 ≠ 0} := isOpen_ne.preimage continuous_snd
      have hcd : ContDiffAt ℂ ω (fun p : ℂ × ℂ ↦ (1 + p.1 * p.2) / p.2) p₀ :=
        (contDiff_const.add (contDiff_fst.mul contDiff_snd)).contDiffAt.div
          contDiff_snd.contDiffAt hw₀
      refine ((OnePoint.contMDiff_invChart_symm.contMDiffAt).comp p₀
        hcd.contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [ho.mem_nhds hw₀] with p hp
      exact psi1Snd_eq_invChart_symm hp
    · have ho : IsOpen {p : ℂ × ℂ | 1 + p.1 * p.2 ≠ 0} :=
        isOpen_ne.preimage (continuous_const.add (continuous_fst.mul continuous_snd))
      have hcd : ContDiffAt ℂ ω (fun p : ℂ × ℂ ↦ p.2 / (1 + p.1 * p.2)) p₀ :=
        contDiff_snd.contDiffAt.div
          (contDiff_const.add (contDiff_fst.mul contDiff_snd)).contDiffAt h
      refine ((OnePoint.contMDiff_coe.contMDiffAt).comp p₀
        hcd.contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [ho.mem_nhds h] with p hp
      exact psi1Snd_of_ne_zero hp
  exact hfst.prodMk hsnd

/-- `Psi2` is complex-analytic on all of `ℂ × ℂ`. -/
theorem contMDiff_psi2 : ContMDiff 𝓘(ℂ, ℂ × ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω Psi2 := by
  have heq : Psi2 = fun p : ℂ × ℂ ↦ omegaSwap (Psi1 (p.2, p.1)) := funext fun p ↦ by rw [Psi2]
  rw [heq]
  exact omegaSwap.contMDiff.comp (contMDiff_psi1.comp (contDiff_snd.prodMk contDiff_fst).contMDiff)

/-- Pulling back `F ∈ holomorphicFunctionsOmega` along `Psi1` yields an entire function on
`ℂ × ℂ`. -/
theorem differentiable_comp_psi1 (F : holomorphicFunctionsOmega) :
    Differentiable ℂ (fun p : ℂ × ℂ ↦ (F : C(OmegaDomain, ℂ)) (Psi1 p)) := by
  rw [← mdifferentiable_iff_differentiable]
  have hF : MDifferentiable (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) (F : C(OmegaDomain, ℂ)) := by
    simpa only [mem_holomorphicFunctionsOmega_iff, isHolomorphicOmega_def] using F.2
  exact hF.comp (contMDiff_psi1.mdifferentiable omega_order_ne_zero)

/-- Pulling back `F ∈ holomorphicFunctionsOmega` along `Psi2` yields an entire function on
`ℂ × ℂ`. -/
theorem differentiable_comp_psi2 (F : holomorphicFunctionsOmega) :
    Differentiable ℂ (fun p : ℂ × ℂ ↦ (F : C(OmegaDomain, ℂ)) (Psi2 p)) := by
  rw [← mdifferentiable_iff_differentiable]
  have hF : MDifferentiable (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) (F : C(OmegaDomain, ℂ)) := by
    simpa only [mem_holomorphicFunctionsOmega_iff, isHolomorphicOmega_def] using F.2
  exact hF.comp (contMDiff_psi2.mdifferentiable omega_order_ne_zero)

/-! ### 5. Identity principles on `OmegaDomain`, `rotDiagonal`, and `diagonal` -/

/-- **Identity principle on open preconnected subsets of `OmegaDomain`**: if `F` is holomorphic on
an open preconnected set `U ⊆ OmegaDomain` and vanishes on a neighborhood of some `p₀ ∈ U`, then
`F` vanishes identically on `U`. -/
theorem eqOn_zero_of_isPreconnected_of_eventuallyEq_zero {F : OmegaDomain → ℂ} {U : Set OmegaDomain}
    (hF : MDifferentiableOn (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) F U) (hUo : IsOpen U) (hUc : IsPreconnected U)
    {p₀ : OmegaDomain} (hp₀ : p₀ ∈ U) (hzero : F =ᶠ[𝓝 p₀] 0) : Set.EqOn F 0 U := by
  let V : Set OmegaDomain := {p ∈ U | F =ᶠ[𝓝 p] 0}
  suffices hsub : U ⊆ V from fun p hp ↦ (hsub hp).2.eq_of_nhds
  have hVo : IsOpen V := hUo.inter isOpen_setOfPred_eventually_nhds
  have hWo : IsOpen (U \ V) := by
    rw [isOpen_iff_mem_nhds]
    intro p ⟨hpU, hpV⟩
    let e := extChartAt (𝓘(ℂ).prod 𝓘(ℂ)) p
    have hpre : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e p) :=
      Filter.inter_mem (extChartAt_target_mem_nhds (I := 𝓘(ℂ).prod 𝓘(ℂ)) p)
        ((continuousAt_extChartAt_symm (I := 𝓘(ℂ).prod 𝓘(ℂ)) p).preimage_mem_nhds
          (by simpa only [e, extChartAt_to_inv] using hUo.mem_nhds hpU))
    obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp hpre
    have hball_diff : DifferentiableOn ℂ (F ∘ e.symm) (ball (e p) r) := by
      intro y hy
      have hyt : y ∈ e.target := (hrsub hy).1
      have hys : e.symm y ∈ (chartAt (ModelProd ℂ ℂ) p).source := by
        rw [← extChartAt_source (𝓘(ℂ).prod 𝓘(ℂ)) p]
        exact e.map_target hyt
      have hyU : e.symm y ∈ U := (hrsub hy).2
      have hmd : MDifferentiableAt (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) F (e.symm y) :=
        hF.mdifferentiableAt (hUo.mem_nhds hyU)
      have hfy : F (e.symm y) ∈ (chartAt ℂ (0 : ℂ)).source := mem_univ _
      rw [mdifferentiableAt_iff_of_mem_source hys hfy,
        ModelWithCorners.Boundaryless.range_eq_univ (I := 𝓘(ℂ).prod 𝓘(ℂ)),
        differentiableWithinAt_univ, e.right_inv hyt] at hmd
      exact hmd.2.differentiableWithinAt
    have hball_an : AnalyticOnNhd ℂ (F ∘ e.symm) (ball (e p) r) :=
      hball_diff.analyticOnNhd_of_finiteDimensional isOpen_ball
    let W : Set OmegaDomain := e.source ∩ e ⁻¹' ball (e p) r
    have hWo_nb : IsOpen W := (continuousOn_extChartAt p).isOpen_inter_preimage
      (isOpen_extChartAt_source p) isOpen_ball
    have hpW : p ∈ W := ⟨mem_extChartAt_source p, mem_ball_self hr⟩
    refine mem_nhds_iff.mpr ⟨W, fun q hqW ↦ ?_, hWo_nb, hpW⟩
    have hq_eq : e.symm (e q) = q := e.left_inv hqW.1
    have hqU : q ∈ U := by
      have hmem := (hrsub hqW.2).2
      rwa [Set.mem_preimage, hq_eq] at hmem
    refine ⟨hqU, fun hqV ↦ hpV ⟨hpU, ?_⟩⟩
    have hFeq : (F ∘ e.symm) =ᶠ[𝓝 (e q)] 0 := by
      have hqt : e q ∈ e.target := e.map_source hqW.1
      have hcont := (continuousOn_extChartAt_symm p).continuousAt
        (extChartAt_target_mem_nhds' (I := 𝓘(ℂ).prod 𝓘(ℂ)) hqt)
      have hqV' : {z | F z = 0} ∈ 𝓝 (e.symm (e q)) := hq_eq.symm ▸ hqV.2
      exact hcont.preimage_mem_nhds hqV'
    have hball_zero : Set.EqOn (F ∘ e.symm) 0 (ball (e p) r) :=
      hball_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (e p) r).isPreconnected hqW.2 hFeq
    filter_upwards [hWo_nb.mem_nhds hpW] with z hzW
    have hz := hball_zero hzW.2
    simp only [Function.comp_apply, Pi.zero_apply] at hz
    rwa [e.left_inv hzW.1] at hz
  have hUV : U ⊆ V ∪ (U \ V) := fun p hp ↦ by
    by_cases hpV : p ∈ V
    · exact Or.inl hpV
    · exact Or.inr ⟨hp, hpV⟩
  exact hUc.subset_left_of_subset_union hVo hWo disjoint_sdiff_self_right hUV ⟨p₀, hp₀, hp₀, hzero⟩

/-- **Identity principle on `OmegaDomain`**: a holomorphic function vanishing on a nonempty open
subset of `OmegaDomain` vanishes identically. -/
theorem eq_zero_of_eventuallyEq_zero_omega (F : holomorphicFunctionsOmega) {p₀ : OmegaDomain}
    (hzero : (F : C(OmegaDomain, ℂ)) =ᶠ[𝓝 p₀] 0) : F = 0 := by
  ext1; ext1 p
  have hF : MDifferentiableOn (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) (F : C(OmegaDomain, ℂ)) univ := by
    have hm : MDifferentiable (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) (F : C(OmegaDomain, ℂ)) := by
      simpa only [mem_holomorphicFunctionsOmega_iff, isHolomorphicOmega_def] using F.2
    exact hm.mdifferentiableOn
  exact eqOn_zero_of_isPreconnected_of_eventuallyEq_zero hF isOpen_univ
    PreconnectedSpace.isPreconnected_univ (mem_univ p₀) hzero (mem_univ p)

private lemma analyticOnNhd_eqOn_zero_ball_of_real {f : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hf : AnalyticOnNhd ℂ f (ball 0 δ)) (hreal : ∀ x : ℝ, ‖x‖ < δ → f (x : ℂ) = 0) :
    Set.EqOn f 0 (ball 0 δ) := by
  refine hf.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball (0 : ℂ) δ).isPreconnected (mem_ball_self hδ) ?_
  rw [Filter.frequently_iff]
  intro s hs
  rw [Metric.mem_nhdsWithin_iff] at hs
  obtain ⟨ε, hε, hεsub⟩ := hs
  let t : ℝ := min ε δ / 2
  have ht0 : 0 < t := half_pos (lt_min hε hδ)
  have htε : t < ε := (half_lt_self (lt_min hε hδ)).trans_le (min_le_left _ _)
  have htδ : t < δ := (half_lt_self (lt_min hε hδ)).trans_le (min_le_right _ _)
  refine ⟨(t : ℂ), hεsub ⟨?_, mem_compl_singleton_iff.mpr (Complex.ofReal_ne_zero.mpr ht0.ne')⟩,
    hreal t (by simpa [Real.norm_of_nonneg ht0.le])⟩
  simpa [Real.norm_of_nonneg ht0.le] using htε

private lemma eq_zero_of_real_slice_linear {F : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) {p₀ : ℂ × ℂ} (hp₀ : p₀ ∈ U)
    (L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ))
    (hslice : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), F (p₀ + L ((q.1 : ℂ), (q.2 : ℂ))) = 0) :
    F =ᶠ[𝓝 p₀] 0 := by
  let Φ : ℂ × ℂ → ℂ × ℂ := fun q ↦ p₀ + L q
  have hΦ_cont : Continuous Φ := continuous_const.add L.continuous
  have hpre : Φ ⁻¹' U ∈ 𝓝 (0 : ℂ × ℂ) :=
    hΦ_cont.continuousAt.preimage_mem_nhds (by simpa [Φ] using hU.mem_nhds hp₀)
  obtain ⟨δ₁, hδ₁, hδ₁U⟩ := Metric.mem_nhds_iff.mp hpre
  obtain ⟨δ₂, hδ₂, hδ₂s⟩ := Metric.mem_nhds_iff.mp hslice
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hg_diff : DifferentiableOn ℂ (fun q ↦ F (Φ q)) (ball (0 : ℂ × ℂ) δ) := by
    have hsub : ball (0 : ℂ × ℂ) δ ⊆ Φ ⁻¹' U := (ball_subset_ball (min_le_left _ _)).trans hδ₁U
    have hΦ_diff : Differentiable ℂ Φ := (differentiable_const p₀).add L.differentiable
    exact hF.comp hΦ_diff.differentiableOn hsub
  have hg_zero : ∀ u ∈ ball (0 : ℂ) δ, ∀ v ∈ ball (0 : ℂ) δ, F (Φ (u, v)) = 0 := by
    have hrow : ∀ y : ℝ, ‖y‖ < δ → ∀ u ∈ ball (0 : ℂ) δ, F (Φ (u, (y : ℂ))) = 0 := by
      intro y hy
      have han : AnalyticOnNhd ℂ (fun u : ℂ ↦ F (Φ (u, (y : ℂ)))) (ball 0 δ) := by
        have hd : DifferentiableOn ℂ (fun u : ℂ ↦ F (Φ (u, (y : ℂ)))) (ball 0 δ) := by
          refine hg_diff.comp (differentiable_id.prodMk (differentiable_const _)).differentiableOn
            fun u hu ↦ ?_
          rw [mem_ball_iff_norm, sub_zero] at hu ⊢
          rw [Prod.norm_def]
          exact max_lt hu (by simpa using hy)
        exact hd.analyticOnNhd_of_finiteDimensional isOpen_ball
      refine analyticOnNhd_eqOn_zero_ball_of_real hδ han fun x hx ↦ ?_
      change F (p₀ + L ((x : ℂ), (y : ℂ))) = 0
      exact hδ₂s (show ((x, y) : ℝ × ℝ) ∈ ball ((0, 0) : ℝ × ℝ) δ₂ by
        simp only [mem_ball_iff_norm, Prod.mk_sub_mk, sub_zero, Prod.norm_def]
        exact max_lt (hx.trans_le (min_le_right _ _)) (hy.trans_le (min_le_right _ _)))
    intro u hu
    have han : AnalyticOnNhd ℂ (fun v : ℂ ↦ F (Φ (u, v))) (ball 0 δ) := by
      have hd : DifferentiableOn ℂ (fun v : ℂ ↦ F (Φ (u, v))) (ball 0 δ) := by
        refine hg_diff.comp ((differentiable_const _).prodMk differentiable_id).differentiableOn
          fun v hv ↦ ?_
        rw [mem_ball_iff_norm, sub_zero] at hu hv ⊢
        rw [Prod.norm_def]
        exact max_lt hu hv
      exact hd.analyticOnNhd_of_finiteDimensional isOpen_ball
    exact analyticOnNhd_eqOn_zero_ball_of_real hδ han (fun y hy ↦ hrow y hy u hu)
  have hcont_inv : Continuous (fun p : ℂ × ℂ ↦ L.symm (p - p₀)) :=
    L.symm.continuous.comp (continuous_id.sub continuous_const)
  have hmem : (fun p : ℂ × ℂ ↦ L.symm (p - p₀)) ⁻¹' ball (0 : ℂ × ℂ) δ ∈ 𝓝 p₀ :=
    hcont_inv.continuousAt.preimage_mem_nhds (by simpa using ball_mem_nhds (0 : ℂ × ℂ) hδ)
  filter_upwards [hmem] with p hp
  rw [mem_preimage, mem_ball_iff_norm, sub_zero, Prod.norm_def, max_lt_iff] at hp
  have hpeq : Φ (L.symm (p - p₀)) = p := by
    simp only [Φ, L.apply_symm_apply, add_sub_cancel]
  change F p = 0
  rw [← hpeq]
  exact hg_zero _ (mem_ball_zero_iff.mpr hp.1) _ (mem_ball_zero_iff.mpr hp.2)

private def rotDiagonalLinearEquiv : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℂ ℂ ℂ + Complex.I • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
      (-ContinuousLinearMap.fst ℂ ℂ ℂ + Complex.I • ContinuousLinearMap.snd ℂ ℂ ℂ))
    (((2 : ℂ)⁻¹ • (ContinuousLinearMap.fst ℂ ℂ ℂ - ContinuousLinearMap.snd ℂ ℂ ℂ)).prod
      ((2 * Complex.I)⁻¹ • (ContinuousLinearMap.fst ℂ ℂ ℂ + ContinuousLinearMap.snd ℂ ℂ ℂ)))
    (fun ⟨u, v⟩ ↦ by
      apply Prod.ext
      · simp only [ContinuousLinearMap.prod_apply, add_apply, sub_apply, neg_apply, smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
        ring
      · simp only [ContinuousLinearMap.prod_apply, add_apply, sub_apply, neg_apply, smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
        field_simp [Complex.I_ne_zero]; ring)
    (fun ⟨a, b⟩ ↦ by
      apply Prod.ext
      · simp only [ContinuousLinearMap.prod_apply, add_apply, sub_apply, neg_apply, smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
        field_simp [Complex.I_ne_zero]; ring
      · simp only [ContinuousLinearMap.prod_apply, add_apply, sub_apply, neg_apply, smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
        field_simp [Complex.I_ne_zero]; ring)

private def diagonalLinearEquiv : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℂ ℂ ℂ + Complex.I • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
      (ContinuousLinearMap.fst ℂ ℂ ℂ - Complex.I • ContinuousLinearMap.snd ℂ ℂ ℂ))
    (((2 : ℂ)⁻¹ • (ContinuousLinearMap.fst ℂ ℂ ℂ + ContinuousLinearMap.snd ℂ ℂ ℂ)).prod
      ((2 * Complex.I)⁻¹ • (ContinuousLinearMap.fst ℂ ℂ ℂ - ContinuousLinearMap.snd ℂ ℂ ℂ)))
    (fun ⟨u, v⟩ ↦ by
      apply Prod.ext
      · simp only [ContinuousLinearMap.prod_apply, add_apply, sub_apply, smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
        ring
      · simp only [ContinuousLinearMap.prod_apply, add_apply, sub_apply, smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
        field_simp [Complex.I_ne_zero]; ring)
    (fun ⟨a, b⟩ ↦ by
      apply Prod.ext
      · simp only [ContinuousLinearMap.prod_apply, add_apply, sub_apply, smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
        field_simp [Complex.I_ne_zero]; ring
      · simp only [ContinuousLinearMap.prod_apply, add_apply, sub_apply, smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
        field_simp [Complex.I_ne_zero]; ring)

/-- **Rotated-diagonal identity principle (Range p. 18)**: if `F : ℂ × ℂ → ℂ` is complex
differentiable on an open set `U` containing `(z₀, -conj z₀)` and vanishes for `(z, -conj z)`
near `z₀`, then `F` vanishes on a neighborhood of `(z₀, -conj z₀)`. -/
theorem eq_zero_of_eqOn_rotDiagonal_nhds {F : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) {z₀ : ℂ} (hz₀ : (z₀, -conj z₀) ∈ U)
    (hrot : ∀ᶠ z in 𝓝 z₀, F (z, -conj z) = 0) :
    F =ᶠ[𝓝 (z₀, -conj z₀)] 0 := by
  refine eq_zero_of_real_slice_linear hU hF hz₀ rotDiagonalLinearEquiv ?_
  let φ : ℝ × ℝ → ℂ := fun q ↦ z₀ + ((q.1 : ℂ) + Complex.I * (q.2 : ℂ))
  have hcont : Continuous φ :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).add
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))
  have h0 : φ (0, 0) = z₀ := by simp [φ]
  have hev : ∀ᶠ q in 𝓝 (0, 0), F (φ q, -conj (φ q)) = 0 :=
    hcont.continuousAt.eventually (by rw [h0]; exact hrot)
  filter_upwards [hev] with ⟨x, y⟩ hxy
  have h1 : (z₀, -conj z₀) + rotDiagonalLinearEquiv ((x : ℂ), (y : ℂ)) =
      (φ (x, y), -conj (φ (x, y))) := by
    apply Prod.ext
    · simp [φ, rotDiagonalLinearEquiv]
    · simp only [φ, Prod.snd_add, rotDiagonalLinearEquiv,
        ContinuousLinearEquiv.equivOfInverse_apply, ContinuousLinearMap.prod_apply, add_apply,
        neg_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
  rwa [h1]

/-- **Half-diagonal identity principle (Range p. 18)**: if `F : ℂ × ℂ → ℂ` is complex
differentiable on an open set `U` containing `(z₀, conj z₀)` and vanishes for `(z, conj z)`
near `z₀`, then `F` vanishes on a neighborhood of `(z₀, conj z₀)`. -/
theorem eq_zero_of_eqOn_diagonal_nhds {F : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) {z₀ : ℂ} (hz₀ : (z₀, conj z₀) ∈ U)
    (hdiag : ∀ᶠ z in 𝓝 z₀, F (z, conj z) = 0) :
    F =ᶠ[𝓝 (z₀, conj z₀)] 0 := by
  refine eq_zero_of_real_slice_linear hU hF hz₀ diagonalLinearEquiv ?_
  let φ : ℝ × ℝ → ℂ := fun q ↦ z₀ + ((q.1 : ℂ) + Complex.I * (q.2 : ℂ))
  have hcont : Continuous φ :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).add
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))
  have h0 : φ (0, 0) = z₀ := by simp [φ]
  have hev : ∀ᶠ q in 𝓝 (0, 0), F (φ q, conj (φ q)) = 0 :=
    hcont.continuousAt.eventually (by rw [h0]; exact hdiag)
  filter_upwards [hev] with ⟨x, y⟩ hxy
  have h1 : (z₀, conj z₀) + diagonalLinearEquiv ((x : ℂ), (y : ℂ)) =
      (φ (x, y), conj (φ (x, y))) := by
    apply Prod.ext
    · simp [φ, diagonalLinearEquiv]
    · simp only [φ, Prod.snd_add, diagonalLinearEquiv,
        ContinuousLinearEquiv.equivOfInverse_apply, ContinuousLinearMap.prod_apply, add_apply,
        sub_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
  rwa [h1]

/-- **Identity principle via the affine chart**: if `F ∈ holomorphicFunctionsOmega` and
`F ∘ chart00Fun =ᶠ[𝓝 (z₀, w₀)] 0` at some `(z₀, w₀) ∈ affineOmegaSet`, then `F = 0`. -/
theorem eq_zero_of_eventuallyEq_zero_chart00 (F : holomorphicFunctionsOmega) {z₀ w₀ : ℂ}
    (hz₀w₀ : (z₀, w₀) ∈ affineOmegaSet)
    (hchart : ((F : C(OmegaDomain, ℂ)) ∘ chart00Fun) =ᶠ[𝓝 (z₀, w₀)] 0) : F = 0 := by
  let p₀ : OmegaDomain := coeProdOmega z₀ w₀ (mem_affineOmegaSet_iff.mp hz₀w₀)
  have hp₀1 : p₀.fst ≠ (∞ : OnePoint ℂ) := by
    change (coeProdOmega z₀ w₀ (mem_affineOmegaSet_iff.mp hz₀w₀)).fst ≠ (∞ : OnePoint ℂ)
    rw [fst_coeProdOmega]
    exact OnePoint.coe_ne_infty z₀
  have hp₀2 : p₀.snd ≠ (∞ : OnePoint ℂ) := by
    change (coeProdOmega z₀ w₀ (mem_affineOmegaSet_iff.mp hz₀w₀)).snd ≠ (∞ : OnePoint ℂ)
    rw [snd_coeProdOmega]
    exact OnePoint.coe_ne_infty w₀
  refine eq_zero_of_eventuallyEq_zero_omega F (p₀ := p₀) ?_
  have hfst_cont : ContinuousAt (fun p : OmegaDomain ↦ OnePoint.affineChart p.fst) p₀ :=
    (OnePoint.affineChart.continuousAt (by simpa using hp₀1)).comp
      OmegaDomain.continuous_fst.continuousAt
  have hsnd_cont : ContinuousAt (fun p : OmegaDomain ↦ OnePoint.affineChart p.snd) p₀ :=
    (OnePoint.affineChart.continuousAt (by simpa using hp₀2)).comp
      OmegaDomain.continuous_snd.continuousAt
  have hcont : ContinuousAt
      (fun p : OmegaDomain ↦ (OnePoint.affineChart p.fst, OnePoint.affineChart p.snd)) p₀ :=
    hfst_cont.prodMk hsnd_cont
  have hev0 : (OnePoint.affineChart p₀.fst, OnePoint.affineChart p₀.snd) = (z₀, w₀) := by
    change (OnePoint.affineChart (coeProdOmega z₀ w₀ (mem_affineOmegaSet_iff.mp hz₀w₀)).fst,
      OnePoint.affineChart (coeProdOmega z₀ w₀ (mem_affineOmegaSet_iff.mp hz₀w₀)).snd) = (z₀, w₀)
    rw [fst_coeProdOmega, snd_coeProdOmega]
    exact Prod.ext (by simp) (by simp)
  have hev1 : ∀ᶠ p in 𝓝 p₀, (F : C(OmegaDomain, ℂ))
      (chart00Fun (OnePoint.affineChart p.fst, OnePoint.affineChart p.snd)) = 0 :=
    hcont.eventually (hev0.symm ▸ hchart)
  have ho1 : IsOpen {p : OmegaDomain | p.fst ≠ (∞ : OnePoint ℂ)} :=
    isOpen_ne.preimage OmegaDomain.continuous_fst
  have ho2 : IsOpen {p : OmegaDomain | p.snd ≠ (∞ : OnePoint ℂ)} :=
    isOpen_ne.preimage OmegaDomain.continuous_snd
  have hmem : {p : OmegaDomain | p.fst ≠ (∞ : OnePoint ℂ)} ∩
      {p : OmegaDomain | p.snd ≠ (∞ : OnePoint ℂ)} ∈ 𝓝 p₀ :=
    (ho1.inter ho2).mem_nhds ⟨hp₀1, hp₀2⟩
  filter_upwards [hev1, hmem] with p hp ⟨hpa, hpb⟩
  have ha : ((OnePoint.affineChart p.fst : ℂ) : OnePoint ℂ) = p.fst := coe_affineChart hpa
  have hb : ((OnePoint.affineChart p.snd : ℂ) : OnePoint ℂ) = p.snd := coe_affineChart hpb
  have hzw : (OnePoint.affineChart p.fst, OnePoint.affineChart p.snd) ∈ affineOmegaSet := by
    rw [mem_affineOmegaSet_iff, ← mem_omegaSet_coe_coe_iff, ha, hb]
    exact p.mem_omegaSet
  have hpeq : chart00Fun (OnePoint.affineChart p.fst, OnePoint.affineChart p.snd) = p := by
    rw [chart00Fun_apply hzw]
    exact OmegaDomain.ext (Prod.ext ha hb)
  simpa [hpeq] using hp

/-- **Identity principle along $\mathrm{L}_{\widehat{\mathbb{C}}}$ (local version)**: if
`F ∈ holomorphicFunctionsOmega` vanishes on a neighborhood of `z₀ : ℂ` along `ellHatC`, then
`F = 0`. -/
theorem eq_zero_of_eqOn_rotDiagonal_nhds_coe (F : holomorphicFunctionsOmega) {z₀ : ℂ}
    (hrot : ∀ᶠ z : ℂ in 𝓝 z₀, (F : C(OmegaDomain, ℂ)) (ellHatC (z : OnePoint ℂ)) = 0) :
    F = 0 := by
  have rot_mem_affine : ∀ z : ℂ, (z, -conj z) ∈ affineOmegaSet := fun z ↦ by
    have hm := (ellHatC (z : OnePoint ℂ)).mem_omegaSet
    rw [val_ellHatC, negConjOnePoint_coe] at hm
    rwa [mem_affineOmegaSet_iff, ← mem_omegaSet_coe_coe_iff]
  have hz₀ : (z₀, -conj z₀) ∈ affineOmegaSet := rot_mem_affine z₀
  refine eq_zero_of_eventuallyEq_zero_chart00 F hz₀ ?_
  refine eq_zero_of_eqOn_rotDiagonal_nhds isOpen_affineOmegaSet
    (F.2.differentiableOn_chart00) hz₀ ?_
  filter_upwards [hrot] with z hz
  have hpt : chart00Fun (z, -conj z) = ellHatC (z : OnePoint ℂ) := by
    rw [chart00Fun_apply (rot_mem_affine z)]
    exact OmegaDomain.ext (by simp only [val_coeProdOmega, val_ellHatC, negConjOnePoint_coe])
  simpa only [Function.comp_apply, hpt] using hz

/-- **Identity principle along $\mathrm{L}_{\widehat{\mathbb{C}}}$**: if
`F ∈ holomorphicFunctionsOmega` vanishes everywhere on `ellHatC`, then `F = 0`. -/
theorem eq_zero_of_eqOn_rotDiagonal (F : holomorphicFunctionsOmega)
    (hrot : ∀ z : OnePoint ℂ, (F : C(OmegaDomain, ℂ)) (ellHatC z) = 0) : F = 0 :=
  eq_zero_of_eqOn_rotDiagonal_nhds_coe F (z₀ := 0) (Eventually.of_forall fun _ ↦ hrot _)

/-- **Identity principle along $\mathrm{L}_{\mathbb{D}}$ (local version)**: if
`F ∈ holomorphicFunctionsOmega` vanishes on a neighborhood of `z₀ : Complex.UnitDisc` along
`ellDisc`, then `F = 0`. -/
theorem eq_zero_of_eqOn_diagonal_nhds_disc (F : holomorphicFunctionsOmega) {z₀ : Complex.UnitDisc}
    (hdiag : ∀ᶠ z in 𝓝 z₀, (F : C(OmegaDomain, ℂ)) (ellDisc z) = 0) : F = 0 := by
  have hz₀ : ((z₀ : ℂ), conj (z₀ : ℂ)) ∈ affineOmegaSet := by
    rw [mem_affineOmegaSet_iff, ← mem_omegaSet_coe_coe_iff]
    exact mem_omegaSet_of_norm_lt_one z₀.norm_lt_one (by simpa using z₀.norm_lt_one)
  refine eq_zero_of_eventuallyEq_zero_chart00 F hz₀ ?_
  refine eq_zero_of_eqOn_diagonal_nhds isOpen_affineOmegaSet
    (F.2.differentiableOn_chart00) hz₀ ?_
  obtain ⟨U, hU_sub, hUo, hz₀U⟩ := mem_nhds_iff.mp hdiag
  have hrange : Set.range ((↑) : Complex.UnitDisc → ℂ) = Metric.ball (0 : ℂ) 1 := by
    ext z
    exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ mem_ball_zero_iff.mpr w.norm_lt_one,
      fun hz ↦ ⟨Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz), rfl⟩⟩
  let e : Topology.IsOpenEmbedding ((↑) : Complex.UnitDisc → ℂ) :=
    Topology.IsOpenEmbedding.mk Complex.UnitDisc.isEmbedding_coe (hrange ▸ Metric.isOpen_ball)
  let V : Set ℂ := ((↑) : Complex.UnitDisc → ℂ) '' U
  have hVo : IsOpen V := e.isOpenMap U hUo
  have hz₀V : (z₀ : ℂ) ∈ V := ⟨z₀, hz₀U, rfl⟩
  filter_upwards [hVo.mem_nhds hz₀V] with z ⟨w, hwU, hwz⟩
  have hw_mem : ((w : ℂ), conj (w : ℂ)) ∈ affineOmegaSet := by
    rw [mem_affineOmegaSet_iff, ← mem_omegaSet_coe_coe_iff]
    exact mem_omegaSet_of_norm_lt_one w.norm_lt_one (by simpa using w.norm_lt_one)
  have hfw : (F : C(OmegaDomain, ℂ)) (ellDisc w) = 0 := hU_sub hwU
  have hpt : chart00Fun ((w : ℂ), conj (w : ℂ)) = ellDisc w := by
    rw [chart00Fun_apply hw_mem]
    exact OmegaDomain.ext (by simp only [val_coeProdOmega, val_ellDisc])
  rw [← hwz]
  simpa only [Function.comp_apply, hpt] using hfw

/-- **Identity principle along $\mathrm{L}_{\mathbb{D}}$**: if `F ∈ holomorphicFunctionsOmega`
vanishes everywhere on `ellDisc`, then `F = 0`. -/
theorem eq_zero_of_eqOn_diagonal (F : holomorphicFunctionsOmega)
    (hdiag : ∀ z : Complex.UnitDisc, (F : C(OmegaDomain, ℂ)) (ellDisc z) = 0) : F = 0 :=
  eq_zero_of_eqOn_diagonal_nhds_disc F (z₀ := 0) (Eventually.of_forall fun _ ↦ hdiag _)

/-- **Identity principle on the affine slice**: if `F ∈ holomorphicFunctionsOmega` vanishes
everywhere on `affineOmegaSet`, then `F = 0`. -/
theorem eq_zero_of_eqOn_affine (F : holomorphicFunctionsOmega)
    (haff : ∀ z w : ℂ, (h : z * w ≠ 1) → (F : C(OmegaDomain, ℂ)) (coeProdOmega z w h) = 0) :
    F = 0 := by
  refine eq_zero_of_eventuallyEq_zero_chart00 F (z₀ := 0) (w₀ := 0) (by simp) ?_
  filter_upwards [isOpen_affineOmegaSet.mem_nhds (by simp : ((0 : ℂ), (0 : ℂ)) ∈ affineOmegaSet)]
    with p hp
  simpa [Function.comp_apply, chart00Fun_apply hp] using haff p.1 p.2 hp

end

end Papers.arxiv_2312_12931

end
