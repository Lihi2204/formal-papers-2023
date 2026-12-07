module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Schaipp, Robert M. Gower, Michael
   Ulbrich, "A Stochastic Proximal Polyak Step Size", arXiv:2301.04935 (v2),
   https://arxiv.org/abs/2301.04935v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.PolyakStepsize
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import PaperLib.Optimization.VariationalAnalysis.ProximalStepSize

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.InnerProductSpace.CompleteSquare

/-!
# Core Definitions, Model Constructions, and Weakly Convex Moreau Calculus for `ProxSPS`

Core mathematical definitions and structural infrastructure for stochastic proximal Polyak step-size
methods on real Hilbert spaces:

* Truncated affine loss model `fModel`, extended-real composite model `psiModel`, and regularity
  predicates `HasLowerBound`, `IsPhiAssum`, and `IsBoundedSubgradOn`.
* Single-step and multi-step `ProxSPS` operators `proxSPSNext` and `proxSPSIter`, unregularized
  step `spsUnregStep` / `spsUnregStepsize`, closed-form quadratic-regularizer step `proxSPSL2Step`
  (`proxSPSL2Tau`, `proxSPSL2TauPlus`), and stochastic gradient updates `sgdNaiveStep` /
  `sgdProxStep`.
* Regularity of `psiModel` and extended-real weakly convex Moreau envelope / proximal calculus
  for `TauCeti.erealCompositeObj f φ` and `TauCeti.compositeObj f φ` with `ρ`-weakly convex `f`
  and `λ`-strongly convex `φ` under `η * (ρ - λ) < 1`.

## Main declarations

* `Papers.arxiv_2301_04935.HasLowerBound`, `Papers.arxiv_2301_04935.IsPhiAssum`,
  `Papers.arxiv_2301_04935.IsBoundedSubgradOn`
* `Papers.arxiv_2301_04935.fModel`, `Papers.arxiv_2301_04935.psiModel`
* `Papers.arxiv_2301_04935.proxSPSNext`, `Papers.arxiv_2301_04935.proxSPSIter`
* `Papers.arxiv_2301_04935.spsUnregStepsize`, `Papers.arxiv_2301_04935.spsUnregStep`,
  `Papers.arxiv_2301_04935.proxSPSL2Tau`, `Papers.arxiv_2301_04935.proxSPSL2TauPlus`,
  `Papers.arxiv_2301_04935.proxSPSL2Step`, `Papers.arxiv_2301_04935.sgdNaiveStep`,
  `Papers.arxiv_2301_04935.sgdProxStep`
* `Papers.arxiv_2301_04935.moreauYosida_compositeEReal_eq_shifted`,
  `Papers.arxiv_2301_04935.proximalOp_compositeEReal_eq_shifted`,
  `Papers.arxiv_2301_04935.hasGradientAt_toReal_moreauYosida_compositeEReal`

## Source correspondence

Fabian Schaipp, Robert M. Gower, and Michael Ulbrich, *"A Stochastic Proximal Polyak Step Size"*,
`arXiv:2301.04935v2`: Section 2 (`assum:lower-bound` and weakly convex Moreau envelope calculus),
Section 3.1 (`alg:sps-unreg`, `eqn:update-sps`), Section 4 (`eqn:model-sps-prox`,
`eqn:prox-sps-update-general`, `alg:proxsps-general`), Section 4.1 (`lem:prox-sps-update`,
`eqn:prox-sps-update-l2`), Section 4.3 (`asum:phi`, `eqn:glob-bounded-grads`), Appendix A.1
(`lem:prox-sps-update-long`, `eqn:compact_update`), and Appendix C (`sec:sgd-equiv`,
`eqn:sgd-naive`, `eqn:sgd-prox`). Composite objectives reuse `TauCeti.erealCompositeObj` and
`TauCeti.compositeObj`.

## Formalization Notes

None.

## Axioms

All results in this module are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2301_04935

noncomputable section

/-! ### Truncated affine model, regularity predicates, and `ProxSPS` updates -/

section CoreDefs

variable {E : Type*}

/-- Uniform samplewise lower bound condition requiring `C s ≤ fLoss y s` for all `s` and `y`. -/
def HasLowerBound {𝒮 : Type*} (fLoss : E → 𝒮 → ℝ) (C : 𝒮 → ℝ) : Prop :=
  ∀ s : 𝒮, ∀ y : E, C s ≤ fLoss y s

/-- Equivalence of `HasLowerBound` with boundedness below and `C s ≤ ⨅ y, fLoss y s` for all `s`. -/
theorem hasLowerBound_iff_bddBelow_le_iInf [Nonempty E] {𝒮 : Type*}
    {fLoss : E → 𝒮 → ℝ} {C : 𝒮 → ℝ} :
    HasLowerBound fLoss C ↔
      ∀ s : 𝒮, BddBelow (Set.range fun y : E ↦ fLoss y s) ∧ C s ≤ ⨅ y : E, fLoss y s := by
  refine ⟨fun h s ↦ ⟨⟨C s, fun _ ⟨y, hy⟩ ↦ hy ▸ h s y⟩, le_ciInf (h s)⟩,
    fun h s y ↦ (h s).2.trans (ciInf_le (h s).1 y)⟩

section NormedDefs

variable [NormedAddCommGroup E]

/-- Adaptive step size for the unregularized stochastic Polyak update, defined as
`TauCeti.spsStepsize 1 α (C s) (fLoss · s) g x`. -/
def spsUnregStepsize {𝒮 : Type*} (fLoss : E → 𝒮 → ℝ) (C : 𝒮 → ℝ) (α : ℝ)
    (x g : E) (s : 𝒮) : ℝ :=
  TauCeti.spsStepsize 1 α (C s) (fun z ↦ fLoss z s) g x

/-- Explicit formula for `spsUnregStepsize`: `0` if `g = 0`, else
`min ((fLoss x s - C s) / ‖g‖ ^ 2) α`. -/
theorem spsUnregStepsize_eq {𝒮 : Type*} (fLoss : E → 𝒮 → ℝ) (C : 𝒮 → ℝ) (α : ℝ)
    (x g : E) (s : 𝒮) :
    spsUnregStepsize fLoss C α x g s =
      by classical exact if g = 0 then 0 else min ((fLoss x s - C s) / ‖g‖ ^ 2) α := by
  classical
  simp [spsUnregStepsize, TauCeti.spsStepsize_def, TauCeti.spsUncappedStepsize_def]

section NormedSpaceDefs

variable [NormedSpace ℝ E]

/-- Unregularized stochastic Polyak step, defined as `TauCeti.spsStep 1 α (C s) (fLoss · s) g x`. -/
def spsUnregStep {𝒮 : Type*} (fLoss : E → 𝒮 → ℝ) (C : 𝒮 → ℝ) (α : ℝ)
    (x g : E) (s : 𝒮) : E :=
  TauCeti.spsStep 1 α (C s) (fun z ↦ fLoss z s) g x

/-- Naive stochastic gradient update `x - β • (g + lam • x)` for quadratic regularization
`(lam / 2) * ‖·‖ ^ 2`. -/
def sgdNaiveStep (lam β : ℝ) (g x : E) : E :=
  x - β • (g + lam • x)

/-- Proximal stochastic gradient update `(1 + α * lam)⁻¹ • (x - α • g)` for quadratic
regularization `(lam / 2) * ‖·‖ ^ 2`. -/
def sgdProxStep (lam α : ℝ) (g x : E) : E :=
  (1 + α * lam)⁻¹ • (x - α • g)

end NormedSpaceDefs

end NormedDefs

section InnerDefs

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Truncated affine model `max (f x + ⟪g, y - x⟫) c` of a scalar function `f` around `x` with
slope `g` and lower bound `c`. -/
def fModel (f : E → ℝ) (g : E) (c : ℝ) (x y : E) : ℝ :=
  max (f x + ⟪g, y - x⟫) c

/-- Defining formula for `fModel`. -/
theorem fModel_def (f : E → ℝ) (g : E) (c : ℝ) (x y : E) :
    fModel f g c x y = max (f x + ⟪g, y - x⟫) c := rfl

/-- Extended-real composite model `(fModel f g c x y : EReal) + φ y` adding regularizer `φ` to the
truncated affine model `fModel`. -/
def psiModel (f : E → ℝ) (g : E) (c : ℝ) (φ : E → EReal) (x y : E) : EReal :=
  (fModel f g c x y : EReal) + φ y

/-- Defining formula for `psiModel`. -/
theorem psiModel_def (f : E → ℝ) (g : E) (c : ℝ) (φ : E → EReal) (x y : E) :
    psiModel f g c φ x y = (fModel f g c x y : EReal) + φ y := rfl

/-- Regularizer hypothesis requiring `0 ≤ lam` together with properness, lower semicontinuity, and
`lam`-strong convexity of `φ : E → EReal`. -/
def IsPhiAssum (lam : ℝ) (φ : E → EReal) : Prop :=
  0 ≤ lam ∧ VariationalAnalysis.IsProperPotential φ ∧ LowerSemicontinuous φ ∧
    VariationalAnalysis.IsStronglyConvexWith lam φ

/-- Logical characterization of `IsPhiAssum`. -/
@[simp] theorem isPhiAssum_iff {lam : ℝ} {φ : E → EReal} :
    IsPhiAssum lam φ ↔
      0 ≤ lam ∧ VariationalAnalysis.IsProperPotential φ ∧ LowerSemicontinuous φ ∧
        VariationalAnalysis.IsStronglyConvexWith lam φ :=
  Iff.rfl

/-- Nonnegativity of the strong convexity parameter in `IsPhiAssum`. -/
theorem IsPhiAssum.nonneg {lam : ℝ} {φ : E → EReal} (hφ : IsPhiAssum lam φ) : 0 ≤ lam := hφ.1

/-- Properness of `φ` from `IsPhiAssum`. -/
theorem IsPhiAssum.isProper {lam : ℝ} {φ : E → EReal} (hφ : IsPhiAssum lam φ) :
    VariationalAnalysis.IsProperPotential φ := hφ.2.1

/-- Lower semicontinuity of `φ` from `IsPhiAssum`. -/
theorem IsPhiAssum.lsc {lam : ℝ} {φ : E → EReal} (hφ : IsPhiAssum lam φ) :
    LowerSemicontinuous φ := hφ.2.2.1

/-- Strong convexity of `φ` from `IsPhiAssum`. -/
theorem IsPhiAssum.isStronglyConvex {lam : ℝ} {φ : E → EReal} (hφ : IsPhiAssum lam φ) :
    VariationalAnalysis.IsStronglyConvexWith lam φ := hφ.2.2.2

/-- Convexity of the real epigraph of `φ` from `IsPhiAssum`. -/
theorem IsPhiAssum.convex_epigraph {lam : ℝ} {φ : E → EReal} (hφ : IsPhiAssum lam φ) :
    Convex ℝ {q : E × ℝ | φ q.1 ≤ q.2} :=
  hφ.isStronglyConvex.convex_epigraph hφ.nonneg

/-- Uniform samplewise norm bound `‖g‖ ≤ G s` (with `0 ≤ G s`) on all Clarke subgradients `g` of
`fLoss · s` over points `x ∈ U`. -/
def IsBoundedSubgradOn [CompleteSpace E] {𝒮 : Type*} (fLoss : E → 𝒮 → ℝ) (U : Set E)
    (G : 𝒮 → ℝ) : Prop :=
  (∀ s : 𝒮, 0 ≤ G s) ∧
    ∀ s : 𝒮, ∀ x ∈ U, ∀ g ∈ NonsmoothOptimization.clarkeGradSet (fun z ↦ fLoss z s) x,
      ‖g‖ ≤ G s

/-- Single-step stochastic proximal Polyak update, realized as the proximal operator of
`psiModel (fLoss · s) (gSel x s) (C s) φ x` at `x` with step parameter `α`. -/
def proxSPSNext {𝒮 : Type*} (fLoss : E → 𝒮 → ℝ) (gSel : E → 𝒮 → E) (C : 𝒮 → ℝ)
    (φ : E → EReal) (α : ℝ) (x : E) (s : 𝒮) : E :=
  VariationalAnalysis.proximalOp
    (psiModel (fun z ↦ fLoss z s) (gSel x s) (C s) φ x) (Real.toNNReal α) x

/-- Defining formula for `proxSPSNext`. -/
theorem proxSPSNext_def {𝒮 : Type*} (fLoss : E → 𝒮 → ℝ) (gSel : E → 𝒮 → E) (C : 𝒮 → ℝ)
    (φ : E → EReal) (α : ℝ) (x : E) (s : 𝒮) :
    proxSPSNext fLoss gSel C φ α x s =
      VariationalAnalysis.proximalOp
        (psiModel (fun z ↦ fLoss z s) (gSel x s) (C s) φ x) (Real.toNNReal α) x := rfl

/-- Iterate sequence generated by `proxSPSNext` starting at `x₀` along sample sequence `sSeq` and
step parameters `α`. -/
def proxSPSIter {𝒮 : Type*} (fLoss : E → 𝒮 → ℝ) (gSel : E → 𝒮 → E) (C : 𝒮 → ℝ)
    (φ : E → EReal) (α : ℕ → ℝ) (x₀ : E) (sSeq : ℕ → 𝒮) : ℕ → E
  | 0 => x₀
  | k + 1 => proxSPSNext fLoss gSel C φ (α k) (proxSPSIter fLoss gSel C φ α x₀ sSeq k) (sSeq k)

/-- Initial iterate `proxSPSIter ... 0 = x₀`. -/
@[simp] theorem proxSPSIter_zero {𝒮 : Type*} (fLoss : E → 𝒮 → ℝ) (gSel : E → 𝒮 → E)
    (C : 𝒮 → ℝ) (φ : E → EReal) (α : ℕ → ℝ) (x₀ : E) (sSeq : ℕ → 𝒮) :
    proxSPSIter fLoss gSel C φ α x₀ sSeq 0 = x₀ := rfl

/-- Recursive step `proxSPSIter ... (k + 1) = proxSPSNext ... (proxSPSIter ... k) (sSeq k)`. -/
@[simp] theorem proxSPSIter_succ {𝒮 : Type*} (fLoss : E → 𝒮 → ℝ) (gSel : E → 𝒮 → E)
    (C : 𝒮 → ℝ) (φ : E → EReal) (α : ℕ → ℝ) (x₀ : E) (sSeq : ℕ → 𝒮) (k : ℕ) :
    proxSPSIter fLoss gSel C φ α x₀ sSeq (k + 1) =
      proxSPSNext fLoss gSel C φ (α k)
        (proxSPSIter fLoss gSel C φ α x₀ sSeq k) (sSeq k) := rfl

/-- Signed adaptive step parameter for quadratic regularization `(lam / 2) * ‖·‖ ^ 2`, equal to
`0` if `g = 0` and `min α (((1 + α * lam) * (fx - c) - α * lam * ⟪g, x⟫) / ‖g‖ ^ 2)` otherwise. -/
def proxSPSL2Tau (lam α fx c : ℝ) (g x : E) : ℝ := by
  classical
  exact if g = 0 then 0
    else min α (((1 + α * lam) * (fx - c) - α * lam * ⟪g, x⟫) / ‖g‖ ^ 2)

/-- Nonnegative adaptive step parameter for quadratic regularization `(lam / 2) * ‖·‖ ^ 2`, equal
to `0` if `g = 0` and `min α (max (((1 + α * lam) * (fx - c) - α * lam * ⟪g, x⟫) / ‖g‖ ^ 2) 0)`
otherwise. -/
def proxSPSL2TauPlus (lam α fx c : ℝ) (g x : E) : ℝ := by
  classical
  exact if g = 0 then 0
    else min α (max (((1 + α * lam) * (fx - c) - α * lam * ⟪g, x⟫) / ‖g‖ ^ 2) 0)

/-- Closed-form stochastic proximal Polyak update `(1 + α * lam)⁻¹ • (x - τ⁺ • g)` for quadratic
regularization `(lam / 2) * ‖·‖ ^ 2`. -/
def proxSPSL2Step (lam α fx c : ℝ) (g x : E) : E :=
  (1 + α * lam)⁻¹ • (x - proxSPSL2TauPlus lam α fx c g x • g)

end InnerDefs

end CoreDefs

/-! ### Regularity of `fModel`, `psiModel`, and `TauCeti.erealCompositeObj` -/

section ModelRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `y ↦ fModel f g c x y` is continuous. -/
theorem continuous_fModel (f : E → ℝ) (g : E) (c : ℝ) (x : E) :
    Continuous (fModel f g c x) := by
  unfold fModel
  fun_prop

/-- `y ↦ fModel f g c x y` is globally convex on `E`. -/
theorem convexOn_fModel (f : E → ℝ) (g : E) (c : ℝ) (x : E) :
    ConvexOn ℝ univ (fModel f g c x) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  simp only [fModel_def, smul_eq_mul, max_le_iff]
  have hlin : a • y₁ + b • y₂ - x = a • (y₁ - x) + b • (y₂ - x) := by
    calc a • y₁ + b • y₂ - x = a • y₁ + b • y₂ - (a + b) • x := by rw [hab, one_smul]
      _ = a • (y₁ - x) + b • (y₂ - x) := by module
  rw [hlin, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  refine ⟨?_, ?_⟩
  · have hm₁ : f x + ⟪g, y₁ - x⟫ ≤ max (f x + ⟪g, y₁ - x⟫) c := le_max_left _ _
    have hm₂ : f x + ⟪g, y₂ - x⟫ ≤ max (f x + ⟪g, y₂ - x⟫) c := le_max_left _ _
    calc f x + (a * ⟪g, y₁ - x⟫ + b * ⟪g, y₂ - x⟫)
        = a * (f x + ⟪g, y₁ - x⟫) + b * (f x + ⟪g, y₂ - x⟫) := by linear_combination -(f x) * hab
      _ ≤ a * max (f x + ⟪g, y₁ - x⟫) c + b * max (f x + ⟪g, y₂ - x⟫) c := by gcongr
  · have hm₁ : c ≤ max (f x + ⟪g, y₁ - x⟫) c := le_max_right _ _
    have hm₂ : c ≤ max (f x + ⟪g, y₂ - x⟫) c := le_max_right _ _
    calc c = a * c + b * c := by linear_combination -c * hab
      _ ≤ a * max (f x + ⟪g, y₁ - x⟫) c + b * max (f x + ⟪g, y₂ - x⟫) c := by gcongr

end ModelRegularity

section LscCoeAdd

variable {E : Type*} [TopologicalSpace E]

/-- Adding a real-valued continuous function on the left preserves `LowerSemicontinuous` of an
`EReal`-valued function that never takes `⊥`. -/
theorem lowerSemicontinuous_coe_add {h : E → ℝ} {φ : E → EReal} (hh : Continuous h)
    (hφ_lsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥) :
    LowerSemicontinuous (fun z ↦ (h z : EReal) + φ z) := by
  intro x a ha
  rcases eq_or_ne a ⊤ with rfl | ha_top
  · exact absurd ha not_top_lt
  rcases eq_or_ne a ⊥ with rfl | ha_bot
  · refine Eventually.of_forall fun z ↦ ?_
    exact lt_of_lt_of_le (bot_lt_iff_ne_bot.2 (EReal.add_ne_bot_iff.2
      ⟨EReal.coe_ne_bot _, hbot z⟩)) le_rfl
  set r : ℝ := a.toReal
  have har : (r : EReal) = a := EReal.coe_toReal ha_top ha_bot
  have ha' : (r : EReal) < (h x : EReal) + φ x := har ▸ ha
  rcases eq_or_ne (φ x) ⊤ with hφx | hφx
  · have hφ_lt : ((r - h x + 1 : ℝ) : EReal) < φ x := by
      rw [hφx]; exact EReal.coe_lt_top _
    have hφ_ev : ∀ᶠ y in 𝓝 x, ((r - h x + 1 : ℝ) : EReal) < φ y := hφ_lsc x _ hφ_lt
    have hh_ev : ∀ᶠ y in 𝓝 x, h x - 1 < h y :=
      hh.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by linarith))
    filter_upwards [hφ_ev, hh_ev] with y hyφ hyh
    rw [← har]
    have hybot : φ y ≠ ⊥ := hbot y
    rcases eq_or_ne (φ y) ⊤ with hy_top | hy_top
    · rw [hy_top, EReal.coe_add_top]; exact EReal.coe_lt_top _
    · have hyφ_real : r - h x + 1 < (φ y).toReal :=
        EReal.coe_lt_coe_iff.1 (lt_of_lt_of_eq hyφ (EReal.coe_toReal hy_top hybot).symm)
      rw [← EReal.coe_toReal hy_top hybot, ← EReal.coe_add]
      exact EReal.coe_lt_coe_iff.2 (by linarith)
  · have hφx_real : r < h x + (φ x).toReal := by
      rw [← EReal.coe_toReal hφx (hbot x), ← EReal.coe_add] at ha'
      exact EReal.coe_lt_coe_iff.1 ha'
    set ε : ℝ := (h x + (φ x).toReal - r) / 3
    have hε : 0 < ε := by positivity
    have hh_ev : ∀ᶠ y in 𝓝 x, h x - ε < h y :=
      hh.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by linarith))
    have hφ_lt : (((φ x).toReal - ε : ℝ) : EReal) < φ x :=
      (EReal.coe_lt_coe_iff.2 (by linarith)).trans_eq (EReal.coe_toReal hφx (hbot x))
    have hφ_ev : ∀ᶠ y in 𝓝 x, (((φ x).toReal - ε : ℝ) : EReal) < φ y := hφ_lsc x _ hφ_lt
    filter_upwards [hh_ev, hφ_ev] with y hyh hyφ
    rw [← har]
    rcases eq_or_ne (φ y) ⊤ with hy_top | hy_top
    · rw [hy_top, EReal.coe_add_top]; exact EReal.coe_lt_top _
    · have hyφ_real : (φ x).toReal - ε < (φ y).toReal :=
        EReal.coe_lt_coe_iff.1 (lt_of_lt_of_eq hyφ (EReal.coe_toReal hy_top (hbot y)).symm)
      rw [← EReal.coe_toReal hy_top (hbot y), ← EReal.coe_add]
      exact EReal.coe_lt_coe_iff.2 (by dsimp only [ε] at *; linarith)

end LscCoeAdd

section ModelRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Adding a globally convex real-valued function to a `γ`-strongly convex extended-real
function preserves `IsStronglyConvexWith γ`. -/
theorem isStronglyConvexWith_coe_add {γ : ℝ} {h : E → ℝ} {φ : E → EReal}
    (hh : ConvexOn ℝ univ h) (hφ : VariationalAnalysis.IsStronglyConvexWith γ φ)
    (hbot : ∀ z, φ z ≠ ⊥) :
    VariationalAnalysis.IsStronglyConvexWith γ (fun z ↦ (h z : EReal) + φ z) := by
  rw [VariationalAnalysis.isStronglyConvexWith_iff] at hφ ⊢
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hp hq ⊢
  have hshift (z : E) (r : ℝ)
      (hz : (h z : EReal) + φ z - (((γ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) ≤ r) :
      φ z - (((γ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) ≤ ((r - h z : ℝ) : EReal) := by
    rcases eq_or_ne (φ z) ⊤ with hzt | hzt
    · rw [hzt, EReal.coe_add_top, EReal.top_sub_coe] at hz
      exact absurd (top_le_iff.1 hz) (EReal.coe_ne_top _)
    · rw [← EReal.coe_toReal hzt (hbot z), ← EReal.coe_add, ← EReal.coe_sub,
        EReal.coe_le_coe_iff] at hz
      rw [← EReal.coe_toReal hzt (hbot z), ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
  have hcomb := hφ (x := (p.1, p.2 - h p.1)) (y := (q.1, q.2 - h q.1))
    (hshift p.1 p.2 hp) (hshift q.1 q.2 hq) ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hcomb
  have hhm : h (a • p.1 + b • q.1) ≤ a * h p.1 + b * h q.1 := by
    simpa [smul_eq_mul] using hh.2 (mem_univ p.1) (mem_univ q.1) ha hb hab
  set m := a • p.1 + b • q.1
  rcases eq_or_ne (φ m) ⊤ with hmt | hmt
  · rw [hmt, EReal.top_sub_coe] at hcomb
    exact absurd (top_le_iff.1 hcomb) (EReal.coe_ne_top _)
  · rw [← EReal.coe_toReal hmt (hbot m), ← EReal.coe_sub, EReal.coe_le_coe_iff] at hcomb
    rw [← EReal.coe_toReal hmt (hbot m), ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith

/-- `psiModel f g c φ x` is proper whenever `φ` is proper. -/
theorem isProperPotential_psiModel {f : E → ℝ} {g : E} {c : ℝ} {φ : E → EReal}
    (hφ : VariationalAnalysis.IsProperPotential φ) (x : E) :
    VariationalAnalysis.IsProperPotential (psiModel f g c φ x) :=
  ⟨fun z ↦ by
    unfold psiModel
    exact EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hφ.ne_bot z⟩,
   let ⟨z₀, hz₀⟩ := hφ.exists_ne_top
   ⟨z₀, by unfold psiModel; exact EReal.add_ne_top (EReal.coe_ne_top _) hz₀⟩⟩

/-- `psiModel f g c φ x` is lower semicontinuous under `IsPhiAssum lam φ`. -/
theorem lowerSemicontinuous_psiModel {lam : ℝ} {f : E → ℝ} {g : E} {c : ℝ} {φ : E → EReal}
    (hφ : IsPhiAssum lam φ) (x : E) :
    LowerSemicontinuous (psiModel f g c φ x) :=
  lowerSemicontinuous_coe_add (continuous_fModel f g c x) hφ.lsc hφ.isProper.ne_bot

/-- `psiModel f g c φ x` is `λ`-strongly convex under `IsPhiAssum lam φ`. -/
theorem isStronglyConvexWith_psiModel {lam : ℝ} {f : E → ℝ} {g : E} {c : ℝ} {φ : E → EReal}
    (hφ : IsPhiAssum lam φ) (x : E) :
    VariationalAnalysis.IsStronglyConvexWith lam (psiModel f g c φ x) :=
  isStronglyConvexWith_coe_add (convexOn_fModel f g c x) hφ.isStronglyConvex hφ.isProper.ne_bot

/-- `psiModel f g c φ x` has convex real epigraph under `IsPhiAssum lam φ`. -/
theorem convex_epigraph_psiModel {lam : ℝ} {f : E → ℝ} {g : E} {c : ℝ} {φ : E → EReal}
    (hφ : IsPhiAssum lam φ) (x : E) :
    Convex ℝ {q : E × ℝ | psiModel f g c φ x q.1 ≤ q.2} :=
  (isStronglyConvexWith_psiModel hφ x).convex_epigraph hφ.nonneg

/-- For `α > 0` and `IsPhiAssum lam φ`, `φ (proxSPSNext ... α x s) ≠ ⊤` and `≠ ⊥`. -/
theorem apply_proxSPSNext_ne_top {𝒮 : Type*} {lam : ℝ} (fLoss : E → 𝒮 → ℝ)
    (gSel : E → 𝒮 → E) (C : 𝒮 → ℝ) {φ : E → EReal} (hφ : IsPhiAssum lam φ)
    {α : ℝ} (hα : 0 < α) (x : E) (s : 𝒮) [CompleteSpace E] :
    φ (proxSPSNext fLoss gSel C φ α x s) ≠ ⊤ := by
  have hτ : 0 < Real.toNNReal α := Real.toNNReal_pos.2 hα
  have htop := VariationalAnalysis.apply_proximalOp_ne_top
    (φ := psiModel (fun z ↦ fLoss z s) (gSel x s) (C s) φ x)
    (isProperPotential_psiModel hφ.isProper x)
    (convex_epigraph_psiModel hφ x) (lowerSemicontinuous_psiModel hφ x) hτ x
  intro hbot
  apply htop
  rw [psiModel_def, ← proxSPSNext_def, hbot, EReal.coe_add_top]

/-- Under `IsPhiAssum lam φ` and `0 < α`, `ψ_x(x⁺; s)` satisfies the `λ`-strongly convex
proximal optimality inequality against every `y` with `φ y ≠ ⊤`. -/
theorem toReal_psiModel_proxSPSNext_add_le {𝒮 : Type*} {lam : ℝ} (fLoss : E → 𝒮 → ℝ)
    (gSel : E → 𝒮 → E) (C : 𝒮 → ℝ) {φ : E → EReal} (hφ : IsPhiAssum lam φ)
    {α : ℝ} (hα : 0 < α) (x : E) (s : 𝒮) {y : E} (hy : φ y ≠ ⊤) [CompleteSpace E] :
    (psiModel (fun z ↦ fLoss z s) (gSel x s) (C s) φ x
        (proxSPSNext fLoss gSel C φ α x s)).toReal +
      α⁻¹ * ⟪x - proxSPSNext fLoss gSel C φ α x s, y - proxSPSNext fLoss gSel C φ α x s⟫ +
      (lam / 2) * ‖y - proxSPSNext fLoss gSel C φ α x s‖ ^ 2 ≤
    (psiModel (fun z ↦ fLoss z s) (gSel x s) (C s) φ x y).toReal := by
  have hτ : 0 < Real.toNNReal α := Real.toNNReal_pos.2 hα
  have hτ_coe : (Real.toNNReal α : ℝ) = α := Real.coe_toNNReal α hα.le
  have hy' : psiModel (fun z ↦ fLoss z s) (gSel x s) (C s) φ x y ≠ ⊤ := by
    unfold psiModel
    exact EReal.add_ne_top (EReal.coe_ne_top _) hy
  have hineq := VariationalAnalysis.toReal_proximalOp_add_le_toReal
    (isProperPotential_psiModel hφ.isProper x)
    (isStronglyConvexWith_psiModel hφ x) hφ.nonneg (lowerSemicontinuous_psiModel hφ x) hτ x hy'
  rwa [hτ_coe] at hineq

end ModelRegularity

/-! ### Weakly convex extended-real Moreau envelope and proximal calculus -/

section WeaklyConvexCompositeMoreau

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `TauCeti.erealCompositeObj f φ` is `(λ - ρ)`-strongly convex when `f` is `ρ`-weakly convex and
`φ` is `λ`-strongly convex with `φ ≠ ⊥`. -/
theorem isStronglyConvexWith_compositeEReal {ρ lam : ℝ} {f : E → ℝ} {φ : E → EReal}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ f)
    (hφ : VariationalAnalysis.IsStronglyConvexWith lam φ)
    (hbot : ∀ z, φ z ≠ ⊥) :
    VariationalAnalysis.IsStronglyConvexWith (lam - ρ) (TauCeti.erealCompositeObj f φ) := by
  rw [VariationalAnalysis.isStronglyConvexWith_iff] at hφ ⊢
  rw [NonsmoothOptimization.isWeaklyConvex_iff] at hf
  have hshifted :
      {p : E × ℝ |
        TauCeti.erealCompositeObj f φ p.1 - (((lam - ρ) / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} =
        {p : E × ℝ |
          ((f p.1 + (ρ / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal) +
            (φ p.1 - (((lam / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal)) ≤ p.2} := by
    ext ⟨z, r⟩
    simp only [Set.mem_ofPred_eq, TauCeti.erealCompositeObj_def]
    rcases eq_or_ne (φ z) ⊤ with hzt | hzt
    · rw [hzt, EReal.coe_add_top, EReal.top_sub_coe, EReal.top_sub_coe, EReal.coe_add_top]
    · rw [← EReal.coe_toReal hzt (hbot z), ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub,
        ← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      constructor <;> intro h <;> linarith
  rw [hshifted]
  have hφ0 : VariationalAnalysis.IsStronglyConvexWith 0
      (fun z ↦ φ z - (((lam / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) := by
    rw [VariationalAnalysis.isStronglyConvexWith_zero_iff]
    exact hφ
  have hbot' : ∀ z, φ z - (((lam / 2) * ‖z‖ ^ 2 : ℝ) : EReal) ≠ ⊥ := fun z ↦ by
    rcases eq_or_ne (φ z) ⊤ with hzt | hzt
    · rw [hzt, EReal.top_sub_coe]; exact ne_of_gt bot_lt_top
    · rw [← EReal.coe_toReal hzt (hbot z), ← EReal.coe_sub]; exact EReal.coe_ne_bot _
  have hcomb := isStronglyConvexWith_coe_add (γ := 0) hf hφ0 hbot'
  rwa [VariationalAnalysis.isStronglyConvexWith_zero_iff] at hcomb

end WeaklyConvexCompositeMoreau

/-- Quadratic shift modulus `κ := max 0 (ρ - λ)` making
`(TauCeti.erealCompositeObj f φ)(z) + (κ / 2)‖z‖²` convex. -/
def shiftMod (ρ lam : ℝ) : ℝ := max 0 (ρ - lam)

/-- Defining formula for `shiftMod`. -/
theorem shiftMod_def (ρ lam : ℝ) : shiftMod ρ lam = max 0 (ρ - lam) := rfl

private lemma shiftMod_pos_cond {ρ lam η : ℝ} (hcond : η * (ρ - lam) < 1) :
    0 < 1 - shiftMod ρ lam * η := by
  unfold shiftMod
  rcases le_total 0 (ρ - lam) with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

section ShiftedCompositeBasic

variable {E : Type*} [NormedAddCommGroup E]

/-- Shifted composite extended-real potential `z ↦ (f z + (κ / 2)‖z‖² : EReal) + φ z`. -/
def shiftedComposite (κ : ℝ) (f : E → ℝ) (φ : E → EReal) (z : E) : EReal :=
  ((f z + (κ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) + φ z

/-- Defining formula for `shiftedComposite`. -/
theorem shiftedComposite_def (κ : ℝ) (f : E → ℝ) (φ : E → EReal) (z : E) :
    shiftedComposite κ f φ z = ((f z + (κ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) + φ z := rfl

private lemma shiftedComposite_eq_compositeEReal_add (κ : ℝ) (f : E → ℝ) (φ : E → EReal)
    (hbot : ∀ z, φ z ≠ ⊥) (z : E) :
    shiftedComposite κ f φ z =
      TauCeti.erealCompositeObj f φ z + (((κ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) := by
  rw [shiftedComposite_def, TauCeti.erealCompositeObj_def]
  rcases eq_or_ne (φ z) ⊤ with hzt | hzt
  · rw [hzt, EReal.coe_add_top, EReal.coe_add_top, EReal.top_add_coe]
  · rw [← EReal.coe_toReal hzt (hbot z), ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_eq_coe_iff]
    ring

private lemma shiftedComposite_isProper (κ : ℝ) (f : E → ℝ) {φ : E → EReal}
    (hφ : VariationalAnalysis.IsProperPotential φ) :
    VariationalAnalysis.IsProperPotential (shiftedComposite κ f φ) :=
  ⟨fun z ↦ EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hφ.ne_bot z⟩,
   let ⟨z₀, hz₀⟩ := hφ.exists_ne_top
   ⟨z₀, EReal.add_ne_top (EReal.coe_ne_top _) hz₀⟩⟩

end ShiftedCompositeBasic

section WeaklyConvexCompositeMoreau

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma shiftedComposite_convex {ρ lam : ℝ} {f : E → ℝ} {φ : E → EReal}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) (hφ : IsPhiAssum lam φ) :
    Convex ℝ {q : E × ℝ | shiftedComposite (shiftMod ρ lam) f φ q.1 ≤ q.2} := by
  have hstr := (isStronglyConvexWith_compositeEReal hf hφ.isStronglyConvex
    hφ.isProper.ne_bot).mono (ε₁ := -shiftMod ρ lam)
    (by unfold shiftMod; linarith [le_max_right (0 : ℝ) (ρ - lam)])
  rw [VariationalAnalysis.isStronglyConvexWith_iff] at hstr
  have heq :
      {q : E × ℝ | shiftedComposite (shiftMod ρ lam) f φ q.1 ≤ q.2} =
        {p : E × ℝ |
          TauCeti.erealCompositeObj f φ p.1 -
            (((-shiftMod ρ lam) / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := by
    ext ⟨z, r⟩
    have hbot : ∀ w, φ w ≠ ⊥ := hφ.isProper.ne_bot
    simp only [Set.mem_ofPred_eq]
    rw [shiftedComposite_eq_compositeEReal_add _ f φ hbot z, TauCeti.erealCompositeObj_def]
    rcases eq_or_ne (φ z) ⊤ with hzt | hzt
    · rw [hzt, EReal.coe_add_top, EReal.top_add_coe, EReal.top_sub_coe]
    · rw [← EReal.coe_toReal hzt (hbot z), ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub,
        EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      constructor <;> intro h <;> linarith
  rwa [heq]

private lemma shiftedComposite_lsc {κ lam : ℝ} {f : E → ℝ} {φ : E → EReal}
    (hf_cont : Continuous f) (hφ : IsPhiAssum lam φ) :
    LowerSemicontinuous (shiftedComposite κ f φ) :=
  lowerSemicontinuous_coe_add (hf_cont.add (continuous_const.mul (continuous_norm.pow 2)))
    hφ.lsc hφ.isProper.ne_bot

private lemma penalized_compositeEReal_eq_shifted {κ : ℝ} {f : E → ℝ} {φ : E → EReal}
    {η : ℝ≥0} (hη : 0 < η) (hκη : 0 < 1 - κ * (η : ℝ)) (hbot : ∀ z, φ z ≠ ⊥) (x z : E) :
    TauCeti.erealCompositeObj f φ z + (edist x z ^ 2 / (2 * (η : ℝ≥0∞)) : ℝ≥0∞) =
      shiftedComposite κ f φ z +
        (edist ((1 - κ * (η : ℝ))⁻¹ • x) z ^ 2 /
          (2 * ((Real.toNNReal ((η : ℝ) / (1 - κ * (η : ℝ))) : ℝ≥0) : ℝ≥0∞)) : ℝ≥0∞) -
        ((κ / (2 * (1 - κ * (η : ℝ))) * ‖x‖ ^ 2 : ℝ) : EReal) := by
  have hη' : (0 : ℝ) < η := NNReal.coe_pos.2 hη
  set α : ℝ := 1 - κ * (η : ℝ)
  set σ : ℝ≥0 := Real.toNNReal ((η : ℝ) / α)
  have hσ : 0 < σ := Real.toNNReal_pos.2 (div_pos hη' hκη)
  have hσ_coe : (σ : ℝ) = (η : ℝ) / α := Real.coe_toNNReal _ (div_pos hη' hκη).le
  set x' : E := α⁻¹ • x
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hη,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hσ, dist_eq_norm, dist_eq_norm]
  rcases eq_or_ne (φ z) ⊤ with hzt | hzt
  · rw [TauCeti.erealCompositeObj_def, shiftedComposite_def, hzt, EReal.coe_add_top,
      EReal.top_add_coe, EReal.coe_add_top, EReal.top_add_coe, EReal.top_sub_coe]
  · rw [TauCeti.erealCompositeObj_def, shiftedComposite_eq_compositeEReal_add κ f φ hbot z,
      TauCeti.erealCompositeObj_def, ← EReal.coe_toReal hzt (hbot z), ← EReal.coe_add,
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    have hsum_eq : -(κ / 2) + (2 * (η : ℝ))⁻¹ = α / (2 * η) := by
      dsimp only [α]; field_simp; ring
    have hcs := TauCeti.mul_norm_sq_add_mul_norm_sub_sq (a := -(κ / 2)) (b := (2 * (η : ℝ))⁻¹)
      (hsum_eq ▸ div_ne_zero hκη.ne' (by positivity)) x z
    rw [show (2 * (η : ℝ))⁻¹ / (-(κ / 2) + (2 * (η : ℝ))⁻¹) = α⁻¹ by
        rw [hsum_eq]; field_simp,
      show -(κ / 2) * (2 * (η : ℝ))⁻¹ / (-(κ / 2) + (2 * (η : ℝ))⁻¹) =
        -(κ / (2 * α)) by rw [hsum_eq]; field_simp,
      show -(κ / 2) + (2 * (η : ℝ))⁻¹ = (2 * (σ : ℝ))⁻¹ by
        rw [hσ_coe, hsum_eq]; field_simp,
      norm_sub_rev z x'] at hcs
    linarith [show (2 * (σ : ℝ))⁻¹ * ‖x' - z‖ ^ 2 = ‖x' - z‖ ^ 2 / (2 * (σ : ℝ)) by ring,
      show (2 * (η : ℝ))⁻¹ * ‖x - z‖ ^ 2 = ‖x - z‖ ^ 2 / (2 * (η : ℝ)) by ring]

/-- Equivalence between `TauCeti.moreauYosida (TauCeti.erealCompositeObj f φ) η x` and the shifted
convex Moreau envelope when `0 < η` and `η * (ρ - λ) < 1`. -/
theorem moreauYosida_compositeEReal_eq_shifted {ρ lam : ℝ} {f : E → ℝ} {φ : E → EReal}
    (hbot : ∀ z, φ z ≠ ⊥) {η : ℝ≥0} (hη : 0 < η) (hcond : (η : ℝ) * (ρ - lam) < 1) (x : E) :
    TauCeti.moreauYosida (TauCeti.erealCompositeObj f φ) η x =
      TauCeti.moreauYosida (shiftedComposite (shiftMod ρ lam) f φ)
        (Real.toNNReal ((η : ℝ) / (1 - shiftMod ρ lam * (η : ℝ))))
        ((1 - shiftMod ρ lam * (η : ℝ))⁻¹ • x) -
        ((shiftMod ρ lam / (2 * (1 - shiftMod ρ lam * (η : ℝ))) * ‖x‖ ^ 2 : ℝ) : EReal) := by
  set κ := shiftMod ρ lam
  have hκη : 0 < 1 - κ * (η : ℝ) := shiftMod_pos_cond hcond
  set ψs := shiftedComposite κ f φ
  set σ : ℝ≥0 := Real.toNNReal ((η : ℝ) / (1 - κ * (η : ℝ)))
  set x' : E := (1 - κ * (η : ℝ))⁻¹ • x
  set c : ℝ := κ / (2 * (1 - κ * (η : ℝ))) * ‖x‖ ^ 2
  rw [TauCeti.moreauYosida_eq_iInf, TauCeti.moreauYosida_eq_iInf]
  refine le_antisymm ?_ (le_iInf fun z ↦ ?_)
  · have hle_iInf :
        (⨅ w : E,
          TauCeti.erealCompositeObj f φ w + (edist x w ^ 2 / (2 * (η : ℝ≥0∞)) : ℝ≥0∞)) +
            (c : EReal) ≤
          ⨅ w : E, ψs w + (edist x' w ^ 2 / (2 * (σ : ℝ≥0∞)) : ℝ≥0∞) := le_iInf fun z ↦ by
      have hle := iInf_le
        (fun w : E ↦
          TauCeti.erealCompositeObj f φ w + (edist x w ^ 2 / (2 * (η : ℝ≥0∞)) : ℝ≥0∞)) z
      rw [penalized_compositeEReal_eq_shifted hη hκη hbot x z] at hle
      exact (add_le_add_left hle (c : EReal)).trans_eq EReal.sub_add_cancel
    have hsub := EReal.sub_le_sub hle_iInf (le_refl (c : EReal))
    rwa [show ∀ a : EReal, a + (c : EReal) - (c : EReal) = a from fun a ↦ by
      rw [sub_eq_add_neg, add_assoc, ← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel,
        EReal.coe_zero, add_zero]] at hsub
  · rw [penalized_compositeEReal_eq_shifted hη hκη hbot x z]
    exact EReal.sub_le_sub
      (iInf_le (fun w : E ↦ ψs w + (edist x' w ^ 2 / (2 * (σ : ℝ≥0∞)) : ℝ≥0∞)) z) le_rfl

/-- Resolvent equivalence between `TauCeti.erealCompositeObj f φ` and the shifted convex
objective. -/
theorem moreauYosidaResolvent_compositeEReal_eq_shifted {ρ lam : ℝ} {f : E → ℝ} {φ : E → EReal}
    (hbot : ∀ z, φ z ≠ ⊥) {η : ℝ≥0} (hη : 0 < η) (hcond : (η : ℝ) * (ρ - lam) < 1) (x : E) :
    TauCeti.moreauYosidaResolvent (TauCeti.erealCompositeObj f φ) η x =
      TauCeti.moreauYosidaResolvent (shiftedComposite (shiftMod ρ lam) f φ)
        (Real.toNNReal ((η : ℝ) / (1 - shiftMod ρ lam * (η : ℝ))))
        ((1 - shiftMod ρ lam * (η : ℝ))⁻¹ • x) := by
  set κ := shiftMod ρ lam
  have hκη : 0 < 1 - κ * (η : ℝ) := shiftMod_pos_cond hcond
  set c : ℝ := κ / (2 * (1 - κ * (η : ℝ))) * ‖x‖ ^ 2
  ext p
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn,
    TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
  refine forall_congr' fun z ↦ ?_
  rw [penalized_compositeEReal_eq_shifted hη hκη hbot x p,
    penalized_compositeEReal_eq_shifted hη hκη hbot x z]
  exact ⟨fun h ↦ by
      have h' := add_le_add_left h (c : EReal)
      rwa [EReal.sub_add_cancel, EReal.sub_add_cancel] at h',
    fun h ↦ EReal.sub_le_sub h le_rfl⟩

section HilbertWeakMoreau

variable [CompleteSpace E]

/-- On a Hilbert space, the proximal operator of `TauCeti.erealCompositeObj f φ` equals the convex
shifted proximal operator whenever `0 < η` and `η * (ρ - λ) < 1`. -/
theorem proximalOp_compositeEReal_eq_shifted {ρ lam : ℝ} {f : E → ℝ} {φ : E → EReal}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) (hf_cont : Continuous f)
    (hφ : IsPhiAssum lam φ) {η : ℝ≥0} (hη : 0 < η) (hcond : (η : ℝ) * (ρ - lam) < 1) (x : E) :
    VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj f φ) η x =
      VariationalAnalysis.proximalOp (shiftedComposite (shiftMod ρ lam) f φ)
        (Real.toNNReal ((η : ℝ) / (1 - shiftMod ρ lam * (η : ℝ))))
        ((1 - shiftMod ρ lam * (η : ℝ))⁻¹ • x) := by
  have hκη : 0 < 1 - shiftMod ρ lam * (η : ℝ) := shiftMod_pos_cond hcond
  have hσ : 0 < Real.toNNReal ((η : ℝ) / (1 - shiftMod ρ lam * (η : ℝ))) :=
    Real.toNNReal_pos.2 (div_pos (NNReal.coe_pos.2 hη) hκη)
  have hres := moreauYosidaResolvent_compositeEReal_eq_shifted (f := f)
    hφ.isProper.ne_bot hη hcond x
  have hsing := VariationalAnalysis.moreauYosidaResolvent_eq_singleton_proximalOp
    (shiftedComposite_isProper (shiftMod ρ lam) f hφ.isProper) (shiftedComposite_convex hf hφ)
    (shiftedComposite_lsc hf_cont hφ) hσ ((1 - shiftMod ρ lam * (η : ℝ))⁻¹ • x)
  exact VariationalAnalysis.proximalOp_eq_of_moreauYosidaResolvent_eq_singleton (hres.trans hsing)

/-- `proximalOp (TauCeti.erealCompositeObj f φ) η x` lies in `TauCeti.moreauYosidaResolvent` under
weak convexity and `η * (ρ - λ) < 1`. -/
theorem proximalOp_compositeEReal_mem_resolvent {ρ lam : ℝ} {f : E → ℝ} {φ : E → EReal}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) (hf_cont : Continuous f)
    (hφ : IsPhiAssum lam φ) {η : ℝ≥0} (hη : 0 < η) (hcond : (η : ℝ) * (ρ - lam) < 1) (x : E) :
    VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj f φ) η x ∈
      TauCeti.moreauYosidaResolvent (TauCeti.erealCompositeObj f φ) η x := by
  have hκη : 0 < 1 - shiftMod ρ lam * (η : ℝ) := shiftMod_pos_cond hcond
  have hσ : 0 < Real.toNNReal ((η : ℝ) / (1 - shiftMod ρ lam * (η : ℝ))) :=
    Real.toNNReal_pos.2 (div_pos (NNReal.coe_pos.2 hη) hκη)
  rw [proximalOp_compositeEReal_eq_shifted hf hf_cont hφ hη hcond x,
    moreauYosidaResolvent_compositeEReal_eq_shifted (f := f) hφ.isProper.ne_bot hη hcond x]
  exact VariationalAnalysis.proximalOp_mem_moreauYosidaResolvent
    (shiftedComposite_isProper (shiftMod ρ lam) f hφ.isProper) (shiftedComposite_convex hf hφ)
    (shiftedComposite_lsc hf_cont hφ) hσ ((1 - shiftMod ρ lam * (η : ℝ))⁻¹ • x)

/-- At `p = proximalOp (TauCeti.erealCompositeObj f φ) η x`, `φ p ≠ ⊤`. -/
theorem apply_phi_proximalOp_compositeEReal_ne_top {ρ lam : ℝ} {f : E → ℝ} {φ : E → EReal}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) (hf_cont : Continuous f)
    (hφ : IsPhiAssum lam φ) {η : ℝ≥0} (hη : 0 < η) (hcond : (η : ℝ) * (ρ - lam) < 1) (x : E) :
    φ (VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj f φ) η x) ≠ ⊤ := by
  have hκη : 0 < 1 - shiftMod ρ lam * (η : ℝ) := shiftMod_pos_cond hcond
  have hσ : 0 < Real.toNNReal ((η : ℝ) / (1 - shiftMod ρ lam * (η : ℝ))) :=
    Real.toNNReal_pos.2 (div_pos (NNReal.coe_pos.2 hη) hκη)
  have htop := VariationalAnalysis.apply_proximalOp_ne_top
    (shiftedComposite_isProper (shiftMod ρ lam) f hφ.isProper) (shiftedComposite_convex hf hφ)
    (shiftedComposite_lsc hf_cont hφ) hσ ((1 - shiftMod ρ lam * (η : ℝ))⁻¹ • x)
  rw [← proximalOp_compositeEReal_eq_shifted hf hf_cont hφ hη hcond x] at htop
  intro hφt
  apply htop
  rw [shiftedComposite_def, hφt, EReal.coe_add_top]

/-- Exact real-valued attainment of the weakly convex Moreau envelope of
`TauCeti.erealCompositeObj f φ` at its proximal point. -/
theorem toReal_moreauYosida_compositeEReal_eq {ρ lam : ℝ} {f : E → ℝ} {φ : E → EReal}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) (hf_cont : Continuous f)
    (hφ : IsPhiAssum lam φ) {η : ℝ≥0} (hη : 0 < η) (hcond : (η : ℝ) * (ρ - lam) < 1) (x : E) :
    (TauCeti.moreauYosida (TauCeti.erealCompositeObj f φ) η x).toReal =
      TauCeti.compositeObj f φ
          (VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj f φ) η x) +
        ‖x - VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj f φ) η x‖ ^ 2 /
          (2 * (η : ℝ)) := by
  set p := VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj f φ) η x
  have hp := (TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida.1
    (proximalOp_compositeEReal_mem_resolvent hf hf_cont hφ hη hcond x)).2
  have hφt := apply_phi_proximalOp_compositeEReal_ne_top hf hf_cont hφ hη hcond x
  have hφb := hφ.isProper.ne_bot p
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hη, dist_eq_norm] at hp
  rw [← hp, TauCeti.erealCompositeObj_def, ← EReal.coe_toReal hφt hφb, ← EReal.coe_add,
    ← EReal.coe_add, EReal.toReal_coe, TauCeti.compositeObj_def]

/-- Upper bound for the weakly convex Moreau envelope at any `y` with `φ y ≠ ⊤`. -/
theorem toReal_moreauYosida_compositeEReal_le {ρ lam : ℝ} {f : E → ℝ} {φ : E → EReal}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) (hf_cont : Continuous f)
    (hφ : IsPhiAssum lam φ) {η : ℝ≥0} (hη : 0 < η) (hcond : (η : ℝ) * (ρ - lam) < 1)
    (x y : E) (hy : φ y ≠ ⊤) :
    (TauCeti.moreauYosida (TauCeti.erealCompositeObj f φ) η x).toReal ≤
      TauCeti.compositeObj f φ y + ‖x - y‖ ^ 2 / (2 * (η : ℝ)) := by
  set p := VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj f φ) η x
  have hres := proximalOp_compositeEReal_mem_resolvent hf hf_cont hφ hη hcond x
  have hmin := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hη hres y
  have hp_t := apply_phi_proximalOp_compositeEReal_ne_top hf hf_cont hφ hη hcond x
  have hp_b := hφ.isProper.ne_bot p
  have hy_b := hφ.isProper.ne_bot y
  simp only [dist_eq_norm] at hmin
  rw [TauCeti.erealCompositeObj_def, ← EReal.coe_toReal hp_t hp_b, ← EReal.coe_add,
    ← EReal.coe_add, TauCeti.erealCompositeObj_def, ← EReal.coe_toReal hy hy_b, ← EReal.coe_add,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin
  rw [toReal_moreauYosida_compositeEReal_eq hf hf_cont hφ hη hcond x, TauCeti.compositeObj_def,
    TauCeti.compositeObj_def]
  exact hmin.trans_eq (by ring)

/-- Minimality inequality for `x̂ = proximalOp (TauCeti.erealCompositeObj f φ) η x`:
`TauCeti.compositeObj f φ x̂ + ‖x - x̂‖ ^ 2 / (2 * η) ≤
  TauCeti.compositeObj f φ y + ‖x - y‖ ^ 2 / (2 * η)` whenever `φ y ≠ ⊤`. -/
theorem compositeReal_proximalOp_add_le {ρ lam : ℝ} {f : E → ℝ} {φ : E → EReal}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) (hf_cont : Continuous f)
    (hφ : IsPhiAssum lam φ) {η : ℝ≥0} (hη : 0 < η) (hcond : (η : ℝ) * (ρ - lam) < 1)
    (x y : E) (hy : φ y ≠ ⊤) :
    TauCeti.compositeObj f φ
          (VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj f φ) η x) +
        ‖x - VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj f φ) η x‖ ^ 2 /
          (2 * (η : ℝ)) ≤
      TauCeti.compositeObj f φ y + ‖x - y‖ ^ 2 / (2 * (η : ℝ)) := by
  rw [← toReal_moreauYosida_compositeEReal_eq hf hf_cont hφ hη hcond x]
  exact toReal_moreauYosida_compositeEReal_le hf hf_cont hφ hη hcond x y hy

/-- Global lower bound preservation for the weakly convex Moreau envelope. -/
theorem le_toReal_moreauYosida_compositeEReal {ρ lam m : ℝ} {f : E → ℝ} {φ : E → EReal}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) (hf_cont : Continuous f)
    (hφ : IsPhiAssum lam φ) {η : ℝ≥0} (hη : 0 < η) (hcond : (η : ℝ) * (ρ - lam) < 1)
    (hm : ∀ z : E, φ z ≠ ⊤ → m ≤ TauCeti.compositeObj f φ z) (x : E) :
    m ≤ (TauCeti.moreauYosida (TauCeti.erealCompositeObj f φ) η x).toReal := by
  rw [toReal_moreauYosida_compositeEReal_eq hf hf_cont hφ hη hcond x]
  have hp_t := apply_phi_proximalOp_compositeEReal_ne_top hf hf_cont hφ hη hcond x
  linarith [hm _ hp_t,
    show 0 ≤
        ‖x - VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj f φ) η x‖ ^ 2 /
          (2 * (η : ℝ))
      by positivity]

/-- Fréchet differentiability and gradient formula for the weakly convex composite Moreau envelope
`(TauCeti.moreauYosida (TauCeti.erealCompositeObj f φ) η ·).toReal` when `0 < η` and
`η * (ρ - λ) < 1`. -/
theorem hasGradientAt_toReal_moreauYosida_compositeEReal {ρ lam : ℝ} {f : E → ℝ} {φ : E → EReal}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) (hf_cont : Continuous f)
    (hφ : IsPhiAssum lam φ) {η : ℝ≥0} (hη : 0 < η) (hcond : (η : ℝ) * (ρ - lam) < 1) (x : E) :
    HasGradientAt
      (fun z ↦ (TauCeti.moreauYosida (TauCeti.erealCompositeObj f φ) η z).toReal)
      ((η : ℝ)⁻¹ • (x - VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj f φ) η x))
      x := by
  have hη' : (0 : ℝ) < η := NNReal.coe_pos.2 hη
  set κ : ℝ := shiftMod ρ lam
  have hκη : 0 < 1 - κ * (η : ℝ) := shiftMod_pos_cond hcond
  set α : ℝ := 1 - κ * (η : ℝ)
  set σ : ℝ≥0 := Real.toNNReal ((η : ℝ) / α)
  have hσ : 0 < σ := Real.toNNReal_pos.2 (div_pos hη' hκη)
  have hσ_coe : (σ : ℝ) = (η : ℝ) / α := Real.coe_toNNReal _ (div_pos hη' hκη).le
  set ψs : E → EReal := shiftedComposite κ f φ
  have hψs_prop := shiftedComposite_isProper κ f hφ.isProper
  have hψs_conv := shiftedComposite_convex hf hφ
  have hψs_lsc := shiftedComposite_lsc (κ := κ) hf_cont hφ
  have hev : ∀ y : E,
      (TauCeti.moreauYosida (TauCeti.erealCompositeObj f φ) η y).toReal =
        (TauCeti.moreauYosida ψs σ (α⁻¹ • y)).toReal - (κ / (2 * α)) * ‖y‖ ^ 2 := fun y ↦ by
    have hmy := moreauYosida_compositeEReal_eq_shifted (f := f) hφ.isProper.ne_bot hη hcond y
    have htop := VariationalAnalysis.moreauYosida_ne_top hψs_prop hσ (α⁻¹ • y)
    have hbot := VariationalAnalysis.moreauYosida_ne_bot hψs_prop hψs_conv hψs_lsc hσ (α⁻¹ • y)
    have hr := EReal.coe_toReal htop hbot
    have hmy' : TauCeti.moreauYosida (TauCeti.erealCompositeObj f φ) η y =
        ((TauCeti.moreauYosida ψs σ (α⁻¹ • y)).toReal - (κ / (2 * α)) * ‖y‖ ^ 2 : ℝ) := by
      calc TauCeti.moreauYosida (TauCeti.erealCompositeObj f φ) η y
          = TauCeti.moreauYosida ψs σ (α⁻¹ • y) - ((κ / (2 * α)) * ‖y‖ ^ 2 : ℝ) := hmy
        _ = ((TauCeti.moreauYosida ψs σ (α⁻¹ • y)).toReal : EReal) -
              ((κ / (2 * α)) * ‖y‖ ^ 2 : ℝ) := by rw [hr]
        _ = _ := (EReal.coe_sub _ _).symm
    rw [hmy', EReal.toReal_coe]
  have hcomp := (VariationalAnalysis.hasGradientAt_toReal_moreauYosida hψs_prop hψs_conv hψs_lsc
    hσ (α⁻¹ • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul α⁻¹)
  have hquad : HasFDerivAt (fun y : E ↦ (κ / (2 * α)) * ‖y‖ ^ 2)
      (InnerProductSpace.toDual ℝ E ((κ / α) • x)) x := by
    have h1 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (κ / (2 * α))
    refine h1.congr_fderiv ?_
    ext d
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
    simp only [nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply]
    field_simp
  rw [show (fun z ↦ (TauCeti.moreauYosida (TauCeti.erealCompositeObj f φ) η z).toReal) =
      ((fun z ↦ (TauCeti.moreauYosida ψs σ z).toReal) ∘ (α⁻¹ • ·)) -
        (fun y : E ↦ (κ / (2 * α)) * ‖y‖ ^ 2) from funext hev,
    hasGradientAt_iff_hasFDerivAt]
  refine (hcomp.sub hquad).congr_fderiv ?_
  rw [proximalOp_compositeEReal_eq_shifted hf hf_cont hφ hη hcond x]
  set p := VariationalAnalysis.proximalOp ψs σ (α⁻¹ • x)
  ext d
  simp only [sub_apply, ContinuousLinearMap.comp_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
    InnerProductSpace.toDual_apply_apply, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left]
  have hα_ne : α ≠ 0 := hκη.ne'
  have hη_ne : (η : ℝ) ≠ 0 := hη'.ne'
  rw [hσ_coe, inv_div]
  dsimp only [α] at hα_ne ⊢
  field_simp
  ring

/-- Pointwise gradient formula `∇ env^η_ψ(x) = η⁻¹ • (x - prox_{η ψ}(x))` for
`ψ = TauCeti.erealCompositeObj f φ`. -/
theorem gradient_toReal_moreauYosida_compositeEReal {ρ lam : ℝ} {f : E → ℝ} {φ : E → EReal}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) (hf_cont : Continuous f)
    (hφ : IsPhiAssum lam φ) {η : ℝ≥0} (hη : 0 < η) (hcond : (η : ℝ) * (ρ - lam) < 1) (x : E) :
    gradient (fun z ↦ (TauCeti.moreauYosida (TauCeti.erealCompositeObj f φ) η z).toReal) x =
      (η : ℝ)⁻¹ • (x - VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj f φ) η x) :=
  (hasGradientAt_toReal_moreauYosida_compositeEReal hf hf_cont hφ hη hcond x).gradient

/-- Norm identity `‖x - prox_{η ψ}(x)‖ = η * ‖∇ env^η_ψ(x)‖` for
`ψ = TauCeti.erealCompositeObj f φ`. -/
theorem norm_sub_proximalOp_compositeEReal_eq {ρ lam : ℝ} {f : E → ℝ} {φ : E → EReal}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) (hf_cont : Continuous f)
    (hφ : IsPhiAssum lam φ) {η : ℝ≥0} (hη : 0 < η) (hcond : (η : ℝ) * (ρ - lam) < 1) (x : E) :
    ‖x - VariationalAnalysis.proximalOp (TauCeti.erealCompositeObj f φ) η x‖ =
      (η : ℝ) *
        ‖gradient
          (fun z ↦ (TauCeti.moreauYosida (TauCeti.erealCompositeObj f φ) η z).toReal) x‖ := by
  have hη_pos : (0 : ℝ) < η := NNReal.coe_pos.2 hη
  rw [gradient_toReal_moreauYosida_compositeEReal hf hf_cont hφ hη hcond x, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hη_pos.le), ← mul_assoc, mul_inv_cancel₀ hη_pos.ne',
    one_mul]

end HilbertWeakMoreau

end WeaklyConvexCompositeMoreau

end

end Papers.arxiv_2301_04935

end
