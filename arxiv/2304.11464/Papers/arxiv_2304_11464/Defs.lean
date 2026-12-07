module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassaan Hashmi, Spyridon Pougkakiotis,
   Dionysios S. Kalogerias, "Model-Free Learning of Two-Stage Beamformers for Passive IRS-Aided
   Network Design", arXiv:2304.11464 (v2), https://arxiv.org/abs/2304.11464. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonsmoothOptimization.CompositeWeakMoreau
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Core Definitions for Two-Stage Passive IRS-Aided Beamforming and ZoSGA

Core mathematical definitions and basic structural lemmas for the two-stage stochastic program
(2SP) / (SSP) / (FSP), Wirtinger cogradient pairing and compositional gradient, zeroth-order
Gaussian channel gradient approximations, the ZoSGA algorithm trajectory, regularity assumptions
(literal Assumption A, repaired `AssumptionAExtended` and `AssumptionAZO`, and oracle assumption
`AssumptionB`), convergence constants, and the MISO downlink sumrate maximization case study
(including the corrected and source-sign second-stage Lagrangians). All results use standard Lean
axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_11464

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Two-Stage Stochastic Program and Moreau Envelope -/

section TwoStageProblem

variable {S M_U : ℕ} {Ξ Ω : Type*}

/-- Deterministic second-stage objective `G(W, θ, w₀) = F(W, H θ w₀)` for beamformer `W`,
IRS parameter `θ`, and channel realization `w₀`. -/
def secondStageObj (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω) (W : EuclideanSpace ℂ (Fin M_U)) : ℝ :=
  F W (H θ w₀)

/-- Definitional unfolding of `secondStageObj`. -/
theorem secondStageObj_def (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω) (W : EuclideanSpace ℂ (Fin M_U)) :
    secondStageObj F H θ w₀ W = F W (H θ w₀) := by rw [secondStageObj]

/-- Evaluation lemma for `secondStageObj`. -/
@[simp, grind =] theorem secondStageObj_apply
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω) (W : EuclideanSpace ℂ (Fin M_U)) :
    secondStageObj F H θ w₀ W = F W (H θ w₀) := by rw [secondStageObj]

/-- Optimal value `sup_{W ∈ Wset} F(W, H θ w₀)` of the deterministic second-stage problem. -/
def secondStageVal (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (Wset : Set (EuclideanSpace ℂ (Fin M_U)))
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω) : ℝ :=
  sSup ((fun W ↦ F W (H θ w₀)) '' Wset)

/-- Definitional unfolding of `secondStageVal`. -/
theorem secondStageVal_def (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (Wset : Set (EuclideanSpace ℂ (Fin M_U)))
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω) :
    secondStageVal F Wset H θ w₀ = sSup ((fun W ↦ F W (H θ w₀)) '' Wset) := by
  rw [secondStageVal]

/-- Evaluation lemma for `secondStageVal`. -/
@[simp, grind =] theorem secondStageVal_apply
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (Wset : Set (EuclideanSpace ℂ (Fin M_U)))
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω) :
    secondStageVal F Wset H θ w₀ = sSup ((fun W ↦ F W (H θ w₀)) '' Wset) := by
  rw [secondStageVal]

/-- Set of optimal second-stage beamformers `argmax_{W ∈ Wset} F(W, H θ w₀)`. -/
def secondStageArgmax (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (Wset : Set (EuclideanSpace ℂ (Fin M_U)))
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω) : Set (EuclideanSpace ℂ (Fin M_U)) :=
  {W ∈ Wset | IsMaxOn (fun W' ↦ F W' (H θ w₀)) Wset W}

/-- Definitional unfolding of `secondStageArgmax`. -/
theorem secondStageArgmax_def
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (Wset : Set (EuclideanSpace ℂ (Fin M_U)))
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω) :
    secondStageArgmax F Wset H θ w₀ =
      {W ∈ Wset | IsMaxOn (fun W' ↦ F W' (H θ w₀)) Wset W} := by rw [secondStageArgmax]

/-- Membership characterization for `secondStageArgmax`. -/
@[simp, grind =] theorem mem_secondStageArgmax_iff
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {θ : EuclideanSpace ℝ (Fin S)} {w₀ : Ω} {W : EuclideanSpace ℂ (Fin M_U)} :
    W ∈ secondStageArgmax F Wset H θ w₀ ↔
      W ∈ Wset ∧ IsMaxOn (fun W' ↦ F W' (H θ w₀)) Wset W := by
  rw [secondStageArgmax_def, mem_sep_iff]

/-- Any second-stage maximizer attains `secondStageVal`. -/
theorem secondStageVal_eq_of_mem_argmax
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {θ : EuclideanSpace ℝ (Fin S)} {w₀ : Ω} {W : EuclideanSpace ℂ (Fin M_U)}
    (hW : W ∈ secondStageArgmax F Wset H θ w₀) :
    F W (H θ w₀) = secondStageVal F Wset H θ w₀ := by
  rw [mem_secondStageArgmax_iff] at hW
  rw [secondStageVal_def]
  have hmem : F W (H θ w₀) ∈ (fun W' ↦ F W' (H θ w₀)) '' Wset := ⟨W, hW.1, rfl⟩
  have hbdd : BddAbove ((fun W' ↦ F W' (H θ w₀)) '' Wset) :=
    ⟨F W (H θ w₀), Set.forall_mem_image.2 hW.2⟩
  exact le_antisymm (le_csSup hbdd hmem)
    (csSup_le ⟨F W (H θ w₀), hmem⟩ (Set.forall_mem_image.2 hW.2))

/-- On a nonempty compact constraint set `Wset`, any continuous utility attains its second-stage
maximum. -/
theorem secondStageArgmax_nonempty
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {θ : EuclideanSpace ℝ (Fin S)} {w₀ : Ω}
    (hne : Wset.Nonempty) (hcomp : IsCompact Wset)
    (hcont : ContinuousOn (fun W ↦ F W (H θ w₀)) Wset) :
    (secondStageArgmax F Wset H θ w₀).Nonempty :=
  hcomp.exists_isMaxOn hne hcont

/-- First-stage expected utility `f(θ) = E[sup_{W ∈ Wset} F(W, H θ (ω ξ))]`. -/
def firstStageObj [MeasurableSpace Ξ] (P : Measure Ξ) (ω : Ξ → Ω)
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (Wset : Set (EuclideanSpace ℂ (Fin M_U)))
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (θ : EuclideanSpace ℝ (Fin S)) : ℝ :=
  ∫ ξ, secondStageVal F Wset H θ (ω ξ) ∂P

/-- Definitional unfolding of `firstStageObj`. -/
theorem firstStageObj_def [MeasurableSpace Ξ] (P : Measure Ξ) (ω : Ξ → Ω)
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (Wset : Set (EuclideanSpace ℂ (Fin M_U)))
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (θ : EuclideanSpace ℝ (Fin S)) :
    firstStageObj P ω F Wset H θ = ∫ ξ, secondStageVal F Wset H θ (ω ξ) ∂P := by
  rw [firstStageObj]

/-- Evaluation lemma for `firstStageObj`. -/
@[simp, grind =] theorem firstStageObj_apply [MeasurableSpace Ξ] (P : Measure Ξ) (ω : Ξ → Ω)
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (Wset : Set (EuclideanSpace ℂ (Fin M_U)))
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (θ : EuclideanSpace ℝ (Fin S)) :
    firstStageObj P ω F Wset H θ = ∫ ξ, secondStageVal F Wset H θ (ω ξ) ∂P := by
  rw [firstStageObj]

/-- Extended-real composite minimization objective `ϕ(θ) = -f(θ) + δ_Θ(θ)`. -/
def firstStagePhi [MeasurableSpace Ξ] (P : Measure Ξ) (ω : Ξ → Ω)
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (Wset : Set (EuclideanSpace ℂ (Fin M_U))) (Θ : Set (EuclideanSpace ℝ (Fin S)))
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (θ : EuclideanSpace ℝ (Fin S)) : EReal :=
  NonsmoothOptimization.compositeObj (fun z ↦ -firstStageObj P ω F Wset H z)
    (VariationalAnalysis.charIndicator Θ) θ

/-- Definitional unfolding of `firstStagePhi`. -/
theorem firstStagePhi_def [MeasurableSpace Ξ] (P : Measure Ξ) (ω : Ξ → Ω)
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (Wset : Set (EuclideanSpace ℂ (Fin M_U))) (Θ : Set (EuclideanSpace ℝ (Fin S)))
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)) :
    firstStagePhi P ω F Wset Θ H =
      NonsmoothOptimization.compositeObj (fun z ↦ -firstStageObj P ω F Wset H z)
        (VariationalAnalysis.charIndicator Θ) := by
  ext θ; rw [firstStagePhi]

/-- Evaluation lemma for `firstStagePhi`. -/
@[simp, grind =] theorem firstStagePhi_apply [MeasurableSpace Ξ] (P : Measure Ξ) (ω : Ξ → Ω)
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (Wset : Set (EuclideanSpace ℂ (Fin M_U))) (Θ : Set (EuclideanSpace ℝ (Fin S)))
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (θ : EuclideanSpace ℝ (Fin S)) :
    firstStagePhi P ω F Wset Θ H θ =
      (-firstStageObj P ω F Wset H θ : EReal) + VariationalAnalysis.charIndicator Θ θ := by
  rw [firstStagePhi, NonsmoothOptimization.compositeObj_apply, EReal.coe_neg]

/-- Real-valued Moreau envelope `ϕ^λ(θ)` of `firstStagePhi` with parameter `lam : ℝ≥0`. -/
def moreauEnvPhi [MeasurableSpace Ξ] (P : Measure Ξ) (ω : Ξ → Ω)
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (Wset : Set (EuclideanSpace ℂ (Fin M_U))) (Θ : Set (EuclideanSpace ℝ (Fin S)))
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (lam : ℝ≥0) (θ : EuclideanSpace ℝ (Fin S)) : ℝ :=
  TauCeti.moreauEnvelope (firstStagePhi P ω F Wset Θ H) lam θ

/-- Definitional unfolding of `moreauEnvPhi`. -/
theorem moreauEnvPhi_def [MeasurableSpace Ξ] (P : Measure Ξ) (ω : Ξ → Ω)
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (Wset : Set (EuclideanSpace ℂ (Fin M_U))) (Θ : Set (EuclideanSpace ℝ (Fin S)))
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (lam : ℝ≥0) (θ : EuclideanSpace ℝ (Fin S)) :
    moreauEnvPhi P ω F Wset Θ H lam θ =
      TauCeti.moreauEnvelope (firstStagePhi P ω F Wset Θ H) lam θ := by rw [moreauEnvPhi]

/-- Evaluation lemma for `moreauEnvPhi`. -/
@[simp, grind =] theorem moreauEnvPhi_apply [MeasurableSpace Ξ] (P : Measure Ξ) (ω : Ξ → Ω)
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (Wset : Set (EuclideanSpace ℂ (Fin M_U))) (Θ : Set (EuclideanSpace ℝ (Fin S)))
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (lam : ℝ≥0) (θ : EuclideanSpace ℝ (Fin S)) :
    moreauEnvPhi P ω F Wset Θ H lam θ =
      TauCeti.moreauEnvelope (firstStagePhi P ω F Wset Θ H) lam θ := by rw [moreauEnvPhi]

/-- Proximal map `prox_{lam * ϕ}(θ)` of `firstStagePhi` with parameter `lam : ℝ≥0`. -/
def proxMapPhi [MeasurableSpace Ξ] (P : Measure Ξ) (ω : Ξ → Ω)
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (Wset : Set (EuclideanSpace ℂ (Fin M_U))) (Θ : Set (EuclideanSpace ℝ (Fin S)))
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (lam : ℝ≥0) (θ : EuclideanSpace ℝ (Fin S)) : EuclideanSpace ℝ (Fin S) :=
  TauCeti.proximalMap (firstStagePhi P ω F Wset Θ H) lam θ

/-- Definitional unfolding of `proxMapPhi`. -/
theorem proxMapPhi_def [MeasurableSpace Ξ] (P : Measure Ξ) (ω : Ξ → Ω)
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (Wset : Set (EuclideanSpace ℂ (Fin M_U))) (Θ : Set (EuclideanSpace ℝ (Fin S)))
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (lam : ℝ≥0) (θ : EuclideanSpace ℝ (Fin S)) :
    proxMapPhi P ω F Wset Θ H lam θ =
      TauCeti.proximalMap (firstStagePhi P ω F Wset Θ H) lam θ := by rw [proxMapPhi]

/-- Evaluation lemma for `proxMapPhi`. -/
@[simp, grind =] theorem proxMapPhi_apply [MeasurableSpace Ξ] (P : Measure Ξ) (ω : Ξ → Ω)
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (Wset : Set (EuclideanSpace ℂ (Fin M_U))) (Θ : Set (EuclideanSpace ℝ (Fin S)))
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (lam : ℝ≥0) (θ : EuclideanSpace ℝ (Fin S)) :
    proxMapPhi P ω F Wset Θ H lam θ =
      TauCeti.proximalMap (firstStagePhi P ω F Wset Θ H) lam θ := by rw [proxMapPhi]

end TwoStageProblem

/-! ### Wirtinger Cogradient, Pairing, and Compositional Gradient -/

section WirtingerPairing

variable {S M_U : ℕ} {Ω : Type*}

/-- Wirtinger cogradient vector `∂°/∂z F(W, z)` in `EuclideanSpace ℂ (Fin M_U)`. -/
def wirtingerCograd (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (W z : EuclideanSpace ℂ (Fin M_U)) : EuclideanSpace ℂ (Fin M_U) :=
  WithLp.toLp 2 fun m ↦
    TauCeti.wirtingerDeriv (fun z' ↦ (F W z' : ℂ)) z (EuclideanSpace.single m 1)

/-- Definitional unfolding of `wirtingerCograd`. -/
theorem wirtingerCograd_def (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (W z : EuclideanSpace ℂ (Fin M_U)) :
    wirtingerCograd F W z = WithLp.toLp 2 fun m ↦
      TauCeti.wirtingerDeriv (fun z' ↦ (F W z' : ℂ)) z (EuclideanSpace.single m 1) := by
  rw [wirtingerCograd]

/-- Coordinate evaluation of `wirtingerCograd`. -/
@[simp, grind =] theorem wirtingerCograd_apply
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (W z : EuclideanSpace ℂ (Fin M_U)) (m : Fin M_U) :
    wirtingerCograd F W z m =
      TauCeti.wirtingerDeriv (fun z' ↦ (F W z' : ℂ)) z (EuclideanSpace.single m 1) := by
  rw [wirtingerCograd]

/-- Real bilinear pairing `∑ m, ((δ m).re * (v m).re + (δ m).im * (Complex.I * v m).re)`. -/
def cogradPairing (v δ : EuclideanSpace ℂ (Fin M_U)) : ℝ :=
  ∑ m : Fin M_U, ((δ m).re * (v m).re + (δ m).im * (Complex.I * v m).re)

/-- Definitional unfolding of `cogradPairing`. -/
theorem cogradPairing_def (v δ : EuclideanSpace ℂ (Fin M_U)) :
    cogradPairing v δ =
      ∑ m : Fin M_U, ((δ m).re * (v m).re + (δ m).im * (Complex.I * v m).re) := by
  rw [cogradPairing]

/-- Evaluation lemma for `cogradPairing` in simp-normal form. -/
@[simp, grind =] theorem cogradPairing_apply (v δ : EuclideanSpace ℂ (Fin M_U)) :
    cogradPairing v δ =
      ∑ m : Fin M_U, ((δ m).re * (v m).re - (δ m).im * (v m).im) := by
  rw [cogradPairing_def]; refine Finset.sum_congr rfl fun m _ ↦ ?_; simp [sub_eq_add_neg]

/-- Product real-part formula `cogradPairing v δ = ∑ m, (δ m * v m).re`. -/
theorem cogradPairing_eq_re_sum (v δ : EuclideanSpace ℂ (Fin M_U)) :
    cogradPairing v δ = ∑ m : Fin M_U, (δ m * v m).re := by
  rw [cogradPairing_apply]; refine Finset.sum_congr rfl fun m _ ↦ (Complex.mul_re _ _).symm

/-- Right additivity of `cogradPairing`. -/
theorem cogradPairing_add_right (v δ₁ δ₂ : EuclideanSpace ℂ (Fin M_U)) :
    cogradPairing v (δ₁ + δ₂) = cogradPairing v δ₁ + cogradPairing v δ₂ := by
  simp only [cogradPairing_eq_re_sum, PiLp.add_apply, add_mul, Complex.add_re,
    Finset.sum_add_distrib]

/-- Right subtraction linearity of `cogradPairing`. -/
theorem cogradPairing_sub_right (v δ₁ δ₂ : EuclideanSpace ℂ (Fin M_U)) :
    cogradPairing v (δ₁ - δ₂) = cogradPairing v δ₁ - cogradPairing v δ₂ := by
  simp only [cogradPairing_eq_re_sum, PiLp.sub_apply, sub_mul, Complex.sub_re,
    Finset.sum_sub_distrib]

/-- Right real scalar homogeneity of `cogradPairing`. -/
theorem cogradPairing_smul_right (v : EuclideanSpace ℂ (Fin M_U)) (c : ℝ)
    (δ : EuclideanSpace ℂ (Fin M_U)) :
    cogradPairing v (c • δ) = c * cogradPairing v δ := by
  simp only [cogradPairing_eq_re_sum, PiLp.smul_apply, Complex.real_smul, mul_assoc,
    Complex.re_ofReal_mul, ← Finset.mul_sum]

/-- Pairing against a real coordinate basis vector `EuclideanSpace.single m 1`. -/
theorem cogradPairing_single_real (v : EuclideanSpace ℂ (Fin M_U)) (m : Fin M_U) :
    cogradPairing v (EuclideanSpace.single m (1 : ℂ)) = (v m).re := by
  classical
  rw [cogradPairing_eq_re_sum]
  refine (Finset.sum_eq_single m (fun j _ hj ↦ ?_) (by simp)).trans ?_
  · simp [EuclideanSpace.single, hj]
  · simp [EuclideanSpace.single]

/-- Pairing against an imaginary coordinate basis vector `EuclideanSpace.single m Complex.I`. -/
theorem cogradPairing_single_I (v : EuclideanSpace ℂ (Fin M_U)) (m : Fin M_U) :
    cogradPairing v (EuclideanSpace.single m Complex.I) = -(v m).im := by
  classical
  rw [cogradPairing_eq_re_sum]
  refine (Finset.sum_eq_single m (fun j _ hj ↦ ?_) (by simp)).trans ?_
  · simp [EuclideanSpace.single, hj]
  · simp [EuclideanSpace.single]

/-- Cauchy-Schwarz upper bound `|cogradPairing v δ| ≤ ‖δ‖ * ‖v‖`. -/
theorem abs_cogradPairing_le (v δ : EuclideanSpace ℂ (Fin M_U)) :
    |cogradPairing v δ| ≤ ‖δ‖ * ‖v‖ := by
  rw [cogradPairing_eq_re_sum]
  calc |∑ m : Fin M_U, (δ m * v m).re|
      ≤ ∑ m : Fin M_U, |(δ m * v m).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m : Fin M_U, ‖δ m‖ * ‖v m‖ :=
        Finset.sum_le_sum fun m _ ↦ by
          simpa [norm_mul] using Complex.abs_re_le_norm (δ m * v m)
    _ ≤ Real.sqrt (∑ m : Fin M_U, ‖δ m‖ ^ 2) * Real.sqrt (∑ m : Fin M_U, ‖v m‖ ^ 2) := by
        have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M_U))
          (fun m ↦ ‖δ m‖) (fun m ↦ ‖v m‖)
        rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        exact Real.le_sqrt_of_sq_le hsq
    _ = ‖δ‖ * ‖v‖ := by simp [EuclideanSpace.norm_eq]

/-- Continuity of `cogradPairing` on `EuclideanSpace ℂ (Fin M_U) × EuclideanSpace ℂ (Fin M_U)`. -/
theorem continuous_cogradPairing :
    Continuous (fun p : EuclideanSpace ℂ (Fin M_U) × EuclideanSpace ℂ (Fin M_U) ↦
      cogradPairing p.1 p.2) := by
  have hfn : (fun p : EuclideanSpace ℂ (Fin M_U) × EuclideanSpace ℂ (Fin M_U) ↦
      cogradPairing p.1 p.2) = fun p ↦ ∑ m : Fin M_U, (p.2 m * p.1 m).re := by
    ext p; exact cogradPairing_eq_re_sum p.1 p.2
  rw [hfn]; fun_prop

/-- Continuity of `(W, z) ↦ wirtingerCograd F W z` when `F` is continuously differentiable. -/
theorem continuous_wirtingerCograd
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) :
    Continuous (fun p : EuclideanSpace ℂ (Fin M_U) × EuclideanSpace ℂ (Fin M_U) ↦
      wirtingerCograd F p.1 p.2) := by
  have hcomp : ∀ (W z v : EuclideanSpace ℂ (Fin M_U)),
      fderiv ℝ (fun z' ↦ (F W z' : ℂ)) z v =
        (fderiv ℝ (Function.uncurry F) (W, z) (0, v) : ℂ) := by
    intro W z v
    have h1 : HasFDerivAt (Function.uncurry F) (fderiv ℝ (Function.uncurry F) (W, z)) (W, z) :=
      (hF.differentiable one_ne_zero (W, z)).hasFDerivAt
    have h2 : HasFDerivAt (fun z' ↦ (W, z'))
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℂ (Fin M_U)) (EuclideanSpace ℂ (Fin M_U))) z :=
      (hasFDerivAt_const W z).prodMk (hasFDerivAt_id z)
    have h3 : HasFDerivAt (fun z' ↦ F W z')
        ((fderiv ℝ (Function.uncurry F) (W, z)).comp
          (ContinuousLinearMap.inr ℝ _ _)) z := h1.comp z h2
    have h4 := Complex.ofRealCLM.hasFDerivAt.comp z h3
    simpa [Function.comp_def] using DFunLike.congr_fun h4.fderiv v
  have hcont_f : ∀ v : EuclideanSpace ℂ (Fin M_U),
      Continuous (fun p : EuclideanSpace ℂ (Fin M_U) × EuclideanSpace ℂ (Fin M_U) ↦
        fderiv ℝ (fun z' ↦ (F p.1 z' : ℂ)) p.2 v) := fun v ↦ by
    have hfn : (fun p : EuclideanSpace ℂ (Fin M_U) × EuclideanSpace ℂ (Fin M_U) ↦
        fderiv ℝ (fun z' ↦ (F p.1 z' : ℂ)) p.2 v) =
        fun p ↦ (fderiv ℝ (Function.uncurry F) p (0, v) : ℂ) := by
      ext p; exact hcomp p.1 p.2 v
    rw [hfn]
    exact Complex.continuous_ofReal.comp
      ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hfn : (fun p : EuclideanSpace ℂ (Fin M_U) × EuclideanSpace ℂ (Fin M_U) ↦
      wirtingerCograd F p.1 p.2) = fun p ↦ WithLp.toLp 2 fun m ↦
        (2 : ℂ)⁻¹ • (fderiv ℝ (fun z' ↦ (F p.1 z' : ℂ)) p.2 (EuclideanSpace.single m 1) -
          Complex.I • fderiv ℝ (fun z' ↦ (F p.1 z' : ℂ)) p.2
            (Complex.I • EuclideanSpace.single m 1)) := by
    ext p m; rw [wirtingerCograd_apply, TauCeti.wirtingerDeriv_apply]
  rw [hfn]; refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun m ↦ ?_)
  exact ((hcont_f (EuclideanSpace.single m 1)).sub
    ((hcont_f (Complex.I • EuclideanSpace.single m 1)).const_smul
      Complex.I)).const_smul (2 : ℂ)⁻¹

/-- Compositional gradient `∇_θ F(W, H(θ, w₀))` via Wirtinger cogradient pairing. -/
def compWirtingerGrad
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω) (W : EuclideanSpace ℂ (Fin M_U)) :
    EuclideanSpace ℝ (Fin S) :=
  WithLp.toLp 2 fun s ↦
    2 * cogradPairing (wirtingerCograd F W (H θ w₀))
      (fderiv ℝ (fun θ' ↦ H θ' w₀) θ (EuclideanSpace.single s 1))

/-- Definitional unfolding of `compWirtingerGrad`. -/
theorem compWirtingerGrad_def
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω) (W : EuclideanSpace ℂ (Fin M_U)) :
    compWirtingerGrad F H θ w₀ W = WithLp.toLp 2 fun s ↦
      2 * cogradPairing (wirtingerCograd F W (H θ w₀))
        (fderiv ℝ (fun θ' ↦ H θ' w₀) θ (EuclideanSpace.single s 1)) := by
  rw [compWirtingerGrad]

/-- Coordinate evaluation of `compWirtingerGrad`. -/
@[simp, grind =] theorem compWirtingerGrad_apply
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω) (W : EuclideanSpace ℂ (Fin M_U)) (s : Fin S) :
    compWirtingerGrad F H θ w₀ W s =
      2 * cogradPairing (wirtingerCograd F W (H θ w₀))
        (fderiv ℝ (fun θ' ↦ H θ' w₀) θ (EuclideanSpace.single s 1)) := by
  rw [compWirtingerGrad]

/-- Real-part coordinate extraction from `fderiv ℝ (fun θ' ↦ H θ' w₀) θ v`. -/
theorem re_fderiv_apply
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {θ : EuclideanSpace ℝ (Fin S)} {w₀ : Ω}
    (hH : DifferentiableAt ℝ (fun θ' ↦ H θ' w₀) θ)
    (v : EuclideanSpace ℝ (Fin S)) (m : Fin M_U) :
    (fderiv ℝ (fun θ' ↦ H θ' w₀) θ v m).re =
      fderiv ℝ (fun θ' ↦ (H θ' w₀ m).re) θ v := by
  let proj : EuclideanSpace ℂ (Fin M_U) →L[ℝ] ℝ :=
    Complex.reCLM.comp ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin M_U ↦ ℂ) m))
  have hcomp := (proj.hasFDerivAt.comp θ hH.hasFDerivAt).fderiv
  simpa [proj, Function.comp_def] using DFunLike.congr_fun hcomp.symm v

/-- Imaginary-part coordinate extraction from `fderiv ℝ (fun θ' ↦ H θ' w₀) θ v`. -/
theorem im_fderiv_apply
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {θ : EuclideanSpace ℝ (Fin S)} {w₀ : Ω}
    (hH : DifferentiableAt ℝ (fun θ' ↦ H θ' w₀) θ)
    (v : EuclideanSpace ℝ (Fin S)) (m : Fin M_U) :
    (fderiv ℝ (fun θ' ↦ H θ' w₀) θ v m).im =
      fderiv ℝ (fun θ' ↦ (H θ' w₀ m).im) θ v := by
  let proj : EuclideanSpace ℂ (Fin M_U) →L[ℝ] ℝ :=
    Complex.imCLM.comp ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin M_U ↦ ℂ) m))
  have hcomp := (proj.hasFDerivAt.comp θ hH.hasFDerivAt).fderiv
  simpa [proj, Function.comp_def] using DFunLike.congr_fun hcomp.symm v

end WirtingerPairing

/-! ### Zeroth-Order Approximations and ZoSGA Trajectory -/

section ZoSGA

variable {S M_U : ℕ} {Ξ Ω : Type*}

/-- Symmetric two-point channel difference `H(θ + μ • u, w₀) - H(θ - μ • u, w₀)`. -/
def zoChannelDelta (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω) (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin S)) : EuclideanSpace ℂ (Fin M_U) :=
  H (θ + μ • u) w₀ - H (θ - μ • u) w₀

/-- Definitional unfolding of `zoChannelDelta`. -/
theorem zoChannelDelta_def (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω) (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin S)) :
    zoChannelDelta H θ w₀ μ u = H (θ + μ • u) w₀ - H (θ - μ • u) w₀ := by
  rw [zoChannelDelta]

/-- Evaluation lemma for `zoChannelDelta`. -/
@[simp, grind =] theorem zoChannelDelta_apply
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω) (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin S)) :
    zoChannelDelta H θ w₀ μ u = H (θ + μ • u) w₀ - H (θ - μ • u) w₀ := by
  rw [zoChannelDelta]

/-- At `μ = 0`, `zoChannelDelta` vanishes identically. -/
theorem zoChannelDelta_zero_param
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω) (u : EuclideanSpace ℝ (Fin S)) :
    zoChannelDelta H θ w₀ 0 u = 0 := by simp

/-- Zeroth-order Gaussian central-difference channel Jacobian approximation. -/
def zoChannelGradApprox (μ : ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω) :
    EuclideanSpace ℝ (Fin S) →L[ℝ] EuclideanSpace ℂ (Fin M_U) :=
  ∫ u, (2 * μ)⁻¹ • (innerSL ℝ u).smulRight (zoChannelDelta H θ w₀ μ u)
    ∂stdGaussian (EuclideanSpace ℝ (Fin S))

/-- Definitional unfolding of `zoChannelGradApprox`. -/
theorem zoChannelGradApprox_def (μ : ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω) :
    zoChannelGradApprox μ H θ w₀ =
      ∫ u, (2 * μ)⁻¹ • (innerSL ℝ u).smulRight (zoChannelDelta H θ w₀ μ u)
        ∂stdGaussian (EuclideanSpace ℝ (Fin S)) := by rw [zoChannelGradApprox]

/-- Integral formula for `zoChannelGradApprox`. -/
@[simp, grind =] theorem zoChannelGradApprox_apply (μ : ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω) :
    zoChannelGradApprox μ H θ w₀ =
      ∫ u, (2 * μ)⁻¹ • (innerSL ℝ u).smulRight (zoChannelDelta H θ w₀ μ u)
        ∂stdGaussian (EuclideanSpace ℝ (Fin S)) := by rw [zoChannelGradApprox]

/-- Expected zeroth-order compositional gradient `∇_θ^μ F(W, H(θ, w₀))`. -/
def zoCompGradApprox (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (μ : ℝ) (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω) (W : EuclideanSpace ℂ (Fin M_U)) :
    EuclideanSpace ℝ (Fin S) :=
  WithLp.toLp 2 fun s ↦
    2 * cogradPairing (wirtingerCograd F W (H θ w₀))
      (zoChannelGradApprox μ H θ w₀ (EuclideanSpace.single s 1))

/-- Definitional unfolding of `zoCompGradApprox`. -/
theorem zoCompGradApprox_def (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (μ : ℝ) (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω) (W : EuclideanSpace ℂ (Fin M_U)) :
    zoCompGradApprox F μ H θ w₀ W = WithLp.toLp 2 fun s ↦
      2 * cogradPairing (wirtingerCograd F W (H θ w₀))
        (zoChannelGradApprox μ H θ w₀ (EuclideanSpace.single s 1)) := by
  rw [zoCompGradApprox]

/-- Coordinate evaluation of `zoCompGradApprox`. -/
@[simp, grind =] theorem zoCompGradApprox_apply
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ) (μ : ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω) (W : EuclideanSpace ℂ (Fin M_U)) (s : Fin S) :
    zoCompGradApprox F μ H θ w₀ W s =
      2 * cogradPairing (wirtingerCograd F W (H θ w₀))
        (zoChannelGradApprox μ H θ w₀ (EuclideanSpace.single s 1)) := by
  rw [zoCompGradApprox]

/-- Two-point zeroth-order sample gradient estimator `D_μ(θ, w₀, u; W)`. -/
def zoSampleGradEst (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (μ : ℝ) (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω)
    (u : EuclideanSpace ℝ (Fin S)) (W : EuclideanSpace ℂ (Fin M_U)) :
    EuclideanSpace ℝ (Fin S) :=
  (μ⁻¹ * cogradPairing (wirtingerCograd F W (H θ w₀)) (zoChannelDelta H θ w₀ μ u)) • u

/-- Definitional unfolding of `zoSampleGradEst`. -/
theorem zoSampleGradEst_def (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (μ : ℝ) (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω)
    (u : EuclideanSpace ℝ (Fin S)) (W : EuclideanSpace ℂ (Fin M_U)) :
    zoSampleGradEst F μ H θ w₀ u W =
      (μ⁻¹ * cogradPairing (wirtingerCograd F W (H θ w₀)) (zoChannelDelta H θ w₀ μ u)) •
        u := by rw [zoSampleGradEst]

/-- Evaluation lemma for `zoSampleGradEst`. -/
@[simp, grind =] theorem zoSampleGradEst_apply
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ) (μ : ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω)
    (u : EuclideanSpace ℝ (Fin S)) (W : EuclideanSpace ℂ (Fin M_U)) :
    zoSampleGradEst F μ H θ w₀ u W =
      (μ⁻¹ * cogradPairing (wirtingerCograd F W (H θ w₀)) (zoChannelDelta H θ w₀ μ u)) •
        u := by rw [zoSampleGradEst]

/-- Single projected zeroth-order stochastic gradient ascent step `proj_Θ(θ + η • D_μ)`. -/
def zoSGAStep (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ) (μ : ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (Θ : Set (EuclideanSpace ℝ (Fin S))) (ω : Ξ → Ω) (θ : EuclideanSpace ℝ (Fin S))
    (η : ℝ) (sampleξ : Ξ) (sampleU : EuclideanSpace ℝ (Fin S))
    (W : EuclideanSpace ℂ (Fin M_U)) : EuclideanSpace ℝ (Fin S) :=
  Optimization.metricProj Θ (θ + η • zoSampleGradEst F μ H θ (ω sampleξ) sampleU W)

/-- Definitional unfolding of `zoSGAStep`. -/
theorem zoSGAStep_def (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ) (μ : ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (Θ : Set (EuclideanSpace ℝ (Fin S))) (ω : Ξ → Ω) (θ : EuclideanSpace ℝ (Fin S))
    (η : ℝ) (sampleξ : Ξ) (sampleU : EuclideanSpace ℝ (Fin S))
    (W : EuclideanSpace ℂ (Fin M_U)) :
    zoSGAStep F μ H Θ ω θ η sampleξ sampleU W =
      Optimization.metricProj Θ
        (θ + η • zoSampleGradEst F μ H θ (ω sampleξ) sampleU W) := by rw [zoSGAStep]

/-- Evaluation lemma for `zoSGAStep`. -/
@[simp, grind =] theorem zoSGAStep_apply
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ) (μ : ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (Θ : Set (EuclideanSpace ℝ (Fin S))) (ω : Ξ → Ω) (θ : EuclideanSpace ℝ (Fin S))
    (η : ℝ) (sampleξ : Ξ) (sampleU : EuclideanSpace ℝ (Fin S))
    (W : EuclideanSpace ℂ (Fin M_U)) :
    zoSGAStep F μ H Θ ω θ η sampleξ sampleU W =
      Optimization.metricProj Θ
        (θ + η • zoSampleGradEst F μ H θ (ω sampleξ) sampleU W) := by rw [zoSGAStep]

/-- Any `zoSGAStep` iterate lies in `Θ` when `Θ` is nonempty, closed, and convex. -/
theorem zoSGAStep_mem {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ} {μ : ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {Θ : Set (EuclideanSpace ℝ (Fin S))} {ω : Ξ → Ω}
    (hne : Θ.Nonempty) (hcl : IsClosed Θ) (hconv : Convex ℝ Θ)
    (θ : EuclideanSpace ℝ (Fin S)) (η : ℝ) (sampleξ : Ξ)
    (sampleU : EuclideanSpace ℝ (Fin S)) (W : EuclideanSpace ℂ (Fin M_U)) :
    zoSGAStep F μ H Θ ω θ η sampleξ sampleU W ∈ Θ := by
  rw [zoSGAStep_def]; exact Optimization.metricProj_mem hne hcl hconv _

/-- Trajectory `{θ_k}_{k ≥ 0}` of Algorithm ZoSGA driven by `samples : Fin (T + 1) → Ξ × ℝ^S`,
frozen after step `T + 1`. -/
def zoSGATraj (T : ℕ) (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (μ : ℝ) (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (Θ : Set (EuclideanSpace ℝ (Fin S))) (ω : Ξ → Ω) (η : ℕ → ℝ)
    (WOracle : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (θ₀ : EuclideanSpace ℝ (Fin S))
    (samples : Fin (T + 1) → Ξ × EuclideanSpace ℝ (Fin S)) (k : ℕ) :
    EuclideanSpace ℝ (Fin S) :=
  Nat.rec θ₀ (fun t θt ↦
    if h : t < T + 1 then
      zoSGAStep F μ H Θ ω θt (η t) (samples ⟨t, h⟩).1 (samples ⟨t, h⟩).2
        (WOracle θt (ω (samples ⟨t, h⟩).1))
    else θt) k

/-- Definitional unfolding of `zoSGATraj`. -/
theorem zoSGATraj_def (T : ℕ) (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (μ : ℝ) (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (Θ : Set (EuclideanSpace ℝ (Fin S))) (ω : Ξ → Ω) (η : ℕ → ℝ)
    (WOracle : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (θ₀ : EuclideanSpace ℝ (Fin S))
    (samples : Fin (T + 1) → Ξ × EuclideanSpace ℝ (Fin S)) (k : ℕ) :
    zoSGATraj T F μ H Θ ω η WOracle θ₀ samples k =
      Nat.rec θ₀ (fun t θt ↦
        if h : t < T + 1 then
          zoSGAStep F μ H Θ ω θt (η t) (samples ⟨t, h⟩).1 (samples ⟨t, h⟩).2
            (WOracle θt (ω (samples ⟨t, h⟩).1))
        else θt) k := by rw [zoSGATraj]

/-- Initial iterate `zoSGATraj ... 0 = θ₀`. -/
@[simp, grind =] theorem zoSGATraj_zero (T : ℕ)
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ) (μ : ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (Θ : Set (EuclideanSpace ℝ (Fin S))) (ω : Ξ → Ω) (η : ℕ → ℝ)
    (WOracle : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (θ₀ : EuclideanSpace ℝ (Fin S))
    (samples : Fin (T + 1) → Ξ × EuclideanSpace ℝ (Fin S)) :
    zoSGATraj T F μ H Θ ω η WOracle θ₀ samples 0 = θ₀ := by rw [zoSGATraj_def]; rfl

/-- Recursive step equation for `zoSGATraj` when `t < T + 1`. -/
@[simp, grind =] theorem zoSGATraj_succ_of_lt {T : ℕ}
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ) (μ : ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (Θ : Set (EuclideanSpace ℝ (Fin S))) (ω : Ξ → Ω) (η : ℕ → ℝ)
    (WOracle : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (θ₀ : EuclideanSpace ℝ (Fin S))
    (samples : Fin (T + 1) → Ξ × EuclideanSpace ℝ (Fin S)) {t : ℕ} (ht : t < T + 1) :
    zoSGATraj T F μ H Θ ω η WOracle θ₀ samples (t + 1) =
      zoSGAStep F μ H Θ ω (zoSGATraj T F μ H Θ ω η WOracle θ₀ samples t) (η t)
        (samples ⟨t, ht⟩).1 (samples ⟨t, ht⟩).2
        (WOracle (zoSGATraj T F μ H Θ ω η WOracle θ₀ samples t)
          (ω (samples ⟨t, ht⟩).1)) := by
  rw [zoSGATraj_def]; simp [zoSGATraj_def, ht]

/-- Stationarity of `zoSGATraj` beyond the horizon `T + 1 ≤ t`. -/
theorem zoSGATraj_succ_of_le {T : ℕ}
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ) (μ : ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (Θ : Set (EuclideanSpace ℝ (Fin S))) (ω : Ξ → Ω) (η : ℕ → ℝ)
    (WOracle : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (θ₀ : EuclideanSpace ℝ (Fin S))
    (samples : Fin (T + 1) → Ξ × EuclideanSpace ℝ (Fin S)) {t : ℕ} (ht : T + 1 ≤ t) :
    zoSGATraj T F μ H Θ ω η WOracle θ₀ samples (t + 1) =
      zoSGATraj T F μ H Θ ω η WOracle θ₀ samples t := by
  rw [zoSGATraj_def]; simp [zoSGATraj_def, Nat.not_lt.mpr ht]

/-- Every iterate of `zoSGATraj` remains in `Θ` when `Θ` is closed convex and `θ₀ ∈ Θ`. -/
theorem zoSGATraj_mem {T : ℕ}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ} {μ : ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {Θ : Set (EuclideanSpace ℝ (Fin S))} {ω : Ξ → Ω} {η : ℕ → ℝ}
    {WOracle : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {θ₀ : EuclideanSpace ℝ (Fin S)}
    (hcl : IsClosed Θ) (hconv : Convex ℝ Θ) (hθ₀ : θ₀ ∈ Θ)
    (samples : Fin (T + 1) → Ξ × EuclideanSpace ℝ (Fin S)) (k : ℕ) :
    zoSGATraj T F μ H Θ ω η WOracle θ₀ samples k ∈ Θ := by
  induction k with
  | zero => rw [zoSGATraj_zero]; exact hθ₀
  | succ t ih =>
    by_cases ht : t < T + 1
    · rw [zoSGATraj_succ_of_lt F μ H Θ ω η WOracle θ₀ samples ht]
      exact zoSGAStep_mem ⟨θ₀, hθ₀⟩ hcl hconv _ _ _ _ _
    · rw [zoSGATraj_succ_of_le F μ H Θ ω η WOracle θ₀ samples (Nat.not_lt.mp ht)]
      exact ih

/-- Prefix dependence: `zoSGATraj ... k` depends only on `samples i` for `(i : ℕ) < k`. -/
theorem zoSGATraj_eq_of_prefix_eq {T : ℕ}
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ) (μ : ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (Θ : Set (EuclideanSpace ℝ (Fin S))) (ω : Ξ → Ω) (η : ℕ → ℝ)
    (WOracle : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (θ₀ : EuclideanSpace ℝ (Fin S))
    {samples₁ samples₂ : Fin (T + 1) → Ξ × EuclideanSpace ℝ (Fin S)} {k : ℕ}
    (hpref : ∀ i : Fin (T + 1), (i : ℕ) < k → samples₁ i = samples₂ i) :
    zoSGATraj T F μ H Θ ω η WOracle θ₀ samples₁ k =
      zoSGATraj T F μ H Θ ω η WOracle θ₀ samples₂ k := by
  induction k with
  | zero => simp only [zoSGATraj_zero]
  | succ t ih =>
    have hprev := ih fun i hi ↦ hpref i (Nat.lt_succ_of_lt hi)
    by_cases ht : t < T + 1
    · have hs : samples₁ ⟨t, ht⟩ = samples₂ ⟨t, ht⟩ := hpref ⟨t, ht⟩ (Nat.lt_succ_self t)
      rw [zoSGATraj_succ_of_lt _ _ _ _ _ _ _ _ _ ht,
        zoSGATraj_succ_of_lt _ _ _ _ _ _ _ _ _ ht, hprev, hs]
    · rw [zoSGATraj_succ_of_le _ _ _ _ _ _ _ _ _ (Nat.not_lt.mp ht),
        zoSGATraj_succ_of_le _ _ _ _ _ _ _ _ _ (Nat.not_lt.mp ht), hprev]

/-- Joint measurability of `zoSampleGradEst` when `F` is `C¹` and `H`, `WOracle` are jointly
measurable. -/
theorem measurable_zoSampleGradEst [MeasurableSpace Ξ]
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) (μ : ℝ)
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)} {ω : Ξ → Ω}
    {WOracle : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    (hH : Measurable (fun p : EuclideanSpace ℝ (Fin S) × Ξ ↦ H p.1 (ω p.2)))
    (hW : Measurable (fun p : EuclideanSpace ℝ (Fin S) × Ξ ↦ WOracle p.1 (ω p.2))) :
    Measurable (fun q : EuclideanSpace ℝ (Fin S) × Ξ × EuclideanSpace ℝ (Fin S) ↦
      zoSampleGradEst F μ H q.1 (ω q.2.1) q.2.2 (WOracle q.1 (ω q.2.1))) := by
  have hθ : Measurable (fun q : EuclideanSpace ℝ (Fin S) × Ξ × EuclideanSpace ℝ (Fin S) ↦ q.1) :=
    measurable_fst
  have hξ : Measurable (fun q : EuclideanSpace ℝ (Fin S) × Ξ × EuclideanSpace ℝ (Fin S) ↦
      q.2.1) := measurable_fst.comp measurable_snd
  have hu : Measurable (fun q : EuclideanSpace ℝ (Fin S) × Ξ × EuclideanSpace ℝ (Fin S) ↦
      q.2.2) := measurable_snd.comp measurable_snd
  have hplus_arg : Measurable (fun q : EuclideanSpace ℝ (Fin S) × Ξ × EuclideanSpace ℝ (Fin S) ↦
      (q.1 + μ • q.2.2, q.2.1)) := (by fun_prop : Measurable fun q :
        EuclideanSpace ℝ (Fin S) × Ξ × EuclideanSpace ℝ (Fin S) ↦ q.1 + μ • q.2.2).prodMk hξ
  have hminus_arg : Measurable (fun q : EuclideanSpace ℝ (Fin S) × Ξ × EuclideanSpace ℝ (Fin S) ↦
      (q.1 - μ • q.2.2, q.2.1)) := (by fun_prop : Measurable fun q :
        EuclideanSpace ℝ (Fin S) × Ξ × EuclideanSpace ℝ (Fin S) ↦ q.1 - μ • q.2.2).prodMk hξ
  have hdelta : Measurable (fun q : EuclideanSpace ℝ (Fin S) × Ξ × EuclideanSpace ℝ (Fin S) ↦
      zoChannelDelta H q.1 (ω q.2.1) μ q.2.2) := by
    have hfn : (fun q : EuclideanSpace ℝ (Fin S) × Ξ × EuclideanSpace ℝ (Fin S) ↦
        zoChannelDelta H q.1 (ω q.2.1) μ q.2.2) =
        fun q ↦ H (q.1 + μ • q.2.2) (ω q.2.1) - H (q.1 - μ • q.2.2) (ω q.2.1) := by
      funext q; exact zoChannelDelta_def _ _ _ _ _
    rw [hfn]; exact (hH.comp hplus_arg).sub (hH.comp hminus_arg)
  have hcog : Measurable (fun q : EuclideanSpace ℝ (Fin S) × Ξ × EuclideanSpace ℝ (Fin S) ↦
      wirtingerCograd F (WOracle q.1 (ω q.2.1)) (H q.1 (ω q.2.1))) :=
    (continuous_wirtingerCograd hF).measurable.comp
      ((hW.comp (hθ.prodMk hξ)).prodMk (hH.comp (hθ.prodMk hξ)))
  have hsc : Measurable (fun q : EuclideanSpace ℝ (Fin S) × Ξ × EuclideanSpace ℝ (Fin S) ↦
      μ⁻¹ * cogradPairing (wirtingerCograd F (WOracle q.1 (ω q.2.1)) (H q.1 (ω q.2.1)))
        (zoChannelDelta H q.1 (ω q.2.1) μ q.2.2)) :=
    (continuous_cogradPairing.measurable.comp (hcog.prodMk hdelta)).const_mul μ⁻¹
  have hfn : (fun q : EuclideanSpace ℝ (Fin S) × Ξ × EuclideanSpace ℝ (Fin S) ↦
      zoSampleGradEst F μ H q.1 (ω q.2.1) q.2.2 (WOracle q.1 (ω q.2.1))) =
      fun q ↦ (μ⁻¹ * cogradPairing
        (wirtingerCograd F (WOracle q.1 (ω q.2.1)) (H q.1 (ω q.2.1)))
        (zoChannelDelta H q.1 (ω q.2.1) μ q.2.2)) • q.2.2 := by
    funext q; exact zoSampleGradEst_def _ _ _ _ _ _ _
  rw [hfn]; exact hsc.smul hu

/-- Joint measurability of `zoSGAStep` with `WOracle` when `F` is `C¹` and `H`, `WOracle` are
jointly measurable. -/
theorem measurable_zoSGAStep [MeasurableSpace Ξ]
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) (μ : ℝ)
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    (Θ : Set (EuclideanSpace ℝ (Fin S))) {ω : Ξ → Ω} (η : ℝ)
    {WOracle : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    (hH : Measurable (fun p : EuclideanSpace ℝ (Fin S) × Ξ ↦ H p.1 (ω p.2)))
    (hW : Measurable (fun p : EuclideanSpace ℝ (Fin S) × Ξ ↦ WOracle p.1 (ω p.2))) :
    Measurable (fun q : EuclideanSpace ℝ (Fin S) × Ξ × EuclideanSpace ℝ (Fin S) ↦
      zoSGAStep F μ H Θ ω q.1 η q.2.1 q.2.2 (WOracle q.1 (ω q.2.1))) := by
  have hfn : (fun q : EuclideanSpace ℝ (Fin S) × Ξ × EuclideanSpace ℝ (Fin S) ↦
      zoSGAStep F μ H Θ ω q.1 η q.2.1 q.2.2 (WOracle q.1 (ω q.2.1))) =
      fun q ↦ Optimization.metricProj Θ
        (q.1 + η • zoSampleGradEst F μ H q.1 (ω q.2.1) q.2.2 (WOracle q.1 (ω q.2.1))) := by
    funext q; exact zoSGAStep_def _ _ _ _ _ _ _ _ _ _
  rw [hfn]
  exact (Optimization.continuous_metricProj Θ).measurable.comp
    (measurable_fst.add ((measurable_zoSampleGradEst hF μ hH hW).const_smul η))

/-- Measurability of every iterate `samples ↦ zoSGATraj ... samples k` on the sample product
space. -/
theorem measurable_zoSGATraj [MeasurableSpace Ξ] (T : ℕ)
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) (μ : ℝ)
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    (Θ : Set (EuclideanSpace ℝ (Fin S))) {ω : Ξ → Ω} (η : ℕ → ℝ)
    {WOracle : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    (hH : Measurable (fun p : EuclideanSpace ℝ (Fin S) × Ξ ↦ H p.1 (ω p.2)))
    (hW : Measurable (fun p : EuclideanSpace ℝ (Fin S) × Ξ ↦ WOracle p.1 (ω p.2)))
    (θ₀ : EuclideanSpace ℝ (Fin S)) (k : ℕ) :
    Measurable (fun samples : Fin (T + 1) → Ξ × EuclideanSpace ℝ (Fin S) ↦
      zoSGATraj T F μ H Θ ω η WOracle θ₀ samples k) := by
  induction k with
  | zero =>
    have hfn : (fun samples ↦ zoSGATraj T F μ H Θ ω η WOracle θ₀ samples 0) = fun _ ↦ θ₀ := by
      funext samples; exact zoSGATraj_zero _ _ _ _ _ _ _ _ _ _
    rw [hfn]; exact measurable_const
  | succ t ih =>
    by_cases ht : t < T + 1
    · have hfn : (fun samples ↦ zoSGATraj T F μ H Θ ω η WOracle θ₀ samples (t + 1)) =
          (fun q : EuclideanSpace ℝ (Fin S) × Ξ × EuclideanSpace ℝ (Fin S) ↦
            zoSGAStep F μ H Θ ω q.1 (η t) q.2.1 q.2.2 (WOracle q.1 (ω q.2.1))) ∘
          fun samples ↦ (zoSGATraj T F μ H Θ ω η WOracle θ₀ samples t,
            samples ⟨t, ht⟩) := by
        funext samples; exact zoSGATraj_succ_of_lt _ _ _ _ _ _ _ _ _ ht
      rw [hfn]
      exact (measurable_zoSGAStep hF μ Θ (η t) hH hW).comp
        (ih.prodMk (measurable_pi_apply (⟨t, ht⟩ : Fin (T + 1))))
    · have hfn : (fun samples ↦ zoSGATraj T F μ H Θ ω η WOracle θ₀ samples (t + 1)) =
          fun samples ↦ zoSGATraj T F μ H Θ ω η WOracle θ₀ samples t := by
        funext samples; exact zoSGATraj_succ_of_le _ _ _ _ _ _ _ _ _ (Nat.not_lt.mp ht)
      rw [hfn]; exact ih

/-- Prefix measurable factorization: `zoSGATraj ... k` factors measurably through the first
`min k (T + 1)` samples. -/
theorem exists_measurable_prefix_zoSGATraj [MeasurableSpace Ξ] (T : ℕ)
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) (μ : ℝ)
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    (Θ : Set (EuclideanSpace ℝ (Fin S))) {ω : Ξ → Ω} (η : ℕ → ℝ)
    {WOracle : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    (hH : Measurable (fun p : EuclideanSpace ℝ (Fin S) × Ξ ↦ H p.1 (ω p.2)))
    (hW : Measurable (fun p : EuclideanSpace ℝ (Fin S) × Ξ ↦ WOracle p.1 (ω p.2)))
    (θ₀ : EuclideanSpace ℝ (Fin S)) (k : ℕ) :
    ∃ g : (Fin (min k (T + 1)) → Ξ × EuclideanSpace ℝ (Fin S)) → EuclideanSpace ℝ (Fin S),
      Measurable g ∧ ∀ samples,
        zoSGATraj T F μ H Θ ω η WOracle θ₀ samples k =
          g (fun i ↦ samples ⟨i.1, lt_of_lt_of_le i.2 (Nat.min_le_right k (T + 1))⟩) := by
  induction k with
  | zero => refine ⟨fun _ ↦ θ₀, measurable_const, fun _ ↦ zoSGATraj_zero _ _ _ _ _ _ _ _ _ _⟩
  | succ t ih =>
    rcases ih with ⟨gt, hgt, hfeq⟩
    have hemb : Measurable (fun (p : Fin (min (t + 1) (T + 1)) →
        Ξ × EuclideanSpace ℝ (Fin S)) (i : Fin (min t (T + 1))) ↦ p ⟨i.1, by omega⟩) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply _
    by_cases ht : t < T + 1
    · have hpick : Measurable (fun p : Fin (min (t + 1) (T + 1)) →
          Ξ × EuclideanSpace ℝ (Fin S) ↦ p ⟨t, by omega⟩) := measurable_pi_apply _
      refine ⟨fun p ↦ zoSGAStep F μ H Θ ω (gt fun i ↦ p ⟨i.1, by omega⟩) (η t)
          (p ⟨t, by omega⟩).1 (p ⟨t, by omega⟩).2
          (WOracle (gt fun i ↦ p ⟨i.1, by omega⟩) (ω (p ⟨t, by omega⟩).1)), ?_, fun samples ↦ ?_⟩
      · have hcomp : (fun p : Fin (min (t + 1) (T + 1)) → Ξ × EuclideanSpace ℝ (Fin S) ↦
            zoSGAStep F μ H Θ ω (gt fun i ↦ p ⟨i.1, by omega⟩) (η t)
              (p ⟨t, by omega⟩).1 (p ⟨t, by omega⟩).2
              (WOracle (gt fun i ↦ p ⟨i.1, by omega⟩) (ω (p ⟨t, by omega⟩).1))) =
            (fun q : EuclideanSpace ℝ (Fin S) × Ξ × EuclideanSpace ℝ (Fin S) ↦
              zoSGAStep F μ H Θ ω q.1 (η t) q.2.1 q.2.2 (WOracle q.1 (ω q.2.1))) ∘
            fun p ↦ (gt fun i ↦ p ⟨i.1, by omega⟩, p ⟨t, by omega⟩) := rfl
        rw [hcomp]
        exact (measurable_zoSGAStep hF μ Θ (η t) hH hW).comp ((hgt.comp hemb).prodMk hpick)
      · rw [zoSGATraj_succ_of_lt F μ H Θ ω η WOracle θ₀ samples ht, hfeq samples]
    · refine ⟨fun p ↦ gt fun i ↦ p ⟨i.1, by omega⟩, hgt.comp hemb, fun samples ↦ ?_⟩
      rw [zoSGATraj_succ_of_le F μ H Θ ω η WOracle θ₀ samples (Nat.not_lt.mp ht), hfeq samples]

end ZoSGA

/-! ### Assumptions and Convergence Constants -/

section Assumptions

variable {S M_U : ℕ} {Ξ Ω : Type*} [MeasurableSpace Ξ]

/-- Literal Assumption A `(A1)-(A5)` of Hashmi-Pougkakiotis-Kalogerias. -/
def AssumptionA (P : Measure Ξ) (ω : Ξ → Ω)
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (Wset : Set (EuclideanSpace ℂ (Fin M_U))) (Θ : Set (EuclideanSpace ℝ (Fin S)))
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (𝒰 : Set (EuclideanSpace ℝ (Fin S))) (B_H L_H0 L_H1 : ℝ) (rho_tilde : Ξ → ℝ) : Prop :=
  ContDiff ℝ 2 (Function.uncurry F) ∧
  (IsCompact Θ ∧ Convex ℝ Θ ∧ Θ.Nonempty ∧ IsCompact Wset ∧ Wset.Nonempty) ∧
  (IsOpen 𝒰 ∧ Θ ⊆ 𝒰 ∧ 0 ≤ B_H ∧ 0 ≤ L_H0 ∧ 0 ≤ L_H1 ∧
    (∀ θ ∈ 𝒰, AEStronglyMeasurable (fun ξ ↦ H θ (ω ξ)) P) ∧
    ∀ᵐ ξ ∂P, ContDiffOn ℝ 2 (fun θ ↦ H θ (ω ξ)) 𝒰 ∧
      (∀ θ ∈ Θ, ‖H θ (ω ξ)‖ ≤ B_H) ∧
      (∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ‖H θ₁ (ω ξ) - H θ₂ (ω ξ)‖ ≤ L_H0 * ‖θ₁ - θ₂‖) ∧
      (∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ,
        ‖fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ₁ - fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ₂‖ ≤
          L_H1 * ‖θ₁ - θ₂‖)) ∧
  ((∀ᵐ ξ ∂P, 0 < rho_tilde ξ ∧
    NonsmoothOptimization.IsWeaklyConcaveOn (rho_tilde ξ) Θ
      (fun θ ↦ secondStageVal F Wset H θ (ω ξ))) ∧
    Integrable rho_tilde P) ∧
  ((∀ θ ∈ Θ, MemLp (fun ξ ↦ secondStageVal F Wset H θ (ω ξ)) 2 P) ∧
    (∃ c_low : ℝ, ∀ θ ∈ Θ, ∀ᵐ ξ ∂P, c_low ≤ secondStageVal F Wset H θ (ω ξ)))

/-- Definitional unfolding of `AssumptionA`. -/
theorem assumptionA_def (P : Measure Ξ) (ω : Ξ → Ω)
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (Wset : Set (EuclideanSpace ℂ (Fin M_U))) (Θ : Set (EuclideanSpace ℝ (Fin S)))
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (𝒰 : Set (EuclideanSpace ℝ (Fin S))) (B_H L_H0 L_H1 : ℝ) (rho_tilde : Ξ → ℝ) :
    AssumptionA P ω F Wset Θ H 𝒰 B_H L_H0 L_H1 rho_tilde =
      (ContDiff ℝ 2 (Function.uncurry F) ∧
      (IsCompact Θ ∧ Convex ℝ Θ ∧ Θ.Nonempty ∧ IsCompact Wset ∧ Wset.Nonempty) ∧
      (IsOpen 𝒰 ∧ Θ ⊆ 𝒰 ∧ 0 ≤ B_H ∧ 0 ≤ L_H0 ∧ 0 ≤ L_H1 ∧
        (∀ θ ∈ 𝒰, AEStronglyMeasurable (fun ξ ↦ H θ (ω ξ)) P) ∧
        ∀ᵐ ξ ∂P, ContDiffOn ℝ 2 (fun θ ↦ H θ (ω ξ)) 𝒰 ∧
          (∀ θ ∈ Θ, ‖H θ (ω ξ)‖ ≤ B_H) ∧
          (∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ‖H θ₁ (ω ξ) - H θ₂ (ω ξ)‖ ≤ L_H0 * ‖θ₁ - θ₂‖) ∧
          (∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ,
            ‖fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ₁ - fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ₂‖ ≤
              L_H1 * ‖θ₁ - θ₂‖)) ∧
      ((∀ᵐ ξ ∂P, 0 < rho_tilde ξ ∧
        NonsmoothOptimization.IsWeaklyConcaveOn (rho_tilde ξ) Θ
          (fun θ ↦ secondStageVal F Wset H θ (ω ξ))) ∧
        Integrable rho_tilde P) ∧
      ((∀ θ ∈ Θ, MemLp (fun ξ ↦ secondStageVal F Wset H θ (ω ξ)) 2 P) ∧
        (∃ c_low : ℝ, ∀ θ ∈ Θ, ∀ᵐ ξ ∂P, c_low ≤ secondStageVal F Wset H θ (ω ξ)))) := by
  rw [AssumptionA]

/-- Logical characterization of `AssumptionA`. -/
@[simp, grind =] theorem assumptionA_iff {P : Measure Ξ} {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} {Θ : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin S))} {B_H L_H0 L_H1 : ℝ} {rho_tilde : Ξ → ℝ} :
    AssumptionA P ω F Wset Θ H 𝒰 B_H L_H0 L_H1 rho_tilde ↔
      ContDiff ℝ 2 (Function.uncurry F) ∧
      (IsCompact Θ ∧ Convex ℝ Θ ∧ Θ.Nonempty ∧ IsCompact Wset ∧ Wset.Nonempty) ∧
      (IsOpen 𝒰 ∧ Θ ⊆ 𝒰 ∧ 0 ≤ B_H ∧ 0 ≤ L_H0 ∧ 0 ≤ L_H1 ∧
        (∀ θ ∈ 𝒰, AEStronglyMeasurable (fun ξ ↦ H θ (ω ξ)) P) ∧
        ∀ᵐ ξ ∂P, ContDiffOn ℝ 2 (fun θ ↦ H θ (ω ξ)) 𝒰 ∧
          (∀ θ ∈ Θ, ‖H θ (ω ξ)‖ ≤ B_H) ∧
          (∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ‖H θ₁ (ω ξ) - H θ₂ (ω ξ)‖ ≤ L_H0 * ‖θ₁ - θ₂‖) ∧
          (∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ,
            ‖fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ₁ - fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ₂‖ ≤
              L_H1 * ‖θ₁ - θ₂‖)) ∧
      ((∀ᵐ ξ ∂P, 0 < rho_tilde ξ ∧
        NonsmoothOptimization.IsWeaklyConcaveOn (rho_tilde ξ) Θ
          (fun θ ↦ secondStageVal F Wset H θ (ω ξ))) ∧
        Integrable rho_tilde P) ∧
      ((∀ θ ∈ Θ, MemLp (fun ξ ↦ secondStageVal F Wset H θ (ω ξ)) 2 P) ∧
        (∃ c_low : ℝ, ∀ θ ∈ Θ, ∀ᵐ ξ ∂P, c_low ≤ secondStageVal F Wset H θ (ω ξ))) := by
  rw [assumptionA_def]

/-- Extended Assumption A (Erratum 1 repair): uniform `(A3)` bounds and `(A4)` weak concavity
hold on an open convex set `Θ'` with `Θ ⊆ Θ' ⊆ 𝒰`. -/
def AssumptionAExtended (P : Measure Ξ) (ω : Ξ → Ω)
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (Wset : Set (EuclideanSpace ℂ (Fin M_U))) (Θ Θ' : Set (EuclideanSpace ℝ (Fin S)))
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (𝒰 : Set (EuclideanSpace ℝ (Fin S))) (B_H L_H0 L_H1 : ℝ) (rho_tilde : Ξ → ℝ) : Prop :=
  ContDiff ℝ 2 (Function.uncurry F) ∧
  (IsCompact Θ ∧ Convex ℝ Θ ∧ Θ.Nonempty ∧ IsCompact Wset ∧ Wset.Nonempty) ∧
  (IsOpen Θ' ∧ Convex ℝ Θ' ∧ IsOpen 𝒰 ∧ Θ ⊆ Θ' ∧ Θ' ⊆ 𝒰 ∧
    0 ≤ B_H ∧ 0 ≤ L_H0 ∧ 0 ≤ L_H1 ∧
    (∀ θ ∈ 𝒰, AEStronglyMeasurable (fun ξ ↦ H θ (ω ξ)) P) ∧
    ∀ᵐ ξ ∂P, ContDiffOn ℝ 2 (fun θ ↦ H θ (ω ξ)) 𝒰 ∧
      (∀ θ ∈ Θ', ‖H θ (ω ξ)‖ ≤ B_H) ∧
      (∀ θ₁ ∈ Θ', ∀ θ₂ ∈ Θ', ‖H θ₁ (ω ξ) - H θ₂ (ω ξ)‖ ≤ L_H0 * ‖θ₁ - θ₂‖) ∧
      (∀ θ₁ ∈ Θ', ∀ θ₂ ∈ Θ',
        ‖fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ₁ - fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ₂‖ ≤
          L_H1 * ‖θ₁ - θ₂‖)) ∧
  ((∀ᵐ ξ ∂P, 0 < rho_tilde ξ ∧
    NonsmoothOptimization.IsWeaklyConcaveOn (rho_tilde ξ) Θ'
      (fun θ ↦ secondStageVal F Wset H θ (ω ξ))) ∧
    Integrable rho_tilde P) ∧
  ((∀ θ ∈ Θ, MemLp (fun ξ ↦ secondStageVal F Wset H θ (ω ξ)) 2 P) ∧
    (∃ c_low : ℝ, ∀ θ ∈ Θ, ∀ᵐ ξ ∂P, c_low ≤ secondStageVal F Wset H θ (ω ξ)))

/-- Definitional unfolding of `AssumptionAExtended`. -/
theorem assumptionAExtended_def (P : Measure Ξ) (ω : Ξ → Ω)
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (Wset : Set (EuclideanSpace ℂ (Fin M_U))) (Θ Θ' : Set (EuclideanSpace ℝ (Fin S)))
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (𝒰 : Set (EuclideanSpace ℝ (Fin S))) (B_H L_H0 L_H1 : ℝ) (rho_tilde : Ξ → ℝ) :
    AssumptionAExtended P ω F Wset Θ Θ' H 𝒰 B_H L_H0 L_H1 rho_tilde =
      (ContDiff ℝ 2 (Function.uncurry F) ∧
      (IsCompact Θ ∧ Convex ℝ Θ ∧ Θ.Nonempty ∧ IsCompact Wset ∧ Wset.Nonempty) ∧
      (IsOpen Θ' ∧ Convex ℝ Θ' ∧ IsOpen 𝒰 ∧ Θ ⊆ Θ' ∧ Θ' ⊆ 𝒰 ∧
        0 ≤ B_H ∧ 0 ≤ L_H0 ∧ 0 ≤ L_H1 ∧
        (∀ θ ∈ 𝒰, AEStronglyMeasurable (fun ξ ↦ H θ (ω ξ)) P) ∧
        ∀ᵐ ξ ∂P, ContDiffOn ℝ 2 (fun θ ↦ H θ (ω ξ)) 𝒰 ∧
          (∀ θ ∈ Θ', ‖H θ (ω ξ)‖ ≤ B_H) ∧
          (∀ θ₁ ∈ Θ', ∀ θ₂ ∈ Θ', ‖H θ₁ (ω ξ) - H θ₂ (ω ξ)‖ ≤ L_H0 * ‖θ₁ - θ₂‖) ∧
          (∀ θ₁ ∈ Θ', ∀ θ₂ ∈ Θ',
            ‖fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ₁ - fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ₂‖ ≤
              L_H1 * ‖θ₁ - θ₂‖)) ∧
      ((∀ᵐ ξ ∂P, 0 < rho_tilde ξ ∧
        NonsmoothOptimization.IsWeaklyConcaveOn (rho_tilde ξ) Θ'
          (fun θ ↦ secondStageVal F Wset H θ (ω ξ))) ∧
        Integrable rho_tilde P) ∧
      ((∀ θ ∈ Θ, MemLp (fun ξ ↦ secondStageVal F Wset H θ (ω ξ)) 2 P) ∧
        (∃ c_low : ℝ, ∀ θ ∈ Θ, ∀ᵐ ξ ∂P, c_low ≤ secondStageVal F Wset H θ (ω ξ)))) := by
  rw [AssumptionAExtended]

/-- Logical characterization of `AssumptionAExtended`. -/
@[simp, grind =] theorem assumptionAExtended_iff {P : Measure Ξ} {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} {Θ Θ' : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin S))} {B_H L_H0 L_H1 : ℝ} {rho_tilde : Ξ → ℝ} :
    AssumptionAExtended P ω F Wset Θ Θ' H 𝒰 B_H L_H0 L_H1 rho_tilde ↔
      ContDiff ℝ 2 (Function.uncurry F) ∧
      (IsCompact Θ ∧ Convex ℝ Θ ∧ Θ.Nonempty ∧ IsCompact Wset ∧ Wset.Nonempty) ∧
      (IsOpen Θ' ∧ Convex ℝ Θ' ∧ IsOpen 𝒰 ∧ Θ ⊆ Θ' ∧ Θ' ⊆ 𝒰 ∧
        0 ≤ B_H ∧ 0 ≤ L_H0 ∧ 0 ≤ L_H1 ∧
        (∀ θ ∈ 𝒰, AEStronglyMeasurable (fun ξ ↦ H θ (ω ξ)) P) ∧
        ∀ᵐ ξ ∂P, ContDiffOn ℝ 2 (fun θ ↦ H θ (ω ξ)) 𝒰 ∧
          (∀ θ ∈ Θ', ‖H θ (ω ξ)‖ ≤ B_H) ∧
          (∀ θ₁ ∈ Θ', ∀ θ₂ ∈ Θ', ‖H θ₁ (ω ξ) - H θ₂ (ω ξ)‖ ≤ L_H0 * ‖θ₁ - θ₂‖) ∧
          (∀ θ₁ ∈ Θ', ∀ θ₂ ∈ Θ',
            ‖fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ₁ - fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ₂‖ ≤
              L_H1 * ‖θ₁ - θ₂‖)) ∧
      ((∀ᵐ ξ ∂P, 0 < rho_tilde ξ ∧
        NonsmoothOptimization.IsWeaklyConcaveOn (rho_tilde ξ) Θ'
          (fun θ ↦ secondStageVal F Wset H θ (ω ξ))) ∧
        Integrable rho_tilde P) ∧
      ((∀ θ ∈ Θ, MemLp (fun ξ ↦ secondStageVal F Wset H θ (ω ξ)) 2 P) ∧
        (∃ c_low : ℝ, ∀ θ ∈ Θ, ∀ᵐ ξ ∂P, c_low ≤ secondStageVal F Wset H θ (ω ξ))) := by
  rw [assumptionAExtended_def]

/-- `AssumptionAExtended` implies literal `AssumptionA`. -/
theorem AssumptionAExtended.toAssumptionA {P : Measure Ξ} {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} {Θ Θ' : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin S))} {B_H L_H0 L_H1 : ℝ} {rho_tilde : Ξ → ℝ}
    (h : AssumptionAExtended P ω F Wset Θ Θ' H 𝒰 B_H L_H0 L_H1 rho_tilde) :
    AssumptionA P ω F Wset Θ H 𝒰 B_H L_H0 L_H1 rho_tilde := by
  rw [assumptionAExtended_iff] at h
  rw [assumptionA_iff]
  rcases h with ⟨hF, ⟨hΘc, hΘconv, hΘne, hWc, hWne⟩,
    ⟨_, _, h𝒰, hΘΘ', hΘ'𝒰, hBH, hL0, hL1, hmeas, hae3⟩, ⟨hae4, hint⟩, h5⟩
  refine ⟨hF, ⟨hΘc, hΘconv, hΘne, hWc, hWne⟩,
    ⟨h𝒰, hΘΘ'.trans hΘ'𝒰, hBH, hL0, hL1, hmeas, ?_⟩, ⟨?_, hint⟩, h5⟩
  · filter_upwards [hae3] with ξ ⟨hcd, hbd, hlip0, hlip1⟩
    exact ⟨hcd, fun θ hθ ↦ hbd θ (hΘΘ' hθ), fun θ₁ h₁ θ₂ h₂ ↦ hlip0 θ₁ (hΘΘ' h₁) θ₂ (hΘΘ' h₂),
      fun θ₁ h₁ θ₂ h₂ ↦ hlip1 θ₁ (hΘΘ' h₁) θ₂ (hΘΘ' h₂)⟩
  · filter_upwards [hae4] with ξ ⟨hpos, hwc⟩
    refine ⟨hpos, ?_⟩
    simpa only [NonsmoothOptimization.isWeaklyConcaveOn_iff,
      NonsmoothOptimization.isWeaklyConvexOn_iff, Pi.neg_apply] using
      (hwc.neg.mono_set hΘΘ' hΘconv)

/-- Almost-everywhere strong measurability of `ξ ↦ H θ (ω ξ)` on `Θ'` under
`AssumptionAExtended`. -/
theorem AssumptionAExtended.aeStronglyMeasurable_on_ext {P : Measure Ξ} {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} {Θ Θ' : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin S))} {B_H L_H0 L_H1 : ℝ} {rho_tilde : Ξ → ℝ}
    (h : AssumptionAExtended P ω F Wset Θ Θ' H 𝒰 B_H L_H0 L_H1 rho_tilde) :
    ∀ θ ∈ Θ', AEStronglyMeasurable (fun ξ ↦ H θ (ω ξ)) P := by
  rw [assumptionAExtended_iff] at h
  rcases h with ⟨_, _, ⟨_, _, _, _, hΘ'𝒰, _, _, _, hmeas, _⟩, _, _⟩
  exact fun θ hθ ↦ hmeas θ (hΘ'𝒰 hθ)

/-- Global Gaussian-perturbation regularity (Erratum 2 repair): `H(·, ω ξ)` is globally `C²`,
globally `L_H0`-Lipschitz, and has globally `L_H1`-Lipschitz Fréchet derivative on `ℝ^S`
`P`-a.e., with joint measurability on `ℝ^S × Ξ`. -/
def AssumptionAZO (P : Measure Ξ) (ω : Ξ → Ω)
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)) (L_H0 L_H1 : ℝ) : Prop :=
  0 ≤ L_H0 ∧ 0 ≤ L_H1 ∧
  Measurable (fun p : EuclideanSpace ℝ (Fin S) × Ξ ↦ H p.1 (ω p.2)) ∧
  ∀ᵐ ξ ∂P, ContDiff ℝ 2 (fun θ ↦ H θ (ω ξ)) ∧
    (∀ θ₁ θ₂ : EuclideanSpace ℝ (Fin S), ‖H θ₁ (ω ξ) - H θ₂ (ω ξ)‖ ≤ L_H0 * ‖θ₁ - θ₂‖) ∧
    (∀ θ₁ θ₂ : EuclideanSpace ℝ (Fin S),
      ‖fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ₁ - fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ₂‖ ≤
        L_H1 * ‖θ₁ - θ₂‖)

/-- Definitional unfolding of `AssumptionAZO`. -/
theorem assumptionAZO_def (P : Measure Ξ) (ω : Ξ → Ω)
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)) (L_H0 L_H1 : ℝ) :
    AssumptionAZO P ω H L_H0 L_H1 =
      (0 ≤ L_H0 ∧ 0 ≤ L_H1 ∧
      Measurable (fun p : EuclideanSpace ℝ (Fin S) × Ξ ↦ H p.1 (ω p.2)) ∧
      ∀ᵐ ξ ∂P, ContDiff ℝ 2 (fun θ ↦ H θ (ω ξ)) ∧
        (∀ θ₁ θ₂ : EuclideanSpace ℝ (Fin S), ‖H θ₁ (ω ξ) - H θ₂ (ω ξ)‖ ≤ L_H0 * ‖θ₁ - θ₂‖) ∧
        (∀ θ₁ θ₂ : EuclideanSpace ℝ (Fin S),
          ‖fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ₁ - fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ₂‖ ≤
            L_H1 * ‖θ₁ - θ₂‖)) := by rw [AssumptionAZO]

/-- Logical characterization of `AssumptionAZO`. -/
@[simp, grind =] theorem assumptionAZO_iff {P : Measure Ξ} {ω : Ξ → Ω}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)} {L_H0 L_H1 : ℝ} :
    AssumptionAZO P ω H L_H0 L_H1 ↔
      0 ≤ L_H0 ∧ 0 ≤ L_H1 ∧
      Measurable (fun p : EuclideanSpace ℝ (Fin S) × Ξ ↦ H p.1 (ω p.2)) ∧
      ∀ᵐ ξ ∂P, ContDiff ℝ 2 (fun θ ↦ H θ (ω ξ)) ∧
        (∀ θ₁ θ₂ : EuclideanSpace ℝ (Fin S), ‖H θ₁ (ω ξ) - H θ₂ (ω ξ)‖ ≤ L_H0 * ‖θ₁ - θ₂‖) ∧
        (∀ θ₁ θ₂ : EuclideanSpace ℝ (Fin S),
          ‖fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ₁ - fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ₂‖ ≤
            L_H1 * ‖θ₁ - θ₂‖) := by rw [assumptionAZO_def]

/-- Assumption B (second-stage oracle assumption). -/
def AssumptionB (P : Measure Ξ) (ω : Ξ → Ω)
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (Wset : Set (EuclideanSpace ℂ (Fin M_U))) (Θ : Set (EuclideanSpace ℝ (Fin S)))
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (𝒰 : Set (EuclideanSpace ℝ (Fin S))) (B_H L_H0 L_H1 : ℝ) (rho_tilde : Ξ → ℝ)
    (WOracle : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)) : Prop :=
  AssumptionA P ω F Wset Θ H 𝒰 B_H L_H0 L_H1 rho_tilde ∧
  AssumptionAZO P ω H L_H0 L_H1 ∧
  (∀ θ ∈ Θ, ∀ᵐ ξ ∂P, WOracle θ (ω ξ) ∈ secondStageArgmax F Wset H θ (ω ξ)) ∧
  Measurable (fun p : EuclideanSpace ℝ (Fin S) × Ξ ↦ WOracle p.1 (ω p.2))

/-- Definitional unfolding of `AssumptionB`. -/
theorem assumptionB_def (P : Measure Ξ) (ω : Ξ → Ω)
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (Wset : Set (EuclideanSpace ℂ (Fin M_U))) (Θ : Set (EuclideanSpace ℝ (Fin S)))
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (𝒰 : Set (EuclideanSpace ℝ (Fin S))) (B_H L_H0 L_H1 : ℝ) (rho_tilde : Ξ → ℝ)
    (WOracle : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)) :
    AssumptionB P ω F Wset Θ H 𝒰 B_H L_H0 L_H1 rho_tilde WOracle =
      (AssumptionA P ω F Wset Θ H 𝒰 B_H L_H0 L_H1 rho_tilde ∧
      AssumptionAZO P ω H L_H0 L_H1 ∧
      (∀ θ ∈ Θ, ∀ᵐ ξ ∂P, WOracle θ (ω ξ) ∈ secondStageArgmax F Wset H θ (ω ξ)) ∧
      Measurable (fun p : EuclideanSpace ℝ (Fin S) × Ξ ↦ WOracle p.1 (ω p.2))) := by
  rw [AssumptionB]

/-- Logical characterization of `AssumptionB`. -/
@[simp, grind =] theorem assumptionB_iff {P : Measure Ξ} {ω : Ξ → Ω}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))} {Θ : Set (EuclideanSpace ℝ (Fin S))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin S))} {B_H L_H0 L_H1 : ℝ} {rho_tilde : Ξ → ℝ}
    {WOracle : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)} :
    AssumptionB P ω F Wset Θ H 𝒰 B_H L_H0 L_H1 rho_tilde WOracle ↔
      AssumptionA P ω F Wset Θ H 𝒰 B_H L_H0 L_H1 rho_tilde ∧
      AssumptionAZO P ω H L_H0 L_H1 ∧
      (∀ θ ∈ Θ, ∀ᵐ ξ ∂P, WOracle θ (ω ξ) ∈ secondStageArgmax F Wset H θ (ω ξ)) ∧
      Measurable (fun p : EuclideanSpace ℝ (Fin S) × Ξ ↦ WOracle p.1 (ω p.2)) := by
  rw [assumptionB_def]

/-- Bias constant `C₁ = 2 * Δ_Θ * B_F * L_H1 * √(M * S)` in the ZoSGA convergence bound. -/
def zosgaC1 (Δ_Θ B_F L_H1 : ℝ) (M S : ℕ) : ℝ :=
  2 * Δ_Θ * B_F * L_H1 * Real.sqrt ((M : ℝ) * (S : ℝ))

/-- Definitional unfolding of `zosgaC1`. -/
theorem zosgaC1_def (Δ_Θ B_F L_H1 : ℝ) (M S : ℕ) :
    zosgaC1 Δ_Θ B_F L_H1 M S = 2 * Δ_Θ * B_F * L_H1 * Real.sqrt ((M : ℝ) * (S : ℝ)) := by
  rw [zosgaC1]

/-- Evaluation lemma for `zosgaC1`. -/
@[simp, grind =] theorem zosgaC1_apply (Δ_Θ B_F L_H1 : ℝ) (M S : ℕ) :
    zosgaC1 Δ_Θ B_F L_H1 M S = 2 * Δ_Θ * B_F * L_H1 * Real.sqrt ((M : ℝ) * (S : ℝ)) := by
  rw [zosgaC1]

/-- Nonnegativity of `zosgaC1` for nonnegative parameters. -/
theorem zosgaC1_nonneg {Δ_Θ B_F L_H1 : ℝ} (hΔ : 0 ≤ Δ_Θ) (hB : 0 ≤ B_F) (hL : 0 ≤ L_H1)
    (M S : ℕ) : 0 ≤ zosgaC1 Δ_Θ B_F L_H1 M S := by
  rw [zosgaC1_apply]; positivity

/-- Variance constant `C₂ = 2 * B_F² * L_H0² * (S² + 2 * S)` in the ZoSGA convergence bound. -/
def zosgaC2 (B_F L_H0 : ℝ) (S : ℕ) : ℝ :=
  2 * B_F ^ 2 * L_H0 ^ 2 * ((S : ℝ) ^ 2 + 2 * (S : ℝ))

/-- Definitional unfolding of `zosgaC2`. -/
theorem zosgaC2_def (B_F L_H0 : ℝ) (S : ℕ) :
    zosgaC2 B_F L_H0 S = 2 * B_F ^ 2 * L_H0 ^ 2 * ((S : ℝ) ^ 2 + 2 * (S : ℝ)) := by
  rw [zosgaC2]

/-- Evaluation lemma for `zosgaC2`. -/
@[simp, grind =] theorem zosgaC2_apply (B_F L_H0 : ℝ) (S : ℕ) :
    zosgaC2 B_F L_H0 S = 2 * B_F ^ 2 * L_H0 ^ 2 * ((S : ℝ) ^ 2 + 2 * (S : ℝ)) := by
  rw [zosgaC2]

/-- Nonnegativity of `zosgaC2`. -/
theorem zosgaC2_nonneg (B_F L_H0 : ℝ) (S : ℕ) : 0 ≤ zosgaC2 B_F L_H0 S := by
  rw [zosgaC2_apply]; positivity

end Assumptions

/-! ### Section IV MISO Downlink Sumrate Maximization and Appendix B Lagrangian -/

section SumrateCaseStudy

variable {S M K : ℕ} {Ω : Type*}

/-- Extract the `M`-dimensional vector for user `k : Fin K` from a stacked `Fin (M * K)`
precoder or channel vector. -/
def userSlice (v : EuclideanSpace ℂ (Fin (M * K))) (k : Fin K) : Fin M → ℂ :=
  fun m ↦ v (finProdFinEquiv (m, k))

/-- Definitional unfolding of `userSlice`. -/
theorem userSlice_def (v : EuclideanSpace ℂ (Fin (M * K))) (k : Fin K) :
    userSlice v k = fun m ↦ v (finProdFinEquiv (m, k)) := by
  funext m; rw [userSlice]

/-- Coordinate evaluation of `userSlice`. -/
@[simp, grind =] theorem userSlice_apply (v : EuclideanSpace ℂ (Fin (M * K))) (k : Fin K)
    (m : Fin M) : userSlice v k m = v (finProdFinEquiv (m, k)) := by rw [userSlice]

/-- Energy conservation across user slices: `∑ k, ∑ m, ‖userSlice v k m‖² = ‖v‖²`. -/
theorem sum_sum_norm_userSlice_sq (v : EuclideanSpace ℂ (Fin (M * K))) :
    ∑ k : Fin K, ∑ m : Fin M, ‖userSlice v k m‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_comm]
  rw [← Fintype.sum_prod_type' (fun m k ↦ ‖userSlice v k m‖ ^ 2)]
  exact Fintype.sum_equiv finProdFinEquiv _ _ fun ⟨m, k⟩ ↦ by simp [userSlice_apply]

/-- Signal-to-interference-plus-noise ratio `SINR_k(W, Hvec)` for user `k`. -/
def sumrateSINR (k : Fin K) (σ_sq : Fin K → ℝ)
    (W Hvec : EuclideanSpace ℂ (Fin (M * K))) : ℝ :=
  ‖∑ m : Fin M, star (userSlice Hvec k m) * userSlice W k m‖ ^ 2 /
    ((∑ j ∈ Finset.univ.erase k,
      ‖∑ m : Fin M, star (userSlice Hvec k m) * userSlice W j m‖ ^ 2) + σ_sq k)

/-- Definitional unfolding of `sumrateSINR`. -/
theorem sumrateSINR_def (k : Fin K) (σ_sq : Fin K → ℝ)
    (W Hvec : EuclideanSpace ℂ (Fin (M * K))) :
    sumrateSINR k σ_sq W Hvec =
      ‖∑ m : Fin M, star (userSlice Hvec k m) * userSlice W k m‖ ^ 2 /
        ((∑ j ∈ Finset.univ.erase k,
          ‖∑ m : Fin M, star (userSlice Hvec k m) * userSlice W j m‖ ^ 2) + σ_sq k) := by
  rw [sumrateSINR]

/-- Evaluation lemma for `sumrateSINR`. -/
@[simp, grind =] theorem sumrateSINR_apply (k : Fin K) (σ_sq : Fin K → ℝ)
    (W Hvec : EuclideanSpace ℂ (Fin (M * K))) :
    sumrateSINR k σ_sq W Hvec =
      ‖∑ m : Fin M, star (userSlice Hvec k m) * userSlice W k m‖ ^ 2 /
        ((∑ j ∈ Finset.univ.erase k,
          ‖∑ m : Fin M, star (userSlice Hvec k m) * userSlice W j m‖ ^ 2) + σ_sq k) := by
  rw [sumrateSINR]

/-- Nonnegativity of `sumrateSINR` when noise variance `σ_sq k ≥ 0`. -/
theorem sumrateSINR_nonneg {k : Fin K} {σ_sq : Fin K → ℝ} (hσ : 0 ≤ σ_sq k)
    (W Hvec : EuclideanSpace ℂ (Fin (M * K))) : 0 ≤ sumrateSINR k σ_sq W Hvec := by
  rw [sumrateSINR_apply]
  exact div_nonneg (sq_nonneg _) (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hσ)

/-- Positivity of `1 + sumrateSINR` when `0 ≤ σ_sq k`. -/
theorem one_add_sumrateSINR_pos {k : Fin K} {σ_sq : Fin K → ℝ} (hσ : 0 ≤ σ_sq k)
    (W Hvec : EuclideanSpace ℂ (Fin (M * K))) : 0 < 1 + sumrateSINR k σ_sq W Hvec :=
  add_pos_of_pos_of_nonneg one_pos (sumrateSINR_nonneg hσ W Hvec)

/-- Weighted sumrate utility `∑ k, α k * log₂(1 + SINR_k(W, Hvec))`. -/
def sumrateUtility (α σ_sq : Fin K → ℝ)
    (W Hvec : EuclideanSpace ℂ (Fin (M * K))) : ℝ :=
  ∑ k : Fin K, α k * (Real.log (1 + sumrateSINR k σ_sq W Hvec) / Real.log 2)

/-- Definitional unfolding of `sumrateUtility`. -/
theorem sumrateUtility_def (α σ_sq : Fin K → ℝ)
    (W Hvec : EuclideanSpace ℂ (Fin (M * K))) :
    sumrateUtility α σ_sq W Hvec =
      ∑ k : Fin K, α k * (Real.log (1 + sumrateSINR k σ_sq W Hvec) / Real.log 2) := by
  rw [sumrateUtility]

/-- Evaluation lemma for `sumrateUtility`. -/
@[simp, grind =] theorem sumrateUtility_apply (α σ_sq : Fin K → ℝ)
    (W Hvec : EuclideanSpace ℂ (Fin (M * K))) :
    sumrateUtility α σ_sq W Hvec =
      ∑ k : Fin K, α k * (Real.log (1 + sumrateSINR k σ_sq W Hvec) / Real.log 2) := by
  rw [sumrateUtility]

/-- Precoder total power ball `{W | ‖W‖ ≤ √P}` corresponding to `‖W‖² ≤ P`. -/
def powerBall (M K : ℕ) (P : ℝ) : Set (EuclideanSpace ℂ (Fin (M * K))) :=
  Metric.closedBall 0 (Real.sqrt P)

/-- Definitional unfolding of `powerBall`. -/
theorem powerBall_def (M K : ℕ) (P : ℝ) :
    powerBall M K P = Metric.closedBall 0 (Real.sqrt P) := by rw [powerBall]

/-- Membership characterization for `powerBall`. -/
@[simp, grind =] theorem mem_powerBall_iff {M K : ℕ} {P : ℝ}
    {W : EuclideanSpace ℂ (Fin (M * K))} :
    W ∈ powerBall M K P ↔ ‖W‖ ≤ Real.sqrt P := by simp [powerBall_def]

/-- Squared-norm membership characterization for `powerBall` when `0 ≤ P`. -/
theorem mem_powerBall_iff_norm_sq_le {M K : ℕ} {P : ℝ} (hP : 0 ≤ P)
    {W : EuclideanSpace ℂ (Fin (M * K))} :
    W ∈ powerBall M K P ↔ ‖W‖ ^ 2 ≤ P := by
  rw [mem_powerBall_iff, Real.le_sqrt (norm_nonneg W) hP]

/-- `powerBall M K P` is compact. -/
theorem isCompact_powerBall (M K : ℕ) (P : ℝ) : IsCompact (powerBall M K P) := by
  rw [powerBall_def]; exact isCompact_closedBall 0 (Real.sqrt P)

/-- `powerBall M K P` is convex. -/
theorem convex_powerBall (M K : ℕ) (P : ℝ) : Convex ℝ (powerBall M K P) := by
  rw [powerBall_def]; exact convex_closedBall 0 (Real.sqrt P)

/-- `powerBall M K P` is nonempty (containing `0`). -/
theorem powerBall_nonempty (M K : ℕ) (P : ℝ) : (powerBall M K P).Nonempty :=
  ⟨0, by simp [Real.sqrt_nonneg]⟩

/-- Repaired second-stage maximization Lagrangian `F(W, H θ w₀) - lam * (‖W‖² - P)` for
`lam ≥ 0`. -/
def ssrmLagrangian {M_U : ℕ}
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (P : ℝ) (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω)
    (W : EuclideanSpace ℂ (Fin M_U)) (lam : ℝ) : ℝ :=
  F W (H θ w₀) - lam * (‖W‖ ^ 2 - P)

/-- Definitional unfolding of `ssrmLagrangian`. -/
theorem ssrmLagrangian_def {M_U : ℕ}
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (P : ℝ) (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω)
    (W : EuclideanSpace ℂ (Fin M_U)) (lam : ℝ) :
    ssrmLagrangian F H P θ w₀ W lam = F W (H θ w₀) - lam * (‖W‖ ^ 2 - P) := by
  rw [ssrmLagrangian]

/-- Evaluation lemma for `ssrmLagrangian`. -/
@[simp, grind =] theorem ssrmLagrangian_apply {M_U : ℕ}
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (P : ℝ) (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω)
    (W : EuclideanSpace ℂ (Fin M_U)) (lam : ℝ) :
    ssrmLagrangian F H P θ w₀ W lam = F W (H θ w₀) - lam * (‖W‖ ^ 2 - P) := by
  rw [ssrmLagrangian]

/-- Source-printed Appendix B Lagrangian `F(W, H θ w₀) + lam * (‖W‖² - P)` with the wrong sign
on the multiplier term (used to witness Erratum 3). -/
def ssrmLagrangianWrongSign {M_U : ℕ}
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (P : ℝ) (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω)
    (W : EuclideanSpace ℂ (Fin M_U)) (lam : ℝ) : ℝ :=
  F W (H θ w₀) + lam * (‖W‖ ^ 2 - P)

/-- Definitional unfolding of `ssrmLagrangianWrongSign`. -/
theorem ssrmLagrangianWrongSign_def {M_U : ℕ}
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (P : ℝ) (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω)
    (W : EuclideanSpace ℂ (Fin M_U)) (lam : ℝ) :
    ssrmLagrangianWrongSign F H P θ w₀ W lam = F W (H θ w₀) + lam * (‖W‖ ^ 2 - P) := by
  rw [ssrmLagrangianWrongSign]

/-- Evaluation lemma for `ssrmLagrangianWrongSign`. -/
@[simp, grind =] theorem ssrmLagrangianWrongSign_apply {M_U : ℕ}
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (P : ℝ) (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω)
    (W : EuclideanSpace ℂ (Fin M_U)) (lam : ℝ) :
    ssrmLagrangianWrongSign F H P θ w₀ W lam = F W (H θ w₀) + lam * (‖W‖ ^ 2 - P) := by
  rw [ssrmLagrangianWrongSign]

end SumrateCaseStudy

end Papers.arxiv_2304_11464
