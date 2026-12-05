module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max-Olivier Hongler, Renaud Rivier, "An
   exact bandit model for the risk-volatility tradeoff", arXiv:2311.13461,
   https://arxiv.org/abs/2311.13461. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoProcess
public import Papers.arxiv_2311_13461.Defs

import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Process.Stopping
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Stopped Itô Process and Discounted Dynkin Formulas for Diffusive Arms

This module develops the stochastic-calculus foundation needed to prove Karatzas's theorem
(Theorem 2.1) and Corollary 2.2 of Max-Olivier Hongler and Renaud Rivier, *An exact bandit model
for the risk-volatility tradeoff* (`arXiv:2311.13461v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* `Papers.«arxiv-2311.13461».solvesPathwiseAdditiveSDE_diffusionArmProcess`,
  `Papers.«arxiv-2311.13461».stronglyAdapted_diffusionArmProcess`,
  `Papers.«arxiv-2311.13461».isItoProcess_diffusionArmProcess`: pathwise SDE solution, strong
  adaptedness, and continuous Brownian Itô-process realization of `diffusionArmProcess`.
* `Papers.«arxiv-2311.13461».isBrownianItoProcess_of_isFilteredPreBrownianReal`,
  `Papers.«arxiv-2311.13461».memLp_sSup_abs_diffusionArmProcess`: Brownian Itô-process
  embedding and finite-horizon Gronwall $L^2$ supremum estimate for `diffusionArmProcess`.
* `Papers.«arxiv-2311.13461».brownianIntegrable_of_abs_le`,
  `Papers.«arxiv-2311.13461».brownianIntegrable_of_abs_le_snd`,
  `Papers.«arxiv-2311.13461».isBrownianItoProcess_of_isItoProcess`: predictable $L^2$ domination
  and upgrade from `IsItoProcess` to `IsBrownianItoProcess`.
* `Papers.«arxiv-2311.13461».stopped_discounted_dynkin_finite`,
  `Papers.«arxiv-2311.13461».stopped_discounted_dynkin_finite_of_dom`: finite-horizon stopped
  discounted Dynkin formulas for $C^2$ functions of `diffusionArmProcess`.
-/

public section

namespace Papers.arxiv_2311_13461

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Brownian Itô-process realization and $L^2$ Gronwall estimate -/

section DiffusionArmIto

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma timeMeasure_eq_restrict_nnvolume (t : ℝ≥0) :
    timeMeasure t = nnvolume.restrict (Ioc 0 t) := by
  rw [timeMeasure_def, nnvolume_def]

private lemma timeMeasure_eq_comap_restrict_Ioc (t : ℝ≥0) :
    (volume.restrict (Ioc 0 (t : ℝ))).comap NNReal.toReal = timeMeasure t := by
  rw [timeMeasure_def t]
  exact NNReal.comap_volume_restrict_Ioc t

/-- Every path of `diffusionArmProcess μ σ W x` solves the pathwise additive-noise SDE with
initial condition `x` when `μ` is Lipschitz and `W` has continuous paths. -/
theorem solvesPathwiseAdditiveSDE_diffusionArmProcess {μ : ℝ → ℝ} {Kμ : ℝ≥0}
    (hLip : LipschitzWith Kμ μ) (σ x : ℝ) {W : ℝ≥0 → Ω → ℝ}
    (hcW : ∀ ω, Continuous (fun t ↦ W t ω)) (ω : Ω) :
    SolvesPathwiseAdditiveSDE μ x (fun s ↦ σ * W s ω)
      (fun t ↦ diffusionArmProcess μ σ W x t ω) := by
  have hc : Continuous (fun s ↦ σ * W s ω) := continuous_const.mul (hcW ω)
  simpa [diffusionArmProcess_def] using
    hLip.solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution x hc

/-- Sample-path continuity of `diffusionArmProcess μ σ W x`. -/
theorem continuous_diffusionArmProcess {μ : ℝ → ℝ} {Kμ : ℝ≥0}
    (hLip : LipschitzWith Kμ μ) (σ x : ℝ) {W : ℝ≥0 → Ω → ℝ}
    (hcW : ∀ ω, Continuous (fun t ↦ W t ω)) (ω : Ω) :
    Continuous (fun t ↦ diffusionArmProcess μ σ W x t ω) :=
  (solvesPathwiseAdditiveSDE_diffusionArmProcess hLip σ x hcW ω).continuous

/-- Strong `ℱ`-adaptedness of `diffusionArmProcess μ σ W x`. -/
theorem stronglyAdapted_diffusionArmProcess {μ : ℝ → ℝ} {Kμ : ℝ≥0}
    (hLip : LipschitzWith Kμ μ) (σ x : ℝ)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ ω, Continuous (fun t ↦ W t ω)) :
    StronglyAdapted ℱ (diffusionArmProcess μ σ W x) := by
  have hW_sa : StronglyAdapted ℱ (fun t ω ↦ σ * W t ω) :=
    fun t ↦ (hW.adapted t).stronglyMeasurable.const_mul σ
  exact hLip.stronglyAdapted_pathwiseAdditiveSDESolution x hW_sa
    (fun ω ↦ continuous_const.mul (hcW ω))

private lemma integral_Ioc_nnvolume_eq_intervalIntegral (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    ∫ s in Ioc 0 t, f s ∂nnvolume = ∫ s in (0 : ℝ)..(t : ℝ), f s.toNNReal := by
  rw [← timeMeasure_eq_restrict_nnvolume t, integral_timeMeasure_eq_setIntegral,
    intervalIntegral.integral_of_le t.coe_nonneg]

/-- `diffusionArmProcess μ σ W x` is a continuous Brownian Itô process driven by `(ℱ, W, P)` with
drift `μ (X_t)` and constant diffusion `σ`. -/
theorem isItoProcess_diffusionArmProcess {μ : ℝ → ℝ} {Kμ : ℝ≥0}
    (hLip : LipschitzWith Kμ μ) (σ x : ℝ)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ ω, Continuous (fun t ↦ W t ω)) :
    IsItoProcess ℱ W P (diffusionArmProcess μ σ W x)
      (fun t ω ↦ μ (diffusionArmProcess μ σ W x t ω)) (fun _ _ ↦ σ) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hX_sa := stronglyAdapted_diffusionArmProcess hLip σ x hW hcW
  have hX_cont : ∀ ω, Continuous (fun t ↦ diffusionArmProcess μ σ W x t ω) :=
    continuous_diffusionArmProcess hLip σ x hcW
  have hX_pred := hX_sa.isStronglyPredictable_of_continuous hX_cont
  have hμ_cont : Continuous μ := hLip.continuous
  have hμX_pred : IsStronglyPredictable ℱ (fun t ω ↦ μ (diffusionArmProcess μ σ W x t ω)) :=
    hμ_cont.comp_stronglyMeasurable hX_pred
  have hμ_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      IntegrableOn (fun s ↦ μ (diffusionArmProcess μ σ W x s ω)) (Ioc 0 T) nnvolume := by
    refine .of_forall fun ω T ↦ ?_
    change Integrable (fun s ↦ μ (diffusionArmProcess μ σ W x s ω)) (nnvolume.restrict (Ioc 0 T))
    rw [← timeMeasure_eq_restrict_nnvolume T]
    have hcont_t : Continuous (fun s : ℝ≥0 ↦ μ (diffusionArmProcess μ σ W x s ω)) :=
      hμ_cont.comp (hX_cont ω)
    have hbdd : ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ≥0) T,
        ‖μ (diffusionArmProcess μ σ W x s ω)‖ ≤ C := by
      obtain ⟨C, hC⟩ :=
        ((isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).image hcont_t).isBounded.subset_closedBall 0
      refine ⟨C, fun s hs ↦ ?_⟩
      have hmem := hC ⟨s, hs, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using hmem
    obtain ⟨C, hC⟩ := hbdd
    have hmem : MemLp (fun s : ℝ≥0 ↦ μ (diffusionArmProcess μ σ W x s ω)) 1 (timeMeasure T) := by
      refine MemLp.of_bound hcont_t.aestronglyMeasurable C ?_
      have hsupp : ∀ᵐ s ∂(timeMeasure T), s ∈ Ioc (0 : ℝ≥0) T := by
        rw [timeMeasure_eq_restrict_nnvolume]
        exact ae_restrict_mem measurableSet_Ioc
      filter_upwards [hsupp] with s hs
      exact hC s ⟨hs.1.le, hs.2⟩
    exact hmem.integrable le_rfl
  have hσ_loc : LocallyBrownianIntegrable ℱ P (fun (_ : ℝ≥0) (_ : Ω) ↦ σ) :=
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
  have hcW_ae : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := .of_forall hcW
  refine ⟨hW, hcW_ae, hX_pred, .of_forall hX_cont, hμX_pred, hμ_int, hσ_loc, ?_⟩
  have hconst := hW.localItoIntegral_const_indist hcW_ae (ξ := fun _ : Ω ↦ σ)
    stronglyMeasurable_const
  filter_upwards [hconst] with ω hcω t
  have hsol := (solvesPathwiseAdditiveSDE_diffusionArmProcess hLip σ x hcW ω).eq_at t
  rw [diffusionArmProcess_zero, integral_Ioc_nnvolume_eq_intervalIntegral, hcω t, hsol]
  ring

/-- A continuous filtered pre-Brownian motion `W` satisfies `IsBrownianItoProcess hW 0 0 1 W`. -/
theorem isBrownianItoProcess_of_isFilteredPreBrownianReal
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    IsBrownianItoProcess hW 0 0 1 W := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hb0 : BrownianIntegrable ℱ P 0 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, MemLp.zero⟩
  have hb1 : BrownianIntegrable ℱ P 1 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  rw [isBrownianItoProcess_iff]
  refine ⟨stronglyMeasurable_const, MemLp.zero, hb0, hb1,
    fun t ↦ (hW.adapted t).stronglyMeasurable, hcW, fun t ↦ ?_⟩
  filter_upwards [hW.itoIntegral_one_indist hcW] with ω hω
  simp [hω t]

private lemma solvesPathwiseAdditiveSDE_const {μ : ℝ → ℝ} (x : ℝ) :
    SolvesPathwiseAdditiveSDE μ x (fun s : ℝ≥0 ↦ -(s : ℝ) * μ x) (fun _ : ℝ≥0 ↦ x) := by
  refine ⟨continuous_const, fun t ↦ ?_⟩
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, NNReal.coe_zero, neg_zero,
    zero_mul]
  ring

/-- Finite-horizon Gronwall $L^2(P)$ bound for the running supremum of
`diffusionArmProcess μ σ W x` on `[0, T]`. -/
theorem memLp_sSup_abs_diffusionArmProcess {μ : ℝ → ℝ} {Kμ : ℝ≥0}
    (hLip : LipschitzWith Kμ μ) (σ x : ℝ) (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ ω, Continuous (fun t ↦ W t ω)) (T : ℝ≥0) :
    ∃ Z : Ω → ℝ, MemLp Z 2 P ∧
      ∀ ω, ∀ t ∈ Icc (0 : ℝ≥0) T, |diffusionArmProcess μ σ W x t ω| ≤ Z ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hW_ito := isBrownianItoProcess_of_isFilteredPreBrownianReal hW (.of_forall hcW)
  have hMW_lp := hW_ito.memLp_sSup_abs_Icc (.of_forall hcW) T
  let M_W : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |W t ω|) '' Icc 0 T)
  let Z : Ω → ℝ :=
    fun ω ↦ |x| + (2 * |σ| * M_W ω + (T : ℝ) * |μ x|) * Real.exp ((Kμ : ℝ) * (T : ℝ))
  have hZ_lp : MemLp Z 2 P :=
    (memLp_const |x|).add
      ((((hMW_lp.const_mul (2 * |σ|)).add (memLp_const ((T : ℝ) * |μ x|)))).mul_const _)
  refine ⟨Z, hZ_lp, fun ω t ht ↦ ?_⟩
  have hbdd_W : BddAbove ((fun s ↦ |W s ω|) '' Icc 0 T) :=
    (isCompact_Icc.image (hcW ω).abs).bddAbove
  let Δ : ℝ := 2 * |σ| * M_W ω + (T : ℝ) * |μ x|
  have hbound_w : ∀ s ≤ T,
      |(σ * W s ω - σ * W 0 ω) - (-(s : ℝ) * μ x - -((0 : ℝ≥0) : ℝ) * μ x)| ≤ Δ :=
    fun s hs ↦ by
      have hWs : |W s ω| ≤ M_W ω := le_csSup hbdd_W ⟨s, ⟨bot_le, hs⟩, rfl⟩
      have hW0 : |W 0 ω| ≤ M_W ω := le_csSup hbdd_W ⟨0, left_mem_Icc.mpr bot_le, rfl⟩
      have hsT : (s : ℝ) ≤ T := hs
      calc |(σ * W s ω - σ * W 0 ω) - (-(s : ℝ) * μ x - -((0 : ℝ≥0) : ℝ) * μ x)|
          = |σ * W s ω + (-σ * W 0 ω + (s : ℝ) * μ x)| := by simp; ring_nf
        _ ≤ |σ * W s ω| + |-σ * W 0 ω + (s : ℝ) * μ x| := abs_add_le _ _
        _ ≤ |σ * W s ω| + (|-σ * W 0 ω| + |(s : ℝ) * μ x|) := by
            linarith [abs_add_le (-σ * W 0 ω) ((s : ℝ) * μ x)]
        _ = |σ| * |W s ω| + |σ| * |W 0 ω| + (s : ℝ) * |μ x| := by
            rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_of_nonneg s.coe_nonneg]; ring
        _ ≤ |σ| * M_W ω + |σ| * M_W ω + (T : ℝ) * |μ x| := by gcongr
        _ = Δ := by dsimp [Δ]; ring
  have hgron := abs_sub_le_of_solvesPathwiseAdditiveSDE_of_bound (K := (Kμ : ℝ)) Kμ.coe_nonneg
    (fun y₁ y₂ ↦ by simpa [Real.dist_eq] using hLip.dist_le_mul y₁ y₂)
    (solvesPathwiseAdditiveSDE_diffusionArmProcess hLip σ x hcW ω)
    (solvesPathwiseAdditiveSDE_const x) (T := T) (Δ := Δ) hbound_w ht.2
  have hW0 : (0 : ℝ) ≤ M_W ω :=
    (abs_nonneg (W 0 ω)).trans (le_csSup hbdd_W ⟨0, left_mem_Icc.mpr bot_le, rfl⟩)
  have hΔ0 : 0 ≤ Δ := by dsimp [Δ]; positivity
  have hexp_le : Real.exp ((Kμ : ℝ) * (t : ℝ)) * (|x - x| + Δ) ≤
      Δ * Real.exp ((Kμ : ℝ) * (T : ℝ)) := by
    rw [sub_self, abs_zero, zero_add, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 Kμ.coe_nonneg)) hΔ0
  have hsub := hgron.trans hexp_le
  calc |diffusionArmProcess μ σ W x t ω|
      = |x + (diffusionArmProcess μ σ W x t ω - x)| := by ring_nf
    _ ≤ |x| + |diffusionArmProcess μ σ W x t ω - x| := abs_add_le _ _
    _ ≤ Z ω := add_le_add (le_refl |x|) hsub

end DiffusionArmIto

/-! ### 2. `BrownianIntegrable` criteria and `IsItoProcess` → `IsBrownianItoProcess` upgrade -/

section BrownianIntegrableUpgrade

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- A strongly predictable process dominated on each horizon `[0, T]` by an $L^2(P)$ random
variable `Z_T` belongs to `BrownianIntegrable ℱ P`. -/
theorem brownianIntegrable_of_abs_le_snd [IsProbabilityMeasure P] {H : ℝ≥0 → Ω → ℝ}
    (hH_pred : IsStronglyPredictable ℱ H)
    (hdom : ∀ T : ℝ≥0, ∃ Z : Ω → ℝ, MemLp Z 2 P ∧ ∀ t ∈ Icc (0 : ℝ≥0) T, ∀ ω, |H t ω| ≤ Z ω) :
    BrownianIntegrable ℱ P H := by
  refine ⟨hH_pred, fun T ↦ ?_⟩
  rw [timeMeasure_eq_comap_restrict_Ioc T]
  obtain ⟨Z, hZ_lp, hZ_bd⟩ := hdom T
  have hZ_prod : MemLp (fun p : ℝ≥0 × Ω ↦ Z p.2) 2 ((timeMeasure T).prod P) :=
    hZ_lp.comp_snd (timeMeasure T)
  refine hZ_prod.mono (hH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable ?_
  have hIoc : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), p.1 ∈ Ioc (0 : ℝ≥0) T := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst),
      timeMeasure_eq_restrict_nnvolume]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact .of_forall fun _ ↦ hs
  filter_upwards [hIoc] with ⟨s, ω⟩ hp
  change ‖H s ω‖ ≤ ‖Z ω‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (hZ_bd s ⟨hp.1.le, hp.2⟩ ω).trans (le_abs_self _)

/-- Every uniformly bounded strongly predictable process belongs to `BrownianIntegrable ℱ P`. -/
theorem brownianIntegrable_of_abs_le [IsProbabilityMeasure P] {H : ℝ≥0 → Ω → ℝ}
    (hH_pred : IsStronglyPredictable ℱ H) {C : ℝ} (hC : ∀ t ω, |H t ω| ≤ C) :
    BrownianIntegrable ℱ P H :=
  brownianIntegrable_of_abs_le_snd hH_pred fun _ ↦ ⟨fun _ ↦ C, memLp_const C, fun t _ ω ↦ hC t ω⟩

/-- Upgrade an `IsItoProcess` to an `IsBrownianItoProcess` once its initial value is in $L^2(P)$ and
its drift and diffusion are `BrownianIntegrable`. -/
theorem isBrownianItoProcess_of_isItoProcess {Y bY σY : ℝ≥0 → Ω → ℝ}
    (hY : IsItoProcess ℱ W P Y bY σY) (hY₀ : MemLp (Y 0) 2 P)
    (hbY : BrownianIntegrable ℱ P bY) (hσY : BrownianIntegrable ℱ P σY) :
    IsBrownianItoProcess hY.isFilteredPreBrownian (Y 0) bY σY Y := by
  have hW := hY.isFilteredPreBrownian
  rw [isBrownianItoProcess_iff]
  refine ⟨hY.stronglyAdapted_X 0, hY₀, hbY, hσY, hY.stronglyAdapted_X, hY.ae_continuous_X,
    fun t ↦ ?_⟩
  have hito := hW.localItoIntegral_eq_itoIntegral_indist hY.ae_continuous_W hσY
  filter_upwards [hY.eq_indist, hito] with ω hYω hIω
  rw [hYω t, hIω t, timeMeasure_eq_restrict_nnvolume t]

end BrownianIntegrableUpgrade

/-! ### 3. Stopped discounted Dynkin formulas -/

section StoppedDynkin

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma integral_Ioc_exp_neg_const (α c u T : ℝ) (huT : u ≤ T) :
    ∫ s in Ioc u T, (-α * Real.exp (-α * s)) * c =
      (Real.exp (-α * T) - Real.exp (-α * u)) * c := by
  rw [← intervalIntegral.integral_of_le huT, intervalIntegral.integral_mul_const]
  have hderiv : ∀ s ∈ uIcc u T,
      HasDerivAt (fun r ↦ Real.exp (-α * r)) (-α * Real.exp (-α * s)) s :=
    fun s _ ↦ (((hasDerivAt_id s).const_mul (-α)).exp).congr_deriv (by simp only [id_eq]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable u T)]

private lemma measurable_untopD_zero :
    Measurable (fun x : WithTop ℝ≥0 ↦ x.untopD 0) := by
  refine measurable_of_Iic fun a ↦ ?_
  have hset : (fun x : WithTop ℝ≥0 ↦ x.untopD 0) ⁻¹' Iic a =
      {⊤} ∪ Set.Iic (a : WithTop ℝ≥0) := by
    ext x
    cases x with
    | top => simp
    | coe r =>
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff,
        WithTop.untopD_coe, WithTop.coe_ne_top, WithTop.coe_le_coe, false_or]
  rw [hset]
  exact (measurableSet_singleton ⊤).union measurableSet_Iic

private lemma measurableSet_toNNReal_le (τ₀ : WithTop ℝ≥0) :
    MeasurableSet {s : ℝ | (s.toNNReal : WithTop ℝ≥0) ≤ τ₀} := by
  cases τ₀ with
  | top => simp only [le_top, Set.ofPred_true, MeasurableSet.univ]
  | coe r =>
    have h : {s : ℝ | (s.toNNReal : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0)} =
        Real.toNNReal ⁻¹' Iic r := by
      ext s
      exact WithTop.coe_le_coe
    rw [h]
    exact measurableSet_Iic.preimage continuous_real_toNNReal.measurable

private lemma stopped_time_pathwise_identity {α σ : ℝ} (hα : 0 < α) {μ F : ℝ → ℝ}
    {X : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {T : ℝ≥0} (ω : Ω)
    (hF_cont : Continuous F) (hF_d1 : Continuous (deriv F)) (hF_d2 : Continuous (deriv (deriv F)))
    (hμ_cont : Continuous μ) (hX_cont : Continuous (fun t ↦ X t ω)) :
    let Y := MeasureTheory.stoppedProcess (fun t ω' ↦ F (X t ω')) τ
    let bY : ℝ≥0 → Ω → ℝ := fun t ω' ↦ if (t : WithTop ℝ≥0) ≤ τ ω' then
      deriv F (X t ω') * μ (X t ω') + (1 / 2) * deriv (deriv F) (X t ω') * σ ^ 2 else 0
    Real.exp (-α * (T : ℝ)) * Y T ω -
        ∫ s in Ioc (0 : ℝ) (T : ℝ),
          ((-α * Real.exp (-α * s)) * Y s.toNNReal ω + Real.exp (-α * s) * bY s.toNNReal ω) =
      Real.exp (-α * (((min (T : WithTop ℝ≥0) (τ ω)).untopD 0 : ℝ≥0) : ℝ)) *
          F (X ((min (T : WithTop ℝ≥0) (τ ω)).untopD 0) ω) -
        ∫ s in Ioc (0 : ℝ) (T : ℝ),
          if (s.toNNReal : WithTop ℝ≥0) ≤ τ ω then
            Real.exp (-α * s) * discountedGenerator σ μ α F (X s.toNNReal ω)
          else 0 := by
  intro Y bY
  let lhs_g : ℝ → ℝ := fun s ↦
    (-α * Real.exp (-α * s)) * Y s.toNNReal ω + Real.exp (-α * s) * bY s.toNNReal ω
  let rhs_g : ℝ → ℝ := fun s ↦
    if (s.toNNReal : WithTop ℝ≥0) ≤ τ ω then
      Real.exp (-α * s) * discountedGenerator σ μ α F (X s.toNNReal ω)
    else 0
  have hint_lhs : IntegrableOn lhs_g (Ioc (0 : ℝ) (T : ℝ)) := by
    have hY_cont : Continuous (fun s : ℝ ↦ Y s.toNNReal ω) :=
      (continuous_stoppedProcess (X := fun t ω' ↦ F (X t ω'))
        (hF_cont.comp hX_cont) τ).comp continuous_real_toNNReal
    have hbY_bd : ∃ B : ℝ, ∀ s ∈ Ioc (0 : ℝ) (T : ℝ), |bY s.toNNReal ω| ≤ B := by
      let b0 : ℝ → ℝ := fun r ↦
        deriv F (X r.toNNReal ω) * μ (X r.toNNReal ω) +
          (1 / 2) * deriv (deriv F) (X r.toNNReal ω) * σ ^ 2
      have hb0_cont : Continuous b0 :=
        ((hF_d1.comp (hX_cont.comp continuous_real_toNNReal)).mul
          (hμ_cont.comp (hX_cont.comp continuous_real_toNNReal))).add
          (((continuous_const.mul (hF_d2.comp (hX_cont.comp continuous_real_toNNReal))).mul
            continuous_const))
      obtain ⟨B, hB⟩ :=
        ((isCompact_Icc (a := (0 : ℝ)) (b := (T : ℝ))).image hb0_cont).isBounded.subset_closedBall 0
      refine ⟨max B 0, fun s hs ↦ ?_⟩
      dsimp only [bY]
      split_ifs with hle
      · have hmem := hB ⟨s, ⟨hs.1.le, hs.2⟩, rfl⟩
        simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
        exact hmem.trans (le_max_left _ _)
      · simp
    obtain ⟨B, hB⟩ := hbY_bd
    have hbY_meas : AEStronglyMeasurable (fun s : ℝ ↦ bY s.toNNReal ω)
        (volume.restrict (Ioc (0 : ℝ) (T : ℝ))) := by
      have hset : MeasurableSet {s : ℝ | (s.toNNReal : WithTop ℝ≥0) ≤ τ ω} :=
        measurableSet_toNNReal_le (τ ω)
      refine Measurable.aestronglyMeasurable ?_
      refine Measurable.ite hset ?_ measurable_const
      exact (((hF_d1.comp (hX_cont.comp continuous_real_toNNReal)).mul
        (hμ_cont.comp (hX_cont.comp continuous_real_toNNReal))).add
        ((continuous_const.mul (hF_d2.comp (hX_cont.comp continuous_real_toNNReal))).mul
          continuous_const)).measurable
    have hY_int : IntegrableOn (fun s ↦ (-α * Real.exp (-α * s)) * Y s.toNNReal ω)
        (Ioc (0 : ℝ) (T : ℝ)) :=
      ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
        hY_cont).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hbY_int : IntegrableOn (fun s ↦ Real.exp (-α * s) * bY s.toNNReal ω)
        (Ioc (0 : ℝ) (T : ℝ)) := by
      refine (integrableOn_const (C := B) (hs := measure_Ioc_lt_top.ne)).mono' ?_ ?_
      · exact ((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).aestronglyMeasurable).mul hbY_meas
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-α * s) * |bY s.toNNReal ω|
            ≤ 1 * B := mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith [hs.1])) (hB s hs)
              (abs_nonneg _) zero_le_one
          _ = B := one_mul B
    exact hY_int.add hbY_int
  have hint_rhs : IntegrableOn rhs_g (Ioc (0 : ℝ) (T : ℝ)) := by
    let g0 : ℝ → ℝ := fun s ↦
      Real.exp (-α * s) * discountedGenerator σ μ α F (X s.toNNReal ω)
    have hg0_cont : Continuous g0 := by
      have hg0_eq : g0 = fun s ↦ Real.exp (-α * s) *
          ((1 / 2 : ℝ) * σ ^ 2 * deriv (deriv F) (X s.toNNReal ω) +
            μ (X s.toNNReal ω) * deriv F (X s.toNNReal ω) - α * F (X s.toNNReal ω)) :=
        funext fun s ↦ by simp only [g0, discountedGenerator_apply]; ring
      rw [hg0_eq]
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (((continuous_const.mul (hF_d2.comp (hX_cont.comp continuous_real_toNNReal))).add
          ((hμ_cont.comp (hX_cont.comp continuous_real_toNNReal)).mul
            (hF_d1.comp (hX_cont.comp continuous_real_toNNReal)))).sub
          (continuous_const.mul (hF_cont.comp (hX_cont.comp continuous_real_toNNReal))))
    have hset : MeasurableSet {s : ℝ | (s.toNNReal : WithTop ℝ≥0) ≤ τ ω} :=
      measurableSet_toNNReal_le (τ ω)
    exact (hg0_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator
      hset |>.congr_fun (fun s _ ↦ by
        simp only [rhs_g, Set.indicator, Set.mem_ofPred_eq, g0]) measurableSet_Ioc
  by_cases hT : (T : WithTop ℝ≥0) ≤ τ ω
  · have hmin : (min (T : WithTop ℝ≥0) (τ ω)).untopD 0 = T := by
      rw [min_eq_left hT]; rfl
    have hYT : Y T ω = F (X T ω) := stoppedProcess_eq_of_le hT
    have heq : EqOn lhs_g rhs_g (Ioc (0 : ℝ) (T : ℝ)) := fun s hs ↦ by
      have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
      have hsτ : (s.toNNReal : WithTop ℝ≥0) ≤ τ ω := (WithTop.coe_le_coe.mpr hsT).trans hT
      dsimp only [lhs_g, rhs_g, Y, bY]
      simp only [stoppedProcess_eq_of_le hsτ, discountedGenerator_apply, hsτ, ↓reduceIte]
      ring
    rw [hmin, hYT, setIntegral_congr_fun measurableSet_Ioc heq]
  · have hlt : τ ω < (T : WithTop ℝ≥0) := lt_of_not_ge hT
    cases hτ : τ ω with
    | top => exact absurd (hτ ▸ le_top) hT
    | coe u =>
      have huT_nn : u < T := WithTop.coe_lt_coe.mp (by rwa [hτ] at hlt)
      have huT : (u : ℝ) < (T : ℝ) := huT_nn
      have hmin : (min (T : WithTop ℝ≥0) (u : WithTop ℝ≥0)).untopD 0 = u := by
        rw [← WithTop.coe_min, min_eq_right huT_nn.le, WithTop.untopD_coe]
      have hYT : Y T ω = F (X u ω) := by
        rw [show Y T ω = F (X (τ ω).untopA ω) from
          stoppedProcess_eq_of_ge (by rw [hτ, WithTop.coe_le_coe]; exact huT_nn.le), hτ]
        rfl
      have hsplit : Ioc (0 : ℝ) (T : ℝ) = Ioc (0 : ℝ) (u : ℝ) ∪ Ioc (u : ℝ) (T : ℝ) :=
        (Ioc_union_Ioc_eq_Ioc u.coe_nonneg huT.le).symm
      have hint_l1 : IntegrableOn lhs_g (Ioc (0 : ℝ) (u : ℝ)) :=
        hint_lhs.mono_set (Ioc_subset_Ioc_right huT.le)
      have hint_l2 : IntegrableOn lhs_g (Ioc (u : ℝ) (T : ℝ)) :=
        hint_lhs.mono_set (Ioc_subset_Ioc_left u.coe_nonneg)
      have hint_r1 : IntegrableOn rhs_g (Ioc (0 : ℝ) (u : ℝ)) :=
        hint_rhs.mono_set (Ioc_subset_Ioc_right huT.le)
      have hint_r2 : IntegrableOn rhs_g (Ioc (u : ℝ) (T : ℝ)) :=
        hint_rhs.mono_set (Ioc_subset_Ioc_left u.coe_nonneg)
      have h_disj : Disjoint (Ioc (0 : ℝ) (u : ℝ)) (Ioc (u : ℝ) (T : ℝ)) :=
        Ioc_disjoint_Ioc_of_le le_rfl
      have h_eq1 : EqOn lhs_g rhs_g (Ioc (0 : ℝ) (u : ℝ)) := fun s hs ↦ by
        have hsu : (s.toNNReal : WithTop ℝ≥0) ≤ τ ω := by
          rw [hτ, WithTop.coe_le_coe]
          exact Real.toNNReal_le_iff_le_coe.mpr hs.2
        dsimp only [lhs_g, rhs_g, Y, bY]
        simp only [stoppedProcess_eq_of_le hsu, discountedGenerator_apply, hsu, ↓reduceIte]
        ring
      have h_eq2 : EqOn lhs_g (fun s ↦ (-α * Real.exp (-α * s)) * F (X u ω))
          (Ioc (u : ℝ) (T : ℝ)) := fun s hs ↦ by
        have hus : ¬ ((s.toNNReal : WithTop ℝ≥0) ≤ τ ω) := by
          rw [hτ, WithTop.coe_le_coe, not_le]
          have hs_pos : 0 < s := lt_of_le_of_lt u.coe_nonneg hs.1
          change (u : ℝ) < (s.toNNReal : ℝ)
          rw [Real.coe_toNNReal s hs_pos.le]
          exact hs.1
        have hus' : ¬ (s.toNNReal ≤ u) := fun h ↦ hus (by rw [hτ]; exact WithTop.coe_le_coe.mpr h)
        dsimp only [lhs_g, Y, bY]
        rw [stoppedProcess_eq_of_ge (lt_of_not_ge hus).le]
        simp only [hτ, WithTop.coe_le_coe, hus', ↓reduceIte, mul_zero, add_zero]
        rfl
      have h_r2 : EqOn rhs_g (fun _ ↦ 0) (Ioc (u : ℝ) (T : ℝ)) := fun s hs ↦ by
        have hus : ¬ ((s.toNNReal : WithTop ℝ≥0) ≤ τ ω) := by
          rw [hτ, WithTop.coe_le_coe, not_le]
          have hs_pos : 0 < s := lt_of_le_of_lt u.coe_nonneg hs.1
          change (u : ℝ) < (s.toNNReal : ℝ)
          rw [Real.coe_toNNReal s hs_pos.le]
          exact hs.1
        dsimp only [rhs_g]
        simp only [hus, ↓reduceIte]
      have h_lhs_def : Real.exp (-α * (T : ℝ)) * Y T ω -
          ∫ s in Ioc (0 : ℝ) (T : ℝ),
            ((-α * Real.exp (-α * s)) * Y s.toNNReal ω + Real.exp (-α * s) * bY s.toNNReal ω) =
          Real.exp (-α * (T : ℝ)) * Y T ω - ∫ s in Ioc (0 : ℝ) (T : ℝ), lhs_g s := rfl
      have h_rhs_def :
          (∫ s in Ioc (0 : ℝ) (T : ℝ),
            if (s.toNNReal : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0) then
              Real.exp (-α * s) * discountedGenerator σ μ α F (X s.toNNReal ω)
            else 0) =
          ∫ s in Ioc (0 : ℝ) (T : ℝ), rhs_g s := by
        simp only [rhs_g, hτ]
      rw [h_lhs_def, h_rhs_def, hmin, hYT, hsplit,
        setIntegral_union h_disj measurableSet_Ioc hint_l1 hint_l2,
        setIntegral_union h_disj measurableSet_Ioc hint_r1 hint_r2,
        setIntegral_congr_fun measurableSet_Ioc h_eq1,
        setIntegral_congr_fun measurableSet_Ioc h_eq2,
        setIntegral_congr_fun measurableSet_Ioc h_r2, integral_zero, add_zero,
        integral_Ioc_exp_neg_const α (F (X u ω)) u T huT.le]
      ring

/-- **Finite-horizon stopped discounted Dynkin formula**: if `Y = stoppedProcess (F ∘ X) τ`
has `BrownianIntegrable` stopped drift and diffusion, then for every horizon `T : ℝ≥0`,
$F(x) = \mathbb{E}[e^{-\alpha (T \wedge \tau)} F(X_{T \wedge \tau})] -
\mathbb{E}[\int_0^{T \wedge \tau} e^{-\alpha s} \mathcal{L}_\alpha[F](X_s)\,\mathrm{d}s]$. -/
theorem stopped_discounted_dynkin_finite {σ α x : ℝ} (hα : 0 < α) {μ F : ℝ → ℝ}
    {Kμ : ℝ≥0} (hLip : LipschitzWith Kμ μ) (hF : ContDiff ℝ 2 F)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ ω, Continuous (fun t ↦ W t ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (hb : BrownianIntegrable ℱ P (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
      deriv F (diffusionArmProcess μ σ W x t ω) * μ (diffusionArmProcess μ σ W x t ω) +
        (1 / 2) * deriv (deriv F) (diffusionArmProcess μ σ W x t ω) * σ ^ 2 else 0))
    (hσb : BrownianIntegrable ℱ P (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
      deriv F (diffusionArmProcess μ σ W x t ω) * σ else 0))
    (T : ℝ≥0) :
    F x =
      ∫ ω, Real.exp (-α * (((min (T : WithTop ℝ≥0) (τ ω)).untopD 0 : ℝ≥0) : ℝ)) *
          F (diffusionArmProcess μ σ W x ((min (T : WithTop ℝ≥0) (τ ω)).untopD 0) ω) ∂P -
        ∫ ω, (∫ s in Ioc (0 : ℝ) (T : ℝ),
          if (s.toNNReal : WithTop ℝ≥0) ≤ τ ω then
            Real.exp (-α * s) *
              discountedGenerator σ μ α F (diffusionArmProcess μ σ W x s.toNNReal ω)
          else 0) ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let X := diffusionArmProcess μ σ W x
  let Y := MeasureTheory.stoppedProcess (fun t ω ↦ F (X t ω)) τ
  let bY : ℝ≥0 → Ω → ℝ := fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
    deriv F (X t ω) * μ (X t ω) + (1 / 2) * deriv (deriv F) (X t ω) * σ ^ 2 else 0
  let σY : ℝ≥0 → Ω → ℝ := fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then deriv F (X t ω) * σ else 0
  have hX_sa := stronglyAdapted_diffusionArmProcess hLip σ x hW hcW
  have hX_cont := continuous_diffusionArmProcess hLip σ x hcW
  have hX_pred : IsStronglyPredictable ℱ X := hX_sa.isStronglyPredictable_of_continuous hX_cont
  have hX_ito := isItoProcess_diffusionArmProcess hLip σ x hW hcW
  have hY_ito := (hX_ito.comp_contDiff hF).stoppedProcess hτ
  have hY0 : ∀ ω, Y 0 ω = F x := fun ω ↦ by
    have hle : ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω := WithTop.coe_zero (α := ℝ≥0) ▸ bot_le
    simp only [Y, stoppedProcess_eq_of_le hle, X, diffusionArmProcess_zero]
  have hY0_fun : Y 0 = fun _ ↦ F x := funext hY0
  have hY_br : IsBrownianItoProcess hW (fun _ ↦ F x) bY σY Y := by
    have hbr : IsBrownianItoProcess hW (Y 0) bY σY Y :=
      isBrownianItoProcess_of_isItoProcess hY_ito
        (by
          rw [show stoppedProcess (fun t ω ↦ F (X t ω)) τ 0 = fun _ ↦ F x from hY0_fun]
          exact memLp_const (F x)) hb hσb
    rwa [hY0_fun] at hbr
  have h1_br : IsBrownianItoProcess hW 1 0 0 1 := by
    rw [isBrownianItoProcess_iff]
    refine ⟨stronglyMeasurable_const, memLp_const 1,
      (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, MemLp.zero⟩,
      (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, MemLp.zero⟩,
      fun _ ↦ stronglyMeasurable_const, .of_forall fun _ ↦ continuous_const, fun t ↦ ?_⟩
    filter_upwards [hW.itoIntegral_zero_indist (.of_forall hcW)] with ω h0
    simpa using h0 t
  let f : ℝ → ℝ := fun s ↦ Real.exp (-α * s)
  let f' : ℝ → ℝ := fun s ↦ -α * Real.exp (-α * s)
  have hf : ∀ s ∈ Icc (0 : ℝ) (T : ℝ), HasDerivWithinAt f (f' s) (Icc (0 : ℝ) (T : ℝ)) s :=
    fun s _ ↦ (((hasDerivAt_id s).const_mul (-α)).exp.congr_deriv
      (by simp only [id_eq]; ring)).hasDerivWithinAt
  have hf' : ContinuousOn f' (Icc (0 : ℝ) (T : ℝ)) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).continuousOn
  have hibp := hY_br.integral_mul_det_eq (.of_forall hcW) h1_br T hf hf'
  simp only [Pi.one_apply, Pi.zero_apply, mul_one, mul_zero, add_zero, zero_add] at hibp
  have hf0 : f 0 = 1 := by simp [f]
  have hfT : f (T : ℝ) = Real.exp (-α * (T : ℝ)) := rfl
  rw [hf0, hfT, integral_const, smul_eq_mul, probReal_univ, one_mul, one_mul,
    ← integral_const_mul] at hibp
  have hY_bi : BrownianIntegrable ℱ P Y := by
    refine brownianIntegrable_of_abs_le_snd hY_ito.isStronglyPredictable_X fun T' ↦ ?_
    refine ⟨fun ω ↦ sSup ((fun t ↦ |Y t ω|) '' Icc 0 T'),
      hY_br.memLp_sSup_abs_Icc (.of_forall hcW) T', fun t ht ω ↦ ?_⟩
    have hYc : Continuous (fun s ↦ |Y s ω|) :=
      (continuous_stoppedProcess (X := fun t ω' ↦ F (X t ω'))
        (hF.continuous.comp (hX_cont ω)) τ).abs
    exact le_csSup (isCompact_Icc.image hYc).bddAbove ⟨t, ht, rfl⟩
  have hY_int : Integrable (Function.uncurry Y) ((timeMeasure T).prod P) := by
    have hmem := hY_bi.memLp T
    rw [timeMeasure_eq_comap_restrict_Ioc T] at hmem
    exact hmem.integrable one_le_two
  have hb_int : Integrable (Function.uncurry bY) ((timeMeasure T).prod P) := by
    have hmem := hb.memLp T
    rw [timeMeasure_eq_comap_restrict_Ioc T] at hmem
    exact hmem.integrable one_le_two
  let g : ℝ≥0 × Ω → ℝ := fun p ↦ f' (p.1 : ℝ) * Y p.1 p.2 + f (p.1 : ℝ) * bY p.1 p.2
  have hg_int : Integrable g ((timeMeasure T).prod P) := by
    have hf'_bd : ∃ M₁ : ℝ, ∀ s : ℝ≥0, s ∈ Ioc 0 T → |f' (s : ℝ)| ≤ M₁ :=
      ⟨α, fun s _ ↦ by
        rw [abs_mul, abs_neg, abs_of_pos hα, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right hα.le
          (Real.exp_le_one_iff.mpr (by nlinarith [s.coe_nonneg]))⟩
    have hf_bd : ∃ M₂ : ℝ, ∀ s : ℝ≥0, s ∈ Ioc 0 T → |f (s : ℝ)| ≤ M₂ :=
      ⟨1, fun s _ ↦ by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith [s.coe_nonneg])⟩
    obtain ⟨M₁, hM₁⟩ := hf'_bd; obtain ⟨M₂, hM₂⟩ := hf_bd
    have hIoc : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), p.1 ∈ Ioc (0 : ℝ≥0) T := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst),
        timeMeasure_eq_restrict_nnvolume]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact .of_forall fun _ ↦ hs
    have hi1 : Integrable (fun p : ℝ≥0 × Ω ↦ f' (p.1 : ℝ) * Y p.1 p.2)
        ((timeMeasure T).prod P) := by
      refine (hY_int.abs.const_mul M₁).mono'
        (((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
          NNReal.continuous_coe))).measurable.comp measurable_fst).aestronglyMeasurable.mul
          hY_int.aestronglyMeasurable) ?_
      filter_upwards [hIoc] with p hp
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hM₁ p.1 hp) (abs_nonneg (Y p.1 p.2))
    have hi2 : Integrable (fun p : ℝ≥0 × Ω ↦ f (p.1 : ℝ) * bY p.1 p.2)
        ((timeMeasure T).prod P) := by
      refine (hb_int.abs.const_mul M₂).mono'
        (((Real.continuous_exp.comp (continuous_const.mul
          NNReal.continuous_coe)).measurable.comp measurable_fst).aestronglyMeasurable.mul
          hb_int.aestronglyMeasurable) ?_
      filter_upwards [hIoc] with p hp
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hM₂ p.1 hp) (abs_nonneg (bY p.1 p.2))
    exact hi1.add hi2
  have hae_s : (fun s : ℝ≥0 ↦ f' (s : ℝ) * ∫ ω, Y s ω ∂P + f (s : ℝ) * ∫ ω, bY s ω ∂P) =ᵐ[
      timeMeasure T] fun s : ℝ≥0 ↦ ∫ ω, g (s, ω) ∂P := by
    filter_upwards [hY_int.prod_right_ae, hb_int.prod_right_ae] with s hYs hbYs
    simp only [Function.uncurry_apply_pair] at hYs hbYs
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hYs.const_mul _) (hbYs.const_mul _)]
  have hrhs_eq :
      (∫ s in Ioc (0 : ℝ) (T : ℝ),
        (f' s * ∫ ω, Y s.toNNReal ω ∂P + f s * ∫ ω, bY s.toNNReal ω ∂P)) =
      ∫ ω, (∫ s in Ioc (0 : ℝ) (T : ℝ),
        (f' s * Y s.toNNReal ω + f s * bY s.toNNReal ω)) ∂P := by
    have hL : (∫ s in Ioc (0 : ℝ) (T : ℝ),
          (f' s * ∫ ω, Y s.toNNReal ω ∂P + f s * ∫ ω, bY s.toNNReal ω ∂P)) =
        ∫ s, (f' (s : ℝ) * ∫ ω, Y s ω ∂P + f (s : ℝ) * ∫ ω, bY s ω ∂P) ∂(timeMeasure T) := by
      rw [integral_timeMeasure_eq_setIntegral T]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [Real.coe_toNNReal s hs.1.le]
    have hR : (∫ ω, (∫ s in Ioc (0 : ℝ) (T : ℝ),
          (f' s * Y s.toNNReal ω + f s * bY s.toNNReal ω)) ∂P) =
        ∫ ω, (∫ s, g (s, ω) ∂(timeMeasure T)) ∂P := by
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only
      rw [integral_timeMeasure_eq_setIntegral T (fun s ↦ g (s, ω))]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      simp only [g, Real.coe_toNNReal s hs.1.le]
    rw [hL, hR, integral_congr_ae hae_s, ← integral_prod g hg_int, integral_prod_symm g hg_int]
  let A : Ω → ℝ := fun ω ↦ Real.exp (-α * (T : ℝ)) * Y T ω
  let B : Ω → ℝ := fun ω ↦ ∫ s in Ioc (0 : ℝ) (T : ℝ),
    (f' s * Y s.toNNReal ω + f s * bY s.toNNReal ω)
  let uτ : Ω → ℝ≥0 := fun ω ↦ (min (T : WithTop ℝ≥0) (τ ω)).untopD 0
  let C : Ω → ℝ := fun ω ↦ Real.exp (-α * (uτ ω : ℝ)) * F (X (uτ ω) ω)
  let D : Ω → ℝ := fun ω ↦ ∫ s in Ioc (0 : ℝ) (T : ℝ),
    if (s.toNNReal : WithTop ℝ≥0) ≤ τ ω then
      Real.exp (-α * s) * discountedGenerator σ μ α F (X s.toNNReal ω) else 0
  have hA_int : Integrable A P :=
    ((hY_br.memLp (.of_forall hcW) T).integrable one_le_two).const_mul _
  have hB_int : Integrable B P := by
    have hB_eq : B = fun ω ↦ ∫ s, g (s, ω) ∂(timeMeasure T) := by
      ext ω
      rw [integral_timeMeasure_eq_setIntegral T (fun s ↦ g (s, ω))]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      simp only [g, Real.coe_toNNReal s hs.1.le]
    rw [hB_eq]
    exact hg_int.integral_prod_right
  have huτ_meas : Measurable uτ :=
    measurable_untopD_zero.comp (measurable_const.min hτ.measurable')
  have hC_int : Integrable C P := by
    have hM_lp := hY_br.memLp_sSup_abs_Icc (.of_forall hcW) T
    have hM_int : Integrable (fun ω ↦ sSup ((fun t ↦ |Y t ω|) '' Icc 0 T)) P :=
      hM_lp.integrable one_le_two
    have hC_meas : StronglyMeasurable C := by
      have hexp_meas : StronglyMeasurable (fun ω ↦ Real.exp (-α * (uτ ω : ℝ))) :=
        ((Real.continuous_exp.comp
          (continuous_const.mul NNReal.continuous_coe)).measurable.comp
          huτ_meas).stronglyMeasurable
      have hFX_meas : StronglyMeasurable (fun ω ↦ F (X (uτ ω) ω)) :=
        (hF.continuous.comp_stronglyMeasurable
          (hX_pred.mono ℱ.predictable_le_prod)).comp_measurable
          (huτ_meas.prodMk measurable_id)
      exact hexp_meas.mul hFX_meas
    refine hM_int.mono' hC_meas.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    have hu_le_T : uτ ω ≤ T := by
      dsimp only [uτ]
      cases τ ω with
      | top => rw [min_eq_left le_top, WithTop.untopD_coe]
      | coe r => rw [← WithTop.coe_min, WithTop.untopD_coe]; exact min_le_left T r
    have hu_le_τ : (uτ ω : WithTop ℝ≥0) ≤ τ ω := by
      dsimp only [uτ]
      cases τ ω with
      | top => exact le_top
      | coe r =>
        rw [← WithTop.coe_min, WithTop.untopD_coe, WithTop.coe_le_coe]
        exact min_le_right T r
    have hYu : Y (uτ ω) ω = F (X (uτ ω) ω) := stoppedProcess_eq_of_le hu_le_τ
    have hbdd : BddAbove ((fun t ↦ |Y t ω|) '' Icc 0 T) := by
      have hYc : Continuous (fun t ↦ |Y t ω|) :=
        (continuous_stoppedProcess (X := fun t ω' ↦ F (X t ω'))
          (hF.continuous.comp (hX_cont ω)) τ).abs
      exact (isCompact_Icc.image hYc).bddAbove
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-α * (uτ ω : ℝ)) * |F (X (uτ ω) ω)|
        ≤ 1 * |F (X (uτ ω) ω)| := mul_le_mul_of_nonneg_right
          (Real.exp_le_one_iff.mpr (by nlinarith [(uτ ω).coe_nonneg])) (abs_nonneg _)
      _ = |Y (uτ ω) ω| := by rw [one_mul, hYu]
      _ ≤ sSup ((fun t ↦ |Y t ω|) '' Icc 0 T) :=
          le_csSup hbdd ⟨uτ ω, ⟨bot_le, hu_le_T⟩, rfl⟩
  have hF_d2 : Continuous (deriv (deriv F)) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) F from hF)).2.2.continuous_deriv le_rfl
  have hid : ∀ ω, A ω - B ω = C ω - D ω := fun ω ↦
    stopped_time_pathwise_identity hα ω hF.continuous
      (hF.continuous_deriv (by decide)) hF_d2 hLip.continuous (hX_cont ω)
  have hD_int : Integrable D P := by
    have hD_eq : D = fun ω ↦ C ω - (A ω - B ω) := funext fun ω ↦ by linarith [hid ω]
    rw [hD_eq]
    exact hC_int.sub (hA_int.sub hB_int)
  have hAB : ∫ ω, A ω ∂P - F x = ∫ ω, B ω ∂P := by rw [hibp, hrhs_eq]
  calc F x = ∫ ω, A ω ∂P - ∫ ω, B ω ∂P := by linarith
    _ = ∫ ω, (A ω - B ω) ∂P := (integral_sub hA_int hB_int).symm
    _ = ∫ ω, (C ω - D ω) ∂P := integral_congr_ae (.of_forall hid)
    _ = ∫ ω, C ω ∂P - ∫ ω, D ω ∂P := integral_sub hC_int hD_int

/-- **Dominated finite-horizon stopped discounted Dynkin formula**: if `F ∈ C²` and its stopped
drift and diffusion are dominated on each `[0, T]` by an $L^2(P)$ envelope, then the
finite-horizon stopped discounted Dynkin formula holds at every `T : ℝ≥0`. -/
theorem stopped_discounted_dynkin_finite_of_dom {σ α x : ℝ} (hα : 0 < α) {μ F : ℝ → ℝ}
    {Kμ : ℝ≥0} (hLip : LipschitzWith Kμ μ) (hF : ContDiff ℝ 2 F)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ ω, Continuous (fun t ↦ W t ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (hdom : ∀ T : ℝ≥0, ∃ Z : Ω → ℝ, MemLp Z 2 P ∧
      ∀ t ∈ Icc (0 : ℝ≥0) T, ∀ ω,
        |deriv F (diffusionArmProcess μ σ W x t ω) * μ (diffusionArmProcess μ σ W x t ω) +
          (1 / 2) * deriv (deriv F) (diffusionArmProcess μ σ W x t ω) * σ ^ 2| ≤ Z ω ∧
        |deriv F (diffusionArmProcess μ σ W x t ω) * σ| ≤ Z ω)
    (T : ℝ≥0) :
    F x =
      ∫ ω, Real.exp (-α * (((min (T : WithTop ℝ≥0) (τ ω)).untopD 0 : ℝ≥0) : ℝ)) *
          F (diffusionArmProcess μ σ W x ((min (T : WithTop ℝ≥0) (τ ω)).untopD 0) ω) ∂P -
        ∫ ω, (∫ s in Ioc (0 : ℝ) (T : ℝ),
          if (s.toNNReal : WithTop ℝ≥0) ≤ τ ω then
            Real.exp (-α * s) *
              discountedGenerator σ μ α F (diffusionArmProcess μ σ W x s.toNNReal ω)
          else 0) ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hX_ito := isItoProcess_diffusionArmProcess hLip σ x hW hcW
  have hY_ito := (hX_ito.comp_contDiff hF).stoppedProcess hτ
  have hb : BrownianIntegrable ℱ P (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
      deriv F (diffusionArmProcess μ σ W x t ω) * μ (diffusionArmProcess μ σ W x t ω) +
        (1 / 2) * deriv (deriv F) (diffusionArmProcess μ σ W x t ω) * σ ^ 2 else 0) := by
    refine brownianIntegrable_of_abs_le_snd hY_ito.stronglyPredictable_drift fun T' ↦ ?_
    obtain ⟨Z, hZ_lp, hZ_bd⟩ := hdom T'
    refine ⟨Z, hZ_lp, fun t ht ω ↦ ?_⟩
    have hZ0 : 0 ≤ Z ω := (abs_nonneg _).trans (hZ_bd 0 (left_mem_Icc.mpr bot_le) ω).1
    split_ifs
    · exact (hZ_bd t ht ω).1
    · simpa only [abs_zero] using hZ0
  have hσb : BrownianIntegrable ℱ P (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
      deriv F (diffusionArmProcess μ σ W x t ω) * σ else 0) := by
    refine brownianIntegrable_of_abs_le_snd
      hY_ito.locallyBrownianIntegrable_diff.isStronglyPredictable fun T' ↦ ?_
    obtain ⟨Z, hZ_lp, hZ_bd⟩ := hdom T'
    refine ⟨Z, hZ_lp, fun t ht ω ↦ ?_⟩
    have hZ0 : 0 ≤ Z ω := (abs_nonneg _).trans (hZ_bd 0 (left_mem_Icc.mpr bot_le) ω).2
    split_ifs
    · exact (hZ_bd t ht ω).2
    · simpa only [abs_zero] using hZ0
  exact stopped_discounted_dynkin_finite hα hLip hF hW hcW hτ hb hσb T

end StoppedDynkin

end Papers.arxiv_2311_13461
