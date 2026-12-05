module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Cai, Andrew He, Daniel Margolis,
   "DeepMartNet: A Martingale-Based Deep Neural Network Learning Method for Dirichlet BVPs and
   Eigenvalue Problems of Elliptic PDEs in \(\mathbb{R}\)\(^{d}\)", arXiv:2311.09456v2,
   https://arxiv.org/abs/2311.09456v2, DOI: https://doi.org/10.1137/24m1630773. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.StochasticCalculus.MultiIto
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
public import PaperLib.Probability.StochasticCalculus.StieltjesIntegral.ProcessIntegral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2311_09456.DeepMartNet
public import Papers.arxiv_2311_09456.EllipticOperators

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.MeasureTheory.Function.BoundedVariation
import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation
import TauCeti.MeasureTheory.VectorMeasure.FiniteHorizon
import TauCeti.MeasureTheory.VectorMeasure.RiemannSums
import TauCeti.MeasureTheory.VectorMeasure.WithDensity
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.Stopping

/-!
# Elliptic Itô Diffusions and Skorohod Oblique Reflection

This module formalizes the diffusion and Skorohod oblique-reflection foundations of the
probabilistic martingale formulation from Section 3 of `arXiv:2311.09456v2`:

1. **$d$-Dimensional Itô diffusions and Skorohod oblique reflection**:
   `IsEllipticItoDiffusion`, `IsSkorohodReflectionSolution`, `IsReflectedEllipticItoDiffusion`,
   equivalence characterizations, and simultaneous `P`-a.e. coordinate equations.
2. **Half-space reflected Brownian motion witness**:
   `halfSpaceDomain`, `constCoeffDiffusion`, `halfSpaceLocalTime`, `halfSpaceReflectedProcess`,
   and `isReflectedEllipticItoDiffusion_halfSpace` on `piGluedWienerProcess (Fin d)`.

## Main declarations

* `Papers.arxiv_2311_09456.IsEllipticItoDiffusion`,
  `Papers.arxiv_2311_09456.IsSkorohodReflectionSolution`,
  `Papers.arxiv_2311_09456.IsReflectedEllipticItoDiffusion`.
* `Papers.arxiv_2311_09456.constCoeffDiffusion`,
  `Papers.arxiv_2311_09456.halfSpaceDomain`,
  `Papers.arxiv_2311_09456.halfSpaceLocalTime`,
  `Papers.arxiv_2311_09456.halfSpaceReflectedProcess`,
  `Papers.arxiv_2311_09456.isReflectedEllipticItoDiffusion_halfSpace`,
  `Papers.arxiv_2311_09456.exists_nontrivial_reflectedEllipticItoDiffusion`.

## Source correspondence

Corresponds to `DeepMartDirichlet.tex` (`arXiv:2311.09456v2`):
* Section 3, eqs. (3.2), (3.8)--(3.9).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2311_09456

open Bornology Filter InnerProductSpace Matrix _root_.MeasureTheory Metric ProbabilityTheory
  Set Topology
open scoped ENNReal InnerProductSpace NNReal Topology
open TauCeti TauCeti.Probability

/-! ### Section 1: Elliptic Itô Diffusions and Skorohod Oblique Reflection -/

section DiffusionsAndSkorohod

private lemma integrableOn_Ioc_nnvolume_iff_real {f : ℝ≥0 → ℝ} {t : ℝ≥0} :
    IntegrableOn (fun s : ℝ ↦ f s.toNNReal) (Ioc 0 (t : ℝ)) volume ↔
      IntegrableOn f (Ioc 0 t) nnvolume := by
  rw [IntegrableOn, IntegrableOn, ← map_coe_timeMeasure t, timeMeasure_def, ← nnvolume_def,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff]
  exact integrable_congr (.of_forall fun s ↦ by simp)

private lemma intervalIntegral_toNNReal_eq_nnvolume {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    (∫ s in (0 : ℝ)..(t : ℝ), f s.toNNReal) = ∫ s in Ioc 0 t, f s ∂nnvolume := by
  rw [intervalIntegral.integral_of_le t.coe_nonneg, ← map_coe_timeMeasure t, timeMeasure_def,
    ← nnvolume_def, NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
  exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by simp

private lemma integral_Iic_eq_Ioc_nnvolume {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Iic t, f s ∂nnvolume = ∫ s in Ioc 0 t, f s ∂nnvolume := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma integrableOn_Iic_iff_Ioc_nnvolume {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    IntegrableOn f (Iic t) nnvolume ↔ IntegrableOn f (Ioc 0 t) nnvolume := by
  simp only [IntegrableOn, ← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private noncomputable def clippedLocalTimeStieltjes {Ω : Type*} (L : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) (hL_cont : Continuous (fun s ↦ L s ω))
    (hL_mono : Monotone (fun s ↦ L s ω)) : StieltjesFunction ℝ where
  toFun r := L (min r.toNNReal t) ω
  mono' _ _ hab := hL_mono (min_le_min_right t (Real.toNNReal_le_toNNReal hab))
  right_continuous' _ :=
    (hL_cont.comp (continuous_real_toNNReal.min continuous_const)).continuousAt.continuousWithinAt

private lemma clippedLocalTimeStieltjes_isFiniteMeasure {Ω : Type*} {L : ℝ≥0 → Ω → ℝ}
    {t : ℝ≥0} {ω : Ω} (hL_cont : Continuous (fun s ↦ L s ω))
    (hL_mono : Monotone (fun s ↦ L s ω)) :
    IsFiniteMeasure (clippedLocalTimeStieltjes L t ω hL_cont hL_mono).measure := by
  refine StieltjesFunction.isFiniteMeasure_of_forall_abs_le _ (C := max |L 0 ω| |L t ω|) fun r ↦ ?_
  change |L (min r.toNNReal t) ω| ≤ max |L 0 ω| |L t ω|
  have h0 : L 0 ω ≤ L (min r.toNNReal t) ω := hL_mono zero_le
  have ht : L (min r.toNNReal t) ω ≤ L t ω := hL_mono (min_le_right _ _)
  exact abs_le.mpr ⟨by linarith [neg_abs_le (L 0 ω), le_max_left |L 0 ω| |L t ω|],
    by linarith [le_abs_self (L t ω), le_max_right |L 0 ω| |L t ω|]⟩

private lemma stieltjesProcessIntegral_eq_stieltjesMeasure_integral {Ω : Type*}
    (Y : ℝ≥0 → Ω → ℝ) {L : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (hL_cont : Continuous (fun s ↦ L s ω)) (hL_mono : Monotone (fun s ↦ L s ω)) :
    stieltjesProcessIntegral Y L t ω =
      ∫ r in Ioc 0 (t : ℝ), Y r.toNNReal ω
        ∂(clippedLocalTimeStieltjes L t ω hL_cont hL_mono).measure := by
  let V := clippedLocalTimeStieltjes L t ω hL_cont hL_mono
  let _ : IsFiniteMeasure V.measure := clippedLocalTimeStieltjes_isFiniteMeasure hL_cont hL_mono
  have hL_bv : BoundedVariationOn (fun r : ℝ ↦ L r.toNNReal ω) (Icc 0 (t : ℝ)) := by
    have hm : MonotoneOn (fun r : ℝ ↦ L r.toNNReal ω) (Icc 0 (t : ℝ)) :=
      fun _ _ _ _ hle ↦ hL_mono (Real.toNNReal_le_toNNReal hle)
    refine hm.boundedVariationOn (C := max |L 0 ω| |L t ω|) fun r hr ↦ abs_le.mpr ?_
    have h0 : L 0 ω ≤ L r.toNNReal ω := hL_mono zero_le
    have ht : L r.toNNReal ω ≤ L t ω := hL_mono (Real.toNNReal_le_iff_le_coe.mpr hr.2)
    exact ⟨by linarith [neg_abs_le (L 0 ω), le_max_left |L 0 ω| |L t ω|],
      by linarith [le_abs_self (L t ω), le_max_right |L 0 ω| |L t ω|]⟩
  have hfr : ∀ x ∈ Icc (0 : ℝ) (t : ℝ),
      ContinuousWithinAt (fun r : ℝ ↦ L r.toNNReal ω) (Icc x (t : ℝ)) x := fun x _ ↦
    (hL_cont.comp continuous_real_toNNReal).continuousAt.continuousWithinAt
  have hvm_eq :
      V.measure.toSignedMeasure.restrict (Ioc 0 (t : ℝ)) = hL_bv.vectorMeasureIcc t.coe_nonneg := by
    rw [hL_bv.eq_vectorMeasureIcc_iff t.coe_nonneg hfr]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [VectorMeasure.restrict_restrict _ measurableSet_Ioc measurableSet_Ioc, inter_self]
    · rw [VectorMeasure.restrict_apply _ measurableSet_Ioc measurableSet_Ioc,
        Set.inter_eq_left.mpr (Ioc_subset_Ioc_right hx.2),
        Measure.toSignedMeasure_apply_measurable measurableSet_Ioc,
        measureReal_def, V.measure_Ioc, ENNReal.toReal_ofReal]
      · change L (min x.toNNReal t) ω - L (min (0 : ℝ).toNNReal t) ω =
          L x.toNNReal ω - L (0 : ℝ).toNNReal ω
        rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hx.2), Real.toNNReal_zero,
          min_eq_left zero_le]
      · exact sub_nonneg.mpr (V.mono hx.1)
  rw [stieltjesProcessIntegral_def, dite_eq_left hL_bv]
  change ∫ᵛ r, Y r.toNNReal ω
      ∂[ContinuousLinearMap.mul ℝ ℝ;
        (hL_bv.vectorMeasureIcc t.coe_nonneg).restrict (Ioc 0 (t : ℝ))] = _
  rw [hL_bv.vectorMeasureIcc_restrict t.coe_nonneg, ← hvm_eq,
    VectorMeasure.restrict_toSignedMeasure measurableSet_Ioc,
    VectorMeasure.integral_mul_toSignedMeasure]

/-- A $d$-dimensional continuous elliptic Itô diffusion solving
$d\mathbf{X}_t = \mu(\mathbf{X}_t)\,dt + \sigma(\mathbf{X}_t)\,d\mathbf{B}_t$ coordinatewise
against an independent filtered Brownian family `hB : IsFilteredIndepPreBrownian ℱ B P`. -/
structure IsEllipticItoDiffusion {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop where
  ae_continuous_B : ∀ k : Fin d, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)
  stronglyAdapted_X : StronglyAdapted ℱ X
  ae_continuous_X : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)
  ae_integrableOn_drift : ∀ (i : Fin d) (T : ℝ≥0), ∀ᵐ ω ∂P,
    IntegrableOn (fun s ↦ μ (X s ω) i) (Ioc 0 T) nnvolume
  locallyBrownianIntegrable_diff : ∀ i k : Fin d,
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ (X s ω) i k)
  eq_ae : ∀ (t : ℝ≥0) (i : Fin d), ∀ᵐ ω ∂P,
    X t ω i = X 0 ω i + (∫ s in (0 : ℝ)..(t : ℝ), μ (X s.toNNReal ω) i) +
      multiLocalItoIntegral hB (fun k s ω' ↦ σ (X s ω') i k) t ω

/-- Equivalence unfolding `IsEllipticItoDiffusion` into its six defining properties. -/
theorem isEllipticItoDiffusion_iff {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    IsEllipticItoDiffusion hB μ σ X ↔
      (∀ k : Fin d, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) ∧
      StronglyAdapted ℱ X ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
      (∀ (i : Fin d) (T : ℝ≥0), ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ μ (X s ω) i) (Ioc 0 T) nnvolume) ∧
      (∀ i k : Fin d, LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ (X s ω) i k)) ∧
      (∀ (t : ℝ≥0) (i : Fin d), ∀ᵐ ω ∂P,
        X t ω i = X 0 ω i + (∫ s in (0 : ℝ)..(t : ℝ), μ (X s.toNNReal ω) i) +
          multiLocalItoIntegral hB (fun k s ω' ↦ σ (X s ω') i k) t ω) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
   fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Simultaneous `P`-a.e. coordinate equation for `IsEllipticItoDiffusion` on `[0, T]`. -/
theorem IsEllipticItoDiffusion.eq_ae_simultaneous {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P}
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsEllipticItoDiffusion hB μ σ X) (i : Fin d) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω i = X 0 ω i + (∫ s in (0 : ℝ)..(t : ℝ), μ (X s.toNNReal ω) i) +
        multiLocalItoIntegral hB (fun k s ω' ↦ σ (X s ω') i k) t ω := by
  have hcL : ∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 ↦ X t ω i) (Icc 0 T) :=
    hX.ae_continuous_X.mono fun _ hc ↦ ((continuous_apply i).comp
      ((PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).comp hc)).continuousOn
  have hcR : ∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 ↦
      X 0 ω i + (∫ s in (0 : ℝ)..(t : ℝ), μ (X s.toNNReal ω) i) +
        multiLocalItoIntegral hB (fun k s ω' ↦ σ (X s ω') i k) t ω) (Icc 0 T) := by
    filter_upwards [hX.ae_integrableOn_drift i T,
      hB.ae_continuous_multiLocalItoIntegral hX.ae_continuous_B
        (fun k ↦ hX.locallyBrownianIntegrable_diff i k)] with ω hb hcM
    have hdrift :
        ContinuousOn (fun t : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(t : ℝ), μ (X s.toNNReal ω) i) (Icc 0 T) := by
      have hcb := (continuousOn_and_boundedVariationOn_integral_Ioc hb).1
      refine hcb.congr fun (t : ℝ≥0) ht ↦ ?_
      dsimp only
      rw [intervalIntegral_toNNReal_eq_nnvolume (f := fun u ↦ μ (X u ω) i) t, min_eq_left ht.2]
    exact (continuousOn_const.add hdrift).add hcM.continuousOn
  exact ae_forall_Iic_of_rat_and_T hcL hcR (hX.eq_ae T i) (hX.eq_ae 0 i)
    fun q hq ↦ hX.eq_ae ⟨q, hq.1⟩ i

/-- A pair `(Xref, L)` solving the Skorohod oblique reflection problem `S(X; D, γ)` on a domain
`D ⊆ ℝ^d` with reflection direction `γ`:
1. `Xref` stays in `closure D`,
2. `L` is continuous, monotone nondecreasing with `L 0 = 0`, and increases only on `frontier D`,
3. `Xref t ω i = X t ω i - ∫_{(0, t]} γ_i(Xref_s) dL_s`. -/
structure IsSkorohodReflectionSolution {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (γ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X Xref : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (L : ℝ≥0 → Ω → ℝ) : Prop where
  mem_closure : ∀ t ω, Xref t ω ∈ closure D
  stronglyAdapted_Xref : StronglyAdapted ℱ Xref
  stronglyAdapted_L : StronglyAdapted ℱ L
  continuous_Xref : ∀ ω, Continuous (fun t ↦ Xref t ω)
  continuous_L : ∀ ω, Continuous (fun t ↦ L t ω)
  monotone_L : ∀ ω, Monotone (fun t ↦ L t ω)
  L_zero : ∀ ω, L 0 ω = 0
  localTime_on_frontier : ∀ t ω,
    stieltjesProcessIntegral (fun s ω' ↦ (frontier D).indicator (fun _ ↦ (1 : ℝ)) (Xref s ω'))
      L t ω = L t ω
  reflection_eq : ∀ t ω (i : Fin d),
    Xref t ω i = X t ω i - stieltjesProcessIntegral (fun s ω' ↦ γ (Xref s ω') i) L t ω

/-- Equivalence unfolding `IsSkorohodReflectionSolution` into its nine defining properties. -/
theorem isSkorohodReflectionSolution_iff {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (γ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X Xref : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (L : ℝ≥0 → Ω → ℝ) :
    IsSkorohodReflectionSolution ℱ D γ X Xref L ↔
      (∀ t ω, Xref t ω ∈ closure D) ∧
      StronglyAdapted ℱ Xref ∧
      StronglyAdapted ℱ L ∧
      (∀ ω, Continuous (fun t ↦ Xref t ω)) ∧
      (∀ ω, Continuous (fun t ↦ L t ω)) ∧
      (∀ ω, Monotone (fun t ↦ L t ω)) ∧
      (∀ ω, L 0 ω = 0) ∧
      (∀ t ω, stieltjesProcessIntegral
        (fun s ω' ↦ (frontier D).indicator (fun _ ↦ (1 : ℝ)) (Xref s ω')) L t ω = L t ω) ∧
      (∀ t ω (i : Fin d),
        Xref t ω i = X t ω i - stieltjesProcessIntegral (fun s ω' ↦ γ (Xref s ω') i) L t ω) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

/-- At `t = 0`, any Skorohod reflection solution satisfies `Xref 0 ω = X 0 ω`. -/
theorem IsSkorohodReflectionSolution.Xref_zero_eq {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {γ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {X Xref : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {L : ℝ≥0 → Ω → ℝ}
    (hSk : IsSkorohodReflectionSolution ℱ D γ X Xref L) (ω : Ω) :
    Xref 0 ω = X 0 ω := by
  ext i
  simpa using hSk.reflection_eq 0 ω i

/-- Every local-time path `L · ω` of a Skorohod reflection solution has locally bounded variation
on `Set.univ`. -/
theorem IsSkorohodReflectionSolution.locallyBoundedVariationOn_L {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {γ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {X Xref : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {L : ℝ≥0 → Ω → ℝ}
    (hSk : IsSkorohodReflectionSolution ℱ D γ X Xref L) (ω : Ω) :
    LocallyBoundedVariationOn (fun s ↦ L s ω) univ := by
  intro a b _ _
  rw [Set.univ_inter]
  exact (hSk.monotone_L ω).monotoneOn _ |>.boundedVariationOn (C := max |L a ω| |L b ω|)
    fun s hs ↦ abs_le.mpr
      ⟨by linarith [hSk.monotone_L ω hs.1, neg_abs_le (L a ω), le_max_left |L a ω| |L b ω|],
       by linarith [hSk.monotone_L ω hs.2, le_abs_self (L b ω), le_max_right |L a ω| |L b ω|]⟩

/-- Reflected elliptic Itô diffusion solving
$d\mathbf{X}^{\mathrm{ref}}_t = \mu(\mathbf{X}^{\mathrm{ref}}_t)\,dt +
\sigma(\mathbf{X}^{\mathrm{ref}}_t)\,d\mathbf{B}_t - \gamma(\mathbf{X}^{\mathrm{ref}}_t)\,dL_t$
with `(Xref, L)` solving the Skorohod reflection problem `S(X; D, γ)`. -/
structure IsReflectedEllipticItoDiffusion {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (D : Set (EuclideanSpace ℝ (Fin d)))
    (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (γ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X Xref : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (L : ℝ≥0 → Ω → ℝ) : Prop where
  skorohod : IsSkorohodReflectionSolution ℱ D γ X Xref L
  ae_continuous_B : ∀ k : Fin d, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)
  ae_integrableOn_drift : ∀ (i : Fin d) (T : ℝ≥0), ∀ᵐ ω ∂P,
    IntegrableOn (fun s ↦ μ (Xref s ω) i) (Ioc 0 T) nnvolume
  locallyBrownianIntegrable_diff : ∀ i k : Fin d,
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ (Xref s ω) i k)
  free_eq_ae : ∀ (t : ℝ≥0) (i : Fin d), ∀ᵐ ω ∂P,
    X t ω i = X 0 ω i + (∫ s in (0 : ℝ)..(t : ℝ), μ (Xref s.toNNReal ω) i) +
      multiLocalItoIntegral hB (fun k s ω' ↦ σ (Xref s ω') i k) t ω

/-- Equivalence unfolding `IsReflectedEllipticItoDiffusion`. -/
theorem isReflectedEllipticItoDiffusion_iff {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (D : Set (EuclideanSpace ℝ (Fin d)))
    (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (γ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X Xref : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (L : ℝ≥0 → Ω → ℝ) :
    IsReflectedEllipticItoDiffusion hB D μ σ γ X Xref L ↔
      IsSkorohodReflectionSolution ℱ D γ X Xref L ∧
      (∀ k : Fin d, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) ∧
      (∀ (i : Fin d) (T : ℝ≥0), ∀ᵐ ω ∂P,
        IntegrableOn (fun s ↦ μ (Xref s ω) i) (Ioc 0 T) nnvolume) ∧
      (∀ i k : Fin d, LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ (Xref s ω) i k)) ∧
      (∀ (t : ℝ≥0) (i : Fin d), ∀ᵐ ω ∂P,
        X t ω i = X 0 ω i + (∫ s in (0 : ℝ)..(t : ℝ), μ (Xref s.toNNReal ω) i) +
          multiLocalItoIntegral hB (fun k s ω' ↦ σ (Xref s ω') i k) t ω) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Pointwise `P`-a.e. reflected-diffusion SDE decomposition for `Xref`. -/
theorem IsReflectedEllipticItoDiffusion.reflected_eq_ae {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P} {D : Set (EuclideanSpace ℝ (Fin d))}
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {γ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {X Xref : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {L : ℝ≥0 → Ω → ℝ}
    (hRef : IsReflectedEllipticItoDiffusion hB D μ σ γ X Xref L) (t : ℝ≥0) (i : Fin d) :
    ∀ᵐ ω ∂P, Xref t ω i = Xref 0 ω i +
      (∫ s in (0 : ℝ)..(t : ℝ), μ (Xref s.toNNReal ω) i) -
      stieltjesProcessIntegral (fun s ω' ↦ γ (Xref s ω') i) L t ω +
      multiLocalItoIntegral hB (fun k s ω' ↦ σ (Xref s ω') i k) t ω := by
  filter_upwards [hRef.free_eq_ae t i] with ω hω
  rw [hRef.skorohod.reflection_eq t ω i, hω, hRef.skorohod.Xref_zero_eq ω]
  ring

/-! #### Half-Space Reflected Brownian Motion Witness -/

/-- Open half-space $D = \{x \in \mathbb{R}^d : x_0 > 0\}$ for `d ≥ 1` (`[NeZero d]`). -/
def halfSpaceDomain (d : ℕ) [NeZero d] : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | 0 < x 0}

/-- Definitional unfolding of `halfSpaceDomain`. -/
theorem halfSpaceDomain_def (d : ℕ) [NeZero d] :
    halfSpaceDomain d = {x : EuclideanSpace ℝ (Fin d) | 0 < x 0} := rfl

/-- Membership characterization for `halfSpaceDomain`. -/
@[simp, grind =]
theorem mem_halfSpaceDomain (d : ℕ) [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ halfSpaceDomain d ↔ 0 < x 0 := Iff.rfl

/-- `halfSpaceDomain d` is open in `EuclideanSpace ℝ (Fin d)`. -/
theorem isOpen_halfSpaceDomain (d : ℕ) [NeZero d] : IsOpen (halfSpaceDomain d) :=
  isOpen_lt continuous_const
    ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)))

/-- Closure of `halfSpaceDomain d` is $\{x \in \mathbb{R}^d : x_0 \ge 0\}$. -/
theorem closure_halfSpaceDomain (d : ℕ) [NeZero d] :
    closure (halfSpaceDomain d) = {x : EuclideanSpace ℝ (Fin d) | 0 ≤ x 0} := by
  refine Subset.antisymm ?_ ?_
  · exact closure_minimal (fun _ (hx : 0 < _) ↦ hx.le)
      (isClosed_le continuous_const
        ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))))
  · intro x hx
    rcases lt_or_eq_of_le (show 0 ≤ x 0 from hx) with hx_pos | hx_zero
    · exact subset_closure hx_pos
    · rw [mem_closure_iff_seq_limit]
      refine ⟨fun n : ℕ ↦ x + (1 / ((n : ℝ) + 1)) • EuclideanSpace.single 0 (1 : ℝ),
        fun n ↦ ?_, ?_⟩
      · change 0 < (x + (1 / ((n : ℝ) + 1)) • EuclideanSpace.single (0 : Fin d) (1 : ℝ)) 0
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
          ↓reduceIte, mul_one, ← hx_zero, zero_add]
        positivity
      · have ht : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using
          tendsto_const_nhds.add (ht.smul_const (EuclideanSpace.single (0 : Fin d) (1 : ℝ)))

/-- Frontier of `halfSpaceDomain d` is the hyperplane $\{x \in \mathbb{R}^d : x_0 = 0\}$. -/
theorem frontier_halfSpaceDomain (d : ℕ) [NeZero d] :
    frontier (halfSpaceDomain d) = {x : EuclideanSpace ℝ (Fin d) | x 0 = 0} := by
  rw [frontier, (isOpen_halfSpaceDomain d).interior_eq, closure_halfSpaceDomain]
  ext x
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_halfSpaceDomain, not_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- Canonical constant-coefficient elliptic Itô diffusion starting at `x₀`:
$X_t = x_0 + t \mu_0 + \sigma_0 B_t$. -/
def constCoeffDiffusion {d : ℕ} {Ω : Type*} (B : Fin d → ℝ≥0 → Ω → ℝ)
    (x₀ μ₀ : EuclideanSpace ℝ (Fin d)) (σ₀ : Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  x₀ + (t : ℝ) • μ₀ + WithLp.toLp 2 (σ₀ *ᵥ fun k ↦ B k t ω)

/-- Definitional unfolding of `constCoeffDiffusion`. -/
theorem constCoeffDiffusion_def {d : ℕ} {Ω : Type*} (B : Fin d → ℝ≥0 → Ω → ℝ)
    (x₀ μ₀ : EuclideanSpace ℝ (Fin d)) (σ₀ : Matrix (Fin d) (Fin d) ℝ) :
    constCoeffDiffusion B x₀ μ₀ σ₀ =
      fun (t : ℝ≥0) ω ↦ x₀ + (t : ℝ) • μ₀ + WithLp.toLp 2 (σ₀ *ᵥ fun k ↦ B k t ω) := rfl

/-- Coordinate evaluation of `constCoeffDiffusion`. -/
@[simp, grind =]
theorem constCoeffDiffusion_apply {d : ℕ} {Ω : Type*} (B : Fin d → ℝ≥0 → Ω → ℝ)
    (x₀ μ₀ : EuclideanSpace ℝ (Fin d)) (σ₀ : Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ≥0) (ω : Ω) (i : Fin d) :
    constCoeffDiffusion B x₀ μ₀ σ₀ t ω i =
      x₀ i + (t : ℝ) * μ₀ i + ∑ k : Fin d, σ₀ i k * B k t ω := by
  simp [constCoeffDiffusion, Matrix.mulVec, dotProduct]

/-- For any constant `(μ₀, σ₀)` and `x₀`, `constCoeffDiffusion` on `piGluedWienerProcess (Fin d)`
is a genuine `IsEllipticItoDiffusion` under `piGluedWienerMeasure (Fin d)`. -/
theorem isEllipticItoDiffusion_constCoeff (d : ℕ) (x₀ μ₀ : EuclideanSpace ℝ (Fin d))
    (σ₀ : Matrix (Fin d) (Fin d) ℝ) :
    let B := piGluedWienerProcess (Fin d)
    IsEllipticItoDiffusion (isFilteredIndepPreBrownian_piGluedWienerProcess (Fin d))
      (fun _ ↦ μ₀) (fun _ ↦ σ₀) (constCoeffDiffusion B x₀ μ₀ σ₀) := by
  intro B
  let P := piGluedWienerMeasure (Fin d)
  let ℱ := Filtration.natural (fun u ω (i : Fin d) ↦ B i u ω) fun u ↦
    (Measurable.of_eval fun i ↦
      (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable
  let hB := isFilteredIndepPreBrownian_piGluedWienerProcess (Fin d)
  have hcB : ∀ k : Fin d, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω) := fun k ↦
    .of_forall fun ω ↦ continuous_gluedWienerProcess (ω k)
  have hB_nat : StronglyAdapted ℱ (fun u ω (i : Fin d) ↦ B i u ω) :=
    Filtration.stronglyAdapted_natural fun u ↦
      (Measurable.of_eval fun i ↦
        (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable
  have hB_sm : ∀ (k : Fin d) (t : ℝ≥0), StronglyMeasurable[ℱ t] (B k t) := fun k t ↦ by
    let : MeasurableSpace (Fin d → ℕ → C(unitInterval, ℝ)) := ℱ t
    exact ((continuous_apply k).measurable.comp (hB_nat t).measurable).stronglyMeasurable
  have hX_sa : StronglyAdapted ℱ (constCoeffDiffusion B x₀ μ₀ σ₀) := fun t ↦ by
    let : MeasurableSpace (Fin d → ℕ → C(unitInterval, ℝ)) := ℱ t
    have hcoord (i : Fin d) : StronglyMeasurable[ℱ t]
        (fun ω ↦ constCoeffDiffusion B x₀ μ₀ σ₀ t ω i) := by
      simp_rw [constCoeffDiffusion_apply]
      exact (stronglyMeasurable_const.add stronglyMeasurable_const).add
        (Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦
          stronglyMeasurable_const.mul (hB_sm k t))
    have hm : Measurable[ℱ t] (constCoeffDiffusion B x₀ μ₀ σ₀ t) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun i ↦ (hcoord i).measurable)
    exact hm.stronglyMeasurable
  have hX_cont : ∀ ω, Continuous (fun t ↦ constCoeffDiffusion B x₀ μ₀ σ₀ t ω) := fun ω ↦ by
    have hc : Continuous (fun t ↦ fun i : Fin d ↦ constCoeffDiffusion B x₀ μ₀ σ₀ t ω i) :=
      continuous_pi fun i ↦ by
        simp_rw [constCoeffDiffusion_apply]
        exact (continuous_const.add (NNReal.continuous_coe.mul continuous_const)).add
          (continuous_finsetSum Finset.univ fun k _ ↦
            continuous_const.mul (continuous_gluedWienerProcess (ω k)))
    exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp hc
  refine ⟨hcB, hX_sa, .of_forall hX_cont,
    fun i T ↦ .of_forall fun _ ↦ integrableOn_const (hs := measure_Ioc_lt_top.ne),
    fun i k ↦ (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const,
    fun t i ↦ ?_⟩
  have hconst (k : Fin d) :=
    (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_const_indist (hcB k)
      (stronglyMeasurable_const : StronglyMeasurable[ℱ 0] (fun _ ↦ σ₀ i k))
  filter_upwards [ae_all_iff.mpr fun k ↦ (hconst k).ae_eq_eval t] with ω hk
  have hB0 (k : Fin d) : B k 0 ω = 0 := by simp [B, piGluedWienerProcess_apply]
  have hsum :
      multiLocalItoIntegral hB (fun k _ _ ↦ σ₀ i k) t ω = ∑ k : Fin d, σ₀ i k * B k t ω := by
    rw [multiLocalItoIntegral_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hB0' : piGluedWienerProcess (Fin d) k 0 ω = 0 := hB0 k
    rw [hk k, hB0', sub_zero]
  have h0 : constCoeffDiffusion B x₀ μ₀ σ₀ 0 ω i = x₀ i := by
    simp [constCoeffDiffusion_apply, hB0]
  rw [constCoeffDiffusion_apply, h0, hsum, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- Skorohod local-time process on the half-space $D = \{x : x_0 > 0\}$ with outward conormal
$\gamma = -\frac{1}{2} e_0$:
$L_t(\omega) = 2 \sup_{0 \le s \le t} \max(0, -X_s(\omega)_0)$. -/
def halfSpaceLocalTime {d : ℕ} [NeZero d] {Ω : Type*}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  2 * sSup ((fun s ↦ max 0 (-(X s ω 0))) '' Icc 0 t)

/-- Definitional unfolding of `halfSpaceLocalTime`. -/
theorem halfSpaceLocalTime_def {d : ℕ} [NeZero d] {Ω : Type*}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) :
    halfSpaceLocalTime X t ω = 2 * sSup ((fun s ↦ max 0 (-(X s ω 0))) '' Icc 0 t) := rfl

/-- Skorohod reflected process on the half-space $D = \{x : x_0 > 0\}$:
$X^{\mathrm{ref}}_t = X_t + \frac{1}{2} L_t e_0$. -/
def halfSpaceReflectedProcess {d : ℕ} [NeZero d] {Ω : Type*}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  X t ω + ((1 / 2 : ℝ) * halfSpaceLocalTime X t ω) • EuclideanSpace.single 0 (1 : ℝ)

/-- Definitional unfolding of `halfSpaceReflectedProcess`. -/
theorem halfSpaceReflectedProcess_def {d : ℕ} [NeZero d] {Ω : Type*}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) :
    halfSpaceReflectedProcess X t ω =
      X t ω + ((1 / 2 : ℝ) * halfSpaceLocalTime X t ω) • EuclideanSpace.single 0 (1 : ℝ) := rfl

private lemma halfSpaceLocalTime_properties {d : ℕ} [NeZero d] {Ω : Type*}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX0 : ∀ ω, 0 ≤ X 0 ω 0)
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) (ω : Ω) :
    Continuous (fun t ↦ halfSpaceLocalTime X t ω) ∧
      Monotone (fun t ↦ halfSpaceLocalTime X t ω) ∧
      halfSpaceLocalTime X 0 ω = 0 ∧
      (∀ t, 0 ≤ halfSpaceReflectedProcess X t ω 0) ∧
      (∀ a b : ℝ≥0, a ≤ b → (∀ s ∈ Icc a b, 0 < halfSpaceReflectedProcess X s ω 0) →
        halfSpaceLocalTime X b ω = halfSpaceLocalTime X a ω) := by
  let f (s : ℝ≥0) : ℝ := max 0 (-(X s ω 0))
  have hf_cont : Continuous f :=
    continuous_const.max ((continuous_apply 0).comp
      ((PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).comp (hX_cont ω))).neg
  have hf_bdd (t : ℝ≥0) : BddAbove (f '' Icc 0 t) :=
    (isCompact_Icc.image hf_cont).bddAbove
  have hm_mono : Monotone (fun t ↦ sSup (f '' Icc 0 t)) := fun a b hab ↦
    csSup_le_csSup (hf_bdd b) (Nonempty.image f ⟨0, left_mem_Icc.mpr zero_le⟩)
      (image_mono (Icc_subset_Icc_right hab))
  have hm0 : sSup (f '' Icc 0 0) = 0 := by
    rw [Icc_self, image_singleton, csSup_singleton]
    exact max_eq_left (neg_nonpos.mpr (hX0 ω))
  have hm_cont : Continuous (fun t ↦ sSup (f '' Icc 0 t)) := by
    rw [Metric.continuous_iff]
    intro t₀ ε hε
    let T : ℝ≥0 := t₀ + 1
    obtain ⟨δ, hδ_pos, huc⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hf_cont.continuousOn)
      (ε / 2) (half_pos hε)
    refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun t ht ↦ ?_⟩
    have htT : t ≤ T := by
      have : dist t t₀ < 1 := lt_of_lt_of_le ht (min_le_right _ _)
      rw [NNReal.dist_eq, abs_lt] at this
      exact NNReal.coe_le_coe.mp (by linarith [show (T : ℝ) = (t₀ : ℝ) + 1 by simp [T]])
    have ht0_T : t₀ ≤ T := le_self_add
    have hdiff {u v : ℝ≥0} (huv : u ≤ v) (hvT : v ≤ T) (hdist : dist u v < δ) :
        sSup (f '' Icc 0 v) - sSup (f '' Icc 0 u) ≤ ε / 2 := by
      rw [sub_le_iff_le_add]
      refine csSup_le (Nonempty.image f ⟨0, left_mem_Icc.mpr zero_le⟩) ?_
      rintro _ ⟨s, hs, rfl⟩
      rcases le_total s u with hsu | hus
      · exact (le_csSup (hf_bdd u) ⟨s, ⟨hs.1, hsu⟩, rfl⟩).trans (by linarith [hε])
      · have hfu : f u ≤ sSup (f '' Icc 0 u) :=
          le_csSup (hf_bdd u) ⟨u, right_mem_Icc.mpr zero_le, rfl⟩
        have hdu : dist s u < δ := by
          rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hus))]
          rw [NNReal.dist_eq, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr huv))] at hdist
          linarith [NNReal.coe_le_coe.mpr hs.2]
        have hosc : dist (f s) (f u) < ε / 2 :=
          huc s ⟨hs.1, hs.2.trans hvT⟩ u ⟨zero_le, huv.trans hvT⟩ hdu
        rw [Real.dist_eq, abs_lt] at hosc
        linarith
    rw [Real.dist_eq]
    rcases le_total t t₀ with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr (hm_mono hle)), neg_sub]
      exact (hdiff hle ht0_T (lt_of_lt_of_le ht (min_le_left _ _))).trans_lt (by linarith)
    · rw [abs_of_nonneg (sub_nonneg.mpr (hm_mono hle))]
      exact (hdiff hle htT (lt_of_lt_of_le (dist_comm t t₀ ▸ ht) (min_le_left _ _))).trans_lt
        (by linarith)
  have href0 (t : ℝ≥0) : 0 ≤ halfSpaceReflectedProcess X t ω 0 := by
    have hle : -(X t ω 0) ≤ sSup (f '' Icc 0 t) :=
      (le_max_right 0 _).trans (le_csSup (hf_bdd t) ⟨t, right_mem_Icc.mpr zero_le, rfl⟩)
    simp only [halfSpaceReflectedProcess_def, halfSpaceLocalTime_def, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte, mul_one]
    linarith
  have hloc_const (a b : ℝ≥0) (hab : a ≤ b)
      (hpos : ∀ s ∈ Icc a b, 0 < halfSpaceReflectedProcess X s ω 0) :
      halfSpaceLocalTime X b ω = halfSpaceLocalTime X a ω := by
    rw [halfSpaceLocalTime_def, halfSpaceLocalTime_def]
    congr 1
    refine le_antisymm ?_ (hm_mono hab)
    by_contra hlt; push Not at hlt
    obtain ⟨u, hu_mem, hu_max⟩ := isCompact_Icc.exists_isMaxOn
      ⟨0, left_mem_Icc.mpr zero_le⟩ hf_cont.continuousOn
    have hu_eq : f u = sSup (f '' Icc 0 b) := by
      refine le_antisymm (le_csSup (hf_bdd b) ⟨u, hu_mem, rfl⟩) ?_
      refine csSup_le (Nonempty.image f ⟨0, left_mem_Icc.mpr zero_le⟩) ?_
      rintro _ ⟨s, hs, rfl⟩
      exact hu_max hs
    have hua : a < u := by
      by_contra hle; push Not at hle
      have h1 : f u ≤ sSup (f '' Icc 0 a) := le_csSup (hf_bdd a) ⟨u, ⟨hu_mem.1, hle⟩, rfl⟩
      linarith
    have hm_a_nn : 0 ≤ sSup (f '' Icc 0 a) :=
      (le_max_left 0 _).trans (le_csSup (hf_bdd a) ⟨0, left_mem_Icc.mpr zero_le, rfl⟩)
    have hfu_pos : 0 < f u := by linarith
    have hXu : -(X u ω 0) = f u := by
      by_cases hle : 0 ≤ -(X u ω 0)
      · exact (max_eq_right hle).symm
      · exfalso
        have hfx : f u = 0 := max_eq_left (le_of_not_ge hle)
        linarith
    have hmu : sSup (f '' Icc 0 u) = f u :=
      le_antisymm (hu_eq ▸ hm_mono hu_mem.2)
        (le_csSup (hf_bdd u) ⟨u, right_mem_Icc.mpr zero_le, rfl⟩)
    have hzero : halfSpaceReflectedProcess X u ω 0 = 0 := by
      simp only [halfSpaceReflectedProcess_def, halfSpaceLocalTime_def, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte, mul_one]
      linarith
    have hgt := hpos u ⟨hua.le, hu_mem.2⟩
    linarith
  have hL0 : halfSpaceLocalTime X 0 ω = 0 := by
    rw [halfSpaceLocalTime_def]
    change 2 * sSup (f '' Icc 0 0) = 0
    rw [hm0, mul_zero]
  refine ⟨continuous_const.mul hm_cont, fun _ _ hab ↦ mul_le_mul_of_nonneg_left (hm_mono hab)
    (by norm_num), hL0, href0, hloc_const⟩

/-- The half-space pair `(halfSpaceReflectedProcess X, halfSpaceLocalTime X)` solves the
Skorohod oblique reflection problem `S(X; halfSpaceDomain d, γ)` with conormal
$\gamma = -\frac{1}{2} e_0 = \frac{1}{2} I_d \mathbf{n}$ whenever `X` is `ℱ`-strongly adapted,
everywhere continuous, and starts in `closure (halfSpaceDomain d)` (`0 ≤ X 0 ω 0`). -/
theorem isSkorohodReflectionSolution_halfSpace (d : ℕ) [NeZero d] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX_sa : StronglyAdapted ℱ X)
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) (hX0 : ∀ ω, 0 ≤ X 0 ω 0) :
    IsSkorohodReflectionSolution ℱ (halfSpaceDomain d)
      (conormalVector (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ))
        (fun _ ↦ -EuclideanSpace.single 0 (1 : ℝ)))
      X (halfSpaceReflectedProcess X) (halfSpaceLocalTime X) := by
  let L := halfSpaceLocalTime X
  let Xref := halfSpaceReflectedProcess X
  have hprops (ω : Ω) := halfSpaceLocalTime_properties hX0 hX_cont ω
  have hL_cont : ∀ ω, Continuous (fun t ↦ L t ω) := fun ω ↦ (hprops ω).1
  have hL_mono : ∀ ω, Monotone (fun t ↦ L t ω) := fun ω ↦ (hprops ω).2.1
  have hL0 : ∀ ω, L 0 ω = 0 := fun ω ↦ (hprops ω).2.2.1
  have hL_sa : StronglyAdapted ℱ L := fun t ↦ by
    let : MeasurableSpace Ω := ℱ t
    let K := Icc (0 : ℝ≥0) t
    let u_enn : Ω → ℝ≥0∞ := ⨆ s : K, fun ω ↦ ENNReal.ofReal (max 0 (-(X s.1 ω 0)))
    have hm_coord (s : K) :
        Measurable[ℱ t] (fun ω ↦ ENNReal.ofReal (max 0 (-(X s.1 ω 0)))) := by
      have hXs : Measurable[ℱ t] (fun ω ↦ X s.1 ω) :=
        ((hX_sa s.1).mono (ℱ.mono s.2.2)).measurable
      exact ENNReal.measurable_ofReal.comp (measurable_const.max (((continuous_apply 0).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))).measurable.comp hXs).neg)
    have hsup : Measurable[ℱ t] u_enn := by
      have hcont (ω : Ω) : Continuous (fun s : K ↦ ENNReal.ofReal (max 0 (-(X s.1 ω 0)))) :=
        ENNReal.continuous_ofReal.comp (continuous_const.max ((continuous_apply 0).comp
          ((PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).comp
            ((hX_cont ω).comp continuous_subtype_val))).neg)
      exact measurable_iSup_of_lowerSemicontinuous (fun s ↦ hm_coord s)
        fun ω ↦ (hcont ω).lowerSemicontinuous
    have heq : L t = fun ω ↦ 2 * (u_enn ω).toReal := by
      ext ω
      dsimp only [L, halfSpaceLocalTime_def]
      congr 1
      have hfc : Continuous (fun s : ℝ≥0 ↦ max 0 (-(X s ω 0))) :=
        continuous_const.max ((continuous_apply 0).comp
          ((PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).comp (hX_cont ω))).neg
      have hbdd : BddAbove ((fun s ↦ max 0 (-(X s ω 0))) '' Icc 0 t) :=
        (isCompact_Icc.image hfc).bddAbove
      have hM_nn : 0 ≤ sSup ((fun s ↦ max 0 (-(X s ω 0))) '' Icc 0 t) :=
        (le_max_left 0 _).trans (le_csSup hbdd ⟨0, left_mem_Icc.mpr zero_le, rfl⟩)
      have hu_app : u_enn ω = ⨆ s : K, ENNReal.ofReal (max 0 (-(X s.1 ω 0))) := by
        simp only [u_enn, iSup_apply]
      have hle_enn : u_enn ω ≤ ENNReal.ofReal (sSup ((fun s ↦ max 0 (-(X s ω 0))) '' Icc 0 t)) :=
        hu_app ▸ iSup_le fun s ↦ ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨s.1, s.2, rfl⟩)
      have hne_top : u_enn ω ≠ ⊤ := (hle_enn.trans_lt ENNReal.ofReal_lt_top).ne
      refine le_antisymm ?_ ?_
      · refine csSup_le (Nonempty.image _ ⟨0, left_mem_Icc.mpr zero_le⟩) ?_
        rintro _ ⟨s, hs, rfl⟩
        have h1 : ENNReal.ofReal (max 0 (-(X s ω 0))) ≤ u_enn ω :=
          hu_app ▸ le_iSup (fun s' : K ↦ ENNReal.ofReal (max 0 (-(X s'.1 ω 0)))) ⟨s, hs⟩
        have h2 := ENNReal.toReal_mono hne_top h1
        rwa [ENNReal.toReal_ofReal (le_max_left _ _)] at h2
      · have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
        rwa [ENNReal.toReal_ofReal hM_nn] at h2
    rw [heq]
    exact (measurable_const.mul (ENNReal.measurable_toReal.comp hsup)).stronglyMeasurable
  have hXref_sa : StronglyAdapted ℱ Xref := fun t ↦ by
    let : MeasurableSpace Ω := ℱ t
    exact ((hX_sa t).add (((stronglyMeasurable_const.mul (hL_sa t))).smul_const
      (EuclideanSpace.single (0 : Fin d) (1 : ℝ))))
  have hXref_cont : ∀ ω, Continuous (fun t ↦ Xref t ω) := fun ω ↦
    (hX_cont ω).add ((continuous_const.mul (hL_cont ω)).smul continuous_const)
  have hmem : ∀ t ω, Xref t ω ∈ closure (halfSpaceDomain d) := fun t ω ↦ by
    rw [closure_halfSpaceDomain]; exact (hprops ω).2.2.2.1 t
  have hfront : ∀ t ω, stieltjesProcessIntegral
      (fun s ω' ↦ (frontier (halfSpaceDomain d)).indicator (fun _ ↦ (1 : ℝ)) (Xref s ω'))
      L t ω = L t ω := fun t ω ↦ by
    rw [stieltjesProcessIntegral_eq_stieltjesMeasure_integral _ (hL_cont ω) (hL_mono ω)]
    let V := clippedLocalTimeStieltjes L t ω (hL_cont ω) (hL_mono ω)
    let _ : IsFiniteMeasure V.measure := clippedLocalTimeStieltjes_isFiniteMeasure (hL_cont ω)
      (hL_mono ω)
    have hV_Ioc : V.measure.real (Ioc 0 (t : ℝ)) = L t ω := by
      rw [Measure.real_def, V.measure_Ioc, ENNReal.toReal_ofReal]
      · change L (min (t : ℝ).toNNReal t) ω - L (min (0 : ℝ).toNNReal t) ω = L t ω
        simp [hL0 ω]
      · change 0 ≤ L (min (t : ℝ).toNNReal t) ω - L (min (0 : ℝ).toNNReal t) ω
        simpa [hL0 ω] using hL0 ω ▸ hL_mono ω zero_le
    let U : Set ℝ := {r ∈ Ioc 0 (t : ℝ) | 0 < Xref r.toNNReal ω 0}
    have hU_null : V.measure U = 0 := by
      let Q : Set (ℚ × ℚ) := {pq : ℚ × ℚ | (pq.1 : ℝ) < min (pq.2 : ℝ) (t : ℝ) ∧
        0 < (pq.1 : ℝ) ∧ ∀ r ∈ Icc (pq.1 : ℝ) (min (pq.2 : ℝ) (t : ℝ)), 0 < Xref r.toNNReal ω 0}
      have hU_sub : U ⊆ ⋃ pq : Q, Ioc (pq.1.1 : ℝ) (min (pq.1.2 : ℝ) (t : ℝ)) := by
        intro r ⟨hr_ioc, hr_pos⟩
        have hcXr : Continuous (fun u : ℝ ↦ Xref u.toNNReal ω 0) :=
          ((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).comp
            (hXref_cont ω))).comp continuous_real_toNNReal
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcXr.continuousAt (x := r))
          (Xref r.toNNReal ω 0) hr_pos
        obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (max_lt hr_ioc.1 (sub_lt_self r hδ_pos))
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right r hδ_pos)
        have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_le_of_lt (le_max_left _ _) hp1
        have hp_lt : (p : ℝ) < min (q : ℝ) (t : ℝ) := lt_min (hp2.trans hq1) (hp2.trans_le hr_ioc.2)
        have hIcc : ∀ u ∈ Icc (p : ℝ) (min (q : ℝ) (t : ℝ)), 0 < Xref u.toNNReal ω 0 := by
          intro u hu
          have hdist : dist u r < δ := by
            rw [Real.dist_eq, abs_lt]
            have h1 : r - δ < (p : ℝ) := lt_of_le_of_lt (le_max_right _ _) hp1
            have h2 : min (q : ℝ) (t : ℝ) < r + δ := (min_le_left _ _).trans_lt hq2
            constructor <;> linarith [hu.1, hu.2]
          have hlt := hδ hdist
          rw [Real.dist_eq, abs_lt] at hlt
          linarith
        exact mem_iUnion.mpr ⟨⟨(p, q), hp_lt, hp_pos, hIcc⟩,
          ⟨hp2, le_min hq1.le hr_ioc.2⟩⟩
      refine measure_mono_null hU_sub (measure_iUnion_null fun ⟨⟨p, q⟩, hpq⟩ ↦ ?_)
      rw [V.measure_Ioc]
      have hmin_nn : (min (q : ℝ) (t : ℝ)).toNNReal ≤ t :=
        Real.toNNReal_le_iff_le_coe.mpr (min_le_right _ _)
      have hp_nn : (p : ℝ).toNNReal ≤ (min (q : ℝ) (t : ℝ)).toNNReal :=
        Real.toNNReal_le_toNNReal hpq.1.le
      have hconst := (hprops ω).2.2.2.2 (p : ℝ).toNNReal (min (q : ℝ) (t : ℝ)).toNNReal hp_nn
        fun s hs ↦ by
          have hmin_nonneg : 0 ≤ min (q : ℝ) (t : ℝ) := hpq.2.1.le.trans hpq.1.le
          have hs_real : (s : ℝ) ∈ Icc (p : ℝ) (min (q : ℝ) (t : ℝ)) := by
            refine ⟨?_, ?_⟩
            · have h1 := NNReal.coe_le_coe.mpr hs.1
              rwa [Real.coe_toNNReal _ hpq.2.1.le] at h1
            · have h2 := NNReal.coe_le_coe.mpr hs.2
              rwa [Real.coe_toNNReal _ hmin_nonneg] at h2
          simpa only [Real.toNNReal_coe] using hpq.2.2 (s : ℝ) hs_real
      have hV_eq : V (min (q : ℝ) (t : ℝ)) - V (p : ℝ) = 0 := by
        change L (min (min (q : ℝ) (t : ℝ)).toNNReal t) ω - L (min (p : ℝ).toNNReal t) ω = 0
        rw [min_eq_left hmin_nn, min_eq_left (hp_nn.trans hmin_nn)]
        change halfSpaceLocalTime X (min (q : ℝ) (t : ℝ)).toNNReal ω -
          halfSpaceLocalTime X (p : ℝ).toNNReal ω = 0
        rw [hconst, sub_self]
      rw [hV_eq, ENNReal.ofReal_zero]
    have hae : ∀ᵐ r ∂(V.measure.restrict (Ioc 0 (t : ℝ))),
        (frontier (halfSpaceDomain d)).indicator (fun _ ↦ (1 : ℝ)) (Xref r.toNNReal ω) = 1 := by
      have hUc : ∀ᵐ r ∂V.measure, r ∉ U := by rwa [ae_iff, show {a | ¬ a ∉ U} = U by ext; simp]
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hUc] with r hr_not hr_ioc
      have hnot : ¬ (0 < Xref r.toNNReal ω 0) := fun hpos ↦ hr_not ⟨hr_ioc, hpos⟩
      have heq0 : Xref r.toNNReal ω 0 = 0 :=
        le_antisymm (not_lt.mp hnot) ((hprops ω).2.2.2.1 r.toNNReal)
      rw [frontier_halfSpaceDomain, Set.indicator_of_mem heq0]
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one, hV_Ioc]
  have href_eq : ∀ t ω (i : Fin d), Xref t ω i = X t ω i -
      stieltjesProcessIntegral (fun s ω' ↦ (conormalVector (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ))
        (fun _ ↦ -EuclideanSpace.single 0 (1 : ℝ)) (Xref s ω')) i) L t ω := fun t ω i ↦ by
    have hconst_i : stieltjesProcessIntegral (fun s ω' ↦ (conormalVector
        (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ))
        (fun _ ↦ -EuclideanSpace.single 0 (1 : ℝ)) (Xref s ω')) i) L t ω =
        ((1 / 2 : ℝ) * (-((EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin d)) i))) *
          (L t ω - L 0 ω) := by
      have hcongr : (fun s ω' ↦ (conormalVector (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ))
          (fun _ ↦ -EuclideanSpace.single 0 (1 : ℝ)) (Xref s ω')) i) =
          fun _ _ ↦ (1 / 2 : ℝ) *
            (-((EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin d)) i)) := by
        ext s ω'; simp [conormalVector_one]
      rw [hcongr]
      have hL_bv : BoundedVariationOn (fun s ↦ L s ω) (Icc 0 t) :=
        (hL_mono ω).monotoneOn _ |>.boundedVariationOn (C := max |L 0 ω| |L t ω|) fun s hs ↦
          abs_le.mpr
            ⟨by linarith [hL_mono ω hs.1, neg_abs_le (L 0 ω), le_max_left |L 0 ω| |L t ω|],
             by linarith [hL_mono ω hs.2, le_abs_self (L t ω), le_max_right |L 0 ω| |L t ω|]⟩
      exact stieltjesProcessIntegral_const_left _ (hL_cont ω).continuousOn hL_bv
    rw [hconst_i, hL0 ω, sub_zero]
    simp only [Xref, halfSpaceReflectedProcess_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  exact ⟨hmem, hXref_sa, hL_sa, hXref_cont, hL_cont, hL_mono, hL0, hfront, href_eq⟩

/-- Full `IsReflectedEllipticItoDiffusion` witness on `halfSpaceDomain d` (`[NeZero d]`) driven
by `piGluedWienerProcess (Fin d)` under `piGluedWienerMeasure (Fin d)` with `μ = 0`, `σ = I_d`,
and oblique reflection $\gamma = -\frac{1}{2} e_0$. -/
theorem isReflectedEllipticItoDiffusion_halfSpace (d : ℕ) [NeZero d]
    (x₀ : EuclideanSpace ℝ (Fin d)) (hx₀ : x₀ ∈ closure (halfSpaceDomain d)) :
    let B := piGluedWienerProcess (Fin d)
    let X := constCoeffDiffusion B x₀ 0 1
    let γ := conormalVector (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ))
      (fun _ ↦ -EuclideanSpace.single 0 (1 : ℝ))
    IsReflectedEllipticItoDiffusion (isFilteredIndepPreBrownian_piGluedWienerProcess (Fin d))
      (halfSpaceDomain d) (fun _ ↦ 0) (fun _ ↦ 1) γ X (halfSpaceReflectedProcess X)
      (halfSpaceLocalTime X) := by
  intro B X γ
  let P := piGluedWienerMeasure (Fin d)
  let ℱ := Filtration.natural (fun u ω (i : Fin d) ↦ B i u ω) fun u ↦
    (Measurable.of_eval fun i ↦
      (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable
  have hdiff := isEllipticItoDiffusion_constCoeff d x₀ 0 1
  have hX0 : ∀ ω, 0 ≤ X 0 ω 0 := fun ω ↦ by
    have hmem : x₀ ∈ {x : EuclideanSpace ℝ (Fin d) | 0 ≤ x 0} :=
      closure_halfSpaceDomain d ▸ hx₀
    have hB0 (k : Fin d) : B k 0 ω = 0 := by simp [B, piGluedWienerProcess_apply]
    simpa [X, constCoeffDiffusion_apply, hB0] using hmem
  have hX_cont : ∀ ω, Continuous (fun t ↦ X t ω) := fun ω ↦ by
    have hc : Continuous (fun t ↦ fun i : Fin d ↦ X t ω i) := continuous_pi fun i ↦ by
      simp_rw [X, constCoeffDiffusion_apply]
      exact (continuous_const.add (NNReal.continuous_coe.mul continuous_const)).add
        (continuous_finsetSum Finset.univ fun k _ ↦
          continuous_const.mul (continuous_gluedWienerProcess (ω k)))
    exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp hc
  refine ⟨isSkorohodReflectionSolution_halfSpace d ℱ hdiff.stronglyAdapted_X hX_cont hX0,
    hdiff.ae_continuous_B,
    fun i T ↦ .of_forall fun _ ↦ integrableOn_const (hs := measure_Ioc_lt_top.ne),
    fun i k ↦ (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const,
    fun t i ↦ ?_⟩
  filter_upwards [hdiff.eq_ae t i] with ω hω
  exact hω

/-- Nontrivial 2D domain-authentic witness: on `Fin 2 → ℕ → C(unitInterval, ℝ)` starting at `0`,
the half-space reflected Brownian motion `(X, Xref, L)` is a genuine `IsEllipticItoDiffusion`,
`IsSkorohodReflectionSolution`, and `IsReflectedEllipticItoDiffusion`, with strictly positive local
time on a sample path hitting negative `x₀`. -/
theorem exists_nontrivial_reflectedEllipticItoDiffusion :
    Nontrivial (Fin 2 → ℕ → C(unitInterval, ℝ)) ∧
      let B := piGluedWienerProcess (Fin 2)
      let X := constCoeffDiffusion B 0 0 1
      let γ := conormalVector (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun _ ↦ -EuclideanSpace.single 0 (1 : ℝ))
      IsEllipticItoDiffusion (isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 2))
        (fun _ ↦ 0) (fun _ ↦ 1) X ∧
      IsReflectedEllipticItoDiffusion (isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 2))
        (halfSpaceDomain 2) (fun _ ↦ 0) (fun _ ↦ 1) γ X (halfSpaceReflectedProcess X)
        (halfSpaceLocalTime X) ∧
      ∃ ω, 0 < halfSpaceLocalTime X 1 ω := by
  refine ⟨inferInstance, isEllipticItoDiffusion_constCoeff 2 0 0 1,
    isReflectedEllipticItoDiffusion_halfSpace 2 0 (by rw [closure_halfSpaceDomain]; simp), ?_⟩
  let g : C(unitInterval, ℝ) := ⟨fun t ↦ -(t : ℝ), continuous_subtype_val.neg⟩
  let ω₀ : Fin 2 → ℕ → C(unitInterval, ℝ) := fun _ _ ↦ g
  refine ⟨ω₀, ?_⟩
  have hB1 (k : Fin 2) : piGluedWienerProcess (Fin 2) k 1 ω₀ = -1 := by
    rw [piGluedWienerProcess_apply, show (1 : ℝ≥0) = ((1 : ℕ) : ℝ≥0) from Nat.cast_one.symm,
      gluedWienerProcess_natCast]
    simp [ω₀, g]
  have h1 : constCoeffDiffusion (piGluedWienerProcess (Fin 2)) 0 0 1 1 ω₀ 0 = -1 := by
    simp only [constCoeffDiffusion_apply, PiLp.zero_apply, mul_zero, add_zero, zero_add]
    change ∑ k : Fin 2,
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 k * piGluedWienerProcess (Fin 2) k 1 ω₀ = -1
    simp_rw [hB1]
    simp
  have hsup : (1 : ℝ) ≤ sSup ((fun s ↦ max 0 (-(constCoeffDiffusion
      (piGluedWienerProcess (Fin 2)) 0 0 1 s ω₀ 0))) '' Icc 0 1) := by
    have hbdd : BddAbove ((fun s ↦ max 0 (-(constCoeffDiffusion
        (piGluedWienerProcess (Fin 2)) 0 0 1 s ω₀ 0))) '' Icc 0 1) := by
      refine (isCompact_Icc.image ?_).bddAbove
      refine continuous_const.max ((continuous_apply 0).comp
        ((PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_)).neg
      have hc : Continuous (fun t ↦ fun i : Fin 2 ↦
          constCoeffDiffusion (piGluedWienerProcess (Fin 2)) 0 0 1 t ω₀ i) :=
        continuous_pi fun i ↦ by
          simp_rw [constCoeffDiffusion_apply]
          exact (continuous_const.add (NNReal.continuous_coe.mul continuous_const)).add
            (continuous_finsetSum Finset.univ fun k _ ↦
              continuous_const.mul (continuous_gluedWienerProcess (ω₀ k)))
      exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp hc
    have hmem : (1 : ℝ) ∈ (fun s ↦ max 0 (-(constCoeffDiffusion
        (piGluedWienerProcess (Fin 2)) 0 0 1 s ω₀ 0))) '' Icc 0 1 := by
      refine ⟨1, right_mem_Icc.mpr zero_le_one, ?_⟩
      change max 0 (-(constCoeffDiffusion (piGluedWienerProcess (Fin 2)) 0 0 1 1 ω₀ 0)) = 1
      rw [h1]; norm_num
    exact le_csSup hbdd hmem
  rw [halfSpaceLocalTime_def]
  linarith

end DiffusionsAndSkorohod

end Papers.arxiv_2311_09456

end
