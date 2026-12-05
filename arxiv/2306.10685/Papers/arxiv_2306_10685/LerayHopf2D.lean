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

public import Papers.arxiv_2306_10685.LerayHopf2DEnstrophy
public import Papers.arxiv_2306_10685.LerayHopf2DUniqueness

import PaperLib.Analysis.Fourier.PeriodicSobolev.Gradient
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.MeasureTheory.Function.L2Space

/-!
# 2D Leray-Hopf Existence, Uniqueness, and Solution Operator (`arXiv:2306.10685`)

This module constructs the canonical 2D periodic Leray-Hopf Navier-Stokes solution operator
$\Psi : H \to Y = L^2(0, T; V)$ (`Remark 3.2`, `lop83.tex:983-990`) and proves existence,
uniqueness, uniform quantitative Lipschitz continuity on closed balls, continuity, and Borel
measurability under standard Lean axioms:

* `lerayHopfSolOp2D`, `tendsto_galerkinSolOp_two`: strong $Y$-limit of the 2D Galerkin
  solution operators.
* `exists_lipschitzOnWith_lerayHopfSolOp2D`, `continuous_lerayHopfSolOp2D`,
  `measurable_lerayHopfSolOp2D`: quantitative ball-Lipschitz bound, global continuity, and
  Borel measurability of `lerayHopfSolOp2D`.
* `exists_isLerayHopfWeakSol_two`: existence of a genuine Leray-Hopf weak solution
  representative matching `lerayHopfSolOp2D`.
* `lerayHopf2D_unique`, `eq_lerayHopfSolOp2D_of_isLerayHopfWeakSol`: uniqueness of 2D weak
  Navier-Stokes solutions in $L^2(0, T; V) \cap L^\infty(0, T; H)$ and identification with
  `lerayHopfSolOp2D`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Real UnitAddTorus

namespace Papers.arxiv_2306_10685

/-! ### 1. Limit Solution Operator `lerayHopfSolOp2D`, Lipschitz Continuity, and Measurability -/

section SolutionOperator

/-- Canonical 2D Leray-Hopf Navier-Stokes solution operator $\Psi : H \to Y = L^2(0, T; V)$,
defined as the strong $Y$-limit of the 2D Galerkin solution operators (`Remark 3.2`). -/
def lerayHopfSolOp2D (ν T : ℝ) (_hν : 0 < ν) (hT : 0 ≤ T) (u₀ : H 2) : Y 2 T :=
  limUnder atTop (fun m ↦ galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT m u₀)

/-- Definitional unfolding of `lerayHopfSolOp2D`. -/
theorem lerayHopfSolOp2D_def (ν T : ℝ) (hν : 0 < ν) (hT : 0 ≤ T) (u₀ : H 2) :
    lerayHopfSolOp2D ν T hν hT u₀ =
      limUnder atTop (fun m ↦ galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT m u₀) := by
  rfl

/-- Strong convergence in $Y = L^2(0, T; V)$ of the 2D Galerkin operators to `lerayHopfSolOp2D`. -/
theorem tendsto_galerkinSolOp_two {ν T : ℝ} (hν : 0 < ν) (hT : 0 ≤ T) (u₀ : H 2) :
    Tendsto (fun m ↦ galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT m u₀) atTop
      (𝓝 (lerayHopfSolOp2D ν T hν hT u₀)) := by
  rw [lerayHopfSolOp2D_def]
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cauchySeq_galerkinSolOp_two hν hT u₀))

/-- Remark 3.2 (`lop83.tex:983`): quantitative Lipschitz continuity of `lerayHopfSolOp2D` on
closed balls `Metric.closedBall (0 : H 2) R`, uniform in $T$. -/
theorem exists_lipschitzOnWith_lerayHopfSolOp2D :
    ∃ C₂ > 0, ∀ {ν T R : ℝ} (hν : 0 < ν) (hT : 0 ≤ T) (_hR : 0 ≤ R),
      LipschitzOnWith ((1 / Real.sqrt ν) * Real.exp (C₂ * R ^ 2 / ν ^ 2)).toNNReal
        (lerayHopfSolOp2D ν T hν hT) (Metric.closedBall (0 : H 2) R) := by
  obtain ⟨C₂, hC₂, hlip⟩ := exists_lipschitzOnWith_galerkinSolOp_two
  refine ⟨C₂, hC₂, fun {ν T R} hν hT hR ↦ ?_⟩
  let K : ℝ≥0 := ((1 / Real.sqrt ν) * Real.exp (C₂ * R ^ 2 / ν ^ 2)).toNNReal
  refine LipschitzOnWith.of_dist_le_mul fun u₀ hu₀ v₀ hv₀ ↦ ?_
  have htend : Tendsto (fun m ↦ dist (galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT m u₀)
      (galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT m v₀)) atTop
      (𝓝 (dist (lerayHopfSolOp2D ν T hν hT u₀) (lerayHopfSolOp2D ν T hν hT v₀))) :=
    (tendsto_galerkinSolOp_two hν hT u₀).dist (tendsto_galerkinSolOp_two hν hT v₀)
  refine le_of_tendsto htend (Filter.Eventually.of_forall fun m ↦ ?_)
  exact (hlip hν hT hR m).1.dist_le_mul u₀ hu₀ v₀ hv₀

/-- Global continuity of the 2D Leray-Hopf solution operator `lerayHopfSolOp2D` on `H 2`. -/
theorem continuous_lerayHopfSolOp2D {ν T : ℝ} (hν : 0 < ν) (hT : 0 ≤ T) :
    Continuous (lerayHopfSolOp2D ν T hν hT) := by
  obtain ⟨C₂, _, hlip⟩ := exists_lipschitzOnWith_lerayHopfSolOp2D
  rw [continuous_iff_continuousAt]
  intro u₀
  let R : ℝ := ‖u₀‖ + 1
  have hR : 0 ≤ R := by positivity
  have hcontOn : ContinuousOn (lerayHopfSolOp2D ν T hν hT) (Metric.closedBall (0 : H 2) R) :=
    (hlip hν hT hR).continuousOn
  have hmem : Metric.closedBall (0 : H 2) R ∈ 𝓝 u₀ := by
    refine Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds ?_) Metric.ball_subset_closedBall
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [R]; linarith
  exact hcontOn.continuousAt hmem

/-- Borel measurability of the 2D Leray-Hopf solution operator `lerayHopfSolOp2D`. -/
theorem measurable_lerayHopfSolOp2D (ν T : ℝ) (hν : 0 < ν) (hT : 0 ≤ T)
    {mH : MeasurableSpace (H 2)} [@BorelSpace (H 2) _ mH]
    {mY : MeasurableSpace (Y 2 T)} [@BorelSpace (Y 2 T) _ mY] :
    @Measurable (H 2) (Y 2 T) mH mY (lerayHopfSolOp2D ν T hν hT) := by
  let _ : MeasurableSpace (H 2) := mH
  let _ : MeasurableSpace (Y 2 T) := mY
  exact (continuous_lerayHopfSolOp2D hν hT).measurable

end SolutionOperator

/-! ### 2. Existence of a Leray-Hopf Weak Solution Representative -/

section Existence

private theorem norm_toL2_le_two (v : V 2) : ‖v.toL2‖ ≤ ‖v‖ := by
  have h := UnitAddTorus.PeriodicSolenoidalH1.norm_toL2_le v
  rwa [div_self Real.two_pi_pos.ne', one_mul] at h

private theorem continuous_stokesConvective_triple :
    Continuous (fun p : V 2 × V 2 × V 2 ↦ UnitAddTorus.stokesConvective p.1 p.2.1 p.2.2) := by
  obtain ⟨C, hC, hbound⟩ :=
    UnitAddTorus.exists_stokesConvective_norm_bound (d := 2) (by norm_num) (2 * Real.pi)
  rw [Metric.continuous_iff]
  intro ⟨u, v, w⟩ ε hε
  let M : ℝ := C * ((‖u‖ + 1) * (‖v‖ + 1) + (‖u‖ + 1) * (‖w‖ + 1) + (‖v‖ + 1) * (‖w‖ + 1)) + 1
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / M), lt_min one_pos (div_pos hε hM), fun ⟨u', v', w'⟩ hdist ↦ ?_⟩
  have hdu : ‖u' - u‖ < min 1 (ε / M) := by
    rw [← dist_eq_norm]; exact lt_of_le_of_lt (le_max_left _ _) hdist
  have hdv : ‖v' - v‖ < min 1 (ε / M) := by
    rw [← dist_eq_norm]
    exact lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hdist
  have hdw : ‖w' - w‖ < min 1 (ε / M) := by
    rw [← dist_eq_norm]
    exact lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hdist
  have hu' : ‖u'‖ ≤ ‖u‖ + 1 := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub u' u 0
    have h2 : ‖u'‖ ≤ ‖u' - u‖ + ‖u‖ := by simpa using norm_add_le (u' - u) u
    linarith [hdu.trans_le (min_le_left _ _)]
  have hv' : ‖v'‖ ≤ ‖v‖ + 1 := by
    have h2 : ‖v'‖ ≤ ‖v' - v‖ + ‖v‖ := by simpa using norm_add_le (v' - v) v
    linarith [hdv.trans_le (min_le_left _ _)]
  have hsplit : UnitAddTorus.stokesConvective u' v' w' - UnitAddTorus.stokesConvective u v w =
      UnitAddTorus.stokesConvective (u' - u) v' w' +
      UnitAddTorus.stokesConvective u (v' - v) w' +
      UnitAddTorus.stokesConvective u v (w' - w) := by
    rw [UnitAddTorus.stokesConvective_sub_left (by norm_num),
      UnitAddTorus.stokesConvective_sub_mid (by norm_num),
      UnitAddTorus.stokesConvective_sub_right (by norm_num)]
    ring
  have hw' : ‖w'‖ ≤ ‖w‖ + 1 := by
    have h2 : ‖w'‖ ≤ ‖w' - w‖ + ‖w‖ := by simpa using norm_add_le (w' - w) w
    linarith [hdw.trans_le (min_le_left _ _)]
  rw [Real.dist_eq, hsplit]
  have h1 := hbound (u' - u) v' w'
  have h2 := hbound u (v' - v) w'
  have h3 := hbound u v (w' - w)
  have ht1 : |UnitAddTorus.stokesConvective (u' - u) v' w'| ≤
      C * (‖v‖ + 1) * (‖w‖ + 1) * ‖u' - u‖ := by
    calc |UnitAddTorus.stokesConvective (u' - u) v' w'|
        ≤ C * ‖u' - u‖ * ‖v'‖ * ‖w'‖ := h1
      _ = C * (‖v'‖ * ‖w'‖) * ‖u' - u‖ := by ring
      _ ≤ C * ((‖v‖ + 1) * (‖w‖ + 1)) * ‖u' - u‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul hv' hw' (norm_nonneg _) (by positivity)) hC.le) (norm_nonneg _)
      _ = _ := by ring
  have ht2 : |UnitAddTorus.stokesConvective u (v' - v) w'| ≤
      C * (‖u‖ + 1) * (‖w‖ + 1) * ‖v' - v‖ := by
    calc |UnitAddTorus.stokesConvective u (v' - v) w'|
        ≤ C * ‖u‖ * ‖v' - v‖ * ‖w'‖ := h2
      _ = C * (‖u‖ * ‖w'‖) * ‖v' - v‖ := by ring
      _ ≤ C * ((‖u‖ + 1) * (‖w‖ + 1)) * ‖v' - v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul (by linarith) hw' (norm_nonneg _) (by positivity)) hC.le) (norm_nonneg _)
      _ = _ := by ring
  have ht3 : |UnitAddTorus.stokesConvective u v (w' - w)| ≤
      C * (‖u‖ + 1) * (‖v‖ + 1) * ‖w' - w‖ := by
    calc |UnitAddTorus.stokesConvective u v (w' - w)|
        ≤ C * ‖u‖ * ‖v‖ * ‖w' - w‖ := h3
      _ ≤ C * (‖u‖ + 1) * (‖v‖ + 1) * ‖w' - w‖ := by
          have hmul : ‖u‖ * ‖v‖ ≤ (‖u‖ + 1) * (‖v‖ + 1) :=
            mul_le_mul (by linarith) (by linarith) (norm_nonneg _) (by positivity)
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul hC.le)
            (norm_nonneg (w' - w))
          linarith
  have habs : |UnitAddTorus.stokesConvective (u' - u) v' w' +
      UnitAddTorus.stokesConvective u (v' - v) w' +
      UnitAddTorus.stokesConvective u v (w' - w)| ≤
      |UnitAddTorus.stokesConvective (u' - u) v' w'| +
      |UnitAddTorus.stokesConvective u (v' - v) w'| +
      |UnitAddTorus.stokesConvective u v (w' - w)| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  let δ := min 1 (ε / M)
  have hδ : δ ≤ ε / M := min_le_right _ _
  calc |UnitAddTorus.stokesConvective (u' - u) v' w' +
        UnitAddTorus.stokesConvective u (v' - v) w' +
        UnitAddTorus.stokesConvective u v (w' - w)|
      ≤ C * (‖v‖ + 1) * (‖w‖ + 1) * δ + C * (‖u‖ + 1) * (‖w‖ + 1) * δ +
          C * (‖u‖ + 1) * (‖v‖ + 1) * δ := by
        have h1' : C * (‖v‖ + 1) * (‖w‖ + 1) * ‖u' - u‖ ≤ C * (‖v‖ + 1) * (‖w‖ + 1) * δ :=
          mul_le_mul_of_nonneg_left hdu.le (by positivity)
        have h2' : C * (‖u‖ + 1) * (‖w‖ + 1) * ‖v' - v‖ ≤ C * (‖u‖ + 1) * (‖w‖ + 1) * δ :=
          mul_le_mul_of_nonneg_left hdv.le (by positivity)
        have h3' : C * (‖u‖ + 1) * (‖v‖ + 1) * ‖w' - w‖ ≤ C * (‖u‖ + 1) * (‖v‖ + 1) * δ :=
          mul_le_mul_of_nonneg_left hdw.le (by positivity)
        linarith
    _ = (M - 1) * δ := by dsimp only [M]; ring
    _ < M * δ := by nlinarith [lt_min one_pos (div_pos hε hM)]
    _ ≤ M * (ε / M) := mul_le_mul_of_nonneg_left hδ hM.le
    _ = ε := mul_div_cancel₀ ε hM.ne'

private theorem exists_mem_Icc_toScaledTorus2 (z : UnitAddTorus (Fin 2)) :
    ∃ x : Fin 2 → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) ∧
      UnitAddTorus.toScaledTorus 2 (2 * Real.pi) x = z := by
  let x : Fin 2 → ℝ := fun i ↦ 2 * Real.pi * (AddCircle.equivIco (1 : ℝ) 0 (z i)).1
  refine ⟨x, fun i ↦ ?_, funext fun i ↦ ?_⟩
  · have hmem := (AddCircle.equivIco (1 : ℝ) 0 (z i)).2
    simp only [Set.mem_Ico, zero_add] at hmem
    exact ⟨mul_nonneg Real.two_pi_pos.le hmem.1, by nlinarith [hmem.2, Real.two_pi_pos]⟩
  · simp only [x, UnitAddTorus.toScaledTorus_apply,
      mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
    exact (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply (z i)

private theorem continuousOn_fluctSliceV_two {T : ℝ} {φ : ℝ → UnitAddTorus (Fin 2) → Fin 2 → ℝ}
    (hφ : IsSmoothDivFreeTestField 2 T φ) :
    ContinuousOn hφ.fluctSliceV (Set.Icc 0 T) := by
  have hφ1 := ((isSmoothDivFreeTestField_def 2 T φ).1 hφ).1
  let μ := UnitAddTorus.periodicBoxMeasure 2 (2 * Real.pi)
  have hgrad_eq (t : ℝ) (i j : Fin 2) (x : Fin 2 → ℝ) :
      UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi) (fun w ↦ φ t w i) j
          (UnitAddTorus.toScaledTorus 2 (2 * Real.pi) x) =
        fderiv ℝ (fun p : ℝ × (Fin 2 → ℝ) ↦
          φ p.1 (UnitAddTorus.toScaledTorus 2 (2 * Real.pi) p.2) i) (t, x) (0, Pi.single j 1) := by
    have hL : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    rw [UnitAddTorus.scaledTorusPartDeriv_apply, TauCeti.UnitAddTorus.torusPartDeriv_apply]
    have hEq : (fun s : ℝ ↦ φ t (UnitAddTorus.toScaledTorus 2 (2 * Real.pi) x +
          Pi.single j (s : UnitAddCircle)) i) =
        fun s : ℝ ↦ φ t (UnitAddTorus.toScaledTorus 2 (2 * Real.pi)
          (x + Pi.single j (2 * Real.pi * s))) i := by
      ext s; congr 1; funext r
      rw [Pi.add_apply, UnitAddTorus.toScaledTorus_apply, UnitAddTorus.toScaledTorus_apply]
      by_cases hr : r = j
      · subst hr; simp only [Pi.add_apply, Pi.single_eq_same, add_div,
          mul_div_cancel_left₀ _ hL, QuotientAddGroup.mk_add]
      · simp [hr]
    let he : Fin 2 → ℝ := Pi.single j (1 : ℝ)
    have hpath : HasDerivAt (fun s : ℝ ↦ (t, x + Pi.single j (2 * Real.pi * s)))
        (0, (2 * Real.pi) • he) 0 := by
      have h1 : (fun s : ℝ ↦ (t, x + Pi.single j (2 * Real.pi * s))) =
          fun s : ℝ ↦ (t, x + (2 * Real.pi * s) • he) := by
        ext s r
        · rfl
        · simp only [he]; by_cases hr : r = j <;> simp [hr]
      rw [h1]
      have hm : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)
      have hx : HasDerivAt (fun s : ℝ ↦ x + (2 * Real.pi * s) • he) (0 + (2 * Real.pi) • he) 0 :=
        (hasDerivAt_const (0 : ℝ) x).add (hm.smul_const he)
      rw [zero_add] at hx
      exact HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) t) hx
    have hf := ((hφ1 i).differentiable (by simp) (t, x)).hasFDerivAt
    have h0eq : (t, x + Pi.single j (2 * Real.pi * (0 : ℝ))) = (t, x) := by simp
    have hd := ((h0eq.symm ▸ hf).comp_hasDerivAt 0 hpath).deriv
    dsimp only [Function.comp_def] at hd
    simp only [mul_zero, Pi.single_zero, add_zero] at hd
    rw [hEq, hd, show ((0 : ℝ), (2 * Real.pi) • he) = (2 * Real.pi) • ((0 : ℝ), he) by simp,
      map_smul, smul_eq_mul, inv_mul_cancel_left₀ hL]
  have hnorm_diff_le (t s : ℝ) :
      ‖hφ.fluctSliceV t - hφ.fluctSliceV s‖ ^ 2 ≤
        ∑ i : Fin 2, ∑ j : Fin 2, ∫ z,
          (UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi) (fun w ↦ φ t w i) j z -
            UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi) (fun w ↦ φ s w i) j z) ^ 2 ∂μ := by
    let u : V 2 := hφ.fluctSliceV t - hφ.fluctSliceV s
    have hpd (g : UnitAddTorus.PeriodicSobolev 2 (2 * Real.pi) 1) (j : Fin 2) :
        UnitAddTorus.periodicPartialDerivL2 2 (2 * Real.pi) j g =
          UnitAddTorus.periodicPartDeriv j g := by
      refine UnitAddTorus.eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
      · rw [UnitAddTorus.torusCosCoeff_periodicPartialDerivL2,
          UnitAddTorus.torusCosCoeff_periodicPartDeriv]; ring
      · rw [UnitAddTorus.torusSinCoeff_periodicPartialDerivL2,
          UnitAddTorus.torusSinCoeff_periodicPartDeriv]
    have hu_norm : ‖u‖ ^ 2 = ∑ i : Fin 2, ∑ j : Fin 2, ∫ z,
        ((UnitAddTorus.periodicPartDeriv j (u.comp i) : UnitAddTorus (Fin 2) → ℝ) z) ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq,
        UnitAddTorus.PeriodicSolenoidalH1.inner_eq_periodicVecGradInner,
        UnitAddTorus.periodicVecGradInner_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← UnitAddTorus.sum_inner_periodicPartialDerivL2_eq_periodicGradInner]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hpd, L2.inner_def]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
        dsimp only
        rw [RCLike.inner_apply, RCLike.conj_to_real,
          UnitAddTorus.PeriodicSolenoidalH1.comp_def, sq])
    have hu_inner : ‖u‖ ^ 2 = ∑ i : Fin 2, ∑ j : Fin 2, ∫ z,
        (UnitAddTorus.periodicPartDeriv j (u.comp i) : UnitAddTorus (Fin 2) → ℝ) z *
          (UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi) (fun w ↦ φ t w i) j z -
            UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi) (fun w ↦ φ s w i) j z) ∂μ := by
      have h1 : ‖u‖ ^ 2 = ⟪u, hφ.fluctSliceV t⟫_ℝ - ⟪u, hφ.fluctSliceV s⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq, show u = hφ.fluctSliceV t - hφ.fluctSliceV s from rfl,
          inner_sub_right]
      rw [h1, hφ.inner_fluctSliceV_eq u t, hφ.inner_fluctSliceV_eq u s, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hc (a : ℝ) : Continuous (UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi)
          (fun w ↦ φ a w i) j) := by
        refine UnitAddTorus.continuous_scaledTorusPartDeriv (2 * Real.pi) ?_ j
        refine ContDiff.of_le (n := (⊤ : ℕ∞)) ?_ (by simp)
        rw [← UnitAddTorus.isSmoothPeriodicTorus_iff_contDiff_torusLift Real.two_pi_pos.ne',
          UnitAddTorus.isSmoothPeriodicTorus_iff]
        exact (hφ1 i).comp (contDiff_const.prodMk contDiff_id)
      have hint (a : ℝ) : Integrable (fun z ↦
          (UnitAddTorus.periodicPartDeriv j (u.comp i) : UnitAddTorus (Fin 2) → ℝ) z *
            UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi) (fun w ↦ φ a w i) j z) μ :=
        (Lp.memLp (UnitAddTorus.periodicPartDeriv j (u.comp i))).integrable_mul
          ((hc a).memLp_of_hasCompactSupport (p := 2) (.of_compactSpace _))
      rw [← integral_sub (hint t) (hint s)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring)
    have hle_ij (i j : Fin 2) :
        ∫ z, (UnitAddTorus.periodicPartDeriv j (u.comp i) : UnitAddTorus (Fin 2) → ℝ) z *
            (UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi) (fun w ↦ φ t w i) j z -
              UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi) (fun w ↦ φ s w i) j z) ∂μ ≤
          (1 / 2 : ℝ) * ∫ z,
              ((UnitAddTorus.periodicPartDeriv j (u.comp i) : UnitAddTorus (Fin 2) → ℝ) z) ^ 2 ∂μ +
            (1 / 2 : ℝ) * ∫ z,
              (UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi) (fun w ↦ φ t w i) j z -
                UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi)
                  (fun w ↦ φ s w i) j z) ^ 2 ∂μ := by
      have hc (a : ℝ) : Continuous (UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi)
          (fun w ↦ φ a w i) j) := by
        refine UnitAddTorus.continuous_scaledTorusPartDeriv (2 * Real.pi) ?_ j
        refine ContDiff.of_le (n := (⊤ : ℕ∞)) ?_ (by simp)
        rw [← UnitAddTorus.isSmoothPeriodicTorus_iff_contDiff_torusLift Real.two_pi_pos.ne',
          UnitAddTorus.isSmoothPeriodicTorus_iff]
        exact (hφ1 i).comp (contDiff_const.prodMk contDiff_id)
      have hcd : Continuous (fun z ↦
          UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi) (fun w ↦ φ t w i) j z -
            UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi) (fun w ↦ φ s w i) j z) :=
        (hc t).sub (hc s)
      have hI1 : Integrable (fun z ↦
          (UnitAddTorus.periodicPartDeriv j (u.comp i) : UnitAddTorus (Fin 2) → ℝ) z *
            (UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi) (fun w ↦ φ t w i) j z -
              UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi) (fun w ↦ φ s w i) j z)) μ :=
        (Lp.memLp (UnitAddTorus.periodicPartDeriv j (u.comp i))).integrable_mul
          (hcd.memLp_of_hasCompactSupport (p := 2) (.of_compactSpace _))
      have hIa : Integrable (fun z ↦ (1 / 2 : ℝ) *
          ((UnitAddTorus.periodicPartDeriv j (u.comp i) : UnitAddTorus (Fin 2) → ℝ) z) ^ 2) μ :=
        (Lp.memLp (UnitAddTorus.periodicPartDeriv j (u.comp i))).integrable_sq.const_mul _
      have hIb : Integrable (fun z ↦ (1 / 2 : ℝ) *
          (UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi) (fun w ↦ φ t w i) j z -
            UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi) (fun w ↦ φ s w i) j z) ^ 2) μ :=
        ((hcd.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _
      have hsum : Integrable (fun z ↦ (1 / 2 : ℝ) *
          ((UnitAddTorus.periodicPartDeriv j (u.comp i) : UnitAddTorus (Fin 2) → ℝ) z) ^ 2 +
          (1 / 2 : ℝ) * (UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi) (fun w ↦ φ t w i) j z -
            UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi) (fun w ↦ φ s w i) j z) ^ 2) μ :=
        hIa.add hIb
      have hmono := integral_mono hI1 hsum fun z ↦ by
        nlinarith [sq_nonneg
          ((UnitAddTorus.periodicPartDeriv j (u.comp i) : UnitAddTorus (Fin 2) → ℝ) z -
            (UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi) (fun w ↦ φ t w i) j z -
              UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi) (fun w ↦ φ s w i) j z))]
      rw [integral_add hIa hIb, integral_const_mul, integral_const_mul] at hmono
      exact hmono
    have hsum_le : ‖u‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2, ∫ z,
        (UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi) (fun w ↦ φ t w i) j z -
          UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi) (fun w ↦ φ s w i) j z) ^ 2 ∂μ := by
      have htot := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 2))) ↦
        Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 2))) ↦ hle_ij i j
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at htot
      rw [← hu_inner, ← hu_norm] at htot
      exact htot
    linarith
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  let K : Set (ℝ × (Fin 2 → ℝ)) :=
    Set.Icc 0 T ×ˢ Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) (2 * Real.pi))
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  let G (i j : Fin 2) : ℝ × (Fin 2 → ℝ) → ℝ := fun p ↦
    fderiv ℝ (fun q : ℝ × (Fin 2 → ℝ) ↦
      φ q.1 (UnitAddTorus.toScaledTorus 2 (2 * Real.pi) q.2) i) p (0, Pi.single j 1)
  have hG_uc (i j : Fin 2) : UniformContinuousOn (G i j) K :=
    hK.uniformContinuousOn_of_continuous
      ((((hφ1 i).fderiv_right (m :=
        (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).continuous.continuousOn)
  let η : ℝ := ε / (4 * (2 * Real.pi))
  have hη : 0 < η := by positivity
  have hex (i j : Fin 2) : ∃ δ > 0, ∀ a ∈ K, ∀ b ∈ K, dist a b < δ → dist (G i j a) (G i j b) < η :=
    Metric.uniformContinuousOn_iff.1 (hG_uc i j) η hη
  choose δ hδ_pos hδ using hex
  let δ₀ : ℝ := min (min (δ 0 0) (δ 0 1)) (min (δ 1 0) (δ 1 1))
  have hδ₀_pos : 0 < δ₀ :=
    lt_min (lt_min (hδ_pos 0 0) (hδ_pos 0 1)) (lt_min (hδ_pos 1 0) (hδ_pos 1 1))
  refine ⟨δ₀, hδ₀_pos, fun s hs hst ↦ ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖hφ.fluctSliceV s - hφ.fluctSliceV t‖ ^ 2 < ε ^ 2 := by
    have hle (i j : Fin 2) :
        ∫ z, (UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi) (fun w ↦ φ s w i) j z -
          UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi) (fun w ↦ φ t w i) j z) ^ 2 ∂μ ≤
          (2 * Real.pi) ^ 2 * η ^ 2 := by
      have hpt (z : UnitAddTorus (Fin 2)) :
          (UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi) (fun w ↦ φ s w i) j z -
            UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi) (fun w ↦ φ t w i) j z) ^ 2 ≤
            η ^ 2 := by
        obtain ⟨x, hx, rfl⟩ := exists_mem_Icc_toScaledTorus2 z
        rw [hgrad_eq s i j x, hgrad_eq t i j x]
        have hdist_lt : dist (s, x) (t, x) < δ i j := by
          have hle_δ : δ₀ ≤ δ i j := by fin_cases i <;> fin_cases j <;> simp [δ₀]
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
          exact hst.trans_le hle_δ
        have hGlt := hδ i j (s, x) ⟨hs, fun r _ ↦ hx r⟩ (t, x) ⟨ht, fun r _ ↦ hx r⟩ hdist_lt
        rw [Real.dist_eq] at hGlt
        calc (G i j (s, x) - G i j (t, x)) ^ 2 = |G i j (s, x) - G i j (t, x)| ^ 2 :=
          (sq_abs _).symm
          _ ≤ η ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hGlt.le 2
      rw [UnitAddTorus.integral_periodicBoxMeasure_real Real.two_pi_pos.le]
      have hint : Integrable (fun z ↦
          (UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi) (fun w ↦ φ s w i) j z -
            UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi)
              (fun w ↦ φ t w i) j z) ^ 2) volume := by
        have hc (a : ℝ) : Continuous (UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi)
            (fun w ↦ φ a w i) j) := by
          refine UnitAddTorus.continuous_scaledTorusPartDeriv (2 * Real.pi) ?_ j
          refine ContDiff.of_le (n := (⊤ : ℕ∞)) ?_ (by simp)
          rw [← UnitAddTorus.isSmoothPeriodicTorus_iff_contDiff_torusLift Real.two_pi_pos.ne',
            UnitAddTorus.isSmoothPeriodicTorus_iff]
          exact (hφ1 i).comp (contDiff_const.prodMk contDiff_id)
        exact (((hc s).sub (hc t)).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
      have hvol : ∫ _ : UnitAddTorus (Fin 2), (η ^ 2 : ℝ) = η ^ 2 := by
        rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
      have hmono := integral_mono hint (integrable_const (η ^ 2)) hpt
      rw [hvol] at hmono
      exact mul_le_mul_of_nonneg_left hmono (by positivity)
    have hsum : ∑ i : Fin 2, ∑ j : Fin 2,
        ∫ z, (UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi) (fun w ↦ φ s w i) j z -
          UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi) (fun w ↦ φ t w i) j z) ^ 2 ∂μ ≤
        4 * ((2 * Real.pi) ^ 2 * η ^ 2) := by
      have h1 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 2))) ↦
        Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 2))) ↦ hle i j
      refine h1.trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hlt : 4 * ((2 * Real.pi) ^ 2 * η ^ 2) < ε ^ 2 := by
      have heq : 4 * ((2 * Real.pi) ^ 2 * η ^ 2) = ε ^ 2 / 4 := by
        dsimp only [η]; field_simp [Real.two_pi_pos.ne']
      rw [heq]; nlinarith [sq_pos_of_pos hε]
    exact (hnorm_diff_le s t).trans_lt (hsum.trans_lt hlt)
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

private theorem exists_bound_fluctDtSliceV_two {T : ℝ} {φ : ℝ → UnitAddTorus (Fin 2) → Fin 2 → ℝ}
    (hφ : IsSmoothDivFreeTestField 2 T φ) :
    ∃ M ≥ 0, ∀ t ∈ Set.Icc 0 T, ‖(hφ.fluctDtSliceV t).toL2‖ ≤ M := by
  have hφ1 := ((isSmoothDivFreeTestField_def 2 T φ).1 hφ).1
  let K : Set (ℝ × (Fin 2 → ℝ)) :=
    Set.Icc 0 T ×ˢ Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) (2 * Real.pi))
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  let G (i : Fin 2) : ℝ × (Fin 2 → ℝ) → ℝ := fun p ↦
    fderiv ℝ (fun q : ℝ × (Fin 2 → ℝ) ↦
      φ q.1 (UnitAddTorus.toScaledTorus 2 (2 * Real.pi) q.2) i) p (1, 0)
  have hdt_eq (i : Fin 2) (t : ℝ) (x : Fin 2 → ℝ) :
      deriv (fun r ↦ φ r (UnitAddTorus.toScaledTorus 2 (2 * Real.pi) x) i) t = G i (t, x) := by
    have hf := ((hφ1 i).differentiable (by simp) (t, x)).hasFDerivAt
    exact (hf.comp_hasDerivAt t (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x))).deriv
  have hdt_cont (i : Fin 2) (t : ℝ) : Continuous (fun z ↦ deriv (fun r ↦ φ r z i) t) := by
    refine TauCeti.UnitAddTorus.continuous_of_contDiff_torusLift ?_
    refine ContDiff.of_le (n := (⊤ : ℕ∞)) ?_ (by simp)
    rw [← UnitAddTorus.isSmoothPeriodicTorus_iff_contDiff_torusLift Real.two_pi_pos.ne',
      UnitAddTorus.isSmoothPeriodicTorus_iff]
    rw [show (fun x ↦ deriv (fun r ↦ φ r (UnitAddTorus.toScaledTorus 2 (2 * Real.pi) x) i) t) =
        fun x ↦ G i (t, x) from funext (hdt_eq i t)]
    exact (((hφ1 i).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).comp
      (contDiff_const.prodMk contDiff_id)
  have hG_bdd (i : Fin 2) : ∃ B ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ z,
      |deriv (fun r ↦ φ r z i) t| ≤ B := by
    have hc : Continuous (G i) :=
      (((hφ1 i).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).continuous
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun t ht z ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := exists_mem_Icc_toScaledTorus2 z
    rw [hdt_eq i t x, ← Real.norm_eq_abs]
    exact (hB (t, x) ⟨ht, fun r _ ↦ hx r⟩).trans (le_max_left B 0)
  choose B hB_nn hB using hG_bdd
  let B₀ : ℝ := max (B 0) (B 1)
  have hB₀ : 0 ≤ B₀ := le_trans (hB_nn 0) (le_max_left _ _)
  let M : ℝ := Real.sqrt 2 * (2 * Real.pi) * B₀
  refine ⟨M, by positivity, fun t ht ↦ ?_⟩
  refine le_of_sq_le_sq ?_ (by positivity)
  let v := hφ.fluctDtSliceV t
  let μ := UnitAddTorus.periodicBoxMeasure 2 (2 * Real.pi)
  have hv_norm : ‖v.toL2‖ ^ 2 = ∑ i : Fin 2, ∫ z,
      ((v.toL2.comp i : UnitAddTorus (Fin 2) → ℝ) z) ^ 2 ∂μ := by
    rw [UnitAddTorus.PeriodicSolenoidalL2.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      dsimp only; rw [RCLike.inner_apply, RCLike.conj_to_real, sq])
  have hv_inner : ‖v.toL2‖ ^ 2 = ∑ i : Fin 2, ∫ z,
      (v.toL2.comp i : UnitAddTorus (Fin 2) → ℝ) z * deriv (fun r ↦ φ r z i) t ∂μ := by
    rw [← real_inner_self_eq_norm_sq]; exact hφ.inner_fluctDtSliceV_eq v t
  have hle_i (i : Fin 2) :
      ∫ z, (v.toL2.comp i : UnitAddTorus (Fin 2) → ℝ) z * deriv (fun r ↦ φ r z i) t ∂μ ≤
        (1 / 2 : ℝ) * ∫ z, ((v.toL2.comp i : UnitAddTorus (Fin 2) → ℝ) z) ^ 2 ∂μ +
          (1 / 2 : ℝ) * ((2 * Real.pi) ^ 2 * B₀ ^ 2) := by
    have hI1 : Integrable (fun z ↦
        (v.toL2.comp i : UnitAddTorus (Fin 2) → ℝ) z * deriv (fun r ↦ φ r z i) t) μ :=
      (Lp.memLp (v.toL2.comp i)).integrable_mul
        ((hdt_cont i t).memLp_of_hasCompactSupport (p := 2) (.of_compactSpace _))
    have hIa : Integrable (fun z ↦ (1 / 2 : ℝ) *
        ((v.toL2.comp i : UnitAddTorus (Fin 2) → ℝ) z) ^ 2) μ :=
      (Lp.memLp (v.toL2.comp i)).integrable_sq.const_mul _
    have hIb : Integrable (fun z ↦ (1 / 2 : ℝ) * (deriv (fun r ↦ φ r z i) t) ^ 2) μ :=
      (((hdt_cont i t).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _
    have hsum : Integrable (fun z ↦ (1 / 2 : ℝ) *
        ((v.toL2.comp i : UnitAddTorus (Fin 2) → ℝ) z) ^ 2 +
        (1 / 2 : ℝ) * (deriv (fun r ↦ φ r z i) t) ^ 2) μ := hIa.add hIb
    have hmono := integral_mono hI1 hsum fun z ↦ by
      nlinarith [sq_nonneg
        ((v.toL2.comp i : UnitAddTorus (Fin 2) → ℝ) z - deriv (fun r ↦ φ r z i) t)]
    rw [integral_add hIa hIb, integral_const_mul, integral_const_mul] at hmono
    have hdt_int_le : ∫ z, (deriv (fun r ↦ φ r z i) t) ^ 2 ∂μ ≤ (2 * Real.pi) ^ 2 * B₀ ^ 2 := by
      rw [UnitAddTorus.integral_periodicBoxMeasure_real Real.two_pi_pos.le]
      have hBi : ∀ z, (deriv (fun r ↦ φ r z i) t) ^ 2 ≤ B₀ ^ 2 := fun z ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((hB i t ht z).trans (by fin_cases i <;> simp [B₀])) 2
      have hvol : ∫ _ : UnitAddTorus (Fin 2), (B₀ ^ 2 : ℝ) = B₀ ^ 2 := by
        rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
      have hm := integral_mono (μ := (volume : Measure (UnitAddTorus (Fin 2))))
        (((hdt_cont i t).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
        (integrable_const (B₀ ^ 2)) hBi
      rw [hvol] at hm
      exact mul_le_mul_of_nonneg_left hm (by positivity)
    linarith
  have htot := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 2))) ↦ hle_i i
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at htot
  rw [← hv_inner, ← hv_norm] at htot
  have hsum_const : ∑ _ : Fin 2, B₀ ^ 2 = 2 * B₀ ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hsum_const] at htot
  have hMsq : M ^ 2 = 2 * ((2 * Real.pi) ^ 2 * B₀ ^ 2) := by
    dsimp only [M]; rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  linarith

private theorem intervalIntegral_norm_mul_le_sqrt {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (timeMeasure T)) (hg : MemLp g 2 (timeMeasure T)) :
    ∫ t in (0 : ℝ)..T, |f t * g t| ≤
      Real.sqrt (∫ t in (0 : ℝ)..T, (f t) ^ 2) * Real.sqrt (∫ t in (0 : ℝ)..T, (g t) ^ 2) := by
  let μ := timeMeasure T
  have hf_int : Integrable (fun t ↦ (f t) ^ 2) μ := hf.integrable_sq
  have hg_int : Integrable (fun t ↦ (g t) ^ 2) μ := hg.integrable_sq
  have hfg_int : Integrable (fun t ↦ |f t * g t|) μ := (hf.integrable_mul hg).abs
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_of_le hT, ← timeMeasure_def]
  let A := ∫ t, (f t) ^ 2 ∂μ
  let B := ∫ t, (g t) ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  by_cases hA0 : A = 0
  · have hf0 : (fun t ↦ (f t) ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        hf_int).1 hA0
    have h0 : ∫ t, |f t * g t| ∂μ = 0 := by
      refine integral_eq_zero_of_ae (hf0.mono fun t ht ↦ ?_)
      have hft : f t = 0 := sq_eq_zero_iff.1 ht
      simp [hft]
    rw [h0]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · by_cases hB0 : B = 0
    · have hg0 : (fun t ↦ (g t) ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          hg_int).1 hB0
      have h0 : ∫ t, |f t * g t| ∂μ = 0 := by
        refine integral_eq_zero_of_ae (hg0.mono fun t ht ↦ ?_)
        have hgt : g t = 0 := sq_eq_zero_iff.1 ht
        simp [hgt]
      rw [h0]
      exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hBp : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      let a := Real.sqrt A
      let b := Real.sqrt B
      have ha : 0 < a := Real.sqrt_pos.2 hAp
      have hb : 0 < b := Real.sqrt_pos.2 hBp
      have hpt (t : ℝ) : |f t * g t| ≤ (1 / 2 : ℝ) * (b / a) * (f t) ^ 2 +
          (1 / 2 : ℝ) * (a / b) * (g t) ^ 2 := by
        have hsq : 0 ≤ (Real.sqrt (b / a) * |f t| - Real.sqrt (a / b) * |g t|) ^ 2 := sq_nonneg _
        have hmul : Real.sqrt (b / a) * Real.sqrt (a / b) = 1 := by
          rw [← Real.sqrt_mul (by positivity), show (b / a) * (a / b) = 1 by
            field_simp [ha.ne', hb.ne'], Real.sqrt_one]
        have h1 : (Real.sqrt (b / a) * |f t|) ^ 2 = (b / a) * (f t) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]
        have h2 : (Real.sqrt (a / b) * |g t|) ^ 2 = (a / b) * (g t) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]
        rw [abs_mul]
        nlinarith [hsq, hmul, h1, h2]
      have hsum : Integrable (fun t ↦ (1 / 2 : ℝ) * (b / a) * (f t) ^ 2 +
          (1 / 2 : ℝ) * (a / b) * (g t) ^ 2) μ :=
        (hf_int.const_mul ((1 / 2 : ℝ) * (b / a))).add (hg_int.const_mul ((1 / 2 : ℝ) * (a / b)))
      have hmono := integral_mono hfg_int hsum hpt
      rw [integral_add (hf_int.const_mul _) (hg_int.const_mul _), integral_const_mul,
        integral_const_mul] at hmono
      have hrhs : (1 / 2 : ℝ) * (b / a) * A + (1 / 2 : ℝ) * (a / b) * B = a * b := by
        have hAs : A = a ^ 2 := (Real.sq_sqrt hA).symm
        have hBs : B = b ^ 2 := (Real.sq_sqrt hB).symm
        rw [hAs, hBs]; field_simp [ha.ne', hb.ne']; ring
      exact hmono.trans_eq hrhs

private theorem integral_norm_galerkinSol_sub_sq_two {ν T : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    (m : ℕ) (u₀ : H 2) (u : ℝ → V 2)
    (hu_ae : (lerayHopfSolOp2D ν T hν hT u₀ : ℝ → V 2) =ᵐ[timeMeasure T] u) :
    ∫ t in (0 : ℝ)..T,
      ‖galerkinSol 2 (by norm_num) (by norm_num) ν T hT m u₀ t - u t‖ ^ 2 =
      ‖galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT m u₀ -
        lerayHopfSolOp2D ν T hν hT u₀‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le hT,
    ← timeMeasure_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT m u₀)
      (lerayHopfSolOp2D ν T hν hT u₀),
    galerkinSolOp_coeFn_ae 2 (by norm_num) (by norm_num) ν T hT m u₀, hu_ae] with t hs h1 h2
  rw [hs, Pi.sub_apply, h1, h2, real_inner_self_eq_norm_sq]

private theorem isEnergyInequality_of_galerkin_limit_two {ν T : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    (u₀ : H 2) (u : ℝ → V 2) (uH : ℝ → H 2)
    (huH_tend : ∀ t ∈ Set.Icc 0 T,
      Tendsto (fun m ↦ (galerkinSol 2 (by norm_num) (by norm_num) ν T hT m u₀ t).toL2)
        atTop (𝓝 (uH t)))
    (hu_ae : (lerayHopfSolOp2D ν T hν hT u₀ : ℝ → V 2) =ᵐ[timeMeasure T] u)
    (hu_mem2 : MemLp u 2 (timeMeasure T))
    (hu_norm_le : ∀ t ∈ Set.Icc 0 T, ‖(u t).toL2‖ ≤ ‖uH t‖) :
    IsEnergyInequality 2 ν T u₀ u := by
  let y : Y 2 T := lerayHopfSolOp2D ν T hν hT u₀
  let um (m : ℕ) : ℝ → V 2 := galerkinSol 2 (by norm_num) (by norm_num) ν T hT m u₀
  let ym (m : ℕ) : Y 2 T := galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT m u₀
  have hym_tend : Tendsto ym atTop (𝓝 y) := tendsto_galerkinSolOp_two hν hT u₀
  rw [isEnergyInequality_def]
  intro t ht
  have hint_tend : Tendsto (fun m ↦ ∫ s in (0 : ℝ)..t, ‖um m s‖ ^ 2) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let M : ℝ := ‖y‖ + (1 / Real.sqrt (2 * ν)) * ‖u₀‖ + 1
    have hM : 0 < M := by positivity
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hym_tend) (ε / M) (by positivity)
    refine ⟨N, fun m hm ↦ ?_⟩
    have hdist_m : ‖ym m - y‖ < ε / M := by rw [← dist_eq_norm]; exact hN m hm
    have hsub_le : ∫ s in (0 : ℝ)..t, ‖um m s - u s‖ ^ 2 ≤ ‖ym m - y‖ ^ 2 := by
      have hIoc : Set.Ioc 0 t ⊆ Set.Ioc 0 T := Set.Ioc_subset_Ioc_right ht.2
      have hfull : ∫ s in (0 : ℝ)..T, ‖um m s - u s‖ ^ 2 = ‖ym m - y‖ ^ 2 :=
        integral_norm_galerkinSol_sub_sq_two hν hT m u₀ u hu_ae
      rw [← hfull, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le hT]
      have hintT : IntegrableOn (fun s ↦ ‖um m s - u s‖ ^ 2) (Set.Ioc 0 T) volume := by
        rw [IntegrableOn, ← timeMeasure_def]
        exact ((memLp_galerkinSol_two 2 (by norm_num) (by norm_num) ν T hT m u₀).sub
          hu_mem2).norm.integrable_sq
      exact setIntegral_mono_set hintT (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall hIoc)
    have hint_um : IntegrableOn (fun s ↦ ‖um m s‖ ^ 2) (Set.Ioc 0 t) volume := by
      have hT' : IntegrableOn (fun s ↦ ‖um m s‖ ^ 2) (Set.Ioc 0 T) volume := by
        rw [IntegrableOn, ← timeMeasure_def]
        exact (memLp_galerkinSol_two 2 (by norm_num) (by norm_num) ν T hT m u₀).norm.integrable_sq
      exact hT'.mono_set (Set.Ioc_subset_Ioc_right ht.2)
    have hint_u : IntegrableOn (fun s ↦ ‖u s‖ ^ 2) (Set.Ioc 0 t) volume := by
      have hT' : IntegrableOn (fun s ↦ ‖u s‖ ^ 2) (Set.Ioc 0 T) volume := by
        rw [IntegrableOn, ← timeMeasure_def]; exact hu_mem2.norm.integrable_sq
      exact hT'.mono_set (Set.Ioc_subset_Ioc_right ht.2)
    rw [Real.dist_eq, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      ← integral_sub hint_um hint_u]
    have hdiff_pt (s : ℝ) : |‖um m s‖ ^ 2 - ‖u s‖ ^ 2| ≤
        |‖um m s - u s‖ * (‖um m s‖ + ‖u s‖)| := by
      have h1 : |‖um m s‖ - ‖u s‖| ≤ ‖um m s - u s‖ := abs_norm_sub_norm_le _ _
      have h2 : |‖um m s‖ ^ 2 - ‖u s‖ ^ 2| = |‖um m s‖ - ‖u s‖| * (‖um m s‖ + ‖u s‖) := by
        rw [show ‖um m s‖ ^ 2 - ‖u s‖ ^ 2 = (‖um m s‖ - ‖u s‖) * (‖um m s‖ + ‖u s‖) by ring,
          abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      rw [h2]
      exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (le_abs_self _)
    have hmem_d : MemLp (fun s ↦ ‖um m s - u s‖) 2 (timeMeasure t) := by
      have hT' : MemLp (fun s ↦ ‖um m s - u s‖) 2 (timeMeasure T) :=
        ((memLp_galerkinSol_two 2 (by norm_num) (by norm_num) ν T hT m u₀).sub hu_mem2).norm
      rw [timeMeasure_def] at hT' ⊢
      exact hT'.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl)
    have hmem_s : MemLp (fun s ↦ ‖um m s‖ + ‖u s‖) 2 (timeMeasure t) := by
      have hT' : MemLp (fun s ↦ ‖um m s‖ + ‖u s‖) 2 (timeMeasure T) :=
        (memLp_galerkinSol_two 2 (by norm_num) (by norm_num) ν T hT m u₀).norm.add hu_mem2.norm
      rw [timeMeasure_def] at hT' ⊢
      exact hT'.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl)
    have hcs := intervalIntegral_norm_mul_le_sqrt ht.1 hmem_d hmem_s
    rw [intervalIntegral.integral_of_le ht.1] at hcs
    have hsum_sq : ∫ s in (0 : ℝ)..t, (‖um m s‖ + ‖u s‖) ^ 2 ≤ M ^ 2 := by
      have h1 : ∫ s in (0 : ℝ)..t, (‖um m s‖ + ‖u s‖) ^ 2 ≤
          ∫ s in (0 : ℝ)..T, (‖um m s‖ + ‖u s‖) ^ 2 := by
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le hT]
        have hT' : IntegrableOn (fun s ↦ (‖um m s‖ + ‖u s‖) ^ 2) (Set.Ioc 0 T) volume := by
          rw [IntegrableOn, ← timeMeasure_def]
          have hmem_sum : MemLp (fun s ↦ ‖um m s‖ + ‖u s‖) 2 (timeMeasure T) :=
            (memLp_galerkinSol_two 2 (by norm_num) (by norm_num) ν T hT m u₀).norm.add
              hu_mem2.norm
          exact hmem_sum.integrable_sq
        exact setIntegral_mono_set hT' (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Filter.Eventually.of_forall (Set.Ioc_subset_Ioc_right ht.2))
      have h2 : Real.sqrt (∫ s in (0 : ℝ)..T, (‖um m s‖ + ‖u s‖) ^ 2) ≤ ‖ym m‖ + ‖y‖ := by
        have hL2 : ‖ym m‖ + ‖y‖ ≥ 0 := by positivity
        refine Real.sqrt_le_iff.2 ⟨hL2, ?_⟩
        have hnorm_ym : ∫ s in (0 : ℝ)..T, ‖um m s‖ ^ 2 = ‖ym m‖ ^ 2 :=
          (norm_sq_galerkinSolOp_eq 2 (by norm_num) (by norm_num) ν T hT m u₀).symm
        have hnorm_y : ∫ s in (0 : ℝ)..T, ‖u s‖ ^ 2 = ‖y‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le hT,
            ← timeMeasure_def]
          exact integral_congr_ae (hu_ae.mono fun s hs ↦ by
            dsimp only; rw [← hs, real_inner_self_eq_norm_sq])
        have hcs2 := intervalIntegral_norm_mul_le_sqrt hT
          (memLp_galerkinSol_two 2 (by norm_num) (by norm_num) ν T hT m u₀).norm hu_mem2.norm
        have hcs2' : ∫ s in (0 : ℝ)..T, ‖um m s‖ * ‖u s‖ ≤ ‖ym m‖ * ‖y‖ := by
          have heq : (fun s ↦ |‖um m s‖ * ‖u s‖|) = fun s ↦ ‖um m s‖ * ‖u s‖ := by
            ext s; exact abs_of_nonneg (by positivity)
          rw [heq, hnorm_ym, hnorm_y, Real.sqrt_sq (norm_nonneg _),
            Real.sqrt_sq (norm_nonneg _)] at hcs2
          exact hcs2
        have hint1 : IntervalIntegrable (fun s ↦ ‖um m s‖ ^ 2) volume 0 T := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT, IntegrableOn, ← timeMeasure_def]
          exact (memLp_galerkinSol_two 2 (by norm_num)
            (by norm_num) ν T hT m u₀).norm.integrable_sq
        have hint2 : IntervalIntegrable (fun s ↦ ‖u s‖ ^ 2) volume 0 T := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT, IntegrableOn, ← timeMeasure_def]
          exact hu_mem2.norm.integrable_sq
        have hint12 : IntervalIntegrable (fun s ↦ ‖um m s‖ * ‖u s‖) volume 0 T := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT, IntegrableOn, ← timeMeasure_def]
          exact (memLp_galerkinSol_two 2 (by norm_num)
            (by norm_num) ν T hT m u₀).norm.integrable_mul hu_mem2.norm
        have hexp : (fun s ↦ (‖um m s‖ + ‖u s‖) ^ 2) =
            fun s ↦ ‖um m s‖ ^ 2 + 2 * (‖um m s‖ * ‖u s‖) + ‖u s‖ ^ 2 := by ext s; ring
        rw [hexp, intervalIntegral.integral_add (hint1.add (hint12.const_mul 2)) hint2,
          intervalIntegral.integral_add hint1 (hint12.const_mul 2),
          intervalIntegral.integral_const_mul, hnorm_ym, hnorm_y]
        nlinarith
      have hM_le : ‖ym m‖ + ‖y‖ ≤ M := by
        have := norm_galerkinSolOp_le 2 (by norm_num) (by norm_num) hν hT m u₀
        dsimp only [M, ym]; linarith
      calc ∫ s in (0 : ℝ)..t, (‖um m s‖ + ‖u s‖) ^ 2
          ≤ ∫ s in (0 : ℝ)..T, (‖um m s‖ + ‖u s‖) ^ 2 := h1
        _ = (Real.sqrt (∫ s in (0 : ℝ)..T, (‖um m s‖ + ‖u s‖) ^ 2)) ^ 2 :=
            (Real.sq_sqrt (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)).symm
        _ ≤ (‖ym m‖ + ‖y‖) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
        _ ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) hM_le 2
    calc |∫ s in Set.Ioc 0 t, (‖um m s‖ ^ 2 - ‖u s‖ ^ 2)|
        ≤ ∫ s in Set.Ioc 0 t, |‖um m s‖ ^ 2 - ‖u s‖ ^ 2| := abs_integral_le_integral_abs
      _ ≤ ∫ s in Set.Ioc 0 t, |‖um m s - u s‖ * (‖um m s‖ + ‖u s‖)| :=
          integral_mono (hint_um.sub hint_u).abs
            (by
              rw [← timeMeasure_def]
              exact (hmem_d.integrable_mul hmem_s).abs)
            hdiff_pt
      _ ≤ Real.sqrt (∫ s in (0 : ℝ)..t, ‖um m s - u s‖ ^ 2) *
            Real.sqrt (∫ s in (0 : ℝ)..t, (‖um m s‖ + ‖u s‖) ^ 2) := hcs
      _ ≤ ‖ym m - y‖ * M := by
          refine mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (norm_nonneg _)
          · exact (Real.sqrt_le_sqrt hsub_le).trans_eq (Real.sqrt_sq (norm_nonneg _))
          · exact (Real.sqrt_le_sqrt hsum_sq).trans_eq (Real.sqrt_sq hM.le)
      _ < (ε / M) * M := mul_lt_mul_of_pos_right hdist_m hM
      _ = ε := div_mul_cancel₀ ε hM.ne'
  have hlim : (1 / 2 : ℝ) * ‖uH t‖ ^ 2 + ν * ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖u₀‖ ^ 2 := by
    have htend_E : Tendsto
        (fun m ↦ (1 / 2 : ℝ) * ‖(um m t).toL2‖ ^ 2 + ν * ∫ s in (0 : ℝ)..t, ‖um m s‖ ^ 2)
        atTop (𝓝 ((1 / 2 : ℝ) * ‖uH t‖ ^ 2 + ν * ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2)) :=
      (((huH_tend t ht).norm.pow 2).const_mul (1 / 2 : ℝ)).add (hint_tend.const_mul ν)
    exact le_of_tendsto htend_E (Filter.Eventually.of_forall fun m ↦
      (isEnergyInequality_def _ _ _ _ _).1
        (isEnergyInequality_galerkinSol 2 (by norm_num) (by norm_num) hν.le hT m u₀) t ht)
  have hsq_le : ‖(u t).toL2‖ ^ 2 ≤ ‖uH t‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hu_norm_le t ht) 2
  linarith

private theorem tendsto_dt_inner_galerkin_two {ν T : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    (u₀ : H 2) (u : ℝ → V 2)
    (hu_ae : (lerayHopfSolOp2D ν T hν hT u₀ : ℝ → V 2) =ᵐ[timeMeasure T] u)
    (hu_mem2 : MemLp u 2 (timeMeasure T))
    {φ : ℝ → UnitAddTorus (Fin 2) → Fin 2 → ℝ} (hφ : IsSmoothDivFreeTestField 2 T φ) :
    Tendsto (fun m ↦ ∫ t in (0 : ℝ)..T,
        ⟪(galerkinSol 2 (by norm_num) (by norm_num) ν T hT m u₀ t).toL2,
          (hφ.fluctDtSliceV t).toL2⟫_ℝ) atTop
      (𝓝 (∫ t in (0 : ℝ)..T, ⟪(u t).toL2, (hφ.fluctDtSliceV t).toL2⟫_ℝ)) := by
  let y : Y 2 T := lerayHopfSolOp2D ν T hν hT u₀
  let um (m : ℕ) : ℝ → V 2 := galerkinSol 2 (by norm_num) (by norm_num) ν T hT m u₀
  let ym (m : ℕ) : Y 2 T := galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT m u₀
  have hym_tend : Tendsto ym atTop (𝓝 y) := tendsto_galerkinSolOp_two hν hT u₀
  obtain ⟨Mdt, hMdt_nn, hMdt⟩ := exists_bound_fluctDtSliceV_two hφ
  have hnorm_diff_eq (m : ℕ) : ∫ t in (0 : ℝ)..T, ‖um m t - u t‖ ^ 2 = ‖ym m - y‖ ^ 2 :=
    integral_norm_galerkinSol_sub_sq_two hν hT m u₀ u hu_ae
  rw [Metric.tendsto_atTop]
  intro ε hε
  let K := Mdt * Real.sqrt T + 1
  have hK : 0 < K := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hym_tend) (ε / K) (by positivity)
  refine ⟨N, fun m hm ↦ ?_⟩
  have hdt_meas : AEStronglyMeasurable (fun t ↦ (hφ.fluctDtSliceV t).toL2) (timeMeasure T) := by
    have hcont_inner (k : ℕ) : Continuous (fun t ↦ ⟪(hφ.fluctDtSliceV t).toL2,
        UnitAddTorus.stokesEigenbasis 2 (by norm_num) (2 * Real.pi) k⟫_ℝ) := by
      have h1 : Continuous (fun t ↦ ⟪(UnitAddTorus.stokesEigenbasisH1 2 (by norm_num)
          (2 * Real.pi) k).toL2, (hφ.fluctDtSliceV t).toL2⟫_ℝ) := by
        have hφ_cd := ((isSmoothDivFreeTestField_def 2 T φ).1 hφ).1
        simp_rw [hφ.inner_fluctDtSliceV_eq]
        refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
        have hcomp : Continuous (fun t ↦ ∫ z,
            ((UnitAddTorus.stokesEigenbasisH1 2 (by norm_num) (2 * Real.pi) k).toL2.comp i :
              UnitAddTorus (Fin 2) → ℝ) z *
            deriv (fun r ↦ φ r z i) t
            ∂(UnitAddTorus.periodicBoxMeasure 2 (2 * Real.pi))) := by
          rw [continuous_iff_continuousAt]
          intro t
          let μ := UnitAddTorus.periodicBoxMeasure 2 (2 * Real.pi)
          let g : UnitAddTorus (Fin 2) → ℝ :=
            ((UnitAddTorus.stokesEigenbasisH1 2 (by norm_num) (2 * Real.pi) k).toL2.comp i :
              UnitAddTorus (Fin 2) → ℝ)
          have hg_int : Integrable g μ := (Lp.memLp _).integrable one_le_two
          let K' : Set (ℝ × (Fin 2 → ℝ)) :=
            Set.Icc (t - 1) (t +
              1) ×ˢ Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) (2 * Real.pi))
          have hK' : IsCompact K' :=
            isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
          let G : ℝ × (Fin 2 → ℝ) → ℝ := fun p ↦
            fderiv ℝ (fun q : ℝ × (Fin 2 → ℝ) ↦
              φ q.1 (UnitAddTorus.toScaledTorus 2 (2 * Real.pi) q.2) i) p (1, 0)
          have hGc : Continuous G :=
            (((hφ_cd i).fderiv_right (m :=
              (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).continuous
          obtain ⟨C', hC'⟩ := hK'.exists_bound_of_continuousOn hGc.continuousOn
          have hdt_eq (r : ℝ) (x : Fin 2 → ℝ) :
              deriv (fun s ↦ φ s (UnitAddTorus.toScaledTorus 2 (2 * Real.pi) x) i) r =
                G (r, x) := by
            have hf := ((hφ_cd i).differentiable (by simp) (r, x)).hasFDerivAt
            exact (hf.comp_hasDerivAt r
              (HasDerivAt.prodMk (hasDerivAt_id r) (hasDerivAt_const r x))).deriv
          refine continuousAt_of_dominated (bound := fun z ↦ max C' 0 * ‖g z‖) ?_ ?_
            (hg_int.norm.const_mul (max C' 0)) ?_
          · refine Filter.Eventually.of_forall fun r ↦ hg_int.aestronglyMeasurable.mul ?_
            have hc : Continuous (fun z ↦ deriv (fun s ↦ φ s z i) r) := by
              refine TauCeti.UnitAddTorus.continuous_of_contDiff_torusLift ?_
              refine ContDiff.of_le (n := (⊤ : ℕ∞)) ?_ (by simp)
              rw [← UnitAddTorus.isSmoothPeriodicTorus_iff_contDiff_torusLift
                  Real.two_pi_pos.ne',
                UnitAddTorus.isSmoothPeriodicTorus_iff]
              rw [show (fun x ↦ deriv (fun s ↦
                  φ s (UnitAddTorus.toScaledTorus 2 (2 * Real.pi) x) i) r) = fun x ↦ G (r, x)
                from funext (hdt_eq r)]
              exact (((hφ_cd i).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
                contDiff_const).comp (contDiff_const.prodMk contDiff_id)
            exact hc.aestronglyMeasurable
          · filter_upwards [Metric.ball_mem_nhds t one_pos] with r hr
            refine Filter.Eventually.of_forall fun z ↦ ?_
            obtain ⟨x, hx, rfl⟩ := exists_mem_Icc_toScaledTorus2 z
            rw [hdt_eq r x, norm_mul, mul_comm]
            rw [Metric.mem_ball, Real.dist_eq] at hr
            have hrIcc : r ∈ Set.Icc (t - 1) (t + 1) := by
              have := abs_lt.1 hr; exact ⟨by linarith, by linarith⟩
            exact mul_le_mul_of_nonneg_right ((hC' (r, x) ⟨hrIcc, fun j _ ↦ hx j⟩).trans
              (le_max_left C' 0)) (norm_nonneg _)
          · refine Filter.Eventually.of_forall fun z ↦ continuousAt_const.mul ?_
            obtain ⟨x, _, rfl⟩ := exists_mem_Icc_toScaledTorus2 z
            have hfun : (deriv fun r ↦ φ r (UnitAddTorus.toScaledTorus 2 (2 * Real.pi) x) i) =
                fun r ↦ G (r, x) := funext fun r ↦ hdt_eq r x
            rw [hfun]
            exact (hGc.comp (continuous_id.prodMk continuous_const)).continuousAt
        exact hcomp
      convert h1 using 1; ext t
      rw [UnitAddTorus.stokesEigenbasisH1_toL2, real_inner_comm]
    have hproj_meas (N : ℕ) : AEStronglyMeasurable
        (fun t ↦ UnitAddTorus.galerkinProj 2 (by norm_num) (2 * Real.pi) N
          (hφ.fluctDtSliceV t).toL2) (timeMeasure T) := by
      have hfun : (fun t ↦ UnitAddTorus.galerkinProj 2 (by norm_num) (2 * Real.pi) N
          (hφ.fluctDtSliceV t).toL2) = fun t ↦ ∑ k ∈ Finset.range N,
          ⟪(hφ.fluctDtSliceV t).toL2,
            UnitAddTorus.stokesEigenbasis 2 (by norm_num) (2 * Real.pi) k⟫_ℝ •
            UnitAddTorus.stokesEigenbasis 2 (by norm_num) (2 * Real.pi) k := by
        funext t; rw [UnitAddTorus.galerkinProj_apply]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm]
      rw [hfun]
      exact (continuous_finsetSum (Finset.range N) fun k _ ↦
        (hcont_inner k).smul continuous_const).aestronglyMeasurable
    exact aestronglyMeasurable_of_tendsto_ae atTop hproj_meas
      (Filter.Eventually.of_forall fun t ↦
        UnitAddTorus.tendsto_galerkinProj 2 (by norm_num) (2 * Real.pi)
          (hφ.fluctDtSliceV t).toL2)
  have hdt_mem2 : MemLp (fun t ↦ (hφ.fluctDtSliceV t).toL2) 2 (timeMeasure T) := by
    refine MemLp.of_bound hdt_meas Mdt ?_
    rw [timeMeasure_def]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hMdt t (Set.Ioc_subset_Icc_self ht)
  have hint_um : IntegrableOn (fun t ↦ ⟪(um m t).toL2, (hφ.fluctDtSliceV t).toL2⟫_ℝ)
      (Set.Ioc 0 T) volume := by
    rw [IntegrableOn, ← timeMeasure_def]
    exact ((memLp_galerkinSol_two 2 (by norm_num) (by norm_num) ν T hT m u₀).norm.mono'
      (UnitAddTorus.PeriodicSolenoidalH1.toL2.continuous.comp_aestronglyMeasurable
        (memLp_galerkinSol_two 2 (by norm_num) (by norm_num) ν T hT m u₀).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ ↦ norm_toL2_le_two _)).integrable_inner hdt_mem2
  have hint_u : IntegrableOn (fun t ↦ ⟪(u t).toL2, (hφ.fluctDtSliceV t).toL2⟫_ℝ)
      (Set.Ioc 0 T) volume := by
    rw [IntegrableOn, ← timeMeasure_def]
    exact (hu_mem2.norm.mono'
      (UnitAddTorus.PeriodicSolenoidalH1.toL2.continuous.comp_aestronglyMeasurable
        hu_mem2.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ ↦ norm_toL2_le_two _)).integrable_inner hdt_mem2
  rw [Real.dist_eq, intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
    ← integral_sub hint_um hint_u]
  have hsub_pt : ∀ᵐ t ∂(Measure.restrict volume (Set.Ioc 0 T)),
      |⟪(um m t).toL2, (hφ.fluctDtSliceV t).toL2⟫_ℝ -
        ⟪(u t).toL2, (hφ.fluctDtSliceV t).toL2⟫_ℝ| ≤ |‖um m t - u t‖ * Mdt| := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [← inner_sub_left, ← map_sub]
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact (mul_le_mul (norm_toL2_le_two _) (hMdt t (Set.Ioc_subset_Icc_self ht))
      (norm_nonneg _) (norm_nonneg _)).trans (le_abs_self _)
  have hmem_diff : MemLp (fun t ↦ ‖um m t - u t‖) 2 (timeMeasure T) :=
    ((memLp_galerkinSol_two 2 (by norm_num) (by norm_num) ν T hT m u₀).sub hu_mem2).norm
  have hcs := intervalIntegral_norm_mul_le_sqrt hT hmem_diff (memLp_const Mdt)
  rw [intervalIntegral.integral_of_le hT, hnorm_diff_eq m,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_mul hT, Real.sqrt_sq hMdt_nn] at hcs
  have hdist_m : ‖ym m - y‖ < ε / K := by rw [← dist_eq_norm]; exact hN m hm
  calc |∫ t in Set.Ioc 0 T, (⟪(um m t).toL2, (hφ.fluctDtSliceV t).toL2⟫_ℝ -
        ⟪(u t).toL2, (hφ.fluctDtSliceV t).toL2⟫_ℝ)|
      ≤ ∫ t in Set.Ioc 0 T, |⟪(um m t).toL2, (hφ.fluctDtSliceV t).toL2⟫_ℝ -
          ⟪(u t).toL2, (hφ.fluctDtSliceV t).toL2⟫_ℝ| := abs_integral_le_integral_abs
    _ ≤ ∫ t in Set.Ioc 0 T, |‖um m t - u t‖ * Mdt| :=
        integral_mono_ae (hint_um.sub hint_u).abs
          (by
            rw [← timeMeasure_def]
            exact (hmem_diff.integrable_mul (memLp_const (p := 2) Mdt)).abs)
          hsub_pt
    _ ≤ ‖ym m - y‖ * (Real.sqrt T * Mdt) := hcs
    _ ≤ ‖ym m - y‖ * K :=
      mul_le_mul_of_nonneg_left (by dsimp only [K]; linarith) (norm_nonneg _)
    _ < (ε / K) * K := mul_lt_mul_of_pos_right hdist_m hK
    _ = ε := div_mul_cancel₀ ε hK.ne'

private theorem tendsto_convective_galerkin_two {ν T : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    (u₀ : H 2) (u : ℝ → V 2)
    (hu_ae : (lerayHopfSolOp2D ν T hν hT u₀ : ℝ → V 2) =ᵐ[timeMeasure T] u)
    (hu_mem2 : MemLp u 2 (timeMeasure T))
    {φ : ℝ → UnitAddTorus (Fin 2) → Fin 2 → ℝ} (hφ : IsSmoothDivFreeTestField 2 T φ) :
    Tendsto (fun m ↦ ∫ t in (0 : ℝ)..T,
        UnitAddTorus.stokesConvective
          (galerkinSol 2 (by norm_num) (by norm_num) ν T hT m u₀ t)
          (galerkinSol 2 (by norm_num) (by norm_num) ν T hT m u₀ t)
          (UnitAddTorus.galerkinProjH1 2 (by norm_num) (2 * Real.pi) m (hφ.fluctSliceV t)))
      atTop (𝓝 (∫ t in (0 : ℝ)..T,
        UnitAddTorus.stokesConvective (u t) (u t) (hφ.fluctSliceV t))) := by
  let y : Y 2 T := lerayHopfSolOp2D ν T hν hT u₀
  let um (m : ℕ) : ℝ → V 2 := galerkinSol 2 (by norm_num) (by norm_num) ν T hT m u₀
  let ym (m : ℕ) : Y 2 T := galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT m u₀
  have hym_tend : Tendsto ym atTop (𝓝 y) := tendsto_galerkinSolOp_two hν hT u₀
  have hcont_φ := continuousOn_fluctSliceV_two hφ
  obtain ⟨MV, hMV⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_φ
  let MV' := max MV 0
  have hMV'_nn : 0 ≤ MV' := le_max_right _ _
  have hMV' (t : ℝ) (ht : t ∈ Set.Icc 0 T) : ‖hφ.fluctSliceV t‖ ≤ MV' :=
    (hMV t ht).trans (le_max_left _ _)
  obtain ⟨Cb, hCb, hnormb⟩ :=
    UnitAddTorus.exists_stokesConvective_norm_bound (d := 2) (by norm_num) (2 * Real.pi)
  have hφ_meas : AEStronglyMeasurable hφ.fluctSliceV (timeMeasure T) := by
    rw [timeMeasure_def]
    exact (hcont_φ.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hnorm_diff_eq (m : ℕ) : ∫ t in (0 : ℝ)..T, ‖um m t - u t‖ ^ 2 = ‖ym m - y‖ ^ 2 :=
    integral_norm_galerkinSol_sub_sq_two hν hT m u₀ u hu_ae
  have hnorm_u_eq : ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le hT,
      ← timeMeasure_def]
    exact integral_congr_ae (hu_ae.mono fun t ht ↦ by
      dsimp only; rw [← ht, real_inner_self_eq_norm_sq])
  let P (m : ℕ) (v : V 2) : V 2 := UnitAddTorus.galerkinProjH1 2 (by norm_num) (2 * Real.pi) m v
  have htail_tend : Tendsto (fun m ↦ ∫ t in (0 : ℝ)..T,
        UnitAddTorus.stokesConvective (u t) (u t) (P m (hφ.fluctSliceV t) - hφ.fluctSliceV t))
      atTop (𝓝 0) := by
    simp_rw [intervalIntegral.integral_of_le hT, ← timeMeasure_def]
    have h0 : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂(timeMeasure T) := by simp
    rw [h0]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun t ↦ 2 * Cb * MV' * ‖u t‖ ^ 2) ?_ ?_ ?_ ?_
    · intro m
      exact continuous_stokesConvective_triple.comp_aestronglyMeasurable
        (hu_mem2.aestronglyMeasurable.prodMk (hu_mem2.aestronglyMeasurable.prodMk
          (((UnitAddTorus.galerkinProjH1 2 (by norm_num) (2 * Real.pi) m
            ).continuous.comp_aestronglyMeasurable hφ_meas).sub hφ_meas)))
    · exact hu_mem2.norm.integrable_sq.const_mul (2 * Cb * MV')
    · intro m
      rw [timeMeasure_def]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs]
      have hP : ‖P m (hφ.fluctSliceV t) - hφ.fluctSliceV t‖ ≤ 2 * MV' := by
        have h1 := norm_sub_le (P m (hφ.fluctSliceV t)) (hφ.fluctSliceV t)
        have h2 := UnitAddTorus.norm_galerkinProjH1_le 2 (by norm_num) (2 * Real.pi) m
          (hφ.fluctSliceV t)
        have h3 := hMV' t (Set.Ioc_subset_Icc_self ht)
        linarith
      calc |UnitAddTorus.stokesConvective (u t) (u t)
            (P m (hφ.fluctSliceV t) - hφ.fluctSliceV t)|
          ≤ Cb * ‖u t‖ * ‖u t‖ * ‖P m (hφ.fluctSliceV t) - hφ.fluctSliceV t‖ :=
            hnormb _ _ _
        _ ≤ Cb * ‖u t‖ * ‖u t‖ * (2 * MV') :=
            mul_le_mul_of_nonneg_left hP (by positivity)
        _ = 2 * Cb * MV' * ‖u t‖ ^ 2 := by ring
    · refine Filter.Eventually.of_forall fun t ↦ ?_
      have htP : Tendsto (fun m ↦ P m (hφ.fluctSliceV t) - hφ.fluctSliceV t) atTop (𝓝 0) := by
        have hsub := (UnitAddTorus.tendsto_galerkinProjH1 2 (by norm_num) (2 * Real.pi)
          (hφ.fluctSliceV t)).sub (tendsto_const_nhds (x := hφ.fluctSliceV t))
        rw [sub_self] at hsub
        exact hsub
      have hzero := (continuous_stokesConvective_triple.tendsto (u t, u t, 0)).comp
        (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds htP))
      rw [UnitAddTorus.stokesConvective_zero_right] at hzero
      exact hzero
  rw [Metric.tendsto_atTop]
  intro ε hε
  let K := Cb * MV' * ((1 / Real.sqrt (2 * ν)) * ‖u₀‖ + ‖y‖) + 1
  have hK : 0 < K := by positivity
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.1 hym_tend) (ε / (2 * K)) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.1 htail_tend) (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun m hm ↦ ?_⟩
  have hint_b (a b : ℝ → V 2) (ha : MemLp a 2 (timeMeasure T)) (hb : MemLp b 2 (timeMeasure T))
      (c : ℝ → V 2) (hc_m : AEStronglyMeasurable c (timeMeasure T))
      (hc_b : ∀ᵐ t ∂(timeMeasure T), ‖c t‖ ≤ 2 * MV') :
      Integrable (fun t ↦ UnitAddTorus.stokesConvective (a t) (b t) (c t)) (timeMeasure T) := by
    refine Integrable.mono' ((ha.norm.integrable_mul hb.norm).const_mul (Cb * (2 * MV')))
      (continuous_stokesConvective_triple.comp_aestronglyMeasurable
        (ha.aestronglyMeasurable.prodMk (hb.aestronglyMeasurable.prodMk hc_m))) ?_
    filter_upwards [hc_b] with t ht
    rw [Real.norm_eq_abs]
    calc |UnitAddTorus.stokesConvective (a t) (b t) (c t)|
        ≤ Cb * ‖a t‖ * ‖b t‖ * ‖c t‖ := hnormb _ _ _
      _ ≤ Cb * ‖a t‖ * ‖b t‖ * (2 * MV') := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = Cb * (2 * MV') * (‖a t‖ * ‖b t‖) := by ring
  have hPm_meas : AEStronglyMeasurable (fun t ↦ P m (hφ.fluctSliceV t)) (timeMeasure T) :=
    (UnitAddTorus.galerkinProjH1 2 (by norm_num) (2 * Real.pi) m
      ).continuous.comp_aestronglyMeasurable hφ_meas
  have hPm_bdd : ∀ᵐ t ∂(timeMeasure T), ‖P m (hφ.fluctSliceV t)‖ ≤ 2 * MV' := by
    rw [timeMeasure_def]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have := (UnitAddTorus.norm_galerkinProjH1_le 2 (by norm_num) (2 * Real.pi) m
      (hφ.fluctSliceV t)).trans (hMV' t (Set.Ioc_subset_Icc_self ht))
    linarith
  have hφ_bdd : ∀ᵐ t ∂(timeMeasure T), ‖hφ.fluctSliceV t‖ ≤ 2 * MV' := by
    rw [timeMeasure_def]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    linarith [hMV' t (Set.Ioc_subset_Icc_self ht)]
  have hdiff_bdd : ∀ᵐ t ∂(timeMeasure T), ‖P m (hφ.fluctSliceV t) - hφ.fluctSliceV t‖ ≤
    2 * MV' := by
    rw [timeMeasure_def]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h1 := norm_sub_le (P m (hφ.fluctSliceV t)) (hφ.fluctSliceV t)
    have h2 := UnitAddTorus.norm_galerkinProjH1_le 2 (by norm_num) (2 * Real.pi) m
      (hφ.fluctSliceV t)
    linarith [hMV' t (Set.Ioc_subset_Icc_self ht)]
  have hmem_um := memLp_galerkinSol_two 2 (by norm_num) (by norm_num) ν T hT m u₀
  have hmem_diff : MemLp (fun t ↦ ‖um m t - u t‖) 2 (timeMeasure T) :=
    (hmem_um.sub hu_mem2).norm
  have hI1 := hint_b (um m) (um m) hmem_um hmem_um _ hPm_meas hPm_bdd
  have hI2 := hint_b u u hu_mem2 hu_mem2 _ hφ_meas hφ_bdd
  have hId1 := hint_b (fun t ↦ um m t - u t) (um m) (hmem_um.sub hu_mem2) hmem_um _
    hPm_meas hPm_bdd
  have hId2 := hint_b u (fun t ↦ um m t - u t) hu_mem2 (hmem_um.sub hu_mem2) _ hPm_meas hPm_bdd
  have hId3 : Integrable (fun t ↦ UnitAddTorus.stokesConvective (u t) (u t)
      (P m (hφ.fluctSliceV t) - hφ.fluctSliceV t)) (timeMeasure T) :=
    hint_b u u hu_mem2 hu_mem2 (fun t ↦ P m (hφ.fluctSliceV t) - hφ.fluctSliceV t)
      (hPm_meas.sub hφ_meas) hdiff_bdd
  have hId12 : Integrable (fun t ↦
      UnitAddTorus.stokesConvective (um m t - u t) (um m t) (P m (hφ.fluctSliceV t)) +
        UnitAddTorus.stokesConvective (u t) (um m t - u t) (P m (hφ.fluctSliceV t)))
      (timeMeasure T) := hId1.add hId2
  rw [Real.dist_eq, intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
    ← timeMeasure_def, ← integral_sub hI1 hI2]
  have hsplit : (fun t ↦
        UnitAddTorus.stokesConvective (um m t) (um m t) (P m (hφ.fluctSliceV t)) -
        UnitAddTorus.stokesConvective (u t) (u t) (hφ.fluctSliceV t)) =
      fun t ↦ (UnitAddTorus.stokesConvective (um m t - u t) (um m t) (P m (hφ.fluctSliceV t)) +
        UnitAddTorus.stokesConvective (u t) (um m t - u t) (P m (hφ.fluctSliceV t))) +
        UnitAddTorus.stokesConvective (u t) (u t) (P m (hφ.fluctSliceV t) -
          hφ.fluctSliceV t) := by
    ext t
    rw [UnitAddTorus.stokesConvective_sub_left (by norm_num),
      UnitAddTorus.stokesConvective_sub_mid (by norm_num),
      UnitAddTorus.stokesConvective_sub_right (by norm_num)]
    ring
  rw [hsplit, integral_add hId12 hId3, integral_add hId1 hId2]
  have hterm1 : |∫ t, UnitAddTorus.stokesConvective (um m t - u t) (um m t)
      (P m (hφ.fluctSliceV t)) ∂(timeMeasure T)| ≤ Cb * MV' * ‖ym m - y‖ * ‖ym m‖ := by
    have hpt : ∀ᵐ t ∂(timeMeasure T),
        |UnitAddTorus.stokesConvective (um m t - u t) (um m t) (P m (hφ.fluctSliceV t))| ≤
          Cb * MV' * |‖um m t - u t‖ * ‖um m t‖| := by
      rw [timeMeasure_def]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hP := (UnitAddTorus.norm_galerkinProjH1_le 2 (by norm_num) (2 * Real.pi) m
        (hφ.fluctSliceV t)).trans (hMV' t (Set.Ioc_subset_Icc_self ht))
      calc |UnitAddTorus.stokesConvective (um m t - u t) (um m t) (P m (hφ.fluctSliceV t))|
          ≤ Cb * ‖um m t - u t‖ * ‖um m t‖ * ‖P m (hφ.fluctSliceV t)‖ := hnormb _ _ _
        _ ≤ Cb * ‖um m t - u t‖ * ‖um m t‖ * MV' := mul_le_mul_of_nonneg_left hP (by positivity)
        _ = Cb * MV' * (‖um m t - u t‖ * ‖um m t‖) := by ring
        _ ≤ Cb * MV' * |‖um m t - u t‖ * ‖um m t‖| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    have hcs := intervalIntegral_norm_mul_le_sqrt hT hmem_diff hmem_um.norm
    rw [intervalIntegral.integral_of_le hT, ← timeMeasure_def, hnorm_diff_eq m,
      ← norm_sq_galerkinSolOp_eq 2 (by norm_num) (by norm_num) ν T hT m u₀,
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hcs
    calc |∫ t, UnitAddTorus.stokesConvective (um m t - u t) (um m t)
          (P m (hφ.fluctSliceV t)) ∂(timeMeasure T)|
        ≤ ∫ t, |UnitAddTorus.stokesConvective (um m t - u t) (um m t)
            (P m (hφ.fluctSliceV t))| ∂(timeMeasure T) := abs_integral_le_integral_abs
      _ ≤ ∫ t, Cb * MV' * |‖um m t - u t‖ * ‖um m t‖| ∂(timeMeasure T) :=
          integral_mono_ae hId1.abs
            ((hmem_diff.integrable_mul hmem_um.norm).abs.const_mul _) hpt
      _ = Cb * MV' * ∫ t, |‖um m t - u t‖ * ‖um m t‖| ∂(timeMeasure T) :=
          integral_const_mul _ _
      _ ≤ Cb * MV' * (‖ym m - y‖ * ‖ym m‖) := mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = Cb * MV' * ‖ym m - y‖ * ‖ym m‖ := by ring
  have hterm2 : |∫ t, UnitAddTorus.stokesConvective (u t) (um m t - u t)
      (P m (hφ.fluctSliceV t)) ∂(timeMeasure T)| ≤ Cb * MV' * ‖ym m - y‖ * ‖y‖ := by
    have hpt : ∀ᵐ t ∂(timeMeasure T),
        |UnitAddTorus.stokesConvective (u t) (um m t - u t) (P m (hφ.fluctSliceV t))| ≤
          Cb * MV' * |‖um m t - u t‖ * ‖u t‖| := by
      rw [timeMeasure_def]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hP := (UnitAddTorus.norm_galerkinProjH1_le 2 (by norm_num) (2 * Real.pi) m
        (hφ.fluctSliceV t)).trans (hMV' t (Set.Ioc_subset_Icc_self ht))
      calc |UnitAddTorus.stokesConvective (u t) (um m t - u t) (P m (hφ.fluctSliceV t))|
          ≤ Cb * ‖u t‖ * ‖um m t - u t‖ * ‖P m (hφ.fluctSliceV t)‖ := hnormb _ _ _
        _ ≤ Cb * ‖u t‖ * ‖um m t - u t‖ * MV' := mul_le_mul_of_nonneg_left hP (by positivity)
        _ = Cb * MV' * (‖um m t - u t‖ * ‖u t‖) := by ring
        _ ≤ Cb * MV' * |‖um m t - u t‖ * ‖u t‖| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    have hcs := intervalIntegral_norm_mul_le_sqrt hT hmem_diff hu_mem2.norm
    rw [intervalIntegral.integral_of_le hT, ← timeMeasure_def, hnorm_diff_eq m, hnorm_u_eq,
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hcs
    calc |∫ t, UnitAddTorus.stokesConvective (u t) (um m t - u t)
          (P m (hφ.fluctSliceV t)) ∂(timeMeasure T)|
        ≤ ∫ t, |UnitAddTorus.stokesConvective (u t) (um m t - u t)
            (P m (hφ.fluctSliceV t))| ∂(timeMeasure T) := abs_integral_le_integral_abs
      _ ≤ ∫ t, Cb * MV' * |‖um m t - u t‖ * ‖u t‖| ∂(timeMeasure T) :=
          integral_mono_ae hId2.abs
            ((hmem_diff.integrable_mul hu_mem2.norm).abs.const_mul _) hpt
      _ = Cb * MV' * ∫ t, |‖um m t - u t‖ * ‖u t‖| ∂(timeMeasure T) :=
          integral_const_mul _ _
      _ ≤ Cb * MV' * (‖ym m - y‖ * ‖y‖) := mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = Cb * MV' * ‖ym m - y‖ * ‖y‖ := by ring
  have hterm3 : |∫ t, UnitAddTorus.stokesConvective (u t) (u t)
      (P m (hφ.fluctSliceV t) - hφ.fluctSliceV t) ∂(timeMeasure T)| < ε / 2 := by
    have h2 := hN₂ m ((le_max_right N₁ N₂).trans hm)
    rw [Real.dist_eq, sub_zero, intervalIntegral.integral_of_le hT, ← timeMeasure_def] at h2
    exact h2
  have hdist_m : ‖ym m - y‖ < ε / (2 * K) := by
    rw [← dist_eq_norm]; exact hN₁ m ((le_max_left N₁ N₂).trans hm)
  have h12 : Cb * MV' * ‖ym m - y‖ * ‖ym m‖ + Cb * MV' * ‖ym m - y‖ * ‖y‖ < ε / 2 := by
    have hym_le := norm_galerkinSolOp_le 2 (by norm_num) (by norm_num) hν hT m u₀
    calc Cb * MV' * ‖ym m - y‖ * ‖ym m‖ + Cb * MV' * ‖ym m - y‖ * ‖y‖
        = ‖ym m - y‖ * (Cb * MV' * (‖ym m‖ + ‖y‖)) := by ring
      _ ≤ ‖ym m - y‖ * K := mul_le_mul_of_nonneg_left
          (by have := mul_le_mul_of_nonneg_left (show ‖ym m‖ + ‖y‖ ≤
                (1 / Real.sqrt (2 * ν)) * ‖u₀‖ + ‖y‖ by linarith) (by positivity : 0 ≤ Cb * MV')
              dsimp only [K]; linarith) (norm_nonneg _)
      _ < (ε / (2 * K)) * K := mul_lt_mul_of_pos_right hdist_m hK
      _ = ε / 2 := by field_simp [hK.ne']
  let I1 := ∫ t, UnitAddTorus.stokesConvective (um m t - u t) (um m t)
    (P m (hφ.fluctSliceV t)) ∂(timeMeasure T)
  let I2 := ∫ t, UnitAddTorus.stokesConvective (u t) (um m t - u t)
    (P m (hφ.fluctSliceV t)) ∂(timeMeasure T)
  let I3 := ∫ t, UnitAddTorus.stokesConvective (u t) (u t)
    (P m (hφ.fluctSliceV t) - hφ.fluctSliceV t) ∂(timeMeasure T)
  have habs : |(I1 + I2) + I3| ≤ |I1| + |I2| + |I3| :=
    (abs_add_le (I1 + I2) I3).trans (add_le_add (abs_add_le I1 I2) le_rfl)
  linarith

/-- Existence of a genuine 2D Leray-Hopf weak solution representative for every initial datum
$u_0 \in H$ (`Remark 3.2`), agreeing almost everywhere on `(0, T]` with `lerayHopfSolOp2D`. -/
theorem exists_isLerayHopfWeakSol_two {ν T : ℝ} (hν : 0 < ν) (hT : 0 ≤ T) (u₀ : H 2) :
    ∃ u : ℝ → V 2, IsLerayHopfWeakSol 2 ν T u₀ u ∧
      (lerayHopfSolOp2D ν T hν hT u₀ : ℝ → V 2) =ᵐ[timeMeasure T] u := by
  let y : Y 2 T := lerayHopfSolOp2D ν T hν hT u₀
  let um (m : ℕ) : ℝ → V 2 := galerkinSol 2 (by norm_num) (by norm_num) ν T hT m u₀
  let ym (m : ℕ) : Y 2 T := galerkinSolOp 2 (by norm_num) (by norm_num) ν T hT m u₀
  have hym_tend : Tendsto ym atTop (𝓝 y) := tendsto_galerkinSolOp_two hν hT u₀
  have huH_cauchy (t : ℝ) (ht : t ∈ Set.Icc 0 T) : CauchySeq (fun m ↦ (um m t).toL2) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_uniform_cauchy_galerkinSol_two_toL2 hν hT u₀ ε hε
    exact ⟨N, fun m hm n hn ↦ by rw [dist_eq_norm, ← map_sub]; exact hN m hm n hn t ht⟩
  let uH (t : ℝ) : H 2 := limUnder atTop (fun m ↦ (um m t).toL2)
  have huH_tend (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      Tendsto (fun m ↦ (um m t).toL2) atTop (𝓝 (uH t)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (huH_cauchy t ht))
  have huH_unif : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ t ∈ Set.Icc 0 T,
      ‖(um m t).toL2 - uH t‖ ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_uniform_cauchy_galerkinSol_two_toL2 hν hT u₀ ε hε
    refine ⟨N, fun m hm t ht ↦ ?_⟩
    have htend : Tendsto (fun n ↦ ‖(um m t).toL2 - (um n t).toL2‖) atTop
        (𝓝 ‖(um m t).toL2 - uH t‖) :=
      (tendsto_const_nhds.sub (huH_tend t ht)).norm
    refine le_of_tendsto htend ?_
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    rw [← map_sub]; exact (hN m hm n hn t ht).le
  have huH_norm_le (t : ℝ) (ht : t ∈ Set.Icc 0 T) : ‖uH t‖ ≤ ‖u₀‖ := by
    refine le_of_tendsto (huH_tend t ht).norm (Filter.Eventually.of_forall fun m ↦ ?_)
    have hE := (isEnergyInequality_def _ _ _ _ _).1
      (isEnergyInequality_galerkinSol 2 (by norm_num) (by norm_num) hν.le hT m u₀) t ht
    have hnn : 0 ≤ ν * ∫ s in (0 : ℝ)..t, ‖um m s‖ ^ 2 :=
      mul_nonneg hν.le (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _)
    exact le_of_sq_le_sq (by linarith) (norm_nonneg u₀)
  have huH_cont : ContinuousOn uH (Set.Icc 0 T) := by
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    obtain ⟨N, hN⟩ := huH_unif (ε / 3) (by positivity)
    have hcontN : ContinuousOn (fun s ↦ (um N s).toL2) (Set.Icc 0 T) :=
      UnitAddTorus.PeriodicSolenoidalH1.toL2.continuous.comp_continuousOn
        (continuousOn_galerkinSol 2 (by norm_num) (by norm_num) ν T hT N u₀)
    obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousOn_iff.1 hcontN t ht (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun s hs hst ↦ ?_⟩
    rw [dist_eq_norm]
    have htri : uH s - uH t =
        (uH s - (um N s).toL2) + ((um N s).toL2 - (um N t).toL2) + ((um N t).toL2 - uH t) := by
      abel
    rw [htri]
    have h1 : ‖uH s - (um N s).toL2‖ ≤ ε / 3 := by
      rw [← norm_neg, neg_sub]; exact hN N le_rfl s hs
    have h2 : ‖(um N s).toL2 - (um N t).toL2‖ < ε / 3 := by
      rw [← dist_eq_norm]; exact hδ_cont s hs hst
    have h3 : ‖(um N t).toL2 - uH t‖ ≤ ε / 3 := hN N le_rfl t ht
    have hle : ‖(uH s - (um N s).toL2) + ((um N s).toL2 - (um N t).toL2) +
        ((um N t).toL2 - uH t)‖ ≤ ‖uH s - (um N s).toL2‖ +
        ‖(um N s).toL2 - (um N t).toL2‖ + ‖(um N t).toL2 - uH t‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith
  have hy_ae_uH : ∀ᵐ t ∂(timeMeasure T), ((y : ℝ → V 2) t).toL2 = uH t := by
    let μ := timeMeasure T
    have hy_meas : AEStronglyMeasurable (fun t ↦ ((y : ℝ → V 2) t).toL2) μ :=
      UnitAddTorus.PeriodicSolenoidalH1.toL2.continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable y)
    have huH_meas : AEStronglyMeasurable uH μ := by
      rw [show μ = Measure.restrict volume (Set.Ioc 0 T) from timeMeasure_def T]
      exact (huH_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hmem_y : MemLp (fun t ↦ ((y : ℝ → V 2) t).toL2) 2 μ :=
      (Lp.memLp y).norm.mono' hy_meas (Filter.Eventually.of_forall fun t ↦ norm_toL2_le_two _)
    have hmem_uH : MemLp uH 2 μ := by
      refine MemLp.of_bound huH_meas ‖u₀‖ ?_
      rw [show μ = Measure.restrict volume (Set.Ioc 0 T) from timeMeasure_def T]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact huH_norm_le t (Set.Ioc_subset_Icc_self ht)
    have hint_diff : Integrable (fun t ↦ ‖((y : ℝ → V 2) t).toL2 - uH t‖ ^ 2) μ :=
      (hmem_y.sub hmem_uH).norm.integrable_sq
    have hint_le (ε : ℝ) (hε : 0 < ε) :
        ∫ t, ‖((y : ℝ → V 2) t).toL2 - uH t‖ ^ 2 ∂μ ≤ 2 * ε ^ 2 * (1 + T) := by
      obtain ⟨N₁, hN₁⟩ := huH_unif ε hε
      obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.1 hym_tend) ε hε
      let m := max N₁ N₂
      have h1 : ∀ᵐ t ∂μ, ‖((y : ℝ → V 2) t).toL2 - uH t‖ ^ 2 ≤
          2 * ‖(y : ℝ → V 2) t - um m t‖ ^ 2 + 2 * ε ^ 2 := by
        rw [show μ = Measure.restrict volume (Set.Ioc 0 T) from timeMeasure_def T]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have htri : ‖((y : ℝ → V 2) t).toL2 - uH t‖ ≤
            ‖((y : ℝ → V 2) t - um m t).toL2‖ + ‖(um m t).toL2 - uH t‖ := by
          have heq : ((y : ℝ → V 2) t).toL2 - uH t =
              ((y : ℝ → V 2) t - um m t).toL2 + ((um m t).toL2 - uH t) := by
            rw [map_sub]; abel
          rw [heq]; exact norm_add_le _ _
        have hle1 : ‖((y : ℝ → V 2) t - um m t).toL2‖ ≤ ‖(y : ℝ → V 2) t - um m t‖ :=
          norm_toL2_le_two _
        have hle2 : ‖(um m t).toL2 - uH t‖ ≤ ε :=
          hN₁ m (le_max_left _ _) t (Set.Ioc_subset_Icc_self ht)
        have hsum : ‖((y : ℝ → V 2) t).toL2 - uH t‖ ≤ ‖(y : ℝ → V 2) t - um m t‖ + ε := by linarith
        nlinarith [sq_nonneg (‖(y : ℝ → V 2) t - um m t‖ - ε),
          norm_nonneg (((y : ℝ → V 2) t).toL2 - uH t)]
      have hint_ym : Integrable (fun t ↦ ‖(y : ℝ → V 2) t - um m t‖ ^ 2) μ :=
        ((Lp.memLp y).sub (memLp_galerkinSol_two 2 (by norm_num) (by norm_num) ν T hT m u₀)
          ).norm.integrable_sq
      have hnorm_eq : ∫ t, ‖(y : ℝ → V 2) t - um m t‖ ^ 2 ∂μ = ‖y - ym m‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub y (ym m),
          galerkinSolOp_coeFn_ae 2 (by norm_num) (by norm_num) ν T hT m u₀] with t hs h2
        rw [hs, Pi.sub_apply, h2, real_inner_self_eq_norm_sq]
      have hdist_m : ‖y - ym m‖ < ε := by
        rw [← dist_eq_norm, dist_comm]; exact hN₂ m (le_max_right _ _)
      have hvol : ∫ _ : ℝ, (2 * ε ^ 2 : ℝ) ∂μ = 2 * ε ^ 2 * T := by
        dsimp only [μ]
        rw [integral_const, Measure.real_def, timeMeasure_def, Measure.restrict_apply_univ,
          Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT, smul_eq_mul, mul_comm]
      calc ∫ t, ‖((y : ℝ → V 2) t).toL2 - uH t‖ ^ 2 ∂μ
          ≤ ∫ t, (2 * ‖(y : ℝ → V 2) t - um m t‖ ^ 2 + 2 * ε ^ 2) ∂μ :=
            integral_mono_ae hint_diff ((hint_ym.const_mul 2).add (integrable_const _)) h1
        _ = 2 * ‖y - ym m‖ ^ 2 + 2 * ε ^ 2 * T := by
            rw [integral_add (hint_ym.const_mul 2) (integrable_const _), integral_const_mul,
              hnorm_eq, hvol]
        _ ≤ 2 * ε ^ 2 + 2 * ε ^ 2 * T := by
            nlinarith [pow_le_pow_left₀ (norm_nonneg (y - ym m)) hdist_m.le 2]
        _ = 2 * ε ^ 2 * (1 + T) := by ring
    have hint_zero : ∫ t, ‖((y : ℝ → V 2) t).toL2 - uH t‖ ^ 2 ∂μ = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
      by_contra hpos
      push Not at hpos
      let ε := Real.sqrt ((∫ t, ‖((y : ℝ → V 2) t).toL2 - uH t‖ ^ 2 ∂μ) / (4 * (1 + T)))
      have hε : 0 < ε := Real.sqrt_pos.2 (div_pos hpos (by positivity))
      have hle := hint_le ε hε
      have hsq : ε ^ 2 = (∫ t, ‖((y : ℝ → V 2) t).toL2 - uH t‖ ^ 2 ∂μ) / (4 * (1 + T)) :=
        Real.sq_sqrt (div_nonneg hpos.le (by positivity))
      rw [hsq] at hle
      have h1T : (1 + T : ℝ) ≠ 0 := by linarith
      have hrhs : 2 * ((∫ t, ‖((y : ℝ → V 2) t).toL2 - uH t‖ ^ 2 ∂μ) / (4 * (1 + T))) * (1 + T) =
          (1 / 2 : ℝ) * ∫ t, ‖((y : ℝ → V 2) t).toL2 - uH t‖ ^ 2 ∂μ := by
        field_simp [h1T]; ring
      linarith
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint_diff).1 hint_zero
    exact hae0.mono fun t ht ↦ sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 ht))
  classical
  let u : ℝ → V 2 := fun t ↦
    if t ∈ Set.Icc 0 T ∧ ((y : ℝ → V 2) t).toL2 = uH t then (y : ℝ → V 2) t else 0
  have hu_ae : (y : ℝ → V 2) =ᵐ[timeMeasure T] u := by
    have hIoc : ∀ᵐ t ∂(timeMeasure T), t ∈ Set.Icc 0 T := by
      rw [timeMeasure_def]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact Set.Ioc_subset_Icc_self ht
    filter_upwards [hIoc, hy_ae_uH] with t ht1 ht2
    dsimp only [u]
    exact (ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht1, ht2⟩ h).symm
  have hu_mem2 : MemLp u 2 (timeMeasure T) := (Lp.memLp y).ae_eq hu_ae
  have hu_memTop : MemLp (fun t ↦ (u t).toL2) ∞ (timeMeasure T) := by
    refine memLp_top_of_bound
      (UnitAddTorus.PeriodicSolenoidalH1.toL2.continuous.comp_aestronglyMeasurable
        hu_mem2.aestronglyMeasurable) ‖u₀‖ (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only [u]
    split_ifs with h
    · rw [h.2]; exact huH_norm_le t h.1
    · simp [norm_nonneg]
  have hu_energy : IsEnergyInequality 2 ν T u₀ u :=
    isEnergyInequality_of_galerkin_limit_two hν hT u₀ u uH huH_tend hu_ae hu_mem2 fun t _ ↦ by
      dsimp only [u]
      split_ifs with h
      · rw [h.2]
      · simp [norm_nonneg]
  have hu_weak : IsWeakNS 2 ν T u₀ u := by
    rw [isWeakNS_iff_stokesForm]
    refine ⟨hu_mem2, hu_memTop, fun φ hφ ↦ ?_⟩
    have hcont_φ := continuousOn_fluctSliceV_two hφ
    obtain ⟨MV, hMV⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_φ
    let MV' := max MV 0
    have hMV'_nn : 0 ≤ MV' := le_max_right _ _
    have hMV' (t : ℝ) (ht : t ∈ Set.Icc 0 T) : ‖hφ.fluctSliceV t‖ ≤ MV' :=
      (hMV t ht).trans (le_max_left _ _)
    have hφ_meas : AEStronglyMeasurable hφ.fluctSliceV (timeMeasure T) := by
      rw [timeMeasure_def]
      exact (hcont_φ.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hφ_mem2 : MemLp hφ.fluctSliceV 2 (timeMeasure T) := by
      refine MemLp.of_bound hφ_meas MV' ?_
      rw [timeMeasure_def]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hMV' t (Set.Ioc_subset_Icc_self ht)
    have htend_rhs : Tendsto (fun m ↦ ⟪projH 2 (by norm_num) m u₀, (hφ.fluctSliceV 0).toL2⟫_ℝ)
        atTop (𝓝 ⟪u₀, (hφ.fluctSliceV 0).toL2⟫_ℝ) := by
      have hp : Tendsto (fun m ↦ projH 2 (by norm_num) m u₀) atTop (𝓝 u₀) := by
        simp_rw [projH_eq_galerkinProj]
        exact UnitAddTorus.tendsto_galerkinProj 2 (by norm_num) (2 * Real.pi) u₀
      exact hp.inner tendsto_const_nhds
    have hnorm_diff_eq (m : ℕ) : ∫ t in (0 : ℝ)..T, ‖um m t - u t‖ ^ 2 = ‖ym m - y‖ ^ 2 :=
      integral_norm_galerkinSol_sub_sq_two hν hT m u₀ u hu_ae
    have htend_t1 := tendsto_dt_inner_galerkin_two hν hT u₀ u hu_ae hu_mem2 hφ
    have htend_t2 := tendsto_convective_galerkin_two hν hT u₀ u hu_ae hu_mem2 hφ
    have htend_t3 : Tendsto (fun m ↦ ∫ t in (0 : ℝ)..T, ⟪um m t, hφ.fluctSliceV t⟫_ℝ) atTop
        (𝓝 (∫ t in (0 : ℝ)..T, ⟪u t, hφ.fluctSliceV t⟫_ℝ)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let K := MV' * Real.sqrt T + 1
      have hK : 0 < K := by positivity
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hym_tend) (ε / K) (by positivity)
      refine ⟨N, fun m hm ↦ ?_⟩
      have hint_um : IntegrableOn (fun t ↦ ⟪um m t, hφ.fluctSliceV t⟫_ℝ) (Set.Ioc 0 T) volume := by
        rw [IntegrableOn, ← timeMeasure_def]
        exact (memLp_galerkinSol_two 2 (by norm_num) (by norm_num) ν T hT m u₀).integrable_inner
          hφ_mem2
      have hint_u : IntegrableOn (fun t ↦ ⟪u t, hφ.fluctSliceV t⟫_ℝ) (Set.Ioc 0 T) volume := by
        rw [IntegrableOn, ← timeMeasure_def]; exact hu_mem2.integrable_inner hφ_mem2
      rw [Real.dist_eq, intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
        ← integral_sub hint_um hint_u]
      have hsub_pt : ∀ᵐ t ∂(Measure.restrict volume (Set.Ioc 0 T)),
          |⟪um m t, hφ.fluctSliceV t⟫_ℝ - ⟪u t, hφ.fluctSliceV t⟫_ℝ| ≤ |‖um m t - u t‖ * MV'| := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [← inner_sub_left]
        exact ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hMV' t (Set.Ioc_subset_Icc_self ht)) (norm_nonneg _))).trans
          (le_abs_self _)
      have hmem_diff : MemLp (fun t ↦ ‖um m t - u t‖) 2 (timeMeasure T) :=
        ((memLp_galerkinSol_two 2 (by norm_num) (by norm_num) ν T hT m u₀).sub hu_mem2).norm
      have hcs := intervalIntegral_norm_mul_le_sqrt hT hmem_diff (memLp_const MV')
      rw [intervalIntegral.integral_of_le hT, hnorm_diff_eq m,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_mul hT, Real.sqrt_sq hMV'_nn] at hcs
      have hdist_m : ‖ym m - y‖ < ε / K := by rw [← dist_eq_norm]; exact hN m hm
      calc |∫ t in Set.Ioc 0 T, (⟪um m t, hφ.fluctSliceV t⟫_ℝ - ⟪u t, hφ.fluctSliceV t⟫_ℝ)|
          ≤ ∫ t in Set.Ioc 0 T, |⟪um m t, hφ.fluctSliceV t⟫_ℝ - ⟪u t, hφ.fluctSliceV t⟫_ℝ| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ t in Set.Ioc 0 T, |‖um m t - u t‖ * MV'| :=
            integral_mono_ae (hint_um.sub hint_u).abs
              (by
                rw [← timeMeasure_def]
                exact (hmem_diff.integrable_mul (memLp_const (p := 2) MV')).abs)
              hsub_pt
        _ ≤ ‖ym m - y‖ * (Real.sqrt T * MV') := hcs
        _ ≤ ‖ym m - y‖ * K :=
          mul_le_mul_of_nonneg_left (by dsimp only [K]; linarith) (norm_nonneg _)
        _ < (ε / K) * K := mul_lt_mul_of_pos_right hdist_m hK
        _ = ε := div_mul_cancel₀ ε hK.ne'
    have htend_lhs : Tendsto (fun m ↦
          -(∫ t in (0 : ℝ)..T, ⟪(um m t).toL2, (hφ.fluctDtSliceV t).toL2⟫_ℝ) +
          (∫ t in (0 : ℝ)..T, UnitAddTorus.stokesConvective (um m t) (um m t)
            (UnitAddTorus.galerkinProjH1 2 (by norm_num) (2 * Real.pi) m (hφ.fluctSliceV t))) +
          ν * (∫ t in (0 : ℝ)..T, ⟪um m t, hφ.fluctSliceV t⟫_ℝ)) atTop
        (𝓝 (-(∫ t in (0 : ℝ)..T, ⟪(u t).toL2, (hφ.fluctDtSliceV t).toL2⟫_ℝ) +
          (∫ t in (0 : ℝ)..T, UnitAddTorus.stokesConvective (u t) (u t) (hφ.fluctSliceV t)) +
          ν * (∫ t in (0 : ℝ)..T, ⟪u t, hφ.fluctSliceV t⟫_ℝ))) :=
      (htend_t1.neg.add htend_t2).add (htend_t3.const_mul ν)
    have heq_m : ∀ m, -(∫ t in (0 : ℝ)..T, ⟪(um m t).toL2, (hφ.fluctDtSliceV t).toL2⟫_ℝ) +
        (∫ t in (0 : ℝ)..T, UnitAddTorus.stokesConvective (um m t) (um m t)
          (UnitAddTorus.galerkinProjH1 2 (by norm_num) (2 * Real.pi) m (hφ.fluctSliceV t))) +
        ν * (∫ t in (0 : ℝ)..T, ⟪um m t, hφ.fluctSliceV t⟫_ℝ) =
        ⟪projH 2 (by norm_num) m u₀, (hφ.fluctSliceV 0).toL2⟫_ℝ := fun m ↦
      galerkinSol_weak_identity 2 (by norm_num) (by norm_num) hν.le hT m u₀ hφ
    exact tendsto_nhds_unique (htend_lhs.congr heq_m) htend_rhs
  exact ⟨u, (isLerayHopfWeakSol_def 2 ν T u₀ u).2 ⟨hu_weak, hu_energy⟩, hu_ae⟩

end Existence

/-! ### 3. Uniqueness Identification with `lerayHopfSolOp2D` -/

section UniquenessIdentification

/-- Any $Y$-element represented by a 2D Leray-Hopf weak solution coincides with
`lerayHopfSolOp2D ν T hν hT u₀`. -/
theorem eq_lerayHopfSolOp2D_of_isLerayHopfWeakSol {ν T : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    {u₀ : H 2} {u : ℝ → V 2} (hu : IsLerayHopfWeakSol 2 ν T u₀ u) {y : Y 2 T}
    (hy : (y : ℝ → V 2) =ᵐ[timeMeasure T] u) :
    y = lerayHopfSolOp2D ν T hν hT u₀ := by
  obtain ⟨u', hu', hy'⟩ := exists_isLerayHopfWeakSol_two hν hT u₀
  have hu_eq : u =ᵐ[timeMeasure T] u' :=
    lerayHopf2D_unique hν hT ((isLerayHopfWeakSol_def 2 ν T u₀ u).1 hu).1
      ((isLerayHopfWeakSol_def 2 ν T u₀ u').1 hu').1
  exact Lp.ext ((hy.trans hu_eq).trans hy'.symm)

end UniquenessIdentification

end Papers.arxiv_2306_10685
