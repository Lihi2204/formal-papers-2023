module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Nayak, A. V. Sangeetha, D. K. K.
   Vamsi, "A Study of Qualitative Correlations Between Crucial Bio-markers and the Optimal Drug
   Regimen of Type-I Lepra Reaction: A Deterministic Approach", arXiv:2306.01427 (v1),
   https://arxiv.org/abs/2306.01427. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_01427.Costate

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Nonlinear Pontryagin Minimum Principle in Normal Form

This module formalizes the nonlinear Pontryagin Minimum Principle in normal form (cost multiplier
equal to $1$) for both unconstrained optimal processes and interior state-constrained optimal
processes in Section 5.1 of Nayak, Sangeetha, and Vamsi, `arXiv:2306.01427v1`, in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2306_01427.pontryagin_minimum_principle`: Pontryagin Minimum Principle in normal
  form for unconstrained optimal MDT processes.
* `Papers.arxiv_2306_01427.pontryagin_minimum_principle_stateConstrained_interior`: Pontryagin
  Minimum Principle in normal form for state-constrained optimal processes whose population
  compartments `(S, I, B)` remain strictly positive on `[0, T]`.

## Source correspondence

* `arXiv:2306.01427v1`, Section 5.1, Pontryagin optimality condition:
  `pontryagin_minimum_principle`, `pontryagin_minimum_principle_stateConstrained_interior`.
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2306_01427

private lemma sum_fin_nine_pt (g : Fin 9 → ℝ) :
    ∑ j : Fin 9, g j =
      g idxS + g idxI + g idxB + g idxIgamma + g idxTalpha +
        g idxI10 + g idxI12 + g idxI15 + g idxI17 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
  change g idxS + (g idxI + g idxB + g idxIgamma + g idxTalpha +
    g idxI10 + g idxI12 + g idxI15 + g idxI17) = _
  ring

private lemma ham_quad_decomp (w : CostWeights) (p : LepraParams) (y x : State)
    (v u : Control) (l : State)
    (hl : l idxIgamma = 0 ∧ l idxTalpha = 0 ∧ l idxI10 = 0 ∧
      l idxI12 = 0 ∧ l idxI15 = 0 ∧ l idxI17 = 0) :
    runningCost w y v - runningCost w x u +
      (inner ℝ l (stateRHS p y v - stateRHS p x u) -
        inner ℝ (-costateRHS p x u l) (y - x)) =
      (hamiltonian w p y v l - hamiltonian w p y u l) +
        p.beta * (l idxI - l idxS) * (y idxS - x idxS) * (y idxB - x idxB) := by
  rcases hl with ⟨h4, h5, h6, h7, h8, h9⟩
  simp only [hamiltonian_apply, runningCost_apply, inner_sub_right, inner_neg_left,
    sub_neg_eq_add, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    sum_fin_nine_pt, stateRHS_idxS, stateRHS_idxI, stateRHS_idxB,
    costateRHS_idxS, costateRHS_idxI, costateRHS_idxB, costateRHS_idxIgamma,
    costateRHS_idxTalpha, costateRHS_idxI10, costateRHS_idxI12, costateRHS_idxI15,
    costateRHS_idxI17]
  rw [h4, h5, h6, h7, h8, h9]
  ring

private lemma integrableOn_inner_left {T : ℝ} {f g : ℝ → State}
    (hf : ContinuousOn f (Icc 0 T)) (hg : IntegrableOn g (Icc 0 T)) :
    IntegrableOn (fun t ↦ inner ℝ (f t) (g t)) (Icc 0 T) := by
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hm : AEStronglyMeasurable (fun t ↦ ∑ j : Fin 9, f t j * g t j)
      (volume.restrict (Icc 0 T)) := by
    have hfn : (fun t ↦ ∑ j : Fin 9, f t j * g t j) =
        ∑ j : Fin 9, fun t ↦ f t j * g t j := by ext t; simp
    rw [hfn]
    exact Finset.sum_induction _
      (fun h : ℝ → ℝ ↦ AEStronglyMeasurable h (volume.restrict (Icc 0 T)))
      (fun _ _ h1 h2 ↦ h1.add h2) aestronglyMeasurable_zero fun j _ ↦
      (((EuclideanSpace.proj j : State →L[ℝ] ℝ).continuous.comp_continuousOn
        hf).aestronglyMeasurable measurableSet_Icc).mul
        ((EuclideanSpace.proj j : State →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
          hg.aestronglyMeasurable)
  refine (hg.norm.const_mul (max Mf 0)).mono' (hm.congr (Eventually.of_forall fun t ↦ by
    dsimp only; rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right ((hMf t ht).trans (le_max_left Mf 0)) (norm_nonneg _))

private lemma integrableOn_hamiltonian (w : CostWeights) (p : LepraParams) {T : ℝ}
    {dMax : Control} {x lam : ℝ → State} {u : ℝ → Control}
    (hx : ContinuousOn x (Icc 0 T)) (hu : u ∈ admissibleControls T dMax)
    (hlam : ContinuousOn lam (Icc 0 T)) :
    IntegrableOn (fun t ↦ hamiltonian w p (x t) (u t) (lam t)) (Icc 0 T) :=
  ((integrableOn_runningCost (w := w) hx hu).add
    (integrableOn_inner_left hlam (integrableOn_stateRHS p hx hu))).congr_fun
    (fun t _ ↦ (hamiltonian_apply w p (x t) (u t) (lam t)).symm) measurableSet_Icc

private lemma costFunctional_sub_eq_ham_integral {w : CostWeights} {p : LepraParams}
    {T : ℝ} {dMax : Control} {x0 : State} {xOpt x : ℝ → State} {dOpt u : ℝ → Control}
    {lam : ℝ → State} (hT : 0 ≤ T)
    (hdOpt : dOpt ∈ admissibleControls T dMax) (hxOpt : IsStateTrajectory p T x0 dOpt xOpt)
    (hu : u ∈ admissibleControls T dMax) (hx : IsStateTrajectory p T x0 u x)
    (hlam : IsCostateTrajectory p T xOpt dOpt lam) :
    costFunctional w T x u - costFunctional w T xOpt dOpt =
      ∫ t in (0 : ℝ)..T,
        ((hamiltonian w p (x t) (u t) (lam t) - hamiltonian w p (x t) (dOpt t) (lam t)) +
          p.beta * (lam t idxI - lam t idxS) * (x t idxS - xOpt t idxS) *
            (x t idxB - xOpt t idxB)) := by
  obtain ⟨hxOpt_cont, hxOpt_sol⟩ := (isStateTrajectory_iff _ _ _ _ _).mp hxOpt
  obtain ⟨hx_cont, hx_sol⟩ := (isStateTrajectory_iff _ _ _ _ _).mp hx
  obtain ⟨hlam_cont, hlam_sol⟩ := (isCostateTrajectory_iff _ _ _ _ _).mp hlam
  have hf_int := integrableOn_stateRHS p hx_cont hu
  have hf0_int := integrableOn_stateRHS p hxOpt_cont hdOpt
  have hrc_int := integrableOn_runningCost (w := w) hx_cont hu
  have hrc0_int := integrableOn_runningCost (w := w) hxOpt_cont hdOpt
  have hcrhs_int := integrableOn_costateRHS p hxOpt_cont hdOpt hlam_cont
  have hdual := ODE.inner_adjoint_sub_eq_integral (A := fun _ ↦ (0 : State →L[ℝ] State))
    (v := fun s ↦ stateRHS p (x s) (u s) - stateRHS p (xOpt s) (dOpt s))
    (g := fun s ↦ -costateRHS p (xOpt s) (dOpt s) (lam s))
    (y := fun s ↦ x s - xOpt s) (p := lam) hT aestronglyMeasurable_const
    (by simpa only [norm_zero] using integrableOn_zero) (hf_int.sub hf0_int) hcrhs_int.neg
    (hx_cont.sub hxOpt_cont) hlam_cont
    (fun t ht ↦ by
      have h1i := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hf_int.mono_set (Icc_subset_Icc_right ht.2))
      have h0i := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hf0_int.mono_set (Icc_subset_Icc_right ht.2))
      simp only [zero_apply, zero_add, hx.initial hT, hxOpt.initial hT, sub_self]
      rw [hx_sol t ht, hxOpt_sol t ht, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub h1i h0i])
    (fun t ht ↦ by
      simp only [map_zero, zero_apply, zero_add, hlam.terminal hT]
      rw [intervalIntegral.integral_neg]; exact hlam_sol t ht)
  simp only [hlam.terminal hT, hx.initial hT, hxOpt.initial hT, sub_self, inner_zero_left,
    inner_zero_right] at hdual
  have hcost_diff : costFunctional w T x u - costFunctional w T xOpt dOpt =
      ∫ t in (0 : ℝ)..T, (runningCost w (x t) (u t) - runningCost w (xOpt t) (dOpt t)) := by
    rw [costFunctional_def, costFunctional_def, ← intervalIntegral.integral_sub
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hrc_int)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hrc0_int)]
  have hi2 : IntegrableOn
      (fun t ↦ inner ℝ (-costateRHS p (xOpt t) (dOpt t) (lam t)) (x t - xOpt t)) (Icc 0 T) :=
    (integrableOn_inner_left (hx_cont.sub hxOpt_cont) hcrhs_int.neg).congr_fun
      (fun _ _ ↦ real_inner_comm _ _) measurableSet_Icc
  have hpair_int : IntegrableOn (fun t ↦
      inner ℝ (lam t) (stateRHS p (x t) (u t) - stateRHS p (xOpt t) (dOpt t)) -
        inner ℝ (-costateRHS p (xOpt t) (dOpt t) (lam t)) (x t - xOpt t)) (Icc 0 T) :=
    (integrableOn_inner_left hlam_cont (hf_int.sub hf0_int)).sub hi2
  calc costFunctional w T x u - costFunctional w T xOpt dOpt
    _ = (∫ t in (0 : ℝ)..T, (runningCost w (x t) (u t) - runningCost w (xOpt t) (dOpt t))) + 0 := by
        rw [add_zero, hcost_diff]
    _ = (∫ t in (0 : ℝ)..T, (runningCost w (x t) (u t) - runningCost w (xOpt t) (dOpt t))) +
          ∫ t in (0 : ℝ)..T,
            (inner ℝ (lam t) (stateRHS p (x t) (u t) - stateRHS p (xOpt t) (dOpt t)) -
              inner ℝ (-costateRHS p (xOpt t) (dOpt t) (lam t)) (x t - xOpt t)) :=
        congrArg (_ + ·) hdual
    _ = ∫ t in (0 : ℝ)..T,
          ((runningCost w (x t) (u t) - runningCost w (xOpt t) (dOpt t)) +
            (inner ℝ (lam t) (stateRHS p (x t) (u t) - stateRHS p (xOpt t) (dOpt t)) -
              inner ℝ (-costateRHS p (xOpt t) (dOpt t) (lam t)) (x t - xOpt t))) :=
        (intervalIntegral.integral_add
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hrc_int.sub hrc0_int))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hpair_int)).symm
    _ = _ := intervalIntegral.integral_congr fun t ht ↦ ham_quad_decomp w p (x t) (xOpt t) (u t)
        (dOpt t) (lam t) (cytokine_costate_eq_zero hT hxOpt_cont hdOpt hlam t (uIcc_of_le hT ▸ ht))

private lemma abs_min_sub_min_le (R a b : ℝ) : |min R a - min R b| ≤ |a - b| := by
  have hab := abs_le.mp (le_rfl : |a - b| ≤ |a - b|)
  rcases le_total R a with ha | ha <;> rcases le_total R b with hb | hb
  · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
  · rw [min_eq_left ha, min_eq_right hb, abs_le]; exact ⟨by linarith, by linarith⟩
  · rw [min_eq_right ha, min_eq_left hb, abs_le]; exact ⟨by linarith, by linarith⟩
  · rw [min_eq_right ha, min_eq_right hb]

private lemma abs_max_sub_max_le (L a b : ℝ) : |max L a - max L b| ≤ |a - b| := by
  have hab := abs_le.mp (le_rfl : |a - b| ≤ |a - b|)
  rcases le_total L a with ha | ha <;> rcases le_total L b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, abs_le]; exact ⟨by linarith, by linarith⟩
  · rw [max_eq_left ha, max_eq_right hb, abs_le]; exact ⟨by linarith, by linarith⟩
  · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _

private noncomputable def clampState (R : ℝ) (x : State) : State :=
  (EuclideanSpace.equiv (Fin 9) ℝ).symm (fun i ↦ max (-R) (min R (x i)))

private lemma clampState_props {R : ℝ} (hR : 0 ≤ R) :
    let C9 := ‖((EuclideanSpace.equiv (Fin 9) ℝ).symm : (Fin 9 → ℝ) →L[ℝ] State)‖
    (∀ x : State, ‖clampState R x‖ ≤ C9 * R) ∧
      (∀ x : State, ‖x‖ ≤ R → clampState R x = x) ∧
      (∀ y z : State, ‖clampState R y - clampState R z‖ ≤ C9 * ‖y - z‖) := by
  intro C9
  let e := ((EuclideanSpace.equiv (Fin 9) ℝ).symm : (Fin 9 → ℝ) →L[ℝ] State)
  refine ⟨fun x ↦ ?_, fun x hx ↦ ?_, fun y z ↦ ?_⟩
  · refine (e.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((pi_norm_le_iff_of_nonneg hR).mpr fun i ↦ ?_) (norm_nonneg e))
    rw [Real.norm_eq_abs, abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · ext j
    have hi : |x j| ≤ R := by rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le x j).trans hx
    rw [abs_le] at hi
    change max (-R) (min R (x j)) = x j
    rw [min_eq_right hi.2, max_eq_right hi.1]
  · change ‖e _ - e _‖ ≤ C9 * ‖y - z‖; rw [← map_sub e]
    refine (e.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((pi_norm_le_iff_of_nonneg (norm_nonneg (y - z))).mpr fun i ↦ ?_) (norm_nonneg e))
    rw [Pi.sub_apply, Real.norm_eq_abs]
    refine ((abs_max_sub_max_le (-R) _ _).trans (abs_min_sub_min_le R _ _)).trans ?_
    rw [← Real.norm_eq_abs, ← PiLp.sub_apply]; exact PiLp.norm_apply_le (y - z) i

private noncomputable def needleCtrl (dOpt : ℝ → Control) (τ ε : ℝ) (v : Control)
    (t : ℝ) : Control :=
  dOpt t + (Ioc (τ - ε) τ).indicator (fun s ↦ v - dOpt s) t

private lemma needleCtrl_of_mem {dOpt : ℝ → Control} {τ ε t : ℝ} {v : Control}
    (ht : t ∈ Ioc (τ - ε) τ) : needleCtrl dOpt τ ε v t = v := by
  simp only [needleCtrl, Set.indicator_of_mem ht, add_sub_cancel]

private lemma needleCtrl_of_notMem {dOpt : ℝ → Control} {τ ε t : ℝ} {v : Control}
    (ht : t ∉ Ioc (τ - ε) τ) : needleCtrl dOpt τ ε v t = dOpt t := by
  simp only [needleCtrl, Set.indicator_of_notMem ht, add_zero]

private lemma needleCtrl_mem_admissibleControls {T τ ε : ℝ} {dMax v : Control}
    {dOpt : ℝ → Control} (hdOpt : dOpt ∈ admissibleControls T dMax) (hv : v ∈ controlBox dMax) :
    needleCtrl dOpt τ ε v ∈ admissibleControls T dMax := by
  obtain ⟨hm, hbox⟩ := mem_admissibleControls_iff.mp hdOpt
  refine mem_admissibleControls_iff.mpr
    ⟨hm.add ((aestronglyMeasurable_const.sub hm).indicator measurableSet_Ioc), fun t ht ↦ ?_⟩
  by_cases h : t ∈ Ioc (τ - ε) τ
  · rw [needleCtrl_of_mem h]; exact hv
  · rw [needleCtrl_of_notMem h]; exact hbox t ht

private lemma intervalIntegral_needleCtrl_sub {T τ ε : ℝ} {dOpt : ℝ → Control} {v : Control}
    {G : ℝ → Control → ℝ} (hT : 0 ≤ T) (hτ : τ ∈ Ioo 0 T) (hε_pos : 0 < ε) (hε_τ : ε < τ)
    (hii : IntervalIntegrable (fun s ↦ G s (needleCtrl dOpt τ ε v s) - G s (dOpt s)) volume 0 T) :
    (∫ s in (0 : ℝ)..T, (G s (needleCtrl dOpt τ ε v s) - G s (dOpt s))) =
      ∫ s in (τ - ε)..τ, (G s v - G s (dOpt s)) := by
  have hτε_Icc : τ - ε ∈ Icc 0 T := ⟨by linarith, by linarith [hτ.2]⟩
  have hτ_Icc : τ ∈ Icc 0 T := Ioo_subset_Icc_self hτ
  have hτε_le : τ - ε ≤ τ := by linarith
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals
    (hii.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hT ▸ hτε_Icc)))
    (hii.mono_set (uIcc_subset_uIcc (uIcc_of_le hT ▸ hτε_Icc) (uIcc_of_le hT ▸ hτ_Icc)))
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals
    (hii.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hT ▸ hτ_Icc)))
    (hii.mono_set (uIcc_subset_uIcc (uIcc_of_le hT ▸ hτ_Icc) right_mem_uIcc))
  have hz1 : (∫ s in (0 : ℝ)..(τ - ε), (G s (needleCtrl dOpt τ ε v s) - G s (dOpt s))) = 0 := by
    refine (intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_).trans
      intervalIntegral.integral_zero
    rw [uIoc_of_le hτε_Icc.1]; refine Eventually.of_forall fun s hs ↦ ?_
    rw [needleCtrl_of_notMem (fun h ↦ not_lt.mpr hs.2 h.1), sub_self]
  have hz2 : (∫ s in τ..T, (G s (needleCtrl dOpt τ ε v s) - G s (dOpt s))) = 0 := by
    refine (intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_).trans
      intervalIntegral.integral_zero
    rw [uIoc_of_le hτ.2.le]; refine Eventually.of_forall fun s hs ↦ ?_
    rw [needleCtrl_of_notMem (fun h ↦ not_lt.mpr h.2 hs.1), sub_self]
  rw [← hsp2, ← hsp1, hz1, zero_add, hz2, add_zero]
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le hτε_le]; refine Eventually.of_forall fun s hs ↦ ?_
  rw [needleCtrl_of_mem hs]

private lemma tendsto_inv_mul_integral_Ioc {g : ℝ → ℝ} {T τ : ℝ} (hT : 0 ≤ T)
    (hg : IntervalIntegrable g volume 0 T) (hτ : τ ∈ Ioo 0 T)
    (hderiv : HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, g s) (g τ) τ) :
    Tendsto (fun ε : ℝ ↦ ε⁻¹ * ∫ s in (τ - ε)..τ, g s) (𝓝[>] (0 : ℝ)) (𝓝 (g τ)) := by
  have hneg : Tendsto (fun ε : ℝ ↦ -ε) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [id_eq, neg_zero] using
        (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).neg)
      (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact neg_ne_zero.mpr (ne_of_gt hε))
  refine (hderiv.tendsto_slope_zero.comp hneg).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hτ.1] with ε hε
  have hτε : τ - ε ∈ Icc 0 T := ⟨by linarith [hε.2], by linarith [hε.1, hτ.2]⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hT ▸ hτε)))
    (hg.mono_set (uIcc_subset_uIcc (uIcc_of_le hT ▸ hτε)
      (uIcc_of_le hT ▸ Ioo_subset_Icc_self hτ)))
  change (-ε)⁻¹ * ((∫ s in (0 : ℝ)..(τ + -ε), g s) - ∫ s in (0 : ℝ)..τ, g s) = _
  rw [← sub_eq_add_neg, ← hsplit]; ring

private lemma stateRHS_zero_eq (p : LepraParams) (u : Control) :
    stateRHS p 0 u = stateRHS p 0 0 := by
  refine state_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [stateRHS_idxS, stateRHS_idxI, stateRHS_idxB, stateRHS_idxIgamma, stateRHS_idxTalpha,
      stateRHS_idxI10, stateRHS_idxI12, stateRHS_idxI15, stateRHS_idxI17]

private lemma continuous_stateRHS_state (p : LepraParams) (v : Control) :
    Continuous (fun x : State ↦ stateRHS p x v) := by
  have heq : (fun x : State ↦ stateRHS p x v) =
      (EuclideanSpace.equiv (Fin 9) ℝ).symm ∘ fun x : State ↦ fun j : Fin 9 ↦ stateRHS p x v j :=
    by ext x j; rfl
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 9) ℝ).symm.continuous.comp (continuous_pi fun j ↦ ?_)
  have hx (i : Fin 9) : Continuous (fun x : State ↦ x i) :=
    (EuclideanSpace.proj i : State →L[ℝ] ℝ).continuous
  fin_cases j
  · change Continuous (fun x ↦ stateRHS p x v idxS); simp only [stateRHS_idxS]; fun_prop
  · change Continuous (fun x ↦ stateRHS p x v idxI); simp only [stateRHS_idxI]; fun_prop
  · change Continuous (fun x ↦ stateRHS p x v idxB); simp only [stateRHS_idxB]; fun_prop
  · change Continuous (fun x ↦ stateRHS p x v idxIgamma); simp only [stateRHS_idxIgamma]; fun_prop
  · change Continuous (fun x ↦ stateRHS p x v idxTalpha); simp only [stateRHS_idxTalpha]; fun_prop
  · change Continuous (fun x ↦ stateRHS p x v idxI10); simp only [stateRHS_idxI10]; fun_prop
  · change Continuous (fun x ↦ stateRHS p x v idxI12); simp only [stateRHS_idxI12]; fun_prop
  · change Continuous (fun x ↦ stateRHS p x v idxI15); simp only [stateRHS_idxI15]; fun_prop
  · change Continuous (fun x ↦ stateRHS p x v idxI17); simp only [stateRHS_idxI17]; fun_prop

private lemma pontryagin_of_local_optimality {p : LepraParams} {w : CostWeights} {T : ℝ}
    {dMax : Control} {x0 : State} {xOpt : ℝ → State} {dOpt : ℝ → Control}
    (hT : 0 ≤ T) (hdOpt : dOpt ∈ admissibleControls T dMax)
    (hxOpt : IsStateTrajectory p T x0 dOpt xOpt)
    (hloc : ∃ δ > 0, ∀ dCtrl ∈ admissibleControls T dMax, ∀ xTraj : ℝ → State,
      IsStateTrajectory p T x0 dCtrl xTraj → (∀ t ∈ Icc 0 T, ‖xTraj t - xOpt t‖ ≤ δ) →
      costFunctional w T xOpt dOpt ≤ costFunctional w T xTraj dCtrl) :
    ∃ lamOpt : ℝ → State, IsCostateTrajectory p T xOpt dOpt lamOpt ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ v ∈ controlBox dMax,
        hamiltonian w p (xOpt t) (dOpt t) (lamOpt t) ≤
          hamiltonian w p (xOpt t) v (lamOpt t) := by
  obtain ⟨hxOpt_cont, hxOpt_sol⟩ := (isStateTrajectory_iff _ _ _ _ _).mp hxOpt
  obtain ⟨lamOpt, hlamOpt, _⟩ := existsUnique_costateTrajectory p hT hxOpt_cont hdOpt
  obtain ⟨hlamOpt_cont, _⟩ := (isCostateTrajectory_iff _ _ _ _ _).mp hlamOpt
  refine ⟨lamOpt, hlamOpt, ?_⟩
  rcases hT.eq_or_lt with rfl | hT_pos
  · have hzero_meas : volume.restrict (Icc (0 : ℝ) 0) = 0 := by
      rw [Icc_self, Measure.restrict_eq_zero]; exact Real.volume_singleton
    rw [hzero_meas]; simp
  obtain ⟨δ, hδ_pos, hmin_loc⟩ := hloc
  obtain ⟨Mx, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn hxOpt_cont
  obtain ⟨Ml, hMl⟩ := isCompact_Icc.exists_bound_of_continuousOn hlamOpt_cont
  let R : ℝ := max Mx 0 + 1
  let C9 := ‖((EuclideanSpace.equiv (Fin 9) ℝ).symm : (Fin 9 → ℝ) →L[ℝ] State)‖
  obtain ⟨hclamp_bd, hclamp_id, hclamp_lip⟩ := clampState_props (by positivity : 0 ≤ R)
  obtain ⟨L, hL_nn, hL_lip⟩ := exists_lipschitz_stateRHS_closedBall p dMax (max (C9 * R) R)
  have hball_cl (x : State) :
      clampState R x ∈ Metric.closedBall (0 : State) (max (C9 * R) R) :=
    Metric.mem_closedBall.mpr
      (by rw [dist_zero_right]; exact (hclamp_bd x).trans (le_max_left _ _))
  have hball_R {x : State} (hx : ‖x‖ ≤ R) :
      x ∈ Metric.closedBall (0 : State) (max (C9 * R) R) :=
    Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hx.trans (le_max_right _ _))
  let Mf : ℝ := L * R + ‖stateRHS p 0 0‖
  have hMf_nn : 0 ≤ Mf := by dsimp only [Mf, R]; positivity
  have hMf : ∀ t ∈ Icc 0 T, ∀ u ∈ controlBox dMax, ‖stateRHS p (xOpt t) u‖ ≤ Mf :=
    fun t ht u hu ↦ by
    have hxR : ‖xOpt t‖ ≤ R := by have := hMx t ht; dsimp only [R]; linarith [le_max_left Mx 0]
    have h0R : ‖(0 : State)‖ ≤ R := by rw [norm_zero]; dsimp only [R]; positivity
    have hlip := hL_lip u hu (xOpt t) (hball_R hxR) 0 (hball_R h0R)
    rw [sub_zero, stateRHS_zero_eq] at hlip
    have htri := norm_le_norm_sub_add (stateRHS p (xOpt t) u) (stateRHS p 0 0)
    dsimp only [Mf]; nlinarith
  let Kx : ℝ := 2 * Mf * Real.exp (L * C9 * T)
  have hKx_nn : 0 ≤ Kx := by dsimp only [Kx]; positivity
  have hH0_int : IntervalIntegrable
      (fun t ↦ hamiltonian w p (xOpt t) (dOpt t) (lamOpt t)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (integrableOn_hamiltonian w p hxOpt_cont hdOpt hlamOpt_cont)
  have hIoo_ae : ∀ᵐ τ ∂volume.restrict (Icc 0 T), τ ∈ Ioo 0 T := by
    rw [ae_restrict_iff' measurableSet_Icc, eventually_iff_exists_mem]
    refine ⟨(Icc 0 T \ Ioo 0 T)ᶜ, ?_, fun t ht hIcc ↦ by_contra fun hn ↦ ht ⟨hIcc, hn⟩⟩
    rw [compl_mem_ae_iff, Icc_sdiff_Ioo_same hT]
    exact measure_union_null Real.volume_singleton Real.volume_singleton
  filter_upwards [ae_restrict_of_ae hH0_int.ae_hasDerivAt_integral, hIoo_ae] with τ hτ_leb hτ v hv
  have hτ_deriv := hτ_leb (uIcc_of_le hT ▸ Ioo_subset_Icc_self hτ) 0 left_mem_uIcc
  have hex_needle (ε : ℝ) (hε_pos : 0 < ε) (hε_τ : ε < τ) :
      ∃ x_ε : ℝ → State, ContinuousOn x_ε (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, x_ε t = x0 +
          ∫ s in (0 : ℝ)..t, stateRHS p (clampState R (x_ε s)) (needleCtrl dOpt τ ε v s)) ∧
        (∀ t ∈ Icc 0 T, ‖x_ε t - xOpt t‖ ≤ Kx * ε) := by
    have hu_ε := needleCtrl_mem_admissibleControls (τ := τ) (ε := ε) hdOpt hv
    obtain ⟨_, huε_box⟩ := mem_admissibleControls_iff.mp hu_ε
    have hf_car : ODE.IsCaratheodoryLipschitzOn
        (fun t x ↦ stateRHS p (clampState R x) (needleCtrl dOpt τ ε v t)) 0 T
        (fun _ ↦ L * C9) := by
      refine ⟨hT, integrableOn_const (hs := measure_Icc_lt_top.ne),
        Eventually.of_forall fun _ ↦ mul_nonneg hL_nn (norm_nonneg _),
        fun _ ↦ (integrableOn_stateRHS p continuousOn_const hu_ε).aestronglyMeasurable,
        integrableOn_stateRHS p continuousOn_const hu_ε, ?_⟩
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht x y
      exact ((hL_lip _ (huε_box t ht) _ (hball_cl x) _ (hball_cl y)).trans
        (mul_le_mul_of_nonneg_left (hclamp_lip x y) hL_nn)).trans_eq (mul_assoc _ _ _).symm
    refine ⟨hf_car.forwardSol x0, hf_car.continuousOn_forwardSol x0,
      hf_car.forwardSol_eq_add_intervalIntegral x0, fun t ht ↦ ?_⟩
    have hxOpt_cl : ∀ s ∈ Icc 0 T, clampState R (xOpt s) = xOpt s := fun s hs ↦
      hclamp_id (xOpt s) (by have := hMx s hs; dsimp only [R]; linarith [le_max_left Mx 0])
    have hgron := ODE.norm_sub_le_of_eq_add_intervalIntegral
      (f₂ := fun s y ↦ stateRHS p y (dOpt s)) hf_car
      (hf_car.continuousOn_forwardSol x0) hxOpt_cont (integrableOn_stateRHS p hxOpt_cont hdOpt)
      (fun r hr ↦ by rw [hf_car.forwardSol_initial]; exact
        hf_car.forwardSol_eq_add_intervalIntegral x0 r hr)
      (fun r hr ↦ by rw [hxOpt.initial hT]; exact hxOpt_sol r hr) t ht
    rw [hf_car.forwardSol_initial, hxOpt.initial hT, sub_self, norm_zero, zero_add] at hgron
    have hdiff_int := ((hf_car.integrableOn_comp hxOpt_cont).sub
      (integrableOn_stateRHS p hxOpt_cont hdOpt)).norm
    have hii_all := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hdiff_int
    let G0 : ℝ → Control → ℝ := fun s u ↦ ‖stateRHS p (clampState R (xOpt s)) u -
      stateRHS p (xOpt s) (dOpt s)‖
    have hG0_eq : ∀ s ∈ Icc 0 T, G0 s (needleCtrl dOpt τ ε v s) - G0 s (dOpt s) =
        G0 s (needleCtrl dOpt τ ε v s) := fun s hs ↦ by
      dsimp only [G0]; rw [hxOpt_cl s hs, sub_self, norm_zero, sub_zero]
    have hii_G0 : IntervalIntegrable (fun s ↦ G0 s (needleCtrl dOpt τ ε v s) - G0 s (dOpt s))
        volume 0 T :=
      hii_all.congr fun s hs ↦ (hG0_eq s (uIcc_of_le hT ▸ uIoc_subset_uIcc hs)).symm
    have hrem_T : (∫ s in (0 : ℝ)..t, G0 s (needleCtrl dOpt τ ε v s)) ≤ 2 * Mf * ε := by
      have hτε_le : τ - ε ≤ τ := by linarith
      have hτε_Icc : τ - ε ∈ Icc 0 T := ⟨by linarith, by linarith [hτ.2]⟩
      calc (∫ s in (0 : ℝ)..t, G0 s (needleCtrl dOpt τ ε v s))
        _ = ∫ s in (0 : ℝ)..t,
              ‖((fun r ↦ stateRHS p (clampState R (xOpt r)) (needleCtrl dOpt τ ε v r)) -
                fun r ↦ stateRHS p (xOpt r) (dOpt r)) s‖ := rfl
        _ ≤ ∫ s in (0 : ℝ)..T,
              ‖((fun r ↦ stateRHS p (clampState R (xOpt r)) (needleCtrl dOpt τ ε v r)) -
                fun r ↦ stateRHS p (xOpt r) (dOpt r)) s‖ :=
            intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
              (Eventually.of_forall fun _ ↦ norm_nonneg _) hii_all
        _ = ∫ s in (0 : ℝ)..T, (G0 s (needleCtrl dOpt τ ε v s) - G0 s (dOpt s)) :=
            intervalIntegral.integral_congr fun s hs ↦ by
              rw [hG0_eq s (uIcc_of_le hT ▸ hs)]; rfl
        _ = ∫ s in (τ - ε)..τ, (G0 s v - G0 s (dOpt s)) :=
            intervalIntegral_needleCtrl_sub hT hτ hε_pos hε_τ hii_G0
        _ ≤ ∫ _ in (τ - ε)..τ, 2 * Mf := by
            refine intervalIntegral.integral_mono_on hτε_le
              ((hii_G0.mono_set (uIcc_subset_uIcc (uIcc_of_le hT ▸ hτε_Icc)
                (uIcc_of_le hT ▸ Ioo_subset_Icc_self hτ))).congr_ae
                (ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦ by
                  dsimp only; rw [needleCtrl_of_mem (uIoc_of_le hτε_le ▸ hs)]))
              intervalIntegrable_const fun s hs ↦ ?_
            have hs_Icc : s ∈ Icc 0 T := ⟨hτε_Icc.1.trans hs.1, hs.2.trans hτ.2.le⟩
            dsimp only [G0]; rw [hxOpt_cl s hs_Icc, sub_self, norm_zero, sub_zero]
            exact (norm_sub_le _ _).trans (by
              linarith [hMf s hs_Icc v hv,
                hMf s hs_Icc _ ((mem_admissibleControls_iff.mp hdOpt).2 s hs_Icc)])
        _ = 2 * Mf * ε := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hexp_le : Real.exp (∫ s in (0 : ℝ)..t, L * C9) ≤ Real.exp (L * C9 * T) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      exact Real.exp_le_exp.mpr (by nlinarith [ht.2, mul_nonneg hL_nn (norm_nonneg
        ((EuclideanSpace.equiv (Fin 9) ℝ).symm : (Fin 9 → ℝ) →L[ℝ] State))])
    exact hgron.trans ((mul_le_mul hrem_T hexp_le (Real.exp_nonneg _)
      (by positivity)).trans_eq (by dsimp only [Kx]; ring))
  let Hv : ℝ → ℝ := fun t ↦ hamiltonian w p (xOpt t) v (lamOpt t)
  have hHv_cont : ContinuousOn Hv (Icc 0 T) := by
    have heq : Hv = fun t ↦ (xOpt t idxI + xOpt t idxB + runningCost w 0 v) +
        ∑ j : Fin 9, lamOpt t j * stateRHS p (xOpt t) v j := by
      ext t; dsimp only [Hv]; rw [hamiltonian_eq_sum]
      congr 1; simp only [runningCost_apply, PiLp.zero_apply]; ring
    rw [heq]
    have hx_j (j : Fin 9) : ContinuousOn (fun t ↦ xOpt t j) (Icc 0 T) :=
      (EuclideanSpace.proj j : State →L[ℝ] ℝ).continuous.comp_continuousOn hxOpt_cont
    have hf_c (j : Fin 9) : ContinuousOn (fun t ↦ stateRHS p (xOpt t) v j) (Icc 0 T) :=
      ((EuclideanSpace.proj j : State →L[ℝ] ℝ).continuous.comp
        (continuous_stateRHS_state p v)).comp_continuousOn hxOpt_cont
    have hsum_c : ContinuousOn (fun t ↦ ∑ j : Fin 9, lamOpt t j * stateRHS p (xOpt t) v j)
        (Icc 0 T) := by
      have hfn : (fun t ↦ ∑ j : Fin 9, lamOpt t j * stateRHS p (xOpt t) v j) =
          ∑ j : Fin 9, fun t ↦ lamOpt t j * stateRHS p (xOpt t) v j := by ext t; simp
      rw [hfn]
      exact Finset.sum_induction _ (fun f : ℝ → ℝ ↦ ContinuousOn f (Icc 0 T))
        (fun _ _ hf hg ↦ hf.add hg) continuousOn_const fun j _ ↦
        ((EuclideanSpace.proj j : State →L[ℝ] ℝ).continuous.comp_continuousOn hlamOpt_cont).mul
          (hf_c j)
    exact (((hx_j idxI).add (hx_j idxB)).add continuousOn_const).add hsum_c
  have hHv_int : IntervalIntegrable Hv volume 0 T := hHv_cont.intervalIntegrable_of_Icc hT
  have hHv_deriv : HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, Hv s) (Hv τ) τ :=
    intervalIntegral.integral_hasDerivAt_right
      (hHv_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hT ▸ Ioo_subset_Icc_self hτ)))
      ((hHv_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo τ hτ)
      (hHv_cont.continuousAt (Icc_mem_nhds hτ.1 hτ.2))
  have hlim_base : Tendsto
      (fun ε : ℝ ↦ ε⁻¹ * ∫ s in (τ - ε)..τ,
        (hamiltonian w p (xOpt s) v (lamOpt s) - hamiltonian w p (xOpt s) (dOpt s) (lamOpt s)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (hamiltonian w p (xOpt τ) v (lamOpt τ) -
        hamiltonian w p (xOpt τ) (dOpt τ) (lamOpt τ))) := by
    refine ((tendsto_inv_mul_integral_Ioc hT hHv_int hτ hHv_deriv).sub
      (tendsto_inv_mul_integral_Ioc hT hH0_int hτ hτ_deriv)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hτ.1] with ε hε
    have hτε_Icc : τ - ε ∈ Icc 0 T := ⟨by linarith [hε.2], by linarith [hε.1, hτ.2]⟩
    have hsub_u := uIcc_subset_uIcc (uIcc_of_le hT ▸ hτε_Icc)
      (uIcc_of_le hT ▸ Ioo_subset_Icc_self hτ)
    rw [← mul_sub, intervalIntegral.integral_sub (hHv_int.mono_set hsub_u)
      (hH0_int.mono_set hsub_u)]
  let εMax : ℝ := min τ ((min 1 δ) / (Kx + 1))
  have hεMax_pos : 0 < εMax := lt_min hτ.1 (div_pos (lt_min zero_lt_one hδ_pos) (by positivity))
  let C_err : ℝ := 2 * max Ml 0 * L * Kx + |p.beta| * (2 * max Ml 0) * T * Kx ^ 2
  have herr_tend : Tendsto (fun ε : ℝ ↦ C_err * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [id_eq, mul_zero] using
      (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).const_mul C_err
  have hineq_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 ≤ (ε⁻¹ * ∫ s in (τ - ε)..τ,
        (hamiltonian w p (xOpt s) v (lamOpt s) - hamiltonian w p (xOpt s) (dOpt s) (lamOpt s))) +
        C_err * ε := by
    filter_upwards [Ioo_mem_nhdsGT hεMax_pos] with ε hε
    have hε_pos : 0 < ε := hε.1
    have hε_τ : ε < τ := hε.2.trans_le (min_le_left _ _)
    have hτε_le : τ - ε ≤ τ := by linarith
    have hKxε_lt : Kx * ε ≤ min 1 δ := by
      have h2 := (lt_div_iff₀ (by positivity : 0 < Kx + 1)).mp (hε.2.trans_le (min_le_right _ _))
      nlinarith [lt_min zero_lt_one hδ_pos]
    obtain ⟨x_ε, hxε_cont, hxε_cl_sol, hxε_bd⟩ := hex_needle ε hε_pos hε_τ
    have hxε_R : ∀ s ∈ Icc 0 T, ‖x_ε s‖ ≤ R := fun s hs ↦ by
      have h1 : ‖x_ε s‖ ≤ ‖xOpt s‖ + ‖x_ε s - xOpt s‖ := by
        simpa only [norm_sub_rev] using norm_le_norm_add_norm_sub' (x_ε s) (xOpt s)
      have h2 := (hxε_bd s hs).trans (hKxε_lt.trans (min_le_left 1 δ))
      have h3 := (hMx s hs).trans (le_max_left Mx 0)
      dsimp only [R]; linarith
    have hxε_st : IsStateTrajectory p T x0 (needleCtrl dOpt τ ε v) x_ε :=
      (isStateTrajectory_iff _ _ _ _ _).mpr ⟨hxε_cont, fun t ht ↦ by
        rw [hxε_cl_sol t ht]; congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [hclamp_id (x_ε s) (hxε_R s ⟨(uIcc_of_le ht.1 ▸ hs).1,
          (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩)]⟩
    have hu_ε := needleCtrl_mem_admissibleControls (τ := τ) (ε := ε) hdOpt hv
    have hJ_nn : 0 ≤ costFunctional w T x_ε (needleCtrl dOpt τ ε v) -
        costFunctional w T xOpt dOpt :=
      sub_nonneg.mpr (hmin_loc _ hu_ε x_ε hxε_st fun t ht ↦
        (hxε_bd t ht).trans (hKxε_lt.trans (min_le_right 1 δ)))
    have hdecomp := costFunctional_sub_eq_ham_integral (w := w) hT hdOpt hxOpt hu_ε hxε_st hlamOpt
    have hq_cont : ContinuousOn (fun t ↦
        p.beta * (lamOpt t idxI - lamOpt t idxS) * (x_ε t idxS - xOpt t idxS) *
          (x_ε t idxB - xOpt t idxB)) (Icc 0 T) := by
      have hc (f : ℝ → State) (hf : ContinuousOn f (Icc 0 T)) (j : Fin 9) :
          ContinuousOn (fun t ↦ f t j) (Icc 0 T) :=
        (EuclideanSpace.proj j : State →L[ℝ] ℝ).continuous.comp_continuousOn hf
      exact (((((hc lamOpt hlamOpt_cont idxI).sub (hc lamOpt hlamOpt_cont idxS)).const_mul
        p.beta).mul ((hc x_ε hxε_cont idxS).sub (hc xOpt hxOpt_cont idxS))).mul
        ((hc x_ε hxε_cont idxB).sub (hc xOpt hxOpt_cont idxB)))
    have hHε_int : IntervalIntegrable (fun t ↦
        hamiltonian w p (x_ε t) (needleCtrl dOpt τ ε v t) (lamOpt t) -
          hamiltonian w p (x_ε t) (dOpt t) (lamOpt t)) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
        ((integrableOn_hamiltonian w p hxε_cont hu_ε hlamOpt_cont).sub
          (integrableOn_hamiltonian w p hxε_cont hdOpt hlamOpt_cont))
    rw [intervalIntegral.integral_add hHε_int (hq_cont.intervalIntegrable_of_Icc hT),
      intervalIntegral_needleCtrl_sub (G := fun s u ↦ hamiltonian w p (x_ε s) u (lamOpt s))
        hT hτ hε_pos hε_τ hHε_int] at hdecomp
    have hτε_Icc : τ - ε ∈ Icc 0 T := ⟨by linarith, by linarith [hτ.2]⟩
    have hτ_Icc : τ ∈ Icc 0 T := Ioo_subset_Icc_self hτ
    have hsub_u := uIcc_subset_uIcc (uIcc_of_le hT ▸ hτε_Icc) (uIcc_of_le hT ▸ hτ_Icc)
    have hH0_diff_iv := (hHv_int.mono_set hsub_u).sub (hH0_int.mono_set hsub_u)
    have hHε_v_iv : IntervalIntegrable (fun s ↦
        hamiltonian w p (x_ε s) v (lamOpt s) - hamiltonian w p (x_ε s) (dOpt s) (lamOpt s))
        volume (τ - ε) τ := by
      refine (hHε_int.mono_set hsub_u).congr_ae
        (ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦ by
          dsimp only; rw [needleCtrl_of_mem (uIoc_of_le hτε_le ▸ hs)])
    have herr1 : (∫ s in (τ - ε)..τ,
        (hamiltonian w p (x_ε s) v (lamOpt s) - hamiltonian w p (x_ε s) (dOpt s) (lamOpt s))) -
        (∫ s in (τ - ε)..τ,
          (hamiltonian w p (xOpt s) v (lamOpt s) - hamiltonian w p (xOpt s) (dOpt s) (lamOpt s))) ≤
        (2 * max Ml 0 * L * Kx) * ε ^ 2 := by
      rw [← intervalIntegral.integral_sub hHε_v_iv hH0_diff_iv]
      refine (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le ?_)
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := 2 * max Ml 0 * L * (Kx * ε)) fun s hs ↦ ?_).trans_eq
        (by rw [sub_sub_cancel, abs_of_pos hε_pos]; ring)
      rw [uIoc_of_le hτε_le] at hs
      have hs_Icc : s ∈ Icc 0 T := ⟨hτε_Icc.1.trans hs.1.le, hs.2.trans hτ_Icc.2⟩
      have halg : (hamiltonian w p (x_ε s) v (lamOpt s) -
          hamiltonian w p (x_ε s) (dOpt s) (lamOpt s)) -
          (hamiltonian w p (xOpt s) v (lamOpt s) - hamiltonian w p (xOpt s) (dOpt s) (lamOpt s)) =
          inner ℝ (lamOpt s) ((stateRHS p (x_ε s) v - stateRHS p (xOpt s) v) -
            (stateRHS p (x_ε s) (dOpt s) - stateRHS p (xOpt s) (dOpt s))) := by
        simp only [hamiltonian_apply, runningCost_apply, inner_sub_right]; ring
      rw [halg, Real.norm_eq_abs]
      have hl_s : ‖lamOpt s‖ ≤ max Ml 0 := (hMl s hs_Icc).trans (le_max_left Ml 0)
      have hxOpt_R : ‖xOpt s‖ ≤ R := by
        have := hMx s hs_Icc; dsimp only [R]; linarith [le_max_left Mx 0]
      have hf_v := hL_lip v hv _ (hball_R (hxε_R s hs_Icc)) _ (hball_R hxOpt_R)
      have hf_u := hL_lip (dOpt s) ((mem_admissibleControls_iff.mp hdOpt).2 s hs_Icc)
        _ (hball_R (hxε_R s hs_Icc)) _ (hball_R hxOpt_R)
      have hsum_f : ‖(stateRHS p (x_ε s) v - stateRHS p (xOpt s) v) -
          (stateRHS p (x_ε s) (dOpt s) - stateRHS p (xOpt s) (dOpt s))‖ ≤
          2 * L * (Kx * ε) :=
        (norm_sub_le _ _).trans ((add_le_add hf_v hf_u).trans (by nlinarith [hxε_bd s hs_Icc]))
      exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul hl_s hsum_f (norm_nonneg _) (le_max_right Ml 0)).trans_eq (by ring))
    have herr2 : (∫ t in (0 : ℝ)..T,
        p.beta * (lamOpt t idxI - lamOpt t idxS) * (x_ε t idxS - xOpt t idxS) *
          (x_ε t idxB - xOpt t idxB)) ≤
        (|p.beta| * (2 * max Ml 0) * T * Kx ^ 2) * ε ^ 2 := by
      refine (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le ?_)
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := |p.beta| * (2 * max Ml 0) * (Kx * ε) ^ 2) fun t ht ↦ ?_).trans_eq
        (by rw [sub_zero, abs_of_pos hT_pos]; ring)
      have ht_Icc : t ∈ Icc 0 T := Ioc_subset_Icc_self (uIoc_of_le hT ▸ ht)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
      have hl_j (j : Fin 9) : |lamOpt t j| ≤ max Ml 0 := by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le (lamOpt t) j).trans ((hMl t ht_Icc).trans (le_max_left _ _))
      have hl_diff : |lamOpt t idxI - lamOpt t idxS| ≤ 2 * max Ml 0 := by
        linarith [abs_sub (lamOpt t idxI) (lamOpt t idxS), hl_j idxI, hl_j idxS]
      have hx_j (j : Fin 9) : |x_ε t j - xOpt t j| ≤ Kx * ε := by
        rw [← Real.norm_eq_abs, ← PiLp.sub_apply]
        exact (PiLp.norm_apply_le (x_ε t - xOpt t) j).trans (hxε_bd t ht_Icc)
      exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hl_diff (abs_nonneg _))
        (hx_j idxS) (abs_nonneg _) (by positivity)) (hx_j idxB) (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    have htot_le : costFunctional w T x_ε (needleCtrl dOpt τ ε v) -
        costFunctional w T xOpt dOpt ≤
        (∫ s in (τ - ε)..τ,
          (hamiltonian w p (xOpt s) v (lamOpt s) - hamiltonian w p (xOpt s) (dOpt s) (lamOpt s))) +
          C_err * ε ^ 2 := by rw [hdecomp]; dsimp only [C_err]; linarith
    have hmul_nn := mul_nonneg (inv_nonneg.mpr hε_pos.le) (hJ_nn.trans htot_le)
    rw [mul_add, sq, mul_left_comm ε⁻¹ C_err, ← mul_assoc ε⁻¹ ε ε,
      inv_mul_cancel₀ hε_pos.ne', one_mul] at hmul_nn
    exact hmul_nn
  have hlim_sum := hlim_base.add herr_tend; rw [add_zero] at hlim_sum
  linarith [ge_of_tendsto hlim_sum hineq_ev]

/-- **Pontryagin Minimum Principle in normal form (unconstrained optimal process):**
for every unconstrained optimal state-control pair `(xOpt, dOpt)` on `[0, T]` (`0 ≤ T`), there
exists a backward Carathéodory co-state trajectory `lamOpt` (`lamOpt T = 0`) along which `dOpt t`
minimizes the Pontryagin Hamiltonian over `controlBox dMax` for almost every `t ∈ [0, T]`. -/
theorem pontryagin_minimum_principle {p : LepraParams} {w : CostWeights} {T : ℝ}
    {dMax : Control} {x0 : State} {xOpt : ℝ → State} {dOpt : ℝ → Control}
    (hT : 0 ≤ T) (hOpt : IsOptimalProcess p w T dMax x0 xOpt dOpt) :
    ∃ lamOpt : ℝ → State, IsCostateTrajectory p T xOpt dOpt lamOpt ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ v ∈ controlBox dMax,
        hamiltonian w p (xOpt t) (dOpt t) (lamOpt t) ≤
          hamiltonian w p (xOpt t) v (lamOpt t) := by
  obtain ⟨hdOpt, hxOpt, hmin⟩ := (isOptimalProcess_iff _ _ _ _ _ _ _).mp hOpt
  exact pontryagin_of_local_optimality hT hdOpt hxOpt
    ⟨1, zero_lt_one, fun dCtrl hd xTraj hx _ ↦ hmin dCtrl hd xTraj hx⟩

/-- **Pontryagin Minimum Principle in normal form (interior state-constrained optimal process):**
for every state-constrained optimal process `(xOpt, dOpt)` on `[0, T]` (`0 ≤ T`) whose population
compartments `(S, I, B)` remain strictly positive on `[0, T]`, there exists a backward Carathéodory
co-state trajectory `lamOpt` (`lamOpt T = 0`) along which `dOpt t` minimizes the Pontryagin
Hamiltonian over `controlBox dMax` for almost every `t ∈ [0, T]`. -/
theorem pontryagin_minimum_principle_stateConstrained_interior
    {p : LepraParams} {w : CostWeights} {T : ℝ} {dMax : Control} {x0 : State}
    {xOpt : ℝ → State} {dOpt : ℝ → Control}
    (hT : 0 ≤ T) (hOpt : IsStateConstrainedOptimalProcess p w T dMax x0 xOpt dOpt)
    (hint : ∀ t ∈ Icc 0 T, 0 < xOpt t idxS ∧ 0 < xOpt t idxI ∧ 0 < xOpt t idxB) :
    ∃ lamOpt : ℝ → State, IsCostateTrajectory p T xOpt dOpt lamOpt ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ v ∈ controlBox dMax,
        hamiltonian w p (xOpt t) (dOpt t) (lamOpt t) ≤
          hamiltonian w p (xOpt t) v (lamOpt t) := by
  obtain ⟨hdOpt, hxOpt, _, hmin⟩ := (isStateConstrainedOptimalProcess_iff _ _ _ _ _ _ _).mp hOpt
  have hx_cont := ((isStateTrajectory_iff _ _ _ _ _).mp hxOpt).1
  let mPop : ℝ → ℝ := fun t ↦ min (xOpt t idxS) (min (xOpt t idxI) (xOpt t idxB))
  have hm_cont : ContinuousOn mPop (Icc 0 T) :=
    ContinuousOn.inf
      ((EuclideanSpace.proj idxS : State →L[ℝ] ℝ).continuous.comp_continuousOn hx_cont)
      (ContinuousOn.inf
        ((EuclideanSpace.proj idxI : State →L[ℝ] ℝ).continuous.comp_continuousOn hx_cont)
        ((EuclideanSpace.proj idxB : State →L[ℝ] ℝ).continuous.comp_continuousOn hx_cont))
  obtain ⟨t0, ht0, ht0_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT) hm_cont
  have hδ_pos : 0 < mPop t0 :=
    lt_min (hint t0 ht0).1 (lt_min (hint t0 ht0).2.1 (hint t0 ht0).2.2)
  refine pontryagin_of_local_optimality hT hdOpt hxOpt ⟨mPop t0, hδ_pos, fun dCtrl hd xTraj hx hbd ↦
    hmin dCtrl hd xTraj hx ((isNonnegPopTrajectory_iff _ _).mpr fun t ht ↦ ?_)⟩
  have hm_le : mPop t0 ≤ mPop t := ht0_min ht
  have hcoord (j : Fin 9) : |xTraj t j - xOpt t j| ≤ mPop t0 := by
    rw [← Real.norm_eq_abs, ← PiLp.sub_apply]
    exact (PiLp.norm_apply_le (xTraj t - xOpt t) j).trans (hbd t ht)
  have hS : mPop t0 ≤ xOpt t idxS := hm_le.trans (min_le_left _ _)
  have hI : mPop t0 ≤ xOpt t idxI := hm_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hB : mPop t0 ≤ xOpt t idxB := hm_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨by linarith [(abs_le.mp (hcoord idxS)).1],
    by linarith [(abs_le.mp (hcoord idxI)).1],
    by linarith [(abs_le.mp (hcoord idxB)).1]⟩

end Papers.arxiv_2306_01427
