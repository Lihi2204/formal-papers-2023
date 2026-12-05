module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Rouleux, "Tunneling for a
   semi-classical magnetic Schr\"odinger operator with symmetries", arXiv:2310.08190 (v1),
   https://arxiv.org/abs/2310.08190. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Weighted
public import Papers.arxiv_2310_08190.Defs
public import Papers.arxiv_2310_08190.Example9
public import Papers.arxiv_2310_08190.Proposition3Counterexample

import PaperLib.Analysis.HarmonicAnalysis.CliffordAnalysis.BallGaussGreen
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic
import Papers.arxiv_2310_08190.AgmonIdentities
import Papers.arxiv_2310_08190.LavineOCarroll

/-!
# Irreparable Disproof of Proposition 3

This module proves standing-hypothesis non-vacuity and irreparably refutes Proposition 3
(`\label{7}`, `JPCS_QTS12_Rouleux.tex`, lines 312–322) of Michel Rouleux, *Tunneling for a
semi-classical magnetic Schrödinger operator with symmetries* (`arXiv:2310.08190v1`), verified
under standard Lean axioms.

* **Magnetic ground state on the unit disk**: `prop3_uA_groundState` proves that `(6, prop3UA)`
  is the normalized non-degenerate Dirichlet ground state of $P_A = (-i\nabla - A)^2 + \|x\|^2$ on
  $B(0, 1) \subset \mathbb{R}^2$ for `prop3A`.
* **Non-vacuity & refutations**: `prop3_standing_hypotheses_nonvacuous` witnesses all standing
  hypotheses of Section 2.4 jointly (including Eq. `(8)` and matching boundary weights on
  $\partial B(0, 1/2)$), while `proposition3_disproof`, `proposition3_disproof_even_under_eq8`,
  and `proposition3_disproof_real_weight` refute Eq. `(7)` in general, when Eq. `(8)` holds
  everywhere, and for purely real constant weights $\Phi_R = \Phi_I = 0$ at $\mu = 2$.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_08190

open Filter MeasureTheory Metric Set PaperLib.MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

private abbrev R2 := EuclideanSpace ℝ (Fin 2)
private abbrev ej (j : Fin 2) : R2 := EuclideanSpace.single j 1
private abbrev pR (j : Fin 2) : R2 →L[ℝ] ℝ := EuclideanSpace.proj j

section CounterexampleVerification

private def prop3Chi (x : R2) : ℝ := (8 * Real.pi : ℝ) * ‖x‖ ^ 2

private lemma prop3Chi_contDiff : ContDiff ℝ ∞ prop3Chi :=
  contDiff_const.mul (contDiff_norm_sq ℝ)

private lemma prop3A_eq_gradient : prop3A = gradient prop3Chi := by
  ext x j
  have hfd : HasFDerivAt prop3Chi ((16 * Real.pi : ℝ) • innerSL ℝ x) x :=
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (8 * Real.pi)).congr_fderiv
      (by ext z; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring)
  rw [gradient, hfd.fderiv, map_smul,
    show innerSL ℝ x = InnerProductSpace.toDual ℝ R2 x from rfl,
    (InnerProductSpace.toDual ℝ R2).symm_apply_apply, prop3A_apply]

private lemma prop3A_lin : prop3A = (16 * Real.pi : ℝ) • ContinuousLinearMap.id ℝ R2 := by
  ext x j; simp [prop3A_apply]

private lemma prop3UA_eq_gauge (x : R2) :
    prop3UA x =
      Complex.exp (Complex.I * ((1 * prop3Chi x / 1 : ℝ) : ℂ)) * (prop3U0 x : ℂ) := by
  rw [prop3UA_apply, prop3WavePhase_apply, prop3Chi]
  simp only [one_mul, div_one]; push_cast; ring

/-- For $M = B(0, 1) \subset \mathbb{R}^2$, `(6, prop3UA)` is a normalized non-degenerate
Dirichlet ground state of $P_A = (-i\nabla - A)^2 + \|x\|^2$ for `prop3A` at $h = \mu = 1$. -/
theorem prop3_uA_groundState :
    IsNormalizedDirichletGroundState (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) 1 1
      prop3A example9V 6 prop3UA := by
  have hg0 := prop3_u0_groundState
  rw [isNormalizedDirichletGroundState_iff] at hg0 ⊢
  rcases hg0 with ⟨_, _, _, hu0_eig, hu0_var⟩
  have hwave_cd : ContDiff ℝ ∞ prop3WavePhase := by
    rw [prop3WavePhase_def]
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_norm_sq ℝ))).const_smul
      Complex.I).cexp
  have hua_cd : ContDiff ℝ ∞ prop3UA := by
    rw [prop3UA_def]; exact (Complex.ofRealCLM.contDiff.comp prop3U0_contDiff).mul hwave_cd
  have hnorm_pt : ∀ x : R2, ‖prop3UA x‖ ^ 2 = ‖(prop3U0 x : ℂ)‖ ^ 2 := fun x ↦ by
    rw [prop3UA_apply, norm_mul, prop3WavePhase_apply, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  refine ⟨⟨univ, isOpen_univ, subset_univ _, hua_cd.contDiffOn.of_le (by simp)⟩,
    fun x hx ↦ by rw [prop3UA_apply, prop3U0_zero hx, Complex.ofReal_zero, zero_mul],
    by simpa only [hnorm_pt] using prop3U0_norm_sq_integral, fun x hx ↦ ?_,
    fun w hw_reg hw_bdry hw_norm ↦ ?_⟩
  · have hu0_at : ContDiffAt ℝ 2 (fun y : R2 ↦ (prop3U0 y : ℂ)) x :=
      (Complex.ofRealCLM.contDiff.comp prop3U0_contDiff).contDiffAt.of_le (by simp)
    have heq := exact_gauge_zero_decay (h := 1) (μ := 1) (lam := 6) one_ne_zero isOpen_univ
      example9V (prop3Chi_contDiff.contDiffOn.of_le (by simp)) prop3A_eq_gradient (mem_univ x)
      hu0_at
    have hua_fn : prop3UA = fun y ↦
        Complex.exp (Complex.I * ((1 * prop3Chi y / 1 : ℝ) : ℂ)) * (prop3U0 y : ℂ) :=
      funext prop3UA_eq_gauge
    rw [hua_fn, heq.2]
    exact hu0_eig x hx
  · rcases hw_reg with ⟨Uw, hUw, hsub, hw⟩
    have hsub_cl : closedBall (0 : R2) 1 ⊆ Uw := by
      rwa [← closure_ball (0 : R2) one_ne_zero]
    let gp_inv : R2 → ℂ := fun y ↦ Complex.exp (Complex.I * (((-prop3Chi y) : ℝ) : ℂ))
    let w0 : R2 → ℂ := fun y ↦ gp_inv y * w y
    have hgp_cd : ContDiff ℝ ∞ gp_inv :=
      (((Complex.ofRealCLM.contDiff.comp prop3Chi_contDiff.neg).const_smul Complex.I)).cexp
    have hw0_cd : ContDiffOn ℝ 2 w0 Uw := ((hgp_cd.of_le (by simp)).contDiffOn).mul hw
    have hw0_bdry : ∀ x ∈ frontier (ball (0 : R2) 1), w0 x = 0 := fun x hx ↦ by
      simp [w0, hw_bdry x hx]
    have hgp_norm : ∀ x : R2, ‖gp_inv x‖ = 1 := fun x ↦ by
      dsimp only [gp_inv]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    have hw0_norm_pt : ∀ x : R2, ‖w0 x‖ ^ 2 = ‖w x‖ ^ 2 := fun x ↦ by
      dsimp only [w0]; rw [norm_mul, hgp_norm, one_mul]
    have hw0_norm : ∫ x in ball (0 : R2) 1, ‖w0 x‖ ^ 2 = 1 := by
      simpa only [hw0_norm_pt] using hw_norm
    have hw_eq : w = fun y ↦
        Complex.exp (Complex.I * ((1 * prop3Chi y / 1 : ℝ) : ℂ)) * w0 y := by
      ext y; dsimp only [w0, gp_inv]
      rw [← mul_assoc, ← Complex.exp_add, show Complex.I * ((1 * prop3Chi y / 1 : ℝ) : ℂ) +
        Complex.I * ((-prop3Chi y : ℝ) : ℂ) = 0 by push_cast; ring, Complex.exp_zero, one_mul]
    have hsch_pt : ∀ x ∈ ball (0 : R2) 1,
        (magSchrodingerOp 1 1 prop3A example9V w x * starRingEnd ℂ (w x)).re =
          (magSchrodingerOp 1 1 0 example9V w0 x * starRingEnd ℂ (w0 x)).re := by
      intro x hx
      have hw0_at := hw0_cd.contDiffAt (hUw.mem_nhds (hsub_cl (ball_subset_closedBall hx)))
      have hgt := magSchrodingerOp_gauge_transform (h := 1) (μ := 1) one_ne_zero example9V
        (prop3Chi_contDiff.contDiffAt.of_le (by simp)) hw0_at (contDiffAt_const (c := (0 : R2)))
      rw [show (fun y ↦ (0 : R2) + gradient prop3Chi y) = prop3A from
          by ext y j; simp [prop3A_eq_gradient],
        ← hw_eq, show (fun _ : R2 ↦ (0 : R2)) = (0 : R2 → R2) from rfl] at hgt
      rw [hgt, congrFun hw_eq x, map_mul, ← Complex.exp_conj]
      have he1 : Complex.exp (Complex.I * ((1 * prop3Chi x / 1 : ℝ) : ℂ)) *
          Complex.exp (starRingEnd ℂ (Complex.I * ((1 * prop3Chi x / 1 : ℝ) : ℂ))) = 1 := by
        rw [← Complex.exp_add]; simp
      rw [show Complex.exp (Complex.I * ((1 * prop3Chi x / 1 : ℝ) : ℂ)) *
          magSchrodingerOp 1 1 0 example9V w0 x *
          (Complex.exp (starRingEnd ℂ (Complex.I * ((1 * prop3Chi x / 1 : ℝ) : ℂ))) *
            starRingEnd ℂ (w0 x)) =
          (Complex.exp (Complex.I * ((1 * prop3Chi x / 1 : ℝ) : ℂ)) *
            Complex.exp (starRingEnd ℂ (Complex.I * ((1 * prop3Chi x / 1 : ℝ) : ℂ)))) *
          (magSchrodingerOp 1 1 0 example9V w0 x * starRingEnd ℂ (w0 x)) by ring,
        he1, one_mul]
    have hint_eq : ∫ x in ball (0 : R2) 1,
          (magSchrodingerOp 1 1 prop3A example9V w x * starRingEnd ℂ (w x)).re =
        ∫ x in ball (0 : R2) 1,
          (magSchrodingerOp 1 1 0 example9V w0 x * starRingEnd ℂ (w0 x)).re :=
      setIntegral_congr_fun measurableSet_ball hsch_pt
    obtain ⟨hineq, huniq⟩ := hu0_var w0 ⟨Uw, hUw, hsub, hw0_cd⟩ hw0_bdry hw0_norm
    rw [← hint_eq] at hineq huniq
    refine ⟨hineq, fun heq ↦ ?_⟩
    obtain ⟨c, hc⟩ := huniq heq
    refine ⟨c, fun x hx ↦ ?_⟩
    rw [congrFun hw_eq x, hc x hx, prop3UA_eq_gauge]; ring

private lemma prop3_solves_eq8 (x : R2) :
    ⟪quantumCurrent prop3WavePhase x, (2 : ℝ) • gradient prop3PhaseI x - prop3A x⟫_ℝ = 0 := by
  have hg1 : gradient prop3PhaseI x = (8 * Real.pi : ℝ) • x := by
    have hfd : HasFDerivAt prop3PhaseI ((8 * Real.pi : ℝ) • innerSL ℝ x) x := by
      rw [prop3PhaseI_def]
      exact ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (4 * Real.pi)).congr_fderiv
        (by ext z; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring)
    rw [gradient, hfd.fderiv, map_smul,
      show innerSL ℝ x = InnerProductSpace.toDual ℝ R2 x from rfl,
      (InnerProductSpace.toDual ℝ R2).symm_apply_apply]
  rw [hg1, prop3A_apply, smul_smul, show (2 : ℝ) * (8 * Real.pi) = 16 * Real.pi by ring,
    sub_self, inner_zero_right]

private lemma prop3_integral_pos :
    0 < ∫ x in Metric.ball (0 : R2) (1 / 2), prop3U0 x ^ 2 * ‖prop3A x‖ ^ 2 := by
  let p : R2 := ej 0
  let p0 : R2 := (1 / 4 : ℝ) • p
  have hp_norm : ‖p‖ = 1 := by simp [p, ej, PiLp.norm_single]
  have hp0_norm : ‖p0‖ = 1 / 4 := by
    dsimp only [p0]; rw [norm_smul, hp_norm, mul_one, Real.norm_of_nonneg (by norm_num)]
  have hball_sub : ball p0 (1 / 8) ⊆ ball (0 : R2) (1 / 2) := fun y hy ↦ by
    rw [mem_ball_zero_iff]; rw [mem_ball, dist_eq_norm] at hy
    have htri := norm_add_le (y - p0) p0; rw [sub_add_cancel] at htri; linarith
  have hc : Continuous fun x : R2 ↦ prop3U0 x ^ 2 * ‖prop3A x‖ ^ 2 := by
    have hA_cont : Continuous prop3A := by
      rw [prop3A_lin]; exact ((16 * Real.pi : ℝ) • ContinuousLinearMap.id ℝ R2).continuous
    exact (prop3U0_contDiff.continuous.pow 2).mul (hA_cont.norm.pow 2)
  have hint : IntegrableOn (fun x : R2 ↦ prop3U0 x ^ 2 * ‖prop3A x‖ ^ 2)
      (ball (0 : R2) (1 / 2)) volume :=
    (hc.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : R2) (1 / 2))).mono_set ball_subset_closedBall
  let c0 : ℝ := (prop3U0NormConst * ((3 / 4 : ℝ) * Real.exp (-1 / 8))) ^ 2 *
    (2 * Real.pi) ^ 2
  have hc0 : 0 < c0 := by have := prop3U0NormConst_pos; positivity
  have hpt : ∀ x ∈ ball p0 (1 / 8), c0 ≤ prop3U0 x ^ 2 * ‖prop3A x‖ ^ 2 := fun x hx ↦ by
    rw [mem_ball, dist_eq_norm] at hx
    have hx_lt : ‖x‖ < 1 / 2 := mem_ball_zero_iff.mp (hball_sub hx)
    have hx_gt : 1 / 8 < ‖x‖ := by
      have htri := norm_add_le (p0 - x) x
      rw [sub_add_cancel, norm_sub_rev] at htri; linarith
    have hu0 : prop3U0NormConst * ((3 / 4 : ℝ) * Real.exp (-1 / 8)) ≤ prop3U0 x := by
      rw [prop3U0_apply]
      refine mul_le_mul_of_nonneg_left (mul_le_mul (by nlinarith [norm_nonneg x])
        (Real.exp_le_exp.mpr (by nlinarith [norm_nonneg x])) (Real.exp_pos _).le
        (by nlinarith [norm_nonneg x])) prop3U0NormConst_pos.le
    have hA : 2 * Real.pi ≤ ‖prop3A x‖ := by
      rw [prop3A_apply, norm_smul, Real.norm_of_nonneg (by have := Real.pi_pos; positivity)]
      nlinarith [Real.pi_pos]
    have hu0_nn : 0 ≤ prop3U0NormConst * ((3 / 4 : ℝ) * Real.exp (-1 / 8)) :=
      mul_nonneg prop3U0NormConst_pos.le (by positivity)
    have hA_nn : 0 ≤ 2 * Real.pi := by have := Real.pi_pos; positivity
    exact mul_le_mul ((sq_le_sq₀ hu0_nn (hu0_nn.trans hu0)).mpr hu0)
      ((sq_le_sq₀ hA_nn (hA_nn.trans hA)).mpr hA) (sq_nonneg _) (sq_nonneg _)
  have hlt_top : volume (ball p0 (1 / 8)) < ⊤ := measure_ball_lt_top
  have hvol_pos : 0 < volume.real (ball p0 (1 / 8)) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num)).ne' hlt_top.ne
  have hle1 : volume.real (ball p0 (1 / 8)) * c0 ≤
      ∫ x in ball p0 (1 / 8), prop3U0 x ^ 2 * ‖prop3A x‖ ^ 2 := by
    have hcon := setIntegral_mono_on (integrableOn_const hlt_top.ne)
      (hint.mono_set hball_sub) measurableSet_ball hpt
    rwa [setIntegral_const, smul_eq_mul] at hcon
  have hle2 : ∫ x in ball p0 (1 / 8), prop3U0 x ^ 2 * ‖prop3A x‖ ^ 2 ≤
      ∫ x in ball (0 : R2) (1 / 2), prop3U0 x ^ 2 * ‖prop3A x‖ ^ 2 :=
    setIntegral_mono_set hint (ae_of_all _ fun _ ↦ by positivity)
      (Eventually.of_forall hball_sub)
  exact lt_of_lt_of_le (mul_pos hvol_pos hc0) (hle1.trans hle2)

private lemma prop3_fderiv_wavePhase (x : R2) (j : Fin 2) :
    fderiv ℝ prop3WavePhase x (ej j) =
      Complex.I * (prop3A x j : ℂ) * prop3WavePhase x := by
  have harg : HasFDerivAt (fun y : R2 ↦ 8 * Real.pi * ‖y‖ ^ 2)
      ((16 * Real.pi : ℝ) • innerSL ℝ x) x :=
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (8 * Real.pi)).congr_fderiv
      (by ext z; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring)
  have hexp : HasFDerivAt prop3WavePhase
      (prop3WavePhase x •
        (Complex.I • (Complex.ofRealCLM.comp ((16 * Real.pi : ℝ) • innerSL ℝ x)))) x := by
    rw [prop3WavePhase_def]
    exact (Complex.hasDerivAt_exp _).comp_hasFDerivAt x
      ((Complex.ofRealCLM.hasFDerivAt.comp x harg).const_mul Complex.I)
  rw [hexp.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul,
    innerSL_apply_apply, EuclideanSpace.inner_single_right, conj_trivial, prop3A_apply,
    PiLp.smul_apply]
  push_cast; ring

private lemma prop3_repaired_zero_rhs :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 (1 / 2)
    let D := ballGaussGreenBundle 2 0 (1 / 2)
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ (prop3U0 x)⁻¹ • gradient prop3U0 x
    (1 : ℝ) ^ 2 * ∫ x in frontier Ω, Real.exp (2 * (0 : R2 → ℝ) x / 1) *
        (starRingEnd ℂ (prop3UA x) * fderiv ℝ prop3UA x (D.outwardNormal x)).re ∂D.boundaryMeasure -
      (1 : ℝ) ^ 2 * ∫ x in frontier Ω, Real.exp (2 * (0 : R2 → ℝ) x / 1) * ‖prop3UA x‖ ^ 2 *
        ⟪f x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure = 0 := by
  intro Ω D f
  simp only [Pi.zero_apply]
  have hD := isGaussGreenBoundaryDomain_ball (n := 2) (by norm_num) (0 : R2) (R := (1 / 2 : ℝ))
    (by norm_num)
  have hA_cd : ContDiffOn ℝ 1 prop3A (ball (0 : R2) 1) := by
    rw [prop3A_lin]
    exact ((16 * Real.pi : ℝ) • ContinuousLinearMap.id ℝ R2).contDiff.contDiffOn
  have hV_cont : ContinuousOn example9V (ball (0 : R2) 1) := by
    rw [example9V_def]
    exact (contDiff_norm_sq ℝ : ContDiff ℝ ∞ fun x : R2 ↦ ‖x‖ ^ 2).continuous.continuousOn
  have hwave_cd2 : ContDiffOn ℝ 2 prop3WavePhase (ball (0 : R2) 1) := by
    rw [prop3WavePhase_def]
    exact (((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_norm_sq ℝ))).const_smul
      Complex.I).cexp).contDiffOn
  have hrep := weighted_lavine_ocarroll_repaired hD isOpen_ball isBounded_ball
    (isOpen_ball : IsOpen (ball (0 : R2) 1))
    (by rw [closure_ball (0 : R2) (by norm_num)]; exact closedBall_subset_ball (by norm_num))
    one_ne_zero 1 6 6 hA_cd hV_cont (prop3U0_contDiff.contDiffOn.of_le (by simp))
    (fun x hx ↦ (prop3U0_pos hx).ne') (fun x _ ↦ prop3U0_eigen 0 x)
    hwave_cd2 (fun x _ ↦ prop3UA_apply x)
    (fun x hx ↦ (isNormalizedDirichletGroundState_iff.mp prop3_uA_groundState).2.2.2.1 x
      (ball_subset_ball (by norm_num) hx))
    (LipschitzWith.const (0 : ℝ)).lipschitzOnWith
  have hrep' := hrep
  dsimp only at hrep'
  rw [← hrep']
  have ht1 : (∫ x in Ω, Real.exp (2 * 0 / 1) * prop3U0 x ^ 2 *
        ∑ j : Fin 2, ‖((1 : ℝ) : ℂ) * fderiv ℝ prop3WavePhase x (ej j) +
          (gradient (fun _ : R2 ↦ (0 : ℝ)) x j : ℂ) * prop3WavePhase x‖ ^ 2) =
      ∫ x in Ω, prop3U0 x ^ 2 * ‖prop3A x‖ ^ 2 := by
    refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
    simp only [mul_zero, zero_div, Real.exp_zero, one_mul, Complex.ofReal_one,
      gradient_fun_const, PiLp.zero_apply, Complex.ofReal_zero, zero_mul, add_zero]
    congr 1
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [prop3_fderiv_wavePhase, norm_mul, norm_mul, Complex.norm_I, one_mul, prop3WavePhase_apply,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  have ht2 : (∫ x in Ω, Real.exp (2 * 0 / 1) * prop3U0 x ^ 2 *
        (-‖gradient (fun _ : R2 ↦ (0 : ℝ)) x‖ ^ 2 + 1 ^ 2 * ‖prop3A x‖ ^ 2 - 6 + 6) *
          ‖prop3WavePhase x‖ ^ 2) =
      ∫ x in Ω, prop3U0 x ^ 2 * ‖prop3A x‖ ^ 2 := by
    refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
    rw [prop3WavePhase_apply, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    simp
  have ht3 : (1 : ℝ) * 1 * ∫ x in Ω, Real.exp (2 * 0 / 1) * prop3U0 x ^ 2 *
        ⟪quantumCurrent prop3WavePhase x, prop3A x⟫_ℝ =
      2 * ∫ x in Ω, prop3U0 x ^ 2 * ‖prop3A x‖ ^ 2 := by
    rw [one_mul, one_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
    have hp := quantumCurrent_polar (r := fun _ ↦ (1 : ℝ))
      (θ := prop3Chi) (u := prop3WavePhase) (x := x)
      (funext fun y ↦ by rw [prop3WavePhase_apply, prop3Chi]; simp)
      (differentiableAt_const (1 : ℝ)) (prop3Chi_contDiff.differentiable (by simp) x)
    have hgrad2 : gradient (fun y ↦ 2 * prop3Chi y) x = (2 : ℝ) • prop3A x := by
      have hfd : HasFDerivAt (fun y : R2 ↦ 2 * prop3Chi y) ((32 * Real.pi : ℝ) • innerSL ℝ x) x :=
        (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul
          (16 * Real.pi)).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ by dsimp only [prop3Chi]; ring)).congr_fderiv
          (by ext z; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
            Nat.cast_ofNat]; ring)
      rw [gradient, hfd.fderiv, map_smul,
        show innerSL ℝ x = InnerProductSpace.toDual ℝ R2 x from rfl,
        (InnerProductSpace.toDual ℝ R2).symm_apply_apply, prop3A_apply, smul_smul]
      congr 1; ring
    have hnorm1 : ‖prop3WavePhase x‖ ^ 2 = 1 := by
      rw [prop3WavePhase_apply, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_pow]
    rw [hp, hnorm1, one_smul, hgrad2, real_inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [mul_zero, zero_div, Real.exp_zero, one_mul]; ring
  rw [ht1, ht2, ht3]; ring

private lemma prop3_standing_witness_props :
    let M : Set R2 := Metric.ball 0 1
    let Ω : Set R2 := Metric.ball 0 (1 / 2)
    let D := ballGaussGreenBundle 2 0 (1 / 2)
    let V : R2 → ℝ := example9V
    let A : R2 → R2 := prop3A
    let x₀ : R2 := 0
    let h : ℝ := 1
    let μ : ℝ := 1
    let lam₀ : ℝ := 6
    let lam_A : ℝ := 6
    let u₀ : R2 → ℝ := prop3U0
    let v : R2 → ℂ := prop3WavePhase
    let u_A : R2 → ℂ := prop3UA
    let Φ_R : R2 → ℝ := 0
    let Φ_I : R2 → ℝ := prop3PhaseI
    TauCeti.PDE.IsSmoothBoundedDomain M ∧ IsConnected M ∧ Convex ℝ M ∧
      TauCeti.PDE.IsSmoothBoundedDomain Ω ∧ IsGaussGreenBoundaryDomain Ω D ∧
      IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Convex ℝ Ω ∧ Ω.Nonempty ∧ closure Ω ⊆ M ∧
      0 < h ∧ ContDiff ℝ ∞ V ∧ ContDiff ℝ ∞ A ∧
      IsNonDegenerateWell Set.univ V x₀ ∧
      IsNonDegenerateMagneticWell Set.univ V A μ x₀ ∧
      IsNormalizedDirichletGroundState M h μ 0 V lam₀ (fun x ↦ (u₀ x : ℂ)) ∧
      (∀ x ∈ M, 0 < u₀ x) ∧
      IsNormalizedDirichletGroundState M h μ A V lam_A u_A ∧
      ContDiff ℝ ∞ v ∧ (∀ x, ‖v x‖ = 1) ∧ (∀ x, u_A x = (u₀ x : ℂ) * v x) ∧
      ContDiff ℝ ∞ Φ_R ∧ ContDiff ℝ ∞ Φ_I ∧
      (∃ K_R : ℝ≥0, LipschitzOnWith K_R Φ_R (closure Ω)) ∧
      (∃ K_I : ℝ≥0, LipschitzOnWith K_I Φ_I (closure Ω)) ∧
      SolvesCurrentPhaseOrthogonality M A v Φ_I ∧
      (∀ x ∈ frontier Ω, Complex.exp (2 * ((Φ_R x : ℂ) + Complex.I * (Φ_I x : ℂ)) / (h : ℂ)) =
        (Real.exp (2 * Φ_R x / h) : ℂ)) := by
  have hPhiI_cd : ContDiff ℝ ∞ prop3PhaseI := by
    rw [prop3PhaseI_def]; exact contDiff_const.mul (contDiff_norm_sq ℝ)
  have hPhiI_lip :
      ∃ K_I : ℝ≥0, LipschitzOnWith K_I prop3PhaseI (closure (ball (0 : R2) (1 / 2))) := by
    have hcl : closure (ball (0 : R2) (1 / 2)) = closedBall 0 (1 / 2) :=
      closure_ball 0 (by norm_num)
    rw [hcl]
    refine ⟨‖(8 * Real.pi : ℝ)‖₊,
      (convex_closedBall (0 : R2) (1 / 2)).lipschitzOnWith_of_nnNorm_fderiv_le
        (fun x _ ↦ hPhiI_cd.differentiable (by simp) x) fun x hx ↦ ?_⟩
    have hfd : HasFDerivAt prop3PhaseI ((8 * Real.pi : ℝ) • innerSL ℝ x) x := by
      rw [prop3PhaseI_def]
      exact ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (4 * Real.pi)).congr_fderiv
        (by ext z; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
          Nat.cast_ofNat]; ring)
    rw [hfd.fderiv, ← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, norm_smul, Real.norm_eq_abs]
    have hx1 : ‖x‖ ≤ 1 := (mem_closedBall_zero_iff.mp hx).trans (by norm_num)
    have h_in : ‖innerSL ℝ x‖ ≤ ‖x‖ :=
      (innerSL ℝ x).opNorm_le_bound (norm_nonneg x) fun z ↦ by
        rw [innerSL_apply_apply]; exact norm_inner_le_norm x z
    calc |8 * Real.pi| * ‖innerSL ℝ x‖
        ≤ |8 * Real.pi| * ‖x‖ := mul_le_mul_of_nonneg_left h_in (abs_nonneg _)
      _ ≤ |8 * Real.pi| * 1 := mul_le_mul_of_nonneg_left hx1 (abs_nonneg _)
      _ = ‖(8 * Real.pi : ℝ)‖ := by rw [mul_one, Real.norm_eq_abs]
  have hV_cd : ContDiff ℝ ∞ example9V := by
    simpa only [example9V_def] using (contDiff_norm_sq ℝ : ContDiff ℝ ∞ fun x : R2 ↦ ‖x‖ ^ 2)
  have hA_cd : ContDiff ℝ ∞ prop3A := by
    rw [prop3A_lin]; exact ((16 * Real.pi : ℝ) • ContinuousLinearMap.id ℝ R2).contDiff
  have hA_well : IsNonDegenerateMagneticWell Set.univ example9V prop3A 1 0 := by
    rw [prop3A_lin]
    exact example9V_isNonDegenerateMagneticWell_of_linear
      ((16 * Real.pi : ℝ) • ContinuousLinearMap.id ℝ R2) 1
  have hwave_cd : ContDiff ℝ ∞ prop3WavePhase := by
    rw [prop3WavePhase_def]
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_norm_sq ℝ))).const_smul
      Complex.I).cexp
  refine ⟨TauCeti.PDE.isSmoothBoundedDomain_ball 0 zero_lt_one,
    (TauCeti.PDE.isSmoothConnectedDomain_ball (0 : R2) zero_lt_one).isConnected, convex_ball 0 1,
    TauCeti.PDE.isSmoothBoundedDomain_ball 0 (by norm_num),
    isGaussGreenBoundaryDomain_ball (by norm_num) 0 (by norm_num),
    isOpen_ball, isBounded_ball, convex_ball 0 (1 / 2), ⟨0, mem_ball_self (by norm_num)⟩,
    by rw [closure_ball 0 (by norm_num)]; exact closedBall_subset_ball (by norm_num),
    one_pos, hV_cd, hA_cd, example9V_well, hA_well, prop3_u0_groundState,
    fun x hx ↦ prop3U0_pos hx, prop3_uA_groundState, hwave_cd,
    fun x ↦ by rw [prop3WavePhase_apply, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I],
    prop3UA_apply, contDiff_const, hPhiI_cd,
    ⟨0, (LipschitzWith.const (0 : ℝ)).lipschitzOnWith⟩, hPhiI_lip,
    solvesCurrentPhaseOrthogonality_iff.mpr fun x _ ↦ prop3_solves_eq8 x, fun x hx ↦ ?_⟩
  rw [frontier_ball 0 (by norm_num), mem_sphere_zero_iff_norm] at hx
  simp only [Pi.zero_apply, Complex.ofReal_zero, zero_add, prop3PhaseI_apply, hx, one_div,
    Complex.ofReal_one]
  rw [show 2 * (Complex.I * ((4 * Real.pi * ((2 : ℝ)⁻¹) ^ 2 : ℝ) : ℂ)) / (1 : ℂ) =
      2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_two_pi_mul_I]
  simp

/-- Non-vacuity of all standing hypotheses of Proposition 3 (`\label{7}`, `JPCS_QTS12_Rouleux.tex`,
lines 312–322): $M = B(0, 1)$, $\Omega = B(0, 1/2)$, $V(x) = \|x\|^2$, $A(x) = 16\pi x$,
$(6, u_0)$ and $(6, u_A)$ satisfy every geometric, well, Dirichlet ground-state, Lipschitz
phase, current-phase orthogonality (Eq. `(8)`), and matching boundary-weight hypothesis
jointly. -/
theorem prop3_standing_hypotheses_nonvacuous :
    ∃ (M Ω : Set (EuclideanSpace ℝ (Fin 2))) (D : GaussGreenBundle 2)
      (V : EuclideanSpace ℝ (Fin 2) → ℝ)
      (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x₀ : EuclideanSpace ℝ (Fin 2))
      (h μ lam₀ lam_A : ℝ) (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (v u_A : EuclideanSpace ℝ (Fin 2) → ℂ)
      (Φ_R Φ_I : EuclideanSpace ℝ (Fin 2) → ℝ),
      TauCeti.PDE.IsSmoothBoundedDomain M ∧ IsConnected M ∧ Convex ℝ M ∧
      TauCeti.PDE.IsSmoothBoundedDomain Ω ∧ IsGaussGreenBoundaryDomain Ω D ∧
      IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Convex ℝ Ω ∧ Ω.Nonempty ∧ closure Ω ⊆ M ∧
      0 < h ∧ ContDiff ℝ ∞ V ∧ ContDiff ℝ ∞ A ∧
      IsNonDegenerateWell Set.univ V x₀ ∧
      IsNonDegenerateMagneticWell Set.univ V A μ x₀ ∧
      IsNormalizedDirichletGroundState M h μ 0 V lam₀ (fun x ↦ (u₀ x : ℂ)) ∧
      (∀ x ∈ M, 0 < u₀ x) ∧
      IsNormalizedDirichletGroundState M h μ A V lam_A u_A ∧
      ContDiff ℝ ∞ v ∧ (∀ x, ‖v x‖ = 1) ∧ (∀ x, u_A x = (u₀ x : ℂ) * v x) ∧
      ContDiff ℝ ∞ Φ_R ∧ ContDiff ℝ ∞ Φ_I ∧
      (∃ K_R : ℝ≥0, LipschitzOnWith K_R Φ_R (closure Ω)) ∧
      (∃ K_I : ℝ≥0, LipschitzOnWith K_I Φ_I (closure Ω)) ∧
      SolvesCurrentPhaseOrthogonality M A v Φ_I ∧
      (∀ x ∈ frontier Ω, Complex.exp (2 * ((Φ_R x : ℂ) + Complex.I * (Φ_I x : ℂ)) / (h : ℂ)) =
        (Real.exp (2 * Φ_R x / h) : ℂ)) :=
  ⟨Metric.ball 0 1, Metric.ball 0 (1 / 2), ballGaussGreenBundle 2 0 (1 / 2),
    example9V, prop3A, 0, 1, 1, 6, 6, prop3U0, prop3WavePhase, prop3UA, 0, prop3PhaseI,
    prop3_standing_witness_props⟩

private lemma gradient_fun_zero (x : R2) : gradient (0 : R2 → ℝ) x = 0 := by
  simp [gradient]

private lemma prop3_kin_lhs_eq :
    (∫ x in ball (0 : R2) (1 / 2), Real.exp (2 * (0 : R2 → ℝ) x / 1) * prop3U0 x ^ 2 *
      ∑ j : Fin 2, ‖((1 : ℝ) : ℂ) * fderiv ℝ prop3WavePhase x (EuclideanSpace.single j 1) +
        (gradient (0 : R2 → ℝ) x j : ℂ) * prop3WavePhase x‖ ^ 2) =
    ∫ x in ball (0 : R2) (1 / 2), prop3U0 x ^ 2 * ‖prop3A x‖ ^ 2 := by
  refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
  simp only [Pi.zero_apply, mul_zero, zero_div, Real.exp_zero, one_mul, Complex.ofReal_one,
    gradient_fun_zero, PiLp.zero_apply, Complex.ofReal_zero, zero_mul, add_zero]
  congr 1; rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [prop3_fderiv_wavePhase, norm_mul, norm_mul, Complex.norm_I, one_mul, prop3WavePhase_apply,
    mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

private lemma prop3_bdry_re_eq (Φ_I : R2 → ℝ)
    (hmatch : ∀ x ∈ frontier (ball (0 : R2) (1 / 2)),
      Complex.exp (2 * (((0 : R2 → ℝ) x : ℂ) + Complex.I * (Φ_I x : ℂ)) / ((1 : ℝ) : ℂ)) =
        (Real.exp (2 * (0 : R2 → ℝ) x / 1) : ℂ)) :
    (∫ x in frontier (ball (0 : R2) (1 / 2)),
      Complex.exp (2 * (((0 : R2 → ℝ) x : ℂ) + Complex.I * (Φ_I x : ℂ)) / ((1 : ℝ) : ℂ)) *
        starRingEnd ℂ (prop3UA x) * fderiv ℝ prop3UA x
          ((ballGaussGreenBundle 2 0 (1 / 2)).outwardNormal x)
      ∂(ballGaussGreenBundle 2 0 (1 / 2)).boundaryMeasure).re =
    ∫ x in frontier (ball (0 : R2) (1 / 2)),
      Real.exp (2 * (0 : R2 → ℝ) x / 1) *
        (starRingEnd ℂ (prop3UA x) * fderiv ℝ prop3UA x
          ((ballGaussGreenBundle 2 0 (1 / 2)).outwardNormal x)).re
      ∂(ballGaussGreenBundle 2 0 (1 / 2)).boundaryMeasure := by
  have hD := isGaussGreenBoundaryDomain_ball (n := 2) (by norm_num) (0 : R2) (R := (1 / 2 : ℝ))
    (by norm_num)
  have hwave_cd : ContDiff ℝ ∞ prop3WavePhase := by
    rw [prop3WavePhase_def]
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_norm_sq ℝ))).const_smul
      Complex.I).cexp
  have hua_cd : ContDiff ℝ ∞ prop3UA := by
    rw [prop3UA_def]; exact (Complex.ofRealCLM.contDiff.comp prop3U0_contDiff).mul hwave_cd
  have hint_re : IntegrableOn (fun x ↦ ((Real.exp (2 * (0 : R2 → ℝ) x / 1) : ℝ) : ℂ) *
        (starRingEnd ℂ (prop3UA x) * fderiv ℝ prop3UA x
          ((ballGaussGreenBundle 2 0 (1 / 2)).outwardNormal x)))
      (frontier (ball (0 : R2) (1 / 2)))
      (ballGaussGreenBundle 2 0 (1 / 2)).boundaryMeasure := by
    rcases isGaussGreenBoundaryDomain_iff.mp hD with ⟨_, _, _, hfin, _, hmeas_ν, hunit_ν, _⟩
    have : IsFiniteMeasure (ballGaussGreenBundle 2 0 (1 / 2)).boundaryMeasure := hfin
    have hfr : IsCompact (frontier (ball (0 : R2) (1 / 2))) :=
      (isBounded_ball (x := (0 : R2)) (r := 1 / 2)).isCompact_closure.of_isClosed_subset
        isClosed_frontier frontier_subset_closure
    have hc1 : IntegrableOn (fun x ↦ ((Real.exp (2 * (0 : R2 → ℝ) x / 1) : ℝ) : ℂ) *
          starRingEnd ℂ (prop3UA x))
        (frontier (ball (0 : R2) (1 / 2))) (ballGaussGreenBundle 2 0 (1 / 2)).boundaryMeasure := by
      have hcexp : ContinuousOn (fun x : R2 ↦ ((Real.exp (2 * (0 : R2 → ℝ) x / 1) : ℝ) : ℂ))
          (frontier (ball (0 : R2) (1 / 2))) := by
        simp only [Pi.zero_apply, mul_zero, zero_div]; exact continuousOn_const
      exact (hcexp.mul (Complex.conjCLE.continuous.comp_continuousOn
        hua_cd.continuous.continuousOn)).integrableOn_compact hfr
    obtain ⟨B, hB⟩ := hfr.exists_bound_of_continuousOn
      (hua_cd.continuous_fderiv (by simp)).continuousOn
    let M2 : ℝ := max B 0
    have hB2 : ∀ x ∈ frontier (ball (0 : R2) (1 / 2)), ‖fderiv ℝ prop3UA x‖ ≤ M2 :=
      fun x hx ↦ (hB x hx).trans (le_max_left _ _)
    have hm_fd := ((hua_cd.continuous_fderiv (by simp)).aestronglyMeasurable
      (μ := (ballGaussGreenBundle 2 0 (1 / 2)).boundaryMeasure)).restrict
        (s := frontier (ball (0 : R2) (1 / 2)))
    have hm_ν := (hmeas_ν.aestronglyMeasurable
      (μ := (ballGaussGreenBundle 2 0 (1 / 2)).boundaryMeasure)).restrict
        (s := frontier (ball (0 : R2) (1 / 2)))
    have hm_ev : AEStronglyMeasurable (fun x ↦ fderiv ℝ prop3UA x
          ((ballGaussGreenBundle 2 0 (1 / 2)).outwardNormal x))
        ((ballGaussGreenBundle 2 0 (1 / 2)).boundaryMeasure.restrict
          (frontier (ball (0 : R2) (1 / 2)))) := by
      have hvec : ∀ v : R2, v = ∑ j : Fin 2, v j • ej j := fun v ↦ by
        ext i; fin_cases i <;> simp [ej]
      rw [show (fun x ↦ fderiv ℝ prop3UA x
            ((ballGaussGreenBundle 2 0 (1 / 2)).outwardNormal x)) = fun x ↦ ∑ j : Fin 2,
          ((ballGaussGreenBundle 2 0 (1 / 2)).outwardNormal x j : ℝ) •
            fderiv ℝ prop3UA x (ej j) by
        ext x; conv_lhs => rw [hvec ((ballGaussGreenBundle 2 0 (1 / 2)).outwardNormal x), map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ map_smul (fderiv ℝ prop3UA x) _ _]
      exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        ((pR j).continuous.comp_aestronglyMeasurable hm_ν).smul
          ((ContinuousLinearMap.apply ℝ ℂ (ej j)).continuous.comp_aestronglyMeasurable hm_fd)
    refine (hc1.mul_bdd (c := M2) hm_ev ?_).congr (Eventually.of_forall fun _ ↦ mul_assoc _ _ _)
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hxfr
    exact ((fderiv ℝ prop3UA x).le_opNorm _).trans
      (by rw [hunit_ν x hxfr, mul_one]; exact hB2 x hxfr)
  have hcongr : EqOn (fun x ↦ Complex.exp (2 * (((0 : R2 → ℝ) x : ℂ) +
          Complex.I * (Φ_I x : ℂ)) / ((1 : ℝ) : ℂ)) * starRingEnd ℂ (prop3UA x) *
        fderiv ℝ prop3UA x ((ballGaussGreenBundle 2 0 (1 / 2)).outwardNormal x))
      (fun x ↦ ((Real.exp (2 * (0 : R2 → ℝ) x / 1) : ℝ) : ℂ) *
        (starRingEnd ℂ (prop3UA x) * fderiv ℝ prop3UA x
          ((ballGaussGreenBundle 2 0 (1 / 2)).outwardNormal x)))
      (frontier (ball (0 : R2) (1 / 2))) := fun x hx ↦ by
    dsimp only; rw [hmatch x hx, mul_assoc]
  rw [setIntegral_congr_fun isClosed_frontier.measurableSet hcongr]
  have hc := Complex.reCLM.integral_comp_comm hint_re
  dsimp only [Complex.reCLM_apply] at hc
  rw [← hc]
  exact setIntegral_congr_fun isClosed_frontier.measurableSet fun x _ ↦ by
    rw [Complex.re_ofReal_mul]

/-- **Public irreparable disproof of Proposition 3 (`\label{7}`, `JPCS_QTS12_Rouleux.tex`,
lines 312–322) even under Eq. `(8)`**: retaining all standing geometric, smoothness, well,
normalized Dirichlet ground-state, $u_0 > 0$, factorization $u_A = u_0 v$, Lipschitz-weight,
global current-phase orthogonality (Eq. `(8)`), and matching boundary-weight hypotheses on
$(M, \Omega)$ in $\mathbb{R}^2$, Eq. `(7)` fails (even at $h = \mu = 1$). -/
theorem proposition3_disproof_even_under_eq8 :
    ¬ (∀ (M Ω : Set (EuclideanSpace ℝ (Fin 2))) (D : GaussGreenBundle 2)
        (V : EuclideanSpace ℝ (Fin 2) → ℝ)
        (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x₀ : EuclideanSpace ℝ (Fin 2))
        (h μ lam₀ lam_A : ℝ) (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
        (v u_A : EuclideanSpace ℝ (Fin 2) → ℂ)
        (Φ_R Φ_I : EuclideanSpace ℝ (Fin 2) → ℝ),
        TauCeti.PDE.IsSmoothBoundedDomain M → IsConnected M → Convex ℝ M →
        TauCeti.PDE.IsSmoothBoundedDomain Ω → IsGaussGreenBoundaryDomain Ω D →
        IsOpen Ω → Bornology.IsBounded Ω → Convex ℝ Ω → Ω.Nonempty → closure Ω ⊆ M →
        0 < h → ContDiff ℝ ∞ V → ContDiff ℝ ∞ A →
        IsNonDegenerateWell Set.univ V x₀ →
        IsNonDegenerateMagneticWell Set.univ V A μ x₀ →
        IsNormalizedDirichletGroundState M h μ 0 V lam₀ (fun x ↦ (u₀ x : ℂ)) →
        (∀ x ∈ M, 0 < u₀ x) →
        IsNormalizedDirichletGroundState M h μ A V lam_A u_A →
        ContDiff ℝ ∞ v → (∀ x, ‖v x‖ = 1) → (∀ x, u_A x = (u₀ x : ℂ) * v x) →
        (∃ K_R : ℝ≥0, LipschitzOnWith K_R Φ_R (closure Ω)) →
        (∃ K_I : ℝ≥0, LipschitzOnWith K_I Φ_I (closure Ω)) →
        SolvesCurrentPhaseOrthogonality M A v Φ_I →
        (∀ x ∈ frontier Ω,
          Complex.exp (2 * ((Φ_R x : ℂ) + Complex.I * (Φ_I x : ℂ)) / (h : ℂ)) =
            (Real.exp (2 * Φ_R x / h) : ℂ)) →
        let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
          fun x ↦ (u₀ x)⁻¹ • gradient u₀ x
        (∫ x in Ω, Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 *
          (∑ j : Fin 2, ‖(h : ℂ) * fderiv ℝ v x (EuclideanSpace.single j 1) +
            (gradient Φ_R x j : ℂ) * v x‖ ^ 2)) +
        (∫ x in Ω, Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 *
          (-‖gradient Φ_R x‖ ^ 2 + ‖A x‖ ^ 2 - lam_A + lam₀) * ‖v x‖ ^ 2) -
        h * ∫ x in Ω, Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 *
          ⟪quantumCurrent v x, (2 : ℝ) • gradient Φ_I x - A x⟫_ℝ =
        h ^ 2 * (∫ x in frontier Ω,
          Complex.exp (2 * ((Φ_R x : ℂ) + Complex.I * (Φ_I x : ℂ)) / (h : ℂ)) *
            starRingEnd ℂ (u_A x) * fderiv ℝ u_A x (D.outwardNormal x) ∂D.boundaryMeasure).re -
        h ^ 2 * ∫ x in frontier Ω, Real.exp (2 * Φ_R x / h) * ‖u_A x‖ ^ 2 *
          ⟪f x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure) := by
  intro hall
  rcases prop3_standing_witness_props with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h14, h15, h16, h17, h18, h19, h20, h21, _, _, h24, h25, h26, h27⟩
  have heq := hall (Metric.ball 0 1) (Metric.ball 0 (1 / 2)) (ballGaussGreenBundle 2 0 (1 / 2))
    example9V prop3A 0 1 1 6 6 prop3U0 prop3WavePhase prop3UA 0 prop3PhaseI
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h24 h25 h26 h27
  dsimp only at heq
  have hl2 : (∫ x in ball (0 : R2) (1 / 2), Real.exp (2 * (0 : R2 → ℝ) x / 1) * prop3U0 x ^ 2 *
        (-‖gradient (0 : R2 → ℝ) x‖ ^ 2 + ‖prop3A x‖ ^ 2 - 6 + 6) *
          ‖prop3WavePhase x‖ ^ 2) =
      ∫ x in ball (0 : R2) (1 / 2), prop3U0 x ^ 2 * ‖prop3A x‖ ^ 2 := by
    refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
    rw [prop3WavePhase_apply, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, gradient_fun_zero]
    simp
  have hl3 : (1 : ℝ) * ∫ x in ball (0 : R2) (1 / 2), Real.exp (2 * (0 : R2 → ℝ) x / 1) *
        prop3U0 x ^ 2 *
        ⟪quantumCurrent prop3WavePhase x, (2 : ℝ) • gradient prop3PhaseI x - prop3A x⟫_ℝ = 0 := by
    rw [one_mul]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by
      rw [prop3_solves_eq8 x, mul_zero]
  rw [prop3_kin_lhs_eq, hl2, hl3, sub_zero, prop3_bdry_re_eq prop3PhaseI h27,
    prop3_repaired_zero_rhs] at heq
  linarith [prop3_integral_pos]

/-- **Public irreparable disproof of Proposition 3 (`\label{7}`, `JPCS_QTS12_Rouleux.tex`,
lines 312–322)**: retaining all standing geometric, smoothness, well, normalized Dirichlet
ground-state, $u_0 > 0$, factorization $u_A = u_0 v$, and Lipschitz-weight hypotheses on
$(M, \Omega)$ in $\mathbb{R}^2$, Eq. `(7)` fails (even at $h = \mu = 1$). -/
theorem proposition3_disproof :
    ¬ (∀ (M Ω : Set (EuclideanSpace ℝ (Fin 2))) (D : GaussGreenBundle 2)
        (V : EuclideanSpace ℝ (Fin 2) → ℝ)
        (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x₀ : EuclideanSpace ℝ (Fin 2))
        (h μ lam₀ lam_A : ℝ) (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
        (v u_A : EuclideanSpace ℝ (Fin 2) → ℂ)
        (Φ_R Φ_I : EuclideanSpace ℝ (Fin 2) → ℝ),
        TauCeti.PDE.IsSmoothBoundedDomain M → IsConnected M → Convex ℝ M →
        TauCeti.PDE.IsSmoothBoundedDomain Ω → IsGaussGreenBoundaryDomain Ω D →
        IsOpen Ω → Bornology.IsBounded Ω → Convex ℝ Ω → Ω.Nonempty → closure Ω ⊆ M →
        0 < h → ContDiff ℝ ∞ V → ContDiff ℝ ∞ A →
        IsNonDegenerateWell Set.univ V x₀ →
        IsNonDegenerateMagneticWell Set.univ V A μ x₀ →
        IsNormalizedDirichletGroundState M h μ 0 V lam₀ (fun x ↦ (u₀ x : ℂ)) →
        (∀ x ∈ M, 0 < u₀ x) →
        IsNormalizedDirichletGroundState M h μ A V lam_A u_A →
        ContDiff ℝ ∞ v → (∀ x, ‖v x‖ = 1) → (∀ x, u_A x = (u₀ x : ℂ) * v x) →
        (∃ K_R : ℝ≥0, LipschitzOnWith K_R Φ_R (closure Ω)) →
        (∃ K_I : ℝ≥0, LipschitzOnWith K_I Φ_I (closure Ω)) →
        let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
          fun x ↦ (u₀ x)⁻¹ • gradient u₀ x
        (∫ x in Ω, Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 *
          (∑ j : Fin 2, ‖(h : ℂ) * fderiv ℝ v x (EuclideanSpace.single j 1) +
            (gradient Φ_R x j : ℂ) * v x‖ ^ 2)) +
        (∫ x in Ω, Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 *
          (-‖gradient Φ_R x‖ ^ 2 + ‖A x‖ ^ 2 - lam_A + lam₀) * ‖v x‖ ^ 2) -
        h * ∫ x in Ω, Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 *
          ⟪quantumCurrent v x, (2 : ℝ) • gradient Φ_I x - A x⟫_ℝ =
        h ^ 2 * (∫ x in frontier Ω,
          Complex.exp (2 * ((Φ_R x : ℂ) + Complex.I * (Φ_I x : ℂ)) / (h : ℂ)) *
            starRingEnd ℂ (u_A x) * fderiv ℝ u_A x (D.outwardNormal x) ∂D.boundaryMeasure).re -
        h ^ 2 * ∫ x in frontier Ω, Real.exp (2 * Φ_R x / h) * ‖u_A x‖ ^ 2 *
          ⟪f x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure) := fun hall ↦
  proposition3_disproof_even_under_eq8 fun M Ω D V A x₀ h μ lam₀ lam_A u₀ v u_A Φ_R Φ_I
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h24 h25 _ _ ↦
    hall M Ω D V A x₀ h μ lam₀ lam_A u₀ v u_A Φ_R Φ_I
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h24 h25

private def prop3AHalf (x : R2) : R2 := (8 * Real.pi : ℝ) • x

/-- **Real-weight disproof of Proposition 3 (`\label{7}`, `JPCS_QTS12_Rouleux.tex`,
lines 312–322)**: even for purely real constant weights $\Phi_R = \Phi_I = 0$ (where
$e^{2\Phi/h} = e^{2\Phi_R/h} = 1$ everywhere), Eq. `(7)` fails at $\mu = 2$ because Eq. `(7)`
omits $\mu^2$ from $|A(x)|^2$ and $\mu$ from the current term $\langle J_v, A \rangle$. -/
theorem proposition3_disproof_real_weight :
    ¬ (∀ (M Ω : Set (EuclideanSpace ℝ (Fin 2))) (D : GaussGreenBundle 2)
        (V : EuclideanSpace ℝ (Fin 2) → ℝ)
        (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x₀ : EuclideanSpace ℝ (Fin 2))
        (h μ lam₀ lam_A : ℝ) (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
        (v u_A : EuclideanSpace ℝ (Fin 2) → ℂ)
        (Φ_R Φ_I : EuclideanSpace ℝ (Fin 2) → ℝ),
        TauCeti.PDE.IsSmoothBoundedDomain M → IsConnected M → Convex ℝ M →
        TauCeti.PDE.IsSmoothBoundedDomain Ω → IsGaussGreenBoundaryDomain Ω D →
        IsOpen Ω → Bornology.IsBounded Ω → Convex ℝ Ω → Ω.Nonempty → closure Ω ⊆ M →
        0 < h → ContDiff ℝ ∞ V → ContDiff ℝ ∞ A →
        IsNonDegenerateWell Set.univ V x₀ →
        IsNonDegenerateMagneticWell Set.univ V A μ x₀ →
        IsNormalizedDirichletGroundState M h μ 0 V lam₀ (fun x ↦ (u₀ x : ℂ)) →
        (∀ x ∈ M, 0 < u₀ x) →
        IsNormalizedDirichletGroundState M h μ A V lam_A u_A →
        ContDiff ℝ ∞ v → (∀ x, ‖v x‖ = 1) → (∀ x, u_A x = (u₀ x : ℂ) * v x) →
        Φ_R = 0 → Φ_I = 0 →
        let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
          fun x ↦ (u₀ x)⁻¹ • gradient u₀ x
        (∫ x in Ω, Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 *
          (∑ j : Fin 2, ‖(h : ℂ) * fderiv ℝ v x (EuclideanSpace.single j 1) +
            (gradient Φ_R x j : ℂ) * v x‖ ^ 2)) +
        (∫ x in Ω, Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 *
          (-‖gradient Φ_R x‖ ^ 2 + ‖A x‖ ^ 2 - lam_A + lam₀) * ‖v x‖ ^ 2) -
        h * ∫ x in Ω, Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 *
          ⟪quantumCurrent v x, (2 : ℝ) • gradient Φ_I x - A x⟫_ℝ =
        h ^ 2 * (∫ x in frontier Ω,
          Complex.exp (2 * ((Φ_R x : ℂ) + Complex.I * (Φ_I x : ℂ)) / (h : ℂ)) *
            starRingEnd ℂ (u_A x) * fderiv ℝ u_A x (D.outwardNormal x) ∂D.boundaryMeasure).re -
        h ^ 2 * ∫ x in frontier Ω, Real.exp (2 * Φ_R x / h) * ‖u_A x‖ ^ 2 *
          ⟪f x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure) := by
  intro hall
  rcases prop3_standing_witness_props with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _,
    h14, _, h16, h17, h18, h19, h20, h21, _, _, _, _, _, _⟩
  have hAhalf_lin : prop3AHalf = (8 * Real.pi : ℝ) • ContinuousLinearMap.id ℝ R2 := rfl
  have hAhalf_cd : ContDiff ℝ ∞ prop3AHalf :=
    ((8 * Real.pi : ℝ) • ContinuousLinearMap.id ℝ R2).contDiff
  have hAhalf_well : IsNonDegenerateMagneticWell Set.univ example9V prop3AHalf 2 0 := by
    rw [hAhalf_lin]
    exact example9V_isNonDegenerateMagneticWell_of_linear
      ((8 * Real.pi : ℝ) • ContinuousLinearMap.id ℝ R2) 2
  have hmm_eq : ∀ w : R2 → ℂ, magMomentum 1 2 prop3AHalf w = magMomentum 1 1 prop3A w := by
    intro w; ext x j
    simp only [magMomentum_apply, WithLp.ofLp_toLp, prop3AHalf, prop3A_apply, PiLp.smul_apply,
      smul_eq_mul]
    push_cast; ring
  have hop_eq : ∀ w : R2 → ℂ,
      magSchrodingerOp 1 2 prop3AHalf example9V w = magSchrodingerOp 1 1 prop3A example9V w := by
    have hc_eq : ∀ y : R2, ∀ j : Fin 2,
        ((2 * prop3AHalf y j : ℝ) : ℂ) = ((1 * prop3A y j : ℝ) : ℂ) := fun y j ↦ by
      simp only [prop3AHalf, prop3A_apply, PiLp.smul_apply, smul_eq_mul]; push_cast; ring
    intro w; ext x
    simp_rw [magSchrodingerOp_apply, hmm_eq, hc_eq]
  have h0op_eq : ∀ w : R2 → ℂ,
      magSchrodingerOp 1 2 0 example9V w = magSchrodingerOp 1 1 0 example9V w := by
    intro w; ext x
    simp only [magSchrodingerOp_apply, magMomentum_apply, Pi.zero_apply, PiLp.zero_apply,
      mul_zero, Complex.ofReal_zero, zero_mul]
  have hu0_gs2 : IsNormalizedDirichletGroundState (Metric.ball 0 1) 1 2 0 example9V 6
      (fun x ↦ (prop3U0 x : ℂ)) := by
    simpa only [isNormalizedDirichletGroundState_iff, h0op_eq] using
      isNormalizedDirichletGroundState_iff.mp h16
  have huA_gs2 : IsNormalizedDirichletGroundState (Metric.ball 0 1) 1 2 prop3AHalf
      example9V 6 prop3UA := by
    simpa only [isNormalizedDirichletGroundState_iff, hop_eq] using
      isNormalizedDirichletGroundState_iff.mp h18
  have heq := hall (Metric.ball 0 1) (Metric.ball 0 (1 / 2)) (ballGaussGreenBundle 2 0 (1 / 2))
    example9V prop3AHalf 0 1 2 6 6 prop3U0 prop3WavePhase prop3UA 0 0
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hAhalf_cd h14 hAhalf_well hu0_gs2 h17 huA_gs2
    h19 h20 h21 rfl rfl
  dsimp only at heq
  have hAhalf_norm : ∀ x : R2, ‖prop3AHalf x‖ ^ 2 = (1 / 4 : ℝ) * ‖prop3A x‖ ^ 2 := fun x ↦ by
    have h2x : prop3A x = (2 : ℝ) • prop3AHalf x := by
      ext j; simp only [prop3A_apply, prop3AHalf, PiLp.smul_apply, smul_eq_mul]; ring
    rw [h2x, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]; norm_num; ring
  have hl2 : (∫ x in ball (0 : R2) (1 / 2), Real.exp (2 * (0 : R2 → ℝ) x / 1) * prop3U0 x ^ 2 *
        (-‖gradient (0 : R2 → ℝ) x‖ ^ 2 + ‖prop3AHalf x‖ ^ 2 - 6 + 6) *
          ‖prop3WavePhase x‖ ^ 2) =
      (1 / 4 : ℝ) * ∫ x in ball (0 : R2) (1 / 2), prop3U0 x ^ 2 * ‖prop3A x‖ ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
    rw [prop3WavePhase_apply, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, hAhalf_norm,
      gradient_fun_zero]
    simp; ring
  have hl3 : (1 : ℝ) * ∫ x in ball (0 : R2) (1 / 2), Real.exp (2 * (0 : R2 → ℝ) x / 1) *
        prop3U0 x ^ 2 *
        ⟪quantumCurrent prop3WavePhase x,
          (2 : ℝ) • gradient (0 : R2 → ℝ) x - prop3AHalf x⟫_ℝ =
      -∫ x in ball (0 : R2) (1 / 2), prop3U0 x ^ 2 * ‖prop3A x‖ ^ 2 := by
    rw [one_mul, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
    have hp := quantumCurrent_polar (r := fun _ ↦ (1 : ℝ))
      (θ := prop3Chi) (u := prop3WavePhase) (x := x)
      (funext fun y ↦ by rw [prop3WavePhase_apply, prop3Chi]; simp)
      (differentiableAt_const (1 : ℝ)) (prop3Chi_contDiff.differentiable (by simp) x)
    have hgrad2 : gradient (fun y ↦ 2 * prop3Chi y) x = (2 : ℝ) • prop3A x := by
      have hfd : HasFDerivAt (fun y : R2 ↦ 2 * prop3Chi y) ((32 * Real.pi : ℝ) • innerSL ℝ x) x :=
        (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul
          (16 * Real.pi)).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ by dsimp only [prop3Chi]; ring)).congr_fderiv
          (by ext z; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
            Nat.cast_ofNat]; ring)
      rw [gradient, hfd.fderiv, map_smul,
        show innerSL ℝ x = InnerProductSpace.toDual ℝ R2 x from rfl,
        (InnerProductSpace.toDual ℝ R2).symm_apply_apply, prop3A_apply, smul_smul]
      congr 1; ring
    have hhalf : prop3AHalf x = (1 / 2 : ℝ) • prop3A x := by
      ext j; simp only [prop3AHalf, prop3A_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hnorm1 : ‖prop3WavePhase x‖ ^ 2 = 1 := by
      rw [prop3WavePhase_apply, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_pow]
    rw [hp, hnorm1, one_smul, hgrad2, hhalf, gradient_fun_zero, smul_zero, zero_sub,
      inner_neg_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [Pi.zero_apply, mul_zero, zero_div, Real.exp_zero, one_mul]; ring
  rw [prop3_kin_lhs_eq, hl2, hl3, sub_neg_eq_add,
    prop3_bdry_re_eq 0 (fun x _ ↦ by
      simp only [Pi.zero_apply, Complex.ofReal_zero, Complex.ofReal_one, add_zero, mul_zero,
        zero_div, Complex.exp_zero, Real.exp_zero]),
    prop3_repaired_zero_rhs] at heq
  linarith [prop3_integral_pos]

end CounterexampleVerification

end Papers.arxiv_2310_08190

end
