/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hung-Hsu Chou, Holger Rauhut, Rachel Ward,
   "Robust Implicit Regularization via Weight Normalization", arXiv:2305.05448 (v4),
   https://arxiv.org/abs/2305.05448, DOI: https://doi.org/10.1093/imaiai/iaae022. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05448.ConstantRateOptimality

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Intended-Domain Non-Vacuity Witness for Constant-Rate Optimality

This module constructs an explicit concrete instance ($M = 1$, $N = 2$, $L = 2$,
$\mathbf{A} = [1, -1]$, $\mathbf{b} = [2]$, $\tilde{\eta} = 1/4$, $r_0 = 1$,
$\mathbf{u}_0 = (4/5, 3/5)$) verifying that every hypothesis and conclusion of
`Papers.arxiv_2305_05448.optimality_constant_rate` (`\label{theorem:optimality_constant_rate}`,
`arXiv:2305.05448v4`, `main.tex:427-446`) holds jointly on a non-degenerate weight-normalized
gradient flow.

## Main declarations

- `Papers.arxiv_2305_05448.intended_domain_nonvacuity`: constructive existence of the global
  constant-rate flow $(r, \mathbf{u})$ via `ODE.existsUnique_globalForward_of_compactTrapping`,
  limit convergence $\mathbf{x}(t)^{\odot 2} \to \tilde{\mathbf{x}}_\infty \in S_+$, joint
  verification of all standing and repaired threshold assumptions, and both exponential loss decay
  and weighted $\ell_1$-optimality bounds.
-/

public section

noncomputable section

open Filter Set Topology Real
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2305_05448

section NonVacuityWitness

private lemma hasDerivAt_euclidean_coord {N : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin N)}
    {x' : EuclideanSpace ℝ (Fin N)} {t : ℝ} (hx : HasDerivAt x x' t) (i : Fin N) :
    HasDerivAt (fun s ↦ x s i) (x' i) t :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hx

private lemma continuousOn_euclidean_coord {N : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin N)}
    {s : Set ℝ} (hg : ContinuousOn g s) (i : Fin N) :
    ContinuousOn (fun t ↦ g t i) s :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).continuous.comp_continuousOn hg

private lemma isOpen_posOrthant (N : ℕ) :
    IsOpen {x : EuclideanSpace ℝ (Fin N) | isPosVec x} := by
  have heq : {x : EuclideanSpace ℝ (Fin N) | isPosVec x} =
      ⋂ i : Fin N, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) ⁻¹' Ioi 0 := by
    ext x; simp [isPosVec_iff]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_Ioi.preimage (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).continuous

private lemma contDiff_gradFactorizedLoss {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (L : ℕ) :
    ContDiff ℝ 1 (gradFactorizedLoss A b L) := by
  let e : (Fin N → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm
  have hcoord : ∀ i : Fin N, ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin N) ↦ x i) := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff
  have hpowL : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin N) ↦ hadamardPowNat x L) := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin N) ↦ hadamardPowNat x L) =
        (fun x ↦ e (fun i : Fin N ↦ x i ^ L)) := funext fun x ↦ hadamardPowNat_def x L
    rw [hfun]; exact e.contDiff.comp (contDiff_pi.mpr fun i ↦ (hcoord i).pow L)
  have hres : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin N) ↦
      Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat x L) - b)) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin N) ↦
        Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat x L) - b)) =
        (fun x ↦ (Aᵀ.toEuclideanLin.comp A.toEuclideanLin).toContinuousLinearMap
          (hadamardPowNat x L) - Aᵀ.toEuclideanLin b) := by
      ext x i; simp [map_sub]
    rw [heq]
    exact (ContinuousLinearMap.contDiff _ |>.comp hpowL).sub contDiff_const
  have hfun : gradFactorizedLoss A b L =
      (fun x ↦ e (fun i : Fin N ↦
        Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat x L) - b) i * x i ^ (L - 1))) := by
    ext x i; simp [e, gradFactorizedLoss_apply]
  rw [hfun]
  exact e.contDiff.comp (contDiff_pi.mpr fun i ↦
    ((hcoord i).comp hres).mul ((hcoord i).pow (L - 1)))

private lemma antitoneOn_Ico_of_hasDerivAt_nonpos_Ioo {f f' : ℝ → ℝ} {T : ℝ}
    (hcont : ContinuousOn f (Ico 0 T)) (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt f (f' t) t)
    (hnonpos : ∀ t ∈ Ioo 0 T, f' t ≤ 0) :
    AntitoneOn f (Ico 0 T) :=
  antitoneOn_of_deriv_nonpos (convex_Ico 0 T) hcont
    (fun t ht ↦ by
      rw [interior_Ico] at ht; exact (hderiv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [interior_Ico] at ht; rw [(hderiv t ht).deriv]; exact hnonpos t ht)

private lemma const_Ico_of_hasDerivAt_zero_Ioo {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hcont : ContinuousOn f (Ico 0 T)) (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt f 0 t) :
    ∀ t ∈ Ico 0 T, f t = f 0 := by
  have hanti := antitoneOn_Ico_of_hasDerivAt_nonpos_Ioo hcont hderiv (fun _ _ ↦ le_rfl)
  have hneg := antitoneOn_Ico_of_hasDerivAt_nonpos_Ioo hcont.neg
    (fun t ht ↦ by simpa [Pi.neg_def] using (hderiv t ht).fun_neg) (fun _ _ ↦ le_rfl)
  intro t ht
  have h1 : f t ≤ f 0 := hanti ⟨le_rfl, hT⟩ ht ht.1
  have h2 : (-f) t ≤ (-f) 0 := hneg ⟨le_rfl, hT⟩ ht ht.1
  change -f t ≤ -f 0 at h2
  linarith

private lemma contDiffOn_wnFlow_rhs {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (L : ℕ) (ηtilde : ℝ) :
    ContDiffOn ℝ 1
      (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
        (-ηtilde * gradWnLossR A b L q.1 q.2, -gradWnLossU A b L q.1 q.2))
      {q : ℝ × EuclideanSpace ℝ (Fin N) | 0 < q.1 ∧ isPosVec q.2} := by
  by_cases hN : N = 0
  · subst hN
    have hconst : (fun q : ℝ × EuclideanSpace ℝ (Fin 0) ↦
        (-ηtilde * gradWnLossR A b L q.1 q.2, -gradWnLossU A b L q.1 q.2)) = fun _ ↦ (0, 0) := by
      funext q; refine Prod.ext ?_ (Subsingleton.elim _ _)
      simp [gradWnLossR_def, Subsingleton.elim q.2 0]
    rw [hconst]; exact contDiffOn_const
  · intro p hp
    have hp2 : p.2 ≠ 0 := fun h0 ↦ by
      have hlt := isPosVec_iff.mp hp.2 ⟨0, Nat.pos_of_ne_zero hN⟩; simp [h0] at hlt
    have h1 := (contDiff_fst : ContDiff ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ q.1)).contDiffAt
      (x := p)
    have h2 := (contDiff_snd : ContDiff ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ q.2)).contDiffAt
      (x := p)
    have hnorm : ContDiffAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ ‖q.2‖) p :=
      (contDiffAt_norm ℝ hp2).comp p h2
    have hnorm_ne : ‖p.2‖ ≠ 0 := norm_ne_zero_iff.mpr hp2
    have hpolar : ContDiffAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ polarParam q.1 q.2) p := by
      rw [show (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ polarParam q.1 q.2) =
        fun q ↦ (q.1 / ‖q.2‖) • q.2 from funext fun q ↦ polarParam_def q.1 q.2]
      exact (h1.div hnorm hnorm_ne).smul h2
    have hgradF := (contDiff_gradFactorizedLoss A b L).contDiffAt.comp p hpolar
    have hgradR : ContDiffAt ℝ 1
        (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ -ηtilde * gradWnLossR A b L q.1 q.2) p := by
      rw [show (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ -ηtilde * gradWnLossR A b L q.1 q.2) =
        fun q ↦ -ηtilde * ((1 / ‖q.2‖) * ⟪q.2, gradFactorizedLoss A b L (polarParam q.1 q.2)⟫_ℝ)
        from funext fun q ↦ by rw [gradWnLossR_def]]
      exact contDiffAt_const.mul ((contDiffAt_const.div hnorm hnorm_ne).mul (h2.inner ℝ hgradF))
    have hprojU : ContDiffAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
        projU q.2 (gradFactorizedLoss A b L (polarParam q.1 q.2))) p := by
      rw [show (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
          projU q.2 (gradFactorizedLoss A b L (polarParam q.1 q.2))) =
        fun q ↦ (⟪q.2, gradFactorizedLoss A b L (polarParam q.1 q.2)⟫_ℝ / ‖q.2‖ ^ 2) • q.2
        from funext fun q ↦ by ext i; simp [projU_apply]]
      exact ((h2.inner ℝ hgradF).div (hnorm.pow 2) (pow_ne_zero 2 hnorm_ne)).smul h2
    have hgradU : ContDiffAt ℝ 1
        (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ -gradWnLossU A b L q.1 q.2) p := by
      rw [show (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ -gradWnLossU A b L q.1 q.2) =
        fun q ↦ -((q.1 / ‖q.2‖) • (gradFactorizedLoss A b L (polarParam q.1 q.2) -
          projU q.2 (gradFactorizedLoss A b L (polarParam q.1 q.2))))
        from funext fun q ↦ by rw [gradWnLossU_def]]
      exact ((h1.div hnorm hnorm_ne).smul (hgradF.sub hprojU)).neg
    exact (hgradR.prodMk hgradU).contDiffWithinAt

private lemma tendsto_of_abs_hasDerivAt_le_exp {f f' : ℝ → ℝ} {B C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hf : ∀ t ≥ (0 : ℝ), HasDerivAt f (f' t) t)
    (hderiv : ∀ t ≥ (0 : ℝ), |f' t| ≤ C * Real.exp (-c * t))
    (hf_ub : ∀ t ≥ (0 : ℝ), f t ≤ B) :
    ∃ l : ℝ, Tendsto f atTop (nhds l) := by
  let ψ : ℝ → ℝ := fun t ↦ f t - (C / c) * Real.exp (-c * t)
  have hψ_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt ψ (f' t + C * Real.exp (-c * t)) t := fun t ht ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ (C / c) * Real.exp (-c * s))
        (-(C * Real.exp (-c * t))) t := by
      refine ((((hasDerivAt_id' t).const_mul (-c)).exp).const_mul (C / c)).congr_deriv ?_
      field_simp [ne_of_gt hc]
    have hd := (hf t ht).sub hexp; dsimp only [ψ]; convert hd using 1; ring
  have hψ_mono : MonotoneOn ψ (Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        exact (hψ_deriv t (le_of_lt ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Ici] at ht; rw [(hψ_deriv t (le_of_lt ht)).deriv]
        linarith [(abs_le.mp (hderiv t (le_of_lt ht))).1]
  let ψ' : ℝ → ℝ := fun t ↦ ψ (max t 0)
  have hψ'_mono : Monotone ψ' := fun s t hst ↦
    hψ_mono (le_max_right s 0) (le_max_right t 0) (max_le_max hst le_rfl)
  have hψ'_bdd : BddAbove (range ψ') := ⟨B, by
    rintro _ ⟨t, rfl⟩
    have hle := hf_ub (max t 0) (le_max_right t 0)
    have hexp_nn : 0 ≤ (C / c) * Real.exp (-c * max t 0) :=
      mul_nonneg (div_nonneg hC (le_of_lt hc)) (le_of_lt (Real.exp_pos _))
    dsimp only [ψ', ψ]; linarith⟩
  have hψ_lim : Tendsto ψ atTop (nhds (⨆ t : ℝ, ψ' t)) :=
    (tendsto_atTop_ciSup hψ'_mono hψ'_bdd).congr'
      (by filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht; simp [ψ', max_eq_left ht])
  have hexp_lim : Tendsto (fun t : ℝ ↦ (C / c) * Real.exp (-c * t)) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := C / c)).mul
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)))
  exact ⟨⨆ t : ℝ, ψ' t, by simpa [ψ] using hψ_lim.add hexp_lim⟩

private def witA : Matrix (Fin 1) (Fin 2) ℝ := ![![1, -1]]
private def witB : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
private def witU0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 / 5, 3 / 5]
private def witCu : ℝ := (12 / 25 : ℝ) * Real.exp (-32)

private lemma witA_apply (z : EuclideanSpace ℝ (Fin 2)) :
    witA.toEuclideanLin z 0 = z 0 - z 1 := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  simp [witA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

private lemma witAT_apply_0 (w : EuclideanSpace ℝ (Fin 1)) :
    witAᵀ.toEuclideanLin w 0 = w 0 := by
  have h00 : witAᵀ (0 : Fin 2) (0 : Fin 1) = 1 := rfl
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
    Finset.sum_singleton, h00, one_mul]

private lemma witAT_apply_1 (w : EuclideanSpace ℝ (Fin 1)) :
    witAᵀ.toEuclideanLin w 1 = -w 0 := by
  have h10 : witAᵀ (1 : Fin 2) (0 : Fin 1) = -1 := rfl
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
    Finset.sum_singleton, h10, neg_one_mul]

private lemma witU0_norm : ‖witU0‖ = 1 := by
  have hsq : ‖witU0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [witU0, Real.norm_eq_abs]
  nlinarith [norm_nonneg witU0]

private lemma wit_hS : (nonnegSolSet witA witB).Nonempty := by
  refine ⟨WithLp.toLp 2 ![2, 0], mem_nonnegSolSet_iff.mpr
    ⟨isNonnegVec_iff.mpr (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩), ?_⟩⟩
  ext i; obtain rfl : i = 0 := Subsingleton.elim i 0; rw [witA_apply]; simp [witB]

private lemma wit_hv : ∃ v, isPosVec v ∧ witA.toEuclideanLin v = 0 := by
  refine ⟨WithLp.toLp 2 ![1, 1],
    isPosVec_iff.mpr (Fin.forall_fin_two.mpr ⟨zero_lt_one, zero_lt_one⟩), ?_⟩
  ext i; obtain rfl : i = 0 := Subsingleton.elim i 0; rw [witA_apply]; simp

private lemma wit_Adag_ge1 : 1 ≤ ‖LinearMap.moorePenroseInverse witA.toEuclideanLin witB‖ := by
  obtain ⟨z₀, hz₀⟩ := wit_hS
  have hAx : witA.toEuclideanLin
      (LinearMap.moorePenroseInverse witA.toEuclideanLin witB) = witB := by
    rw [← (mem_nonnegSolSet_iff.mp hz₀).2]
    exact witA.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.apply_apply_apply z₀
  have hdiff : LinearMap.moorePenroseInverse witA.toEuclideanLin witB 0 -
      LinearMap.moorePenroseInverse witA.toEuclideanLin witB 1 = 2 := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hAx
    rw [witA_apply] at h0; simpa [witB] using h0
  have hsq : 1 ≤ ‖LinearMap.moorePenroseInverse witA.toEuclideanLin witB‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (LinearMap.moorePenroseInverse witA.toEuclideanLin witB 0 +
      LinearMap.moorePenroseInverse witA.toEuclideanLin witB 1)]
  nlinarith [norm_nonneg (LinearMap.moorePenroseInverse witA.toEuclideanLin witB)]

private lemma wit_globalFlow :
    ∃ (r : ℝ → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 2)),
      IsWnGradientFlow witA witB 2 (fun _ ↦ (1 / 4 : ℝ)) (fun _ ↦ 1) r u ∧
      r 0 = 1 ∧ u 0 = witU0 ∧
      ∀ t ≥ (0 : ℝ), (1 ≤ r t ∧ r t ≤ 3) ∧ ∀ i : Fin 2, witCu ≤ u t i ∧ u t i ≤ 1 := by
  let E := ℝ × EuclideanSpace ℝ (Fin 2)
  let U : Set E := {p : E | 0 < p.1 ∧ isPosVec p.2}
  have hU : IsOpen U := (isOpen_Ioi.preimage continuous_fst).inter
    ((isOpen_posOrthant 2).preimage continuous_snd)
  let vf : E → E :=
    fun p ↦ (-(1 / 4 : ℝ) * gradWnLossR witA witB 2 p.1 p.2, -gradWnLossU witA witB 2 p.1 p.2)
  let x₀ : E := (1, witU0)
  have hx₀U : x₀ ∈ U :=
    ⟨zero_lt_one, isPosVec_iff.mpr
      (Fin.forall_fin_two.mpr ⟨by norm_num [x₀, witU0], by norm_num [x₀, witU0]⟩)⟩
  have hcu_pos : 0 < witCu := by dsimp [witCu]; positivity
  let K : Set E := {p : E | (1 ≤ p.1 ∧ p.1 ≤ 3) ∧ ∀ i : Fin 2, witCu ≤ p.2 i ∧ p.2 i ≤ 1}
  have hK_closed : IsClosed K := by
    rw [show K = (Prod.fst ⁻¹' Icc 1 3) ∩
        ⋂ i : Fin 2, (fun p : E ↦ p.2 i) ⁻¹' Icc witCu 1 by ext p; simp [K]]
    exact (isClosed_Icc.preimage continuous_fst).inter (isClosed_iInter fun i ↦
      isClosed_Icc.preimage
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp continuous_snd))
  have hK_sub : K ⊆ Metric.closedBall (0 : E) 3 := fun p hp ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    refine ⟨?_, ?_⟩
    · rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le zero_lt_one hp.1.1)]; exact hp.1.2
    · have hsq : ‖p.2‖ ^ 2 ≤ 3 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; have h0 := hp.2 0; have h1 := hp.2 1
        simp only [Real.norm_eq_abs, sq_abs]; nlinarith
      nlinarith [norm_nonneg p.2]
  have hK : IsCompact K := (isCompact_closedBall (0 : E) 3).of_isClosed_subset hK_closed hK_sub
  have hKU : K ⊆ U := fun p hp ↦
    ⟨lt_of_lt_of_le zero_lt_one hp.1.1, isPosVec_iff.mpr fun i ↦ lt_of_lt_of_le hcu_pos (hp.2 i).1⟩
  have htrap : ∀ (T : ℝ) (γ : ℝ → E), 0 < T → γ 0 = x₀ →
      (∀ t ∈ Ico 0 T, γ t ∈ U ∧ HasDerivWithinAt γ (vf (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ K := by
    intro T γ hT hγ0 hγ
    let rr : ℝ → ℝ := fun t ↦ (γ t).1
    let uu : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (γ t).2
    have hγ_cont : ContinuousOn γ (Ico 0 T) := fun s hs ↦
      (hγ s hs).2.continuousWithinAt.mono Ico_subset_Ici_self
    have hrr_cont : ContinuousOn rr (Ico 0 T) := continuous_fst.comp_continuousOn hγ_cont
    have huu_cont : ContinuousOn uu (Ico 0 T) := continuous_snd.comp_continuousOn hγ_cont
    have hrr_deriv : ∀ t ∈ Ioo 0 T,
        HasDerivAt rr (-(1 / 4 : ℝ) * gradWnLossR witA witB 2 (rr t) (uu t)) t := fun t ht ↦
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))).hasFDerivAt.comp_hasDerivAt t
        ((hγ t (Ioo_subset_Ico_self ht)).2.hasDerivAt (Ici_mem_nhds ht.1))
    have huu_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt uu (-gradWnLossU witA witB 2 (rr t) (uu t)) t :=
      fun t ht ↦
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2))).hasFDerivAt.comp_hasDerivAt t
        ((hγ t (Ioo_subset_Ico_self ht)).2.hasDerivAt (Ici_mem_nhds ht.1))
    have huu_norm : ∀ t ∈ Ico 0 T, ‖uu t‖ = 1 := fun t ht ↦ by
      have heq := const_Ico_of_hasDerivAt_zero_Ioo hT
        (fun s hs ↦ (huu_cont s hs).norm.pow 2) (fun s hs ↦ by
          have hus : uu s ≠ 0 := fun h0 ↦ by
            have := isPosVec_iff.mp (hγ s (Ioo_subset_Ico_self hs)).1.2 0; simp [uu, h0] at this
          have hsq := (huu_deriv s hs).norm_sq
          have hzero : (2 : ℝ) * ⟪uu s, -gradWnLossU witA witB 2 (rr s) (uu s)⟫_ℝ = 0 := by
            rw [inner_neg_right, gradWnLossU_def, inner_smul_right, inner_self_sub_projU hus]
            simp
          rwa [hzero] at hsq) t ht
      have h0sq : ‖uu 0‖ ^ 2 = 1 := by
        rw [show uu 0 = witU0 from congrArg Prod.snd hγ0, witU0_norm, one_pow]
      dsimp only [Pi.pow_apply] at heq
      rw [h0sq] at heq; nlinarith [norm_nonneg (uu t)]
    have huu_sq_sum : ∀ t ∈ Ico 0 T, uu t 0 ^ 2 + uu t 1 ^ 2 = 1 := fun t ht ↦ by
      have h1 : ‖uu t‖ ^ 2 = 1 := by rw [huu_norm t ht, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    have huu_le1 : ∀ t ∈ Ico 0 T, ∀ i : Fin 2, uu t i ≤ 1 := fun t ht ↦
      Fin.forall_fin_two.mpr
        ⟨by nlinarith [huu_sq_sum t ht, sq_nonneg (uu t 1)],
         by nlinarith [huu_sq_sum t ht, sq_nonneg (uu t 0)]⟩
    let δ : ℝ → ℝ := fun t ↦ rr t ^ 2 * (uu t 0 ^ 2 - uu t 1 ^ 2) - 2
    have hres_eq : ∀ t ∈ Ico 0 T,
        (witA.toEuclideanLin (hadamardPowNat (polarParam (rr t) (uu t)) 2) - witB) 0 = δ t :=
      fun t ht ↦ by
      simp only [PiLp.sub_apply, witA_apply, hadamardPowNat_apply, polarParam_apply,
        huu_norm t ht, div_one, mul_pow]
      simp [witB, δ]; ring
    have hrr_d : ∀ t ∈ Ioo 0 T,
        HasDerivAt rr (-(1 / 4 : ℝ) * δ t * rr t * (uu t 0 ^ 2 - uu t 1 ^ 2)) t := fun t ht ↦ by
      have hmem := Ioo_subset_Ico_self ht
      convert hrr_deriv t ht using 1
      simp only [gradWnLossR_def, huu_norm t hmem, div_one, one_mul, PiLp.inner_apply,
        Fin.sum_univ_two, gradFactorizedLoss_apply, polarParam_apply, RCLike.inner_apply,
        conj_trivial, witAT_apply_0, witAT_apply_1, hres_eq t hmem]; ring
    have huu0_d : ∀ t ∈ Ioo 0 T,
        HasDerivAt (fun s ↦ uu s 0) (-2 * rr t ^ 2 * δ t * uu t 0 * uu t 1 ^ 2) t := fun t ht ↦ by
      have hmem := Ioo_subset_Ico_self ht
      convert hasDerivAt_euclidean_coord (huu_deriv t ht) 0 using 1
      simp only [PiLp.neg_apply, gradWnLossU_def, projU_apply, huu_norm t hmem, div_one, one_pow,
        PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_two,
        gradFactorizedLoss_apply, polarParam_apply, RCLike.inner_apply, conj_trivial,
        witAT_apply_0, witAT_apply_1, hres_eq t hmem, Nat.reduceSub, pow_one]
      linear_combination -(rr t ^ 2 * δ t * uu t 0) * (huu_sq_sum t hmem)
    have huu1_d : ∀ t ∈ Ioo 0 T,
        HasDerivAt (fun s ↦ uu s 1) (2 * rr t ^ 2 * δ t * uu t 0 ^ 2 * uu t 1) t := fun t ht ↦ by
      have hmem := Ioo_subset_Ico_self ht
      convert hasDerivAt_euclidean_coord (huu_deriv t ht) 1 using 1
      simp only [PiLp.neg_apply, gradWnLossU_def, projU_apply, huu_norm t hmem, div_one, one_pow,
        PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_two,
        gradFactorizedLoss_apply, polarParam_apply, RCLike.inner_apply, conj_trivial,
        witAT_apply_0, witAT_apply_1, hres_eq t hmem, Nat.reduceSub, pow_one]
      linear_combination (rr t ^ 2 * δ t * uu t 1) * (huu_sq_sum t hmem)
    let k : ℝ → ℝ := fun t ↦
      (1 / 2 : ℝ) * rr t ^ 2 * (uu t 0 ^ 2 - uu t 1 ^ 2) ^ 2 +
        8 * rr t ^ 4 * uu t 0 ^ 2 * uu t 1 ^ 2
    have hk_cont : ContinuousOn k (Ico 0 T) := by
      have h0 := continuousOn_euclidean_coord huu_cont 0
      have h1 := continuousOn_euclidean_coord huu_cont 1
      dsimp only [k]; fun_prop
    have hδ_cont : ContinuousOn δ (Ico 0 T) := by
      have h0 := continuousOn_euclidean_coord huu_cont 0
      have h1 := continuousOn_euclidean_coord huu_cont 1
      dsimp only [δ]; fun_prop
    have hδ_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt δ (-k t * δ t) t := fun t ht ↦ by
      have hd := (((hrr_d t ht).fun_pow 2).fun_mul
        (((huu0_d t ht).fun_pow 2).fun_sub ((huu1_d t ht).fun_pow 2))).sub_const 2
      convert hd using 1; dsimp only [k, δ]; ring
    have hδ_neg : ∀ t ∈ Ico 0 T, δ t < 0 := fun t ht ↦ by
      have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
      let phi : ℝ → ℝ := fun s ↦ (-δ s) * Real.exp (∫ τ in (0 : ℝ)..s, k τ)
      have hint : IntervalIntegrable k MeasureTheory.volume 0 t :=
        (hk_cont.mono hsub).intervalIntegrable_of_Icc ht.1
      have hphi_cont : ContinuousOn phi (Icc 0 t) :=
        (hδ_cont.mono hsub).neg.mul (Real.continuous_exp.comp_continuousOn
          ((intervalIntegral.continuousOn_primitive_interval
            ((hk_cont.mono hsub).integrableOn_Icc.mono_set (uIcc_of_le ht.1).subset)).mono
            (uIcc_of_le ht.1).ge))
      have hphi_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt phi 0 s := fun s hs ↦ by
        have hs_uIcc : s ∈ uIcc 0 t := by rw [uIcc_of_le ht.1]; exact Ioo_subset_Icc_self hs
        have hint_s : HasDerivAt (fun u ↦ ∫ τ in (0 : ℝ)..u, k τ) (k s) s :=
          intervalIntegral.integral_hasDerivAt_right
            (hint.mono_set (uIcc_subset_uIcc_left hs_uIcc))
            (((hk_cont.mono hsub).mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter
              isOpen_Ioo s hs)
            ((hk_cont.mono hsub).continuousAt (Icc_mem_nhds hs.1 hs.2))
        convert (hδ_deriv s ⟨hs.1, lt_trans hs.2 ht.2⟩).fun_neg.fun_mul hint_s.exp using 1; ring
      have hphi_eq : phi t = phi 0 := by
        rcases eq_or_lt_of_le ht.1 with rfl | h0t
        · rfl
        · obtain ⟨c, _, hc⟩ :=
            exists_hasDerivAt_eq_slope phi (fun _ ↦ (0 : ℝ)) h0t hphi_cont hphi_deriv
          exact sub_eq_zero.mp
            ((div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr h0t.ne'))
      have hδ0_neg : 0 < -δ 0 := by
        have hr0' : rr 0 = 1 := by simp [rr, hγ0, x₀]
        have hu00 : uu 0 0 = 4 / 5 := by simp [uu, hγ0, x₀, witU0]
        have hu01 : uu 0 1 = 3 / 5 := by simp [uu, hγ0, x₀, witU0]
        simp only [δ, hr0', hu00, hu01]; norm_num
      have hprod_pos : 0 < (-δ t) * Real.exp (∫ τ in (0 : ℝ)..t, k τ) := by
        change 0 < phi t; rw [hphi_eq]; simpa [phi] using hδ0_neg
      linarith [pos_of_mul_pos_left hprod_pos (le_of_lt (Real.exp_pos _))]
    have hdiff_ge : ∀ t ∈ Ico 0 T, (7 / 25 : ℝ) ≤ uu t 0 ^ 2 - uu t 1 ^ 2 := by
      have hf_cont : ContinuousOn (fun s ↦ -(uu s 0 ^ 2 - uu s 1 ^ 2)) (Ico 0 T) := by
        have h0 := continuousOn_euclidean_coord huu_cont 0
        have h1 := continuousOn_euclidean_coord huu_cont 1
        fun_prop
      have hf_anti := antitoneOn_Ico_of_hasDerivAt_nonpos_Ioo hf_cont
        (f' := fun s ↦ 8 * rr s ^ 2 * uu s 0 ^ 2 * uu s 1 ^ 2 * δ s)
        (fun s hs ↦ by
          convert (((huu0_d s hs).fun_pow 2).fun_sub ((huu1_d s hs).fun_pow 2)).fun_neg using 1
          ring)
        fun s hs ↦ by
          have hδs := (hδ_neg s (Ioo_subset_Ico_self hs)).le
          have hnn : 0 ≤ 8 * rr s ^ 2 * uu s 0 ^ 2 * uu s 1 ^ 2 := by positivity
          nlinarith
      intro t ht
      have hle := hf_anti ⟨le_rfl, hT⟩ ht ht.1
      have hu00 : uu 0 0 = 4 / 5 := by simp [uu, hγ0, x₀, witU0]
      have hu01 : uu 0 1 = 3 / 5 := by simp [uu, hγ0, x₀, witU0]
      dsimp only at hle; rw [hu00, hu01] at hle; linarith
    have hrr_ge1 : ∀ t ∈ Ico 0 T, 1 ≤ rr t := by
      have hanti := antitoneOn_Ico_of_hasDerivAt_nonpos_Ioo hrr_cont.neg
        (f' := fun s ↦ (1 / 4 : ℝ) * δ s * rr s * (uu s 0 ^ 2 - uu s 1 ^ 2))
        (fun s hs ↦ by convert (hrr_d s hs).fun_neg using 1; ring)
        fun s hs ↦ by
          have hmem := Ioo_subset_Ico_self hs
          have hδs := (hδ_neg s hmem).le; have hrs := ((hγ s hmem).1.1).le
          have hdiff := (hdiff_ge s hmem).trans' (by norm_num : (0 : ℝ) ≤ 7 / 25)
          have hnn : 0 ≤ (1 / 4 : ℝ) * rr s * (uu s 0 ^ 2 - uu s 1 ^ 2) := by positivity
          nlinarith
      intro t ht
      have hle := hanti ⟨le_rfl, hT⟩ ht ht.1
      have hr0' : rr 0 = 1 := by simp [rr, hγ0, x₀]
      change -rr t ≤ -rr 0 at hle; rw [hr0'] at hle; linarith
    have hrr_le3 : ∀ t ∈ Ico 0 T, rr t ≤ 3 := fun t ht ↦ by
      have hδt := hδ_neg t ht; have hr_pos := (hγ t ht).1.1
      have h1 := mul_le_mul_of_nonneg_left (hdiff_ge t ht) (sq_nonneg (rr t))
      dsimp only [δ] at hδt; nlinarith
    have huu0_ge : ∀ t ∈ Ico 0 T, witCu ≤ uu t 0 := fun t ht ↦ by
      have hsum := huu_sq_sum t ht; have hdiff := hdiff_ge t ht
      have hpos := isPosVec_iff.mp (hγ t ht).1.2 0
      have hexp : Real.exp (-32) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      dsimp only [witCu] at *; nlinarith
    have huu1_ge : ∀ t ∈ Ico 0 T, witCu ≤ uu t 1 := by
      let h : ℝ → ℝ := fun t ↦ 4 * rr t ^ 2 + Real.log (uu t 0) + Real.log (uu t 1)
      have hh_cont : ContinuousOn h (Ico 0 T) :=
        ((continuousOn_const.mul (hrr_cont.pow 2)).add
          ((continuousOn_euclidean_coord huu_cont 0).log fun s hs ↦
            ne_of_gt (isPosVec_iff.mp (hγ s hs).1.2 0))).add
          ((continuousOn_euclidean_coord huu_cont 1).log fun s hs ↦
            ne_of_gt (isPosVec_iff.mp (hγ s hs).1.2 1))
      have hh_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt h 0 t := fun t ht ↦ by
        have hmem := Ioo_subset_Ico_self ht
        have hu0_ne : uu t 0 ≠ 0 := ne_of_gt (isPosVec_iff.mp (hγ t hmem).1.2 0)
        have hu1_ne : uu t 1 ≠ 0 := ne_of_gt (isPosVec_iff.mp (hγ t hmem).1.2 1)
        convert ((((hrr_d t ht).fun_pow 2).const_mul 4).fun_add
          ((huu0_d t ht).log hu0_ne)).fun_add ((huu1_d t ht).log hu1_ne) using 1
        field_simp [hu0_ne, hu1_ne]; ring
      have hh_const := const_Ico_of_hasDerivAt_zero_Ioo hT hh_cont hh_deriv
      intro t ht
      have heq := hh_const t ht
      have hh0 : h 0 = 4 + Real.log (12 / 25 : ℝ) := by
        have hr0' : rr 0 = 1 := by simp [rr, hγ0, x₀]
        have hu00 : uu 0 0 = 4 / 5 := by simp [uu, hγ0, x₀, witU0]
        have hu01 : uu 0 1 = 3 / 5 := by simp [uu, hγ0, x₀, witU0]
        simp only [h, hr0', hu00, hu01]
        rw [add_assoc, ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      have hlog_u0 : Real.log (uu t 0) ≤ 0 :=
        Real.log_nonpos (isPosVec_iff.mp (hγ t ht).1.2 0).le (huu_le1 t ht 0)
      have hr_sq : 4 * rr t ^ 2 ≤ 36 := by
        have h1 := hrr_ge1 t ht; have h2 := hrr_le3 t ht; nlinarith
      have hlog_cu : Real.log witCu = Real.log (12 / 25 : ℝ) - 32 := by
        dsimp only [witCu]; rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]; ring
      rw [hh0] at heq; dsimp only [h] at heq
      exact (Real.log_le_log_iff hcu_pos (isPosVec_iff.mp (hγ t ht).1.2 1)).mp (by linarith)
    intro t ht
    exact ⟨⟨hrr_ge1 t ht, hrr_le3 t ht⟩, Fin.forall_fin_two.mpr
      ⟨⟨huu0_ge t ht, huu_le1 t ht 0⟩, ⟨huu1_ge t ht, huu_le1 t ht 1⟩⟩⟩
  obtain ⟨γ, hγ0, hγ_sol, _⟩ := ODE.existsUnique_globalForward_of_compactTrapping
    hU (contDiffOn_wnFlow_rhs witA witB 2 (1 / 4)) hx₀U hK hKU htrap
  refine ⟨fun t ↦ (γ t).1, fun t ↦ (γ t).2, ?_, congrArg Prod.fst hγ0, congrArg Prod.snd hγ0,
    fun t ht ↦ (hγ_sol t ht).2.1⟩
  rw [isWnGradientFlow_def]; intro t ht
  have hd := (hγ_sol t ht).2.2
  refine ⟨?_, ?_⟩
  · exact (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))).hasFDerivAt.comp_hasDerivAt t hd
  · rw [neg_smul, one_smul]
    exact (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2))).hasFDerivAt.comp_hasDerivAt t hd

private lemma norm_projU_le {N : ℕ} (z g : EuclideanSpace ℝ (Fin N)) : ‖projU z g‖ ≤ ‖g‖ := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [projU_apply, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖z‖),
      div_mul_eq_mul_div, div_le_iff₀ (pow_pos (norm_pos_iff.mpr hz) 2)]
    calc |⟪z, g⟫_ℝ| * ‖z‖ ≤ (‖z‖ * ‖g‖) * ‖z‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm z g) (norm_nonneg _)
      _ = ‖g‖ * ‖z‖ ^ 2 := by ring

private lemma wit_limit_in_nonnegSolSet {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hflow : IsWnGradientFlow witA witB 2 (fun _ ↦ (1 / 4 : ℝ)) (fun _ ↦ 1) r u)
    (hu0_eq : u 0 = witU0)
    (hbounds : ∀ t ≥ (0 : ℝ), (1 ≤ r t ∧ r t ≤ 3) ∧ ∀ i : Fin 2, witCu ≤ u t i ∧ u t i ≤ 1) :
    ∃ xprod_inf ∈ nonnegSolSet witA witB,
      Tendsto (fun t ↦ hadamardPowNat (polarParam (r t) (u t)) 2) atTop (nhds xprod_inf) := by
  have hcu_pos : 0 < witCu := by dsimp [witCu]; positivity
  have hunorm : ∀ t ≥ (0 : ℝ), ‖u t‖ = 1 := fun t ht ↦ by
    rw [constant_norm hflow ht, hu0_eq, witU0_norm]
  have hpol_bounds : ∀ t ≥ (0 : ℝ), ∀ i : Fin 2,
      witCu ≤ polarParam (r t) (u t) i ∧ polarParam (r t) (u t) i ≤ 3 := fun t ht i ↦ by
    have hmem := hbounds t ht; simp only [polarParam_apply, hunorm t ht, div_one]
    exact ⟨by nlinarith [hmem.1.1, (hmem.2 i).1],
      by nlinarith [hmem.1.1, hmem.1.2, (hmem.2 i).1, (hmem.2 i).2]⟩
  have hb_range : witB ∈ LinearMap.range witA.toEuclideanLin := by
    obtain ⟨z₀, hz₀⟩ := wit_hS; exact ⟨z₀, (mem_nonnegSolSet_iff.mp hz₀).2⟩
  have hA_ne : witA ≠ 0 := fun h0 ↦ by
    have h1 : witA 0 0 = 0 := by simp [h0]
    simp [witA] at h1
  have hσ_pos : 0 < witA.minPosSingularValue := Matrix.minPosSingularValue_pos_iff.mpr hA_ne
  let κ : ℝ := min (1 / 4 : ℝ) (1 * witCu ^ 2 * (2 : ℝ)) *
    (2 * (2 : ℝ) * witCu ^ (2 * 2 - 2) * witA.minPosSingularValue ^ 2)
  have hκ_pos : 0 < κ := mul_pos (lt_min (by norm_num) (by positivity)) (by positivity)
  let L₀ : ℝ := factorizedLoss witA witB 2 (polarParam (r 0) (u 0))
  have hL₀_nn : 0 ≤ L₀ := factorizedLoss_nonneg witA witB 2 _
  have hloss_decay : ∀ t ≥ (0 : ℝ),
      factorizedLoss witA witB 2 (polarParam (r t) (u t)) ≤ L₀ * Real.exp (-κ * t) := fun t ht ↦ by
    simpa [κ, L₀] using convergence_rate_of_minPosSingularValue (by omega : 1 ≤ 2) hflow
      (by rw [hu0_eq, witU0_norm]) hb_range le_rfl (by norm_num) zero_lt_one hcu_pos
      (fun _ _ ↦ ⟨le_rfl, le_rfl⟩)
      (fun s hs i ↦ (hpol_bounds s hs.1 i).1.trans (le_abs_self _)) ⟨ht, le_rfl⟩
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ polarParam (r t) (u t)
  have hx_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt x (-((1 / 4 : ℝ) • projU (x t) (gradFactorizedLoss witA witB 2 (x t)) +
        (1 : ℝ) • (‖x t‖ ^ 2 • gradFactorizedLoss witA witB 2 (x t) -
          ⟪x t, gradFactorizedLoss witA witB 2 (x t)⟫_ℝ • x t))) t := fun t ht ↦
    dynamic_reduction witA witB 2 hflow (by rw [hu0_eq, witU0_norm]) ht
      (ne_of_gt (lt_of_lt_of_le zero_lt_one (hbounds t ht).1.1))
  let C_q : ℝ := 6 * ((1 / 4 : ℝ) + 18) * (6 * Real.sqrt (4 * L₀))
  have hq_lim_coord : ∀ i : Fin 2, ∃ l_i : ℝ, Tendsto (fun t ↦ x t i ^ 2) atTop (nhds l_i) := by
    intro i
    refine tendsto_of_abs_hasDerivAt_le_exp (by positivity : 0 ≤ C_q) (half_pos hκ_pos) (B := 9)
      (f' := fun t ↦ 2 * x t i *
        (-((1 / 4 : ℝ) • projU (x t) (gradFactorizedLoss witA witB 2 (x t)) +
          (1 : ℝ) • (‖x t‖ ^ 2 • gradFactorizedLoss witA witB 2 (x t) -
            ⟪x t, gradFactorizedLoss witA witB 2 (x t)⟫_ℝ • x t))) i)
      (fun t ht ↦ by convert (hasDerivAt_euclidean_coord (hx_deriv t ht) i).fun_pow 2 using 1; ring)
      ?_ (fun t ht ↦ by have h := hpol_bounds t ht i; nlinarith [lt_of_lt_of_le hcu_pos h.1])
    intro t ht
    set res := witA.toEuclideanLin (hadamardPowNat (x t) 2) - witB
    set g := gradFactorizedLoss witA witB 2 (x t)
    have hres_bound : ‖res‖ ≤ Real.sqrt (4 * L₀) * Real.exp (-(κ / 2) * t) := by
      have hsq : ‖res‖ ^ 2 ≤ 4 * L₀ * Real.exp (-κ * t) := by
        have hl := hloss_decay t ht; rw [factorizedLoss_def] at hl; linarith
      have hsq_eq : (Real.sqrt (4 * L₀) * Real.exp (-(κ / 2) * t)) ^ 2 =
          4 * L₀ * Real.exp (-κ * t) := by
        rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]; congr 2; ring
      have hrhs_nn : 0 ≤ Real.sqrt (4 * L₀) * Real.exp (-(κ / 2) * t) := by positivity
      rw [← hsq_eq] at hsq; nlinarith [norm_nonneg res, hrhs_nn]
    have hx_norm_le : ‖x t‖ ≤ 3 := by
      have hu_ne : u t ≠ 0 := fun h0 ↦ by have h1 := hunorm t ht; simp [h0] at h1
      rw [norm_polarParam_of_ne_zero (r t) hu_ne,
        abs_of_pos (lt_of_lt_of_le zero_lt_one (hbounds t ht).1.1)]
      exact (hbounds t ht).1.2
    have hAT_norm : ‖witAᵀ.toEuclideanLin res‖ ≤ 2 * ‖res‖ := by
      have hsq : ‖witAᵀ.toEuclideanLin res‖ ^ 2 ≤ (2 * ‖res‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, witAT_apply_0, witAT_apply_1]
        have hres_sq : ‖res‖ ^ 2 = res 0 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs]
        simp only [Real.norm_eq_abs, sq_abs]; rw [mul_pow, hres_sq]; nlinarith [sq_nonneg (res 0)]
      nlinarith [norm_nonneg (witAᵀ.toEuclideanLin res), norm_nonneg res]
    have hg_norm : ‖g‖ ≤ 6 * ‖res‖ := by
      have hsq : ‖g‖ ^ 2 ≤ (3 * ‖witAᵀ.toEuclideanLin res‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [g, gradFactorizedLoss_apply, Real.norm_eq_abs, sq_abs, Nat.reduceSub, pow_one]
        have hx0 := hpol_bounds t ht 0; have hx1 := hpol_bounds t ht 1
        have hx0_sq : x t 0 ^ 2 ≤ 9 := by nlinarith
        have hx1_sq : x t 1 ^ 2 ≤ 9 := by nlinarith
        have hr0_sq : 0 ≤ (witAᵀ.toEuclideanLin res 0) ^ 2 := sq_nonneg _
        have hr1_sq : 0 ≤ (witAᵀ.toEuclideanLin res 1) ^ 2 := sq_nonneg _
        dsimp only [res] at hr0_sq hr1_sq ⊢
        nlinarith
      have h1 : ‖g‖ ≤ 3 * ‖witAᵀ.toEuclideanLin res‖ := by
        nlinarith [norm_nonneg g, norm_nonneg (witAᵀ.toEuclideanLin res)]
      linarith
    have hx_sq : ‖x t‖ ^ 2 ≤ 9 := by nlinarith [norm_nonneg (x t)]
    have hv_norm :
        ‖-((1 / 4 : ℝ) • projU (x t) g + (1 : ℝ) • (‖x t‖ ^ 2 • g - ⟪x t, g⟫_ℝ • x t))‖ ≤
          ((1 / 4 : ℝ) + 18) * ‖g‖ := by
      rw [norm_neg, one_smul]
      have h1 : ‖(1 / 4 : ℝ) • projU (x t) g‖ ≤ (1 / 4 : ℝ) * ‖g‖ := by
        rw [norm_smul, Real.norm_eq_abs, show |(1 / 4 : ℝ)| = 1 / 4 by norm_num]
        exact mul_le_mul_of_nonneg_left (norm_projU_le (x t) g) (by norm_num)
      have ha : ‖‖x t‖ ^ 2 • g‖ ≤ 9 * ‖g‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_right hx_sq (norm_nonneg g)
      have hb' : ‖⟪x t, g⟫_ℝ • x t‖ ≤ 9 * ‖g‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |⟪x t, g⟫_ℝ| * ‖x t‖ ≤ (‖x t‖ * ‖g‖) * ‖x t‖ :=
              mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (x t) g) (norm_nonneg _)
          _ = ‖x t‖ ^ 2 * ‖g‖ := by ring
          _ ≤ 9 * ‖g‖ := mul_le_mul_of_nonneg_right hx_sq (norm_nonneg g)
      exact (norm_add_le _ _).trans (by linarith [norm_sub_le (‖x t‖ ^ 2 • g) (⟪x t, g⟫_ℝ • x t)])
    have hcoord_le :
        |(-((1 / 4 : ℝ) • projU (x t) g +
          (1 : ℝ) • (‖x t‖ ^ 2 • g - ⟪x t, g⟫_ℝ • x t))) i| ≤ ((1 / 4 : ℝ) + 18) * ‖g‖ :=
      le_trans (by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le
          (-((1 / 4 : ℝ) • projU (x t) g +
            (1 : ℝ) • (‖x t‖ ^ 2 • g - ⟪x t, g⟫_ℝ • x t))) i) hv_norm
    have hxi_abs : |x t i| ≤ 3 := by
      have h := hpol_bounds t ht i; rw [abs_of_pos (lt_of_lt_of_le hcu_pos h.1)]; exact h.2
    rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    calc 2 * |x t i| * |(-((1 / 4 : ℝ) • projU (x t) g +
            (1 : ℝ) • (‖x t‖ ^ 2 • g - ⟪x t, g⟫_ℝ • x t))) i|
        ≤ 2 * 3 * (((1 / 4 : ℝ) + 18) * ‖g‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hxi_abs (by norm_num)) hcoord_le
            (abs_nonneg _) (by norm_num)
      _ ≤ 6 * (((1 / 4 : ℝ) + 18) * (6 * ‖res‖)) := by linarith
      _ ≤ C_q * Real.exp (-(κ / 2) * t) := by dsimp only [C_q]; nlinarith
  choose l hl using hq_lim_coord
  let xprod_inf : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 l
  have hlim : Tendsto (fun t ↦ hadamardPowNat (polarParam (r t) (u t)) 2)
      atTop (nhds xprod_inf) := by
    let e : (Fin 2 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
    rw [show (fun t ↦ hadamardPowNat (polarParam (r t) (u t)) 2) =
      fun t ↦ e (fun i : Fin 2 ↦ x t i ^ 2) from by ext t i; simp [e, x]]
    exact (e.continuous.tendsto _).comp (tendsto_pi_nhds.mpr hl)
  refine ⟨xprod_inf, mem_nonnegSolSet_iff.mpr ⟨isNonnegVec_iff.mpr fun i ↦ ?_, ?_⟩, hlim⟩
  · exact ge_of_tendsto ((EuclideanSpace.proj i).continuous.tendsto xprod_inf |>.comp hlim)
      (by filter_upwards [Ici_mem_atTop (0 : ℝ)] with t _; simp [sq_nonneg])
  · have hloss0 : Tendsto (fun t ↦ factorizedLoss witA witB 2 (polarParam (r t) (u t)))
        atTop (nhds 0) := by
      refine squeeze_zero' (Eventually.of_forall fun t ↦ factorizedLoss_nonneg witA witB 2 _)
        (by filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht; exact hloss_decay t ht) ?_
      have hexp0 : Tendsto (fun t : ℝ ↦ L₀ * Real.exp (-κ * t)) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := L₀)).mul
          (Real.tendsto_exp_atBot.comp
            (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ_pos)))
      exact hexp0.congr fun t ↦ by rw [neg_mul]
    have hres0 : Tendsto (fun t ↦ ‖witA.toEuclideanLin (hadamardPowNat (x t) 2) - witB‖ ^ 2)
        atTop (nhds 0) := by
      have hloss4 : Tendsto (fun t ↦ 4 * factorizedLoss witA witB 2 (polarParam (r t) (u t)))
          atTop (nhds 0) := by simpa using hloss0.const_mul 4
      exact hloss4.congr fun t ↦ by simp only [factorizedLoss_def, x]; ring
    have hres_lim : Tendsto (fun t ↦ ‖witA.toEuclideanLin (hadamardPowNat (x t) 2) - witB‖ ^ 2)
        atTop (nhds (‖witA.toEuclideanLin xprod_inf - witB‖ ^ 2)) :=
      ((witA.toEuclideanLin.continuous_of_finiteDimensional.sub
        continuous_const).norm.pow 2).tendsto xprod_inf |>.comp hlim
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (tendsto_nhds_unique hres_lim hres0)))

/-- Intended-domain non-vacuity witness for `optimality_constant_rate`: on the concrete
instance $M = 1$, $N = 2$, $L = 2$, $\mathbf{A} = [1, -1]$, $\mathbf{b} = [2]$,
$\tilde{\eta} = 1/4$, $r_0 = 1$, and $\mathbf{u}_0 = (4/5, 3/5)$, a global constant-rate
weight-normalized gradient flow $(r, \mathbf{u})$ exists, $\mathbf{x}(t)^{\odot 2}$ converges
to a limit $\tilde{\mathbf{x}}_\infty \in S_+$, all repaired hypotheses of
`optimality_constant_rate` hold jointly, and both Part 1 and Part 2 conclusions hold. -/
theorem intended_domain_nonvacuity :
    let A : Matrix (Fin 1) (Fin 2) ℝ := ![![1, -1]]
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
    let ηtilde : ℝ := 1 / 4
    let r₀ : ℝ := 1
    let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 / 5, 3 / 5]
    ∃ (r : ℝ → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 2)) (xprod_inf : EuclideanSpace ℝ (Fin 2)),
      0 < ηtilde ∧
      IsWnGradientFlow A b 2 (fun _ ↦ ηtilde) (fun _ ↦ 1) r u ∧
      r 0 = r₀ ∧ u 0 = u₀ ∧
      0 < r 0 ∧ isPosVec (u 0) ∧ ‖u 0‖ = 1 ∧
      Real.sqrt ηtilde ≤ r 0 ∧
      r 0 ≤ ‖LinearMap.moorePenroseInverse A.toEuclideanLin b‖ ^ ((1 : ℝ) / (2 : ℝ)) ∧
      (∃ v, isPosVec v ∧ A.toEuclideanLin v = 0) ∧
      (nonnegSolSet A b).Nonempty ∧
      Tendsto (fun t ↦ hadamardPowNat (polarParam (r t) (u t)) 2) atTop (nhds xprod_inf) ∧
      xprod_inf ∈ nonnegSolSet A b ∧
      (let q₀ := hadamardPowNat (polarParam (r 0) (u 0)) 2
       let ρ := magnificationFactor A b 2 ηtilde (r 0)
       thresholdConst 2 * (ρ ^ (-(2 : ℝ)) * betaOne q₀ 2) <
         minWeightedL1Norm A b (initWeight q₀ 2)) ∧
      (∃ c > 0, ∀ t ≥ (0 : ℝ),
        factorizedLoss A b 2 (polarParam (r t) (u t)) ≤
          factorizedLoss A b 2 (polarParam (r 0) (u 0)) * Real.exp (-c * t)) ∧
      1 ≤ magnificationFactor A b 2 ηtilde (r 0) ∧
      (let q₀ := hadamardPowNat (polarParam (r 0) (u 0)) 2
       let w := initWeight q₀ 2
       let Q := minWeightedL1Norm A b w
       let β₁ := betaOne q₀ 2
       let βmin := betaMin q₀ 2
       let ρ := magnificationFactor A b 2 ηtilde (r 0)
       weightedL1Norm w xprod_inf - Q ≤
         l1ErrorBound 2 Q (ρ ^ (-(2 : ℝ)) * β₁) (ρ ^ (-(2 : ℝ)) * βmin) * Q) := by
  dsimp only
  have hA_eq : (![![1, -1]] : Matrix (Fin 1) (Fin 2) ℝ) = witA := rfl
  have hb_eq : (WithLp.toLp 2 ![2] : EuclideanSpace ℝ (Fin 1)) = witB := rfl
  have hu0_eq' : (WithLp.toLp 2 ![4 / 5, 3 / 5] : EuclideanSpace ℝ (Fin 2)) = witU0 := rfl
  rw [hA_eq, hb_eq, hu0_eq']
  obtain ⟨r, u, hflow, hr0_eq, hu0_eq, hbounds⟩ := wit_globalFlow
  obtain ⟨xprod_inf, hxprod_mem, hlim⟩ := wit_limit_in_nonnegSolSet hflow hu0_eq hbounds
  have hη : (0 : ℝ) < 1 / 4 := by norm_num
  have hr₀_pos : (0 : ℝ) < 1 := zero_lt_one
  have hu₀_pos : isPosVec witU0 :=
    isPosVec_iff.mpr (Fin.forall_fin_two.mpr ⟨by norm_num [witU0], by norm_num [witU0]⟩)
  have hsqrt_le : Real.sqrt (1 / 4 : ℝ) ≤ 1 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hr₀_ub : (1 : ℝ) ≤ ‖LinearMap.moorePenroseInverse witA.toEuclideanLin witB‖ ^
      ((1 : ℝ) / (2 : ℝ)) :=
    calc (1 : ℝ) = (1 : ℝ) ^ ((1 : ℝ) / (2 : ℝ)) := (Real.one_rpow _).symm
      _ ≤ ‖LinearMap.moorePenroseInverse witA.toEuclideanLin witB‖ ^ ((1 : ℝ) / (2 : ℝ)) :=
          Real.rpow_le_rpow zero_le_one wit_Adag_ge1 (by norm_num)
  let q₀ : EuclideanSpace ℝ (Fin 2) := hadamardPowNat (polarParam (r 0) (u 0)) 2
  let w : EuclideanSpace ℝ (Fin 2) := initWeight q₀ 2
  let ρ : ℝ := magnificationFactor witA witB 2 (1 / 4 : ℝ) (r 0)
  have hw_one : ∀ i : Fin 2, w i = 1 := fun i ↦ by simp [w, initWeight_def, hadamardPowReal_apply]
  have hβ₁_eq : betaOne q₀ 2 = 1 := by
    have hpol_pos : isPosVec (polarParam (r 0) (u 0)) := isPosVec_iff.mpr fun i ↦ by
      simp only [polarParam_apply, hr0_eq, hu0_eq, witU0_norm, div_one, one_mul]
      exact isPosVec_iff.mp hu₀_pos i
    have hq₀_nn : isNonnegVec q₀ := isNonnegVec_hadamardPowNat hpol_pos.isNonnegVec 2
    have hw_nn : isNonnegVec w := isNonnegVec_iff.mpr fun i ↦ by rw [hw_one i]; norm_num
    rw [betaOne_def]; change weightedL1Norm w q₀ = 1
    rw [weightedL1Norm_eq_sum_of_nonneg hw_nn hq₀_nn, Fin.sum_univ_two, hw_one 0, hw_one 1]
    simp only [one_mul, q₀, hadamardPowNat_apply, polarParam_apply, hr0_eq, hu0_eq, witU0_norm,
      div_one]
    norm_num [witU0]
  have hQ_ge2 : 2 ≤ minWeightedL1Norm witA witB w := by
    rw [minWeightedL1Norm_def]
    obtain ⟨z₀, hz₀⟩ := wit_hS
    refine le_csInf ⟨weightedL1Norm w z₀, z₀, hz₀, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hz_nn, hz_eq⟩ := mem_nonnegSolSet_iff.mp hz
    have hdiff : z 0 - z 1 = 2 := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hz_eq
      rw [witA_apply] at h0; simpa [witB] using h0
    rw [weightedL1Norm_eq_sum_of_nonneg (isNonnegVec_iff.mpr fun i ↦ by rw [hw_one i]; norm_num)
      hz_nn, Fin.sum_univ_two, hw_one 0, hw_one 1, one_mul, one_mul]
    linarith [isNonnegVec_iff.mp hz_nn 1]
  have hρ_ge1 : 1 ≤ ρ := one_le_magnificationFactor witA witB 2 (by omega : 1 ≤ 2) hη
    (by rw [hr0_eq]; exact hr₀_pos) (by rw [hr0_eq]; exact hsqrt_le) (by rw [hr0_eq]; exact hr₀_ub)
  have hthresh' : thresholdConst 2 * (ρ ^ (-(2 : ℝ)) * betaOne q₀ 2) <
      minWeightedL1Norm witA witB w := by
    have hρ_neg_le1 : ρ ^ (-(2 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg (le_trans zero_le_one hρ_ge1)]
      refine inv_le_one_of_one_le₀ ?_
      rw [Real.rpow_two]; nlinarith
    have hcL2 : thresholdConst 2 = 1 := by simp [thresholdConst_def]
    rw [hcL2, hβ₁_eq, one_mul, mul_one]; linarith
  obtain ⟨hpart1, -, hpart2⟩ := optimality_constant_rate witA witB (by omega : 2 ≤ 2) hη hflow
    (by rw [hr0_eq]; exact hr₀_pos) (by rw [hu0_eq]; exact hu₀_pos)
    (by rw [hu0_eq]; exact witU0_norm) (by rw [hr0_eq]; exact hsqrt_le)
    (by rw [hr0_eq]; exact hr₀_ub) wit_hv wit_hS hlim hxprod_mem
  exact ⟨r, u, xprod_inf, hη, hflow, hr0_eq, hu0_eq, by rw [hr0_eq]; exact hr₀_pos,
    by rw [hu0_eq]; exact hu₀_pos, by rw [hu0_eq]; exact witU0_norm,
    by rw [hr0_eq]; exact hsqrt_le, by rw [hr0_eq]; exact hr₀_ub,
    wit_hv, wit_hS, hlim, hxprod_mem, hthresh', hpart1, hρ_ge1, hpart2 hthresh'⟩

end NonVacuityWitness

end Papers.arxiv_2305_05448
