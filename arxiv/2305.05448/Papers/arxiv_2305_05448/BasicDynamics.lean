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

public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Papers.arxiv_2305_05448.Defs

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Basic Properties and Convergence Rate of Weight-Normalized Gradient Flow

This module formalizes Section 3.1 of *Robust Implicit Regularization via Weight Normalization*
(`arXiv:2305.05448v4`), establishing the fundamental dynamical properties of the weight-normalized
gradient flow (`IsWnGradientFlow`):

- Norm conservation $\|\mathbf{u}(t)\|_2 = \|\mathbf{u}(0)\|_2$ for all $t \ge 0$
  (`\ref{lemma:constant_norm}`).
- Scale invariance under learning-rate rescaling $\eta_{\mathbf{u}} \mapsto \alpha^2
  \eta_{\mathbf{u}}$ and $\mathbf{u}(0) \mapsto \alpha \mathbf{u}(0)$ for $\alpha > 0$
  (`\ref{lemma:rescaled_learning_rate}`).
- Strict sign preservation $r(t) > 0$ and $\mathbf{u}(t) > 0$ for all $t \ge 0$ when $L \ge 2$
  (`\ref{lemma:non_negative}`).
- Monotone non-increase of the loss $\widetilde{\mathcal{L}}(r(t), \mathbf{u}(t))$ along the flow
  (`\ref{lemma:loss_non_increasing}`).
- Linear convergence rates on time intervals where active coordinates are uniformly bounded away
  from zero, both for full-rank column submatrices $\mathbf{A}_I$ (`\ref{lemma:Convergence rate}`)
  and via the smallest positive singular value $\sigma_{\min}^+(\mathbf{A})$ without full-rank
  assumptions.

## Main declarations

- `Papers.arxiv_2305_05448.constant_norm`
- `Papers.arxiv_2305_05448.polarParam_smul_right`
- `Papers.arxiv_2305_05448.gradWnLossR_smul_right`
- `Papers.arxiv_2305_05448.gradWnLossU_smul_right`
- `Papers.arxiv_2305_05448.isWnGradientFlow_smul_of_isWnGradientFlow`
- `Papers.arxiv_2305_05448.rescaled_learning_rate`
- `Papers.arxiv_2305_05448.non_negative`
- `Papers.arxiv_2305_05448.hasDerivAt_wnLoss_flow`
- `Papers.arxiv_2305_05448.deriv_wnLoss_nonpos`
- `Papers.arxiv_2305_05448.wnLoss_antitoneOn`
- `Papers.arxiv_2305_05448.convergence_rate`
- `Papers.arxiv_2305_05448.convergence_rate_of_minPosSingularValue`

## Source correspondence

- `\label{lemma:rescaled_learning_rate}` (`main.tex:561-567`, `1354-1378`):
  `isWnGradientFlow_smul_of_isWnGradientFlow`, `rescaled_learning_rate`.
- `\label{lemma:constant_norm}` (`main.tex:574-576`, `1380-1390`): `constant_norm`.
- `\label{lemma:non_negative}` (`main.tex:585-587`, `1392-1407`): `non_negative`.
- `\label{lemma:loss_non_increasing}` (`main.tex:598-600`, `1409-1419`):
  `hasDerivAt_wnLoss_flow`, `deriv_wnLoss_nonpos`, `wnLoss_antitoneOn`.
- `\label{lemma:Convergence rate}` (`main.tex:605-611`, `1441-1452`):
  `convergence_rate`, `convergence_rate_of_minPosSingularValue`.

## Formalization notes

- In `\label{lemma:Convergence rate}` (`main.tex:608`), the displayed exponential rate prints
  $c_{\mathbf{x}}^2$ in place of $c_{\mathbf{x}}^{2L-2}$, whereas the proof (`main.tex:1441`,
  `1452`) derives $c_{\mathbf{x}}^{2L-2}$. `convergence_rate` formalizes the proved exponent
  `2 * L - 2`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology Real
open scoped InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2305_05448

/-! ### Norm Conservation (`\ref{lemma:constant_norm}`) -/

section ConstantNorm

private lemma eq_of_hasDerivAt_zero_Ici {f : ℝ → ℝ}
    (hf : ∀ s ∈ Ici (0 : ℝ), HasDerivAt f 0 s) {t : ℝ} (ht : 0 ≤ t) :
    f t = f 0 := by
  have hcont : ContinuousOn f (Ici 0) := fun s hs ↦ (hf s hs).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Ici (0 : ℝ))) :=
    fun s hs ↦ (hf s (interior_subset hs)).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff fun s hs ↦
      by rw [(hf s (interior_subset hs)).deriv]
  have hanti : AntitoneOn f (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont hdiff fun s hs ↦
      by rw [(hf s (interior_subset hs)).deriv]
  exact le_antisymm (hanti self_mem_Ici ht ht) (hmono self_mem_Ici ht ht)

private lemma inner_self_gradWnLossU {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (L : ℕ) (r : ℝ) (u : EuclideanSpace ℝ (Fin N)) :
    ⟪u, gradWnLossU A b L r u⟫_ℝ = 0 := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [gradWnLossU_def, inner_smul_right, inner_self_sub_projU hu, mul_zero]

/-- Norm conservation along the weight-normalized gradient flow:
$\|\mathbf{u}(t)\|_2 = \|\mathbf{u}(0)\|_2$ for all $t \ge 0$ (`\ref{lemma:constant_norm}`). -/
theorem constant_norm {M N : ℕ} {A : Matrix (Fin M) (Fin N) ℝ} {b : EuclideanSpace ℝ (Fin M)}
    {L : ℕ} {ηr ηu : ℝ → ℝ} {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hflow : IsWnGradientFlow A b L ηr ηu r u) {t : ℝ} (ht : 0 ≤ t) :
    ‖u t‖ = ‖u 0‖ := by
  rw [isWnGradientFlow_def] at hflow
  have hderiv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt (fun τ ↦ ‖u τ‖ ^ 2) 0 s := by
    intro s hs
    have hsq := (hflow s hs).2.norm_sq
    have hzero : (2 : ℝ) * ⟪u s, -ηu s • gradWnLossU A b L (r s) (u s)⟫_ℝ = 0 := by
      rw [inner_smul_right, inner_self_gradWnLossU, mul_zero, mul_zero]
    rwa [hzero] at hsq
  have hconst : ‖u t‖ ^ 2 = ‖u 0‖ ^ 2 := eq_of_hasDerivAt_zero_Ici hderiv ht
  nlinarith [norm_nonneg (u t), norm_nonneg (u 0)]

end ConstantNorm

/-! ### Learning-Rate Rescaling and Trajectory Uniqueness (`\ref{lemma:rescaled_learning_rate}`) -/

section RescaledLearningRate

/-- Positive scaling invariance of the polar parameterization in $\mathbf{u}$. -/
theorem polarParam_smul_right {N : ℕ} (r : ℝ) {α : ℝ} (hα : 0 < α)
    (u : EuclideanSpace ℝ (Fin N)) :
    polarParam r (α • u) = polarParam r u := by
  ext i
  simp only [polarParam_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hα, PiLp.smul_apply,
    smul_eq_mul]
  by_cases hnorm : ‖u‖ = 0
  · simp [hnorm]
  · field_simp [ne_of_gt hα, hnorm]

/-- Scale invariance of $\nabla_r \widetilde{\mathcal{L}}(r, \mathbf{u})$ under
$\mathbf{u} \mapsto \alpha \mathbf{u}$ ($\alpha > 0$). -/
theorem gradWnLossR_smul_right {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (L : ℕ) (r : ℝ) {α : ℝ} (hα : 0 < α)
    (u : EuclideanSpace ℝ (Fin N)) :
    gradWnLossR A b L r (α • u) = gradWnLossR A b L r u := by
  simp only [gradWnLossR_def, polarParam_smul_right r hα u, norm_smul, Real.norm_eq_abs,
    abs_of_pos hα, inner_smul_left, RCLike.conj_to_real]
  by_cases hnorm : ‖u‖ = 0
  · simp [hnorm]
  · field_simp [ne_of_gt hα, hnorm]

private lemma projU_smul_right {N : ℕ} {α : ℝ} (hα : 0 < α)
    (u y : EuclideanSpace ℝ (Fin N)) :
    projU (α • u) y = projU u y := by
  ext i
  simp only [projU_apply, inner_smul_left, RCLike.conj_to_real, norm_smul, Real.norm_eq_abs,
    abs_of_pos hα, PiLp.smul_apply, smul_eq_mul]
  by_cases hnorm : ‖u‖ = 0
  · simp [hnorm]
  · field_simp [ne_of_gt hα, hnorm]

/-- Homogeneity $\nabla_{\mathbf{u}} \widetilde{\mathcal{L}}(r, \alpha \mathbf{u}) =
\alpha^{-1} \nabla_{\mathbf{u}} \widetilde{\mathcal{L}}(r, \mathbf{u})$ for $\alpha > 0$. -/
theorem gradWnLossU_smul_right {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (L : ℕ) (r : ℝ) {α : ℝ} (hα : 0 < α)
    (u : EuclideanSpace ℝ (Fin N)) :
    gradWnLossU A b L r (α • u) = α⁻¹ • gradWnLossU A b L r u := by
  simp only [gradWnLossU_def, polarParam_smul_right r hα u, projU_smul_right hα, norm_smul,
    Real.norm_eq_abs, abs_of_pos hα, smul_smul]
  congr 1
  by_cases hnorm : ‖u‖ = 0
  · simp [hnorm]
  · field_simp [ne_of_gt hα, hnorm]

/-- If $(r, \mathbf{u})$ solves the weight-normalized gradient flow with rates
$(\eta_r, \eta_{\mathbf{u}})$, then $(r, \alpha \mathbf{u})$ solves the flow with rates
$(\eta_r, \alpha^2 \eta_{\mathbf{u}})$ (`\ref{lemma:rescaled_learning_rate}`). -/
theorem isWnGradientFlow_smul_of_isWnGradientFlow {M N : ℕ} {A : Matrix (Fin M) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin M)} {L : ℕ} {ηr ηu : ℝ → ℝ}
    {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hflow : IsWnGradientFlow A b L ηr ηu r u) {α : ℝ} (hα : 0 < α) :
    IsWnGradientFlow A b L ηr (fun t ↦ α ^ 2 * ηu t) r (fun t ↦ α • u t) ∧
      ∀ t, polarParam (r t) (α • u t) = polarParam (r t) (u t) := by
  rw [isWnGradientFlow_def] at hflow ⊢
  refine ⟨fun t ht ↦ ⟨?_, ?_⟩, fun t ↦ polarParam_smul_right (r t) hα (u t)⟩
  · rw [gradWnLossR_smul_right A b L (r t) hα (u t)]
    exact (hflow t ht).1
  · rw [gradWnLossU_smul_right A b L (r t) hα (u t), smul_smul]
    have hcoeff : -(α ^ 2 * ηu t) * α⁻¹ = α * (-ηu t) := by field_simp [ne_of_gt hα]
    rw [hcoeff, ← smul_smul]
    exact ((hflow t ht).2).const_smul α

private lemma contDiffAt_wnLoss_grads {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (L : ℕ) {p : ℝ × EuclideanSpace ℝ (Fin N)} (hp : p.2 ≠ 0) :
    ContDiffAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
      (gradWnLossR A b L q.1 q.2, gradWnLossU A b L q.1 q.2)) p := by
  have h1 : ContDiffAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ q.1) p :=
    contDiff_fst.contDiffAt
  have h2 : ContDiffAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ q.2) p :=
    contDiff_snd.contDiffAt
  have hnorm : ContDiffAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ ‖q.2‖) p :=
    (contDiffAt_norm ℝ hp).comp p h2
  have hnorm_ne : ‖p.2‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  have hpolar : ContDiffAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ polarParam q.1 q.2) p := by
    have hfun : (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ polarParam q.1 q.2) =
        (fun q ↦ (q.1 / ‖q.2‖) • q.2) := funext fun q ↦ polarParam_def q.1 q.2
    rw [hfun]; exact (h1.div hnorm hnorm_ne).smul h2
  have htoLp : ContDiff ℝ 1 ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm) :=
    ContinuousLinearEquiv.contDiff _
  have hpowL : ContDiffAt ℝ 1
      (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ hadamardPowNat (polarParam q.1 q.2) L) p := by
    have hfun : (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ hadamardPowNat (polarParam q.1 q.2) L) =
        (fun q ↦ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm
          (fun i : Fin N ↦ polarParam q.1 q.2 i ^ L)) :=
      funext fun q ↦ hadamardPowNat_def (polarParam q.1 q.2) L
    rw [hfun]
    refine htoLp.contDiffAt.comp p (contDiffAt_pi.mpr fun i ↦ ?_)
    exact ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff.contDiffAt.comp p
      hpolar).pow L
  have hres : ContDiffAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
      Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (polarParam q.1 q.2) L) - b)) p := by
    have hlin : ContDiff ℝ 1
        (Aᵀ.toEuclideanLin.comp A.toEuclideanLin).toContinuousLinearMap :=
      ContinuousLinearMap.contDiff _
    have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
        Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (polarParam q.1 q.2) L) - b)) =
        (fun q ↦ (Aᵀ.toEuclideanLin.comp A.toEuclideanLin).toContinuousLinearMap
          (hadamardPowNat (polarParam q.1 q.2) L) - Aᵀ.toEuclideanLin b) := by
      ext q i; simp [map_sub]
    rw [heq]; exact (hlin.contDiffAt.comp p hpowL).sub contDiffAt_const
  have hgradF : ContDiffAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
      gradFactorizedLoss A b L (polarParam q.1 q.2)) p := by
    have hfun : (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
        gradFactorizedLoss A b L (polarParam q.1 q.2)) =
        (fun q ↦ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm
          (fun i : Fin N ↦
            Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (polarParam q.1 q.2) L) - b) i *
              polarParam q.1 q.2 i ^ (L - 1))) := by
      ext q i; simp [gradFactorizedLoss_apply]
    rw [hfun]
    refine htoLp.contDiffAt.comp p (contDiffAt_pi.mpr fun i ↦ ?_)
    have hc1 :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff.contDiffAt.comp p hres
    have hc2 :=
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff.contDiffAt.comp p
        hpolar).pow (L - 1)
    exact hc1.mul hc2
  have hgradR : ContDiffAt ℝ 1
      (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ gradWnLossR A b L q.1 q.2) p := by
    have hfun : (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ gradWnLossR A b L q.1 q.2) =
        (fun q ↦ (1 / ‖q.2‖) * ⟪q.2, gradFactorizedLoss A b L (polarParam q.1 q.2)⟫_ℝ) :=
      funext fun q ↦ gradWnLossR_def A b L q.1 q.2
    rw [hfun]; exact (contDiffAt_const.div hnorm hnorm_ne).mul (h2.inner ℝ hgradF)
  have hprojU : ContDiffAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
      projU q.2 (gradFactorizedLoss A b L (polarParam q.1 q.2))) p := by
    have hfun : (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
        projU q.2 (gradFactorizedLoss A b L (polarParam q.1 q.2))) =
        (fun q ↦ (⟪q.2, gradFactorizedLoss A b L (polarParam q.1 q.2)⟫_ℝ / ‖q.2‖ ^ 2) • q.2) := by
      ext q i; simp only [projU_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hfun]; exact ((h2.inner ℝ hgradF).div (hnorm.pow 2) (pow_ne_zero 2 hnorm_ne)).smul h2
  have hgradU : ContDiffAt ℝ 1
      (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ gradWnLossU A b L q.1 q.2) p := by
    have hfun : (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ gradWnLossU A b L q.1 q.2) =
        (fun q ↦ (q.1 / ‖q.2‖) •
          (gradFactorizedLoss A b L (polarParam q.1 q.2) -
            projU q.2 (gradFactorizedLoss A b L (polarParam q.1 q.2)))) :=
      funext fun q ↦ gradWnLossU_def A b L q.1 q.2
    rw [hfun]; exact (h1.div hnorm hnorm_ne).smul (hgradF.sub hprojU)
  exact hgradR.prodMk hgradU

private lemma exists_lipschitzOnWith_wnLoss_grads {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (L : ℕ) {R c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
        (gradWnLossR A b L q.1 q.2, gradWnLossU A b L q.1 q.2))
      (Metric.closedBall (0 : ℝ × EuclideanSpace ℝ (Fin N)) R ∩ {q | c ≤ ‖q.2‖}) := by
  let U : Set (ℝ × EuclideanSpace ℝ (Fin N)) := {q | q.2 ≠ 0}
  have hU_open : IsOpen U := isOpen_ne.preimage continuous_snd
  have hloc : LocallyLipschitzOn U (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
      (gradWnLossR A b L q.1 q.2, gradWnLossU A b L q.1 q.2)) := by
    intro p hp
    obtain ⟨ε, hε_pos, hball_sub⟩ := Metric.isOpen_iff.mp hU_open p hp
    have hcd : ContDiffOn ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
        (gradWnLossR A b L q.1 q.2, gradWnLossU A b L q.1 q.2)) (Metric.ball p ε) :=
      fun q hq ↦ (contDiffAt_wnLoss_grads A b L (hball_sub hq)).contDiffWithinAt
    obtain ⟨K, t, ht, hlip⟩ :=
      (hcd.locallyLipschitzOn (convex_ball p ε)) (Metric.mem_ball_self hε_pos)
    obtain ⟨W, hW_open, hpW, hW_sub⟩ := mem_nhdsWithin.mp ht
    have ht_nhds : t ∈ 𝓝 p :=
      Filter.mem_of_superset ((hW_open.inter Metric.isOpen_ball).mem_nhds
        ⟨hpW, Metric.mem_ball_self hε_pos⟩) hW_sub
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht_nhds, hlip⟩
  have hS_compact : IsCompact
      (Metric.closedBall (0 : ℝ × EuclideanSpace ℝ (Fin N)) R ∩ {q | c ≤ ‖q.2‖}) :=
    (isCompact_closedBall _ R).inter_right (isClosed_le continuous_const continuous_snd.norm)
  have hS_sub : Metric.closedBall (0 : ℝ × EuclideanSpace ℝ (Fin N)) R ∩ {q | c ≤ ‖q.2‖} ⊆ U := by
    rintro q ⟨_, (hq : c ≤ ‖q.2‖)⟩ hzero; rw [hzero, norm_zero] at hq; linarith
  exact LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS_compact (hloc.mono hS_sub)

/-- Uniqueness up to positive scaling when $\eta_{\mathbf{u}}$ is rescaled by $\alpha^2$ and
$\mathbf{u}(0)$ is rescaled by $\alpha > 0$ (`\ref{lemma:rescaled_learning_rate}`). -/
theorem rescaled_learning_rate {M N : ℕ} {A : Matrix (Fin M) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin M)} {L : ℕ} {α : ℝ} (hα : 0 < α)
    {ηr ηu : ℝ → ℝ} (hηr : ContinuousOn ηr (Set.Ici 0)) (hηu : ContinuousOn ηu (Set.Ici 0))
    {r rα : ℝ → ℝ} {u uα : ℝ → EuclideanSpace ℝ (Fin N)}
    (hflow : IsWnGradientFlow A b L ηr ηu r u)
    (hflowα : IsWnGradientFlow A b L ηr (fun t ↦ α ^ 2 * ηu t) rα uα)
    (hu0 : u 0 ≠ 0) (hr0 : rα 0 = r 0) (hu0α : uα 0 = α • u 0) {t : ℝ} (ht : 0 ≤ t) :
    rα t = r t ∧ uα t = α • u t ∧ polarParam (r t) (u t) = polarParam (rα t) (uα t) := by
  let uScaled : ℝ → EuclideanSpace ℝ (Fin N) := fun s ↦ α • u s
  have hflow_smul := (isWnGradientFlow_smul_of_isWnGradientFlow hflow hα).1
  have hflow_smul_rw := isWnGradientFlow_def A b L ηr (fun s ↦ α ^ 2 * ηu s) r uScaled ▸ hflow_smul
  have hflowα_rw := isWnGradientFlow_def A b L ηr (fun s ↦ α ^ 2 * ηu s) rα uα ▸ hflowα
  let f : ℝ → ℝ × EuclideanSpace ℝ (Fin N) := fun s ↦ (r s, uScaled s)
  let g : ℝ → ℝ × EuclideanSpace ℝ (Fin N) := fun s ↦ (rα s, uα s)
  have hf_cont : ContinuousOn f (Icc 0 t) := fun s hs ↦
    ((hflow_smul_rw s hs.1).1.continuousAt.prodMk
      (hflow_smul_rw s hs.1).2.continuousAt).continuousWithinAt
  have hg_cont : ContinuousOn g (Icc 0 t) := fun s hs ↦
    ((hflowα_rw s hs.1).1.continuousAt.prodMk
      (hflowα_rw s hs.1).2.continuousAt).continuousWithinAt
  obtain ⟨Rf, hRf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
  obtain ⟨Rg, hRg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  let R : ℝ := max Rf Rg
  let c : ℝ := α * ‖u 0‖
  let S : Set (ℝ × EuclideanSpace ℝ (Fin N)) :=
    Metric.closedBall (0 : ℝ × EuclideanSpace ℝ (Fin N)) R ∩ {q | c ≤ ‖q.2‖}
  have hfs : ∀ s ∈ Ico 0 t, f s ∈ S := fun s hs ↦
    ⟨Metric.mem_closedBall.mpr ((dist_zero_right (f s)).symm ▸
      (hRf s (Ico_subset_Icc_self hs)).trans (le_max_left Rf Rg)), by
      have hnorm : ‖uScaled s‖ = c := by
        rw [constant_norm hflow_smul hs.1]
        simp [c, norm_smul, Real.norm_eq_abs, abs_of_pos hα]
      simp [f, hnorm]⟩
  have hgs : ∀ s ∈ Ico 0 t, g s ∈ S := fun s hs ↦
    ⟨Metric.mem_closedBall.mpr ((dist_zero_right (g s)).symm ▸
      (hRg s (Ico_subset_Icc_self hs)).trans (le_max_right Rf Rg)), by
      have hnorm : ‖uα s‖ = c := by
        rw [constant_norm hflowα hs.1, hu0α]
        simp [c, norm_smul, Real.norm_eq_abs, abs_of_pos hα]
      simp [g, hnorm]⟩
  obtain ⟨K₀, hlip₀⟩ :=
    exists_lipschitzOnWith_wnLoss_grads A b L (mul_pos hα (norm_pos_iff.mpr hu0))
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hηr.mono Icc_subset_Ici_self)
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (hηu.mono Icc_subset_Ici_self)
  let Mη : ℝ := max 0 (max M₁ (α ^ 2 * M₂))
  have hMη_nonneg : 0 ≤ Mη := le_max_left 0 _
  let K : ℝ≥0 := Real.toNNReal Mη * K₀
  have hK_coe : (K : ℝ) = Mη * (K₀ : ℝ) := by
    dsimp only [K]; rw [NNReal.coe_mul, Real.coe_toNNReal Mη hMη_nonneg]
  let v : ℝ → ℝ × EuclideanSpace ℝ (Fin N) → ℝ × EuclideanSpace ℝ (Fin N) :=
    fun s q ↦ (-ηr s * gradWnLossR A b L q.1 q.2, -(α ^ 2 * ηu s) • gradWnLossU A b L q.1 q.2)
  have hv : ∀ s ∈ Ico 0 t, LipschitzOnWith K (v s) S := by
    intro s hs
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro p hp q hq
    have hgrad := (lipschitzOnWith_iff_dist_le_mul.mp hlip₀) p hp q hq
    have hsIcc : s ∈ Icc 0 t := Ico_subset_Icc_self hs
    have hηr_le : |ηr s| ≤ Mη :=
      (by simpa [Real.norm_eq_abs] using hM₁ s hsIcc : |ηr s| ≤ M₁).trans
        ((le_max_left M₁ _).trans (le_max_right 0 _))
    have hηu_le : α ^ 2 * |ηu s| ≤ Mη :=
      (mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hM₂ s hsIcc)
        (sq_nonneg α)).trans ((le_max_right M₁ _).trans (le_max_right 0 _))
    rw [Prod.dist_eq, max_le_iff]
    refine ⟨?_, ?_⟩
    · have hd1 : dist (-ηr s * gradWnLossR A b L p.1 p.2) (-ηr s * gradWnLossR A b L q.1 q.2) =
          |ηr s| * dist (gradWnLossR A b L p.1 p.2) (gradWnLossR A b L q.1 q.2) := by
        rw [Real.dist_eq, Real.dist_eq, show -ηr s * gradWnLossR A b L p.1 p.2 -
          -ηr s * gradWnLossR A b L q.1 q.2 = (-ηr s) * (gradWnLossR A b L p.1 p.2 -
          gradWnLossR A b L q.1 q.2) by ring, abs_mul, abs_neg]
      rw [hd1]
      calc |ηr s| * dist (gradWnLossR A b L p.1 p.2) (gradWnLossR A b L q.1 q.2)
          ≤ Mη * ((K₀ : ℝ) * dist p q) :=
            mul_le_mul hηr_le ((le_max_left _ _).trans hgrad) dist_nonneg hMη_nonneg
        _ = (K : ℝ) * dist p q := by rw [hK_coe, mul_assoc]
    · have hd2 : dist (-(α ^ 2 * ηu s) • gradWnLossU A b L p.1 p.2)
            (-(α ^ 2 * ηu s) • gradWnLossU A b L q.1 q.2) =
          (α ^ 2 * |ηu s|) * dist (gradWnLossU A b L p.1 p.2) (gradWnLossU A b L q.1 q.2) := by
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg, abs_mul,
          abs_of_pos (sq_pos_of_pos hα)]
      rw [hd2]
      calc (α ^ 2 * |ηu s|) * dist (gradWnLossU A b L p.1 p.2) (gradWnLossU A b L q.1 q.2)
          ≤ Mη * ((K₀ : ℝ) * dist p q) :=
            mul_le_mul hηu_le ((le_max_right _ _).trans hgrad) dist_nonneg hMη_nonneg
        _ = (K : ℝ) * dist p q := by rw [hK_coe, mul_assoc]
  have hf' : ∀ s ∈ Ico 0 t, HasDerivWithinAt f (v s (f s)) (Ici s) s := fun s hs ↦ by
    have hpair := ((hflow_smul_rw s hs.1).1.hasFDerivAt.prodMk
      (hflow_smul_rw s hs.1).2.hasFDerivAt).hasDerivAt
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul] at hpair
    exact hpair.hasDerivWithinAt
  have hg' : ∀ s ∈ Ico 0 t, HasDerivWithinAt g (v s (g s)) (Ici s) s := fun s hs ↦ by
    have hpair := ((hflowα_rw s hs.1).1.hasFDerivAt.prodMk
      (hflowα_rw s hs.1).2.hasFDerivAt).hasDerivAt
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul] at hpair
    exact hpair.hasDerivWithinAt
  have h0 : dist (f 0) (g 0) ≤ 0 := by
    have hfg0 : f 0 = g 0 := Prod.ext hr0.symm hu0α.symm
    simp [hfg0]
  have hdist := dist_le_of_trajectories_ODE_of_mem hv hf_cont hf' hfs hg_cont hg' hgs h0 t
    ⟨ht, le_rfl⟩
  rw [zero_mul, dist_le_zero] at hdist
  have hr_eq : rα t = r t := (congrArg Prod.fst hdist).symm
  have hu_eq : uα t = α • u t := (congrArg Prod.snd hdist).symm
  refine ⟨hr_eq, hu_eq, ?_⟩
  rw [hr_eq, hu_eq, polarParam_smul_right (r t) hα (u t)]

end RescaledLearningRate

/-! ### Strict Positivity Preservation (`\ref{lemma:non_negative}`) -/

section NonNegative

private lemma integrating_factor_pos {y a : ℝ → ℝ} (ha : ContinuousOn a (Ici 0))
    (hy : ∀ s ∈ Ici (0 : ℝ), HasDerivAt y (-a s * y s) s) (hy0 : 0 < y 0)
    {t : ℝ} (ht : 0 ≤ t) :
    0 < y t := by
  let aExt : ℝ → ℝ := fun τ ↦ a (max 0 τ)
  have haExt_cont : Continuous aExt :=
    ha.comp_continuous (continuous_const.max continuous_id) (fun τ ↦ le_max_left 0 τ)
  have hderiv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivAt (fun τ ↦ y τ * Real.exp (∫ σ in (0 : ℝ)..τ, aExt σ)) 0 s := by
    intro s hs
    have hint := intervalIntegral.integral_hasDerivAt_right (haExt_cont.intervalIntegrable 0 s)
      (haExt_cont.stronglyMeasurableAtFilter volume (𝓝 s)) haExt_cont.continuousAt
    have hmul := (hy s hs).mul hint.exp
    have hzero : (-a s * y s) * Real.exp (∫ σ in (0 : ℝ)..s, aExt σ) +
        y s * (Real.exp (∫ σ in (0 : ℝ)..s, aExt σ) * aExt s) = 0 := by
      have : aExt s = a s := by simp [aExt, max_eq_right hs]
      rw [this]; ring
    rwa [hzero] at hmul
  have hconst : y t * Real.exp (∫ σ in (0 : ℝ)..t, aExt σ) =
      y 0 * Real.exp (∫ σ in (0 : ℝ)..(0 : ℝ), aExt σ) := eq_of_hasDerivAt_zero_Ici hderiv ht
  rw [intervalIntegral.integral_same, Real.exp_zero, mul_one] at hconst
  nlinarith [Real.exp_pos (∫ σ in (0 : ℝ)..t, aExt σ)]

/-- Strict positivity preservation along the weight-normalized gradient flow for $L \ge 2$:
if $r(0) > 0$ and $\mathbf{u}(0) > 0$, then $r(t) > 0$ and $\mathbf{u}(t) > 0$ for all $t \ge 0$
(`\ref{lemma:non_negative}`). -/
theorem non_negative {M N : ℕ} {A : Matrix (Fin M) (Fin N) ℝ} {b : EuclideanSpace ℝ (Fin M)}
    {L : ℕ} (hL : 2 ≤ L) {ηr ηu : ℝ → ℝ} (hηr : ContinuousOn ηr (Set.Ici 0))
    (hηu : ContinuousOn ηu (Set.Ici 0)) {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hflow : IsWnGradientFlow A b L ηr ηu r u) (hr0 : 0 < r 0) (hu0 : isPosVec (u 0))
    {t : ℝ} (ht : 0 ≤ t) :
    0 < r t ∧ isPosVec (u t) := by
  have hflow_rw := isWnGradientFlow_def A b L ηr ηu r u ▸ hflow
  rw [isPosVec_iff] at hu0 ⊢
  by_cases hN : N = 0
  · subst hN
    refine ⟨?_, fun i ↦ Fin.elim0 i⟩
    have hconst : r t = r 0 := eq_of_hasDerivAt_zero_Ici (fun s hs ↦ by
      have hzero : -ηr s * gradWnLossR A b L (r s) (u s) = 0 := by
        simp [gradWnLossR_def, PiLp.inner_apply]
      simpa [hzero] using (hflow_rw s hs).1) ht
    rwa [hconst]
  · have hu0_ne : u 0 ≠ 0 := fun hz ↦ by
      have hpos := hu0 ⟨0, Nat.pos_of_ne_zero hN⟩; rw [hz] at hpos; simp at hpos
    have hu_norm_ne : ∀ s ∈ Ici (0 : ℝ), ‖u s‖ ≠ 0 := fun s hs ↦ by
      rw [constant_norm hflow hs]; exact norm_ne_zero_iff.mpr hu0_ne
    have hr_cont : ContinuousOn r (Ici 0) :=
      fun s hs ↦ (hflow_rw s hs).1.continuousAt.continuousWithinAt
    have hu_cont : ContinuousOn u (Ici 0) :=
      fun s hs ↦ (hflow_rw s hs).2.continuousAt.continuousWithinAt
    have hpolar_cont : ContinuousOn (fun s ↦ polarParam (r s) (u s)) (Ici 0) := by
      have hfun : (fun s ↦ polarParam (r s) (u s)) = (fun s ↦ (r s / ‖u s‖) • u s) :=
        funext fun s ↦ polarParam_def (r s) (u s)
      rw [hfun]; exact (hr_cont.div hu_cont.norm hu_norm_ne).smul hu_cont
    have hxCoord : ∀ j : Fin N, ContinuousOn (fun s ↦ polarParam (r s) (u s) j) (Ici 0) :=
      fun j ↦ (PiLp.continuous_apply 2 _ j).comp_continuousOn hpolar_cont
    have htoLp_cont : Continuous ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm) :=
      ContinuousLinearEquiv.continuous _
    have hpowL_cont : ContinuousOn (fun s ↦ hadamardPowNat (polarParam (r s) (u s)) L) (Ici 0) := by
      have hfun : (fun s ↦ hadamardPowNat (polarParam (r s) (u s)) L) =
          (fun s ↦ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm
            (fun i : Fin N ↦ polarParam (r s) (u s) i ^ L)) :=
        funext fun s ↦ hadamardPowNat_def (polarParam (r s) (u s)) L
      rw [hfun]; exact htoLp_cont.comp_continuousOn (continuousOn_pi.mpr fun i ↦ (hxCoord i).pow L)
    let gVec : ℝ → EuclideanSpace ℝ (Fin M) :=
      fun s ↦ A.toEuclideanLin (hadamardPowNat (polarParam (r s) (u s)) L) - b
    have hgVec_cont : ContinuousOn gVec (Ici 0) :=
      (A.toEuclideanLin.continuous_of_finiteDimensional.comp_continuousOn hpowL_cont).sub
        continuousOn_const
    have hgCoord : ∀ j : Fin N, ContinuousOn (fun s ↦ (Aᵀ.toEuclideanLin (gVec s)) j) (Ici 0) :=
      fun j ↦ (PiLp.continuous_apply 2 _ j).comp_continuousOn
        (Aᵀ.toEuclideanLin.continuous_of_finiteDimensional.comp_continuousOn hgVec_cont)
    have hL1 : L - 1 = (L - 2) + 1 := by omega
    let ψr : ℝ → ℝ := fun s ↦
      (1 / ‖u s‖ ^ 2) * ∑ i : Fin N,
        u s i ^ 2 * ((Aᵀ.toEuclideanLin (gVec s)) i * (polarParam (r s) (u s) i) ^ (L - 2))
    have hψr_cont : ContinuousOn ψr (Ici 0) := by
      have hsum_cont : ContinuousOn (fun s ↦ ∑ i : Fin N,
          u s i ^ 2 * ((Aᵀ.toEuclideanLin (gVec s)) i * (polarParam (r s) (u s) i) ^ (L - 2)))
          (Ici 0) := by
        refine Finset.induction_on Finset.univ continuousOn_const fun a S ha ih ↦ ?_
        have hterm := (((PiLp.continuous_apply 2 _ a).comp_continuousOn hu_cont).pow 2).mul
          ((hgCoord a).mul ((hxCoord a).pow (L - 2)))
        exact (hterm.add ih).congr fun s _ ↦ by simp [Finset.sum_insert ha]
      exact (continuousOn_const.div (hu_cont.norm.pow 2)
        (fun s hs ↦ pow_ne_zero 2 (hu_norm_ne s hs))).mul hsum_cont
    have hgradR_fac : ∀ s : ℝ, gradWnLossR A b L (r s) (u s) = r s * ψr s := fun s ↦ by
      simp only [gradWnLossR_def, PiLp.inner_apply, gradFactorizedLoss_apply, gVec, ψr,
        Finset.mul_sum, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hL1, pow_succ]; simp only [polarParam_apply]; ring
    have hr_pos : 0 < r t := integrating_factor_pos (y := r) (hηr.mul hψr_cont) (fun s hs ↦ by
      have h1 := (hflow_rw s hs).1; rw [hgradR_fac s] at h1
      convert h1 using 1; dsimp only [Pi.mul_apply]; ring) hr0 ht
    refine ⟨hr_pos, fun i ↦ ?_⟩
    let ψu : ℝ → ℝ := fun s ↦
      (r s / ‖u s‖) *
        ((Aᵀ.toEuclideanLin (gVec s)) i * (r s / ‖u s‖) * (polarParam (r s) (u s) i) ^ (L - 2) -
          ⟪u s, gradFactorizedLoss A b L (polarParam (r s) (u s))⟫_ℝ / ‖u s‖ ^ 2)
    have hgradF_cont : ContinuousOn
        (fun s ↦ gradFactorizedLoss A b L (polarParam (r s) (u s))) (Ici 0) := by
      have hfun : (fun s ↦ gradFactorizedLoss A b L (polarParam (r s) (u s))) =
          (fun s ↦ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm
            (fun j : Fin N ↦
              (Aᵀ.toEuclideanLin (gVec s)) j * polarParam (r s) (u s) j ^ (L - 1))) := by
        ext s j; simp [gradFactorizedLoss_apply, gVec]
      rw [hfun]
      exact htoLp_cont.comp_continuousOn
        (continuousOn_pi.mpr fun j ↦ (hgCoord j).mul ((hxCoord j).pow (L - 1)))
    have hψu_cont : ContinuousOn ψu (Ici 0) :=
      (hr_cont.div hu_cont.norm hu_norm_ne).mul
        ((((hgCoord i).mul (hr_cont.div hu_cont.norm hu_norm_ne)).mul
          ((hxCoord i).pow (L - 2))).sub
          ((hu_cont.inner hgradF_cont).div (hu_cont.norm.pow 2)
            (fun s hs ↦ pow_ne_zero 2 (hu_norm_ne s hs))))
    have hgradU_fac : ∀ s : ℝ, gradWnLossU A b L (r s) (u s) i = u s i * ψu s := fun s ↦ by
      simp only [gradWnLossU_def, projU_apply, gradFactorizedLoss_apply, gVec, ψu,
        PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [hL1, pow_succ]; simp only [polarParam_apply]; ring
    refine integrating_factor_pos (y := fun τ ↦ u τ i) (hηu.mul hψu_cont) (fun s hs ↦ ?_)
      (hu0 i) ht
    have h2 : HasDerivAt (fun τ ↦ u τ i) ((-ηu s • gradWnLossU A b L (r s) (u s)) i) s :=
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
        s (hflow_rw s hs).2)
    simp only [PiLp.smul_apply, smul_eq_mul, hgradU_fac s] at h2
    convert h2 using 1; dsimp only [Pi.mul_apply]; ring

end NonNegative

/-! ### Non-Increasing Loss (`\ref{lemma:loss_non_increasing}`) -/

section LossNonIncreasing

/-- Time derivative of $\widetilde{\mathcal{L}}(r(t), \mathbf{u}(t))$ along the weight-normalized
gradient flow (`\ref{lemma:loss_non_increasing}`). -/
theorem hasDerivAt_wnLoss_flow {M N : ℕ} {A : Matrix (Fin M) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin M)} {L : ℕ} (hL : 1 ≤ L) {ηr ηu : ℝ → ℝ}
    {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hflow : IsWnGradientFlow A b L ηr ηu r u) {t : ℝ} (ht : 0 ≤ t) (hut : u t ≠ 0) :
    HasDerivAt (fun s ↦ wnLoss A b L (r s) (u s))
      (-ηr t * gradWnLossR A b L (r t) (u t) ^ 2 -
        ηu t * ‖gradWnLossU A b L (r t) (u t)‖ ^ 2) t := by
  rw [isWnGradientFlow_def] at hflow
  have hcomp := hasDerivAt_wnLoss_comp A b hL (hflow t ht).1 (hflow t ht).2 hut
  convert hcomp using 1
  rw [inner_smul_right, real_inner_self_eq_norm_sq]; ring

/-- Non-positivity of the loss dissipation rate along the weight-normalized gradient flow
(`\ref{lemma:loss_non_increasing}`). -/
theorem deriv_wnLoss_nonpos {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (L : ℕ) (ηr ηu r : ℝ) (u : EuclideanSpace ℝ (Fin N))
    (hηr : 0 ≤ ηr) (hηu : 0 ≤ ηu) :
    -ηr * gradWnLossR A b L r u ^ 2 - ηu * ‖gradWnLossU A b L r u‖ ^ 2 ≤ 0 := by
  nlinarith [sq_nonneg (gradWnLossR A b L r u), sq_nonneg ‖gradWnLossU A b L r u‖]

/-- Monotone non-increase of $\widetilde{\mathcal{L}}(r(t), \mathbf{u}(t))$ for $t \ge 0$
(`\ref{lemma:loss_non_increasing}`). -/
theorem wnLoss_antitoneOn {M N : ℕ} {A : Matrix (Fin M) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin M)} {L : ℕ} (hL : 1 ≤ L) {ηr ηu : ℝ → ℝ}
    (hηr : ∀ t ≥ (0 : ℝ), 0 ≤ ηr t) (hηu : ∀ t ≥ (0 : ℝ), 0 ≤ ηu t)
    {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hflow : IsWnGradientFlow A b L ηr ηu r u) (hu0 : u 0 ≠ 0) :
    AntitoneOn (fun t ↦ wnLoss A b L (r t) (u t)) (Set.Ici 0) := by
  have hu_ne : ∀ t ≥ (0 : ℝ), u t ≠ 0 := by
    intro t ht hz
    have hnorm := constant_norm hflow ht
    rw [hz, norm_zero] at hnorm
    exact hu0 (norm_eq_zero.mp hnorm.symm)
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun s ↦ wnLoss A b L (r s) (u s))
      (-ηr t * gradWnLossR A b L (r t) (u t) ^ 2 -
        ηu t * ‖gradWnLossU A b L (r t) (u t)‖ ^ 2) t :=
    fun t ht ↦ hasDerivAt_wnLoss_flow hL hflow ht (hu_ne t ht)
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ ?_)
  rw [(hd t (interior_subset ht)).deriv]
  exact deriv_wnLoss_nonpos A b L (ηr t) (ηu t) (r t) (u t)
    (hηr t (interior_subset ht)) (hηu t (interior_subset ht))

end LossNonIncreasing

/-! ### Linear Convergence Rate (`\ref{lemma:Convergence rate}`) -/

section ConvergenceRate

private lemma dissipation_lower_bound {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (L : ℕ) (ηr ηu r : ℝ)
    {u : EuclideanSpace ℝ (Fin N)} (hu : ‖u‖ = 1) :
    min ηr (ηu * r ^ 2) * ‖gradFactorizedLoss A b L (polarParam r u)‖ ^ 2 ≤
      ηr * gradWnLossR A b L r u ^ 2 + ηu * ‖gradWnLossU A b L r u‖ ^ 2 := by
  set g := gradFactorizedLoss A b L (polarParam r u)
  have hR : gradWnLossR A b L r u ^ 2 = ⟪u, g⟫_ℝ ^ 2 := by rw [gradWnLossR_def, hu]; ring
  have hU : ‖gradWnLossU A b L r u‖ ^ 2 = r ^ 2 * ‖g - projU u g‖ ^ 2 := by
    rw [gradWnLossU_def, hu, div_one, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hproj_norm : ‖projU u g‖ ^ 2 = ⟪u, g⟫_ℝ ^ 2 := by
    rw [projU_apply, hu]; simp [norm_smul, Real.norm_eq_abs, hu, sq_abs]
  have horth : ⟪g - projU u g, projU u g⟫_ℝ = 0 := by
    rw [projU_apply, inner_smul_right, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_comm g u, real_inner_self_eq_norm_sq, hu]; ring
  have hpyth : ‖g‖ ^ 2 = ‖g - projU u g‖ ^ 2 + ⟪u, g⟫_ℝ ^ 2 := by
    have hdecomp : g = (g - projU u g) + projU u g := by abel
    conv_lhs => rw [hdecomp]
    rw [norm_add_sq_real, horth, mul_zero, add_zero, hproj_norm]
  rw [hR, hU, hpyth]
  have hmin1 : min ηr (ηu * r ^ 2) ≤ ηr := min_le_left _ _
  have hmin2 : min ηr (ηu * r ^ 2) ≤ ηu * r ^ 2 := min_le_right _ _
  nlinarith [sq_nonneg ⟪u, g⟫_ℝ, sq_nonneg ‖g - projU u g‖]

private lemma norm_sq_polarParam_ge_of_subset {N : ℕ} {r : ℝ} {u : EuclideanSpace ℝ (Fin N)}
    (hu : ‖u‖ = 1) {I : Finset (Fin N)} {cx : ℝ} (hcx : 0 ≤ cx)
    (hx : ∀ i ∈ I, cx ≤ |polarParam r u i|) :
    cx ^ 2 * (I.card : ℝ) ≤ r ^ 2 := by
  have hnorm_x : ‖polarParam r u‖ ^ 2 = r ^ 2 := by
    rw [polarParam_def, hu, div_one, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu, one_pow,
      mul_one]
  rw [← hnorm_x, EuclideanSpace.norm_sq_eq]
  have hsum_le : ∑ i ∈ I, cx ^ 2 ≤ ∑ i : Fin N, ‖polarParam r u i‖ ^ 2 :=
    (Finset.sum_le_sum fun i hi ↦ by
      rw [Real.norm_eq_abs]
      exact sq_le_sq.mpr (by rw [abs_of_nonneg hcx, abs_abs]; exact hx i hi)).trans
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)
  simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hsum_le

private lemma grad_norm_sq_ge_sum_subset {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) {L : ℕ} (x : EuclideanSpace ℝ (Fin N))
    {I : Finset (Fin N)} {cx : ℝ} (hcx : 0 ≤ cx) (hx : ∀ i ∈ I, cx ≤ |x i|) :
    cx ^ (2 * L - 2) *
      ∑ i ∈ I, ‖Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat x L) - b) i‖ ^ 2 ≤
      ‖gradFactorizedLoss A b L x‖ ^ 2 := by
  set res := A.toEuclideanLin (hadamardPowNat x L) - b
  have hexp : 2 * L - 2 = 2 * (L - 1) := by omega
  rw [hexp, pow_mul, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  calc ∑ i ∈ I, (cx ^ 2) ^ (L - 1) * ‖Aᵀ.toEuclideanLin res i‖ ^ 2
      ≤ ∑ i ∈ I, ‖gradFactorizedLoss A b L x i‖ ^ 2 := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hxi : cx ^ 2 ≤ x i ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg hcx]; exact hx i hi)
        have hpow := pow_le_pow_left₀ (sq_nonneg cx) hxi (L - 1)
        simp only [gradFactorizedLoss_apply, Real.norm_eq_abs, sq_abs]
        calc (cx ^ 2) ^ (L - 1) * Aᵀ.toEuclideanLin res i ^ 2
            = Aᵀ.toEuclideanLin res i ^ 2 * (cx ^ 2) ^ (L - 1) := mul_comm _ _
          _ ≤ Aᵀ.toEuclideanLin res i ^ 2 * (x i ^ 2) ^ (L - 1) :=
              mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
          _ = (Aᵀ.toEuclideanLin res i * x i ^ (L - 1)) ^ 2 := by
              rw [← pow_mul, mul_comm 2 (L - 1), pow_mul, mul_pow]
    _ ≤ ∑ i : Fin N, ‖gradFactorizedLoss A b L x i‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

private lemma sq_mul_le_of_mul_le {σ a b c : ℝ} (hσ : 0 ≤ σ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : a ^ 2 ≤ b * c) (h2 : σ * c ≤ a) :
    σ ^ 2 * a ^ 2 ≤ b ^ 2 := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [sq_nonneg b]
  · have h3 : σ * a * a ≤ b * a := by
      calc σ * a * a = σ * a ^ 2 := by ring
        _ ≤ σ * (b * c) := mul_le_mul_of_nonneg_left h1 hσ
        _ = b * (σ * c) := by ring
        _ ≤ b * a := mul_le_mul_of_nonneg_left h2 hb
    have hlin : σ * a ≤ b := le_of_mul_le_mul_right h3 ha_pos
    nlinarith

private lemma sq_minPosSingularValue_mul_norm_sq_le_sum_submatrix {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) ℝ) (I : Finset (Fin N))
    (hsurj : Function.Surjective (A.submatrix id (fun j : I ↦ j.1)).toEuclideanLin)
    (res : EuclideanSpace ℝ (Fin M)) :
    (A.submatrix id (fun j : I ↦ j.1)).minPosSingularValue ^ 2 * ‖res‖ ^ 2 ≤
      ∑ i ∈ I, ‖Aᵀ.toEuclideanLin res i‖ ^ 2 := by
  let B := A.submatrix id (fun j : I ↦ j.1)
  have hsum : ‖Bᵀ.toEuclideanLin res‖ ^ 2 = ∑ i ∈ I, ‖Aᵀ.toEuclideanLin res i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq,
      ← Finset.sum_coe_sort I (fun i ↦ ‖Aᵀ.toEuclideanLin res i‖ ^ 2)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [B, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [← hsum]
  obtain ⟨y, hy⟩ := hsurj res
  let z : EuclideanSpace ℝ I :=
    LinearMap.moorePenroseInverse B.toEuclideanLin (B.toEuclideanLin y)
  have hz_image : B.toEuclideanLin z = res := by
    dsimp only [z]
    rw [B.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.apply_apply_apply y, hy]
  have hz_orth : z ∈ (LinearMap.ker B.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro v hv
    have hv0 : B.toEuclideanLin v = 0 := hv
    have hsymm := B.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.isSymmetric_comp'
    have h1 := hsymm v y
    simp only [LinearMap.comp_apply, hv0, map_zero, inner_zero_left] at h1
    exact h1.symm
  have htrans : ⟪Bᵀ.toEuclideanLin res, z⟫_ℝ = ⟪res, B.toEuclideanLin z⟫_ℝ := by
    simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Matrix.transpose_apply, RCLike.inner_apply, conj_trivial,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h1 : ‖res‖ ^ 2 ≤ ‖Bᵀ.toEuclideanLin res‖ * ‖z‖ := by
    have hinner : ‖res‖ ^ 2 = ⟪res, B.toEuclideanLin z⟫_ℝ := by
      rw [hz_image, real_inner_self_eq_norm_sq]
    rw [hinner, ← htrans]; exact real_inner_le_norm (Bᵀ.toEuclideanLin res) z
  exact sq_mul_le_of_mul_le B.minPosSingularValue_nonneg (norm_nonneg _) (norm_nonneg _) h1
    (hz_image ▸ B.minPosSingularValue_mul_norm_le_of_mem_orthogonal_ker hz_orth)

private lemma sq_minPosSingularValue_mul_norm_sq_le_sum_univ {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) ℝ) {res : EuclideanSpace ℝ (Fin M)}
    (hres : res ∈ LinearMap.range A.toEuclideanLin) :
    A.minPosSingularValue ^ 2 * ‖res‖ ^ 2 ≤ ∑ i : Fin N, ‖Aᵀ.toEuclideanLin res i‖ ^ 2 := by
  rw [← EuclideanSpace.norm_sq_eq]
  obtain ⟨y, hy⟩ := hres
  let z := projA A y
  have hz_image : A.toEuclideanLin z = res := by
    dsimp only [z]; rw [← hy, projA_apply]
    exact A.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.apply_apply_apply y
  have hz_orth : z ∈ (LinearMap.ker A.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro v hv; rw [real_inner_comm]
    exact inner_projA_eq_zero_of_mulVec_eq_zero A hv y
  have h1 : ‖res‖ ^ 2 ≤ ‖Aᵀ.toEuclideanLin res‖ * ‖z‖ := by
    have hinner : ‖res‖ ^ 2 = ⟪res, A.toEuclideanLin z⟫_ℝ := by
      rw [hz_image, real_inner_self_eq_norm_sq]
    rw [hinner, ← inner_transpose_mulVec_eq A res z]; exact real_inner_le_norm _ z
  exact sq_mul_le_of_mul_le A.minPosSingularValue_nonneg (norm_nonneg _) (norm_nonneg _) h1
    (hz_image ▸ A.minPosSingularValue_mul_norm_le_of_mem_orthogonal_ker hz_orth)

private lemma gronwall_linear_decay {f f' : ℝ → ℝ} {t₀ T κ : ℝ}
    (hf : ContinuousOn f (Icc t₀ T)) (hd : ∀ s ∈ Ico t₀ T, HasDerivAt f (f' s) s)
    (hbound : ∀ s ∈ Ico t₀ T, f' s ≤ -κ * f s) {t : ℝ} (ht : t ∈ Icc t₀ T) :
    f t ≤ f t₀ * Real.exp (-κ * (t - t₀)) := by
  have hliminf : ∀ s ∈ Ico t₀ T, ∀ r, f' s < r →
      ∃ᶠ z in 𝓝[>] s, (z - s)⁻¹ * (f z - f s) < r := fun s hs r hr ↦ by
    have h1 : Tendsto (slope f s) (𝓝[>] s) (𝓝 (f' s)) :=
      (hasDerivAt_iff_tendsto_slope.mp (hd s hs)).mono_left
        (nhdsWithin_mono s (fun _ (hz : _ ∈ Ioi s) ↦ ne_of_gt hz))
    have hslope : slope f s = fun z ↦ (z - s)⁻¹ * (f z - f s) := by
      ext z; rw [slope_def_field, div_eq_inv_mul]
    rw [hslope] at h1
    exact (h1.eventually (gt_mem_nhds hr)).frequently
  have hgron := le_gronwallBound_of_liminf_deriv_right_le hf hliminf le_rfl
    (fun s hs ↦ by rw [add_zero]; exact hbound s hs) t ht
  rwa [gronwallBound_ε0] at hgron

private lemma convergence_rate_of_transpose_bound {M N : ℕ} {A : Matrix (Fin M) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin M)} {L : ℕ} (hL : 1 ≤ L) {ηr ηu : ℝ → ℝ}
    {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hflow : IsWnGradientFlow A b L ηr ηu r u) (hu0 : ‖u 0‖ = 1)
    {t₀ T : ℝ} (ht₀ : 0 ≤ t₀)
    {cr cu cx σ : ℝ} (hcr : 0 < cr) (hcu : 0 < cu) (hcx : 0 < cx)
    (hη : ∀ t ∈ Set.Icc t₀ T, cr ≤ ηr t ∧ cu ≤ ηu t)
    (I : Finset (Fin N)) (hx : ∀ t ∈ Set.Icc t₀ T, ∀ i ∈ I, cx ≤ |polarParam (r t) (u t) i|)
    (hspec : ∀ t ∈ Set.Icc t₀ T,
      σ ^ 2 * ‖A.toEuclideanLin (hadamardPowNat (polarParam (r t) (u t)) L) - b‖ ^ 2 ≤
        ∑ i ∈ I, ‖Aᵀ.toEuclideanLin
          (A.toEuclideanLin (hadamardPowNat (polarParam (r t) (u t)) L) - b) i‖ ^ 2)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    factorizedLoss A b L (polarParam (r t) (u t)) ≤
      factorizedLoss A b L (polarParam (r t₀) (u t₀)) *
        Real.exp (-min cr (cu * cx ^ 2 * (I.card : ℝ)) *
          (2 * (L : ℝ) * cx ^ (2 * L - 2) * σ ^ 2) * (t - t₀)) := by
  let κ : ℝ := min cr (cu * cx ^ 2 * (I.card : ℝ)) * (2 * (L : ℝ) * cx ^ (2 * L - 2) * σ ^ 2)
  have hu_norm : ∀ s ≥ (0 : ℝ), ‖u s‖ = 1 := fun s hs ↦ (constant_norm hflow hs).trans hu0
  have hu_ne : ∀ s ≥ (0 : ℝ), u s ≠ 0 := fun s hs hz ↦ by
    have h1 := hu_norm s hs; rw [hz, norm_zero] at h1; norm_num at h1
  let f : ℝ → ℝ := fun s ↦ wnLoss A b L (r s) (u s)
  let f' : ℝ → ℝ := fun s ↦
    -ηr s * gradWnLossR A b L (r s) (u s) ^ 2 - ηu s * ‖gradWnLossU A b L (r s) (u s)‖ ^ 2
  have hd : ∀ s ∈ Ico t₀ T, HasDerivAt f (f' s) s :=
    fun s hs ↦ hasDerivAt_wnLoss_flow hL hflow (ht₀.trans hs.1) (hu_ne s (ht₀.trans hs.1))
  have hf_cont : ContinuousOn f (Icc t₀ T) :=
    fun s hs ↦ (hasDerivAt_wnLoss_flow hL hflow (ht₀.trans hs.1)
      (hu_ne s (ht₀.trans hs.1))).continuousAt.continuousWithinAt
  have hbound : ∀ s ∈ Ico t₀ T, f' s ≤ -κ * f s := by
    intro s hs
    have hsIcc : s ∈ Icc t₀ T := Ico_subset_Icc_self hs
    have hs0 : 0 ≤ s := ht₀.trans hs.1
    obtain ⟨hηr_s, hηu_s⟩ := hη s hsIcc
    have hηr_nonneg : 0 ≤ ηr s := (le_of_lt hcr).trans hηr_s
    have hηu_nonneg : 0 ≤ ηu s := (le_of_lt hcu).trans hηu_s
    have hmin_le : min cr (cu * cx ^ 2 * (I.card : ℝ)) ≤ min (ηr s) (ηu s * r s ^ 2) :=
      le_min ((min_le_left _ _).trans hηr_s) ((min_le_right _ _).trans (by
        rw [mul_assoc]
        exact mul_le_mul hηu_s (norm_sq_polarParam_ge_of_subset (hu_norm s hs0)
          (le_of_lt hcx) (hx s hsIcc)) (by positivity) hηu_nonneg))
    set res := A.toEuclideanLin (hadamardPowNat (polarParam (r s) (u s)) L) - b
    have hgrad_ge : cx ^ (2 * L - 2) * σ ^ 2 * ‖res‖ ^ 2 ≤
        ‖gradFactorizedLoss A b L (polarParam (r s) (u s))‖ ^ 2 := by
      calc cx ^ (2 * L - 2) * σ ^ 2 * ‖res‖ ^ 2
          = cx ^ (2 * L - 2) * (σ ^ 2 * ‖res‖ ^ 2) := by ring
        _ ≤ cx ^ (2 * L - 2) * ∑ i ∈ I, ‖Aᵀ.toEuclideanLin res i‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (hspec s hsIcc) (by positivity)
        _ ≤ ‖gradFactorizedLoss A b L (polarParam (r s) (u s))‖ ^ 2 :=
            grad_norm_sq_ge_sum_subset A b (polarParam (r s) (u s)) (le_of_lt hcx) (hx s hsIcc)
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hloss_eq : 2 * (L : ℝ) * f s = ‖res‖ ^ 2 := by
      simp only [f, wnLoss_def, factorizedLoss_def, res]; field_simp [ne_of_gt hL_pos]
    have hκf : κ * f s ≤ ηr s * gradWnLossR A b L (r s) (u s) ^ 2 +
        ηu s * ‖gradWnLossU A b L (r s) (u s)‖ ^ 2 := by
      calc κ * f s
          = min cr (cu * cx ^ 2 * (I.card : ℝ)) *
              (cx ^ (2 * L - 2) * σ ^ 2 * (2 * (L : ℝ) * f s)) := by dsimp [κ]; ring
        _ = min cr (cu * cx ^ 2 * (I.card : ℝ)) *
              (cx ^ (2 * L - 2) * σ ^ 2 * ‖res‖ ^ 2) := by rw [hloss_eq]
        _ ≤ min (ηr s) (ηu s * r s ^ 2) *
              ‖gradFactorizedLoss A b L (polarParam (r s) (u s))‖ ^ 2 :=
            mul_le_mul hmin_le hgrad_ge (by positivity)
              (le_min hηr_nonneg (mul_nonneg hηu_nonneg (sq_nonneg _)))
        _ ≤ ηr s * gradWnLossR A b L (r s) (u s) ^ 2 +
              ηu s * ‖gradWnLossU A b L (r s) (u s)‖ ^ 2 :=
            dissipation_lower_bound A b L (ηr s) (ηu s) (r s) (hu_norm s hs0)
    dsimp [f']; linarith
  simpa [f, wnLoss_def, κ, neg_mul] using gronwall_linear_decay hf_cont hd hbound ht

/-- Linear convergence rate on $[t_0, T]$ when entries indexed by $I$ satisfy
$|x_i(t)| \ge c_{\mathbf{x}} > 0$ and $\mathbf{A}_I$ is surjective, using the smallest positive
singular value $\sigma_{\min}^+(\mathbf{A}_I)$ (`\ref{lemma:Convergence rate}`, with the proved
exponent $2L - 2$). -/
theorem convergence_rate {M N : ℕ} {A : Matrix (Fin M) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin M)} {L : ℕ} (hL : 1 ≤ L) {ηr ηu : ℝ → ℝ}
    {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hflow : IsWnGradientFlow A b L ηr ηu r u) (hu0 : ‖u 0‖ = 1)
    {t₀ T : ℝ} (ht₀ : 0 ≤ t₀)
    {cr cu cx : ℝ} (hcr : 0 < cr) (hcu : 0 < cu) (hcx : 0 < cx)
    (hη : ∀ t ∈ Set.Icc t₀ T, cr ≤ ηr t ∧ cu ≤ ηu t)
    (I : Finset (Fin N)) (hx : ∀ t ∈ Set.Icc t₀ T, ∀ i ∈ I, cx ≤ |polarParam (r t) (u t) i|)
    (hAI : Function.Surjective (A.submatrix id (fun j : I ↦ j.1)).toEuclideanLin)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    factorizedLoss A b L (polarParam (r t) (u t)) ≤
      factorizedLoss A b L (polarParam (r t₀) (u t₀)) *
        Real.exp (-min cr (cu * cx ^ 2 * (I.card : ℝ)) *
          (2 * (L : ℝ) * cx ^ (2 * L - 2) *
            (A.submatrix id (fun j : I ↦ j.1)).minPosSingularValue ^ 2) * (t - t₀)) :=
  convergence_rate_of_transpose_bound hL hflow hu0 ht₀ hcr hcu hcx hη I hx
    (fun _ _ ↦ sq_minPosSingularValue_mul_norm_sq_le_sum_submatrix A I hAI _) ht

/-- Linear convergence rate on $[t_0, T]$ without full-rank assumptions on $\mathbf{A}$, using the
smallest positive singular value $\sigma_{\min}^+(\mathbf{A})$ when
$\mathbf{b} \in \mathrm{range}(\mathbf{A})$ and all entries satisfy
$|x_i(t)| \ge c_{\mathbf{x}} > 0$. -/
theorem convergence_rate_of_minPosSingularValue {M N : ℕ} {A : Matrix (Fin M) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin M)} {L : ℕ} (hL : 1 ≤ L) {ηr ηu : ℝ → ℝ}
    {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hflow : IsWnGradientFlow A b L ηr ηu r u) (hu0 : ‖u 0‖ = 1)
    (hb : b ∈ LinearMap.range A.toEuclideanLin)
    {t₀ T : ℝ} (ht₀ : 0 ≤ t₀)
    {cr cu cx : ℝ} (hcr : 0 < cr) (hcu : 0 < cu) (hcx : 0 < cx)
    (hη : ∀ t ∈ Set.Icc t₀ T, cr ≤ ηr t ∧ cu ≤ ηu t)
    (hx : ∀ t ∈ Set.Icc t₀ T, ∀ i : Fin N, cx ≤ |polarParam (r t) (u t) i|)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    factorizedLoss A b L (polarParam (r t) (u t)) ≤
      factorizedLoss A b L (polarParam (r t₀) (u t₀)) *
        Real.exp (-min cr (cu * cx ^ 2 * (N : ℝ)) *
          (2 * (L : ℝ) * cx ^ (2 * L - 2) * A.minPosSingularValue ^ 2) * (t - t₀)) := by
  have h := convergence_rate_of_transpose_bound hL hflow hu0 ht₀ hcr hcu hcx
    hη Finset.univ (fun s hs i _ ↦ hx s hs i)
    (fun s _ ↦ sq_minPosSingularValue_mul_norm_sq_le_sum_univ A
      (Submodule.sub_mem _ ⟨hadamardPowNat (polarParam (r s) (u s)) L, rfl⟩ hb)) ht
  simpa only [Finset.card_univ, Fintype.card_fin] using h

end ConvergenceRate

end Papers.arxiv_2305_05448
