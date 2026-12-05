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

import PaperLib.Analysis.ODE.AutonomousFlow
public import Papers.arxiv_2305_05448.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Literal Disproof of Constant-Rate Optimality (`arXiv:2305.05448v4`)

This module provides a constructive counterexample, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), refuting the literal printed statement of
`\label{theorem:optimality_constant_rate}` (`main.tex:427-446`). Even under the v4 initialization
hypothesis $\tilde{\eta}^{1/2} \le r_0 \le \|\mathbf{A}^\dagger \mathbf{b}\|_2^{1/L}$, there exist
global trajectories decaying to $\mathbf{0} \notin S_+$ with loss bounded below by $1/4$, alongside
omitted $\tilde{\mathbf{x}}_\infty \in S_+$ and $c_L (\rho^{-L} \beta_1) < Q$ hypotheses (and the
printed exponent $1 - L/2$ in `\eqref{eq:eps}` at `main.tex:421`).

## Main declarations

- `Papers.arxiv_2305_05448.optimality_constant_rate_literal_false`
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology Real
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2305_05448

/-! ### Private Helpers for ODE Existence and Flow Calculus -/

section Helpers

private lemma toEuclideanLin_apply_coord {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) (i : κ) :
    A.toEuclideanLin x i = ∑ j : ι, A i j * x j := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma toEuclideanLin_transpose_apply_coord {ι κ : Type*}
    [Fintype κ] [DecidableEq κ] (A : Matrix κ ι ℝ) (y : EuclideanSpace ℝ κ) (i : ι) :
    Aᵀ.toEuclideanLin y i = ∑ j : κ, A j i * y j := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma hasDerivAt_euclidean_coord {N : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin N)}
    {x' : EuclideanSpace ℝ (Fin N)} {t : ℝ} (hx : HasDerivAt x x' t) (i : Fin N) :
    HasDerivAt (fun s ↦ x s i) (x' i) t :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hx

private lemma hasDerivAt_fst_of_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → ℝ × E} {v : ℝ × E} {t : ℝ} (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s ↦ (γ s).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt t hγ

private lemma hasDerivAt_snd_of_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → ℝ × E} {v : ℝ × E} {t : ℝ} (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s ↦ (γ s).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivAt t hγ

private lemma prod_continuousOn_of_sol {N : ℕ} {r : ℝ → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin N)} {v : ℝ → ℝ × EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hsol : ∀ s ∈ Icc 0 t, HasDerivWithinAt (fun τ ↦ (r τ, u τ)) (v s) (Ici 0) s) :
    ContinuousOn r (Icc 0 t) ∧ ContinuousOn u (Icc 0 t) :=
  ⟨fun s hs ↦ (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin N))).continuous.continuousAt
      |>.comp_continuousWithinAt ((hsol s hs).continuousWithinAt.mono Icc_subset_Ici_self),
   fun s hs ↦ (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin N))).continuous.continuousAt
      |>.comp_continuousWithinAt ((hsol s hs).continuousWithinAt.mono Icc_subset_Ici_self)⟩

private lemma eq_of_continuousOn_of_hasDerivAt_Ioo {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hcont : ContinuousOn f (Icc 0 t)) (hderiv : ∀ s ∈ Ioo 0 t, HasDerivAt f 0 s) :
    f t = f 0 := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rfl
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ (0 : ℝ)) hpos hcont hderiv
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hpos.ne'))

private lemma antitoneOn_Icc_of_hasDerivAt_nonpos_Ioo {f f' : ℝ → ℝ} {t : ℝ}
    (hcont : ContinuousOn f (Icc 0 t)) (hderiv : ∀ s ∈ Ioo 0 t, HasDerivAt f (f' s) s)
    (hf' : ∀ s ∈ Ioo 0 t, f' s ≤ 0) :
    AntitoneOn f (Icc 0 t) :=
  antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hcont
    (fun s hs ↦ by
      rw [interior_Icc] at hs; exact (hderiv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [interior_Icc] at hs; rw [(hderiv s hs).deriv]; exact hf' s hs)

private lemma pos_of_continuousOn_of_hasDerivAt_linear_Ioo {f φ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf0 : 0 < f 0) (hf_cont : ContinuousOn f (Icc 0 t)) (hφ_cont : ContinuousOn φ (Icc 0 t))
    (hderiv : ∀ s ∈ Ioo 0 t, HasDerivAt f (-φ s * f s) s) :
    0 < f t := by
  let g : ℝ → ℝ := fun s ↦ f s * Real.exp (∫ u in (0 : ℝ)..s, φ u)
  have hint : IntervalIntegrable φ MeasureTheory.volume 0 t := hφ_cont.intervalIntegrable_of_Icc ht
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    hf_cont.mul (Real.continuous_exp.comp_continuousOn
      ((intervalIntegral.continuousOn_primitive_interval
        (hφ_cont.integrableOn_Icc.mono_set (uIcc_of_le ht).subset)).mono (uIcc_of_le ht).ge))
  have hg_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt g 0 s := fun s hs ↦ by
    have hs_uIcc : s ∈ uIcc 0 t := by rw [uIcc_of_le ht]; exact Ioo_subset_Icc_self hs
    have hint_s : HasDerivAt (fun u ↦ ∫ r in (0 : ℝ)..u, φ r) (φ s) s :=
      intervalIntegral.integral_hasDerivAt_right
        (hint.mono_set (uIcc_subset_uIcc_left hs_uIcc))
        ((hφ_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
        (hφ_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
    convert (hderiv s hs).mul hint_s.exp using 1; ring
  have hgt : g t = f 0 :=
    (eq_of_continuousOn_of_hasDerivAt_Ioo ht hg_cont hg_deriv).trans (by simp [g])
  exact pos_of_mul_pos_left
    (by dsimp only [g] at hgt; rw [hgt]; exact hf0) (le_of_lt (Real.exp_pos _))

private lemma contDiffAt_gradFactorizedLoss {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (L : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    ContDiffAt ℝ 1 (gradFactorizedLoss A b L) x := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm
  have hpowL : ContDiffAt ℝ 1 (fun z : EuclideanSpace ℝ (Fin N) ↦ hadamardPowNat z L) x := by
    have hfun : (fun z ↦ hadamardPowNat z L) = fun z ↦ e (fun i : Fin N ↦ z i ^ L) :=
      funext fun z ↦ hadamardPowNat_def z L
    rw [hfun]
    exact e.contDiff.contDiffAt.comp x (contDiffAt_pi.mpr fun i ↦
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff.contDiffAt).pow L)
  have hres : ContDiffAt ℝ 1
      (fun z ↦ Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat z L) - b)) x := by
    have heq : (fun z ↦ Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat z L) - b)) =
        fun z ↦ (Aᵀ.toEuclideanLin.comp A.toEuclideanLin).toContinuousLinearMap
          (hadamardPowNat z L) - Aᵀ.toEuclideanLin b := by ext z i; simp [map_sub]
    rw [heq]
    exact ((ContinuousLinearMap.contDiff _).contDiffAt.comp x hpowL).sub contDiffAt_const
  have hfun : gradFactorizedLoss A b L = fun z ↦
      e (fun i : Fin N ↦
        Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat z L) - b) i * z i ^ (L - 1)) := by
    ext z i; simp [gradFactorizedLoss_apply, e]
  rw [hfun]
  exact e.contDiff.contDiffAt.comp x (contDiffAt_pi.mpr fun i ↦
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff.contDiffAt.comp x hres).mul
      (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff.contDiffAt).pow
        (L - 1)))

private lemma contDiffAt_wnVectorField {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (L : ℕ) {ηr : ℝ → ℝ} (hηr : ContDiff ℝ 1 ηr)
    {p : ℝ × EuclideanSpace ℝ (Fin N)} (hp : p.2 ≠ 0) :
    ContDiffAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
      (-ηr q.1 * gradWnLossR A b L q.1 q.2, -(1 : ℝ) • gradWnLossU A b L q.1 q.2)) p := by
  have h1 : ContDiffAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ q.1) p :=
    contDiff_fst.contDiffAt
  have h2 : ContDiffAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ q.2) p :=
    contDiff_snd.contDiffAt
  have hnorm : ContDiffAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ ‖q.2‖) p :=
    (contDiffAt_norm ℝ hp).comp p h2
  have hnorm_ne : ‖p.2‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  have hpolar : ContDiffAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ polarParam q.1 q.2) p := by
    have hfun : (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ polarParam q.1 q.2) =
        fun q ↦ (q.1 / ‖q.2‖) • q.2 := funext fun q ↦ polarParam_def q.1 q.2
    rw [hfun]; exact (h1.div hnorm hnorm_ne).smul h2
  have hgradF : ContDiffAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
      gradFactorizedLoss A b L (polarParam q.1 q.2)) p :=
    (contDiffAt_gradFactorizedLoss A b L (polarParam p.1 p.2)).comp p hpolar
  have hgradR : ContDiffAt ℝ 1
      (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ gradWnLossR A b L q.1 q.2) p := by
    have hfun : (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ gradWnLossR A b L q.1 q.2) =
        fun q ↦ (1 / ‖q.2‖) * ⟪q.2, gradFactorizedLoss A b L (polarParam q.1 q.2)⟫_ℝ :=
      funext fun q ↦ gradWnLossR_def A b L q.1 q.2
    rw [hfun]; exact (contDiffAt_const.div hnorm hnorm_ne).mul (h2.inner ℝ hgradF)
  have hprojU : ContDiffAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
      projU q.2 (gradFactorizedLoss A b L (polarParam q.1 q.2))) p := by
    have hfun : (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦
        projU q.2 (gradFactorizedLoss A b L (polarParam q.1 q.2))) =
        fun q ↦ (⟪q.2, gradFactorizedLoss A b L (polarParam q.1 q.2)⟫_ℝ / ‖q.2‖ ^ 2) • q.2 := by
      ext q i; simp only [projU_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hfun]; exact ((h2.inner ℝ hgradF).div (hnorm.pow 2) (pow_ne_zero 2 hnorm_ne)).smul h2
  have hgradU : ContDiffAt ℝ 1
      (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ gradWnLossU A b L q.1 q.2) p := by
    have hfun : (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ gradWnLossU A b L q.1 q.2) =
        fun q ↦ (q.1 / ‖q.2‖) • (gradFactorizedLoss A b L (polarParam q.1 q.2) -
          projU q.2 (gradFactorizedLoss A b L (polarParam q.1 q.2))) :=
      funext fun q ↦ gradWnLossU_def A b L q.1 q.2
    rw [hfun]; exact (h1.div hnorm hnorm_ne).smul (hgradF.sub hprojU)
  exact ((hηr.contDiffAt.comp p h1).neg.mul hgradR).prodMk (hgradU.const_smul (-1 : ℝ))

private lemma norm_u_eq_one_of_Icc {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (L : ℕ) (ηr : ℝ → ℝ)
    {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ} (ht : 0 ≤ t) (hu0 : ‖u 0‖ = 1)
    (hsol : ∀ s ∈ Icc 0 t, u s ≠ 0 ∧ HasDerivWithinAt (fun τ ↦ (r τ, u τ))
      (-ηr (r s) * gradWnLossR A b L (r s) (u s), -(1 : ℝ) • gradWnLossU A b L (r s) (u s))
      (Ici 0) s) :
    ‖u t‖ = 1 := by
  have hu_cont := (prod_continuousOn_of_sol fun s hs ↦ (hsol s hs).2).2
  have hsq : ‖u t‖ ^ 2 = ‖u 0‖ ^ 2 := by
    refine eq_of_continuousOn_of_hasDerivAt_Ioo ht (fun s hs ↦ (hu_cont.norm s hs).pow 2) ?_
    intro s hs
    have hsIcc : s ∈ Icc 0 t := Ioo_subset_Icc_self hs
    have hud := hasDerivAt_snd_of_prod ((hsol s hsIcc).2.hasDerivAt (Ici_mem_nhds hs.1))
    have hsum : HasDerivAt (fun τ ↦ ∑ i : Fin N, u τ i ^ 2)
        (∑ i : Fin N, 2 * u s i * (-(1 : ℝ) • gradWnLossU A b L (r s) (u s)) i) s :=
      (HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_euclidean_coord hud i).fun_pow 2).congr_deriv
        (Finset.sum_congr rfl fun i _ ↦ by norm_num)
    have hfun : (fun τ ↦ ‖u τ‖ ^ 2) = (fun τ ↦ ∑ i : Fin N, u τ i ^ 2) := by
      ext τ; simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]
    have horth : ⟪u s, -(1 : ℝ) • gradWnLossU A b L (r s) (u s)⟫_ℝ = 0 := by
      rw [inner_smul_right, gradWnLossU_def, inner_smul_right,
        inner_self_sub_projU (hsol s hsIcc).1, mul_zero, mul_zero]
    rw [PiLp.inner_apply] at horth
    have hzero : ∑ i : Fin N, 2 * u s i * (-(1 : ℝ) • gradWnLossU A b L (r s) (u s)) i = 0 := by
      calc ∑ i : Fin N, 2 * u s i * (-(1 : ℝ) • gradWnLossU A b L (r s) (u s)) i
          = 2 * ∑ i : Fin N, u s i * (-(1 : ℝ) • gradWnLossU A b L (r s) (u s)) i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := by simpa [RCLike.inner_apply, conj_trivial, mul_comm] using horth
    change HasDerivAt (fun τ ↦ ‖u τ‖ ^ 2) 0 s
    rw [hfun, ← hzero]; exact hsum
  rw [hu0, one_pow] at hsq
  nlinarith [norm_nonneg (u t)]

private lemma pos_r_u_of_Icc {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) {L : ℕ} (hL : 2 ≤ L) {ηr : ℝ → ℝ} (hηr : Continuous ηr)
    {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ} (ht : 0 ≤ t)
    (hr0 : 0 < r 0) (hu0 : isPosVec (u 0)) (hu0_norm : ‖u 0‖ = 1)
    (hsol : ∀ s ∈ Icc 0 t, u s ≠ 0 ∧ HasDerivWithinAt (fun τ ↦ (r τ, u τ))
      (-ηr (r s) * gradWnLossR A b L (r s) (u s), -(1 : ℝ) • gradWnLossU A b L (r s) (u s))
      (Ici 0) s) :
    0 < r t ∧ isPosVec (u t) := by
  have hunorm : ∀ s ∈ Icc 0 t, ‖u s‖ = 1 := fun s hs ↦
    norm_u_eq_one_of_Icc A b L ηr hs.1 hu0_norm fun τ hτ ↦ hsol τ ⟨hτ.1, hτ.2.trans hs.2⟩
  obtain ⟨hr_cont, hu_cont⟩ := prod_continuousOn_of_sol fun s hs ↦ (hsol s hs).2
  have hpol_cont : ContinuousOn (fun s ↦ polarParam (r s) (u s)) (Icc 0 t) :=
    (hr_cont.smul hu_cont).congr fun s hs ↦ by simp [polarParam_def, hunorm s hs]
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm
  have hpowL_cont : ContinuousOn (fun s ↦ hadamardPowNat (polarParam (r s) (u s)) L) (Icc 0 t) := by
    have hfun : (fun s ↦ hadamardPowNat (polarParam (r s) (u s)) L) =
        fun s ↦ e (fun i : Fin N ↦ polarParam (r s) (u s) i ^ L) :=
      funext fun s ↦ hadamardPowNat_def (polarParam (r s) (u s)) L
    rw [hfun]
    exact e.continuous.comp_continuousOn (continuousOn_pi.mpr fun i ↦
      ((PiLp.continuous_apply 2 _ i).comp_continuousOn hpol_cont).pow L)
  have hw_cont : ContinuousOn (fun s ↦ Aᵀ.toEuclideanLin
      (A.toEuclideanLin (hadamardPowNat (polarParam (r s) (u s)) L) - b)) (Icc 0 t) :=
    Aᵀ.toEuclideanLin.continuous_of_finiteDimensional.comp_continuousOn
      ((A.toEuclideanLin.continuous_of_finiteDimensional.comp_continuousOn hpowL_cont).sub
        continuousOn_const)
  have hr_pos : 0 < r t := by
    let φr : ℝ → ℝ := fun s ↦ ηr (r s) * ∑ j : Fin N,
      (Aᵀ.toEuclideanLin
        (A.toEuclideanLin (hadamardPowNat (polarParam (r s) (u s)) L) - b)) j *
        r s ^ (L - 2) * u s j ^ L
    have hφr_cont : ContinuousOn φr (Icc 0 t) :=
      (hηr.comp_continuousOn hr_cont).mul (continuousOn_finsetSum Finset.univ fun j _ ↦
        (((PiLp.continuous_apply 2 _ j).comp_continuousOn hw_cont).mul
          (hr_cont.pow (L - 2))).mul
          (((PiLp.continuous_apply 2 _ j).comp_continuousOn hu_cont).pow L))
    refine pos_of_continuousOn_of_hasDerivAt_linear_Ioo ht hr0 hr_cont hφr_cont fun s hs ↦ ?_
    have hsIcc : s ∈ Icc 0 t := Ioo_subset_Icc_self hs
    have heq : -ηr (r s) * gradWnLossR A b L (r s) (u s) = -φr s * r s := by
      simp only [gradWnLossR_def, hunorm s hsIcc, div_one, one_mul, PiLp.inner_apply,
        gradFactorizedLoss_apply, polarParam_apply, RCLike.inner_apply, conj_trivial, φr]
      rw [neg_mul_eq_neg_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, show L - 1 = (L - 2) + 1 by omega, pow_succ,
        show u s j ^ L = u s j ^ (L - 2) * u s j ^ 2 by
          conv_lhs => rw [show L = (L - 2) + 2 by omega, pow_add]]
      ring
    rw [← heq]
    exact hasDerivAt_fst_of_prod ((hsol s hsIcc).2.hasDerivAt (Ici_mem_nhds hs.1))
  refine ⟨hr_pos, isPosVec_iff.mpr fun i ↦ ?_⟩
  let φu : ℝ → ℝ := fun s ↦
    r s * (Aᵀ.toEuclideanLin
      (A.toEuclideanLin (hadamardPowNat (polarParam (r s) (u s)) L) - b)) i *
      r s ^ (L - 1) * u s i ^ (L - 2) -
    r s * ⟪u s, gradFactorizedLoss A b L (polarParam (r s) (u s))⟫_ℝ
  have hgrad_cont : ContinuousOn
      (fun s ↦ gradFactorizedLoss A b L (polarParam (r s) (u s))) (Icc 0 t) := by
    have hfun : (fun s ↦ gradFactorizedLoss A b L (polarParam (r s) (u s))) =
        fun s ↦ e (fun j : Fin N ↦
          (Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (polarParam (r s) (u s)) L) - b)) j *
            polarParam (r s) (u s) j ^ (L - 1)) := by
      ext s j; simp [gradFactorizedLoss_apply, e]
    rw [hfun]
    exact e.continuous.comp_continuousOn (continuousOn_pi.mpr fun j ↦
      ((PiLp.continuous_apply 2 _ j).comp_continuousOn hw_cont).mul
        (((PiLp.continuous_apply 2 _ j).comp_continuousOn hpol_cont).pow (L - 1)))
  have hφu_cont : ContinuousOn φu (Icc 0 t) :=
    (((hr_cont.mul ((PiLp.continuous_apply 2 _ i).comp_continuousOn hw_cont)).mul
      (hr_cont.pow (L - 1))).mul
      (((PiLp.continuous_apply 2 _ i).comp_continuousOn hu_cont).pow (L - 2))).sub
      (hr_cont.mul (hu_cont.inner hgrad_cont))
  refine pos_of_continuousOn_of_hasDerivAt_linear_Ioo (f := fun s ↦ u s i) ht
    (isPosVec_iff.mp hu0 i)
    (fun s hs ↦ (PiLp.continuous_apply 2 _ i).comp_continuousOn hu_cont s hs)
    hφu_cont fun s hs ↦ ?_
  have hsIcc : s ∈ Icc 0 t := Ioo_subset_Icc_self hs
  have heq : (-(1 : ℝ) • gradWnLossU A b L (r s) (u s)) i = -φu s * u s i := by
    simp only [PiLp.smul_apply, smul_eq_mul, neg_mul, one_mul, gradWnLossU_def, projU_apply,
      hunorm s hsIcc, div_one, one_pow, PiLp.sub_apply, gradFactorizedLoss_apply,
      polarParam_apply, φu]
    rw [mul_pow, show L - 1 = (L - 2) + 1 by omega, pow_succ]; ring
  rw [← heq]
  exact hasDerivAt_euclidean_coord
    (hasDerivAt_snd_of_prod ((hsol s hsIcc).2.hasDerivAt (Ici_mem_nhds hs.1))) i

private lemma moorePenrose_eq_of_transpose {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    {b w : EuclideanSpace ℝ (Fin M)} {zmp : EuclideanSpace ℝ (Fin N)}
    (hw : zmp = Aᵀ.toEuclideanLin w) (hz : A.toEuclideanLin zmp = b) :
    LinearMap.moorePenroseInverse A.toEuclideanLin b = zmp := by
  have hsub := sub_projA_transpose_mulVec_eq_zero A w
  rw [← hw, sub_eq_zero, projA_apply, hz] at hsub; exact hsub.symm

private lemma norm_sq_vec2 (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]

end Helpers

/-! ### Literal Disproof of `\label{theorem:optimality_constant_rate}`
(`main.tex:427-446`) -/

section RefuteOptimalityConstantRate

private lemma counterexample5_bounds_of_Icc {t : ℝ} (ht : 0 ≤ t)
    {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hr0 : r 0 = 1 / 2) (hu0 : u 0 = WithLp.toLp 2 ![1 / 20, Real.sqrt 399 / 20])
    (hsol : ∀ s ∈ Icc 0 t, 1 / 2 < ‖u s‖ ∧ HasDerivWithinAt (fun τ ↦ (r τ, u τ))
      (-(1 / 4 : ℝ) * gradWnLossR ![![1, -1]] (WithLp.toLp 2 ![1]) 2 (r s) (u s),
       -(1 : ℝ) • gradWnLossU ![![1, -1]] (WithLp.toLp 2 ![1]) 2 (r s) (u s))
      (Ici 0) s) :
    ‖u t‖ = 1 ∧ 0 < r t ∧ isPosVec (u t) ∧
      1 / 2 < u t 1 ^ 2 - u t 0 ^ 2 ∧ r t ≤ (1 / 2 : ℝ) * Real.exp (-(1 / 8) * t) := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := ![![1, -1]]
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hsol' : ∀ s ∈ Icc 0 t, u s ≠ 0 ∧ HasDerivWithinAt (fun τ ↦ (r τ, u τ))
      (-(fun _ : ℝ ↦ (1 / 4 : ℝ)) (r s) * gradWnLossR A b 2 (r s) (u s),
       -(1 : ℝ) • gradWnLossU A b 2 (r s) (u s)) (Ici 0) s := fun s hs ↦
    ⟨fun hz ↦ by have h := (hsol s hs).1; rw [hz, norm_zero] at h; norm_num at h, (hsol s hs).2⟩
  have hu0_norm : ‖u 0‖ = 1 := by
    have hsq : ‖u 0‖ ^ 2 = 1 := by
      rw [norm_sq_vec2, hu0]; change (1 / 20 : ℝ) ^ 2 + (Real.sqrt 399 / 20) ^ 2 = 1
      rw [div_pow (Real.sqrt 399) 20, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [norm_nonneg (u 0)]
  have hu0_pos : isPosVec (u 0) := isPosVec_iff.mpr fun i ↦ by
    rw [hu0]; fin_cases i
    · norm_num
    · change 0 < Real.sqrt 399 / 20; positivity
  have hr0_pos : 0 < r 0 := by rw [hr0]; norm_num
  have hunorm_Icc : ∀ s ∈ Icc 0 t, ‖u s‖ = 1 := fun s hs ↦
    norm_u_eq_one_of_Icc A b 2 (fun _ ↦ 1 / 4) hs.1 hu0_norm
      fun τ hτ ↦ hsol' τ ⟨hτ.1, hτ.2.trans hs.2⟩
  have hpos_Icc : ∀ s ∈ Icc 0 t, 0 < r s ∧ isPosVec (u s) := fun s hs ↦
    pos_r_u_of_Icc A b (by omega) continuous_const hs.1 hr0_pos hu0_pos hu0_norm
      fun τ hτ ↦ hsol' τ ⟨hτ.1, hτ.2.trans hs.2⟩
  obtain ⟨hr_cont, hu_cont⟩ := prod_continuousOn_of_sol fun s hs ↦ (hsol s hs).2
  let E : ℝ → ℝ := fun s ↦ 4 * r s ^ 2 + Real.log (u s 0) + Real.log (u s 1)
  have hE_cont : ContinuousOn E (Icc 0 t) :=
    ((continuousOn_const.mul (hr_cont.pow 2)).add
      (((PiLp.continuous_apply 2 _ 0).comp_continuousOn hu_cont).log
        fun s hs ↦ ne_of_gt (isPosVec_iff.mp (hpos_Icc s hs).2 0))).add
      (((PiLp.continuous_apply 2 _ 1).comp_continuousOn hu_cont).log
        fun s hs ↦ ne_of_gt (isPosVec_iff.mp (hpos_Icc s hs).2 1))
  have hE_const : ∀ s ∈ Icc 0 t, E s = E 0 := fun s hs ↦ by
    refine eq_of_continuousOn_of_hasDerivAt_Ioo hs.1 (hE_cont.mono (Icc_subset_Icc_right hs.2))
      fun τ hτ ↦ ?_
    have hτIcc : τ ∈ Icc 0 t := ⟨hτ.1.le, hτ.2.le.trans hs.2⟩
    have hd := (hsol' τ hτIcc).2.hasDerivAt (Ici_mem_nhds hτ.1)
    have huτ0_pos : 0 < u τ 0 := isPosVec_iff.mp (hpos_Icc τ hτIcc).2 0
    have huτ1_pos : 0 < u τ 1 := isPosVec_iff.mp (hpos_Icc τ hτIcc).2 1
    have hnormτ : ‖u τ‖ = 1 := hunorm_Icc τ hτIcc
    let g := gradFactorizedLoss A b 2 (polarParam (r τ) (u τ))
    let w := Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (polarParam (r τ) (u τ)) 2) - b)
    have hw_sum : w 0 + w 1 = 0 := by
      dsimp only [w]
      rw [toEuclideanLin_transpose_apply_coord, toEuclideanLin_transpose_apply_coord,
        Fin.sum_univ_one, Fin.sum_univ_one]; simp [A]
    have hg0 : g 0 = w 0 * (r τ * u τ 0) := by
      simp [g, w, gradFactorizedLoss_apply, polarParam_apply, hnormτ]
    have hg1 : g 1 = w 1 * (r τ * u τ 1) := by
      simp [g, w, gradFactorizedLoss_apply, polarParam_apply, hnormτ]
    have hgr : -(1 / 4 : ℝ) * gradWnLossR A b 2 (r τ) (u τ) = -(1 / 4 : ℝ) * ⟪u τ, g⟫_ℝ := by
      simp [gradWnLossR_def, hnormτ, g]
    have hgu0 : (-(1 : ℝ) • gradWnLossU A b 2 (r τ) (u τ)) 0 =
        -r τ * g 0 + r τ * ⟪u τ, g⟫_ℝ * u τ 0 := by
      simp [gradWnLossU_def, projU_apply, hnormτ, g]; ring
    have hgu1 : (-(1 : ℝ) • gradWnLossU A b 2 (r τ) (u τ)) 1 =
        -r τ * g 1 + r τ * ⟪u τ, g⟫_ℝ * u τ 1 := by
      simp [gradWnLossU_def, projU_apply, hnormτ, g]; ring
    convert (((hasDerivAt_fst_of_prod hd).fun_pow 2).const_mul 4).add
      ((hasDerivAt_euclidean_coord (hasDerivAt_snd_of_prod hd) 0).log huτ0_pos.ne') |>.add
      ((hasDerivAt_euclidean_coord (hasDerivAt_snd_of_prod hd) 1).log huτ1_pos.ne') using 1
    rw [hgr, hgu0, hgu1, hg0, hg1, show w 0 = -w 1 by linarith]
    field_simp [huτ0_pos.ne', huτ1_pos.ne']; ring
  have hprod_lt : ∀ s ∈ Icc 0 t, u s 0 * u s 1 < 1 / 5 := fun s hs ↦ by
    have hE := hE_const s hs
    have hu0p : 0 < u s 0 := isPosVec_iff.mp (hpos_Icc s hs).2 0
    have hu1p : 0 < u s 1 := isPosVec_iff.mp (hpos_Icc s hs).2 1
    have hE0 : E 0 = 1 + Real.log (Real.sqrt 399 / 400) := by
      dsimp only [E]; rw [hr0, hu0]
      change 4 * (1 / 2 : ℝ) ^ 2 + Real.log (1 / 20) + Real.log (Real.sqrt 399 / 20) = _
      rw [add_assoc, ← Real.log_mul (by norm_num) (by positivity),
        show (1 / 20 : ℝ) * (Real.sqrt 399 / 20) = Real.sqrt 399 / 400 by ring]; norm_num
    have hlog_le : Real.log (u s 0 * u s 1) ≤ 1 + Real.log (Real.sqrt 399 / 400) := by
      rw [Real.log_mul hu0p.ne' hu1p.ne']
      rw [hE0] at hE; dsimp only [E] at hE
      have hsq_nn : 0 ≤ 4 * r s ^ 2 := by positivity
      linarith
    have hexp_le := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (mul_pos hu0p hu1p), Real.exp_add,
      Real.exp_log (div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num))] at hexp_le
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 := Real.add_one_le_exp (-1 / 2 : ℝ)
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg] at h1
      have h2 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2))⁻¹ := by linarith
      rw [← one_div, le_div_iff₀ (Real.exp_pos _)] at h2; linarith
    have hexp1 : Real.exp (1 : ℝ) ≤ 4 := by
      rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hsqrt399 : Real.sqrt 399 < 20 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith [Real.exp_pos (1 : ℝ), Real.sqrt_pos.mpr (show (0 : ℝ) < 399 by norm_num)]
  let φ : ℝ → ℝ := fun s ↦ u s 1 ^ 2 - u s 0 ^ 2
  have hφ_cont : ContinuousOn φ (Icc 0 t) :=
    ((PiLp.continuous_apply 2 _ 1).comp_continuousOn hu_cont).pow 2 |>.sub
      (((PiLp.continuous_apply 2 _ 0).comp_continuousOn hu_cont).pow 2)
  have hφ_sq : ∀ s ∈ Icc 0 t, 1 / 4 < φ s ^ 2 := fun s hs ↦ by
    have hnorm1 : u s 0 ^ 2 + u s 1 ^ 2 = 1 := by
      rw [← norm_sq_vec2 (u s), hunorm_Icc s hs, one_pow]
    have hprod := hprod_lt s hs
    have hprod_nn : 0 ≤ u s 0 * u s 1 :=
      mul_nonneg (isPosVec_iff.mp (hpos_Icc s hs).2 0).le (isPosVec_iff.mp (hpos_Icc s hs).2 1).le
    have hsq_id : φ s ^ 2 = (u s 0 ^ 2 + u s 1 ^ 2) ^ 2 - 4 * (u s 0 * u s 1) ^ 2 := by
      dsimp only [φ]; ring
    rw [hsq_id, hnorm1, one_pow]; nlinarith
  have hφ_pos : ∀ s ∈ Icc 0 t, 1 / 2 < φ s := fun s hs ↦ by
    have hpos0 : 0 < φ s := by
      by_contra hle; push Not at hle
      have hφ0 : 0 < φ 0 := by
        dsimp only [φ]; rw [hu0]; change 0 < (Real.sqrt 399 / 20) ^ 2 - (1 / 20 : ℝ) ^ 2
        rw [div_pow (Real.sqrt 399) 20, Real.sq_sqrt (by norm_num)]; norm_num
      obtain ⟨τ, hτ, hφτ⟩ := intermediate_value_Icc' hs.1
        (hφ_cont.mono (Icc_subset_Icc_right hs.2)) ⟨hle, hφ0.le⟩
      have hsq := hφ_sq τ ⟨hτ.1, hτ.2.trans hs.2⟩; rw [hφτ] at hsq; norm_num at hsq
    nlinarith [hφ_sq s hs]
  have hr_decay : r t ≤ (1 / 2 : ℝ) * Real.exp (-(1 / 8) * t) := by
    let ψ : ℝ → ℝ := fun s ↦ r s * Real.exp ((1 / 8) * s)
    have hψ_cont : ContinuousOn ψ (Icc 0 t) :=
      hr_cont.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id))
    have hψ_anti : AntitoneOn ψ (Icc 0 t) := by
      refine antitoneOn_Icc_of_hasDerivAt_nonpos_Ioo
        (f' := fun s ↦ -(1 / 4 : ℝ) * gradWnLossR A b 2 (r s) (u s) * Real.exp ((1 / 8) * s) +
          r s * (Real.exp ((1 / 8) * s) * (1 / 8))) hψ_cont (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · exact (hasDerivAt_fst_of_prod ((hsol' s (Ioo_subset_Icc_self hs)).2.hasDerivAt
          (Ici_mem_nhds hs.1))).mul (by simpa using ((hasDerivAt_id' s).const_mul (1 / 8 : ℝ)).exp)
      · have hsIcc := Ioo_subset_Icc_self hs
        have hnorm_s : ‖u s‖ = 1 := hunorm_Icc s hsIcc
        have hw_eval : ∀ k : Fin 2, (Aᵀ.toEuclideanLin (A.toEuclideanLin
            (hadamardPowNat (polarParam (r s) (u s)) 2) - b)) k =
            A 0 k * (r s ^ 2 * (u s 0 ^ 2 - u s 1 ^ 2) - 1) := fun k ↦ by
          rw [toEuclideanLin_transpose_apply_coord, Fin.sum_univ_one, PiLp.sub_apply,
            toEuclideanLin_apply_coord, Fin.sum_univ_two]
          simp only [hadamardPowNat_apply, polarParam_apply, hnorm_s, div_one, mul_pow]
          have hA00 : A 0 0 = 1 := rfl
          have hA01 : A 0 1 = -1 := rfl
          have hb0 : b 0 = 1 := rfl
          rw [hA00, hA01, hb0]; ring
        have hgradR_eq : -(1 / 4 : ℝ) * gradWnLossR A b 2 (r s) (u s) =
            -(1 / 4) * r s * ((r s ^ 2 * (u s 0 ^ 2 - u s 1 ^ 2) - 1) * (u s 0 ^ 2 - u s 1 ^ 2)) :=
          by
            rw [gradWnLossR_def, hnorm_s, div_one, one_mul, PiLp.inner_apply, Fin.sum_univ_two]
            simp only [RCLike.inner_apply, conj_trivial, gradFactorizedLoss_apply, polarParam_apply,
              hnorm_s, div_one, hw_eval, Fin.isValue,
              show A 0 0 = 1 from rfl, show A 0 1 = -1 from rfl]
            ring
        have hdiff_neg : u s 0 ^ 2 - u s 1 ^ 2 < -1 / 2 := by
          have := hφ_pos s hsIcc; dsimp only [φ] at this; linarith
        have hres_le : r s ^ 2 * (u s 0 ^ 2 - u s 1 ^ 2) - 1 ≤ -1 := by
          have hle0 : u s 0 ^ 2 - u s 1 ^ 2 ≤ 0 := by linarith
          have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (r s)) hle0; linarith
        have hprod_ge : 1 / 2 ≤ (r s ^ 2 * (u s 0 ^ 2 - u s 1 ^ 2) - 1) *
            (u s 0 ^ 2 - u s 1 ^ 2) := by nlinarith
        have hrs_pos : 0 < r s := (hpos_Icc s hsIcc).1
        have hr_le : -(1 / 4 : ℝ) * gradWnLossR A b 2 (r s) (u s) ≤ -(1 / 8) * r s := by
          rw [hgradR_eq]; nlinarith
        rw [show -(1 / 4 : ℝ) * gradWnLossR A b 2 (r s) (u s) * Real.exp ((1 / 8) * s) +
            r s * (Real.exp ((1 / 8) * s) * (1 / 8)) =
            (-(1 / 4) * gradWnLossR A b 2 (r s) (u s) + (1 / 8) * r s) *
              Real.exp ((1 / 8) * s) by ring]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
    have hψ_le := hψ_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    dsimp only [ψ] at hψ_le
    rw [hr0, mul_zero, Real.exp_zero, mul_one] at hψ_le
    rw [show -(1 / 8 : ℝ) * t = -((1 / 8) * t) by ring, Real.exp_neg, ← div_eq_mul_inv,
      le_div_iff₀ (Real.exp_pos ((1 / 8) * t))]
    exact hψ_le
  have ht_Icc : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  exact ⟨hunorm_Icc t ht_Icc, (hpos_Icc t ht_Icc).1, (hpos_Icc t ht_Icc).2,
    hφ_pos t ht_Icc, hr_decay⟩

/-- Constructive refutation of the literal printed statement of constant-rate optimality under
the initialization hypothesis $\tilde{\eta}^{1/2} \le r_0 \le \|\mathbf{A}^\dagger
\mathbf{b}\|_2^{1/L}$,
exhibiting a global trajectory converging to $\mathbf{0} \notin S_+$ with loss bounded below by
$1/4$. -/
theorem optimality_constant_rate_literal_false :
    ¬ (∀ {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (b : EuclideanSpace ℝ (Fin M))
      {L : ℕ}, 2 ≤ L → ∀ {ηtilde : ℝ}, 0 < ηtilde →
      ∀ {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)},
      IsWnGradientFlow A b L (fun _ ↦ ηtilde) (fun _ ↦ 1) r u →
      0 < r 0 → isPosVec (u 0) → ‖u 0‖ = 1 →
      Real.sqrt ηtilde ≤ r 0 →
      r 0 ≤ ‖LinearMap.moorePenroseInverse A.toEuclideanLin b‖ ^ ((1 : ℝ) / (L : ℝ)) →
      (∃ v, isPosVec v ∧ A.toEuclideanLin v = 0) →
      (nonnegSolSet A b).Nonempty →
      ∀ {xprod_inf : EuclideanSpace ℝ (Fin N)},
      Tendsto (fun t ↦ hadamardPowNat (polarParam (r t) (u t)) L) atTop (nhds xprod_inf) →
      ((∃ c > 0, ∀ t ≥ (0 : ℝ),
          factorizedLoss A b L (polarParam (r t) (u t)) ≤
            factorizedLoss A b L (polarParam (r 0) (u 0)) * Real.exp (-c * t)) ∧
        xprod_inf ∈ nonnegSolSet A b) ∧
      (1 ≤ magnificationFactor A b L ηtilde (r 0) ∧
        ∀ [NeZero N],
          let q₀ := hadamardPowNat (polarParam (r 0) (u 0)) L
          let w := initWeight q₀ L
          let Q := minWeightedL1Norm A b w
          let β₁ := betaOne q₀ L
          let βmin := betaMin q₀ L
          let ρ := magnificationFactor A b L ηtilde (r 0)
          weightedL1Norm w xprod_inf - Q ≤
            l1ErrorBound L Q (ρ ^ (-(L : ℝ)) * β₁) (ρ ^ (-(L : ℝ)) * βmin) * Q)) := by
  intro hclaim
  let A : Matrix (Fin 1) (Fin 2) ℝ := ![![1, -1]]
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 20, Real.sqrt 399 / 20]
  have hu₀_norm : ‖u₀‖ = 1 := by
    have hsq : ‖u₀‖ ^ 2 = 1 := by
      rw [norm_sq_vec2]; change (1 / 20 : ℝ) ^ 2 + (Real.sqrt 399 / 20) ^ 2 = 1
      rw [div_pow (Real.sqrt 399) 20, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [norm_nonneg u₀]
  have hu₀_pos : isPosVec u₀ := isPosVec_iff.mpr fun i ↦ by
    dsimp only [u₀]; fin_cases i
    · norm_num
    · change 0 < Real.sqrt 399 / 20; positivity
  have hv_ex : ∃ v, isPosVec v ∧ A.toEuclideanLin v = 0 := by
    refine ⟨onesVec 2, isPosVec_iff.mpr fun _ ↦ by simp, ?_⟩
    ext i; fin_cases i; rw [toEuclideanLin_apply_coord, Fin.sum_univ_two]; simp [A]
  have hS : (nonnegSolSet A b).Nonempty := by
    refine ⟨WithLp.toLp 2 ![1, 0], mem_nonnegSolSet_iff.mpr
      ⟨isNonnegVec_iff.mpr fun i ↦ by fin_cases i <;> norm_num, ?_⟩⟩
    ext i; fin_cases i; rw [toEuclideanLin_apply_coord, Fin.sum_univ_two]; simp [A, b]
  let U : Set (ℝ × EuclideanSpace ℝ (Fin 2)) := {q | 1 / 2 < ‖q.2‖}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_snd.norm
  let v_ode : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × EuclideanSpace ℝ (Fin 2) :=
    fun q ↦ (-(1 / 4 : ℝ) * gradWnLossR A b 2 q.1 q.2, -(1 : ℝ) • gradWnLossU A b 2 q.1 q.2)
  have hv_ode : ContDiffOn ℝ 1 v_ode U := fun p hp ↦ by
    change 1 / 2 < ‖p.2‖ at hp
    have hp2 : p.2 ≠ 0 := fun hz ↦ by rw [hz, norm_zero] at hp; norm_num at hp
    exact (contDiffAt_wnVectorField A b 2 contDiff_const hp2).contDiffWithinAt
  have hx₀U : ((1 / 2 : ℝ), u₀) ∈ U := by change 1 / 2 < ‖u₀‖; rw [hu₀_norm]; norm_num
  let K : Set (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    Icc (-1 : ℝ) 1 ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_sphere 0 1)
  have hKU : K ⊆ U := by
    rintro ⟨_, w⟩ ⟨_, hw⟩
    have hw1 : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    change 1 / 2 < ‖w‖; rw [hw1]; norm_num
  have htrap : ∀ (T : ℝ) (γ : ℝ → ℝ × EuclideanSpace ℝ (Fin 2)), 0 < T → γ 0 = (1 / 2, u₀) →
      (∀ t ∈ Ico 0 T, γ t ∈ U ∧ HasDerivWithinAt γ (v_ode (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ K := by
    intro T γ _ hγ0 hγ t ht
    have hbds := counterexample5_bounds_of_Icc ht.1 (congrArg Prod.fst hγ0)
      (congrArg Prod.snd hγ0) fun s hs ↦ hγ s ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hexp_le : Real.exp (-(1 / 8) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [ht.1])
    exact ⟨⟨by linarith [hbds.2.1], by linarith [hbds.2.2.2.2]⟩,
      by simpa [Metric.mem_sphere, dist_zero_right] using hbds.1⟩
  obtain ⟨γ, hγ0, hγ_sol, _⟩ :=
    ODE.existsUnique_globalForward_of_compactTrapping hU hv_ode hx₀U hK hKU htrap
  let r : ℝ → ℝ := fun t ↦ (γ t).1
  let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (γ t).2
  have hflow : IsWnGradientFlow A b 2 (fun _ ↦ 1 / 4) (fun _ ↦ 1) r u := by
    rw [isWnGradientFlow_def]
    exact fun t ht ↦ ⟨hasDerivAt_fst_of_prod (hγ_sol t ht).2.2,
      hasDerivAt_snd_of_prod (hγ_sol t ht).2.2⟩
  have hr0_eq : r 0 = 1 / 2 := congrArg Prod.fst hγ0
  have hu0_eq : u 0 = u₀ := congrArg Prod.snd hγ0
  have hr0_pos : 0 < r 0 := by rw [hr0_eq]; norm_num
  have hu0_pos : isPosVec (u 0) := by rw [hu0_eq]; exact hu₀_pos
  have hu0_norm : ‖u 0‖ = 1 := by rw [hu0_eq]; exact hu₀_norm
  have hsqrt_le : Real.sqrt (1 / 4 : ℝ) ≤ r 0 := by
    rw [hr0_eq]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hr0_le :
      r 0 ≤ ‖LinearMap.moorePenroseInverse A.toEuclideanLin b‖ ^ ((1 : ℝ) / (2 : ℕ)) := by
    let zmp : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, -1 / 2]
    have hmp_eq : LinearMap.moorePenroseInverse A.toEuclideanLin b = zmp :=
      moorePenrose_eq_of_transpose A (w := WithLp.toLp 2 ![1 / 2])
        (by ext i; fin_cases i <;> rw [toEuclideanLin_transpose_apply_coord, Fin.sum_univ_one] <;>
              norm_num [zmp, A])
        (by ext i; fin_cases i; rw [toEuclideanLin_apply_coord, Fin.sum_univ_two]
            norm_num [A, b, zmp])
    have hmp_norm : ‖LinearMap.moorePenroseInverse A.toEuclideanLin b‖ = Real.sqrt (1 / 2) := by
      rw [hmp_eq, ← Real.sqrt_sq (norm_nonneg zmp), norm_sq_vec2]; simp [zmp]; norm_num
    rw [hr0_eq, hmp_norm]
    have hpow4 : (1 / 2 : ℝ) ^ 4 ≤ (Real.sqrt (1 / 2) ^ ((1 : ℝ) / (2 : ℕ))) ^ 4 := by
      rw [← Real.rpow_natCast (Real.sqrt (1 / 2) ^ ((1 : ℝ) / (2 : ℕ))) 4,
        ← Real.rpow_mul (Real.sqrt_nonneg _),
        show ((1 : ℝ) / (2 : ℕ)) * (4 : ℕ) = (2 : ℕ) by norm_num,
        Real.rpow_natCast, Real.sq_sqrt (by norm_num)]; norm_num
    exact (pow_le_pow_iff_left₀ (by norm_num) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
      (by norm_num : (4 : ℕ) ≠ 0)).mp hpow4
  have hglobal_bds :
      ∀ t ≥ (0 : ℝ), ‖u t‖ = 1 ∧ 0 < r t ∧ r t ≤ (1 / 2 : ℝ) * Real.exp (-(1 / 8) * t) :=
    fun t ht ↦ by
      have hbds := counterexample5_bounds_of_Icc ht hr0_eq hu0_eq fun s hs ↦
        ⟨(hγ_sol s hs.1).1, (hγ_sol s hs.1).2.2.hasDerivWithinAt⟩
      exact ⟨hbds.1, hbds.2.1, hbds.2.2.2.2⟩
  have hlim0 : Tendsto (fun t ↦ hadamardPowNat (polarParam (r t) (u t)) 2) atTop (nhds 0) := by
    have hr_zero : Tendsto r atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun t ↦ (1 / 2 : ℝ) * Real.exp (-(1 / 8) * t)) ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        rw [Real.norm_eq_abs, abs_of_pos (hglobal_bds t ht).2.1]; exact (hglobal_bds t ht).2.2
      · simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
          (by norm_num : (-(1 / 8) : ℝ) < 0))).const_mul (1 / 2 : ℝ)
    have hpol_zero : Tendsto (fun t ↦ polarParam (r t) (u t)) atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ hr_zero
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hu_ne : u t ≠ 0 := fun hz ↦ by
        have h := (hglobal_bds t ht).1; rw [hz, norm_zero] at h; norm_num at h
      rw [norm_polarParam_of_ne_zero (r t) hu_ne, abs_of_pos (hglobal_bds t ht).2.1]
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ hadamardPowNat x 2) := by
      have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ hadamardPowNat x 2) =
          fun x ↦ e (fun i : Fin 2 ↦ x i ^ 2) := funext fun x ↦ hadamardPowNat_def x 2
      rw [hfun]; exact e.continuous.comp (continuous_pi fun i ↦ (PiLp.continuous_apply 2 _ i).pow 2)
    have h0 : hadamardPowNat (0 : EuclideanSpace ℝ (Fin 2)) 2 = 0 := by
      ext i; simp [hadamardPowNat_apply]
    rw [show (fun t ↦ hadamardPowNat (polarParam (r t) (u t)) 2) =
      (fun x ↦ hadamardPowNat x 2) ∘ fun t ↦ polarParam (r t) (u t) from rfl, ← h0]
    exact (hcont.tendsto 0).comp hpol_zero
  obtain ⟨⟨_, hxprod_mem⟩, _⟩ :=
    hclaim A b (by omega) (by norm_num) hflow hr0_pos hu0_pos hu0_norm hsqrt_le hr0_le hv_ex hS
      hlim0
  have h0_eq := (mem_nonnegSolSet_iff.mp hxprod_mem).2
  rw [map_zero] at h0_eq
  have h1 := congrArg (fun z ↦ z 0) h0_eq
  simp [b] at h1

end RefuteOptimalityConstantRate

end Papers.arxiv_2305_05448
