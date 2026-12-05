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

import PaperLib.Analysis.ODE.AutonomousFlow
import Papers.arxiv_2305_05448.DynamicReductionAndBregman
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Literal Disproofs of Erroneous Printed Statements in `arXiv:2305.05448v4`

This module provides constructive counterexamples, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), refuting six of the seven erroneous literal statements
identified in *Robust Implicit Regularization via Weight Normalization* (`arXiv:2305.05448v4`,
`main.tex`; see `Papers.arxiv_2305_05448.ConstantRateRefutation`
in `ConstantRateRefutation.lean` for Item 5, `\label{theorem:optimality_constant_rate}` at
`main.tex:427-446`):

1. `convergence_rate_literal_false`, `convergence_rate_literal_false_surjective`
   (`\label{lemma:Convergence rate}`, `main.tex:605-611`, display `\eqref{eq:loss_non_increasing}`
   at `main.tex:608`): the displayed exponential decay rate prints `cx ^ 2` instead of the proved
   `cx ^ (2 * L - 2)` (`main.tex:1441-1452`).
2. `invariant_compare_1_literal_false` (`\label{lemma:invariant_compare_1}`,
   `main.tex:730-746`, display at `main.tex:739`): for `L ≠ 2`, the displayed right-hand side
   writes `x_WN(0) ^ L` inside the `(2 - L)`-th power instead of `x_WN(0)` (`main.tex:770`).
3. `l1_equivalence_positive_literal_false`, `l1_equivalence_positive_v4_literal_false`
   (`\label{theorem:L1_equivalence_positive}`, `main.tex:397-424`): the printed threshold
   `Q > c_L * β₁ ^ (2 / L)` (`main.tex:405`) has the wrong homogeneity degree, and `v4`
   additionally changed the `L > 2` exponent in `\eqref{eq:eps}` (`main.tex:421`) from `1 - 2 / L`
   to `1 - L / 2`. Both the `l1ErrorBound` (`1 - 2 / L`) form and the exact literal `v4`
   (`1 - L / 2`) form are constructively refuted.
4. `optimality_dynamic_rate_literal_false` (`\label{theorem:optimality_dynamic_rate}`,
   `main.tex:521-527`): Part 2 omits the threshold condition `c_L * β₁ < Q` (refuted here for
   `l1ErrorBound`, `1 - 2 / L`; under `v4`'s `1 - L / 2` exponent at `main.tex:421`,
   `r₀ ≤ ‖A† b‖^(1/L)` forces `Q > β₁` so both numerator and denominator become negative and the
   error ratio stays below the `v4` formula).
5. `Papers.arxiv_2305_05448.optimality_constant_rate_literal_false`
   (`ConstantRateRefutation.lean`): literal refutation of `\label{theorem:optimality_constant_rate}`
   (`main.tex:427-446`).
6. `convergence_dynamic_rate_literal_false`, `convergence_dynamic_rate_nonneg_literal_false`
   (`\label{lemma:convergence_dynamic_rate}`, `main.tex:939-941`, proof `main.tex:1631`): the
   literal lemma omits strict initial positivity `u(0) > 0` (even the proof writes `w(0) ≥ 0`),
   allowing stationary boundary flows with nonzero constant loss.
7. `bounded_above_implies_bounded_below_literal_false`
   (`\label{lemma:Bounded above implies bounded below}`, `main.tex:778-780, 1474`): the lemma
   inherits `L ∈ ℕ` (`1 ≤ L`) from `\label{lemma:invariant_compare_1}` and its proof
   (`main.tex:1474`) claims that the `L ≠ 2` divergence argument works whenever `L ≠ 2`;
   at `L = 1`, the exponent `2 / L - 1 = 1` is positive (not negative) and stays bounded as
   coordinates approach zero.

## Main declarations

- `Papers.arxiv_2305_05448.convergence_rate_literal_false`
- `Papers.arxiv_2305_05448.convergence_rate_literal_false_surjective`
- `Papers.arxiv_2305_05448.invariant_compare_1_literal_false`
- `Papers.arxiv_2305_05448.l1_equivalence_positive_literal_false`
- `Papers.arxiv_2305_05448.l1_equivalence_positive_v4_literal_false`
- `Papers.arxiv_2305_05448.optimality_dynamic_rate_literal_false`
- `Papers.arxiv_2305_05448.convergence_dynamic_rate_nonneg_literal_false`
- `Papers.arxiv_2305_05448.convergence_dynamic_rate_literal_false`
- `Papers.arxiv_2305_05448.bounded_above_implies_bounded_below_literal_false`
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology Real
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2305_05448

/-! ### Shared Private Helpers for ODE Existence and Flow Calculus -/

section SharedHelpers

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

private lemma hasDerivAt_euclidean {N : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin N)}
    {x' : EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hx : ∀ i : Fin N, HasDerivAt (fun s ↦ x s i) (x' i) t) :
    HasDerivAt x x' t := by
  let e : (Fin N → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm
  have hpi : HasFDerivAt (fun s i ↦ x s i)
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (x' i)) t := by
    rw [hasFDerivAt_pi]
    exact fun i ↦ (hx i).hasFDerivAt
  have hcomp := (e.hasFDerivAt.comp t hpi).hasDerivAt
  have hfn : (⇑e ∘ fun s i ↦ x s i) = x := funext fun s ↦ rfl
  have hderiv : (e.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (x' i))) 1 =
      x' := by
    ext i
    simp [e]
  rwa [hfn, hderiv] at hcomp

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

private lemma isOpen_isPosVec {N : ℕ} : IsOpen {z : EuclideanSpace ℝ (Fin N) | isPosVec z} := by
  have heq : {z : EuclideanSpace ℝ (Fin N) | isPosVec z} =
      ⋂ i : Fin N, (fun z : EuclideanSpace ℝ (Fin N) ↦ z i) ⁻¹' Ioi 0 := by
    ext z; simp [isPosVec_iff]
  rw [heq]; exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ i)

private lemma isCompact_posBox {N : ℕ} (a b : ℝ) :
    IsCompact {z : EuclideanSpace ℝ (Fin N) | ∀ i : Fin N, a ≤ z i ∧ z i ≤ b} := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm
  have hK_eq : {z : EuclideanSpace ℝ (Fin N) | ∀ i : Fin N, a ≤ z i ∧ z i ≤ b} =
      e '' Set.pi Set.univ (fun _ : Fin N ↦ Icc a b) := by
    ext z; refine ⟨fun hz ↦ ⟨fun i ↦ z i, fun i _ ↦ hz i, by ext i; rfl⟩, ?_⟩
    rintro ⟨w, hw, rfl⟩ i; exact hw i (Set.mem_univ i)
  rw [hK_eq]; exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image e.continuous

private lemma bregmanTerm_four_eq {a y : ℝ} (hy : 0 < y) :
    bregmanTerm 4 a (y ^ 4) =
      (1 / 4 : ℝ) * (2 * y ^ 2 + 2 * a * (y ^ 2)⁻¹ - 4 * a ^ ((1 : ℝ) / 2)) := by
  rw [bregmanTerm_gt_two_eq (by omega : 3 ≤ 4) a (pow_pos hy 4)]
  have hpow1 : (y ^ 4) ^ ((2 : ℝ) / (4 : ℕ)) = y ^ 2 := by
    rw [← Real.rpow_natCast y 4, ← Real.rpow_mul hy.le,
      show ((4 : ℕ) : ℝ) * ((2 : ℝ) / (4 : ℕ)) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  have hpow2 : (y ^ 4) ^ ((2 : ℝ) / (4 : ℕ) - 1) = (y ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast y 4, ← Real.rpow_mul hy.le,
      show ((4 : ℕ) : ℝ) * ((2 : ℝ) / (4 : ℕ) - 1) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hy.le, Real.rpow_natCast]
  rw [hpow1, hpow2]; norm_num [mul_comm, mul_assoc, mul_left_comm]

private lemma bregmanTerm_four_coord_bounds {a A_bd y C : ℝ} (ha1 : 1 ≤ a) (haA : a ≤ A_bd)
    (hy : 0 < y) (hle : bregmanTerm 4 a (y ^ 4) ≤ C) :
    let M : ℝ := 4 * max C 0 + 4 * A_bd ^ ((1 : ℝ) / 2)
    0 < M ∧ Real.sqrt (2 / M) ≤ y ∧ y ≤ Real.sqrt (M / 2) := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  set M : ℝ := 4 * max C 0 + 4 * A_bd ^ ((1 : ℝ) / 2)
  have hM_pos : 0 < M := by
    have h1 : 0 < A_bd ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos (lt_of_lt_of_le ha0 haA) _
    linarith [le_max_right C 0]
  rw [bregmanTerm_four_eq hy] at hle
  have ha_rpow : a ^ ((1 : ℝ) / 2) ≤ A_bd ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow ha0.le haA (by norm_num)
  have hsum_le : 2 * y ^ 2 + 2 * a * (y ^ 2)⁻¹ ≤ M := by linarith [le_max_left C 0]
  have hsq_pos : 0 < y ^ 2 := sq_pos_of_pos hy
  have hy_ub : y ≤ Real.sqrt (M / 2) := by
    have hterm_nn : 0 ≤ 2 * a * (y ^ 2)⁻¹ := by positivity
    calc y = Real.sqrt (y ^ 2) := (Real.sqrt_sq hy.le).symm
      _ ≤ Real.sqrt (M / 2) := Real.sqrt_le_sqrt (by linarith)
  have hy_lb : Real.sqrt (2 / M) ≤ y := by
    have hterm_nn : 0 ≤ 2 * y ^ 2 := by positivity
    have hinv_le : 2 * (y ^ 2)⁻¹ ≤ M := by
      have h1 : 2 * (y ^ 2)⁻¹ ≤ 2 * a * (y ^ 2)⁻¹ := by
        have h2 : 0 ≤ 2 * (y ^ 2)⁻¹ := by positivity
        nlinarith
      linarith
    have hle_sq : 2 / M ≤ y ^ 2 := by
      rw [div_le_iff₀ hM_pos]
      have h1 := mul_le_mul_of_nonneg_right hinv_le hsq_pos.le
      rw [mul_assoc, inv_mul_cancel₀ hsq_pos.ne', mul_one] at h1; linarith
    calc Real.sqrt (2 / M) ≤ Real.sqrt (y ^ 2) := Real.sqrt_le_sqrt hle_sq
      _ = y := Real.sqrt_sq hy.le
  exact ⟨hM_pos, hy_lb, hy_ub⟩

private lemma bregmanTerm_four_le_of_div {N : ℕ} {zstar x : EuclideanSpace ℝ (Fin N)}
    (hz : isPosVec zstar) (hx : isPosVec x) (i : Fin N) :
    bregmanTerm 4 (zstar i) (x i ^ 4) ≤ specificBregmanDiv 4 zstar (hadamardPowNat x 4) := by
  rw [specificBregmanDiv_eq_sum]
  simpa [hadamardPowNat_apply] using Finset.single_le_sum (fun j _ ↦
    bregmanTerm_nonneg (by omega) (isNonnegVec_iff.mp hz.isNonnegVec j)
      (pow_pos (isPosVec_iff.mp hx j) 4)) (Finset.mem_univ i)

private lemma continuousOn_specificBregmanDiv_four {N : ℕ} {z : EuclideanSpace ℝ (Fin N)}
    (_ : isPosVec z) {x : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hx_cont : ContinuousOn x (Icc 0 t)) (hx_pos : ∀ s ∈ Icc 0 t, isPosVec (x s)) :
    ContinuousOn (fun s ↦ specificBregmanDiv 4 z (hadamardPowNat (x s) 4)) (Icc 0 t) := by
  let g : ℝ → ℝ := fun s ↦ ∑ i : Fin N, (1 / 4 : ℝ) *
    (2 * x s i ^ 2 + 2 * z i * (x s i ^ 2)⁻¹ - 4 * z i ^ ((1 : ℝ) / 2))
  have hg_cont : ContinuousOn g (Icc 0 t) := continuousOn_finsetSum Finset.univ fun i _ ↦ by
    have hxi : ContinuousOn (fun s ↦ x s i) (Icc 0 t) :=
      (PiLp.continuous_apply 2 _ i).comp_continuousOn hx_cont
    have hxi_sq_ne : ∀ s ∈ Icc 0 t, x s i ^ 2 ≠ 0 :=
      fun s hs ↦ pow_ne_zero 2 (ne_of_gt (isPosVec_iff.mp (hx_pos s hs) i))
    exact continuousOn_const.mul (((continuousOn_const.mul (hxi.pow 2)).add
      (continuousOn_const.mul ((hxi.pow 2).inv₀ hxi_sq_ne))).sub continuousOn_const)
  refine hg_cont.congr fun s hs ↦ ?_
  rw [specificBregmanDiv_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa [hadamardPowNat_apply] using
    bregmanTerm_four_eq (isPosVec_iff.mp (hx_pos s hs) i)

private lemma rpow_half_sub_one_eq_inv {a b : ℝ} (hb : 0 < b) (hab : a = b ^ (2 : ℕ)) :
    a ^ ((2 : ℝ) / 4 - 1) = 1 / b := by
  rw [hab, ← Real.rpow_natCast b 2, ← Real.rpow_mul hb.le,
    show ((2 : ℕ) : ℝ) * ((2 : ℝ) / 4 - 1) = -1 by norm_num, Real.rpow_neg hb.le,
    Real.rpow_one, one_div]

private lemma moorePenrose_eq_of_transpose {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    {b w : EuclideanSpace ℝ (Fin M)} {zmp : EuclideanSpace ℝ (Fin N)}
    (hw : zmp = Aᵀ.toEuclideanLin w) (hz : A.toEuclideanLin zmp = b) :
    LinearMap.moorePenroseInverse A.toEuclideanLin b = zmp := by
  have hsub := sub_projA_transpose_mulVec_eq_zero A w
  rw [← hw, sub_eq_zero, projA_apply, hz] at hsub; exact hsub.symm

private lemma norm_sq_vec1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = x 0 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs]

private lemma norm_sq_vec2 (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]

private lemma norm_sq_vec4 (x : EuclideanSpace ℝ (Fin 4)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs]

end SharedHelpers

/-! ### 1. Literal Disproof of `\label{lemma:Convergence rate}` (`main.tex:605-611`) -/

section RefuteConvergenceRate

/-- Constructive refutation of the literal printed statement of `\label{lemma:Convergence rate}`
(`main.tex:605-611`, display `\eqref{eq:loss_non_increasing}` at `main.tex:608`), where the
displayed decay exponent prints $c_{\mathbf{x}}^2$ in place of $c_{\mathbf{x}}^{2L - 2}$
(`main.tex:1441-1452`). -/
theorem convergence_rate_literal_false :
    ¬ (∀ {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (b : EuclideanSpace ℝ (Fin M))
      (L : ℕ), 1 ≤ L → ∀ (ηr ηu r : ℝ → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin N)),
      IsWnGradientFlow A b L ηr ηu r u → ‖u 0‖ ^ 2 = 1 →
      (∀ t ≥ (0 : ℝ), 0 < ηr t ∧ 0 < ηu t) →
      ∀ (t₀ T cr cu cx : ℝ), 0 ≤ t₀ → t₀ ≤ T → 0 < cr → 0 < cu → 0 < cx →
      (∀ t ∈ Set.Icc t₀ T, cr ≤ ηr t ∧ cu ≤ ηu t) →
      ∀ (I : Finset (Fin N)),
        (∀ t ∈ Set.Icc t₀ T, ∀ i ∈ I, cx ≤ |polarParam (r t) (u t) i|) →
        Function.Bijective (A.submatrix id (fun j : I ↦ j.1)).toEuclideanLin →
        ∀ t ∈ Set.Icc t₀ T,
          factorizedLoss A b L (polarParam (r t) (u t)) ≤
            factorizedLoss A b L (polarParam (r t₀) (u t₀)) *
              Real.exp (-min cr (cu * cx ^ 2 * (I.card : ℝ)) *
                (2 * (L : ℝ) * cx ^ 2 *
                  (A.submatrix id (fun j : I ↦ j.1)).minSingularValue ^ 2) * (t - t₀))) := by
  intro hclaim
  let A : Matrix (Fin 1) (Fin 1) ℝ := ![![1]]
  let b : EuclideanSpace ℝ (Fin 1) := 0
  let ηr : ℝ → ℝ := fun _ ↦ 1
  let ηu : ℝ → ℝ := fun _ ↦ 1
  let r : ℝ → ℝ := fun t ↦ (64 + 6 * t) ^ ((-1 : ℝ) / 6)
  let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ onesVec 1
  have hu_norm : ‖onesVec 1‖ = 1 := by
    have hsq : ‖onesVec 1‖ ^ 2 = 1 := by rw [norm_sq_vec1]; simp
    nlinarith [norm_nonneg (onesVec 1)]
  have hflow : IsWnGradientFlow A b 4 ηr ηu r u := by
    rw [isWnGradientFlow_def]
    intro t ht
    have hbase : 0 < 64 + 6 * t := by linarith
    have hpol0 : polarParam (r t) (u t) 0 = r t := by simp [u, polarParam_apply, hu_norm]
    have hgradU : gradWnLossU A b 4 (r t) (u t) = 0 := by
      ext i; fin_cases i; simp [u, gradWnLossU_def, projU_apply, hu_norm, PiLp.inner_apply]
    constructor
    · have hlin : HasDerivAt (fun s : ℝ ↦ 64 + 6 * s) 6 t := by
        simpa using ((hasDerivAt_id' t).const_mul 6).const_add 64
      have hr_d : HasDerivAt r (((-1 : ℝ) / 6) * (64 + 6 * t) ^ (((-1 : ℝ) / 6) - 1) * 6) t :=
        (hlin.rpow_const (Or.inl hbase.ne')).congr_deriv (by ring)
      have hA0 : A.toEuclideanLin (hadamardPowNat (polarParam (r t) (u t)) 4) 0 = r t ^ 4 := by
        rw [toEuclideanLin_apply_coord, Fin.sum_univ_one, hadamardPowNat_apply, hpol0]; simp [A]
      have hAT0 : Aᵀ.toEuclideanLin
          (A.toEuclideanLin (hadamardPowNat (polarParam (r t) (u t)) 4) - b) 0 = r t ^ 4 := by
        rw [toEuclideanLin_transpose_apply_coord, Fin.sum_univ_one, PiLp.sub_apply,
          PiLp.zero_apply, sub_zero, hA0]; simp [A]
      have hgradR : gradWnLossR A b 4 (r t) (u t) = r t ^ 7 := by
        rw [gradWnLossR_def]; dsimp only [u]
        rw [hu_norm, div_one, one_mul, PiLp.inner_apply, Fin.sum_univ_one]
        simp only [onesVec_apply, RCLike.inner_apply, conj_trivial, gradFactorizedLoss_apply]
        have hpol0' : polarParam (r t) (onesVec 1) 0 = r t := hpol0
        have hAT0' : Aᵀ.toEuclideanLin
            (A.toEuclideanLin (hadamardPowNat (polarParam (r t) (onesVec 1)) 4) - b) 0 =
            r t ^ 4 := hAT0
        rw [hAT0', hpol0']; ring
      have hr7 : r t ^ 7 = (64 + 6 * t) ^ (((-1 : ℝ) / 6) - 1) := by
        dsimp only [r]
        rw [← Real.rpow_natCast ((64 + 6 * t) ^ ((-1 : ℝ) / 6)) 7, ← Real.rpow_mul hbase.le]
        congr 1; norm_num
      rw [hgradR, hr7]; convert hr_d using 1; simp only [ηr]; ring
    · rw [hgradU, smul_zero]; exact hasDerivAt_const t (onesVec 1)
  have hu0 : ‖u 0‖ ^ 2 = 1 := by simp [u, hu_norm]
  have hx_lb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i ∈ (Finset.univ : Finset (Fin 1)),
      (2 / 5 : ℝ) ≤ |polarParam (r t) (u t) i| := by
    intro t ht i _; obtain rfl := Subsingleton.elim i 0
    have ht0 : 0 < 64 + 6 * t := by linarith [ht.1]
    have hpol : polarParam (r t) (u t) 0 = r t := by simp [u, polarParam_apply, hu_norm]
    rw [hpol, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
    have hpow6 : (2 / 5 : ℝ) ^ 6 ≤ ((70 : ℝ) ^ ((-1 : ℝ) / 6)) ^ 6 := by
      rw [← Real.rpow_natCast ((70 : ℝ) ^ ((-1 : ℝ) / 6)) 6, ← Real.rpow_mul (by norm_num),
        show ((-1 : ℝ) / 6) * (6 : ℕ) = -1 by norm_num, Real.rpow_neg (by norm_num), Real.rpow_one]
      norm_num
    exact ((pow_le_pow_iff_left₀ (by norm_num) (Real.rpow_nonneg (by norm_num) _)
      (by norm_num : (6 : ℕ) ≠ 0)).mp hpow6).trans
      (Real.rpow_le_rpow_of_nonpos ht0 (by linarith [ht.2]) (by norm_num))
  let I : Finset (Fin 1) := Finset.univ
  let B : Matrix (Fin 1) I ℝ := A.submatrix id (fun j : I ↦ j.1)
  have hB0 : ∀ x : EuclideanSpace ℝ I, B.toEuclideanLin x 0 = x ⟨0, Finset.mem_univ 0⟩ := fun x ↦ by
    rw [toEuclideanLin_apply_coord, Finset.sum_eq_single ⟨0, Finset.mem_univ 0⟩]
    · rw [show B 0 ⟨0, Finset.mem_univ 0⟩ = 1 from rfl, one_mul]
    · intro k _ hk; exact absurd (Subsingleton.elim k ⟨0, Finset.mem_univ 0⟩) hk
    · simp
  have hAI : Function.Bijective B.toEuclideanLin :=
    Function.bijective_iff_has_inverse.mpr
      ⟨fun y ↦ WithLp.toLp 2 (fun _ : I ↦ y 0),
        fun x ↦ by ext j; obtain rfl := Subsingleton.elim j ⟨0, Finset.mem_univ 0⟩; exact hB0 x,
        fun y ↦ by ext i; obtain rfl := Subsingleton.elim i 0; exact hB0 _⟩
  have hB_sing : B.minSingularValue = 1 := by
    let e : EuclideanSpace ℝ I := WithLp.toLp 2 (fun _ ↦ 1)
    have he_norm : ‖e‖ = 1 := by
      have hsq : ‖e‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e, I]
      nlinarith [norm_nonneg e]
    have hBe_norm : ‖B.toEuclideanLin e‖ = 1 := by
      have hsq : ‖B.toEuclideanLin e‖ ^ 2 = 1 := by rw [norm_sq_vec1, hB0 e]; simp [e]
      nlinarith [norm_nonneg (B.toEuclideanLin e)]
    have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ I) = 1 := by
      rw [finrank_euclideanSpace, Fintype.card_coe, Finset.card_univ, Fintype.card_fin]
    have hsing := B.toEuclideanLin.singularValues_eq_single_of_finrank_eq_one hfinrank he_norm
    rw [Matrix.minSingularValue_def, show Fintype.card I - 1 = 0 by simp [I], hsing,
      Finsupp.single_eq_same, hBe_norm]
  have hineq := hclaim A b 4 (by omega) ηr ηu r u hflow hu0
    (fun _ _ ↦ ⟨zero_lt_one, zero_lt_one⟩) 0 1 1 1 (2 / 5)
    le_rfl zero_le_one zero_lt_one zero_lt_one (by norm_num)
    (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) I hx_lb hAI 1 ⟨zero_le_one, le_rfl⟩
  have hloss0 : factorizedLoss A b 4 (polarParam (r 0) (u 0)) = 1 / 2048 := by
    have hr0_eq : r 0 = 1 / 2 := by
      dsimp only [r]
      rw [mul_zero, add_zero, show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num,
        ← Real.rpow_natCast (2 : ℝ) 6, ← Real.rpow_mul (by norm_num),
        show ((6 : ℕ) : ℝ) * ((-1 : ℝ) / 6) = -1 by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_one]; norm_num
    have hpol0 : polarParam (r 0) (u 0) 0 = 1 / 2 := by simp [u, polarParam_apply, hu_norm, hr0_eq]
    have hres0 : (A.toEuclideanLin (hadamardPowNat (polarParam (r 0) (u 0)) 4) - b) 0 =
        (1 / 2) ^ 4 := by
      rw [PiLp.sub_apply, toEuclideanLin_apply_coord, Fin.sum_univ_one, hadamardPowNat_apply, hpol0]
      simp [A, b]
    rw [factorizedLoss_def, norm_sq_vec1, hres0]; norm_num
  have hloss1 :
      factorizedLoss A b 4 (polarParam (r 1) (u 1)) = (1 / 8) * (70 : ℝ) ^ ((-4 : ℝ) / 3) := by
    have hpol1 : polarParam (r 1) (u 1) 0 = (70 : ℝ) ^ ((-1 : ℝ) / 6) := by
      simp [u, r, polarParam_apply, hu_norm]; norm_num
    have hres1 : (A.toEuclideanLin (hadamardPowNat (polarParam (r 1) (u 1)) 4) - b) 0 =
        ((70 : ℝ) ^ ((-1 : ℝ) / 6)) ^ 4 := by
      rw [PiLp.sub_apply, toEuclideanLin_apply_coord, Fin.sum_univ_one, hadamardPowNat_apply, hpol1]
      simp [A, b]
    have hpow8 : (((70 : ℝ) ^ ((-1 : ℝ) / 6)) ^ 4) ^ 2 = (70 : ℝ) ^ ((-4 : ℝ) / 3) := by
      rw [← pow_mul, ← Real.rpow_natCast ((70 : ℝ) ^ ((-1 : ℝ) / 6)) 8,
        ← Real.rpow_mul (by norm_num)]; congr 1; norm_num
    rw [factorizedLoss_def, norm_sq_vec1, hres1, hpow8]; norm_num
  have hexp_eq : -min (1 : ℝ) (1 * (2 / 5) ^ 2 * (I.card : ℝ)) *
      (2 * ((4 : ℕ) : ℝ) * (2 / 5) ^ 2 * B.minSingularValue ^ 2) * (1 - 0) = -128 / 625 := by
    rw [hB_sing, show (I.card : ℝ) = 1 by simp [I]]; norm_num
  dsimp only [B] at hexp_eq
  rw [hloss0, hloss1, hexp_eq] at hineq
  have hexp_ub : Real.exp (-128 / 625) ≤ 625 / 753 := by
    have h1 := Real.add_one_le_exp (128 / 625 : ℝ)
    rw [show (-128 / 625 : ℝ) = -(128 / 625) by ring, Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith)
  have hpow3 : (625 / 753 : ℝ) ^ 3 < ((32 / 35 : ℝ) ^ ((4 : ℝ) / 3)) ^ 3 := by
    rw [← Real.rpow_natCast ((32 / 35 : ℝ) ^ ((4 : ℝ) / 3)) 3, ← Real.rpow_mul (by norm_num),
      show ((4 : ℝ) / 3) * (3 : ℕ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  have hlt_rpow : (625 / 753 : ℝ) < (32 / 35 : ℝ) ^ ((4 : ℝ) / 3) :=
    (pow_lt_pow_iff_left₀ (by norm_num) (Real.rpow_nonneg (by norm_num) _)
      (by norm_num : (3 : ℕ) ≠ 0)).mp hpow3
  have hrpow_eq : (1 / 2048 : ℝ) * (32 / 35 : ℝ) ^ ((4 : ℝ) / 3) =
      (1 / 8 : ℝ) * (70 : ℝ) ^ ((-4 : ℝ) / 3) := by
    have h64 : (1 / 256 : ℝ) = (64 : ℝ) ^ ((-4 : ℝ) / 3) := by
      rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 6,
        ← Real.rpow_mul (by norm_num), show ((6 : ℕ) : ℝ) * ((-4 : ℝ) / 3) = -((8 : ℕ) : ℝ) by
          norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num
    rw [show (1 / 2048 : ℝ) = (1 / 8 : ℝ) * (1 / 256 : ℝ) by norm_num, h64, mul_assoc,
      show (64 : ℝ) ^ ((-4 : ℝ) / 3) = (64 : ℝ)⁻¹ ^ ((4 : ℝ) / 3) by
        rw [← Real.rpow_neg_one, ← Real.rpow_mul (by norm_num)]; norm_num,
      ← Real.mul_rpow (by norm_num) (by norm_num),
      show (64 : ℝ)⁻¹ * (32 / 35) = 70⁻¹ by norm_num, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num), neg_div]
  nlinarith

/-- Constructive refutation of the surjective / smallest-positive-singular-value form of the literal
printed `\label{lemma:Convergence rate}` (`main.tex:605-611`, `main.tex:608`) with exponent
$c_{\mathbf{x}}^2$ in place of $c_{\mathbf{x}}^{2L - 2}$. -/
theorem convergence_rate_literal_false_surjective :
    ¬ (∀ {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (b : EuclideanSpace ℝ (Fin M))
      (L : ℕ), 1 ≤ L → ∀ (ηr ηu r : ℝ → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin N)),
      IsWnGradientFlow A b L ηr ηu r u → ‖u 0‖ ^ 2 = 1 →
      (∀ t ≥ (0 : ℝ), 0 < ηr t ∧ 0 < ηu t) →
      ∀ (t₀ T cr cu cx : ℝ), 0 ≤ t₀ → t₀ ≤ T → 0 < cr → 0 < cu → 0 < cx →
      (∀ t ∈ Set.Icc t₀ T, cr ≤ ηr t ∧ cu ≤ ηu t) →
      ∀ (I : Finset (Fin N)),
        (∀ t ∈ Set.Icc t₀ T, ∀ i ∈ I, cx ≤ |polarParam (r t) (u t) i|) →
        Function.Surjective (A.submatrix id (fun j : I ↦ j.1)).toEuclideanLin →
        ∀ t ∈ Set.Icc t₀ T,
          factorizedLoss A b L (polarParam (r t) (u t)) ≤
            factorizedLoss A b L (polarParam (r t₀) (u t₀)) *
              Real.exp (-min cr (cu * cx ^ 2 * (I.card : ℝ)) *
                (2 * (L : ℝ) * cx ^ 2 *
                  (A.submatrix id (fun j : I ↦ j.1)).minPosSingularValue ^ 2) * (t - t₀))) := by
  intro hclaim
  apply convergence_rate_literal_false
  intro M N A b L hL ηr ηu r u hflow hu0 hηpos t₀ T cr cu cx ht₀ ht₀T hcr hcu hcx hη I hx
    hAI t ht
  rw [← Matrix.minPosSingularValue_eq_minSingularValue_of_injective hAI.injective]
  exact hclaim A b L hL ηr ηu r u hflow hu0 hηpos t₀ T cr cu cx ht₀ ht₀T hcr hcu hcx hη I hx
    hAI.surjective t ht

end RefuteConvergenceRate

/-! ### 2. Literal Disproof of `\label{lemma:invariant_compare_1}` (`main.tex:730-746`) -/

section RefuteInvariantCompare

/-- Constructive refutation of the literal printed statement of `\label{lemma:invariant_compare_1}`
(`main.tex:730-746`, display at `main.tex:739`), where the display for `L ≠ 2` raises
`rinf * x_WN(0) ^ L` to `2 - L` instead of `rinf * x_WN(0)` (`main.tex:770`). -/
theorem invariant_compare_1_literal_false :
    ¬ (∀ {M N : ℕ} [NeZero M] [NeZero N] {A : Matrix (Fin M) (Fin N) ℝ}
      {b : EuclideanSpace ℝ (Fin M)} {L : ℕ}, 2 ≤ L →
      ∀ {ηtilde : ℝ}, 0 < ηtilde →
      ∀ {x : ℝ → EuclideanSpace ℝ (Fin N)}, IsUnnormGradientFlow A b L x →
      isPosVec (x 0) →
      ∀ {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)},
      IsWnGradientFlow A b L (fun _ ↦ ηtilde) (fun _ ↦ 1) r u →
      0 < r 0 → isPosVec (u 0) → ‖u 0‖ = 1 →
      ∀ {rinf : ℝ}, Filter.Tendsto r Filter.atTop (nhds rinf) → rinf ≠ 0 →
      (L = 2 →
        Filter.Tendsto (fun t ↦
            ((LinearMap.id : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) - projA A)
              (vecLog (x t)))
          Filter.atTop (nhds
            (((LinearMap.id : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) - projA A)
              (vecLog (x 0)))) ∧
        Filter.Tendsto (fun t ↦
            ((LinearMap.id : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) - projA A)
              (vecLog (polarParam (r t) (u t))))
          Filter.atTop (nhds
            (((LinearMap.id : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) - projA A)
              (vecLog (rescalingFactor ηtilde (r 0) rinf • polarParam (r 0) (u 0)))))) ∧
      (L ≠ 2 →
        Filter.Tendsto (fun t ↦
            ((LinearMap.id : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) - projA A)
              (hadamardPowReal (x t) ((2 : ℝ) - (L : ℝ))))
          Filter.atTop (nhds
            (((LinearMap.id : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) - projA A)
              (hadamardPowReal (x 0) ((2 : ℝ) - (L : ℝ))))) ∧
        Filter.Tendsto (fun t ↦
            ((LinearMap.id : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) - projA A)
              (hadamardPowReal (polarParam (r t) (u t)) ((2 : ℝ) - (L : ℝ))))
          Filter.atTop (nhds
            (((LinearMap.id : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) - projA A)
              (hadamardPowReal
                (rescalingFactor ηtilde (r 0) rinf • hadamardPowNat (polarParam (r 0) (u 0)) L)
                ((2 : ℝ) - (L : ℝ))))))) := by
  intro hclaim
  let A : Matrix (Fin 1) (Fin 2) ℝ := ![![1, -1]]
  let b : EuclideanSpace ℝ (Fin 1) := 0
  let v : EuclideanSpace ℝ (Fin 2) := onesVec 2
  have hv_ker : A.toEuclideanLin v = 0 := by
    ext i; fin_cases i; rw [toEuclideanLin_apply_coord, Fin.sum_univ_two]; simp [A, v]
  have hpow_ker : ∀ c : ℝ, A.toEuclideanLin (hadamardPowNat (c • v) 3) = 0 := fun c ↦ by
    ext i; fin_cases i; rw [toEuclideanLin_apply_coord, Fin.sum_univ_two]; simp [A, v]
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  let u₀ : EuclideanSpace ℝ (Fin 2) := (1 / Real.sqrt 2) • v
  let x₀ : EuclideanSpace ℝ (Fin 2) := (2 / Real.sqrt 2) • v
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ x₀
  let r : ℝ → ℝ := fun _ ↦ 2
  let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ u₀
  have hu0_norm : ‖u 0‖ = 1 := by
    have hsq : ‖u 0‖ ^ 2 = 1 := by
      rw [norm_sq_vec2]; simp [u, u₀, v, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    nlinarith [norm_nonneg (u 0)]
  have hpol0 : ∀ t, polarParam (r t) (u t) = x₀ := fun t ↦ by
    ext i
    have hnorm_u : ‖u t‖ = 1 := hu0_norm
    rw [polarParam_apply, hnorm_u]
    simp only [r, u, u₀, x₀, PiLp.smul_apply, smul_eq_mul]
    ring
  have hx_flow : IsUnnormGradientFlow A b 3 x := by
    rw [isUnnormGradientFlow_def]; intro t _
    have hgrad : gradFactorizedLoss A b 3 (x t) = 0 := by
      ext i; simp [x, x₀, gradFactorizedLoss_apply, b, hpow_ker]
    rw [hgrad, neg_zero]; exact hasDerivAt_const t x₀
  have hwn_flow : IsWnGradientFlow A b 3 (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) r u := by
    rw [isWnGradientFlow_def]; intro t _
    have hgradF : gradFactorizedLoss A b 3 (polarParam (r t) (u t)) = 0 := by
      rw [hpol0 t]; ext i; simp [x₀, gradFactorizedLoss_apply, b, hpow_ker]
    exact ⟨by rw [gradWnLossR_def, hgradF, inner_zero_right, mul_zero, mul_zero];
              exact hasDerivAt_const t 2,
           by rw [gradWnLossU_def, hgradF, map_zero, sub_self, smul_zero, smul_zero];
              exact hasDerivAt_const t u₀⟩
  have hx0_pos : isPosVec (x 0) := isPosVec_iff.mpr fun i ↦ by simp [x, x₀, v]
  have hu0_pos : isPosVec (u 0) := isPosVec_iff.mpr fun i ↦ by simp [u, u₀, v]
  have hlim := ((hclaim (A := A) (b := b) (L := 3) (by omega) zero_lt_one hx_flow hx0_pos hwn_flow
    zero_lt_two hu0_pos hu0_norm (rinf := 2) tendsto_const_nhds two_ne_zero).2 (by omega)).2
  have heq : ((LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) - projA A)
      (hadamardPowReal x₀ ((2 : ℝ) - ((3 : ℕ) : ℝ))) =
    ((LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) - projA A)
      (hadamardPowReal (rescalingFactor 1 2 2 • hadamardPowNat x₀ 3)
        ((2 : ℝ) - ((3 : ℕ) : ℝ))) := by
    have hconst : (fun t ↦
        ((LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) - projA A)
          (hadamardPowReal (polarParam (r t) (u t)) ((2 : ℝ) - ((3 : ℕ) : ℝ)))) =
        fun _ ↦ ((LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) -
          projA A) (hadamardPowReal x₀ ((2 : ℝ) - ((3 : ℕ) : ℝ))) := by
      ext t i; simp [hpol0 t]
    rw [hconst] at hlim
    simpa [hpol0 0] using tendsto_nhds_unique tendsto_const_nhds hlim
  have hinner := congrArg (fun z ↦ ⟪z, v⟫_ℝ) heq
  simp only [LinearMap.sub_apply, LinearMap.id_apply, inner_sub_left,
    inner_projA_eq_zero_of_mulVec_eq_zero A hv_ker, sub_zero, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, hadamardPowReal_apply, hadamardPowNat_apply,
    PiLp.smul_apply, smul_eq_mul, rescalingFactor_self two_ne_zero, one_mul,
    show (2 : ℝ) - ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one] at hinner
  have hx₀i : ∀ i : Fin 2, x₀ i = Real.sqrt 2 := fun i ↦ by
    simp only [x₀, v, PiLp.smul_apply, onesVec_apply, smul_eq_mul, mul_one]
    rw [div_eq_iff hsqrt2_pos.ne', Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [hx₀i, Fin.sum_univ_two, pow_succ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hinner
  field_simp [hsqrt2_pos.ne'] at hinner
  simp [v] at hinner

end RefuteInvariantCompare

/-! ### 3. Literal Disproofs of `\label{theorem:L1_equivalence_positive}` (`main.tex:397-424`) -/

section RefuteL1EquivalencePositive

private lemma l1_equivalence_witness_of_b (bval : ℝ) (hb : 2 ≤ bval) :
    let A : Matrix (Fin 1) (Fin 2) ℝ := ![![1, 1]]
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![bval]
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
      (nonnegSolSet A b).Nonempty ∧
      IsUnnormGradientFlow A b 4 x ∧
      isPosVec (x 0) ∧
      (let q₀ := hadamardPowNat (x 0) 4
       let w := initWeight q₀ 4
       betaOne q₀ 4 = 100 ∧
       betaMin q₀ 4 = 36 ∧
       minWeightedL1Norm A b w = bval / 64 ∧
       ∀ z ∈ nonnegSolSet A b, minWeightedL1Norm A b w ≤ weightedL1Norm w z) := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := ![![1, 1]]
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![bval]
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![8, 6]
  let zstar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![bval / 2, bval / 2]
  have hzstar_coord : ∀ i : Fin 2, zstar i = bval / 2 := fun i ↦ by
    fin_cases i <;> rfl
  have hzstar_pos : isPosVec zstar := isPosVec_iff.mpr fun i ↦ by
    rw [hzstar_coord i]; linarith
  have hA00 : A 0 0 = 1 := rfl
  have hA01 : A 0 1 = 1 := rfl
  have hb0 : b 0 = bval := rfl
  have hzstar_mem : zstar ∈ nonnegSolSet A b := by
    rw [mem_nonnegSolSet_iff]
    refine ⟨hzstar_pos.isNonnegVec, ?_⟩
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rw [toEuclideanLin_apply_coord, Fin.sum_univ_two]
    rw [hA00, hA01, hzstar_coord 0, hzstar_coord 1, hb0]; ring
  have hS : (nonnegSolSet A b).Nonempty := ⟨zstar, hzstar_mem⟩
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {z | isPosVec z}
  let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ -gradFactorizedLoss A b 4 z
  have hv : ContDiffOn ℝ 1 v U :=
    (contDiff_iff_contDiffAt.mpr fun z ↦ (contDiffAt_gradFactorizedLoss A b 4 z).neg).contDiffOn
  have hx₀U : x₀ ∈ U := isPosVec_iff.mpr fun i ↦ by fin_cases i <;> norm_num [x₀]
  let D₀ : ℝ := specificBregmanDiv 4 zstar (hadamardPowNat x₀ 4)
  let M_bd : ℝ := 4 * max D₀ 0 + 4 * (bval / 2) ^ ((1 : ℝ) / 2)
  have hM_pos : 0 < M_bd := by
    have h1 : 0 < (bval / 2) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith) _
    linarith [le_max_right D₀ 0]
  let c_x : ℝ := Real.sqrt (2 / M_bd)
  let B_x : ℝ := Real.sqrt (M_bd / 2)
  have hc_pos : 0 < c_x := Real.sqrt_pos.mpr (div_pos two_pos hM_pos)
  let K : Set (EuclideanSpace ℝ (Fin 2)) := {z | ∀ i : Fin 2, c_x ≤ z i ∧ z i ≤ B_x}
  have hKU : K ⊆ U := fun z hz ↦ isPosVec_iff.mpr fun i ↦ lt_of_lt_of_le hc_pos (hz i).1
  have htrap : ∀ (T : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)), 0 < T → γ 0 = x₀ →
      (∀ t ∈ Ico 0 T, γ t ∈ U ∧ HasDerivWithinAt γ (v (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ K := by
    intro T γ _ hγ0 hγ t ht
    have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    let D : ℝ → ℝ := fun s ↦ specificBregmanDiv 4 zstar (hadamardPowNat (γ s) 4)
    have hγ_cont : ContinuousOn γ (Icc 0 t) := fun s hs ↦
      (hγ s (hsub hs)).2.continuousWithinAt.mono Icc_subset_Ici_self
    have hD_anti : AntitoneOn D (Icc 0 t) := by
      refine antitoneOn_Icc_of_hasDerivAt_nonpos_Ioo
        (f' := fun s ↦ -2 * (4 : ℝ) * 1 * factorizedLoss A b 4 (γ s))
        (continuousOn_specificBregmanDiv_four hzstar_pos hγ_cont fun s hs ↦ (hγ s (hsub hs)).1)
        (fun s hs ↦ ?_) (fun s _ ↦ by linarith [factorizedLoss_nonneg A b 4 (γ s)])
      have hsIco : s ∈ Ico 0 T := hsub (Ioo_subset_Icc_self hs)
      have hd : HasDerivAt γ (-((1 : ℝ) • gradFactorizedLoss A b 4 (γ s))) s := by
        simpa [v, one_smul] using (hγ s hsIco).2.hasDerivAt (Ici_mem_nhds hs.1)
      exact hasDerivAt_specificBregmanDiv_of_hasDerivAt_grad A b (by omega) hd
        (hγ s hsIco).1 hzstar_mem
    have hDt_le : D t ≤ D₀ := by
      simpa [D, hγ0, D₀] using hD_anti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    intro i
    exact (bregmanTerm_four_coord_bounds (by rw [hzstar_coord i]; linarith)
      (by rw [hzstar_coord i]) (isPosVec_iff.mp (hγ t ht).1 i)
      ((bregmanTerm_four_le_of_div hzstar_pos (hγ t ht).1 i).trans hDt_le)).2
  obtain ⟨x, hx0_eq, hx_sol, _⟩ :=
    ODE.existsUnique_globalForward_of_compactTrapping isOpen_isPosVec hv hx₀U
      (isCompact_posBox c_x B_x) hKU htrap
  have hflow : IsUnnormGradientFlow A b 4 x := by
    rw [isUnnormGradientFlow_def]; exact fun t ht ↦ (hx_sol t ht).2.2
  have hx0_pos : isPosVec (x 0) := by rw [hx0_eq]; exact hx₀U
  let q₀ := hadamardPowNat (x 0) 4
  let w := initWeight q₀ 4
  have hq₀_eq : q₀ = WithLp.toLp 2 ![4096, 1296] := by
    ext i; fin_cases i <;> simp [q₀, hx0_eq, x₀, hadamardPowNat_apply] <;> norm_num
  have hw_eq : w = WithLp.toLp 2 ![1 / 64, 1 / 36] := by
    have h0 := rpow_half_sub_one_eq_inv (by norm_num : (0 : ℝ) < 64)
      (by norm_num : (4096 : ℝ) = 64 ^ 2)
    have h1 := rpow_half_sub_one_eq_inv (by norm_num : (0 : ℝ) < 36)
      (by norm_num : (1296 : ℝ) = 36 ^ 2)
    ext i; fin_cases i <;> simp [w, initWeight_def, hadamardPowReal_apply, hq₀_eq, h0, h1]
  have hw_pos : isPosVec w := isPosVec_iff.mpr fun i ↦ by fin_cases i <;> norm_num [hw_eq]
  have hβ₁_eq : betaOne q₀ 4 = 100 := by
    rw [betaOne_def, weightedL1Norm_def, Fin.sum_univ_two]
    change |w 0 * q₀ 0| + |w 1 * q₀ 1| = 100; simp [hw_eq, hq₀_eq]; norm_num
  have hβmin_eq : betaMin q₀ 4 = 36 := by
    rw [betaMin_def]
    change Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 2 ↦ w i * q₀ i) = 36
    refine le_antisymm
      ((Finset.inf'_le _ (Finset.mem_univ 1)).trans (by simp [hw_eq, hq₀_eq]; norm_num))
      (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ by
        fin_cases i <;> simp [hw_eq, hq₀_eq] <;> norm_num)
  obtain ⟨zmin, hzmin_mem, hzmin_eq, hzmin_le⟩ := exists_isMinOn_weightedL1Norm hS hw_pos
  have hQ_eq : minWeightedL1Norm A b w = bval / 64 := by
    have hle1 : minWeightedL1Norm A b w ≤ bval / 64 := by
      let ztest : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![bval, 0]
      have hztest0 : ztest 0 = bval := rfl
      have hztest1 : ztest 1 = 0 := rfl
      have hztest_mem : ztest ∈ nonnegSolSet A b := by
        rw [mem_nonnegSolSet_iff]
        refine ⟨isNonnegVec_iff.mpr (Fin.forall_fin_two.mpr
          ⟨by rw [hztest0]; linarith, by rw [hztest1]⟩), ?_⟩
        ext i
        have hi : i = 0 := Subsingleton.elim _ _
        subst hi
        rw [toEuclideanLin_apply_coord, Fin.sum_univ_two]
        rw [hA00, hA01, hztest0, hztest1, hb0]; ring
      calc minWeightedL1Norm A b w ≤ weightedL1Norm w ztest := hzmin_le ztest hztest_mem
        _ = bval / 64 := by
            rw [weightedL1Norm_def, Fin.sum_univ_two]
            change |w 0 * ztest 0| + |w 1 * ztest 1| = bval / 64
            have hw0 : w 0 = 1 / 64 := by simp [hw_eq]
            rw [hw0, hztest0, hztest1, mul_zero, abs_zero, add_zero,
              abs_of_nonneg (by linarith)]
            ring
    have hle2 : bval / 64 ≤ minWeightedL1Norm A b w := by
      rw [← hzmin_eq, weightedL1Norm_def, Fin.sum_univ_two]
      obtain ⟨hz_nn, hz_eq⟩ := mem_nonnegSolSet_iff.mp hzmin_mem
      have hz0 := isNonnegVec_iff.mp hz_nn 0; have hz1 := isNonnegVec_iff.mp hz_nn 1
      have hsum : zmin 0 + zmin 1 = bval := by
        have h := congrArg (fun u ↦ u 0) hz_eq
        rw [toEuclideanLin_apply_coord, Fin.sum_univ_two] at h; simpa [A, b] using h
      have hw0 : w 0 = 1 / 64 := by simp [hw_eq]
      have hw1 : w 1 = 1 / 36 := by simp [hw_eq]
      rw [hw0, hw1, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; linarith
    exact le_antisymm hle1 hle2
  exact ⟨x, hS, hflow, hx0_pos, hβ₁_eq, hβmin_eq, hQ_eq, hzmin_le⟩

/-- Constructive refutation of the literal printed statement of
`\label{theorem:L1_equivalence_positive}` (`main.tex:397-424`, threshold at `main.tex:405`)
with the Chou–Maly–Rauhut `1 - 2 / L` error functional `l1ErrorBound`, where $Q > c_L \beta_1^{2/L}$
has the wrong homogeneity degree in $\beta_1$. -/
theorem l1_equivalence_positive_literal_false :
    ¬ (∀ {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (b : EuclideanSpace ℝ (Fin M))
      {L : ℕ}, 2 ≤ L → (nonnegSolSet A b).Nonempty →
      ∀ {x : ℝ → EuclideanSpace ℝ (Fin N)}, IsUnnormGradientFlow A b L x → isPosVec (x 0) →
      (let q₀ := hadamardPowNat (x 0) L
       thresholdConst L * betaOne q₀ L ^ ((2 : ℝ) / (L : ℝ)) <
         minWeightedL1Norm A b (initWeight q₀ L)) →
      ∃ xprod_inf ∈ nonnegSolSet A b,
        Tendsto (fun t ↦ hadamardPowNat (x t) L) atTop (nhds xprod_inf) ∧
        ∀ [NeZero N],
          let q₀ := hadamardPowNat (x 0) L
          let w := initWeight q₀ L
          let Q := minWeightedL1Norm A b w
          let β₁ := betaOne q₀ L
          let βmin := betaMin q₀ L
          weightedL1Norm w xprod_inf - Q ≤ l1ErrorBound L Q β₁ βmin * Q) := by
  intro hclaim
  obtain ⟨x, hS, hflow, hx0_pos, hβ₁_eq, hβmin_eq, hQ_eq, hmin_le⟩ :=
    l1_equivalence_witness_of_b 6400 (by norm_num)
  let A : Matrix (Fin 1) (Fin 2) ℝ := ![![1, 1]]
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![6400]
  let q₀ := hadamardPowNat (x 0) 4
  let w := initWeight q₀ 4
  have hQ_eq' : minWeightedL1Norm A b w = 100 := by rw [hQ_eq]; norm_num
  have hthresh : thresholdConst 4 * betaOne q₀ 4 ^ ((2 : ℝ) / (4 : ℝ)) <
      minWeightedL1Norm A b (initWeight q₀ 4) := by
    have hc4 : thresholdConst 4 = 4 := by simp [thresholdConst_def]; norm_num
    have h100 : (100 : ℝ) ^ ((2 : ℝ) / (4 : ℝ)) = 10 := by
      rw [show (100 : ℝ) = (10 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (10 : ℝ) 2,
        ← Real.rpow_mul (by norm_num), show ((2 : ℕ) : ℝ) * ((2 : ℝ) / 4) = 1 by norm_num,
        Real.rpow_one]
    change thresholdConst 4 * betaOne q₀ 4 ^ ((2 : ℝ) / (4 : ℝ)) < minWeightedL1Norm A b w
    rw [hc4, hβ₁_eq, h100, hQ_eq']; norm_num
  obtain ⟨xprod_inf, hxprod_mem, _, hbound⟩ := hclaim A b (by omega) hS hflow hx0_pos hthresh
  have hbound' := hbound; dsimp only at hbound'
  change weightedL1Norm w xprod_inf - minWeightedL1Norm A b w ≤
    l1ErrorBound 4 (minWeightedL1Norm A b w) (betaOne q₀ 4) (betaMin q₀ 4) *
      minWeightedL1Norm A b w at hbound'
  have hnonneg : 0 ≤ weightedL1Norm w xprod_inf - minWeightedL1Norm A b w :=
    sub_nonneg.mpr (hmin_le xprod_inf hxprod_mem)
  have herr : l1ErrorBound 4 100 100 36 = -4 / 5 := by
    have h100 : (100 : ℝ) ^ (1 - (2 : ℝ) / (4 : ℕ)) = 10 := by
      rw [show (100 : ℝ) = (10 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (10 : ℝ) 2,
        ← Real.rpow_mul (by norm_num)]; norm_num
    have h36 : (36 : ℝ) ^ (1 - (2 : ℝ) / (4 : ℕ)) = 6 := by
      rw [show (36 : ℝ) = (6 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (6 : ℝ) 2,
        ← Real.rpow_mul (by norm_num)]; norm_num
    simp only [l1ErrorBound_def, show (4 : ℕ) ≠ 2 by omega, ↓reduceIte]; rw [h100, h36]; norm_num
  rw [hQ_eq', hβ₁_eq, hβmin_eq, herr] at hbound'; linarith

/-- Constructive refutation of the exact literal `arXiv:2305.05448v4` printed statement of
`\label{theorem:L1_equivalence_positive}` (`main.tex:397-424`), combining the homogeneity typo
$Q > c_L \beta_1^{2/L}$ (`main.tex:405`) and the `v4` exponent $1 - L / 2$ in `\eqref{eq:eps}`
(`main.tex:421`). On `b = [2880]` (`Q = 45`), both `l1ErrorBound 4 45 100 36 < 0` and the literal
`v4` bound `-16 < 0` are strictly negative. -/
theorem l1_equivalence_positive_v4_literal_false :
    ¬ (∀ {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (b : EuclideanSpace ℝ (Fin M))
      {L : ℕ}, 2 ≤ L → (nonnegSolSet A b).Nonempty →
      ∀ {x : ℝ → EuclideanSpace ℝ (Fin N)}, IsUnnormGradientFlow A b L x → isPosVec (x 0) →
      (let q₀ := hadamardPowNat (x 0) L
       thresholdConst L * betaOne q₀ L ^ ((2 : ℝ) / (L : ℝ)) <
         minWeightedL1Norm A b (initWeight q₀ L)) →
      ∃ xprod_inf ∈ nonnegSolSet A b,
        Tendsto (fun t ↦ hadamardPowNat (x t) L) atTop (nhds xprod_inf) ∧
        ∀ [NeZero N],
          let q₀ := hadamardPowNat (x 0) L
          let w := initWeight q₀ L
          let Q := minWeightedL1Norm A b w
          let β₁ := betaOne q₀ L
          let βmin := betaMin q₀ L
          let epsV4 :=
            if L = 2 then Real.log (β₁ / βmin) / Real.log (Q / β₁)
            else
              let γ : ℝ := 1 - (L : ℝ) / 2
              (L : ℝ) * (β₁ ^ γ - βmin ^ γ) / (2 * Q ^ γ - (L : ℝ) * β₁ ^ γ)
          weightedL1Norm w xprod_inf - Q ≤ epsV4 * Q) := by
  intro hclaim
  obtain ⟨x, hS, hflow, hx0_pos, hβ₁_eq, hβmin_eq, hQ_eq, hmin_le⟩ :=
    l1_equivalence_witness_of_b 2880 (by norm_num)
  let A : Matrix (Fin 1) (Fin 2) ℝ := ![![1, 1]]
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2880]
  let q₀ := hadamardPowNat (x 0) 4
  let w := initWeight q₀ 4
  have hQ_eq' : minWeightedL1Norm A b w = 45 := by rw [hQ_eq]; norm_num
  have hthresh : thresholdConst 4 * betaOne q₀ 4 ^ ((2 : ℝ) / (4 : ℝ)) <
      minWeightedL1Norm A b (initWeight q₀ 4) := by
    have hc4 : thresholdConst 4 = 4 := by simp [thresholdConst_def]; norm_num
    have h100 : (100 : ℝ) ^ ((2 : ℝ) / (4 : ℝ)) = 10 := by
      rw [show (100 : ℝ) = (10 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (10 : ℝ) 2,
        ← Real.rpow_mul (by norm_num), show ((2 : ℕ) : ℝ) * ((2 : ℝ) / 4) = 1 by norm_num,
        Real.rpow_one]
    change thresholdConst 4 * betaOne q₀ 4 ^ ((2 : ℝ) / (4 : ℝ)) < minWeightedL1Norm A b w
    rw [hc4, hβ₁_eq, h100, hQ_eq']; norm_num
  obtain ⟨xprod_inf, hxprod_mem, _, hbound⟩ := hclaim A b (by omega) hS hflow hx0_pos hthresh
  have hbound' := hbound; dsimp only at hbound'
  have hnonneg : 0 ≤ weightedL1Norm w xprod_inf - minWeightedL1Norm A b w :=
    sub_nonneg.mpr (hmin_le xprod_inf hxprod_mem)
  have herr_v4 :
      (if (4 : ℕ) = 2 then Real.log (100 / 36) / Real.log (45 / 100)
       else
         let γ : ℝ := 1 - ((4 : ℕ) : ℝ) / 2
         ((4 : ℕ) : ℝ) * (100 ^ γ - 36 ^ γ) /
           (2 * 45 ^ γ - ((4 : ℕ) : ℝ) * 100 ^ γ)) = -16 := by
    have hγ : (1 : ℝ) - ((4 : ℕ) : ℝ) / 2 = -1 := by norm_num
    simp only [show (4 : ℕ) ≠ 2 by omega, ↓reduceIte, hγ, Real.rpow_neg_one]
    norm_num
  change weightedL1Norm w xprod_inf - minWeightedL1Norm A b w ≤
    (if (4 : ℕ) = 2 then Real.log (betaOne q₀ 4 / betaMin q₀ 4) /
        Real.log (minWeightedL1Norm A b w / betaOne q₀ 4)
      else
        let γ : ℝ := 1 - ((4 : ℕ) : ℝ) / 2
        ((4 : ℕ) : ℝ) * (betaOne q₀ 4 ^ γ - betaMin q₀ 4 ^ γ) /
          (2 * minWeightedL1Norm A b w ^ γ - ((4 : ℕ) : ℝ) * betaOne q₀ 4 ^ γ)) *
      minWeightedL1Norm A b w at hbound'
  rw [hQ_eq', hβ₁_eq, hβmin_eq, herr_v4] at hbound'
  linarith

end RefuteL1EquivalencePositive

/-! ### 4. Literal Disproof of `\label{theorem:optimality_dynamic_rate}`
(`main.tex:521-527`) -/

section RefuteOptimalityDynamicRate

/-- Constructive refutation of the literal printed statement of
`\label{theorem:optimality_dynamic_rate}` (`main.tex:521-527`) under the Chou–Maly–Rauhut error
functional `l1ErrorBound` (`1 - 2 / L`), where Part 2 omits the threshold condition
$c_L \beta_1 < Q$. Under `v4`'s $1 - L / 2$ exponent (`main.tex:421`), $r_0 \le
\|\mathbf{A}^\dagger \mathbf{b}\|_2^{1/L}$ forces $Q > \beta_1$ so the literal `v4` error
expression stays strictly positive rather than turning negative. -/
theorem optimality_dynamic_rate_literal_false :
    ¬ (∀ {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (b : EuclideanSpace ℝ (Fin M))
      {L : ℕ}, 2 ≤ L →
      ∀ {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)},
      IsWnGradientFlow A b L (fun t ↦ r t ^ 2) (fun _ ↦ 1) r u →
      ‖u 0‖ = 1 → 0 < r 0 → isPosVec (u 0) →
      r 0 ≤ ‖LinearMap.moorePenroseInverse A.toEuclideanLin b‖ ^ ((1 : ℝ) / (L : ℝ)) →
      (∃ v, isPosVec v ∧ A.toEuclideanLin v = 0) →
      b ≠ 0 → (nonnegSolSet A b).Nonempty →
      ∃ xprod_inf ∈ nonnegSolSet A b,
        Tendsto (fun t ↦ hadamardPowNat (polarParam (r t) (u t)) L) atTop (nhds xprod_inf) ∧
        ∀ [NeZero N],
          let q₀ := hadamardPowNat (polarParam (r 0) (u 0)) L
          let w := initWeight q₀ L
          let Q := minWeightedL1Norm A b w
          let β₁ := betaOne q₀ L
          let βmin := betaMin q₀ L
          weightedL1Norm w xprod_inf - Q ≤ l1ErrorBound L Q β₁ βmin * Q) := by
  intro hclaim
  let A : Matrix (Fin 1) (Fin 4) ℝ := ![![1, -1, 1, 1]]
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
  let u₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![4 / 5, 1 / 5, 2 / 5, 2 / 5]
  let zstar : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![2, 2, 1, 1]
  let vker : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 3, 1, 1]
  have hzstar_pos : isPosVec zstar := isPosVec_iff.mpr fun i ↦ by fin_cases i <;> norm_num [zstar]
  have hzstar_mem : zstar ∈ nonnegSolSet A b := by
    rw [mem_nonnegSolSet_iff]
    refine ⟨hzstar_pos.isNonnegVec, ?_⟩
    ext i; fin_cases i; rw [toEuclideanLin_apply_coord, Fin.sum_univ_four]; norm_num [A, b, zstar]
  have hS : (nonnegSolSet A b).Nonempty := ⟨zstar, hzstar_mem⟩
  have hvker_ex : ∃ v, isPosVec v ∧ A.toEuclideanLin v = 0 := by
    refine ⟨vker, isPosVec_iff.mpr fun i ↦ by fin_cases i <;> norm_num [vker], ?_⟩
    ext i; fin_cases i; rw [toEuclideanLin_apply_coord, Fin.sum_univ_four]; norm_num [A, vker]
  have hb_ne : b ≠ 0 := fun h0 ↦ by have h1 := congrArg (fun u ↦ u 0) h0; simp [b] at h1
  have hu₀_norm : ‖u₀‖ = 1 := by
    have hsq : ‖u₀‖ ^ 2 = 1 := by rw [norm_sq_vec4]; simp [u₀]; norm_num
    nlinarith [norm_nonneg u₀]
  have hu₀_pos : isPosVec u₀ := isPosVec_iff.mpr fun i ↦ by fin_cases i <;> norm_num [u₀]
  let U : Set (ℝ × EuclideanSpace ℝ (Fin 4)) := {q | 0 < q.1 ∧ isPosVec q.2 ∧ 1 / 2 < ‖q.2‖}
  have hU : IsOpen U := by
    have h2 : IsOpen {q : ℝ × EuclideanSpace ℝ (Fin 4) | isPosVec q.2} :=
      isOpen_isPosVec.preimage continuous_snd
    exact (isOpen_Ioi.preimage continuous_fst).inter
      (h2.inter (isOpen_lt continuous_const continuous_snd.norm))
  let v_ode : ℝ × EuclideanSpace ℝ (Fin 4) → ℝ × EuclideanSpace ℝ (Fin 4) :=
    fun q ↦ (-q.1 ^ 2 * gradWnLossR A b 4 q.1 q.2, -(1 : ℝ) • gradWnLossU A b 4 q.1 q.2)
  have hv_ode : ContDiffOn ℝ 1 v_ode U := fun p hp ↦ by
    have hp2 : p.2 ≠ 0 := fun hz ↦ by have h := hp.2.2; rw [hz, norm_zero] at h; norm_num at h
    exact (contDiffAt_wnVectorField A b 4 (contDiff_id.pow 2) hp2).contDiffWithinAt
  have hx₀U : ((1 : ℝ), u₀) ∈ U := ⟨zero_lt_one, hu₀_pos, by rw [hu₀_norm]; norm_num⟩
  let D₀ : ℝ := specificBregmanDiv 4 zstar (hadamardPowNat (polarParam 1 u₀) 4)
  let M_bd : ℝ := 4 * max D₀ 0 + 4 * (2 : ℝ) ^ ((1 : ℝ) / 2)
  have hM_pos : 0 < M_bd := by
    have h1 : 0 < (2 : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos zero_lt_two _
    linarith [le_max_right D₀ 0]
  let c_x : ℝ := Real.sqrt (2 / M_bd)
  let B_x : ℝ := Real.sqrt (M_bd / 2)
  have hc_x_pos : 0 < c_x := Real.sqrt_pos.mpr (div_pos two_pos hM_pos)
  have hB_x_pos : 0 < B_x := Real.sqrt_pos.mpr (div_pos hM_pos two_pos)
  let c_u : ℝ := c_x / (2 * B_x)
  let K : Set (ℝ × EuclideanSpace ℝ (Fin 4)) :=
    Icc c_x (2 * B_x) ×ˢ (Metric.sphere 0 1 ∩ {w | ∀ i : Fin 4, c_u ≤ w i ∧ w i ≤ 1})
  have hK : IsCompact K := isCompact_Icc.prod
    ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).inter_right
      (isCompact_posBox c_u 1).isClosed)
  have hKU : K ⊆ U := by
    rintro ⟨r_val, w_val⟩ ⟨hr_mem, hw_sph, hw_box⟩
    have hw_norm : ‖w_val‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw_sph
    refine ⟨lt_of_lt_of_le hc_x_pos hr_mem.1,
      isPosVec_iff.mpr fun i ↦ lt_of_lt_of_le (div_pos hc_x_pos (mul_pos two_pos hB_x_pos))
        (hw_box i).1, by rw [hw_norm]; norm_num⟩
  have htrap : ∀ (T : ℝ) (γ : ℝ → ℝ × EuclideanSpace ℝ (Fin 4)), 0 < T → γ 0 = (1, u₀) →
      (∀ t ∈ Ico 0 T, γ t ∈ U ∧ HasDerivWithinAt γ (v_ode (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ K := by
    intro T γ _ hγ0 hγ t ht
    let r : ℝ → ℝ := fun s ↦ (γ s).1
    let u : ℝ → EuclideanSpace ℝ (Fin 4) := fun s ↦ (γ s).2
    have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hsol_Icc : ∀ s ∈ Icc 0 t, u s ≠ 0 ∧ HasDerivWithinAt (fun τ ↦ (r τ, u τ))
        (-(r s ^ 2) * gradWnLossR A b 4 (r s) (u s), -(1 : ℝ) • gradWnLossU A b 4 (r s) (u s))
        (Ici 0) s := fun s hs ↦ by
      have hsIco := hsub hs
      have hu_ne : u s ≠ 0 := fun hz ↦ by
        have h := (hγ s hsIco).1.2.2; dsimp only [u] at hz; rw [hz, norm_zero] at h; norm_num at h
      exact ⟨hu_ne, (hγ s hsIco).2⟩
    have hu_norm_Icc : ∀ s ∈ Icc 0 t, ‖u s‖ = 1 := fun s hs ↦
      norm_u_eq_one_of_Icc A b 4 (fun x ↦ x ^ 2) hs.1 (by simp [u, hγ0, hu₀_norm])
        fun τ hτ ↦ hsol_Icc τ ⟨hτ.1, hτ.2.trans hs.2⟩
    let x : ℝ → EuclideanSpace ℝ (Fin 4) := fun s ↦ polarParam (r s) (u s)
    have hx_eq_Icc : ∀ s ∈ Icc 0 t, x s = r s • u s := fun s hs ↦ by
      simp [x, polarParam_def, hu_norm_Icc s hs]
    obtain ⟨hr_cont, hu_cont⟩ := prod_continuousOn_of_sol fun s hs ↦ (hsol_Icc s hs).2
    have hx_cont : ContinuousOn x (Icc 0 t) :=
      (hr_cont.smul hu_cont).congr fun s hs ↦ hx_eq_Icc s hs
    have hx_pos_Icc : ∀ s ∈ Icc 0 t, isPosVec (x s) := fun s hs ↦ isPosVec_iff.mpr fun i ↦ by
      rw [hx_eq_Icc s hs]; simp only [PiLp.smul_apply, smul_eq_mul]
      exact mul_pos (hγ s (hsub hs)).1.1 (isPosVec_iff.mp (hγ s (hsub hs)).1.2.1 i)
    let D : ℝ → ℝ := fun s ↦ specificBregmanDiv 4 zstar (hadamardPowNat (x s) 4)
    have hD_anti : AntitoneOn D (Icc 0 t) := by
      refine antitoneOn_Icc_of_hasDerivAt_nonpos_Ioo
        (f' := fun s ↦ -2 * (4 : ℝ) * ‖x s‖ ^ 2 * factorizedLoss A b 4 (x s))
        (continuousOn_specificBregmanDiv_four hzstar_pos hx_cont hx_pos_Icc) (fun s hs ↦ ?_)
        (fun s _ ↦ by
          have := factorizedLoss_nonneg A b 4 (x s); have := sq_nonneg ‖x s‖
          linarith [show 0 ≤ 2 * (4 : ℝ) * ‖x s‖ ^ 2 * factorizedLoss A b 4 (x s) by positivity])
      have hsIcc : s ∈ Icc 0 t := Ioo_subset_Icc_self hs
      have hd := (hsol_Icc s hsIcc).2.hasDerivAt (Ici_mem_nhds hs.1)
      have hx_ev : x =ᶠ[𝓝 s] fun τ ↦ r τ • u τ := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with τ hτ
        exact hx_eq_Icc τ (Ioo_subset_Icc_self hτ)
      have hx_smul_d := (hasDerivAt_fst_of_prod hd).fun_smul (hasDerivAt_snd_of_prod hd)
      have hx_norm_sq : ‖x s‖ ^ 2 = r s ^ 2 := by
        rw [hx_eq_Icc s hsIcc, norm_smul, Real.norm_eq_abs, hu_norm_Icc s hsIcc, mul_one, sq_abs]
      have hderiv_eq : r s • (-(1 : ℝ) • gradWnLossU A b 4 (r s) (u s)) +
            (-(r s ^ 2) * gradWnLossR A b 4 (r s) (u s)) • u s =
          -(‖x s‖ ^ 2 • gradFactorizedLoss A b 4 (x s)) := by
        rw [hx_norm_sq]; ext i; dsimp only [x]
        simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
          gradWnLossR_def, gradWnLossU_def, projU_apply, hu_norm_Icc s hsIcc, div_one,
          one_mul, one_pow, PiLp.sub_apply]
        ring
      exact hasDerivAt_specificBregmanDiv_of_hasDerivAt_grad A b (by omega)
        ((hx_smul_d.congr_of_eventuallyEq hx_ev).congr_deriv hderiv_eq)
        (hx_pos_Icc s hsIcc) hzstar_mem
    have hDt_le : D t ≤ D₀ := by
      simpa [D, x, r, u, hγ0, D₀] using hD_anti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    have ht_Icc : t ∈ Icc 0 t := ⟨ht.1, le_rfl⟩
    have hx_coord_bd : ∀ i : Fin 4, c_x ≤ x t i ∧ x t i ≤ B_x := fun i ↦
      (bregmanTerm_four_coord_bounds (by fin_cases i <;> norm_num [zstar])
        (by fin_cases i <;> norm_num [zstar]) (isPosVec_iff.mp (hx_pos_Icc t ht_Icc) i)
        ((bregmanTerm_four_le_of_div hzstar_pos (hx_pos_Icc t ht_Icc) i).trans hDt_le)).2
    have hrt_pos : 0 < r t := (hγ t ht).1.1
    have hut_norm : ‖u t‖ = 1 := hu_norm_Icc t ht_Icc
    have hxt_norm : ‖x t‖ = r t := by
      rw [hx_eq_Icc t ht_Icc, norm_smul, Real.norm_eq_abs, abs_of_pos hrt_pos, hut_norm, mul_one]
    have hrt_lb : c_x ≤ r t := by
      rw [← hxt_norm]
      have h0 : |x t 0| ≤ ‖x t‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x t) 0
      rw [abs_of_pos (isPosVec_iff.mp (hx_pos_Icc t ht_Icc) 0)] at h0
      exact (hx_coord_bd 0).1.trans h0
    have hrt_ub : r t ≤ 2 * B_x := by
      rw [← hxt_norm]
      have hcoord_sq : ∀ i : Fin 4, x t i ^ 2 ≤ B_x ^ 2 := fun i ↦
        sq_le_sq.mpr (by
          rw [abs_of_pos (isPosVec_iff.mp (hx_pos_Icc t ht_Icc) i), abs_of_pos hB_x_pos]
          exact (hx_coord_bd i).2)
      have hsq : ‖x t‖ ^ 2 ≤ (2 * B_x) ^ 2 := by
        rw [norm_sq_vec4]; linarith [hcoord_sq 0, hcoord_sq 1, hcoord_sq 2, hcoord_sq 3]
      nlinarith [norm_nonneg (x t), hB_x_pos]
    refine ⟨⟨hrt_lb, hrt_ub⟩, by simpa [u, Metric.mem_sphere, dist_zero_right] using hut_norm,
      fun i ↦ ⟨?_, ?_⟩⟩
    · have hxi : x t i = r t * u t i := by rw [hx_eq_Icc t ht_Icc]; simp
      have hdiv : c_x / (2 * B_x) ≤ x t i / r t :=
        div_le_div₀ (isPosVec_iff.mp (hx_pos_Icc t ht_Icc) i).le (hx_coord_bd i).1 hrt_pos hrt_ub
      rwa [hxi, mul_div_cancel_left₀ _ hrt_pos.ne'] at hdiv
    · have hle_norm : |u t i| ≤ ‖u t‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u t) i
      exact (le_abs_self (u t i)).trans (hle_norm.trans hut_norm.le)
  obtain ⟨γ, hγ0, hγ_sol, _⟩ :=
    ODE.existsUnique_globalForward_of_compactTrapping hU hv_ode hx₀U hK hKU htrap
  let r : ℝ → ℝ := fun t ↦ (γ t).1
  let u : ℝ → EuclideanSpace ℝ (Fin 4) := fun t ↦ (γ t).2
  have hflow : IsWnGradientFlow A b 4 (fun t ↦ r t ^ 2) (fun _ ↦ 1) r u := by
    rw [isWnGradientFlow_def]
    exact fun t ht ↦ ⟨hasDerivAt_fst_of_prod (hγ_sol t ht).2.2,
      hasDerivAt_snd_of_prod (hγ_sol t ht).2.2⟩
  have hr0_eq : r 0 = 1 := congrArg Prod.fst hγ0
  have hu0_eq : u 0 = u₀ := congrArg Prod.snd hγ0
  have hr0_pos : 0 < r 0 := by rw [hr0_eq]; exact zero_lt_one
  have hu0_pos : isPosVec (u 0) := by rw [hu0_eq]; exact hu₀_pos
  have hu0_norm : ‖u 0‖ = 1 := by rw [hu0_eq]; exact hu₀_norm
  have hr0_le : r 0 ≤ ‖LinearMap.moorePenroseInverse A.toEuclideanLin b‖ ^ ((1 : ℝ) / (4 : ℕ)) := by
    let zmp : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1 / 2, -1 / 2, 1 / 2, 1 / 2]
    have hmp_eq : LinearMap.moorePenroseInverse A.toEuclideanLin b = zmp :=
      moorePenrose_eq_of_transpose A (w := WithLp.toLp 2 ![1 / 2])
        (by ext i; fin_cases i <;> rw [toEuclideanLin_transpose_apply_coord, Fin.sum_univ_one] <;>
              norm_num [zmp, A])
        (by ext i; fin_cases i; rw [toEuclideanLin_apply_coord, Fin.sum_univ_four]
            norm_num [A, b, zmp])
    have hmp_norm : ‖LinearMap.moorePenroseInverse A.toEuclideanLin b‖ = 1 := by
      rw [hmp_eq]; have hsq : ‖zmp‖ ^ 2 = 1 := by rw [norm_sq_vec4]; simp [zmp]; norm_num
      nlinarith [norm_nonneg zmp]
    rw [hr0_eq, hmp_norm, Real.one_rpow]
  obtain ⟨xprod_inf, hxprod_mem, _, hbound⟩ :=
    hclaim A b (by omega) hflow hu0_norm hr0_pos hu0_pos hr0_le hvker_ex hb_ne hS
  have hbound' := hbound; dsimp only at hbound'
  let q₀ := hadamardPowNat (polarParam (r 0) (u 0)) 4
  let w := initWeight q₀ 4
  have hq₀_eq : q₀ = WithLp.toLp 2 ![256 / 625, 1 / 625, 16 / 625, 16 / 625] := by
    have hpol0 : polarParam (r 0) (u 0) = u₀ := by
      ext i; rw [polarParam_apply, hr0_eq, hu0_eq, hu₀_norm]; simp
    ext i; fin_cases i <;> simp [q₀, hpol0, u₀, hadamardPowNat_apply] <;> norm_num
  have hw_eq : w = WithLp.toLp 2 ![25 / 16, 25, 25 / 4, 25 / 4] := by
    have h0 := rpow_half_sub_one_eq_inv (by norm_num : (0 : ℝ) < 16 / 25)
      (by norm_num : (256 / 625 : ℝ) = (16 / 25) ^ 2)
    have h1 := rpow_half_sub_one_eq_inv (by norm_num : (0 : ℝ) < 1 / 25)
      (by norm_num : (1 / 625 : ℝ) = (1 / 25) ^ 2)
    have h2 := rpow_half_sub_one_eq_inv (by norm_num : (0 : ℝ) < 4 / 25)
      (by norm_num : (16 / 625 : ℝ) = (4 / 25) ^ 2)
    ext i; fin_cases i
    · simp only [w, initWeight_def, hadamardPowReal_apply, hq₀_eq, Nat.cast_ofNat]
      change (256 / 625 : ℝ) ^ ((2 : ℝ) / 4 - 1) = 25 / 16; rw [h0]; norm_num
    · simp only [w, initWeight_def, hadamardPowReal_apply, hq₀_eq, Nat.cast_ofNat]
      change (1 / 625 : ℝ) ^ ((2 : ℝ) / 4 - 1) = 25; rw [h1]; norm_num
    · simp only [w, initWeight_def, hadamardPowReal_apply, hq₀_eq, Nat.cast_ofNat]
      change (16 / 625 : ℝ) ^ ((2 : ℝ) / 4 - 1) = 25 / 4; rw [h2]; norm_num
    · simp only [w, initWeight_def, hadamardPowReal_apply, hq₀_eq, Nat.cast_ofNat]
      change (16 / 625 : ℝ) ^ ((2 : ℝ) / 4 - 1) = 25 / 4; rw [h2]; norm_num
  have hw_pos : isPosVec w := isPosVec_iff.mpr fun i ↦ by fin_cases i <;> norm_num [hw_eq]
  have hβ₁_eq : betaOne q₀ 4 = 1 := by
    rw [betaOne_def, weightedL1Norm_def, Fin.sum_univ_four]
    change |w 0 * q₀ 0| + |w 1 * q₀ 1| + |w 2 * q₀ 2| + |w 3 * q₀ 3| = 1
    simp [hw_eq, hq₀_eq]; norm_num
  have hβmin_eq : betaMin q₀ 4 = 1 / 25 := by
    rw [betaMin_def]
    change Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 4 ↦ w i * q₀ i) = 1 / 25
    refine le_antisymm
      ((Finset.inf'_le _ (Finset.mem_univ 1)).trans (by simp [hw_eq, hq₀_eq]; norm_num))
      (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ by
        fin_cases i <;> simp [hw_eq, hq₀_eq] <;> norm_num)
  have hQ_eq : minWeightedL1Norm A b w = 25 / 8 := by
    obtain ⟨zmin, hzmin_mem, hzmin_eq, hzmin_le⟩ := exists_isMinOn_weightedL1Norm hS hw_pos
    have hle1 : minWeightedL1Norm A b w ≤ 25 / 8 := by
      let ztest : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![2, 0, 0, 0]
      have hztest_mem : ztest ∈ nonnegSolSet A b := by
        rw [mem_nonnegSolSet_iff]
        refine ⟨isNonnegVec_iff.mpr fun i ↦ by fin_cases i <;> norm_num [ztest], ?_⟩
        ext i; fin_cases i; rw [toEuclideanLin_apply_coord, Fin.sum_univ_four]
        norm_num [A, b, ztest]
      calc minWeightedL1Norm A b w ≤ weightedL1Norm w ztest := hzmin_le ztest hztest_mem
        _ = 25 / 8 := by rw [weightedL1Norm_def, Fin.sum_univ_four]; simp [hw_eq, ztest]; norm_num
    have hle2 : 25 / 8 ≤ minWeightedL1Norm A b w := by
      rw [← hzmin_eq, weightedL1Norm_def, Fin.sum_univ_four]
      obtain ⟨hz_nn, hz_eq⟩ := mem_nonnegSolSet_iff.mp hzmin_mem
      have hz0 := isNonnegVec_iff.mp hz_nn 0; have hz1 := isNonnegVec_iff.mp hz_nn 1
      have hz2 := isNonnegVec_iff.mp hz_nn 2; have hz3 := isNonnegVec_iff.mp hz_nn 3
      have hsum : zmin 0 + -zmin 1 + zmin 2 + zmin 3 = 2 := by
        have h := congrArg (fun u ↦ u 0) hz_eq
        rw [toEuclideanLin_apply_coord, Fin.sum_univ_four] at h; simpa [A, b] using h
      have hw0 : w 0 = 25 / 16 := by simp [hw_eq]
      have hw1 : w 1 = 25 := by simp [hw_eq]
      have hw2 : w 2 = 25 / 4 := by simp [hw_eq]
      have hw3 : w 3 = 25 / 4 := by simp [hw_eq]
      rw [hw0, hw1, hw2, hw3, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
        abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; linarith
    exact le_antisymm hle1 hle2
  have hnonneg : 0 ≤ weightedL1Norm w xprod_inf - minWeightedL1Norm A b w := by
    obtain ⟨_, _, _, hzmin_le⟩ := exists_isMinOn_weightedL1Norm hS hw_pos
    linarith [hzmin_le xprod_inf hxprod_mem]
  have herr_neg : l1ErrorBound 4 (25 / 8) 1 (1 / 25) < 0 := by
    simp only [l1ErrorBound_def, show (4 : ℕ) ≠ 2 by omega, ↓reduceIte, Real.one_rpow]
    have h125 : (1 / 25 : ℝ) ^ (1 - (2 : ℝ) / (4 : ℕ)) = 1 / 5 := by
      rw [show (1 / 25 : ℝ) = (1 / 5 : ℝ) ^ (2 : ℕ) by norm_num,
        ← Real.rpow_natCast (1 / 5 : ℝ) 2, ← Real.rpow_mul (by norm_num)]; norm_num
    have hsq : (2 * (25 / 8 : ℝ) ^ (1 - (2 : ℝ) / (4 : ℕ))) ^ 2 < 4 ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast ((25 / 8 : ℝ) ^ (1 - (2 : ℝ) / (4 : ℕ))) 2,
        ← Real.rpow_mul (by norm_num),
        show (1 - (2 : ℝ) / (4 : ℕ)) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]; norm_num
    have hpos : 0 ≤ 2 * (25 / 8 : ℝ) ^ (1 - (2 : ℝ) / (4 : ℕ)) := by positivity
    exact div_neg_of_pos_of_neg (by rw [h125]; norm_num) (by nlinarith)
  have hQ_pos : 0 < minWeightedL1Norm A b w := by rw [hQ_eq]; norm_num
  change weightedL1Norm w xprod_inf - minWeightedL1Norm A b w ≤
    l1ErrorBound 4 (minWeightedL1Norm A b w) (betaOne q₀ 4) (betaMin q₀ 4) *
      minWeightedL1Norm A b w at hbound'
  rw [hQ_eq, hβ₁_eq, hβmin_eq] at hbound'
  nlinarith [show l1ErrorBound 4 (25 / 8) 1 (1 / 25) * (25 / 8) < 0 by nlinarith]

end RefuteOptimalityDynamicRate

/-! ### 6. Literal Disproof of `\label{lemma:convergence_dynamic_rate}`
(`main.tex:939-941, 1631`) -/

section RefuteConvergenceDynamicRate

/-- Constructive refutation of `\label{lemma:convergence_dynamic_rate}` (`main.tex:939-941`,
proof `main.tex:1631`) even under the proof's standing initial non-negativity
$\mathbf{u}(0) \ge \mathbf{0}$, without strict positivity $\mathbf{u}(0) > \mathbf{0}$. -/
theorem convergence_dynamic_rate_nonneg_literal_false :
    ¬ (∀ {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (b : EuclideanSpace ℝ (Fin M))
      {L : ℕ}, 2 ≤ L → ∀ {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)},
      IsWnGradientFlow A b L (fun t ↦ r t ^ 2) (fun _ ↦ 1) r u →
      ‖u 0‖ = 1 → 0 < r 0 → isNonnegVec (u 0) →
      b ≠ 0 → (nonnegSolSet A b).Nonempty →
      Tendsto (fun t ↦ factorizedLoss A b L (polarParam (r t) (u t))) atTop (nhds 0)) := by
  intro hclaim
  let A : Matrix (Fin 1) (Fin 2) ℝ := ![![1, 0]]
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let r : ℝ → ℝ := fun _ ↦ 1
  let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ u₀
  have hu₀_norm : ‖u₀‖ = 1 := by
    have hsq : ‖u₀‖ ^ 2 = 1 := by rw [norm_sq_vec2]; simp [u₀]
    nlinarith [norm_nonneg u₀]
  have hpol : ∀ t : ℝ, polarParam (r t) (u t) = u₀ := fun t ↦ by
    ext i; simp [polarParam_apply, r, u, hu₀_norm]
  have hgradF : ∀ t : ℝ, gradFactorizedLoss A b 2 (polarParam (r t) (u t)) = 0 := fun t ↦ by
    rw [hpol t]
    have hAT0 : Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat u₀ 2) - b) 1 = 0 := by
      rw [toEuclideanLin_transpose_apply_coord, Fin.sum_univ_one]; simp [A]
    ext i; fin_cases i
    · simp [gradFactorizedLoss_apply, u₀]
    · exact show gradFactorizedLoss A b 2 u₀ 1 = (0 : EuclideanSpace ℝ (Fin 2)) 1 by
        rw [gradFactorizedLoss_apply, hAT0]; simp
  have hflow : IsWnGradientFlow A b 2 (fun t ↦ r t ^ 2) (fun _ ↦ 1) r u := by
    rw [isWnGradientFlow_def]; intro t _
    exact ⟨by rw [gradWnLossR_def, hgradF t, inner_zero_right, mul_zero, mul_zero];
              exact hasDerivAt_const t 1,
           by rw [gradWnLossU_def, hgradF t, map_zero, sub_self, smul_zero, smul_zero];
              exact hasDerivAt_const t u₀⟩
  have hu0_nn : isNonnegVec (u 0) :=
    isNonnegVec_iff.mpr fun i ↦ by fin_cases i <;> norm_num [u, u₀]
  have hb_ne : b ≠ 0 := fun h0 ↦ by have h1 := congrArg (fun v ↦ v 0) h0; simp [b] at h1
  have hS : (nonnegSolSet A b).Nonempty := by
    refine ⟨WithLp.toLp 2 ![1, 0], mem_nonnegSolSet_iff.mpr
      ⟨isNonnegVec_iff.mpr fun i ↦ by fin_cases i <;> norm_num, ?_⟩⟩
    ext i; fin_cases i; rw [toEuclideanLin_apply_coord, Fin.sum_univ_two]; simp [A, b]
  have hlim := hclaim A b le_rfl hflow hu₀_norm zero_lt_one hu0_nn hb_ne hS
  have hconst : ∀ t : ℝ, factorizedLoss A b 2 (polarParam (r t) (u t)) = 1 / 4 := fun t ↦ by
    rw [hpol t, factorizedLoss_def]
    have hres : ‖A.toEuclideanLin (hadamardPowNat u₀ 2) - b‖ ^ 2 = 1 := by
      rw [norm_sq_vec1, PiLp.sub_apply, toEuclideanLin_apply_coord, Fin.sum_univ_two]
      simp [A, b, u₀]
    rw [hres]; norm_num
  have hquarter : (1 / 4 : ℝ) = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun t ↦ (hconst t).symm) hlim
  norm_num at hquarter

/-- Constructive refutation of the literal printed statement of
`\label{lemma:convergence_dynamic_rate}` (`main.tex:939-941`), which omits
$\mathbf{u}(0) > \mathbf{0}$ entirely. -/
theorem convergence_dynamic_rate_literal_false :
    ¬ (∀ {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (b : EuclideanSpace ℝ (Fin M))
      {L : ℕ}, 2 ≤ L → ∀ {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)},
      IsWnGradientFlow A b L (fun t ↦ r t ^ 2) (fun _ ↦ 1) r u →
      ‖u 0‖ = 1 → 0 < r 0 →
      b ≠ 0 → (nonnegSolSet A b).Nonempty →
      Tendsto (fun t ↦ factorizedLoss A b L (polarParam (r t) (u t))) atTop (nhds 0)) :=
  fun hclaim ↦ convergence_dynamic_rate_nonneg_literal_false
    fun A b _ hL _ _ hflow hu0 hr0 _ hb hS ↦ hclaim A b hL hflow hu0 hr0 hb hS

end RefuteConvergenceDynamicRate

/-! ### 7. Literal Disproof of `\label{lemma:Bounded above implies bounded below}`
(`main.tex:778-780, 1474`) -/

section RefuteBoundedBelow

/-- Constructive refutation of the literal printed statement of
`\label{lemma:Bounded above implies bounded below}` (`main.tex:778-780, 1474`) at $L = 1$.
Although the statement inherits $L \in \mathbb{N}$ ($1 \le L$) from
`\label{lemma:invariant_compare_1}` and the proof (`main.tex:1474`) asserts that the same
divergence argument works whenever $L \ne 2$, at $L = 1$ the exponent $2/L - 1 = 1$ is positive
and fails to diverge as $x_0(t) \to 0$. -/
theorem bounded_above_implies_bounded_below_literal_false :
    ¬ (∀ {M N : ℕ} [NeZero M] [NeZero N] {A : Matrix (Fin M) (Fin N) ℝ}
      {b : EuclideanSpace ℝ (Fin M)} {L : ℕ}, 1 ≤ L →
      ∀ {ηtilde : ℝ}, 0 < ηtilde →
      ∀ {x : ℝ → EuclideanSpace ℝ (Fin N)}, IsUnnormGradientFlow A b L x →
      (∀ t ≥ (0 : ℝ), isPosVec (x t)) →
      ∀ {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)},
      IsWnGradientFlow A b L (fun _ ↦ ηtilde) (fun _ ↦ 1) r u →
      (∀ t ≥ (0 : ℝ), 0 < r t) → (∀ t ≥ (0 : ℝ), isPosVec (u t)) → ‖u 0‖ = 1 →
      ∀ {rinf : ℝ}, Filter.Tendsto r Filter.atTop (nhds rinf) → rinf ≠ 0 →
      (∃ v, isPosVec v ∧ A.toEuclideanLin v = 0) →
      (∃ B > 0, ∀ t ≥ (0 : ℝ), (∀ i, x t i ≤ B) ∧ (∀ i, polarParam (r t) (u t) i ≤ B)) →
      ∃ c > 0, ∀ t ≥ (0 : ℝ), ∀ i, c ≤ x t i ∧ c ≤ polarParam (r t) (u t) i) := by
  intro hclaim
  let A : Matrix (Fin 1) (Fin 2) ℝ := ![![1, -1]]
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    WithLp.toLp 2 ![(1 / 2 : ℝ) * Real.exp (-2 * t), 1 - (1 / 2 : ℝ) * Real.exp (-2 * t)]
  let r : ℝ → ℝ := fun _ ↦ 5
  let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 / 5 : ℝ), (4 / 5 : ℝ)]
  let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ u₀
  have hA00 : A 0 0 = 1 := rfl
  have hA01 : A 0 1 = -1 := rfl
  have hb0 : b 0 = -1 := rfl
  have hx0 : ∀ t : ℝ, x t 0 = (1 / 2 : ℝ) * Real.exp (-2 * t) := fun _ ↦ rfl
  have hx1 : ∀ t : ℝ, x t 1 = 1 - (1 / 2 : ℝ) * Real.exp (-2 * t) := fun _ ↦ rfl
  have hu₀0 : u₀ 0 = 3 / 5 := rfl
  have hu₀1 : u₀ 1 = 4 / 5 := rfl
  have hx_flow : IsUnnormGradientFlow A b 1 x := by
    rw [isUnnormGradientFlow_def]
    intro t _
    have hres0 : (A.toEuclideanLin (hadamardPowNat (x t) 1) - b) 0 = Real.exp (-2 * t) := by
      rw [PiLp.sub_apply, hadamardPowNat_one, toEuclideanLin_apply_coord, Fin.sum_univ_two,
        hA00, hA01, hx0, hx1, hb0]
      ring
    have hgrad0 : (-gradFactorizedLoss A b 1 (x t)) 0 = -Real.exp (-2 * t) := by
      rw [PiLp.neg_apply, gradFactorizedLoss_apply, toEuclideanLin_transpose_apply_coord,
        Fin.sum_univ_one, hres0, hA00, Nat.sub_self, pow_zero, one_mul, mul_one]
    have hgrad1 : (-gradFactorizedLoss A b 1 (x t)) 1 = Real.exp (-2 * t) := by
      rw [PiLp.neg_apply, gradFactorizedLoss_apply, toEuclideanLin_transpose_apply_coord,
        Fin.sum_univ_one, hres0, hA01, Nat.sub_self, pow_zero, mul_one]
      ring
    have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-2 : ℝ)
    have hexp :
        HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-2 * s)) (-Real.exp (-2 * t)) t := by
      convert hlin.exp.const_mul (1 / 2 : ℝ) using 1
      ring
    have hcoord1 :
        HasDerivAt (fun s : ℝ ↦ 1 - (1 / 2 : ℝ) * Real.exp (-2 * s)) (Real.exp (-2 * t)) t := by
      convert hexp.const_sub (1 : ℝ) using 1
      ring
    refine hasDerivAt_euclidean fun i ↦ ?_
    fin_cases i
    · change HasDerivAt (fun s ↦ x s 0) ((-gradFactorizedLoss A b 1 (x t)) 0) t
      rw [show (fun s ↦ x s 0) = fun s : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-2 * s) from funext hx0,
        hgrad0]
      exact hexp
    · change HasDerivAt (fun s ↦ x s 1) ((-gradFactorizedLoss A b 1 (x t)) 1) t
      rw [show (fun s ↦ x s 1) = fun s : ℝ ↦ 1 - (1 / 2 : ℝ) * Real.exp (-2 * s) from funext hx1,
        hgrad1]
      exact hcoord1
  have hx_pos : ∀ t ≥ (0 : ℝ), isPosVec (x t) := by
    intro t ht
    rw [isPosVec_iff]
    have hexp_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    intro i
    fin_cases i
    · change 0 < x t 0; rw [hx0]; positivity
    · change 0 < x t 1; rw [hx1]; linarith
  have hu₀_norm : ‖u₀‖ = 1 := by
    have hsq : ‖u₀‖ ^ 2 = 1 := by
      rw [norm_sq_vec2, hu₀0, hu₀1]
      norm_num
    nlinarith [norm_nonneg u₀]
  have hu0_norm : ‖u 0‖ = 1 := hu₀_norm
  have hpol0 : ∀ t : ℝ, polarParam (r t) (u t) 0 = 3 := fun _ ↦ by
    rw [polarParam_apply]
    change (5 / ‖u₀‖) * u₀ 0 = 3
    rw [hu₀_norm, hu₀0]; norm_num
  have hpol1 : ∀ t : ℝ, polarParam (r t) (u t) 1 = 4 := fun _ ↦ by
    rw [polarParam_apply]
    change (5 / ‖u₀‖) * u₀ 1 = 4
    rw [hu₀_norm, hu₀1]; norm_num
  have hwn_flow : IsWnGradientFlow A b 1 (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) r u := by
    rw [isWnGradientFlow_def]
    intro t _
    have hres_wn : A.toEuclideanLin (hadamardPowNat (polarParam (r t) (u t)) 1) - b = 0 := by
      ext i
      fin_cases i
      change (A.toEuclideanLin (hadamardPowNat (polarParam (r t) (u t)) 1) - b) 0 =
        (0 : EuclideanSpace ℝ (Fin 1)) 0
      rw [PiLp.sub_apply, PiLp.zero_apply, hadamardPowNat_one, toEuclideanLin_apply_coord,
        Fin.sum_univ_two, hA00, hA01, hpol0 t, hpol1 t, hb0]
      norm_num
    have hgradF : gradFactorizedLoss A b 1 (polarParam (r t) (u t)) = 0 := by
      ext i
      rw [gradFactorizedLoss_apply, hres_wn, map_zero, PiLp.zero_apply, zero_mul]
    exact ⟨by rw [gradWnLossR_def, hgradF, inner_zero_right, mul_zero, mul_zero]
              exact hasDerivAt_const t (5 : ℝ),
           by rw [gradWnLossU_def, hgradF, map_zero, sub_self, smul_zero, smul_zero]
              exact hasDerivAt_const t u₀⟩
  have hr_pos : ∀ t ≥ (0 : ℝ), 0 < r t := fun _ _ ↦ by norm_num
  have hu_pos : ∀ t ≥ (0 : ℝ), isPosVec (u t) := fun _ _ ↦ isPosVec_iff.mpr fun i ↦ by
    fin_cases i
    · change 0 < u₀ 0; rw [hu₀0]; norm_num
    · change 0 < u₀ 1; rw [hu₀1]; norm_num
  have hv_ex : ∃ v, isPosVec v ∧ A.toEuclideanLin v = 0 := by
    refine ⟨onesVec 2, isPosVec_iff.mpr fun _ ↦ by simp only [onesVec_apply]; exact zero_lt_one,
      ?_⟩
    ext i
    fin_cases i
    change A.toEuclideanLin (onesVec 2) 0 = (0 : EuclideanSpace ℝ (Fin 1)) 0
    rw [toEuclideanLin_apply_coord, Fin.sum_univ_two, PiLp.zero_apply, hA00, hA01,
      onesVec_apply, onesVec_apply]
    norm_num
  have hB_ex : ∃ B > (0 : ℝ),
      ∀ t ≥ (0 : ℝ), (∀ i, x t i ≤ B) ∧ (∀ i, polarParam (r t) (u t) i ≤ B) := by
    refine ⟨4, by norm_num, fun t ht ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
    · fin_cases i
      · have hexp_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        change x t 0 ≤ 4; rw [hx0]; linarith
      · have hexp_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
        change x t 1 ≤ 4; rw [hx1]; linarith
    · fin_cases i
      · change polarParam (r t) (u t) 0 ≤ 4; rw [hpol0 t]; norm_num
      · change polarParam (r t) (u t) 1 ≤ 4; rw [hpol1 t]
  obtain ⟨c, hc_pos, hc_lb⟩ :=
    hclaim (A := A) (b := b) (L := 1) le_rfl (ηtilde := 1) zero_lt_one hx_flow hx_pos
      hwn_flow hr_pos hu_pos hu0_norm (rinf := 5) tendsto_const_nhds (by norm_num) hv_ex hB_ex
  have hlim0 : Filter.Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-2 * t))
      Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun t : ℝ ↦ -2 * t) Filter.atTop Filter.atBot :=
      tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0)
    have h := Filter.Tendsto.const_mul (1 / 2 : ℝ) (Real.tendsto_exp_atBot.comp hmul)
    rwa [mul_zero] at h
  have hc_le : c ≤ 0 := by
    refine ge_of_tendsto hlim0 ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hct := (hc_lb t ht 0).1
    rwa [hx0] at hct
  linarith

end RefuteBoundedBelow

end Papers.arxiv_2305_05448
