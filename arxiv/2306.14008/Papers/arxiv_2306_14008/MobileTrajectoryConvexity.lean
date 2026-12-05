module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhan Thanh Nguyen, Van-Dinh Nguyen, Hieu
   Van Nguyen, Qingqing Wu, Antti Tolli, Symeon Chatzinotas, Markku Juntti, "Fairness
   Enhancement of UAV Systems with Hybrid Active-Passive RIS", arXiv:2306.14008 (v1),
   https://arxiv.org/abs/2306.14008. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SuccessiveConvex.Majorants
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2306_14008.ApproximationLemma
public import Papers.arxiv_2306_14008.MobileTrajectorySlacks
public import Papers.arxiv_2306_14008.ProblemFormulation
public import Papers.arxiv_2306_14008.SystemModel

import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mobile-UAV Trajectory Convex SCA Subproblem

Formalization of the convexified SCA trajectory optimization subproblem `\label{prob_trajectory_1}`
(`\label{cons_v0check_tra_2}`, lines 708–747
of `arXiv:2306.14008v1`):

1. **Majorized Trajectory Bounds**: reciprocal power majorant predicate `IsTrajInvPowBound` and
   repaired sign-branched first-order tangent lower bound `mobileTrajChannelMajorant`.
2. **Convex Trajectory SCA Subproblem**: feasible set `IsMobileTrajApproxFeasible` anchored at
   `(v₀, sl₀)`, soundness `mobileTrajApprox_sound` guaranteeing slack feasibility, active RIS
   power compliance, and average-rate achievement, anchor tightness `mobileTrajApprox_tight`, and
   global joint convexity `convex_mobileTrajApproxFeasible` in `(v, sl)`.

## Main declarations

- `Papers.arxiv_2306_14008.IsTrajInvPowBound`,
  `Papers.arxiv_2306_14008.mobileTrajChannelMajorant`,
  `Papers.arxiv_2306_14008.mobileTrajChannelMajorantLiteral`,
  `Papers.arxiv_2306_14008.mobileTrajChannelMajorantLiteral_counterexample`,
  `Papers.arxiv_2306_14008.IsMobileTrajApproxFeasible`,
  `Papers.arxiv_2306_14008.mobileTrajApprox_sound`,
  `Papers.arxiv_2306_14008.mobileTrajApprox_tight`,
  `Papers.arxiv_2306_14008.convex_mobileTrajApproxFeasible`.

## Source correspondence

Corresponds to Section IV-C of
`main.tex` (`arXiv:2306.14008v1`).

## Formalization Notes

1. **Leading minus signs in `\label{def_f_hat_2}` (lines 712–715 of `arXiv:2306.14008v1`)**:
   `\label{def_f_hat_2}` omits the leading minus signs on the quadratic and bilinear tangent
   terms (`mobileTrajChannelMajorantLiteral_counterexample`); `mobileTrajChannelMajorant` includes
   the negative signs required for concavity.
-/

@[expose] public section

open scoped ComplexConjugate InnerProductSpace Matrix
open Filter Set

namespace Papers.arxiv_2306_14008

section TrajectoryConvexity

private lemma realToComplex1_fQua (x : ℝ) : fQua (realToComplex1 x) 0 = -(x ^ 2) := by
  rw [fQua_apply, sub_zero, EuclideanSpace.norm_sq_eq]
  simp

/-- Reciprocal power majorant bound `0 < x`, `FPow x (4 / ε) x₀ < 0`, and
`FQua v c v₀ ≤ (FPow x (4 / ε) x₀)⁻¹` used in `\label{cons_v0check_tra_2}`, and
`\label{eq_pris_approx}`. -/
noncomputable def IsTrajInvPowBound (v c v₀ : EuclideanSpace ℝ (Fin 3)) (x x₀ ε : ℝ) : Prop :=
  0 < x ∧ FPow x (4 / ε) x₀ < 0 ∧
    FQua (realToComplex3 v) (realToComplex3 c) (realToComplex3 v₀) ≤ (FPow x (4 / ε) x₀)⁻¹

theorem isTrajInvPowBound_def (v c v₀ : EuclideanSpace ℝ (Fin 3)) (x x₀ ε : ℝ) :
    IsTrajInvPowBound v c v₀ x x₀ ε =
      (0 < x ∧ FPow x (4 / ε) x₀ < 0 ∧
        FQua (realToComplex3 v) (realToComplex3 c) (realToComplex3 v₀) ≤ (FPow x (4 / ε) x₀)⁻¹) :=
  rfl

/-- Repaired first-order tangent lower bound `\label{def_f_hat_2}` for `|h_kᴴ[t] w[t]|^2`. -/
noncomputable def mobileTrajChannelMajorant
    (c₀ c₁ c₂ v0Hat v0Hat₀ v1Hat v1Hat₀ v0Bar v0Bar₀ v1Bar v1Bar₀ : ℝ) : ℝ :=
  -(c₀ * FQua (realToComplex1 v0Hat) 0 (realToComplex1 v0Hat₀)) -
    c₁ * FQua (realToComplex1 v1Hat) 0 (realToComplex1 v1Hat₀) -
    |c₂| * (if 0 ≤ c₂ then FBilNeg v0Bar v1Bar v0Bar₀ v1Bar₀
      else FBilPos v0Bar v1Bar v0Bar₀ v1Bar₀)

theorem mobileTrajChannelMajorant_def
    (c₀ c₁ c₂ v0Hat v0Hat₀ v1Hat v1Hat₀ v0Bar v0Bar₀ v1Bar v1Bar₀ : ℝ) :
    mobileTrajChannelMajorant c₀ c₁ c₂ v0Hat v0Hat₀ v1Hat v1Hat₀ v0Bar v0Bar₀ v1Bar v1Bar₀ =
      -(c₀ * FQua (realToComplex1 v0Hat) 0 (realToComplex1 v0Hat₀)) -
        c₁ * FQua (realToComplex1 v1Hat) 0 (realToComplex1 v1Hat₀) -
        |c₂| * (if 0 ≤ c₂ then FBilNeg v0Bar v1Bar v0Bar₀ v1Bar₀
          else FBilPos v0Bar v1Bar v0Bar₀ v1Bar₀) := rfl

/-- Convexified SCA trajectory subproblem feasibility predicate
anchored at `(v₀, sl₀)`, with repaired `c_{3,n}[t]` (line 724) and repaired tangent signs
in `\label{def_f_hat_2}` (lines 712–715). -/
def IsMobileTrajApproxFeasible (net : MobileNetwork) (b : Fin net.T → Fin net.K → ℝ)
    (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt)) (α : Fin net.T → Fin net.N → ℂ)
    (v₀ : Fin net.T → EuclideanSpace ℝ (Fin 3)) (sl₀ : MobileTrajSlacks net.K net.T)
    (v : Fin net.T → EuclideanSpace ℝ (Fin 3)) (sl : MobileTrajSlacks net.K net.T) (τ : ℝ) : Prop :=
  (∀ hT : 0 < net.T, v ⟨0, hT⟩ = v ⟨net.T - 1, Nat.sub_lt hT Nat.one_pos⟩) ∧
    (∀ t : Fin (net.T - 1), ‖v ⟨t.1 + 1, Nat.add_lt_of_lt_sub t.isLt⟩ -
      v ⟨t.1, Nat.lt_of_lt_pred t.isLt⟩‖ ^ 2 ≤ net.dMax ^ 2) ∧
    (∀ t k, 0 < sl.v0Hat t k) ∧ (∀ t, 0 < sl.v1Hat t) ∧ (∀ t k, 0 ≤ sl.aHat t k) ∧
    (∀ t k, ‖v t - net.ueLoc k‖ + FPow (sl.v0Hat t k) (-2 / net.eps0) (sl₀.v0Hat t k) ≤ 0) ∧
    (∀ t, ‖v t - net.risLoc‖ + FPow (sl.v1Hat t) (-2 / net.eps1) (sl₀.v1Hat t) ≤ 0) ∧
    (∀ t k, if 0 ≤ mobileTrajC2 net t k (w t) (α t) then sl.v0Bar t k = sl.v0Hat t k
      else IsTrajInvPowBound (v t) (net.ueLoc k) (v₀ t) (sl.v0Bar t k) (sl₀.v0Bar t k) net.eps0) ∧
    (∀ t k, if 0 ≤ mobileTrajC2 net t k (w t) (α t) then sl.v1Bar t = sl.v1Hat t
      else IsTrajInvPowBound (v t) net.risLoc (v₀ t) (sl.v1Bar t) (sl₀.v1Bar t) net.eps1) ∧
    (∀ t k, sl.aHat t k ≤ mobileTrajChannelMajorant (mobileTrajC0 net t k (w t))
      (mobileTrajC1 net t k (w t) (α t)) (mobileTrajC2 net t k (w t) (α t))
      (sl.v0Hat t k) (sl₀.v0Hat t k) (sl.v1Hat t) (sl₀.v1Hat t)
      (sl.v0Bar t k) (sl₀.v0Bar t k) (sl.v1Bar t) (sl₀.v1Bar t)) ∧
    (∀ k, τ ≤ (net.T : ℝ)⁻¹ * ∑ t : Fin net.T,
      b t k * Real.log (1 + mobileTrajRho net (α t) k * sl.aHat t k)) ∧
    (∀ t, IsTrajInvPowBound (v t) net.risLoc (v₀ t) (sl.v1Tilde t) (sl₀.v1Tilde t) net.eps1) ∧
    (∀ t, ∑ n ∈ net.activeSet, ‖α t n‖ ^ 2 *
      (net.sigmaR2 + mobileTrajC3 net t n (w t) * sl.v1Tilde t ^ 2) ≤ net.pMaxRis)

/-- Definitional equality for `IsMobileTrajApproxFeasible`. -/
theorem isMobileTrajApproxFeasible_def (net : MobileNetwork) (b : Fin net.T → Fin net.K → ℝ)
    (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt)) (α : Fin net.T → Fin net.N → ℂ)
    (v₀ : Fin net.T → EuclideanSpace ℝ (Fin 3)) (sl₀ : MobileTrajSlacks net.K net.T)
    (v : Fin net.T → EuclideanSpace ℝ (Fin 3)) (sl : MobileTrajSlacks net.K net.T) (τ : ℝ) :
    IsMobileTrajApproxFeasible net b w α v₀ sl₀ v sl τ =
      ((∀ hT : 0 < net.T, v ⟨0, hT⟩ = v ⟨net.T - 1, Nat.sub_lt hT Nat.one_pos⟩) ∧
        (∀ t : Fin (net.T - 1), ‖v ⟨t.1 + 1, Nat.add_lt_of_lt_sub t.isLt⟩ -
          v ⟨t.1, Nat.lt_of_lt_pred t.isLt⟩‖ ^ 2 ≤ net.dMax ^ 2) ∧
        (∀ t k, 0 < sl.v0Hat t k) ∧ (∀ t, 0 < sl.v1Hat t) ∧ (∀ t k, 0 ≤ sl.aHat t k) ∧
        (∀ t k, ‖v t - net.ueLoc k‖ +
          FPow (sl.v0Hat t k) (-2 / net.eps0) (sl₀.v0Hat t k) ≤ 0) ∧
        (∀ t, ‖v t - net.risLoc‖ + FPow (sl.v1Hat t) (-2 / net.eps1) (sl₀.v1Hat t) ≤ 0) ∧
        (∀ t k, if 0 ≤ mobileTrajC2 net t k (w t) (α t) then sl.v0Bar t k = sl.v0Hat t k else
          IsTrajInvPowBound (v t) (net.ueLoc k) (v₀ t) (sl.v0Bar t k) (sl₀.v0Bar t k) net.eps0) ∧
        (∀ t k, if 0 ≤ mobileTrajC2 net t k (w t) (α t) then sl.v1Bar t = sl.v1Hat t else
          IsTrajInvPowBound (v t) net.risLoc (v₀ t) (sl.v1Bar t) (sl₀.v1Bar t) net.eps1) ∧
        (∀ t k, sl.aHat t k ≤ mobileTrajChannelMajorant (mobileTrajC0 net t k (w t))
          (mobileTrajC1 net t k (w t) (α t)) (mobileTrajC2 net t k (w t) (α t))
          (sl.v0Hat t k) (sl₀.v0Hat t k) (sl.v1Hat t) (sl₀.v1Hat t)
          (sl.v0Bar t k) (sl₀.v0Bar t k) (sl.v1Bar t) (sl₀.v1Bar t)) ∧
        (∀ k, τ ≤ (net.T : ℝ)⁻¹ * ∑ t : Fin net.T,
          b t k * Real.log (1 + mobileTrajRho net (α t) k * sl.aHat t k)) ∧
        (∀ t, IsTrajInvPowBound (v t) net.risLoc (v₀ t) (sl.v1Tilde t) (sl₀.v1Tilde t) net.eps1) ∧
        (∀ t, ∑ n ∈ net.activeSet, ‖α t n‖ ^ 2 *
          (net.sigmaR2 + mobileTrajC3 net t n (w t) * sl.v1Tilde t ^ 2) ≤ net.pMaxRis)) := rfl

/-- Unfolding characterization for `IsMobileTrajApproxFeasible`. -/
@[simp, grind =]
theorem isMobileTrajApproxFeasible_iff (net : MobileNetwork) (b : Fin net.T → Fin net.K → ℝ)
    (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt)) (α : Fin net.T → Fin net.N → ℂ)
    (v₀ : Fin net.T → EuclideanSpace ℝ (Fin 3)) (sl₀ : MobileTrajSlacks net.K net.T)
    (v : Fin net.T → EuclideanSpace ℝ (Fin 3)) (sl : MobileTrajSlacks net.K net.T) (τ : ℝ) :
    IsMobileTrajApproxFeasible net b w α v₀ sl₀ v sl τ ↔
      (∀ hT : 0 < net.T, v ⟨0, hT⟩ = v ⟨net.T - 1, Nat.sub_lt hT Nat.one_pos⟩) ∧
        (∀ t : Fin (net.T - 1), ‖v ⟨t.1 + 1, Nat.add_lt_of_lt_sub t.isLt⟩ -
          v ⟨t.1, Nat.lt_of_lt_pred t.isLt⟩‖ ^ 2 ≤ net.dMax ^ 2) ∧
        (∀ t k, 0 < sl.v0Hat t k) ∧ (∀ t, 0 < sl.v1Hat t) ∧ (∀ t k, 0 ≤ sl.aHat t k) ∧
        (∀ t k, ‖v t - net.ueLoc k‖ +
          FPow (sl.v0Hat t k) (-2 / net.eps0) (sl₀.v0Hat t k) ≤ 0) ∧
        (∀ t, ‖v t - net.risLoc‖ + FPow (sl.v1Hat t) (-2 / net.eps1) (sl₀.v1Hat t) ≤ 0) ∧
        (∀ t k, if 0 ≤ mobileTrajC2 net t k (w t) (α t) then sl.v0Bar t k = sl.v0Hat t k else
          IsTrajInvPowBound (v t) (net.ueLoc k) (v₀ t) (sl.v0Bar t k) (sl₀.v0Bar t k) net.eps0) ∧
        (∀ t k, if 0 ≤ mobileTrajC2 net t k (w t) (α t) then sl.v1Bar t = sl.v1Hat t else
          IsTrajInvPowBound (v t) net.risLoc (v₀ t) (sl.v1Bar t) (sl₀.v1Bar t) net.eps1) ∧
        (∀ t k, sl.aHat t k ≤ mobileTrajChannelMajorant (mobileTrajC0 net t k (w t))
          (mobileTrajC1 net t k (w t) (α t)) (mobileTrajC2 net t k (w t) (α t))
          (sl.v0Hat t k) (sl₀.v0Hat t k) (sl.v1Hat t) (sl₀.v1Hat t)
          (sl.v0Bar t k) (sl₀.v0Bar t k) (sl.v1Bar t) (sl₀.v1Bar t)) ∧
        (∀ k, τ ≤ (net.T : ℝ)⁻¹ * ∑ t : Fin net.T,
          b t k * Real.log (1 + mobileTrajRho net (α t) k * sl.aHat t k)) ∧
        (∀ t, IsTrajInvPowBound (v t) net.risLoc (v₀ t) (sl.v1Tilde t) (sl₀.v1Tilde t) net.eps1) ∧
        (∀ t, ∑ n ∈ net.activeSet, ‖α t n‖ ^ 2 *
          (net.sigmaR2 + mobileTrajC3 net t n (w t) * sl.v1Tilde t ^ 2) ≤ net.pMaxRis) :=
  Iff.rfl

private lemma isTrajInvPowBound_sound {v c v₀ : EuclideanSpace ℝ (Fin 3)}
    {x x₀ ε : ℝ} (hε : 0 < ε) (hε4 : ε < 4) (hx₀ : 0 < x₀)
    (hB : IsTrajInvPowBound v c v₀ x x₀ ε) :
    ‖v - c‖ ^ (-ε / 2) ≤ x := by
  rcases hB with ⟨hx, hNeg, hLe⟩
  have hc : 1 < 4 / ε := (one_lt_div hε).mpr hε4
  have hInv : (FPow x (4 / ε) x₀)⁻¹ ≤ -(x ^ (-(4 / ε))) := by
    rw [FPow_apply] at hNeg ⊢
    exact Optimization.inv_powerMajorant_le_neg_rpow hx hx₀ hc hNeg
  have hQua : -(‖v - c‖ ^ 2) ≤
      FQua (realToComplex3 v) (realToComplex3 c) (realToComplex3 v₀) := by
    have h := lemma_approx_norm_square (realToComplex3 v) (realToComplex3 c) (realToComplex3 v₀)
    rw [fQua_apply, ← realToComplex3_sub, realToComplex3_norm] at h
    exact h
  have hPowLe : x ^ (-(4 / ε)) ≤ ‖v - c‖ ^ 2 := by linarith
  have hRpow : (‖v - c‖ ^ 2) ^ (-ε / 4) ≤ (x ^ (-(4 / ε))) ^ (-ε / 4) :=
    Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hx _) hPowLe (by linarith)
  have hLhs : (‖v - c‖ ^ 2) ^ (-ε / 4) = ‖v - c‖ ^ (-ε / 2) := by
    rw [← Real.rpow_natCast ‖v - c‖ 2, ← Real.rpow_mul (norm_nonneg _)]; ring_nf
  have hRhs : (x ^ (-(4 / ε))) ^ (-ε / 4) = x := by
    rw [← Real.rpow_mul hx.le]
    have hexp : -(4 / ε) * (-ε / 4) = 1 := by field_simp [hε.ne']
    rw [hexp, Real.rpow_one]
  linarith

private lemma isTrajInvPowBound_tight (v₀ c : EuclideanSpace ℝ (Fin 3)) {ε : ℝ}
    (hε : 0 < ε) (hpos : 0 < ‖v₀ - c‖ ^ (-ε / 2)) :
    IsTrajInvPowBound v₀ c v₀ (‖v₀ - c‖ ^ (-ε / 2)) (‖v₀ - c‖ ^ (-ε / 2)) ε := by
  set x := ‖v₀ - c‖ ^ (-ε / 2)
  refine ⟨hpos, ?_⟩
  rw [FPow_self hpos (4 / ε), fPow_apply]
  refine ⟨neg_neg_of_pos (Real.rpow_pos_of_pos hpos _), ?_⟩
  rw [inv_neg, ← Real.rpow_neg hpos.le, FQua_self, fQua_apply, ← realToComplex3_sub,
    realToComplex3_norm]
  dsimp only [x]
  rw [← Real.rpow_mul (norm_nonneg _)]
  have hexp : (-ε / 2) * -(4 / ε) = ((2 : ℕ) : ℝ) := by field_simp [hε.ne']; norm_num
  rw [hexp, Real.rpow_natCast]

private lemma rpow_neg_two_div_sound {d x x₀ ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (hx : 0 < x) (hx₀ : 0 < x₀) (hle : d + FPow x (-2 / ε) x₀ ≤ 0) :
    x ≤ d ^ (-ε / 2) := by
  have hc : -2 / ε < 0 := div_neg_of_neg_of_pos (by norm_num) hε
  have hMaj : -(x ^ (-2 / ε)) ≤ FPow x (-2 / ε) x₀ :=
    lemma_approx_power hx hx₀ (Or.inr hc)
  have hdLe : d ≤ x ^ (-2 / ε) := by linarith
  have hRpow : (x ^ (-2 / ε)) ^ (-ε / 2) ≤ d ^ (-ε / 2) :=
    Real.rpow_le_rpow_of_nonpos hd hdLe (by linarith)
  have hLhs : (x ^ (-2 / ε)) ^ (-ε / 2) = x := by
    rw [← Real.rpow_mul hx.le]
    have hexp : (-2 / ε) * (-ε / 2) = 1 := by field_simp [hε.ne']
    rw [hexp, Real.rpow_one]
  linarith

private lemma mobileTrajChannelMajorant_sound
    {c₀ c₁ c₂ v0Hat v0Hat₀ v1Hat v1Hat₀ v0Bar v0Bar₀ v1Bar v1Bar₀ : ℝ}
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hv0Bar₀ : 0 < v0Bar₀) (hv1Bar₀ : 0 < v1Bar₀) :
    mobileTrajChannelMajorant c₀ c₁ c₂ v0Hat v0Hat₀ v1Hat v1Hat₀ v0Bar v0Bar₀ v1Bar v1Bar₀ ≤
      mobileTrajSlackGain c₀ c₁ c₂ v0Hat v1Hat v0Bar v1Bar := by
  rw [mobileTrajChannelMajorant_def, mobileTrajSlackGain_def]
  have h0 : -(c₀ * FQua (realToComplex1 v0Hat) 0 (realToComplex1 v0Hat₀)) ≤ c₀ * v0Hat ^ 2 := by
    rw [← mul_neg]
    have h := lemma_approx_norm_square (realToComplex1 v0Hat) 0 (realToComplex1 v0Hat₀)
    rw [realToComplex1_fQua] at h
    exact mul_le_mul_of_nonneg_left (by linarith) hc₀
  have h1 : -(c₁ * FQua (realToComplex1 v1Hat) 0 (realToComplex1 v1Hat₀)) ≤ c₁ * v1Hat ^ 2 := by
    rw [← mul_neg]
    have h := lemma_approx_norm_square (realToComplex1 v1Hat) 0 (realToComplex1 v1Hat₀)
    rw [realToComplex1_fQua] at h
    exact mul_le_mul_of_nonneg_left (by linarith) hc₁
  split_ifs
  · have hNegBil : -(FBilNeg v0Bar v1Bar v0Bar₀ v1Bar₀) ≤ v0Bar * v1Bar := by
      have h := lemma_approx_bil_neg v0Bar v1Bar v0Bar₀ v1Bar₀
      rw [fBil_apply, neg_one_mul, neg_mul] at h; linarith
    have h2 := mul_le_mul_of_nonneg_left hNegBil (abs_nonneg c₂)
    linarith
  · have hPosBil : v0Bar * v1Bar ≤ FBilPos v0Bar v1Bar v0Bar₀ v1Bar₀ := by
      simpa [fBil_apply] using lemma_approx_bil_pos v0Bar v1Bar hv0Bar₀ hv1Bar₀
    have h2 := mul_le_mul_of_nonneg_left hPosBil (abs_nonneg c₂)
    linarith

private lemma mobileTrajChannelMajorant_self (c₀ c₁ c₂ d₀ d₁ : ℝ)
    (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0) :
    mobileTrajChannelMajorant c₀ c₁ c₂ d₀ d₀ d₁ d₁ d₀ d₀ d₁ d₁ =
      mobileTrajSlackGain c₀ c₁ c₂ d₀ d₁ d₀ d₁ := by
  rw [mobileTrajChannelMajorant_def, mobileTrajSlackGain_def, FQua_self, FQua_self,
    realToComplex1_fQua, realToComplex1_fQua]
  split_ifs
  · rw [FBilNeg_self, fBil_apply]; ring
  · rw [FBilPos_self hd₀ hd₁, fBil_apply]; ring

/-- Soundness of the convexified SCA trajectory subproblem `IsMobileTrajApproxFeasible`:
every separated feasible solution `(v, sl)` is feasible for `IsMobileTrajSlackFeasible`,
satisfies the active RIS power constraint, and achieves `τ ≤ mobileAvgRate net ⟨b, v, w, α⟩ k`. -/
theorem mobileTrajApprox_sound (net : MobileNetwork) (b : Fin net.T → Fin net.K → ℝ)
    (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt))
    (α : Fin net.T → Fin net.N → ℂ)
    (v₀ : Fin net.T → EuclideanSpace ℝ (Fin 3))
    (sl₀ : MobileTrajSlacks net.K net.T)
    (v : Fin net.T → EuclideanSpace ℝ (Fin 3))
    (sl : MobileTrajSlacks net.K net.T) (τ : ℝ)
    (hZeta : 0 ≤ net.zeta0) (hEps0 : 0 < net.eps0) (hEps04 : net.eps0 < 4)
    (hEps1 : 0 < net.eps1) (hEps14 : net.eps1 < 4)
    (hU : 0 < net.sigmaU2) (hR : 0 ≤ net.sigmaR2) (hb : ∀ t k, 0 ≤ b t k)
    (hK : 0 < net.K) (hSep : IsMobileSeparated net v)
    (hv0Hat₀ : ∀ t k, 0 < sl₀.v0Hat t k) (hv1Hat₀ : ∀ t, 0 < sl₀.v1Hat t)
    (hv0Bar₀ : ∀ t k, 0 < sl₀.v0Bar t k) (hv1Bar₀ : ∀ t, 0 < sl₀.v1Bar t)
    (hv1Tilde₀ : ∀ t, 0 < sl₀.v1Tilde t)
    (hApprox : IsMobileTrajApproxFeasible net b w α v₀ sl₀ v sl τ) :
    IsMobileTrajSlackFeasible net b v w α sl τ ∧
      (∀ t, mobileSlotRisPower net ⟨b, v, w, α⟩ t ≤ net.pMaxRis) ∧
      (∀ k, τ ≤ mobileAvgRate net ⟨b, v, w, α⟩ k) := by
  rcases hApprox with ⟨hInit, hVel, hv0HatPos, hv1HatPos, haHatNonneg, hv0HatCvx, hv1HatCvx,
    hv0BarCvx, hv1BarCvx, haHatCvx, hRate, hv1TildeCvx, hRisSl⟩
  have hv0HatLe : ∀ t k, sl.v0Hat t k ≤ ‖v t - net.ueLoc k‖ ^ (-net.eps0 / 2) := fun t k ↦
    rpow_neg_two_div_sound (norm_pos_iff.mpr (sub_ne_zero.mpr (hSep.1 t k))) hEps0
      (hv0HatPos t k) (hv0Hat₀ t k) (hv0HatCvx t k)
  have hv1HatLe : ∀ t, sl.v1Hat t ≤ ‖v t - net.risLoc‖ ^ (-net.eps1 / 2) := fun t ↦
    rpow_neg_two_div_sound (norm_pos_iff.mpr (sub_ne_zero.mpr (hSep.2.1 t))) hEps1
      (hv1HatPos t) (hv1Hat₀ t) (hv1HatCvx t)
  have hv0BarPos : ∀ t k, 0 < sl.v0Bar t k := fun t k ↦ by
    have h := hv0BarCvx t k
    split_ifs at h
    · rw [h]; exact hv0HatPos t k
    · exact h.1
  have hv1BarPos : ∀ t, 0 < sl.v1Bar t := fun t ↦ by
    have h := hv1BarCvx t ⟨0, hK⟩; split_ifs at h
    · rw [h]; exact hv1HatPos t
    · exact h.1
  have hv0BarSpec : ∀ t k, if 0 ≤ mobileTrajC2 net t k (w t) (α t) then sl.v0Bar t k = sl.v0Hat t k
      else ‖v t - net.ueLoc k‖ ^ (-net.eps0 / 2) ≤ sl.v0Bar t k := fun t k ↦ by
    have h := hv0BarCvx t k; split_ifs at h ⊢
    · exact h
    · exact isTrajInvPowBound_sound hEps0 hEps04 (hv0Bar₀ t k) h
  have hv1BarSpec : ∀ t k, if 0 ≤ mobileTrajC2 net t k (w t) (α t) then sl.v1Bar t = sl.v1Hat t
      else ‖v t - net.risLoc‖ ^ (-net.eps1 / 2) ≤ sl.v1Bar t := fun t k ↦ by
    have h := hv1BarCvx t k; split_ifs at h ⊢
    · exact h
    · exact isTrajInvPowBound_sound hEps1 hEps14 (hv1Bar₀ t) h
  have haHatLe : ∀ t k, sl.aHat t k ≤ mobileTrajSlackGain (mobileTrajC0 net t k (w t))
      (mobileTrajC1 net t k (w t) (α t)) (mobileTrajC2 net t k (w t) (α t))
      (sl.v0Hat t k) (sl.v1Hat t) (sl.v0Bar t k) (sl.v1Bar t) := fun t k ↦
    (haHatCvx t k).trans (mobileTrajChannelMajorant_sound (mul_nonneg hZeta (sq_nonneg _))
      (mul_nonneg hZeta (sq_nonneg _)) (hv0Bar₀ t k) (hv1Bar₀ t))
  have hSlack : IsMobileTrajSlackFeasible net b v w α sl τ :=
    ⟨hSep, hInit, hVel, hv0HatPos, hv1HatPos, hv0BarPos, hv1BarPos, fun t ↦ (hv1TildeCvx t).1,
      haHatNonneg, hv0HatLe, hv1HatLe, hv0BarSpec, hv1BarSpec, haHatLe, hRate,
      fun t ↦ isTrajInvPowBound_sound hEps1 hEps14 (hv1Tilde₀ t) (hv1TildeCvx t), hRisSl⟩
  exact ⟨hSlack, mobileTrajSlacks_sound net b v w α sl τ hZeta hU hR hb hSlack⟩

/-- Anchor self-feasibility (tightness) of `IsMobileTrajApproxFeasible` at
`(v₀, canonicalMobileTrajSlacks net v₀ w α)`. -/
theorem mobileTrajApprox_tight (net : MobileNetwork) (b : Fin net.T → Fin net.K → ℝ)
    (v₀ : Fin net.T → EuclideanSpace ℝ (Fin 3)) (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt))
    (α : Fin net.T → Fin net.N → ℂ) (τ : ℝ) (hZeta : 0 ≤ net.zeta0) (hEps0 : 0 < net.eps0)
    (hEps1 : 0 < net.eps1) (hSep : IsMobileSeparated net v₀)
    (hInit : ∀ hT : 0 < net.T, v₀ ⟨0, hT⟩ = v₀ ⟨net.T - 1, Nat.sub_lt hT Nat.one_pos⟩)
    (hVel : ∀ t : Fin (net.T - 1), ‖v₀ ⟨t.1 + 1, Nat.add_lt_of_lt_sub t.isLt⟩ -
      v₀ ⟨t.1, Nat.lt_of_lt_pred t.isLt⟩‖ ^ 2 ≤ net.dMax ^ 2)
    (hRis : ∀ t, mobileSlotRisPower net ⟨b, v₀, w, α⟩ t ≤ net.pMaxRis)
    (hRate : ∀ k, τ ≤ mobileAvgRate net ⟨b, v₀, w, α⟩ k) :
    IsMobileTrajApproxFeasible net b w α v₀ (canonicalMobileTrajSlacks net v₀ w α) v₀
      (canonicalMobileTrajSlacks net v₀ w α) τ := by
  have hSl := mobileTrajSlacks_tight net b v₀ w α τ hZeta hSep hInit hVel hRis hRate
  rcases hSl with ⟨_, _, _, hv0HatPos, hv1HatPos, hv0BarPos, hv1BarPos, hv1TildePos,
    haHatNonneg, _, _, _, _, haHatSl, hRateSl, _, hRisSl⟩
  refine ⟨hInit, hVel, hv0HatPos, hv1HatPos, haHatNonneg, ?_, ?_, ?_, ?_, ?_, hRateSl,
    fun t ↦ isTrajInvPowBound_tight (v₀ t) net.risLoc hEps1 (hv1TildePos t), hRisSl⟩
  · intro t k
    rw [FPow_self (hv0HatPos t k), fPow_apply, canonicalMobileTrajSlacks_v0Hat]
    rw [← Real.rpow_mul (norm_nonneg _), show (-net.eps0 / 2) * (-2 / net.eps0) = 1 by
      field_simp [hEps0.ne'], Real.rpow_one, add_neg_cancel]
  · intro t
    rw [FPow_self (hv1HatPos t), fPow_apply, canonicalMobileTrajSlacks_v1Hat]
    rw [← Real.rpow_mul (norm_nonneg _), show (-net.eps1 / 2) * (-2 / net.eps1) = 1 by
      field_simp [hEps1.ne'], Real.rpow_one, add_neg_cancel]
  · intro t k; split_ifs
    · rfl
    · exact isTrajInvPowBound_tight (v₀ t) (net.ueLoc k) hEps0 (hv0BarPos t k)
  · intro t k; split_ifs
    · rfl
    · exact isTrajInvPowBound_tight (v₀ t) net.risLoc hEps1 (hv1BarPos t)
  · intro t k
    have hEq := mobileTrajChannelMajorant_self (mobileTrajC0 net t k (w t))
      (mobileTrajC1 net t k (w t) (α t)) (mobileTrajC2 net t k (w t) (α t))
      ((canonicalMobileTrajSlacks net v₀ w α).v0Hat t k)
      ((canonicalMobileTrajSlacks net v₀ w α).v1Hat t) (hv0HatPos t k).ne' (hv1HatPos t).ne'
    exact (haHatSl t k).trans_eq hEq.symm

private lemma convexOn_FQua_realToComplex1 (x₀ : ℝ) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ FQua (realToComplex1 x) 0 (realToComplex1 x₀)) := by
  have hlin : IsLinearMap ℝ realToComplex1 :=
    { map_add := fun x y ↦ by ext i; fin_cases i; simp
      map_smul := fun r x ↦ by ext i; fin_cases i; simp }
  exact (convexOn_FQua (0 : EuclideanSpace ℂ (Fin 1)) (realToComplex1 x₀)).comp_linearMap hlin.mk'

private lemma convexOn_FQua_realToComplex3 (c v₀ : EuclideanSpace ℝ (Fin 3)) :
    ConvexOn ℝ Set.univ (fun v : EuclideanSpace ℝ (Fin 3) ↦
      FQua (realToComplex3 v) (realToComplex3 c) (realToComplex3 v₀)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hlin : realToComplex3 (a • x + b • y) = a • realToComplex3 x + b • realToComplex3 y := by
    ext i; simp [smul_eq_mul]
  change FQua (realToComplex3 (a • x + b • y)) (realToComplex3 c) (realToComplex3 v₀) ≤ _
  rw [hlin]
  exact (convexOn_FQua (realToComplex3 c) (realToComplex3 v₀)).2
    (Set.mem_univ _) (Set.mem_univ _) ha hb hab

private lemma convexOn_norm_sq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_smul_of_nonneg ha x).le (norm_smul_of_nonneg hb y).le)
  have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hconv : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    simpa [smul_eq_mul] using (convexOn_pow 2).2 (norm_nonneg x) (norm_nonneg y) ha hb hab
  exact hsq.trans hconv

private lemma convexOn_log_affine_neg {rho : ℝ} (hrho : 0 < rho) :
    ConvexOn ℝ { x : ℝ | 0 ≤ x } (fun x ↦ -Real.log (1 + rho * x)) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [Set.mem_ofPred_eq] at hx hy; simp only [smul_eq_mul]
  have hx1 : 0 < 1 + rho * x := by linarith [mul_nonneg hrho.le hx]
  have hy1 : 0 < 1 + rho * y := by linarith [mul_nonneg hrho.le hy]
  have hconc := (strictConcaveOn_log_Ioi.concaveOn).2 hx1 hy1 ha hb hab
  simp only [smul_eq_mul] at hconc
  have haff : a * (1 + rho * x) + b * (1 + rho * y) = 1 + rho * (a * x + b * y) := by
    calc a * (1 + rho * x) + b * (1 + rho * y) = (a + b) + rho * (a * x + b * y) := by ring
      _ = 1 + rho * (a * x + b * y) := by rw [hab]
  rw [haff] at hconc; linarith

private lemma pos_convex_combo {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : 0 < x) (hy : 0 < y) : 0 < a * x + b * y := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab; subst hab; simpa using hy
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)

private lemma norm_add_FPow_combo {v₁ v₂ c : EuclideanSpace ℝ (Fin 3)}
    {x₁ x₂ x₀ e a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h₁ : ‖v₁ - c‖ + FPow x₁ e x₀ ≤ 0) (h₂ : ‖v₂ - c‖ + FPow x₂ e x₀ ≤ 0) :
    ‖(a • v₁ + b • v₂) - c‖ + FPow (a * x₁ + b * x₂) e x₀ ≤ 0 := by
  have hdiff : (a • v₁ + b • v₂) - c = a • (v₁ - c) + b • (v₂ - c) := by
    calc (a • v₁ + b • v₂) - c = (a • v₁ + b • v₂) - (a + b) • c := by rw [hab, one_smul]
      _ = a • (v₁ - c) + b • (v₂ - c) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hnorm : ‖(a • v₁ + b • v₂) - c‖ ≤ a * ‖v₁ - c‖ + b * ‖v₂ - c‖ := by
    rw [hdiff]
    exact (norm_add_le _ _).trans (add_le_add (norm_smul_of_nonneg ha _).le
      (norm_smul_of_nonneg hb _).le)
  have hpow := (convexOn_FPow e x₀).2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb hab
  simp only [smul_eq_mul] at hpow
  linarith [mul_nonpos_of_nonneg_of_nonpos ha h₁, mul_nonpos_of_nonneg_of_nonpos hb h₂]

private lemma isTrajInvPowBound_combo {v₁ v₂ c v₀ : EuclideanSpace ℝ (Fin 3)}
    {x₁ x₂ x₀ ε a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h₁ : IsTrajInvPowBound v₁ c v₀ x₁ x₀ ε) (h₂ : IsTrajInvPowBound v₂ c v₀ x₂ x₀ ε) :
    IsTrajInvPowBound (a • v₁ + b • v₂) c v₀ (a * x₁ + b * x₂) x₀ ε := by
  have hpos : 0 < a * x₁ + b * x₂ := pos_convex_combo ha hb hab h₁.1 h₂.1
  have haff : FPow (a * x₁ + b * x₂) (4 / ε) x₀ =
      a * FPow x₁ (4 / ε) x₀ + b * FPow x₂ (4 / ε) x₀ := by
    simp only [FPow_apply, Optimization.powerMajorant_apply]
    generalize x₀ ^ (4 / ε) = p; generalize x₀ ^ (4 / ε - 1) = q
    calc (4 / ε - 1) * p - (4 / ε) * q * (a * x₁ + b * x₂)
        = (a + b) * ((4 / ε - 1) * p) - (4 / ε) * q * (a * x₁ + b * x₂) := by rw [hab, one_mul]
      _ = _ := by ring
  have hneg : FPow (a * x₁ + b * x₂) (4 / ε) x₀ < 0 := by
    rw [haff]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; simpa using h₂.2.1
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha' h₁.2.1)
        (mul_nonpos_of_nonneg_of_nonpos hb h₂.2.1.le)
  refine ⟨hpos, hneg, ?_⟩
  have hFQua : FQua (realToComplex3 (a • v₁ + b • v₂)) (realToComplex3 c) (realToComplex3 v₀) ≤
      a * FQua (realToComplex3 v₁) (realToComplex3 c) (realToComplex3 v₀) +
        b * FQua (realToComplex3 v₂) (realToComplex3 c) (realToComplex3 v₀) := by
    simpa [smul_eq_mul] using (convexOn_FQua_realToComplex3 c v₀).2
      (Set.mem_univ v₁) (Set.mem_univ v₂) ha hb hab
  have hInv : -(FPow (a * x₁ + b * x₂) (4 / ε) x₀)⁻¹ ≤
      a * (-(FPow x₁ (4 / ε) x₀)⁻¹) + b * (-(FPow x₂ (4 / ε) x₀)⁻¹) := by
    simpa [FPow_apply, smul_eq_mul] using (Optimization.convexOn_neg_inv_powerMajorant x₀ (4 / ε)).2
      ⟨h₁.1, h₁.2.1⟩ ⟨h₂.1, h₂.2.1⟩ ha hb hab
  linarith [mul_nonpos_of_nonneg_of_nonpos ha (show FQua (realToComplex3 v₁) (realToComplex3 c)
    (realToComplex3 v₀) + -(FPow x₁ (4 / ε) x₀)⁻¹ ≤ 0 by linarith [h₁.2.2]),
    mul_nonpos_of_nonneg_of_nonpos hb (show FQua (realToComplex3 v₂) (realToComplex3 c)
      (realToComplex3 v₀) + -(FPow x₂ (4 / ε) x₀)⁻¹ ≤ 0 by linarith [h₂.2.2])]

private lemma mobileTrajChannelMajorant_combo
    {c₀ c₁ c₂ v0h₁ v0h₂ v0h₀ v1h₁ v1h₂ v1h₀ v0b₁ v0b₂ v0b₀ v1b₁ v1b₂ v1b₀ y₁ y₂ a b : ℝ}
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hv0b₀ : 0 < v0b₀) (hv1b₀ : 0 < v1b₀)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h₁ : y₁ ≤ mobileTrajChannelMajorant c₀ c₁ c₂ v0h₁ v0h₀ v1h₁ v1h₀ v0b₁ v0b₀ v1b₁ v1b₀)
    (h₂ : y₂ ≤ mobileTrajChannelMajorant c₀ c₁ c₂ v0h₂ v0h₀ v1h₂ v1h₀ v0b₂ v0b₀ v1b₂ v1b₀) :
    a * y₁ + b * y₂ ≤ mobileTrajChannelMajorant c₀ c₁ c₂
      (a * v0h₁ + b * v0h₂) v0h₀ (a * v1h₁ + b * v1h₂) v1h₀
      (a * v0b₁ + b * v0b₂) v0b₀ (a * v1b₁ + b * v1b₂) v1b₀ := by
  rw [mobileTrajChannelMajorant_def] at h₁ h₂ ⊢
  have hQ0 : FQua (realToComplex1 (a * v0h₁ + b * v0h₂)) 0 (realToComplex1 v0h₀) ≤
      a * FQua (realToComplex1 v0h₁) 0 (realToComplex1 v0h₀) +
        b * FQua (realToComplex1 v0h₂) 0 (realToComplex1 v0h₀) := by
    simpa [smul_eq_mul] using (convexOn_FQua_realToComplex1 v0h₀).2
      (Set.mem_univ v0h₁) (Set.mem_univ v0h₂) ha hb hab
  have hQ1 : FQua (realToComplex1 (a * v1h₁ + b * v1h₂)) 0 (realToComplex1 v1h₀) ≤
      a * FQua (realToComplex1 v1h₁) 0 (realToComplex1 v1h₀) +
        b * FQua (realToComplex1 v1h₂) 0 (realToComplex1 v1h₀) := by
    simpa [smul_eq_mul] using (convexOn_FQua_realToComplex1 v1h₀).2
      (Set.mem_univ v1h₁) (Set.mem_univ v1h₂) ha hb hab
  have h0 := mul_le_mul_of_nonneg_left hQ0 hc₀
  have h1 := mul_le_mul_of_nonneg_left hQ1 hc₁
  split_ifs at h₁ h₂ ⊢
  · have hBil := (convexOn_FBilNeg v0b₀ v1b₀).2
      (Set.mem_univ (v0b₁, v1b₁)) (Set.mem_univ (v0b₂, v1b₂)) ha hb hab
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hBil
    have h2 := mul_le_mul_of_nonneg_left hBil (abs_nonneg c₂)
    linarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]
  · have hBil := (convexOn_FBilPos hv0b₀ hv1b₀).2
      (Set.mem_univ (v0b₁, v1b₁)) (Set.mem_univ (v0b₂, v1b₂)) ha hb hab
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hBil
    have h2 := mul_le_mul_of_nonneg_left hBil (abs_nonneg c₂)
    linarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]

private lemma trajRate_convexCombo {T : ℕ} {b : Fin T → ℝ} {rho x₁ x₂ : Fin T → ℝ} {τ u v : ℝ}
    (hb : ∀ t, 0 ≤ b t) (hrho : ∀ t, 0 < rho t) (hx₁ : ∀ t, 0 ≤ x₁ t) (hx₂ : ∀ t, 0 ≤ x₂ t)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (hR₁ : τ ≤ (T : ℝ)⁻¹ * ∑ t : Fin T, b t * Real.log (1 + rho t * x₁ t))
    (hR₂ : τ ≤ (T : ℝ)⁻¹ * ∑ t : Fin T, b t * Real.log (1 + rho t * x₂ t)) :
    τ ≤ (T : ℝ)⁻¹ * ∑ t : Fin T, b t * Real.log (1 + rho t * (u * x₁ t + v * x₂ t)) := by
  have hterm : ∀ t : Fin T,
      u * (b t * Real.log (1 + rho t * x₁ t)) + v * (b t * Real.log (1 + rho t * x₂ t)) ≤
      b t * Real.log (1 + rho t * (u * x₁ t + v * x₂ t)) := fun t ↦ by
    have hconv := (convexOn_log_affine_neg (hrho t)).2 (hx₁ t) (hx₂ t) hu hv huv
    simp only [smul_eq_mul] at hconv
    have hlog := mul_le_mul_of_nonneg_left (show u * Real.log (1 + rho t * x₁ t) +
      v * Real.log (1 + rho t * x₂ t) ≤ Real.log (1 + rho t * (u * x₁ t + v * x₂ t)) by linarith)
      (hb t)
    linarith
  have h1 : (∑ t : Fin T, (u * (b t * Real.log (1 + rho t * x₁ t)) +
      v * (b t * Real.log (1 + rho t * x₂ t)))) ≤
      ∑ t : Fin T, b t * Real.log (1 + rho t * (u * x₁ t + v * x₂ t)) :=
    Finset.sum_le_sum fun t _ ↦ hterm t
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Nat.cast_nonneg T))
  have hτ : τ = u * τ + v * τ := by rw [← add_mul, huv, one_mul]
  have hR1' := mul_le_mul_of_nonneg_left hR₁ hu
  have hR2' := mul_le_mul_of_nonneg_left hR₂ hv
  have heq : (T : ℝ)⁻¹ * (u * ∑ t : Fin T, b t * Real.log (1 + rho t * x₁ t) +
      v * ∑ t : Fin T, b t * Real.log (1 + rho t * x₂ t)) =
      u * ((T : ℝ)⁻¹ * ∑ t : Fin T, b t * Real.log (1 + rho t * x₁ t)) +
      v * ((T : ℝ)⁻¹ * ∑ t : Fin T, b t * Real.log (1 + rho t * x₂ t)) := by ring
  linarith

private lemma trajRisPower_convexCombo {N : ℕ} (A : Finset (Fin N)) {α : Fin N → ℂ}
    {σR2 c₃ : Fin N → ℝ} {pMax x₁ x₂ u v : ℝ} (hc₃ : ∀ n, 0 ≤ c₃ n)
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (h₁ : ∑ n ∈ A, ‖α n‖ ^ 2 * (σR2 n + c₃ n * x₁ ^ 2) ≤ pMax)
    (h₂ : ∑ n ∈ A, ‖α n‖ ^ 2 * (σR2 n + c₃ n * x₂ ^ 2) ≤ pMax) :
    ∑ n ∈ A, ‖α n‖ ^ 2 * (σR2 n + c₃ n * (u * x₁ + v * x₂) ^ 2) ≤ pMax := by
  have hsq : (u * x₁ + v * x₂) ^ 2 ≤ u * x₁ ^ 2 + v * x₂ ^ 2 := by
    simpa [smul_eq_mul] using (convexOn_pow 2).2 hx₁ hx₂ hu hv huv
  have hterm : ∀ n ∈ A, ‖α n‖ ^ 2 * (σR2 n + c₃ n * (u * x₁ + v * x₂) ^ 2) ≤
      u * (‖α n‖ ^ 2 * (σR2 n + c₃ n * x₁ ^ 2)) +
        v * (‖α n‖ ^ 2 * (σR2 n + c₃ n * x₂ ^ 2)) := fun n _ ↦ by
    have h1 := mul_le_mul_of_nonneg_left hsq (mul_nonneg (sq_nonneg ‖α n‖) (hc₃ n))
    have hconst : (u + v) * (‖α n‖ ^ 2 * σR2 n) = ‖α n‖ ^ 2 * σR2 n := by rw [huv, one_mul]
    linarith
  have hsum := (Finset.sum_le_sum hterm).trans_eq (by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])
  have hle : u * (∑ n ∈ A, ‖α n‖ ^ 2 * (σR2 n + c₃ n * x₁ ^ 2)) +
      v * (∑ n ∈ A, ‖α n‖ ^ 2 * (σR2 n + c₃ n * x₂ ^ 2)) ≤ pMax := by
    have hp : u * pMax + v * pMax = pMax := by rw [← add_mul, huv, one_mul]
    linarith [mul_le_mul_of_nonneg_left h₁ hu, mul_le_mul_of_nonneg_left h₂ hv]
  exact hsum.trans hle

private lemma smul_add_sl {K T : ℕ} (a b : ℝ) (x y : MobileTrajSlacks K T) :
    a • x + b • y = ⟨fun t k ↦ a * x.v0Hat t k + b * y.v0Hat t k,
      fun t k ↦ a * x.v0Bar t k + b * y.v0Bar t k, fun t ↦ a * x.v1Hat t + b * y.v1Hat t,
      fun t ↦ a * x.v1Bar t + b * y.v1Bar t, fun t k ↦ a * x.aHat t k + b * y.aHat t k,
      fun t ↦ a * x.v1Tilde t + b * y.v1Tilde t⟩ := rfl

/-- Convexity of the SCA trajectory subproblem feasible set in `(v, sl)` for fixed
`(b, w, α, v₀, sl₀, τ)`. -/
theorem convex_mobileTrajApproxFeasible (net : MobileNetwork) (b : Fin net.T → Fin net.K → ℝ)
    (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt)) (α : Fin net.T → Fin net.N → ℂ)
    (v₀ : Fin net.T → EuclideanSpace ℝ (Fin 3)) (sl₀ : MobileTrajSlacks net.K net.T) (τ : ℝ)
    (hZeta : 0 ≤ net.zeta0) (hU : 0 < net.sigmaU2)
    (hR : 0 ≤ net.sigmaR2) (hb : ∀ t k, 0 ≤ b t k) (hv0Bar₀ : ∀ t k, 0 < sl₀.v0Bar t k)
    (hv1Bar₀ : ∀ t, 0 < sl₀.v1Bar t) :
    Convex ℝ { p : (Fin net.T → EuclideanSpace ℝ (Fin 3)) × MobileTrajSlacks net.K net.T |
      IsMobileTrajApproxFeasible net b w α v₀ sl₀ p.1 p.2 τ } := by
  rintro ⟨v₁, sl₁⟩ hp₁ ⟨v₂, sl₂⟩ hp₂ a b' ha hb' hab
  rw [Set.mem_ofPred_eq, isMobileTrajApproxFeasible_iff] at hp₁ hp₂
  dsimp only at hp₁ hp₂
  rcases hp₁ with ⟨hInit₁, hVel₁, hv0HatPos₁, hv1HatPos₁, haHat₁, hv0HatCvx₁, hv1HatCvx₁,
    hv0BarCvx₁, hv1BarCvx₁, haHatCvx₁, hRate₁, hv1TildeCvx₁, hRis₁⟩
  rcases hp₂ with ⟨hInit₂, hVel₂, hv0HatPos₂, hv1HatPos₂, haHat₂, hv0HatCvx₂, hv1HatCvx₂,
    hv0BarCvx₂, hv1BarCvx₂, haHatCvx₂, hRate₂, hv1TildeCvx₂, hRis₂⟩
  change IsMobileTrajApproxFeasible net b w α v₀ sl₀ (a • v₁ + b' • v₂) (a • sl₁ + b' • sl₂) τ
  rw [smul_add_sl, isMobileTrajApproxFeasible_iff]; simp only [Pi.add_apply, Pi.smul_apply]
  refine ⟨fun hT ↦ by rw [hInit₁ hT, hInit₂ hT], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    set d₁ := v₁ ⟨t.1 + 1, Nat.add_lt_of_lt_sub t.isLt⟩ - v₁ ⟨t.1, Nat.lt_of_lt_pred t.isLt⟩
    set d₂ := v₂ ⟨t.1 + 1, Nat.add_lt_of_lt_sub t.isLt⟩ - v₂ ⟨t.1, Nat.lt_of_lt_pred t.isLt⟩
    have hdiff : (a • v₁ ⟨t.1 + 1, Nat.add_lt_of_lt_sub t.isLt⟩ +
        b' • v₂ ⟨t.1 + 1, Nat.add_lt_of_lt_sub t.isLt⟩) -
        (a • v₁ ⟨t.1, Nat.lt_of_lt_pred t.isLt⟩ + b' • v₂ ⟨t.1, Nat.lt_of_lt_pred t.isLt⟩) =
        a • d₁ + b' • d₂ := by dsimp only [d₁, d₂]; rw [smul_sub, smul_sub]; abel
    rw [hdiff]
    have hconv := convexOn_norm_sq.2 (Set.mem_univ d₁) (Set.mem_univ d₂) ha hb' hab
    simp only [smul_eq_mul] at hconv
    calc ‖a • d₁ + b' • d₂‖ ^ 2
        ≤ a * ‖d₁‖ ^ 2 + b' * ‖d₂‖ ^ 2 := hconv
      _ ≤ a * net.dMax ^ 2 + b' * net.dMax ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hVel₁ t) ha)
            (mul_le_mul_of_nonneg_left (hVel₂ t) hb')
      _ = net.dMax ^ 2 := by rw [← add_mul, hab, one_mul]
  · exact fun t k ↦ pos_convex_combo ha hb' hab (hv0HatPos₁ t k) (hv0HatPos₂ t k)
  · exact fun t ↦ pos_convex_combo ha hb' hab (hv1HatPos₁ t) (hv1HatPos₂ t)
  · exact fun t k ↦ add_nonneg (mul_nonneg ha (haHat₁ t k)) (mul_nonneg hb' (haHat₂ t k))
  · exact fun t k ↦ norm_add_FPow_combo ha hb' hab (hv0HatCvx₁ t k) (hv0HatCvx₂ t k)
  · exact fun t ↦ norm_add_FPow_combo ha hb' hab (hv1HatCvx₁ t) (hv1HatCvx₂ t)
  · intro t k
    have h₁ := hv0BarCvx₁ t k; have h₂ := hv0BarCvx₂ t k
    split_ifs at h₁ h₂ ⊢
    · rw [h₁, h₂]
    · exact isTrajInvPowBound_combo ha hb' hab h₁ h₂
  · intro t k
    have h₁ := hv1BarCvx₁ t k; have h₂ := hv1BarCvx₂ t k
    split_ifs at h₁ h₂ ⊢
    · rw [h₁, h₂]
    · exact isTrajInvPowBound_combo ha hb' hab h₁ h₂
  · exact fun t k ↦ mobileTrajChannelMajorant_combo (mul_nonneg hZeta (sq_nonneg _))
      (mul_nonneg hZeta (sq_nonneg _)) (hv0Bar₀ t k) (hv1Bar₀ t) ha hb' hab
      (haHatCvx₁ t k) (haHatCvx₂ t k)
  · intro k
    have hrhoPos : ∀ t : Fin net.T, 0 < mobileTrajRho net (α t) k := fun t ↦ by
      rw [mobileTrajRho_eq_inv_noiseVar net ⟨b, v₁, w, α⟩ t k]
      exact inv_pos.mpr (mobileNoiseVar_pos net ⟨b, v₁, w, α⟩ hU hR t k)
    exact trajRate_convexCombo (fun t ↦ hb t k) hrhoPos (fun t ↦ haHat₁ t k)
      (fun t ↦ haHat₂ t k) ha hb' hab (hRate₁ k) (hRate₂ k)
  · exact fun t ↦ isTrajInvPowBound_combo ha hb' hab (hv1TildeCvx₁ t) (hv1TildeCvx₂ t)
  · intro t
    refine trajRisPower_convexCombo net.activeSet (fun n ↦ ?_)
      (hv1TildeCvx₁ t).1.le (hv1TildeCvx₂ t).1.le ha hb' hab (hRis₁ t) (hRis₂ t)
    rw [mobileTrajC3_def]
    exact mul_nonneg (mul_nonneg hZeta (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (sq_nonneg _)

/-- Literal channel majorant printed in `\eqref{def_f_hat_2}` (lines 712–715 of
`arXiv:2306.14008v1`), omitting the leading minus signs on the quadratic and bilinear bounds. -/
noncomputable def mobileTrajChannelMajorantLiteral
    (c₀ c₁ c₂ v0Hat v0Hat₀ v1Hat v1Hat₀ v0Bar v0Bar₀ v1Bar v1Bar₀ : ℝ) : ℝ :=
  c₀ * FQua (realToComplex1 v0Hat) 0 (realToComplex1 v0Hat₀) +
    c₁ * FQua (realToComplex1 v1Hat) 0 (realToComplex1 v1Hat₀) +
    |c₂| * (if 0 < c₂ then FBilPos v0Bar v1Bar v0Bar₀ v1Bar₀
      else if c₂ < 0 then FBilNeg v0Bar v1Bar v0Bar₀ v1Bar₀ else 0)

theorem mobileTrajChannelMajorantLiteral_def
    (c₀ c₁ c₂ v0Hat v0Hat₀ v1Hat v1Hat₀ v0Bar v0Bar₀ v1Bar v1Bar₀ : ℝ) :
    mobileTrajChannelMajorantLiteral c₀ c₁ c₂ v0Hat v0Hat₀ v1Hat v1Hat₀ v0Bar v0Bar₀ v1Bar v1Bar₀ =
      c₀ * FQua (realToComplex1 v0Hat) 0 (realToComplex1 v0Hat₀) +
        c₁ * FQua (realToComplex1 v1Hat) 0 (realToComplex1 v1Hat₀) +
        |c₂| * (if 0 < c₂ then FBilPos v0Bar v1Bar v0Bar₀ v1Bar₀
          else if c₂ < 0 then FBilNeg v0Bar v1Bar v0Bar₀ v1Bar₀ else 0) := rfl

/-- Counterexample showing that `mobileTrajChannelMajorantLiteral` (lines 712–715) is strictly
negative at the anchor iterate of a well-posed feasible mobile-UAV network, making `0 ≤ aHat ≤
mobileTrajChannelMajorantLiteral` unsatisfiable even at the anchor. -/
theorem mobileTrajChannelMajorantLiteral_counterexample :
    ∃ (net : MobileNetwork) (dec : MobileDecision net.K net.N net.Nt net.T)
      (sl : MobileTrajSlacks net.K net.T) (t : Fin net.T) (k : Fin net.K),
      IsMobileWellPosed net ∧ IsMobileFeasible net dec ∧
      sl = canonicalMobileTrajSlacks net dec.uavTraj dec.beamformer dec.risCoeff ∧
      0 < mobileTrajSlackGain (mobileTrajC0 net t k (dec.beamformer t))
        (mobileTrajC1 net t k (dec.beamformer t) (dec.risCoeff t))
        (mobileTrajC2 net t k (dec.beamformer t) (dec.risCoeff t))
        (sl.v0Hat t k) (sl.v1Hat t) (sl.v0Bar t k) (sl.v1Bar t) ∧
      mobileTrajChannelMajorantLiteral (mobileTrajC0 net t k (dec.beamformer t))
        (mobileTrajC1 net t k (dec.beamformer t) (dec.risCoeff t))
        (mobileTrajC2 net t k (dec.beamformer t) (dec.risCoeff t))
        (sl.v0Hat t k) (sl.v0Hat t k) (sl.v1Hat t) (sl.v1Hat t)
        (sl.v0Bar t k) (sl.v0Bar t k) (sl.v1Bar t) (sl.v1Bar t) < 0 := by
  let net : MobileNetwork :=
    { K := 1, N := 1, Nt := 1, T := 1, activeSet := ∅, risLoc := !₂[0, 0, 2],
      ueLoc := fun _ ↦ !₂[0, 0, 0], g0 := fun _ _ ↦ EuclideanSpace.single 0 1,
      G1 := fun _ ↦ 1, g2 := fun _ ↦ EuclideanSpace.single 0 1,
      zeta0 := 1, eps0 := 2, eps1 := 2, eps2 := 2,
      pMaxUav := 1, pMaxRis := 1, aMax := 1, sigmaU2 := 1, sigmaR2 := 0, dMax := 1 }
  let dec : MobileDecision 1 1 1 1 :=
    { sched := fun _ _ ↦ 1, uavTraj := fun _ ↦ !₂[0, 0, 1],
      beamformer := fun _ ↦ EuclideanSpace.single 0 1, risCoeff := fun _ _ ↦ 1 }
  let sl := canonicalMobileTrajSlacks net dec.uavTraj dec.beamformer dec.risCoeff
  have hvUe : ‖dec.uavTraj 0 - net.ueLoc 0‖ = 1 := by
    have h1 : ‖dec.uavTraj 0 - net.ueLoc 0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, dec, net]
    nlinarith [norm_nonneg (dec.uavTraj 0 - net.ueLoc 0)]
  have hvRis : ‖dec.uavTraj 0 - net.risLoc‖ = 1 := by
    have h1 : ‖dec.uavTraj 0 - net.risLoc‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, dec, net]; norm_num
    nlinarith [norm_nonneg (dec.uavTraj 0 - net.risLoc)]
  have hRisUeNorm : ‖net.risLoc - net.ueLoc 0‖ = 2 := by
    have h1 : ‖net.risLoc - net.ueLoc 0‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, net]; norm_num
    nlinarith [norm_nonneg (net.risLoc - net.ueLoc 0)]
  have hRisUe : ∀ k : Fin 1, net.risLoc ≠ net.ueLoc k := fun _ h ↦ by
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h; norm_num [net] at h2
  have hWell : IsMobileWellPosed net :=
    ⟨Nat.zero_lt_one, Nat.zero_lt_one, Nat.zero_lt_one, Nat.zero_lt_one, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, hRisUe⟩
  have hSep : IsMobileSeparated net dec.uavTraj :=
    ⟨fun _ _ h ↦ by
        have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h; norm_num [dec, net] at h2,
      fun _ h ↦ by
        have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h; norm_num [dec, net] at h2,
      hRisUe⟩
  have hFeas : IsMobileFeasible net dec :=
    ⟨hSep, fun _ ↦ rfl, fun t ↦ Fin.elim0 t, fun _ _ ↦ Or.inr rfl, fun _ ↦ by simp [dec],
      fun _ ↦ by simp [dec, net], fun _ _ _ ↦ by simp [dec],
      fun _ n hn ↦ by simp [net] at hn,
      fun _ ↦ by rw [mobileSlotRisPower_def]; simp [net]⟩
  have hru : risUeChannel 1 2 !₂[0, 0, 2] !₂[0, 0, 0]
      (EuclideanSpace.single 0 (1 : ℂ) : EuclideanSpace ℂ (Fin 1)) =
      EuclideanSpace.single 0 (2⁻¹ : ℂ) := by
    ext n; fin_cases n
    have h2 : ‖(!₂[0, 0, 2] : EuclideanSpace ℝ (Fin 3)) - !₂[0, 0, 0]‖ = 2 := hRisUeNorm
    rw [risUeChannel_apply, h2]; simp; norm_num
  have hlin : Matrix.toEuclideanLin (risMatrix (fun _ : Fin 1 ↦ (1 : ℂ)))
      (EuclideanSpace.single 0 (1 : ℂ) : EuclideanSpace ℂ (Fin 1)) =
      EuclideanSpace.single 0 (1 : ℂ) := by
    ext i; fin_cases i; simp [Matrix.toLpLin_apply]
  have hc0 : mobileTrajC0 net 0 0 (dec.beamformer 0) = 1 := by
    rw [mobileTrajC0_def]; simp [net, dec]
  have hc1 : mobileTrajC1 net 0 0 (dec.beamformer 0) (dec.risCoeff 0) = 4⁻¹ := by
    rw [mobileTrajC1_def]; dsimp only [net, dec]; rw [Matrix.mul_one, hru, hlin]
    simp [PiLp.inner_apply]; norm_num
  have hc2 : mobileTrajC2 net 0 0 (dec.beamformer 0) (dec.risCoeff 0) = 1 := by
    rw [mobileTrajC2_def]; dsimp only [net, dec]; rw [Matrix.mul_one, hru, hlin]
    simp [PiLp.inner_apply]
  have hv0 : sl.v0Hat 0 0 = 1 := by simp [sl, net, hvUe]
  have hv1 : sl.v1Hat 0 = 1 := by simp [sl, net, hvRis]
  have hv0b : sl.v0Bar 0 0 = 1 := hv0
  have hv1b : sl.v1Bar 0 = 1 := hv1
  refine ⟨net, dec, sl, 0, 0, hWell, hFeas, rfl, ?_, ?_⟩
  · rw [mobileTrajSlackGain_def, hc0, hc1, hc2, hv0, hv1, hv0b, hv1b]; norm_num
  · rw [mobileTrajChannelMajorantLiteral_def, hc0, hc1, hc2, hv0, hv1, hv0b, hv1b,
      FQua_self, realToComplex1_fQua, FBilPos_self (by norm_num) (by norm_num), fBil_apply]
    norm_num

end TrajectoryConvexity

end Papers.arxiv_2306_14008

end
