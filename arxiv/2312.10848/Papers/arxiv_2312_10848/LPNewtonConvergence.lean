module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaru Qian, Qingna Li, Alain Zemkoho,
   "Global relaxation-based LP-Newton method for multiple hyperparameter selection in support
   vector classification with feature selection", arXiv:2312.10848,
   https://arxiv.org/abs/2312.10848. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Complementarity.LPNewton
public import Papers.arxiv_2312_10848.LPNewton
public import Papers.arxiv_2312_10848.ScholtesConvergence

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Local Q-Quadratic Convergence and Global Relaxation LP-Newton (`GRLPN`)

Formalization of Sections 3.1–3.2 (local Q-quadratic convergence, full-rank 5×6 Jacobian matrix,
and the `GRLPN` inner/outer algorithms) of Qian, Li, and Zemkoho (`arXiv:2312.10848`) under
standard Lean axioms:

1. **Full-rank active Jacobian and local Q-quadratic convergence** (`\ref{assum1}`, `\ref{thr2}`):
   `SVCProblem.SatisfiesAssumption1`, `SVCProblem.fderiv_kktSelectionPiece_apply`,
   `SVCProblem.assumption1Matrix`, `SVCProblem.satisfiesAssumption1_iff_range_eq_top`,
   `SVCProblem.satisfiesAssumption1_iff_linearIndependent_assumption1Matrix`,
   `SVCProblem.tendsto_inner_grlpn_quadratic`, and
   `SVCProblem.tendsto_inner_grlpn_quadratic_closedBall`.
2. **Global relaxation LP-Newton (`GRLPN`) stopping rules and outer loop** (`\eqref{LPframe}`,
   `\eqref{check}`, `\eqref{Delta}`, `\ref{alo1}`, `\ref{inner}`, `\ref{outer}`, `\ref{innerap}`):
   `SVCProblem.InnerStoppingExact`, `SVCProblem.InnerStoppingInexact`,
   `SVCProblem.innerStoppingInexact_implies_isInexactScholtesKKT`,
   `SVCProblem.isCStationary_of_innerStoppingInexact_accum_of_hasMPECMFCQ`,
   `SVCProblem.isCStationary_of_innerStoppingInexact_accum_of_le_sq_of_hasMPECMFCQ`,
   `OuterStopping`, `SVCProblem.IsGRLPNInnerRun`, `SVCProblem.IsGRLPNOuterRun`,
   `SVCProblem.IsGRLPNOuterRun.isInexactScholtesKKT`, and `exists_outerStopping_step`.

## Source correspondence & errata

Anchored to `main.tex` (`\eqref{LPframe}`–`\ref{innerap}` at lines
867–960, 1131–1135; `\ref{assum1}` at lines 1008–1020; `\ref{thr2}` at lines 1022–1028).
Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2312_10848

open Filter Set Metric Optimization Matrix
open scoped Topology BigOperators

/-! ### 1. Full-Rank Active Jacobian Condition and Local Q-Quadratic Convergence -/

section LocalConvergence

namespace SVCProblem

variable {K n m1 m2 : ℕ}

/-- Full-rank active-selection Jacobian condition at `zStar`: for every active selection mask
`p` at `zStar`, the Fréchet derivative of `P.kktSelectionPiece τ p` at `zStar` has trivial
kernel. -/
def SatisfiesAssumption1 (P : SVCProblem K n m1 m2) (τ : ℝ) (zStar : KKTVar K n m1 m2) : Prop :=
  ∀ p ∈ activeSelection (P.kktSystemF τ) (P.kktSelectionPiece τ) zStar,
    LinearMap.ker
      (fderiv ℝ (P.kktSelectionPiece τ p) zStar :
        KKTVar K n m1 m2 →ₗ[ℝ] KKTCodomain K n m1 m2) = ⊥

lemma satisfiesAssumption1_def (P : SVCProblem K n m1 m2) (τ : ℝ) (zStar : KKTVar K n m1 m2) :
    P.SatisfiesAssumption1 τ zStar =
      (∀ p ∈ activeSelection (P.kktSystemF τ) (P.kktSelectionPiece τ) zStar,
        LinearMap.ker
          (fderiv ℝ (P.kktSelectionPiece τ p) zStar :
            KKTVar K n m1 m2 →ₗ[ℝ] KKTCodomain K n m1 m2) = ⊥) := rfl

@[simp, grind =]
lemma satisfiesAssumption1_iff {P : SVCProblem K n m1 m2} {τ : ℝ} {zStar : KKTVar K n m1 m2} :
    P.SatisfiesAssumption1 τ zStar ↔
      ∀ p ∈ activeSelection (P.kktSystemF τ) (P.kktSelectionPiece τ) zStar,
        LinearMap.ker
          (fderiv ℝ (P.kktSelectionPiece τ p) zStar :
            KKTVar K n m1 m2 →ₗ[ℝ] KKTCodomain K n m1 m2) = ⊥ := Iff.rfl

/-- Because `KKTVar K n m1 m2` and `KKTCodomain K n m1 m2` are finite-dimensional with equal
dimension `qBar K n m1 m2`, `P.SatisfiesAssumption1 τ zStar` is equivalent to full row rank
(`LinearMap.range = ⊤`, surjectivity) of every active selection Jacobian at `zStar`. -/
theorem satisfiesAssumption1_iff_range_eq_top (P : SVCProblem K n m1 m2) (τ : ℝ)
    (zStar : KKTVar K n m1 m2) :
    P.SatisfiesAssumption1 τ zStar ↔
      ∀ p ∈ activeSelection (P.kktSystemF τ) (P.kktSelectionPiece τ) zStar,
        LinearMap.range
          (fderiv ℝ (P.kktSelectionPiece τ p) zStar :
            KKTVar K n m1 m2 →ₗ[ℝ] KKTCodomain K n m1 m2) = ⊤ := by
  have heq : Module.finrank ℝ (KKTVar K n m1 m2) = Module.finrank ℝ (KKTCodomain K n m1 m2) := by
    rw [finrank_kktVar, finrank_kktCodomain]
  refine forall₂_congr fun p _ ↦ ?_
  rw [LinearMap.ker_eq_bot, LinearMap.range_eq_top,
    LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq]

/-- Explicit action of the Fréchet derivative `fderiv ℝ (P.kktSelectionPiece τ p) z` on a
perturbation `δz : KKTVar K n m1 m2`, exhibiting the primal Hessian block, product Jacobian `S`,
and active branch selector rows. -/
theorem fderiv_kktSelectionPiece_apply (P : SVCProblem K n m1 m2) (τ : ℝ)
    (p : SelectionMask K n m1 m2) (z δz : KKTVar K n m1 m2) :
    fderiv ℝ (P.kktSelectionPiece τ p) z δz =
      (-(compactMatR K n m1 m2)ᵀ *ᵥ δz.2.1 -
        (P.compactMatP)ᵀ *ᵥ δz.2.2.1 -
        (compactMatQ K n m1 m2)ᵀ *ᵥ δz.2.2.2.1 +
        ∑ i : MPECCompIdx K n m1 m2,
          (δz.2.2.2.2.1 i •
              (P.toCompactMPEC.compH i z.1 • P.compactMatP i +
                P.toCompactMPEC.compG i z.1 • compactMatQ K n m1 m2 i) +
            z.2.2.2.2.1 i •
              ((compactMatQ K n m1 m2 i ⬝ᵥ δz.1) • P.compactMatP i +
                (P.compactMatP i ⬝ᵥ δz.1) • compactMatQ K n m1 m2 i)),
       fun i ↦ δz.2.2.2.2.2 i +
         (P.toCompactMPEC.compH i z.1 * (P.compactMatP i ⬝ᵥ δz.1) +
           P.toCompactMPEC.compG i z.1 * (compactMatQ K n m1 m2 i ⬝ᵥ δz.1)),
       fun j ↦ if p.1 j then compactMatR K n m1 m2 j ⬝ᵥ δz.1 else δz.2.1 j,
       fun i ↦ if p.2.1 i then P.compactMatP i ⬝ᵥ δz.1 else δz.2.2.1 i,
       fun i ↦ if p.2.2.1 i then compactMatQ K n m1 m2 i ⬝ᵥ δz.1 else δz.2.2.2.1 i,
       fun i ↦ if p.2.2.2 i then δz.2.2.2.2.2 i else δz.2.2.2.2.1 i) := by
  let L1 : KKTVar K n m1 m2 →L[ℝ] MPECVar K n m1 m2 := ContinuousLinearMap.fst ℝ _ _
  let L_lamG : KKTVar K n m1 m2 →L[ℝ] (MPECIneqIdx n → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let L_lamGc : KKTVar K n m1 m2 →L[ℝ] (MPECCompIdx K n m1 m2 → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let L_lamHc : KKTVar K n m1 m2 →L[ℝ] (MPECCompIdx K n m1 m2 → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
  let L_lamGH : KKTVar K n m1 m2 →L[ℝ] (MPECCompIdx K n m1 m2 → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))
  let L_u : KKTVar K n m1 m2 →L[ℝ] (MPECCompIdx K n m1 m2 → ℝ) :=
    (ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))
  have hd_lamG (j : MPECIneqIdx n) : HasFDerivAt (fun w : KKTVar K n m1 m2 ↦ w.2.1 j)
      ((ContinuousLinearMap.proj j).comp L_lamG) z :=
    ((ContinuousLinearMap.proj j).comp L_lamG).hasFDerivAt
  have hd_lamGc (i : MPECCompIdx K n m1 m2) : HasFDerivAt (fun w : KKTVar K n m1 m2 ↦ w.2.2.1 i)
      ((ContinuousLinearMap.proj i).comp L_lamGc) z :=
    ((ContinuousLinearMap.proj i).comp L_lamGc).hasFDerivAt
  have hd_lamHc (i : MPECCompIdx K n m1 m2) :
      HasFDerivAt (fun w : KKTVar K n m1 m2 ↦ w.2.2.2.1 i)
        ((ContinuousLinearMap.proj i).comp L_lamHc) z :=
    ((ContinuousLinearMap.proj i).comp L_lamHc).hasFDerivAt
  have hd_lamGH (i : MPECCompIdx K n m1 m2) :
      HasFDerivAt (fun w : KKTVar K n m1 m2 ↦ w.2.2.2.2.1 i)
        ((ContinuousLinearMap.proj i).comp L_lamGH) z :=
    ((ContinuousLinearMap.proj i).comp L_lamGH).hasFDerivAt
  have hd_u (i : MPECCompIdx K n m1 m2) : HasFDerivAt (fun w : KKTVar K n m1 m2 ↦ w.2.2.2.2.2 i)
      ((ContinuousLinearMap.proj i).comp L_u) z :=
    ((ContinuousLinearMap.proj i).comp L_u).hasFDerivAt
  have hd_ineq (j : MPECIneqIdx n) :
      HasFDerivAt (fun w : KKTVar K n m1 m2 ↦ P.toCompactMPEC.ineqCon j w.1)
        ((dotDual (compactMatR K n m1 m2 j)).comp L1) z :=
    (P.hasFDerivAt_toCompactMPEC_ineqCon j z.1).comp z (L1.hasFDerivAt (x := z))
  have hd_G (i : MPECCompIdx K n m1 m2) :
      HasFDerivAt (fun w : KKTVar K n m1 m2 ↦ P.toCompactMPEC.compG i w.1)
        ((dotDual (P.compactMatP i)).comp L1) z :=
    (P.hasFDerivAt_toCompactMPEC_compG i z.1).comp z (L1.hasFDerivAt (x := z))
  have hd_H (i : MPECCompIdx K n m1 m2) :
      HasFDerivAt (fun w : KKTVar K n m1 m2 ↦ P.toCompactMPEC.compH i w.1)
        ((dotDual (compactMatQ K n m1 m2 i)).comp L1) z :=
    (P.hasFDerivAt_toCompactMPEC_compH i z.1).comp z (L1.hasFDerivAt (x := z))
  have hd1 : HasFDerivAt
      (fun w : KKTVar K n m1 m2 ↦ P.gradVLagrangian w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1)
      (ContinuousLinearMap.pi fun c ↦
        (((0 - ∑ j : MPECIneqIdx n, compactMatR K n m1 m2 j c •
              ((ContinuousLinearMap.proj j).comp L_lamG)) -
            ∑ i : MPECCompIdx K n m1 m2, P.compactMatP i c •
              ((ContinuousLinearMap.proj i).comp L_lamGc)) -
          ∑ i : MPECCompIdx K n m1 m2, compactMatQ K n m1 m2 i c •
            ((ContinuousLinearMap.proj i).comp L_lamHc)) +
          ∑ i : MPECCompIdx K n m1 m2,
            (z.2.2.2.2.1 i •
                (P.compactMatP i c • ((dotDual (compactMatQ K n m1 m2 i)).comp L1) +
                  compactMatQ K n m1 m2 i c • ((dotDual (P.compactMatP i)).comp L1)) +
              (P.toCompactMPEC.compH i z.1 * P.compactMatP i c +
                P.toCompactMPEC.compG i z.1 * compactMatQ K n m1 m2 i c) •
                ((ContinuousLinearMap.proj i).comp L_lamGH))) z := by
    rw [hasFDerivAt_pi]; intro c
    have hfn : (fun w : KKTVar K n m1 m2 ↦
        P.gradVLagrangian w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 c) =
        fun w ↦ compactVecM K n m1 m2 c - (∑ j, compactMatR K n m1 m2 j c * w.2.1 j) -
          (∑ i, P.compactMatP i c * w.2.2.1 i) - (∑ i, compactMatQ K n m1 m2 i c * w.2.2.2.1 i) +
          ∑ i, w.2.2.2.2.1 i * (P.toCompactMPEC.compH i w.1 * P.compactMatP i c +
            P.toCompactMPEC.compG i w.1 * compactMatQ K n m1 m2 i c) := by
      ext w
      rw [gradVLagrangian_def]
      simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
        Matrix.mulVec, dotProduct, Matrix.transpose_apply, smul_eq_mul]
    rw [hfn]
    have hs1 : HasFDerivAt (fun w : KKTVar K n m1 m2 ↦ ∑ j, compactMatR K n m1 m2 j c * w.2.1 j)
        (∑ j, compactMatR K n m1 m2 j c • ((ContinuousLinearMap.proj j).comp L_lamG)) z := by
      have h := HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
        (hd_lamG j).const_mul (compactMatR K n m1 m2 j c)
      simpa only [Finset.sum_fn] using h
    have hs2 : HasFDerivAt (fun w : KKTVar K n m1 m2 ↦ ∑ i, P.compactMatP i c * w.2.2.1 i)
        (∑ i, P.compactMatP i c • ((ContinuousLinearMap.proj i).comp L_lamGc)) z := by
      have h := HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
        (hd_lamGc i).const_mul (P.compactMatP i c)
      simpa only [Finset.sum_fn] using h
    have hs3 : HasFDerivAt
        (fun w : KKTVar K n m1 m2 ↦ ∑ i, compactMatQ K n m1 m2 i c * w.2.2.2.1 i)
        (∑ i, compactMatQ K n m1 m2 i c • ((ContinuousLinearMap.proj i).comp L_lamHc)) z := by
      have h := HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
        (hd_lamHc i).const_mul (compactMatQ K n m1 m2 i c)
      simpa only [Finset.sum_fn] using h
    have hs4 : HasFDerivAt
        (fun w : KKTVar K n m1 m2 ↦ ∑ i, w.2.2.2.2.1 i *
          (P.toCompactMPEC.compH i w.1 * P.compactMatP i c +
            P.toCompactMPEC.compG i w.1 * compactMatQ K n m1 m2 i c))
        (∑ i, (z.2.2.2.2.1 i •
            (P.compactMatP i c • ((dotDual (compactMatQ K n m1 m2 i)).comp L1) +
              compactMatQ K n m1 m2 i c • ((dotDual (P.compactMatP i)).comp L1)) +
          (P.toCompactMPEC.compH i z.1 * P.compactMatP i c +
            P.toCompactMPEC.compG i z.1 * compactMatQ K n m1 m2 i c) •
            ((ContinuousLinearMap.proj i).comp L_lamGH))) z := by
      have h := HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
        (hd_lamGH i).fun_mul (((hd_H i).mul_const (P.compactMatP i c)).fun_add
          ((hd_G i).mul_const (compactMatQ K n m1 m2 i c)))
      simpa only [Finset.sum_fn] using h
    exact ((((hasFDerivAt_const (compactVecM K n m1 m2 c) z).fun_sub hs1).fun_sub hs2).fun_sub
      hs3).fun_add hs4
  have hd2 : HasFDerivAt
      (fun w : KKTVar K n m1 m2 ↦
        fun i ↦ w.2.2.2.2.2 i + P.toCompactMPEC.compG i w.1 * P.toCompactMPEC.compH i w.1 - τ)
      (ContinuousLinearMap.pi fun i ↦
        ((ContinuousLinearMap.proj i).comp L_u) +
          (P.toCompactMPEC.compG i z.1 • ((dotDual (compactMatQ K n m1 m2 i)).comp L1) +
            P.toCompactMPEC.compH i z.1 • ((dotDual (P.compactMatP i)).comp L1))) z :=
    hasFDerivAt_pi.mpr fun i ↦
      ((hd_u i).fun_add ((hd_G i).fun_mul (hd_H i))).sub_const τ
  have hd3 : HasFDerivAt
      (fun w : KKTVar K n m1 m2 ↦
        fun j ↦ if p.1 j then P.toCompactMPEC.ineqCon j w.1 else w.2.1 j)
      (ContinuousLinearMap.pi fun j ↦
        if p.1 j then (dotDual (compactMatR K n m1 m2 j)).comp L1
        else (ContinuousLinearMap.proj j).comp L_lamG) z :=
    hasFDerivAt_pi.mpr fun j ↦ by cases p.1 j <;> [exact hd_lamG j; exact hd_ineq j]
  have hd4 : HasFDerivAt
      (fun w : KKTVar K n m1 m2 ↦
        fun i ↦ if p.2.1 i then P.toCompactMPEC.compG i w.1 else w.2.2.1 i)
      (ContinuousLinearMap.pi fun i ↦
        if p.2.1 i then (dotDual (P.compactMatP i)).comp L1
        else (ContinuousLinearMap.proj i).comp L_lamGc) z :=
    hasFDerivAt_pi.mpr fun i ↦ by cases p.2.1 i <;> [exact hd_lamGc i; exact hd_G i]
  have hd5 : HasFDerivAt
      (fun w : KKTVar K n m1 m2 ↦
        fun i ↦ if p.2.2.1 i then P.toCompactMPEC.compH i w.1 else w.2.2.2.1 i)
      (ContinuousLinearMap.pi fun i ↦
        if p.2.2.1 i then (dotDual (compactMatQ K n m1 m2 i)).comp L1
        else (ContinuousLinearMap.proj i).comp L_lamHc) z :=
    hasFDerivAt_pi.mpr fun i ↦ by cases p.2.2.1 i <;> [exact hd_lamHc i; exact hd_H i]
  have hd6 : HasFDerivAt
      (fun w : KKTVar K n m1 m2 ↦
        fun i ↦ if p.2.2.2 i then w.2.2.2.2.2 i else w.2.2.2.2.1 i)
      (ContinuousLinearMap.pi fun i ↦
        if p.2.2.2 i then (ContinuousLinearMap.proj i).comp L_u
        else (ContinuousLinearMap.proj i).comp L_lamGH) z :=
    hasFDerivAt_pi.mpr fun i ↦ by cases p.2.2.2 i <;> [exact hd_lamGH i; exact hd_u i]
  have htot : HasFDerivAt (P.kktSelectionPiece τ p) _ z :=
    hd1.prodMk (hd2.prodMk (hd3.prodMk (hd4.prodMk (hd5.prodMk hd6))))
  rw [htot.fderiv]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
  · ext c
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply, add_apply, sub_apply,
      neg_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, dotDual_apply, Matrix.mulVec,
      dotProduct, Matrix.transpose_apply, Matrix.neg_apply, L1, L_lamG, L_lamGc, L_lamHc, L_lamGH,
      smul_eq_mul, zero_sub, neg_mul, Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  · ext i
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', dotDual_apply, L1, L_u, smul_eq_mul]
    ring
  · ext j; dsimp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply]
    cases p.1 j <;> simp [L1, L_lamG]
  · ext i; dsimp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply]
    cases p.2.1 i <;> simp [L1, L_lamGc]
  · ext i; dsimp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply]
    cases p.2.2.1 i <;> simp [L1, L_lamHc]
  · ext i; dsimp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply]
    cases p.2.2.2 i <;> simp [L_u, L_lamGH]

/-- Row block index type for the 5×6 active-selection Jacobian matrix: primal-gradient rows
(`MPECVarIdx`), product-slack rows (`MPECCompIdx`), and active-branch rows for `g`, `G`, `H`. -/
abbrev Assumption1RowIdx (K n m1 m2 : ℕ) (p : SelectionMask K n m1 m2) : Type :=
  MPECVarIdx K n m1 m2 ⊕ MPECCompIdx K n m1 m2 ⊕
    {j : MPECIneqIdx n // p.1 j = true} ⊕
    {i : MPECCompIdx K n m1 m2 // p.2.1 i = true} ⊕
    {i : MPECCompIdx K n m1 m2 // p.2.2.1 i = true}

/-- Column block index type for the 5×6 active-selection Jacobian matrix: primal coordinates `δv`,
active-branch multiplier coordinates for `g`, `G`, `H`, `GH` (`p.2.2.2 i = true`), and active-branch
slack coordinates `u` (`p.2.2.2 i = false`). -/
abbrev Assumption1ColIdx (K n m1 m2 : ℕ) (p : SelectionMask K n m1 m2) : Type :=
  MPECVarIdx K n m1 m2 ⊕
    {j : MPECIneqIdx n // p.1 j = true} ⊕
    {i : MPECCompIdx K n m1 m2 // p.2.1 i = true} ⊕
    {i : MPECCompIdx K n m1 m2 // p.2.2.1 i = true} ⊕
    {i : MPECCompIdx K n m1 m2 // p.2.2.2 i = true} ⊕
    {i : MPECCompIdx K n m1 m2 // p.2.2.2 i = false}

/-- The 5×6 active-selection Jacobian matrix is square: row and column block cardinalities match
for every selection mask `p`. -/
theorem card_assumption1RowIdx_eq_colIdx (K n m1 m2 : ℕ) (p : SelectionMask K n m1 m2) :
    Fintype.card (Assumption1RowIdx K n m1 m2 p) =
      Fintype.card (Assumption1ColIdx K n m1 m2 p) := by
  classical
  have hpart : Fintype.card {i : MPECCompIdx K n m1 m2 // p.2.2.2 i = true} +
      Fintype.card {i : MPECCompIdx K n m1 m2 // p.2.2.2 i = false} =
      Fintype.card (MPECCompIdx K n m1 m2) := by
    rw [← Fintype.card_sum]
    refine Fintype.card_congr
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun i ↦ if h : p.2.2.2 i = true then .inl ⟨i, h⟩
          else .inr ⟨i, Bool.eq_false_iff.mpr h⟩
        left_inv := fun x ↦ by rcases x with ⟨i, hi⟩ | ⟨i, hi⟩ <;> simp [hi]
        right_inv := fun i ↦ by dsimp only; split_ifs <;> rfl }
  simp only [Assumption1RowIdx, Assumption1ColIdx, Fintype.card_sum]
  omega

/-- Active-selection 5×6 block Jacobian matrix at `(z, p)` with row blocks
`[∇²_{vv} L, -∇g, -∇G, -∇H, S, 0]`, `[Sᵀ, 0, 0, 0, 0, I]`, `[∇gᵀ, 0..0]`, `[∇Gᵀ, 0..0]`,
and `[∇Hᵀ, 0..0]`. -/
noncomputable def assumption1Matrix (P : SVCProblem K n m1 m2) (z : KKTVar K n m1 m2)
    (p : SelectionMask K n m1 m2) :
    Matrix (Assumption1RowIdx K n m1 m2 p) (Assumption1ColIdx K n m1 m2 p) ℝ :=
  Matrix.of fun r c ↦
    let matS (c' : MPECVarIdx K n m1 m2) (i : MPECCompIdx K n m1 m2) : ℝ :=
      P.toCompactMPEC.compH i z.1 * P.compactMatP i c' +
        P.toCompactMPEC.compG i z.1 * compactMatQ K n m1 m2 i c'
    match r, c with
    | .inl c₀, .inl c₁ => ∑ i : MPECCompIdx K n m1 m2,
        z.2.2.2.2.1 i * (P.compactMatP i c₀ * compactMatQ K n m1 m2 i c₁ +
          compactMatQ K n m1 m2 i c₀ * P.compactMatP i c₁)
    | .inl c₀, .inr (.inl j) => -compactMatR K n m1 m2 j.1 c₀
    | .inl c₀, .inr (.inr (.inl i)) => -P.compactMatP i.1 c₀
    | .inl c₀, .inr (.inr (.inr (.inl i))) => -compactMatQ K n m1 m2 i.1 c₀
    | .inl c₀, .inr (.inr (.inr (.inr (.inl i)))) => matS c₀ i.1
    | .inr (.inl i), .inl c₁ => matS c₁ i
    | .inr (.inl i), .inr (.inr (.inr (.inr (.inr i')))) => if i = i'.1 then 1 else 0
    | .inr (.inr (.inl j)), .inl c₁ => compactMatR K n m1 m2 j.1 c₁
    | .inr (.inr (.inr (.inl i))), .inl c₁ => P.compactMatP i.1 c₁
    | .inr (.inr (.inr (.inr i))), .inl c₁ => compactMatQ K n m1 m2 i.1 c₁
    | _, _ => 0

private lemma sum_subtype_true_eq {α : Type*} [Fintype α] (q : α → Bool)
    (g : α → ℝ) (hg : ∀ x, q x = false → g x = 0) :
    (∑ x : {x : α // q x = true}, g x.1) = ∑ x : α, g x := by
  classical
  have hz : (∑ x : {x : α // q x = false}, g x.1) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ hg x.1 x.2
  calc (∑ x : {x : α // q x = true}, g x.1)
      = (∑ x : {x : α // q x = true}, g x.1) + ∑ x : {x : α // q x = false}, g x.1 := by
        rw [hz, add_zero]
    _ = ∑ x : {x : α // q x = true} ⊕ {x : α // q x = false},
          Sum.elim (fun x ↦ g x.1) (fun x ↦ g x.1) x := by
        rw [Fintype.sum_sum_type]; rfl
    _ = ∑ x : α, g x :=
        (Fintype.sum_equiv
          { toFun := fun x ↦
              if h : q x = true then .inl ⟨x, h⟩ else .inr ⟨x, Bool.eq_false_iff.mpr h⟩
            invFun := Sum.elim Subtype.val Subtype.val
            left_inv := fun x ↦ by by_cases h : q x = true <;> simp [h]
            right_inv := fun x ↦ by rcases x with ⟨x, hx⟩ | ⟨x, hx⟩ <;> simp [hx] }
          g (Sum.elim (fun x ↦ g x.1) (fun x ↦ g x.1))
          (fun x ↦ by by_cases h : q x = true <;> simp [h])).symm

private lemma sum_subtype_ite {α : Type*} [Fintype α] (q : α → Bool)
    (f : α → ℝ) (v : {x : α // q x = true} → ℝ) :
    (∑ x : {x : α // q x = true}, f x.1 * v x) =
      ∑ x : α, f x * (if h : q x = true then v ⟨x, h⟩ else 0) := by
  rw [← sum_subtype_true_eq q (fun x ↦ f x * if h : q x = true then v ⟨x, h⟩ else 0)
    (fun x hx ↦ by simp [hx])]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs with h
  · rfl
  · exact absurd x.2 h

private lemma assumption1Matrix_mulVec_eq_zero_iff (P : SVCProblem K n m1 m2) (τ : ℝ)
    (p : SelectionMask K n m1 m2) (z : KKTVar K n m1 m2) :
    (∀ col : Assumption1ColIdx K n m1 m2 p → ℝ, P.assumption1Matrix z p *ᵥ col = 0 → col = 0) ↔
      LinearMap.ker
        (fderiv ℝ (P.kktSelectionPiece τ p) z :
          KKTVar K n m1 m2 →ₗ[ℝ] KKTCodomain K n m1 m2) = ⊥ := by
  classical
  have hrow1 : ∀ (col : Assumption1ColIdx K n m1 m2 p → ℝ) (c₀ : MPECVarIdx K n m1 m2),
      (P.assumption1Matrix z p *ᵥ col) (.inl c₀) =
        -((compactMatR K n m1 m2)ᵀ *ᵥ fun j ↦
            if h : p.1 j = true then col (.inr (.inl ⟨j, h⟩)) else 0) c₀ -
          ((P.compactMatP)ᵀ *ᵥ fun i ↦
            if h : p.2.1 i = true then col (.inr (.inr (.inl ⟨i, h⟩))) else 0) c₀ -
          ((compactMatQ K n m1 m2)ᵀ *ᵥ fun i ↦
            if h : p.2.2.1 i = true then col (.inr (.inr (.inr (.inl ⟨i, h⟩)))) else 0) c₀ +
          ∑ i : MPECCompIdx K n m1 m2,
            ((if h : p.2.2.2 i = true then
                col (.inr (.inr (.inr (.inr (.inl ⟨i, h⟩))))) else 0) *
              (P.toCompactMPEC.compH i z.1 * P.compactMatP i c₀ +
                P.toCompactMPEC.compG i z.1 * compactMatQ K n m1 m2 i c₀) +
            z.2.2.2.2.1 i *
              ((compactMatQ K n m1 m2 i ⬝ᵥ fun c₁ ↦ col (.inl c₁)) * P.compactMatP i c₀ +
                (P.compactMatP i ⬝ᵥ fun c₁ ↦ col (.inl c₁)) * compactMatQ K n m1 m2 i c₀)) := by
    intro col c₀
    simp only [Matrix.mulVec, dotProduct, assumption1Matrix, Matrix.of_apply, Fintype.sum_sum_type]
    have s0 : (∑ i : {i : MPECCompIdx K n m1 m2 // p.2.2.2 i = false},
        (0 : ℝ) * col (.inr (.inr (.inr (.inr (.inr i)))))) = 0 := by simp
    have sh : (∑ c₁ : MPECVarIdx K n m1 m2,
        (∑ i : MPECCompIdx K n m1 m2,
          z.2.2.2.2.1 i * (P.compactMatP i c₀ * compactMatQ K n m1 m2 i c₁ +
            compactMatQ K n m1 m2 i c₀ * P.compactMatP i c₁)) * col (.inl c₁)) =
        ∑ i : MPECCompIdx K n m1 m2,
          z.2.2.2.2.1 i *
            ((∑ c₁, compactMatQ K n m1 m2 i c₁ * col (.inl c₁)) * P.compactMatP i c₀ +
              (∑ c₁, P.compactMatP i c₁ * col (.inl c₁)) * compactMatQ K n m1 m2 i c₀) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c₁ _ ↦ by ring
    have sr : (∑ j : {j : MPECIneqIdx n // p.1 j = true},
        -compactMatR K n m1 m2 j.1 c₀ * col (.inr (.inl j))) =
        -((compactMatR K n m1 m2)ᵀ *ᵥ fun j ↦
          if h : p.1 j = true then col (.inr (.inl ⟨j, h⟩)) else 0) c₀ := by
      rw [sum_subtype_ite p.1 (fun j ↦ -compactMatR K n m1 m2 j c₀) (fun j ↦ col (.inr (.inl j)))]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have sp : (∑ i : {i : MPECCompIdx K n m1 m2 // p.2.1 i = true},
        -P.compactMatP i.1 c₀ * col (.inr (.inr (.inl i)))) =
        -((P.compactMatP)ᵀ *ᵥ fun i ↦
          if h : p.2.1 i = true then col (.inr (.inr (.inl ⟨i, h⟩))) else 0) c₀ := by
      rw [sum_subtype_ite p.2.1 (fun i ↦ -P.compactMatP i c₀)
        (fun i ↦ col (.inr (.inr (.inl i))))]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have sq : (∑ i : {i : MPECCompIdx K n m1 m2 // p.2.2.1 i = true},
        -compactMatQ K n m1 m2 i.1 c₀ * col (.inr (.inr (.inr (.inl i))))) =
        -((compactMatQ K n m1 m2)ᵀ *ᵥ fun i ↦
          if h : p.2.2.1 i = true then col (.inr (.inr (.inr (.inl ⟨i, h⟩)))) else 0) c₀ := by
      rw [sum_subtype_ite p.2.2.1 (fun i ↦ -compactMatQ K n m1 m2 i c₀)
        (fun i ↦ col (.inr (.inr (.inr (.inl i)))))]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have sgh : (∑ i : {i : MPECCompIdx K n m1 m2 // p.2.2.2 i = true},
        (P.toCompactMPEC.compH i.1 z.1 * P.compactMatP i.1 c₀ +
          P.toCompactMPEC.compG i.1 z.1 * compactMatQ K n m1 m2 i.1 c₀) *
          col (.inr (.inr (.inr (.inr (.inl i)))))) =
        ∑ i : MPECCompIdx K n m1 m2,
          (if h : p.2.2.2 i = true then col (.inr (.inr (.inr (.inr (.inl ⟨i, h⟩))))) else 0) *
            (P.toCompactMPEC.compH i z.1 * P.compactMatP i c₀ +
              P.toCompactMPEC.compG i z.1 * compactMatQ K n m1 m2 i c₀) := by
      rw [sum_subtype_ite p.2.2.2
        (fun i ↦ P.toCompactMPEC.compH i z.1 * P.compactMatP i c₀ +
          P.toCompactMPEC.compG i z.1 * compactMatQ K n m1 m2 i c₀)
        (fun i ↦ col (.inr (.inr (.inr (.inr (.inl i))))))]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [s0, add_zero, sh, sr, sp, sq, sgh]
    simp only [sub_eq_add_neg, add_assoc]
    rw [add_comm (∑ i : MPECCompIdx K n m1 m2, z.2.2.2.2.1 i * _)]
    simp only [add_assoc]
    congr 1; congr 1; congr 1
    rw [← Finset.sum_add_distrib]
  have hbridge : ∀ (col : Assumption1ColIdx K n m1 m2 p → ℝ) (δz : KKTVar K n m1 m2),
      (∀ c, col (.inl c) = δz.1 c) →
      (∀ j : {j // p.1 j = true}, col (.inr (.inl j)) = δz.2.1 j.1) →
      (∀ i : {i // p.2.1 i = true}, col (.inr (.inr (.inl i))) = δz.2.2.1 i.1) →
      (∀ i : {i // p.2.2.1 i = true}, col (.inr (.inr (.inr (.inl i)))) = δz.2.2.2.1 i.1) →
      (∀ i : {i // p.2.2.2 i = true},
        col (.inr (.inr (.inr (.inr (.inl i))))) = δz.2.2.2.2.1 i.1) →
      (∀ j, p.1 j = false → δz.2.1 j = 0) →
      (∀ i, p.2.1 i = false → δz.2.2.1 i = 0) →
      (∀ i, p.2.2.1 i = false → δz.2.2.2.1 i = 0) →
      (∀ i, p.2.2.2 i = false → δz.2.2.2.2.1 i = 0) →
      ∀ c₀ : MPECVarIdx K n m1 m2,
        (-(compactMatR K n m1 m2)ᵀ *ᵥ δz.2.1 - (P.compactMatP)ᵀ *ᵥ δz.2.2.1 -
            (compactMatQ K n m1 m2)ᵀ *ᵥ δz.2.2.2.1 +
            ∑ i : MPECCompIdx K n m1 m2,
              (δz.2.2.2.2.1 i •
                  (P.toCompactMPEC.compH i z.1 • P.compactMatP i +
                    P.toCompactMPEC.compG i z.1 • compactMatQ K n m1 m2 i) +
                z.2.2.2.2.1 i •
                  ((compactMatQ K n m1 m2 i ⬝ᵥ δz.1) • P.compactMatP i +
                    (P.compactMatP i ⬝ᵥ δz.1) • compactMatQ K n m1 m2 i))) c₀ =
          (P.assumption1Matrix z p *ᵥ col) (.inl c₀) := by
    intro col δz hc1 hc2 hc3 hc4 hc5 h3f h4f h5f h6f c₀
    have e1 : (fun c₁ ↦ col (.inl c₁)) = δz.1 := funext hc1
    have e3 : (fun j ↦ if h : p.1 j = true then col (.inr (.inl ⟨j, h⟩)) else 0) = δz.2.1 :=
      funext fun j ↦ by
        split_ifs with h
        · exact hc2 ⟨j, h⟩
        · exact (h3f j (Bool.eq_false_iff.mpr h)).symm
    have e4 : (fun i ↦ if h : p.2.1 i = true then col (.inr (.inr (.inl ⟨i, h⟩))) else 0) =
        δz.2.2.1 :=
      funext fun i ↦ by
        split_ifs with h
        · exact hc3 ⟨i, h⟩
        · exact (h4f i (Bool.eq_false_iff.mpr h)).symm
    have e5 : (fun i ↦
        if h : p.2.2.1 i = true then col (.inr (.inr (.inr (.inl ⟨i, h⟩)))) else 0) =
        δz.2.2.2.1 :=
      funext fun i ↦ by
        split_ifs with h
        · exact hc4 ⟨i, h⟩
        · exact (h5f i (Bool.eq_false_iff.mpr h)).symm
    have e6 : ∀ i,
        (if h : p.2.2.2 i = true then col (.inr (.inr (.inr (.inr (.inl ⟨i, h⟩))))) else 0) =
          δz.2.2.2.2.1 i := fun i ↦ by
      split_ifs with h
      · exact hc5 ⟨i, h⟩
      · exact (h6f i (Bool.eq_false_iff.mpr h)).symm
    rw [hrow1 col c₀, e1, e3, e4, e5]
    simp only [Matrix.neg_mulVec, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [e6 i]
  rw [LinearMap.ker_eq_bot']
  constructor
  · intro hmul δz hδz
    change fderiv ℝ (P.kktSelectionPiece τ p) z δz = 0 at hδz
    rw [P.fderiv_kktSelectionPiece_apply] at hδz
    have h1 : ((-(compactMatR K n m1 m2)ᵀ *ᵥ δz.2.1 - (P.compactMatP)ᵀ *ᵥ δz.2.2.1 -
        (compactMatQ K n m1 m2)ᵀ *ᵥ δz.2.2.2.1 +
        ∑ i : MPECCompIdx K n m1 m2,
          (δz.2.2.2.2.1 i •
              (P.toCompactMPEC.compH i z.1 • P.compactMatP i +
                P.toCompactMPEC.compG i z.1 • compactMatQ K n m1 m2 i) +
            z.2.2.2.2.1 i •
              ((compactMatQ K n m1 m2 i ⬝ᵥ δz.1) • P.compactMatP i +
                (P.compactMatP i ⬝ᵥ δz.1) • compactMatQ K n m1 m2 i)))) = 0 :=
      congrArg Prod.fst hδz
    have h2 : ∀ i, δz.2.2.2.2.2 i +
        (P.toCompactMPEC.compH i z.1 * (P.compactMatP i ⬝ᵥ δz.1) +
          P.toCompactMPEC.compG i z.1 * (compactMatQ K n m1 m2 i ⬝ᵥ δz.1)) = 0 := fun i ↦
      congrFun (congrArg (fun y ↦ y.2.1) hδz) i
    have h3 : ∀ j, (if p.1 j then compactMatR K n m1 m2 j ⬝ᵥ δz.1 else δz.2.1 j) = 0 :=
      fun j ↦ congrFun (congrArg (fun y ↦ y.2.2.1) hδz) j
    have h4 : ∀ i, (if p.2.1 i then P.compactMatP i ⬝ᵥ δz.1 else δz.2.2.1 i) = 0 :=
      fun i ↦ congrFun (congrArg (fun y ↦ y.2.2.2.1) hδz) i
    have h5 : ∀ i, (if p.2.2.1 i then compactMatQ K n m1 m2 i ⬝ᵥ δz.1 else δz.2.2.2.1 i) = 0 :=
      fun i ↦ congrFun (congrArg (fun y ↦ y.2.2.2.2.1) hδz) i
    have h6 : ∀ i, (if p.2.2.2 i then δz.2.2.2.2.2 i else δz.2.2.2.2.1 i) = 0 :=
      fun i ↦ congrFun (congrArg (fun y ↦ y.2.2.2.2.2) hδz) i
    have h3f : ∀ j, p.1 j = false → δz.2.1 j = 0 := fun j hj ↦ by simpa [hj] using h3 j
    have h4f : ∀ i, p.2.1 i = false → δz.2.2.1 i = 0 := fun i hi ↦ by simpa [hi] using h4 i
    have h5f : ∀ i, p.2.2.1 i = false → δz.2.2.2.1 i = 0 := fun i hi ↦ by simpa [hi] using h5 i
    have h6f : ∀ i, p.2.2.2 i = false → δz.2.2.2.2.1 i = 0 := fun i hi ↦ by simpa [hi] using h6 i
    have h6t : ∀ i, p.2.2.2 i = true → δz.2.2.2.2.2 i = 0 := fun i hi ↦ by simpa [hi] using h6 i
    let col : Assumption1ColIdx K n m1 m2 p → ℝ
      | .inl c₁ => δz.1 c₁
      | .inr (.inl j) => δz.2.1 j.1
      | .inr (.inr (.inl i)) => δz.2.2.1 i.1
      | .inr (.inr (.inr (.inl i))) => δz.2.2.2.1 i.1
      | .inr (.inr (.inr (.inr (.inl i)))) => δz.2.2.2.2.1 i.1
      | .inr (.inr (.inr (.inr (.inr i)))) => δz.2.2.2.2.2 i.1
    have hcol0 : P.assumption1Matrix z p *ᵥ col = 0 := by
      ext r
      rcases r with c₀ | i | j | i | i
      · rw [Pi.zero_apply, ← hbridge col δz (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
          (fun _ ↦ rfl) (fun _ ↦ rfl) h3f h4f h5f h6f c₀]
        exact congr_fun h1 c₀
      · simp only [Matrix.mulVec, dotProduct, assumption1Matrix, Matrix.of_apply,
          Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, zero_add, Pi.zero_apply]
        have h6' : (∑ i' : {i' : MPECCompIdx K n m1 m2 // p.2.2.2 i' = false},
            (if i = i'.1 then (1 : ℝ) else 0) * δz.2.2.2.2.2 i'.1) = δz.2.2.2.2.2 i := by
          by_cases hi : p.2.2.2 i = false
          · rw [Finset.sum_eq_single ⟨i, hi⟩]
            · simp
            · intro i' _ hne; have hne' : i ≠ i'.1 := fun e ↦ hne (Subtype.ext e.symm); simp [hne']
            · intro hn; exact absurd (Finset.mem_univ _) hn
          · rw [h6t i (Bool.not_eq_false _ |>.mp hi)]
            exact Finset.sum_eq_zero fun i' _ ↦ by
              have hne : i ≠ i'.1 := fun e ↦ hi (e ▸ i'.2)
              simp [hne]
        change (∑ c₁, (P.toCompactMPEC.compH i z.1 * P.compactMatP i c₁ +
            P.toCompactMPEC.compG i z.1 * compactMatQ K n m1 m2 i c₁) * δz.1 c₁) +
          ∑ i' : {i' : MPECCompIdx K n m1 m2 // p.2.2.2 i' = false},
            (if i = i'.1 then 1 else 0) * δz.2.2.2.2.2 i'.1 = 0
        rw [h6', ← h2 i]
        simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun c₁ _ ↦ by ring
      · simp only [Matrix.mulVec, dotProduct, assumption1Matrix, Matrix.of_apply,
          Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, add_zero, Pi.zero_apply]
        have h3j := h3 j.1
        simp only [j.2, ↓reduceIte, dotProduct] at h3j
        exact h3j
      · simp only [Matrix.mulVec, dotProduct, assumption1Matrix, Matrix.of_apply,
          Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, add_zero, Pi.zero_apply]
        have h4i := h4 i.1
        simp only [i.2, ↓reduceIte, dotProduct] at h4i
        exact h4i
      · simp only [Matrix.mulVec, dotProduct, assumption1Matrix, Matrix.of_apply,
          Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, add_zero, Pi.zero_apply]
        have h5i := h5 i.1
        simp only [i.2, ↓reduceIte, dotProduct] at h5i
        exact h5i
    have hc := hmul col hcol0
    refine Prod.ext (funext fun c ↦ congr_fun hc (.inl c)) (Prod.ext (funext fun j ↦ ?_)
      (Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_)
        (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)))))
    · by_cases hj : p.1 j = true
      · exact congr_fun hc (.inr (.inl ⟨j, hj⟩))
      · exact h3f j (Bool.eq_false_iff.mpr hj)
    · by_cases hi : p.2.1 i = true
      · exact congr_fun hc (.inr (.inr (.inl ⟨i, hi⟩)))
      · exact h4f i (Bool.eq_false_iff.mpr hi)
    · by_cases hi : p.2.2.1 i = true
      · exact congr_fun hc (.inr (.inr (.inr (.inl ⟨i, hi⟩))))
      · exact h5f i (Bool.eq_false_iff.mpr hi)
    · by_cases hi : p.2.2.2 i = true
      · exact congr_fun hc (.inr (.inr (.inr (.inr (.inl ⟨i, hi⟩)))))
      · exact h6f i (Bool.eq_false_iff.mpr hi)
    · by_cases hi : p.2.2.2 i = false
      · exact congr_fun hc (.inr (.inr (.inr (.inr (.inr ⟨i, hi⟩)))))
      · exact h6t i (Bool.not_eq_false _ |>.mp hi)
  · intro hker col hcol0
    let δz : KKTVar K n m1 m2 :=
      (fun c ↦ col (.inl c),
       fun j ↦ if h : p.1 j = true then col (.inr (.inl ⟨j, h⟩)) else 0,
       fun i ↦ if h : p.2.1 i = true then col (.inr (.inr (.inl ⟨i, h⟩))) else 0,
       fun i ↦ if h : p.2.2.1 i = true then col (.inr (.inr (.inr (.inl ⟨i, h⟩)))) else 0,
       fun i ↦ if h : p.2.2.2 i = true then col (.inr (.inr (.inr (.inr (.inl ⟨i, h⟩))))) else 0,
       fun i ↦ if h : p.2.2.2 i = false then col (.inr (.inr (.inr (.inr (.inr ⟨i, h⟩))))) else 0)
    have hδz : fderiv ℝ (P.kktSelectionPiece τ p) z δz = 0 := by
      rw [P.fderiv_kktSelectionPiece_apply]
      refine Prod.ext (funext fun c₀ ↦ ?_) (Prod.ext (funext fun i ↦ ?_)
        (Prod.ext (funext fun j ↦ ?_) (Prod.ext (funext fun i ↦ ?_)
          (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)))))
      · change _ = (0 : ℝ)
        dsimp only
        rw [hbridge col δz (fun _ ↦ rfl)
          (fun j ↦ by dsimp only [δz]; simp [j.2])
          (fun i ↦ by dsimp only [δz]; simp [i.2])
          (fun i ↦ by dsimp only [δz]; simp [i.2])
          (fun i ↦ by dsimp only [δz]; simp [i.2])
          (fun j hj ↦ by dsimp only [δz]; simp [hj])
          (fun i hi ↦ by dsimp only [δz]; simp [hi])
          (fun i hi ↦ by dsimp only [δz]; simp [hi])
          (fun i hi ↦ by dsimp only [δz]; simp [hi]) c₀]
        exact congr_fun hcol0 (.inl c₀)
      · change _ = (0 : ℝ)
        have hr := congr_fun hcol0 (.inr (.inl i))
        simp only [Matrix.mulVec, dotProduct, assumption1Matrix, Matrix.of_apply,
          Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, zero_add, Pi.zero_apply] at hr
        have h6' : (∑ i' : {i' : MPECCompIdx K n m1 m2 // p.2.2.2 i' = false},
            (if i = i'.1 then (1 : ℝ) else 0) * col (.inr (.inr (.inr (.inr (.inr i')))))) =
            δz.2.2.2.2.2 i := by
          dsimp only [δz]; split_ifs with hi
          · rw [Finset.sum_eq_single ⟨i, hi⟩]
            · simp
            · intro i' _ hne; have hne' : i ≠ i'.1 := fun e ↦ hne (Subtype.ext e.symm); simp [hne']
            · intro hn; exact absurd (Finset.mem_univ _) hn
          · exact Finset.sum_eq_zero fun i' _ ↦ by
              have hne : i ≠ i'.1 := fun e ↦ hi (e ▸ i'.2); simp [hne]
        calc δz.2.2.2.2.2 i +
              (P.toCompactMPEC.compH i z.1 * (P.compactMatP i ⬝ᵥ δz.1) +
                P.toCompactMPEC.compG i z.1 * (compactMatQ K n m1 m2 i ⬝ᵥ δz.1))
            = (∑ c₁, (P.toCompactMPEC.compH i z.1 * P.compactMatP i c₁ +
                  P.toCompactMPEC.compG i z.1 * compactMatQ K n m1 m2 i c₁) * col (.inl c₁)) +
                ∑ i' : {i' : MPECCompIdx K n m1 m2 // p.2.2.2 i' = false},
                  (if i = i'.1 then (1 : ℝ) else 0) *
                    col (.inr (.inr (.inr (.inr (.inr i'))))) := by
              rw [h6']
              simp only [δz, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
              rw [add_comm]
              congr 1
              refine Finset.sum_congr rfl fun c₁ _ ↦ by ring
          _ = 0 := hr
      · change _ = (0 : ℝ)
        dsimp only [δz]; split_ifs with hj
        · have hr := congr_fun hcol0 (.inr (.inr (.inl ⟨j, hj⟩)))
          simp only [Matrix.mulVec, dotProduct, assumption1Matrix, Matrix.of_apply,
            Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, add_zero, Pi.zero_apply] at hr
          exact hr
        · rfl
      · change _ = (0 : ℝ)
        dsimp only [δz]; split_ifs with hi
        · have hr := congr_fun hcol0 (.inr (.inr (.inr (.inl ⟨i, hi⟩))))
          simp only [Matrix.mulVec, dotProduct, assumption1Matrix, Matrix.of_apply,
            Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, add_zero, Pi.zero_apply] at hr
          exact hr
        · rfl
      · change _ = (0 : ℝ)
        dsimp only [δz]; split_ifs with hi
        · have hr := congr_fun hcol0 (.inr (.inr (.inr (.inr ⟨i, hi⟩))))
          simp only [Matrix.mulVec, dotProduct, assumption1Matrix, Matrix.of_apply,
            Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, add_zero, Pi.zero_apply] at hr
          exact hr
        · rfl
      · change _ = (0 : ℝ)
        dsimp only [δz]; by_cases hi : p.2.2.2 i = true <;> simp [hi]
    have hδz0 := hker δz hδz
    ext c
    rcases c with c | ⟨j, hj⟩ | ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
    · exact congrFun (congrArg Prod.fst hδz0) c
    · have h := congrFun (congrArg (fun y ↦ y.2.1) hδz0) j; simpa [δz, hj] using h
    · have h := congrFun (congrArg (fun y ↦ y.2.2.1) hδz0) i; simpa [δz, hi] using h
    · have h := congrFun (congrArg (fun y ↦ y.2.2.2.1) hδz0) i; simpa [δz, hi] using h
    · have h := congrFun (congrArg (fun y ↦ y.2.2.2.2.1) hδz0) i; simpa [δz, hi] using h
    · have h := congrFun (congrArg (fun y ↦ y.2.2.2.2.2) hδz0) i; simpa [δz, hi] using h

private lemma square_mulVec_injective_iff_linearIndependent_rows {R C : Type*} [Fintype R]
    [Fintype C] (hcard : Fintype.card R = Fintype.card C) (M : Matrix R C ℝ) :
    (∀ col : C → ℝ, M *ᵥ col = 0 → col = 0) ↔ LinearIndependent ℝ M := by
  classical
  have hfin : Module.finrank ℝ (C → ℝ) = Module.finrank ℝ (R → ℝ) := by
    simp only [Module.finrank_pi, hcard]
  have hker_lin : (∀ col : C → ℝ, M *ᵥ col = 0 → col = 0) ↔
      LinearMap.ker M.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']; rfl
  have hrow_lin : LinearIndependent ℝ M ↔ LinearMap.ker Mᵀ.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    refine ⟨fun h g hg ↦ funext (Fintype.linearIndependent_iff.mp h g ?_),
      fun h ↦ Fintype.linearIndependent_iff.mpr fun g hg ↦ congr_fun (h g ?_)⟩
    · ext c
      have hcg := congr_fun hg c
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Pi.zero_apply] at hcg
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hcg]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    · ext c
      have hcg := congr_fun hg c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcg
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Pi.zero_apply]
      rw [← hcg]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hker_lin, hrow_lin]
  constructor
  · intro hker
    rw [LinearMap.ker_eq_bot']
    intro g hg
    have hsurj : LinearMap.range M.mulVecLin = ⊤ := by
      rw [LinearMap.range_eq_top, ← LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin,
        ← LinearMap.ker_eq_bot]
      exact hker
    obtain ⟨c, hc⟩ := LinearMap.range_eq_top.mp hsurj g
    have hdot : g ⬝ᵥ g = 0 := by
      calc g ⬝ᵥ g = g ⬝ᵥ (M *ᵥ c) := by rw [← hc]; rfl
        _ = (Mᵀ *ᵥ g) ⬝ᵥ c := by
          simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum,
            Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := by rw [show Mᵀ *ᵥ g = 0 from hg, zero_dotProduct]
    exact dotProduct_self_eq_zero.mp hdot
  · intro hker
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have hsurj : LinearMap.range Mᵀ.mulVecLin = ⊤ := by
      rw [LinearMap.range_eq_top,
        ← LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin.symm,
        ← LinearMap.ker_eq_bot]
      exact hker
    obtain ⟨r, hr⟩ := LinearMap.range_eq_top.mp hsurj c
    have hdot : c ⬝ᵥ c = 0 := by
      calc c ⬝ᵥ c = (Mᵀ *ᵥ r) ⬝ᵥ c := by rw [← hr]; rfl
        _ = r ⬝ᵥ (M *ᵥ c) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum,
            Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := by rw [show M *ᵥ c = 0 from hc, dotProduct_zero]
    exact dotProduct_self_eq_zero.mp hdot

/-- Trivial kernel of the active-selection piece derivative `fderiv ℝ (P.kktSelectionPiece τ p) z`
is equivalent to row linear independence (full row rank) of `P.assumption1Matrix z p`. -/
theorem ker_fderiv_kktSelectionPiece_iff_linearIndependent_rows (P : SVCProblem K n m1 m2)
    (τ : ℝ) (p : SelectionMask K n m1 m2) (z : KKTVar K n m1 m2) :
    LinearMap.ker
        (fderiv ℝ (P.kktSelectionPiece τ p) z :
          KKTVar K n m1 m2 →ₗ[ℝ] KKTCodomain K n m1 m2) = ⊥ ↔
      LinearIndependent ℝ (P.assumption1Matrix z p) := by
  classical
  rw [← P.assumption1Matrix_mulVec_eq_zero_iff τ p z,
    square_mulVec_injective_iff_linearIndependent_rows
      (card_assumption1RowIdx_eq_colIdx K n m1 m2 p)]

/-- Full-rank active-selection Jacobian condition `P.SatisfiesAssumption1 τ zStar` is equivalent
to literal full row rank (`LinearIndependent ℝ`) of `P.assumption1Matrix zStar p` across every
active selection mask `p`. -/
theorem satisfiesAssumption1_iff_linearIndependent_assumption1Matrix
    (P : SVCProblem K n m1 m2) (τ : ℝ) (zStar : KKTVar K n m1 m2) :
    P.SatisfiesAssumption1 τ zStar ↔
      ∀ p ∈ activeSelection (P.kktSystemF τ) (P.kktSelectionPiece τ) zStar,
        LinearIndependent ℝ (P.assumption1Matrix zStar p) :=
  forall₂_congr fun p _ ↦ P.ker_fderiv_kktSelectionPiece_iff_linearIndependent_rows τ p zStar

/-- **Local Q-quadratic convergence of the `GRLPN` inner loop**:
around any KKT solution `zStar ∈ P.omegaTilde` with `P.kktSystemF τ zStar = 0` satisfying
`P.SatisfiesAssumption1 τ zStar`, there exist `r > 0` and `C > 0` such that every infinite
LP-Newton trajectory starting in `Metric.ball zStar r` accepts unit steps `m k = 0` for all `k`
and converges Q-quadratically (hence Q-superlinearly) to `zStar`. -/
theorem tendsto_inner_grlpn_quadratic (P : SVCProblem K n m1 m2) {τ σ₁ θ : ℝ}
    {zStar : KKTVar K n m1 m2}
    (hzStar : zStar ∈ P.omegaTilde) (hFzStar : P.kktSystemF τ zStar = 0)
    (hassum : P.SatisfiesAssumption1 τ zStar)
    (hσ₁ : 0 < σ₁) (hσ₁_lt : σ₁ < 1) :
    ∃ r > 0, ∃ C > 0,
      ∀ {z : ℕ → KKTVar K n m1 m2} {p : ℕ → SelectionMask K n m1 m2}
        {η : ℕ → ℝ} {d : ℕ → KKTVar K n m1 m2} {m : ℕ → ℕ},
        IsLPNewtonTrajectory (P.kktSystemF τ) (P.kktSelectionPiece τ) P.omegaTilde σ₁ θ
          z p η d m →
        z 0 ∈ Metric.ball zStar r →
          Tendsto z atTop (𝓝 zStar) ∧ ConvergesQSuperlinearlyTo z zStar ∧
            (∀ k, m k = 0) ∧ (∀ k, ‖z (k + 1) - zStar‖ ≤ C * ‖z k - zStar‖ ^ 2) :=
  tendsto_lpNewton_quadratic_of_contDiffAt hzStar hFzStar
    (fun z _ ↦ P.exists_activeSelection_kktSystemF τ z)
    (P.continuous_kktSystemF τ).continuousAt
    (fun p ↦ (P.contDiff_kktSelectionPiece τ p).continuous.continuousAt)
    (fun p _ ↦ ((P.contDiff_kktSelectionPiece τ p).of_le le_top).contDiffAt)
    hassum hσ₁ hσ₁_lt

/-- Closed-ball variant of `SVCProblem.tendsto_inner_grlpn_quadratic` for initial iterates
`z 0 ∈ Metric.closedBall zStar r`. -/
theorem tendsto_inner_grlpn_quadratic_closedBall (P : SVCProblem K n m1 m2) {τ σ₁ θ : ℝ}
    {zStar : KKTVar K n m1 m2}
    (hzStar : zStar ∈ P.omegaTilde) (hFzStar : P.kktSystemF τ zStar = 0)
    (hassum : P.SatisfiesAssumption1 τ zStar)
    (hσ₁ : 0 < σ₁) (hσ₁_lt : σ₁ < 1) :
    ∃ r > 0, ∃ C > 0,
      ∀ {z : ℕ → KKTVar K n m1 m2} {p : ℕ → SelectionMask K n m1 m2}
        {η : ℕ → ℝ} {d : ℕ → KKTVar K n m1 m2} {m : ℕ → ℕ},
        IsLPNewtonTrajectory (P.kktSystemF τ) (P.kktSelectionPiece τ) P.omegaTilde σ₁ θ
          z p η d m →
        z 0 ∈ Metric.closedBall zStar r →
          Tendsto z atTop (𝓝 zStar) ∧ ConvergesQSuperlinearlyTo z zStar ∧
            (∀ k, m k = 0) ∧ (∀ k, ‖z (k + 1) - zStar‖ ≤ C * ‖z k - zStar‖ ^ 2) := by
  obtain ⟨r₀, hr₀, C, hC, hconv⟩ :=
    P.tendsto_inner_grlpn_quadratic (θ := θ) hzStar hFzStar hassum hσ₁ hσ₁_lt
  refine ⟨r₀ / 2, half_pos hr₀, C, hC, fun htraj hz0 ↦ hconv htraj ?_⟩
  exact Metric.closedBall_subset_ball (half_lt_self hr₀) hz0

end SVCProblem

end LocalConvergence

/-! ### 2. Global Relaxation-Based LP-Newton (`GRLPN`) and Stopping Criteria -/

section GRLPNAlgorithm

/-- Outer relaxation stopping criterion `τ ≤ τMin`. -/
def OuterStopping (τ τMin : ℝ) : Prop := τ ≤ τMin

lemma outerStopping_def (τ τMin : ℝ) : OuterStopping τ τMin = (τ ≤ τMin) := rfl

@[simp, grind =]
lemma outerStopping_iff {τ τMin : ℝ} : OuterStopping τ τMin ↔ τ ≤ τMin := Iff.rfl

/-- For any initial relaxation parameter `τ₀`, positive threshold `τMin > 0`, and geometric
reduction factor `σ₂ ∈ (0, 1)`, the outer loop reaches `OuterStopping` in finitely many steps. -/
theorem exists_outerStopping_step {τ₀ τMin σ₂ : ℝ} (hτMin : 0 < τMin)
    (hσ₂_pos : 0 < σ₂) (hσ₂_lt : σ₂ < 1) :
    ∃ K : ℕ, OuterStopping (σ₂ ^ K * τ₀) τMin ∧
      ∀ k < K, ¬ OuterStopping (σ₂ ^ k * τ₀) τMin := by
  classical
  have hlim : Tendsto (fun k : ℕ ↦ σ₂ ^ k * τ₀) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hσ₂_pos.le hσ₂_lt).mul_const τ₀
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hτMin))
  have hex : ∃ k : ℕ, OuterStopping (σ₂ ^ k * τ₀) τMin := ⟨N, (hN N le_rfl).le⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun k hk ↦ Nat.find_min hex hk⟩

namespace SVCProblem

variable {K n m1 m2 : ℕ}

/-- Exact inner stopping criterion `‖F_τ(z)‖ = 0 ∨ Δ = 0`. -/
def InnerStoppingExact (P : SVCProblem K n m1 m2) (τ : ℝ) (z : KKTVar K n m1 m2) (η : ℝ) :
    Prop :=
  ‖P.kktSystemF τ z‖ = 0 ∨ lpNewtonDelta (P.kktSystemF τ) z η = 0

lemma innerStoppingExact_def (P : SVCProblem K n m1 m2) (τ : ℝ) (z : KKTVar K n m1 m2)
    (η : ℝ) :
    P.InnerStoppingExact τ z η =
      (‖P.kktSystemF τ z‖ = 0 ∨ lpNewtonDelta (P.kktSystemF τ) z η = 0) := rfl

@[simp, grind =]
lemma innerStoppingExact_iff {P : SVCProblem K n m1 m2} {τ : ℝ} {z : KKTVar K n m1 m2} {η : ℝ} :
    P.InnerStoppingExact τ z η ↔
      ‖P.kktSystemF τ z‖ = 0 ∨ lpNewtonDelta (P.kktSystemF τ) z η = 0 := Iff.rfl

/-- Algebraic characterization of `P.InnerStoppingExact`: either `z` solves `F_τ(z) = 0` or the
LP-Newton multiplier reaches `η * ‖F_τ(z)‖ = 1`. -/
theorem innerStoppingExact_iff_eq_zero_or_mul_norm_eq_one (P : SVCProblem K n m1 m2) (τ : ℝ)
    (z : KKTVar K n m1 m2) (η : ℝ) :
    P.InnerStoppingExact τ z η ↔
      P.kktSystemF τ z = 0 ∨ η * ‖P.kktSystemF τ z‖ = 1 := by
  rw [innerStoppingExact_iff, lpNewtonDelta_def, neg_eq_zero, mul_eq_zero, norm_eq_zero,
    sub_eq_zero]
  refine ⟨?_, ?_⟩
  · rintro (h0 | h0 | h1) <;> [exact Or.inl h0; exact Or.inl h0; exact Or.inr h1.symm]
  · rintro (h0 | h1) <;> [exact Or.inl h0; exact Or.inr (Or.inr h1.symm)]

/-- Practical inexact inner stopping criterion `‖F_τ(z)‖ ≤ ε`. -/
def InnerStoppingInexact (P : SVCProblem K n m1 m2) (τ ε : ℝ) (z : KKTVar K n m1 m2) : Prop :=
  ‖P.kktSystemF τ z‖ ≤ ε

lemma innerStoppingInexact_def (P : SVCProblem K n m1 m2) (τ ε : ℝ) (z : KKTVar K n m1 m2) :
    P.InnerStoppingInexact τ ε z = (‖P.kktSystemF τ z‖ ≤ ε) := rfl

@[simp, grind =]
lemma innerStoppingInexact_iff {P : SVCProblem K n m1 m2} {τ ε : ℝ} {z : KKTVar K n m1 m2} :
    P.InnerStoppingInexact τ ε z ↔ ‖P.kktSystemF τ z‖ ≤ ε := Iff.rfl

/-- `P.gradVLagrangian` coincides identically with `P.scholtesLagrangianGrad`. -/
lemma gradVLagrangian_eq_scholtesLagrangianGrad (P : SVCProblem K n m1 m2)
    (v : MPECVar K n m1 m2) (lamG : MPECIneqIdx n → ℝ)
    (lamGcomp lamHcomp lamGH : MPECCompIdx K n m1 m2 → ℝ) :
    P.gradVLagrangian v lamG lamGcomp lamHcomp lamGH =
      P.scholtesLagrangianGrad v lamG lamGcomp lamHcomp lamGH := by
  ext c
  rw [gradVLagrangian_def, scholtesLagrangianGrad_def]
  simp only [Pi.add_apply, Pi.sub_apply, Matrix.mulVec, Matrix.transpose_apply, dotProduct,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Inner-loop inexact stopping (`z ∈ P.omegaTilde` and `P.InnerStoppingInexact τ ε z`) directly
supplies `P.IsInexactScholtesKKT τ ε` as required by Theorem 4 (`\ref{thrm5}`). -/
theorem innerStoppingInexact_implies_isInexactScholtesKKT (P : SVCProblem K n m1 m2)
    {τ ε : ℝ} {z : KKTVar K n m1 m2} (hz : z ∈ P.omegaTilde)
    (hstop : P.InnerStoppingInexact τ ε z) :
    P.IsInexactScholtesKKT τ ε z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2 := by
  rw [innerStoppingInexact_iff, kktSystemF_def] at hstop
  have h1 : ‖(P.gradVLagrangian z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1)‖ ≤ ε :=
    (le_max_left _ _).trans hstop
  have h23456 : ‖((fun i ↦ z.2.2.2.2.2 i +
      P.toCompactMPEC.compG i z.1 * P.toCompactMPEC.compH i z.1 - τ),
      fun j ↦ min (z.2.1 j) (P.toCompactMPEC.ineqCon j z.1),
      fun i ↦ min (z.2.2.1 i) (P.toCompactMPEC.compG i z.1),
      fun i ↦ min (z.2.2.2.1 i) (P.toCompactMPEC.compH i z.1),
      fun i ↦ min (z.2.2.2.2.1 i) (z.2.2.2.2.2 i))‖ ≤ ε :=
    (le_max_right _ _).trans hstop
  have h2 : ∀ i, |z.2.2.2.2.2 i -
      (τ - P.toCompactMPEC.compG i z.1 * P.toCompactMPEC.compH i z.1)| ≤ ε := fun i ↦ by
    have hi := ((norm_le_pi_norm _ i).trans (le_max_left _ _)).trans h23456
    simpa [Real.norm_eq_abs, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hi
  have h3 : ∀ j, min (z.2.1 j) (P.toCompactMPEC.ineqCon j z.1) ≤ ε := fun j ↦
    (le_abs_self _).trans (((norm_le_pi_norm _ j).trans (le_max_left _ _)).trans
      ((le_max_right _ _).trans h23456))
  have h4 : ∀ i, min (z.2.2.1 i) (P.toCompactMPEC.compG i z.1) ≤ ε := fun i ↦
    (le_abs_self _).trans (((norm_le_pi_norm _ i).trans (le_max_left _ _)).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans h23456)))
  have h5 : ∀ i, min (z.2.2.2.1 i) (P.toCompactMPEC.compH i z.1) ≤ ε := fun i ↦
    (le_abs_self _).trans (((norm_le_pi_norm _ i).trans (le_max_left _ _)).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans h23456))))
  have h6 : ∀ i, min (z.2.2.2.2.1 i) (z.2.2.2.2.2 i) ≤ ε := fun i ↦
    (le_abs_self _).trans (((norm_le_pi_norm _ i).trans (le_max_right _ _)).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans h23456))))
  rw [P.isInexactScholtesKKT_iff, ← P.gradVLagrangian_eq_scholtesLagrangianGrad]
  exact ⟨h1, h2, fun j ↦ ⟨hz.1 j, hz.2.2.2.2.2.1 j, h3 j⟩,
    fun i ↦ ⟨hz.2.1 i, hz.2.2.2.2.2.2.1 i, h4 i⟩,
    fun i ↦ ⟨hz.2.2.1 i, hz.2.2.2.2.2.2.2 i, h5 i⟩,
    fun i ↦ ⟨hz.2.2.2.1 i, hz.2.2.2.2.1 i, h6 i⟩⟩

/-- Finite `J`-step LP-Newton inner loop run at relaxation parameter `τ`, mapping `zInit` to
`zFinal = zInner J`. -/
def IsGRLPNInnerRun (P : SVCProblem K n m1 m2) (τ σ₁ θ : ℝ) (J : ℕ)
    (zInit zFinal : KKTVar K n m1 m2)
    (zInner : ℕ → KKTVar K n m1 m2) (pInner : ℕ → SelectionMask K n m1 m2)
    (ηInner : ℕ → ℝ) (dInner : ℕ → KKTVar K n m1 m2) (mInner : ℕ → ℕ) : Prop :=
  zInner 0 = zInit ∧ zInner J = zFinal ∧
  ∀ j < J,
    zInner j ∈ P.omegaTilde ∧
    pInner j ∈ activeSelection (P.kktSystemF τ) (P.kktSelectionPiece τ) (zInner j) ∧
    IsLPNewtonSubproblemSol (P.kktSystemF τ) P.omegaTilde (zInner j)
      (fderiv ℝ (P.kktSelectionPiece τ (pInner j)) (zInner j)) (ηInner j) (dInner j) ∧
    IsMinArmijoStep (P.kktSystemF τ) (zInner j) (dInner j) (ηInner j) σ₁ θ (mInner j) ∧
    zInner (j + 1) = zInner j + (θ ^ mInner j) • dInner j

lemma isGRLPNInnerRun_def (P : SVCProblem K n m1 m2) (τ σ₁ θ : ℝ) (J : ℕ)
    (zInit zFinal : KKTVar K n m1 m2)
    (zInner : ℕ → KKTVar K n m1 m2) (pInner : ℕ → SelectionMask K n m1 m2)
    (ηInner : ℕ → ℝ) (dInner : ℕ → KKTVar K n m1 m2) (mInner : ℕ → ℕ) :
    P.IsGRLPNInnerRun τ σ₁ θ J zInit zFinal zInner pInner ηInner dInner mInner =
      (zInner 0 = zInit ∧ zInner J = zFinal ∧
        ∀ j < J,
          zInner j ∈ P.omegaTilde ∧
          pInner j ∈ activeSelection (P.kktSystemF τ) (P.kktSelectionPiece τ) (zInner j) ∧
          IsLPNewtonSubproblemSol (P.kktSystemF τ) P.omegaTilde (zInner j)
            (fderiv ℝ (P.kktSelectionPiece τ (pInner j)) (zInner j)) (ηInner j) (dInner j) ∧
          IsMinArmijoStep (P.kktSystemF τ) (zInner j) (dInner j) (ηInner j) σ₁ θ (mInner j) ∧
          zInner (j + 1) = zInner j + (θ ^ mInner j) • dInner j) := rfl

/-- When `zInit ∈ P.omegaTilde` and `0 ≤ θ ≤ 1`, a finite inner LP-Newton run preserves membership
in the convex feasible set `P.omegaTilde` up to and including `zFinal`. -/
theorem IsGRLPNInnerRun.mem_omegaTilde {P : SVCProblem K n m1 m2} {τ σ₁ θ : ℝ} {J : ℕ}
    {zInit zFinal : KKTVar K n m1 m2} {zInner : ℕ → KKTVar K n m1 m2}
    {pInner : ℕ → SelectionMask K n m1 m2} {ηInner : ℕ → ℝ}
    {dInner : ℕ → KKTVar K n m1 m2} {mInner : ℕ → ℕ}
    (hrun : P.IsGRLPNInnerRun τ σ₁ θ J zInit zFinal zInner pInner ηInner dInner mInner)
    (hzInit : zInit ∈ P.omegaTilde) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    zFinal ∈ P.omegaTilde := by
  obtain ⟨hz0, hzJ, hstep⟩ := hrun
  suffices h : ∀ j ≤ J, zInner j ∈ P.omegaTilde from hzJ ▸ h J le_rfl
  intro j hj
  induction j with
  | zero => exact hz0 ▸ hzInit
  | succ j ih =>
    have hj_lt : j < J := Nat.lt_of_succ_le hj
    obtain ⟨_, _, hsol, _, hupd⟩ := hstep j hj_lt
    have hpow₀ : 0 ≤ θ ^ mInner j := pow_nonneg hθ₀ _
    have hpow₁ : θ ^ mInner j ≤ 1 := pow_le_one₀ hθ₀ hθ₁
    have hcomb := P.convex_omegaTilde (ih hj_lt.le) hsol.1.2.2 (sub_nonneg.mpr hpow₁) hpow₀
      (sub_add_cancel _ _)
    have heq : (1 - θ ^ mInner j) • zInner j + (θ ^ mInner j) • (zInner j + dInner j) =
        zInner (j + 1) := by rw [hupd, sub_smul, one_smul, smul_add]; abel
    rwa [heq] at hcomb

/-- Outer-loop execution trace of `GRLPN` across `numOuter` iterations, recording inner-to-outer
handoff `zOuter (k + 1) = zInner k (J k)`, parameter update `τ (k + 1) = σ₂ * τ k`, inexact/exact
inner stopping satisfaction at `zOuter (k + 1)`, and outer stopping `τ numOuter ≤ τMin`. -/
def IsGRLPNOuterRun (P : SVCProblem K n m1 m2) (σ₁ σ₂ θ τMin : ℝ) (numOuter : ℕ)
    (innerStop : ℕ → KKTVar K n m1 m2 → Prop)
    (τ : ℕ → ℝ) (zOuter : ℕ → KKTVar K n m1 m2) (J : ℕ → ℕ)
    (zInner : ℕ → ℕ → KKTVar K n m1 m2) (pInner : ℕ → ℕ → SelectionMask K n m1 m2)
    (ηInner : ℕ → ℕ → ℝ) (dInner : ℕ → ℕ → KKTVar K n m1 m2)
    (mInner : ℕ → ℕ → ℕ) : Prop :=
  zOuter 0 ∈ P.omegaTilde ∧
  (∀ k < numOuter,
    ¬ OuterStopping (τ k) τMin ∧
    P.IsGRLPNInnerRun (τ k) σ₁ θ (J k) (zOuter k) (zOuter (k + 1))
      (zInner k) (pInner k) (ηInner k) (dInner k) (mInner k) ∧
    (∀ j < J k, ¬ innerStop k (zInner k j)) ∧
    innerStop k (zOuter (k + 1)) ∧
    τ (k + 1) = σ₂ * τ k) ∧
  OuterStopping (τ numOuter) τMin

lemma isGRLPNOuterRun_def (P : SVCProblem K n m1 m2) (σ₁ σ₂ θ τMin : ℝ) (numOuter : ℕ)
    (innerStop : ℕ → KKTVar K n m1 m2 → Prop)
    (τ : ℕ → ℝ) (zOuter : ℕ → KKTVar K n m1 m2) (J : ℕ → ℕ)
    (zInner : ℕ → ℕ → KKTVar K n m1 m2) (pInner : ℕ → ℕ → SelectionMask K n m1 m2)
    (ηInner : ℕ → ℕ → ℝ) (dInner : ℕ → ℕ → KKTVar K n m1 m2)
    (mInner : ℕ → ℕ → ℕ) :
    P.IsGRLPNOuterRun σ₁ σ₂ θ τMin numOuter innerStop τ zOuter J zInner pInner ηInner dInner
        mInner =
      (zOuter 0 ∈ P.omegaTilde ∧
        (∀ k < numOuter,
          ¬ OuterStopping (τ k) τMin ∧
          P.IsGRLPNInnerRun (τ k) σ₁ θ (J k) (zOuter k) (zOuter (k + 1))
            (zInner k) (pInner k) (ηInner k) (dInner k) (mInner k) ∧
          (∀ j < J k, ¬ innerStop k (zInner k j)) ∧
          innerStop k (zOuter (k + 1)) ∧
          τ (k + 1) = σ₂ * τ k) ∧
        OuterStopping (τ numOuter) τMin) := rfl

/-- Closed-form geometric formula `τ k = σ₂ ^ k * τ 0` along a `GRLPN` outer run. -/
theorem IsGRLPNOuterRun.tau_eq {P : SVCProblem K n m1 m2} {σ₁ σ₂ θ τMin : ℝ} {numOuter : ℕ}
    {innerStop : ℕ → KKTVar K n m1 m2 → Prop} {τ : ℕ → ℝ} {zOuter : ℕ → KKTVar K n m1 m2}
    {J : ℕ → ℕ} {zInner : ℕ → ℕ → KKTVar K n m1 m2}
    {pInner : ℕ → ℕ → SelectionMask K n m1 m2} {ηInner : ℕ → ℕ → ℝ}
    {dInner : ℕ → ℕ → KKTVar K n m1 m2} {mInner : ℕ → ℕ → ℕ}
    (hrun : P.IsGRLPNOuterRun σ₁ σ₂ θ τMin numOuter innerStop τ zOuter J zInner pInner ηInner
      dInner mInner) :
    ∀ k ≤ numOuter, τ k = σ₂ ^ k * τ 0 := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < numOuter := Nat.lt_of_succ_le hk
    rw [(hrun.2.1 k hk_lt).2.2.2.2, ih hk_lt.le]; ring

/-- Every outer iterate `zOuter k` (`k ≤ numOuter`) of a `GRLPN` outer run with `0 ≤ θ ≤ 1` lies
in `P.omegaTilde`. -/
theorem IsGRLPNOuterRun.mem_omegaTilde {P : SVCProblem K n m1 m2} {σ₁ σ₂ θ τMin : ℝ}
    {numOuter : ℕ} {innerStop : ℕ → KKTVar K n m1 m2 → Prop} {τ : ℕ → ℝ}
    {zOuter : ℕ → KKTVar K n m1 m2} {J : ℕ → ℕ} {zInner : ℕ → ℕ → KKTVar K n m1 m2}
    {pInner : ℕ → ℕ → SelectionMask K n m1 m2} {ηInner : ℕ → ℕ → ℝ}
    {dInner : ℕ → ℕ → KKTVar K n m1 m2} {mInner : ℕ → ℕ → ℕ}
    (hrun : P.IsGRLPNOuterRun σ₁ σ₂ θ τMin numOuter innerStop τ zOuter J zInner pInner ηInner
      dInner mInner)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    ∀ k ≤ numOuter, zOuter k ∈ P.omegaTilde := by
  intro k hk
  induction k with
  | zero => exact hrun.1
  | succ k ih =>
    have hk_lt : k < numOuter := Nat.lt_of_succ_le hk
    exact (hrun.2.1 k hk_lt).2.1.mem_omegaTilde (ih hk_lt.le) hθ₀ hθ₁

/-- Every inner-loop termination iterate `zOuter (k + 1)` (`k < numOuter`) of a `GRLPN` outer
run using `InnerStoppingInexact` with `0 ≤ θ ≤ 1` satisfies `P.IsInexactScholtesKKT (τ k) (ε k)`. -/
theorem IsGRLPNOuterRun.isInexactScholtesKKT {P : SVCProblem K n m1 m2} {σ₁ σ₂ θ τMin : ℝ}
    {numOuter : ℕ} {τ ε : ℕ → ℝ} {zOuter : ℕ → KKTVar K n m1 m2} {J : ℕ → ℕ}
    {zInner : ℕ → ℕ → KKTVar K n m1 m2} {pInner : ℕ → ℕ → SelectionMask K n m1 m2}
    {ηInner : ℕ → ℕ → ℝ} {dInner : ℕ → ℕ → KKTVar K n m1 m2} {mInner : ℕ → ℕ → ℕ}
    (hrun : P.IsGRLPNOuterRun σ₁ σ₂ θ τMin numOuter
      (fun k z ↦ P.InnerStoppingInexact (τ k) (ε k) z) τ zOuter J zInner pInner ηInner
      dInner mInner) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {k : ℕ} (hk : k < numOuter) :
    P.IsInexactScholtesKKT (τ k) (ε k) (zOuter (k + 1)).1 (zOuter (k + 1)).2.1
      (zOuter (k + 1)).2.2.1 (zOuter (k + 1)).2.2.2.1 (zOuter (k + 1)).2.2.2.2.1
      (zOuter (k + 1)).2.2.2.2.2 :=
  P.innerStoppingInexact_implies_isInexactScholtesKKT
    (hrun.mem_omegaTilde hθ₀ hθ₁ (k + 1) hk) (hrun.2.1 k hk).2.2.2.1

/-- Outer-loop accumulation-point convergence of `GRLPN` under `InnerStoppingInexact` and
`HasMPECMFCQ`. -/
theorem isCStationary_of_innerStoppingInexact_accum_of_hasMPECMFCQ (P : SVCProblem K n m1 m2)
    {τ ε : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τ k) (hτ_lim : Tendsto τ atTop (𝓝 0))
    (hε : ε =O[atTop] fun k ↦ (τ k) ^ 2) {z : ℕ → KKTVar K n m1 m2}
    (hz : ∀ k, z k ∈ P.omegaTilde) (hstop : ∀ k, P.InnerStoppingInexact (τ k) (ε k) (z k))
    {vStar : MPECVar K n m1 m2} (hv_cluster : MapClusterPt vStar atTop (fun k ↦ (z k).1))
    (hMFCQ : P.toCompactMPEC.HasMPECMFCQ vStar) :
    P.toCompactMPEC.IsFeasible vStar ∧
      ∃ (lamStar : MPECIneqIdx n → ℝ) (γStar νStar : MPECCompIdx K n m1 m2 → ℝ),
        P.toCompactMPEC.IsCStationary vStar lamStar γStar νStar :=
  Papers.arxiv_2312_10848.isCStationary_of_inexact_scholtes_accum_of_hasMPECMFCQ P hτ_pos
    hτ_lim hε (fun k ↦ P.innerStoppingInexact_implies_isInexactScholtesKKT (hz k) (hstop k))
    hv_cluster hMFCQ

/-- Explicit quadratic-tolerance form (`∃ C, ∀ k, ε k ≤ C * (τ k) ^ 2`) of
`isCStationary_of_innerStoppingInexact_accum_of_hasMPECMFCQ`. -/
theorem isCStationary_of_innerStoppingInexact_accum_of_le_sq_of_hasMPECMFCQ
    (P : SVCProblem K n m1 m2) {τ ε : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τ k)
    (hτ_lim : Tendsto τ atTop (𝓝 0)) (hε_sq : ∃ C : ℝ, ∀ k, ε k ≤ C * (τ k) ^ 2)
    {z : ℕ → KKTVar K n m1 m2} (hz : ∀ k, z k ∈ P.omegaTilde)
    (hstop : ∀ k, P.InnerStoppingInexact (τ k) (ε k) (z k))
    {vStar : MPECVar K n m1 m2} (hv_cluster : MapClusterPt vStar atTop (fun k ↦ (z k).1))
    (hMFCQ : P.toCompactMPEC.HasMPECMFCQ vStar) :
    P.toCompactMPEC.IsFeasible vStar ∧
      ∃ (lamStar : MPECIneqIdx n → ℝ) (γStar νStar : MPECCompIdx K n m1 m2 → ℝ),
        P.toCompactMPEC.IsCStationary vStar lamStar γStar νStar :=
  Papers.arxiv_2312_10848.isCStationary_of_inexact_scholtes_accum_of_le_sq_of_hasMPECMFCQ P
    hτ_pos hτ_lim hε_sq
    (fun k ↦ P.innerStoppingInexact_implies_isInexactScholtesKKT (hz k) (hstop k))
    hv_cluster hMFCQ

end SVCProblem

end GRLPNAlgorithm

end Papers.arxiv_2312_10848
