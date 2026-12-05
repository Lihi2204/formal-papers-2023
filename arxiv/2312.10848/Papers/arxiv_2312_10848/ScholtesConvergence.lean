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

public import PaperLib.Optimization.Complementarity.AffineMPEC
public import PaperLib.Optimization.Complementarity.ScholtesRelaxationExt
public import Papers.arxiv_2312_10848.Formulation
public import Papers.arxiv_2312_10848.MPECMFCQ

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Scholtes Global Relaxation and Outer-Loop Convergence to Clarke Stationarity

Formalization of the Scholtes global relaxation subproblem `(NLP-τ)`, exact and inexact
Karush–Kuhn–Tucker systems, and outer-loop Clarke-stationarity convergence theorems of Section 3
and Appendix B of Qian, Li, and Zemkoho (`arXiv:2312.10848`) under standard Lean axioms:

1. **Scholtes relaxation subproblem and Lagrangian calculus**: `SVCProblem.scholtesNLP`,
   `scholtesMul`, `SVCProblem.scholtesLagrangian`, `SVCProblem.scholtesLagrangianGrad`, Fréchet
   derivative formulas, and `ℓ^∞` vs. dual operator-norm bounds.
2. **Exact Scholtes KKT system**: `SVCProblem.IsScholtesKKT`, componentwise and `min`-function
   characterizations, and exact equivalence `isScholtesKKT_iff_isKKTPoint` with
   `(P.scholtesNLP τ).IsKKTPoint`.
3. **Exact outer-loop convergence**: explicit coordinate Clarke-stationarity characterization
   `toCompactMPEC_isCStationary_iff`, unconditional affine-MPEC convergence
   `tendsto_scholtes_isCStationary_unconditional`, accumulation-point variants
   `isCStationary_of_scholtes_accum_unconditional` and
   `isCStationary_of_isScholtesKKT_accum_unconditional`, and MPEC-MFCQ convergence
   `tendsto_scholtes_isCStationary_of_hasMPECMFCQ`.
4. **Inexact outer-loop convergence**: `SVCProblem.IsInexactScholtesKKT` (`z̃ ∈ Ω̃` and
   `‖F_τ(z̃)‖_∞ ≤ ε_k`), accumulation-point feasibility `isFeasible_of_inexact_scholtes_accum`,
   Clarke stationarity under `ε = O(τ^2)` and `HasMPECMFCQ`
   (`isCStationary_of_inexact_scholtes_accum_of_hasMPECMFCQ`), explicit quadratic tolerance
   corollary (`isCStationary_of_inexact_scholtes_accum_of_le_sq_of_hasMPECMFCQ`), end-to-end
   convergence under Theorem 1's hypotheses
   (`isCStationary_of_inexact_scholtes_accum_of_strict_bounds_of_posDef_of_iGHSet_eq_empty`),
   and a concrete `SVCProblem 1 1 1 1` non-vacuity witness.

## Main declarations

- `Papers.arxiv_2312_10848.SVCProblem.scholtesNLP`
- `Papers.arxiv_2312_10848.SVCProblem.scholtesLagrangian`
- `Papers.arxiv_2312_10848.SVCProblem.scholtesLagrangianGrad`
- `Papers.arxiv_2312_10848.SVCProblem.IsScholtesKKT`
- `Papers.arxiv_2312_10848.isScholtesKKT_iff_isKKTPoint`
- `Papers.arxiv_2312_10848.tendsto_scholtes_isCStationary_unconditional`
- `Papers.arxiv_2312_10848.isCStationary_of_scholtes_accum_unconditional`
- `Papers.arxiv_2312_10848.isCStationary_of_isScholtesKKT_accum_unconditional`
- `Papers.arxiv_2312_10848.tendsto_scholtes_isCStationary_of_hasMPECMFCQ`
- `Papers.arxiv_2312_10848.SVCProblem.IsInexactScholtesKKT`
- `Papers.arxiv_2312_10848.isFeasible_of_inexact_scholtes_accum`
- `Papers.arxiv_2312_10848.isCStationary_of_inexact_scholtes_accum_of_hasMPECMFCQ`
- `Papers.arxiv_2312_10848.isCStationary_of_inexact_scholtes_accum_of_le_sq_of_hasMPECMFCQ`
- `isCStationary_of_inexact_scholtes_accum_of_strict_bounds_of_posDef_of_iGHSet_eq_empty`

## Source correspondence

Anchored to `main.tex` (Section 3 and Appendix B):

- Subproblem `\ref{NLP}` (lines 801–809): `SVCProblem.scholtesNLP`,
  `SVCProblem.isFeasible_scholtesNLP_iff`.
- Lagrangian `\ref{Lagfun}` (lines 815–816): `SVCProblem.scholtesLagrangian`,
  `SVCProblem.scholtesLagrangianGrad`, `fderiv_scholtesLagrangian`.
- KKT system `\eqref{26a}`–`\eqref{26e}` and `\eqref{eqsys1}` (lines 819–836):
  `SVCProblem.IsScholtesKKT`, `isScholtesKKT_iff_compl_slackness`,
  `isScholtesKKT_iff_min_eq_zero`, `isScholtesKKT_iff_isKKTPoint`.
- C-stationarity definition (lines 1114–1122): `Optimization.MPEC.IsCStationary` on
  `P.toCompactMPEC` and coordinate bridge `toCompactMPEC_isCStationary_iff`.
- Theorem 3 (`\ref{thr4}`, lines 1124–1129): `tendsto_scholtes_isCStationary_unconditional`
  (unconditional via affine structure) and `tendsto_scholtes_isCStationary_of_hasMPECMFCQ`
  (via `HasMPECMFCQ`).
- Inexact stopping criterion `\eqref{innerap}` and `\eqref{30a}`–`\eqref{30g}` (lines 1132–1135,
  2378–2387): `SVCProblem.IsInexactScholtesKKT`.
- Theorem 4 (`\ref{thrm5}`, lines 1138–1140 and Appendix B lines 2365–2470):
  `isCStationary_of_inexact_scholtes_accum_of_hasMPECMFCQ`,
  `isCStationary_of_inexact_scholtes_accum_of_le_sq_of_hasMPECMFCQ`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_10848

open Filter Set Asymptotics Optimization Matrix
open scoped Topology BigOperators

/-! ### 1. Scholtes Global Relaxation `(NLP-τ)` and Lagrangian Calculus -/

section ScholtesSubproblem

variable {K n m1 m2 : ℕ}

/-- Combine block multipliers `(lamG, lamGcomp, lamHcomp, lamGH)` into a single multiplier on the
sum constraint index of `SVCProblem.scholtesNLP`. -/
def scholtesMul (lamG : MPECIneqIdx n → ℝ)
    (lamGcomp lamHcomp lamGH : MPECCompIdx K n m1 m2 → ℝ) :
    MPECIneqIdx n ⊕ MPECCompIdx K n m1 m2 ⊕ MPECCompIdx K n m1 m2 ⊕
      MPECCompIdx K n m1 m2 → ℝ :=
  Sum.elim lamG (Sum.elim lamGcomp (Sum.elim lamHcomp lamGH))

lemma scholtesMul_def (lamG : MPECIneqIdx n → ℝ)
    (lamGcomp lamHcomp lamGH : MPECCompIdx K n m1 m2 → ℝ) :
    scholtesMul lamG lamGcomp lamHcomp lamGH =
      Sum.elim lamG (Sum.elim lamGcomp (Sum.elim lamHcomp lamGH)) := rfl

@[simp, grind =] lemma scholtesMul_inl (lamG : MPECIneqIdx n → ℝ)
    (lamGcomp lamHcomp lamGH : MPECCompIdx K n m1 m2 → ℝ) (j : MPECIneqIdx n) :
    scholtesMul lamG lamGcomp lamHcomp lamGH (.inl j) = lamG j := rfl

@[simp, grind =] lemma scholtesMul_inr_inl (lamG : MPECIneqIdx n → ℝ)
    (lamGcomp lamHcomp lamGH : MPECCompIdx K n m1 m2 → ℝ) (i : MPECCompIdx K n m1 m2) :
    scholtesMul lamG lamGcomp lamHcomp lamGH (.inr (.inl i)) = lamGcomp i := rfl

@[simp, grind =] lemma scholtesMul_inr_inr_inl (lamG : MPECIneqIdx n → ℝ)
    (lamGcomp lamHcomp lamGH : MPECCompIdx K n m1 m2 → ℝ) (i : MPECCompIdx K n m1 m2) :
    scholtesMul lamG lamGcomp lamHcomp lamGH (.inr (.inr (.inl i))) = lamHcomp i := rfl

@[simp, grind =] lemma scholtesMul_inr_inr_inr (lamG : MPECIneqIdx n → ℝ)
    (lamGcomp lamHcomp lamGH : MPECCompIdx K n m1 m2 → ℝ) (i : MPECCompIdx K n m1 m2) :
    scholtesMul lamG lamGcomp lamHcomp lamGH (.inr (.inr (.inr i))) = lamGH i := rfl

/-- The Scholtes global relaxation nonlinear program `(NLP-τ)` associated with
`P : SVCProblem K n m1 m2` at relaxation parameter `τ`. -/
noncomputable def SVCProblem.scholtesNLP (P : SVCProblem K n m1 m2) (τ : ℝ) :
    NonlinearProgram (MPECVar K n m1 m2) Empty
      (MPECIneqIdx n ⊕ MPECCompIdx K n m1 m2 ⊕ MPECCompIdx K n m1 m2 ⊕
        MPECCompIdx K n m1 m2) :=
  P.toCompactMPEC.scholtesRelaxation τ

lemma SVCProblem.scholtesNLP_def (P : SVCProblem K n m1 m2) (τ : ℝ) :
    P.scholtesNLP τ = P.toCompactMPEC.scholtesRelaxation τ := rfl

@[simp, grind =] lemma SVCProblem.scholtesNLP_obj (P : SVCProblem K n m1 m2) (τ : ℝ) :
    (P.scholtesNLP τ).obj = P.toCompactMPEC.obj := rfl

@[simp, grind =] lemma SVCProblem.scholtesNLP_eqCon (P : SVCProblem K n m1 m2) (τ : ℝ) :
    (P.scholtesNLP τ).eqCon = Empty.elim := rfl

/-- Primal feasibility characterization for `P.scholtesNLP τ`. -/
@[grind =] theorem SVCProblem.isFeasible_scholtesNLP_iff (P : SVCProblem K n m1 m2) (τ : ℝ)
    (v : MPECVar K n m1 m2) :
    (P.scholtesNLP τ).IsFeasible v ↔
      (∀ j, 0 ≤ P.toCompactMPEC.ineqCon j v) ∧
      (∀ i, 0 ≤ P.toCompactMPEC.compG i v) ∧
      (∀ i, 0 ≤ P.toCompactMPEC.compH i v) ∧
      (∀ i, P.toCompactMPEC.compG i v * P.toCompactMPEC.compH i v ≤ τ) :=
  P.toCompactMPEC.isFeasible_scholtesRelaxation_iff τ v

/-- Lagrangian `L(v, λ)` of the Scholtes global relaxation `(NLP-τ)` on `MPECVar K n m1 m2`. -/
noncomputable def SVCProblem.scholtesLagrangian (P : SVCProblem K n m1 m2) (τ : ℝ)
    (v : MPECVar K n m1 m2) (lamG : MPECIneqIdx n → ℝ)
    (lamGcomp lamHcomp lamGH : MPECCompIdx K n m1 m2 → ℝ) : ℝ :=
  P.toCompactMPEC.obj v -
    (∑ j, lamG j * P.toCompactMPEC.ineqCon j v) -
    (∑ i, lamGcomp i * P.toCompactMPEC.compG i v) -
    (∑ i, lamHcomp i * P.toCompactMPEC.compH i v) +
    ∑ i, lamGH i * (P.toCompactMPEC.compG i v * P.toCompactMPEC.compH i v - τ)

lemma SVCProblem.scholtesLagrangian_def (P : SVCProblem K n m1 m2) (τ : ℝ)
    (v : MPECVar K n m1 m2) (lamG : MPECIneqIdx n → ℝ)
    (lamGcomp lamHcomp lamGH : MPECCompIdx K n m1 m2 → ℝ) :
    P.scholtesLagrangian τ v lamG lamGcomp lamHcomp lamGH =
      P.toCompactMPEC.obj v -
        (∑ j, lamG j * P.toCompactMPEC.ineqCon j v) -
        (∑ i, lamGcomp i * P.toCompactMPEC.compG i v) -
        (∑ i, lamHcomp i * P.toCompactMPEC.compH i v) +
        ∑ i, lamGH i * (P.toCompactMPEC.compG i v * P.toCompactMPEC.compH i v - τ) := rfl

/-- Exact agreement between `P.scholtesLagrangian` and `(P.scholtesNLP τ).lagrangian`. -/
theorem scholtesLagrangian_eq_lagrangian (P : SVCProblem K n m1 m2) (τ : ℝ)
    (v : MPECVar K n m1 m2) (lamG : MPECIneqIdx n → ℝ)
    (lamGcomp lamHcomp lamGH : MPECCompIdx K n m1 m2 → ℝ) :
    P.scholtesLagrangian τ v lamG lamGcomp lamHcomp lamGH =
      (P.scholtesNLP τ).lagrangian v Empty.elim
        (scholtesMul lamG lamGcomp lamHcomp lamGH) := by
  rw [SVCProblem.scholtesNLP_def, MPEC.lagrangian_scholtesRelaxation,
    SVCProblem.scholtesLagrangian_def]
  simp only [scholtesMul_inl, scholtesMul_inr_inl, scholtesMul_inr_inr_inl,
    scholtesMul_inr_inr_inr]
  have hneg : ∑ i, lamGH i * (τ - P.toCompactMPEC.compG i v * P.toCompactMPEC.compH i v) =
      -∑ i, lamGH i * (P.toCompactMPEC.compG i v * P.toCompactMPEC.compH i v - τ) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Coordinate gradient vector `∇_v L(v, λ)` of `SVCProblem.scholtesLagrangian` with respect to
`v` in `MPECVar K n m1 m2`. -/
noncomputable def SVCProblem.scholtesLagrangianGrad (P : SVCProblem K n m1 m2)
    (v : MPECVar K n m1 m2) (lamG : MPECIneqIdx n → ℝ)
    (lamGcomp lamHcomp lamGH : MPECCompIdx K n m1 m2 → ℝ) : MPECVar K n m1 m2 :=
  compactVecM K n m1 m2 -
    (∑ j, lamG j • compactMatR K n m1 m2 j) -
    (∑ i, lamGcomp i • P.compactMatP i) -
    (∑ i, lamHcomp i • compactMatQ K n m1 m2 i) +
    ∑ i, lamGH i • (P.toCompactMPEC.compH i v • P.compactMatP i +
      P.toCompactMPEC.compG i v • compactMatQ K n m1 m2 i)

lemma SVCProblem.scholtesLagrangianGrad_def (P : SVCProblem K n m1 m2)
    (v : MPECVar K n m1 m2) (lamG : MPECIneqIdx n → ℝ)
    (lamGcomp lamHcomp lamGH : MPECCompIdx K n m1 m2 → ℝ) :
    P.scholtesLagrangianGrad v lamG lamGcomp lamHcomp lamGH =
      compactVecM K n m1 m2 -
        (∑ j, lamG j • compactMatR K n m1 m2 j) -
        (∑ i, lamGcomp i • P.compactMatP i) -
        (∑ i, lamHcomp i • compactMatQ K n m1 m2 i) +
        ∑ i, lamGH i • (P.toCompactMPEC.compH i v • P.compactMatP i +
          P.toCompactMPEC.compG i v • compactMatQ K n m1 m2 i) := rfl

private lemma dotDual_map_sum {ι α : Type*} [Fintype ι] (s : Finset α)
    (f : α → ι → ℝ) : dotDual (∑ a ∈ s, f a) = ∑ a ∈ s, dotDual (f a) := by
  classical
  exact map_sum (dotDualLinearEquiv ι) f s

private lemma dotDual_map_smul {ι : Type*} [Fintype ι] (c : ℝ) (r : ι → ℝ) :
    dotDual (c • r) = c • dotDual r := by
  classical
  exact (dotDualLinearEquiv ι).map_smul c r

private lemma dotDual_map_add {ι : Type*} [Fintype ι] (r₁ r₂ : ι → ℝ) :
    dotDual (r₁ + r₂) = dotDual r₁ + dotDual r₂ := by
  classical
  exact (dotDualLinearEquiv ι).map_add r₁ r₂

private lemma dotDual_map_sub {ι : Type*} [Fintype ι] (r₁ r₂ : ι → ℝ) :
    dotDual (r₁ - r₂) = dotDual r₁ - dotDual r₂ := by
  classical
  exact (dotDualLinearEquiv ι).map_sub r₁ r₂

private lemma dotDual_eq_zero_iff {ι : Type*} [Fintype ι] (r : ι → ℝ) :
    dotDual r = 0 ↔ r = 0 := by
  classical
  exact ⟨fun h ↦ (dotDualLinearEquiv ι).injective
    (show (dotDualLinearEquiv ι) r = (dotDualLinearEquiv ι) 0 by rw [map_zero]; exact h),
    fun h ↦ by subst h; exact (dotDualLinearEquiv ι).map_zero⟩

/-- Dual functional corresponding to `P.scholtesLagrangianGrad` matches the Fréchet-derivative
stationarity combination of `P.toCompactMPEC`. -/
theorem dotDual_scholtesLagrangianGrad (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2)
    (lamG : MPECIneqIdx n → ℝ) (lamGcomp lamHcomp lamGH : MPECCompIdx K n m1 m2 → ℝ) :
    dotDual (P.scholtesLagrangianGrad v lamG lamGcomp lamHcomp lamGH) =
      fderiv ℝ P.toCompactMPEC.obj v -
        (∑ j, lamG j • fderiv ℝ (P.toCompactMPEC.ineqCon j) v) -
        (∑ i, lamGcomp i • fderiv ℝ (P.toCompactMPEC.compG i) v) -
        (∑ i, lamHcomp i • fderiv ℝ (P.toCompactMPEC.compH i) v) +
        ∑ i, lamGH i • (P.toCompactMPEC.compH i v • fderiv ℝ (P.toCompactMPEC.compG i) v +
          P.toCompactMPEC.compG i v • fderiv ℝ (P.toCompactMPEC.compH i) v) := by
  rw [SVCProblem.scholtesLagrangianGrad_def]
  simp only [dotDual_map_add, dotDual_map_sub, dotDual_map_sum, dotDual_map_smul,
    fderiv_toCompactMPEC_obj, fderiv_toCompactMPEC_ineqCon, fderiv_toCompactMPEC_compG,
    fderiv_toCompactMPEC_compH]

private lemma hasFDerivAt_toCompactMPEC_obj (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) :
    HasFDerivAt P.toCompactMPEC.obj (dotDual (compactVecM K n m1 m2)) v := by
  rw [toCompactMPEC_obj_def]
  exact (dotDual (compactVecM K n m1 m2)).hasFDerivAt

private lemma hasFDerivAt_toCompactMPEC_ineqCon (P : SVCProblem K n m1 m2) (j : MPECIneqIdx n)
    (v : MPECVar K n m1 m2) :
    HasFDerivAt (P.toCompactMPEC.ineqCon j) (dotDual (compactMatR K n m1 m2 j)) v := by
  rw [toCompactMPEC_ineqCon_def]
  exact (dotDual (compactMatR K n m1 m2 j)).hasFDerivAt.add_const (P.compactVecB j)

private lemma hasFDerivAt_toCompactMPEC_compG (P : SVCProblem K n m1 m2)
    (i : MPECCompIdx K n m1 m2) (v : MPECVar K n m1 m2) :
    HasFDerivAt (P.toCompactMPEC.compG i) (dotDual (P.compactMatP i)) v := by
  rw [toCompactMPEC_compG_def]
  exact (dotDual (P.compactMatP i)).hasFDerivAt.add_const (compactVecA K n m1 m2 i)

private lemma hasFDerivAt_toCompactMPEC_compH (P : SVCProblem K n m1 m2)
    (i : MPECCompIdx K n m1 m2) (v : MPECVar K n m1 m2) :
    HasFDerivAt (P.toCompactMPEC.compH i) (dotDual (compactMatQ K n m1 m2 i)) v := by
  rw [toCompactMPEC_compH_def]
  exact (dotDual (compactMatQ K n m1 m2 i)).hasFDerivAt

/-- Fréchet derivative of `w ↦ P.scholtesLagrangian τ w lamG lamGcomp lamHcomp lamGH` at `v`. -/
@[simp] theorem fderiv_scholtesLagrangian (P : SVCProblem K n m1 m2) (τ : ℝ)
    (v : MPECVar K n m1 m2) (lamG : MPECIneqIdx n → ℝ)
    (lamGcomp lamHcomp lamGH : MPECCompIdx K n m1 m2 → ℝ) :
    fderiv ℝ (fun w ↦ P.scholtesLagrangian τ w lamG lamGcomp lamHcomp lamGH) v =
      dotDual (P.scholtesLagrangianGrad v lamG lamGcomp lamHcomp lamGH) := by
  have hd : HasFDerivAt (fun w ↦ P.scholtesLagrangian τ w lamG lamGcomp lamHcomp lamGH)
      (dotDual (P.scholtesLagrangianGrad v lamG lamGcomp lamHcomp lamGH)) v := by
    rw [dotDual_scholtesLagrangianGrad]
    simp only [fderiv_toCompactMPEC_obj, fderiv_toCompactMPEC_ineqCon,
      fderiv_toCompactMPEC_compG, fderiv_toCompactMPEC_compH]
    have h1 := hasFDerivAt_toCompactMPEC_obj P v
    have h2 : HasFDerivAt (fun w ↦ ∑ j, lamG j * P.toCompactMPEC.ineqCon j w)
        (∑ j, lamG j • dotDual (compactMatR K n m1 m2 j)) v :=
      HasFDerivAt.fun_sum fun j _ ↦ (hasFDerivAt_toCompactMPEC_ineqCon P j v).const_smul (lamG j)
    have h3 : HasFDerivAt (fun w ↦ ∑ i, lamGcomp i * P.toCompactMPEC.compG i w)
        (∑ i, lamGcomp i • dotDual (P.compactMatP i)) v :=
      HasFDerivAt.fun_sum fun i _ ↦ (hasFDerivAt_toCompactMPEC_compG P i v).const_smul (lamGcomp i)
    have h4 : HasFDerivAt (fun w ↦ ∑ i, lamHcomp i * P.toCompactMPEC.compH i w)
        (∑ i, lamHcomp i • dotDual (compactMatQ K n m1 m2 i)) v :=
      HasFDerivAt.fun_sum fun i _ ↦ (hasFDerivAt_toCompactMPEC_compH P i v).const_smul (lamHcomp i)
    have h5 : HasFDerivAt
        (fun w ↦ ∑ i, lamGH i * (P.toCompactMPEC.compG i w * P.toCompactMPEC.compH i w - τ))
        (∑ i, lamGH i • (P.toCompactMPEC.compH i v • dotDual (P.compactMatP i) +
          P.toCompactMPEC.compG i v • dotDual (compactMatQ K n m1 m2 i))) v :=
      HasFDerivAt.fun_sum fun i _ ↦ by
        have hsub : HasFDerivAt
            (fun w ↦ P.toCompactMPEC.compG i w * P.toCompactMPEC.compH i w - τ)
            (P.toCompactMPEC.compH i v • dotDual (P.compactMatP i) +
              P.toCompactMPEC.compG i v • dotDual (compactMatQ K n m1 m2 i)) v := by
          rw [add_comm]
          exact ((hasFDerivAt_toCompactMPEC_compG P i v).fun_mul
            (hasFDerivAt_toCompactMPEC_compH P i v)).sub_const τ
        exact hsub.const_smul (lamGH i)
    exact (((h1.fun_sub h2).fun_sub h3).fun_sub h4).fun_add h5
  exact hd.fderiv

private lemma norm_le_norm_dotDual {ι : Type*} [Fintype ι] (r : ι → ℝ) :
    ‖r‖ ≤ ‖dotDual r‖ := by
  classical
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg (dotDual r))).2 fun c ↦ ?_
  have hev : dotDual r (Pi.single c (1 : ℝ)) = r c := by simp
  have hle := (dotDual r).le_opNorm (Pi.single c (1 : ℝ))
  have hnorm1 : ‖(Pi.single c (1 : ℝ) : ι → ℝ)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun c' ↦ by
      by_cases h : c' = c <;> simp [h]
  calc ‖r c‖ = ‖dotDual r (Pi.single c (1 : ℝ))‖ := by rw [hev]
    _ ≤ ‖dotDual r‖ * ‖(Pi.single c (1 : ℝ) : ι → ℝ)‖ := hle
    _ ≤ ‖dotDual r‖ * 1 := mul_le_mul_of_nonneg_left hnorm1 (norm_nonneg _)
    _ = ‖dotDual r‖ := mul_one _

private lemma norm_dotDual_le_card_mul_norm {ι : Type*} [Fintype ι] (r : ι → ℝ) :
    ‖dotDual r‖ ≤ (Fintype.card ι : ℝ) * ‖r‖ := by
  refine ContinuousLinearMap.opNorm_le_bound (dotDual r)
    (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg r)) fun w ↦ ?_
  rw [dotDual_apply, Real.norm_eq_abs]
  calc |r ⬝ᵥ w| ≤ ∑ c : ι, |r c * w c| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ c : ι, |r c| * |w c| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ ∑ _c : ι, ‖r‖ * ‖w‖ := Finset.sum_le_sum fun c _ ↦ by
        have hr : |r c| ≤ ‖r‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm r c
        have hw : |w c| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm w c
        exact mul_le_mul hr hw (abs_nonneg _) (norm_nonneg r)
    _ = (Fintype.card ι : ℝ) * ‖r‖ * ‖w‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

end ScholtesSubproblem

/-! ### 2. Exact Scholtes KKT Conditions and `IsKKTPoint` Equivalence -/

section ExactKKT

variable {K n m1 m2 : ℕ}

/-- Exact Karush–Kuhn–Tucker conditions for the Scholtes relaxation subproblem `(NLP-τ)`,
matching `∇_v L(v, λ) = 0` together with primal/dual nonnegativity and orthogonality sums across
`g`, `G`, `H`, and `τ - G ⊙ H`. -/
def SVCProblem.IsScholtesKKT (P : SVCProblem K n m1 m2) (τ : ℝ)
    (v : MPECVar K n m1 m2) (lamG : MPECIneqIdx n → ℝ)
    (lamGcomp lamHcomp lamGH : MPECCompIdx K n m1 m2 → ℝ) : Prop :=
  P.scholtesLagrangianGrad v lamG lamGcomp lamHcomp lamGH = 0 ∧
  (∀ j, 0 ≤ P.toCompactMPEC.ineqCon j v) ∧ (∀ j, 0 ≤ lamG j) ∧
    (∑ j, lamG j * P.toCompactMPEC.ineqCon j v) = 0 ∧
  (∀ i, 0 ≤ P.toCompactMPEC.compG i v) ∧ (∀ i, 0 ≤ lamGcomp i) ∧
    (∑ i, lamGcomp i * P.toCompactMPEC.compG i v) = 0 ∧
  (∀ i, 0 ≤ P.toCompactMPEC.compH i v) ∧ (∀ i, 0 ≤ lamHcomp i) ∧
    (∑ i, lamHcomp i * P.toCompactMPEC.compH i v) = 0 ∧
  (∀ i, 0 ≤ τ - P.toCompactMPEC.compG i v * P.toCompactMPEC.compH i v) ∧
    (∀ i, 0 ≤ lamGH i) ∧
    (∑ i, lamGH i * (τ - P.toCompactMPEC.compG i v * P.toCompactMPEC.compH i v)) = 0

lemma SVCProblem.isScholtesKKT_def (P : SVCProblem K n m1 m2) (τ : ℝ)
    (v : MPECVar K n m1 m2) (lamG : MPECIneqIdx n → ℝ)
    (lamGcomp lamHcomp lamGH : MPECCompIdx K n m1 m2 → ℝ) :
    P.IsScholtesKKT τ v lamG lamGcomp lamHcomp lamGH =
      (P.scholtesLagrangianGrad v lamG lamGcomp lamHcomp lamGH = 0 ∧
        (∀ j, 0 ≤ P.toCompactMPEC.ineqCon j v) ∧ (∀ j, 0 ≤ lamG j) ∧
          (∑ j, lamG j * P.toCompactMPEC.ineqCon j v) = 0 ∧
        (∀ i, 0 ≤ P.toCompactMPEC.compG i v) ∧ (∀ i, 0 ≤ lamGcomp i) ∧
          (∑ i, lamGcomp i * P.toCompactMPEC.compG i v) = 0 ∧
        (∀ i, 0 ≤ P.toCompactMPEC.compH i v) ∧ (∀ i, 0 ≤ lamHcomp i) ∧
          (∑ i, lamHcomp i * P.toCompactMPEC.compH i v) = 0 ∧
        (∀ i, 0 ≤ τ - P.toCompactMPEC.compG i v * P.toCompactMPEC.compH i v) ∧
          (∀ i, 0 ≤ lamGH i) ∧
          (∑ i, lamGH i * (τ - P.toCompactMPEC.compG i v * P.toCompactMPEC.compH i v)) = 0) :=
  rfl

@[simp, grind =] lemma SVCProblem.isScholtesKKT_iff (P : SVCProblem K n m1 m2) (τ : ℝ)
    (v : MPECVar K n m1 m2) (lamG : MPECIneqIdx n → ℝ)
    (lamGcomp lamHcomp lamGH : MPECCompIdx K n m1 m2 → ℝ) :
    P.IsScholtesKKT τ v lamG lamGcomp lamHcomp lamGH ↔
      P.scholtesLagrangianGrad v lamG lamGcomp lamHcomp lamGH = 0 ∧
      (∀ j, 0 ≤ P.toCompactMPEC.ineqCon j v) ∧ (∀ j, 0 ≤ lamG j) ∧
        (∑ j, lamG j * P.toCompactMPEC.ineqCon j v) = 0 ∧
      (∀ i, 0 ≤ P.toCompactMPEC.compG i v) ∧ (∀ i, 0 ≤ lamGcomp i) ∧
        (∑ i, lamGcomp i * P.toCompactMPEC.compG i v) = 0 ∧
      (∀ i, 0 ≤ P.toCompactMPEC.compH i v) ∧ (∀ i, 0 ≤ lamHcomp i) ∧
        (∑ i, lamHcomp i * P.toCompactMPEC.compH i v) = 0 ∧
      (∀ i, 0 ≤ τ - P.toCompactMPEC.compG i v * P.toCompactMPEC.compH i v) ∧
        (∀ i, 0 ≤ lamGH i) ∧
        (∑ i, lamGH i * (τ - P.toCompactMPEC.compG i v * P.toCompactMPEC.compH i v)) = 0 :=
  Iff.rfl

private lemma nonneg_sum_mul_eq_zero_iff {α : Type*} [Fintype α] {a b : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    (∑ i, a i * b i) = 0 ↔ ∀ i, a i * b i = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (ha i) (hb i)]
  simp

/-- Componentwise complementary-slackness characterization of `SVCProblem.IsScholtesKKT`. -/
theorem isScholtesKKT_iff_compl_slackness (P : SVCProblem K n m1 m2) (τ : ℝ)
    (v : MPECVar K n m1 m2) (lamG : MPECIneqIdx n → ℝ)
    (lamGcomp lamHcomp lamGH : MPECCompIdx K n m1 m2 → ℝ) :
    P.IsScholtesKKT τ v lamG lamGcomp lamHcomp lamGH ↔
      P.scholtesLagrangianGrad v lamG lamGcomp lamHcomp lamGH = 0 ∧
      (∀ j, 0 ≤ P.toCompactMPEC.ineqCon j v) ∧ (∀ j, 0 ≤ lamG j) ∧
        (∀ j, lamG j * P.toCompactMPEC.ineqCon j v = 0) ∧
      (∀ i, 0 ≤ P.toCompactMPEC.compG i v) ∧ (∀ i, 0 ≤ lamGcomp i) ∧
        (∀ i, lamGcomp i * P.toCompactMPEC.compG i v = 0) ∧
      (∀ i, 0 ≤ P.toCompactMPEC.compH i v) ∧ (∀ i, 0 ≤ lamHcomp i) ∧
        (∀ i, lamHcomp i * P.toCompactMPEC.compH i v = 0) ∧
      (∀ i, 0 ≤ τ - P.toCompactMPEC.compG i v * P.toCompactMPEC.compH i v) ∧
        (∀ i, 0 ≤ lamGH i) ∧
        (∀ i, lamGH i * (τ - P.toCompactMPEC.compG i v * P.toCompactMPEC.compH i v) = 0) := by
  rw [SVCProblem.isScholtesKKT_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hg ↦ and_congr_right fun hlg ↦
    and_congr (nonneg_sum_mul_eq_zero_iff hlg hg) <|
    and_congr_right fun hG ↦ and_congr_right fun hlG ↦
    and_congr (nonneg_sum_mul_eq_zero_iff hlG hG) <|
    and_congr_right fun hH ↦ and_congr_right fun hlH ↦
    and_congr (nonneg_sum_mul_eq_zero_iff hlH hH) <|
    and_congr_right fun hGH ↦ and_congr_right fun hlGH ↦
    nonneg_sum_mul_eq_zero_iff hlGH hGH

private lemma min_eq_zero_iff_nonneg_compl {a b : ℝ} :
    min a b = 0 ↔ 0 ≤ a ∧ 0 ≤ b ∧ a * b = 0 := by
  constructor
  · intro h
    have ha : 0 ≤ a := h ▸ min_le_left a b
    have hb : 0 ≤ b := h ▸ min_le_right a b
    refine ⟨ha, hb, ?_⟩
    rcases min_cases a b with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> rw [hmin] at h <;> simp [h]
  · rintro ⟨ha, hb, hab⟩
    rcases mul_eq_zero.1 hab with rfl | rfl <;> simp [ha, hb]

/-- Equation-system (`min`-function `K_τ(v, λ) = 0`) characterization of
`SVCProblem.IsScholtesKKT`. -/
theorem isScholtesKKT_iff_min_eq_zero (P : SVCProblem K n m1 m2) (τ : ℝ)
    (v : MPECVar K n m1 m2) (lamG : MPECIneqIdx n → ℝ)
    (lamGcomp lamHcomp lamGH : MPECCompIdx K n m1 m2 → ℝ) :
    P.IsScholtesKKT τ v lamG lamGcomp lamHcomp lamGH ↔
      P.scholtesLagrangianGrad v lamG lamGcomp lamHcomp lamGH = 0 ∧
      (∀ j, min (lamG j) (P.toCompactMPEC.ineqCon j v) = 0) ∧
      (∀ i, min (lamGcomp i) (P.toCompactMPEC.compG i v) = 0) ∧
      (∀ i, min (lamHcomp i) (P.toCompactMPEC.compH i v) = 0) ∧
      (∀ i, min (lamGH i) (τ - P.toCompactMPEC.compG i v * P.toCompactMPEC.compH i v) = 0) := by
  rw [isScholtesKKT_iff_compl_slackness]
  simp only [min_eq_zero_iff_nonneg_compl, forall_and]
  tauto

/-- Equivalence between `P.IsScholtesKKT` and `NonlinearProgram.IsKKTPoint` on
`P.scholtesNLP τ`. -/
theorem isScholtesKKT_iff_isKKTPoint (P : SVCProblem K n m1 m2) (τ : ℝ)
    (v : MPECVar K n m1 m2) (lamG : MPECIneqIdx n → ℝ)
    (lamGcomp lamHcomp lamGH : MPECCompIdx K n m1 m2 → ℝ) :
    P.IsScholtesKKT τ v lamG lamGcomp lamHcomp lamGH ↔
      (P.scholtesNLP τ).IsKKTPoint v Empty.elim
        (scholtesMul lamG lamGcomp lamHcomp lamGH) := by
  rw [isScholtesKKT_iff_compl_slackness, NonlinearProgram.isKKTPoint_iff,
    SVCProblem.isFeasible_scholtesNLP_iff]
  have hstat : P.scholtesLagrangianGrad v lamG lamGcomp lamHcomp lamGH = 0 ↔
      fderiv ℝ (P.scholtesNLP τ).obj v -
        (∑ i : Empty, (Empty.elim i : ℝ) • fderiv ℝ ((P.scholtesNLP τ).eqCon i) v) -
        (∑ s, scholtesMul lamG lamGcomp lamHcomp lamGH s •
          fderiv ℝ ((P.scholtesNLP τ).ineqCon s) v) = 0 := by
    have hinl : ∀ j, (P.scholtesNLP τ).ineqCon (.inl j) = P.toCompactMPEC.ineqCon j := fun _ ↦ rfl
    have hinrl : ∀ i, (P.scholtesNLP τ).ineqCon (.inr (.inl i)) = P.toCompactMPEC.compG i :=
      fun _ ↦ rfl
    have hinrrl : ∀ i, (P.scholtesNLP τ).ineqCon (.inr (.inr (.inl i))) =
        P.toCompactMPEC.compH i := fun _ ↦ rfl
    have hinrrr : ∀ i, fderiv ℝ ((P.scholtesNLP τ).ineqCon (.inr (.inr (.inr i)))) v =
        -(P.toCompactMPEC.compH i v • fderiv ℝ (P.toCompactMPEC.compG i) v +
          P.toCompactMPEC.compG i v • fderiv ℝ (P.toCompactMPEC.compH i) v) := fun i ↦
      MPEC.fderiv_scholtesRelaxation_prod P.toCompactMPEC τ i
        (hasFDerivAt_toCompactMPEC_compG P i v).differentiableAt
        (hasFDerivAt_toCompactMPEC_compH P i v).differentiableAt
    simp only [SVCProblem.scholtesNLP_obj, Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
      Fintype.sum_sum_type, scholtesMul_inl, scholtesMul_inr_inl, scholtesMul_inr_inr_inl,
      scholtesMul_inr_inr_inr]
    simp_rw [hinl, hinrl, hinrrl, hinrrr, smul_neg, Finset.sum_neg_distrib]
    have heq : fderiv ℝ P.toCompactMPEC.obj v -
        ((∑ x, lamG x • fderiv ℝ (P.toCompactMPEC.ineqCon x) v) +
          ((∑ x, lamGcomp x • fderiv ℝ (P.toCompactMPEC.compG x) v) +
            ((∑ x, lamHcomp x • fderiv ℝ (P.toCompactMPEC.compH x) v) +
              -∑ x, lamGH x • (P.toCompactMPEC.compH x v • fderiv ℝ (P.toCompactMPEC.compG x) v +
                P.toCompactMPEC.compG x v • fderiv ℝ (P.toCompactMPEC.compH x) v)))) =
        dotDual (P.scholtesLagrangianGrad v lamG lamGcomp lamHcomp lamGH) := by
      rw [dotDual_scholtesLagrangianGrad]; abel
    rw [heq, dotDual_eq_zero_iff]
  simp only [Sum.forall, scholtesMul_inl, scholtesMul_inr_inl, scholtesMul_inr_inr_inl,
    scholtesMul_inr_inr_inr, SVCProblem.scholtesNLP_def, MPEC.scholtesRelaxation_ineqCon_inl,
    MPEC.scholtesRelaxation_ineqCon_inr_inl, MPEC.scholtesRelaxation_ineqCon_inr_inr_inl,
    MPEC.scholtesRelaxation_ineqCon_inr_inr_inr]
  rw [hstat]
  have htau : (∀ i, 0 ≤ τ - P.toCompactMPEC.compG i v * P.toCompactMPEC.compH i v) ↔
      (∀ i, P.toCompactMPEC.compG i v * P.toCompactMPEC.compH i v ≤ τ) :=
    forall_congr' fun _ ↦ sub_nonneg
  rw [htau]
  tauto

/-- Converse extraction of block multipliers from `(P.scholtesNLP τ).IsKKTPoint`. -/
theorem isKKTPoint_scholtesNLP_iff_isScholtesKKT (P : SVCProblem K n m1 m2) (τ : ℝ)
    (v : MPECVar K n m1 m2) (μ : Empty → ℝ)
    (lam : MPECIneqIdx n ⊕ MPECCompIdx K n m1 m2 ⊕ MPECCompIdx K n m1 m2 ⊕
      MPECCompIdx K n m1 m2 → ℝ) :
    (P.scholtesNLP τ).IsKKTPoint v μ lam ↔
      P.IsScholtesKKT τ v (fun j ↦ lam (.inl j)) (fun i ↦ lam (.inr (.inl i)))
        (fun i ↦ lam (.inr (.inr (.inl i)))) (fun i ↦ lam (.inr (.inr (.inr i)))) := by
  have hμ : μ = Empty.elim := funext fun e ↦ e.elim
  have hlam : lam = scholtesMul (fun j ↦ lam (.inl j)) (fun i ↦ lam (.inr (.inl i)))
      (fun i ↦ lam (.inr (.inr (.inl i)))) (fun i ↦ lam (.inr (.inr (.inr i)))) := by
    funext s; rcases s with _ | (_ | (_ | _)) <;> rfl
  rw [hμ, isScholtesKKT_iff_isKKTPoint]
  conv_lhs => rw [hlam]

end ExactKKT

/-! ### 3. Clarke Stationarity and Outer-Loop Convergence of Exact Scholtes Iterates -/

section ExactConvergence

variable {K n m1 m2 : ℕ}

/-- Coordinate-gradient characterization of Clarke stationarity `P.toCompactMPEC.IsCStationary`
in terms of the compact matrices `compactVecM`, `compactMatP`, `compactMatQ`, and `compactMatR`. -/
theorem toCompactMPEC_isCStationary_iff (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2)
    (lam : MPECIneqIdx n → ℝ) (γ ν : MPECCompIdx K n m1 m2 → ℝ) :
    P.toCompactMPEC.IsCStationary v lam γ ν ↔
      P.toCompactMPEC.IsFeasible v ∧
      (∀ j, 0 ≤ lam j) ∧ (∀ j, lam j * P.toCompactMPEC.ineqCon j v = 0) ∧
      (∀ i ∈ P.toCompactMPEC.iHSet v, γ i = 0) ∧
      (∀ i ∈ P.toCompactMPEC.iGSet v, ν i = 0) ∧
      (∀ i ∈ P.toCompactMPEC.iGHSet v, 0 ≤ γ i * ν i) ∧
      compactVecM K n m1 m2 - (∑ i, γ i • P.compactMatP i) -
        (∑ i, ν i • compactMatQ K n m1 m2 i) -
        (∑ j, lam j • compactMatR K n m1 m2 j) = 0 := by
  rw [MPEC.isCStationary_iff, MPEC.isWStationary_iff]
  have hgrad : fderiv ℝ P.toCompactMPEC.obj v -
      (∑ j, lam j • fderiv ℝ (P.toCompactMPEC.ineqCon j) v) -
      (∑ i, γ i • fderiv ℝ (P.toCompactMPEC.compG i) v) -
      (∑ i, ν i • fderiv ℝ (P.toCompactMPEC.compH i) v) = 0 ↔
      compactVecM K n m1 m2 - (∑ i, γ i • P.compactMatP i) -
        (∑ i, ν i • compactMatQ K n m1 m2 i) -
        (∑ j, lam j • compactMatR K n m1 m2 j) = 0 := by
    have hd : fderiv ℝ P.toCompactMPEC.obj v -
        (∑ j, lam j • fderiv ℝ (P.toCompactMPEC.ineqCon j) v) -
        (∑ i, γ i • fderiv ℝ (P.toCompactMPEC.compG i) v) -
        (∑ i, ν i • fderiv ℝ (P.toCompactMPEC.compH i) v) =
        dotDual (compactVecM K n m1 m2 - (∑ i, γ i • P.compactMatP i) -
          (∑ i, ν i • compactMatQ K n m1 m2 i) -
          (∑ j, lam j • compactMatR K n m1 m2 j)) := by
      simp only [fderiv_toCompactMPEC_obj, fderiv_toCompactMPEC_ineqCon,
        fderiv_toCompactMPEC_compG, fderiv_toCompactMPEC_compH, dotDual_map_sub,
        dotDual_map_sum, dotDual_map_smul]
      abel
    rw [hd, dotDual_eq_zero_iff]
  rw [hgrad]
  tauto

private lemma contDiffAt_toCompactMPEC_obj (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) :
    ContDiffAt ℝ 1 P.toCompactMPEC.obj v := by
  rw [toCompactMPEC_obj_def]
  exact (dotDual (compactVecM K n m1 m2)).contDiff.contDiffAt

private lemma contDiffAt_toCompactMPEC_ineqCon (P : SVCProblem K n m1 m2) (j : MPECIneqIdx n)
    (v : MPECVar K n m1 m2) :
    ContDiffAt ℝ 1 (P.toCompactMPEC.ineqCon j) v := by
  rw [toCompactMPEC_ineqCon_def]
  exact ((dotDual (compactMatR K n m1 m2 j)).contDiff.add contDiff_const).contDiffAt

private lemma contDiffAt_toCompactMPEC_compG (P : SVCProblem K n m1 m2)
    (i : MPECCompIdx K n m1 m2) (v : MPECVar K n m1 m2) :
    ContDiffAt ℝ 1 (P.toCompactMPEC.compG i) v := by
  rw [toCompactMPEC_compG_def]
  exact ((dotDual (P.compactMatP i)).contDiff.add contDiff_const).contDiffAt

private lemma contDiffAt_toCompactMPEC_compH (P : SVCProblem K n m1 m2)
    (i : MPECCompIdx K n m1 m2) (v : MPECVar K n m1 m2) :
    ContDiffAt ℝ 1 (P.toCompactMPEC.compH i) v := by
  rw [toCompactMPEC_compH_def]
  exact (dotDual (compactMatQ K n m1 m2 i)).contDiff.contDiffAt

/-- Unconditional outer-loop convergence of exact Scholtes KKT iterates: because `P.toCompactMPEC`
has affine objective and constraint functions, any convergent sequence of exact KKT points of
`P.scholtesNLP (τ k)` (`0 < τ k`, `τ k → 0`) converges to an MPEC-feasible Clarke-stationary point
without requiring any constraint qualification. -/
theorem tendsto_scholtes_isCStationary_unconditional (P : SVCProblem K n m1 m2)
    {τ : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τ k) (hτ_lim : Tendsto τ atTop (𝓝 0))
    {v : ℕ → MPECVar K n m1 m2} {vStar : MPECVar K n m1 m2} (hv_lim : Tendsto v atTop (𝓝 vStar))
    {lam : ℕ → MPECIneqIdx n ⊕ MPECCompIdx K n m1 m2 ⊕ MPECCompIdx K n m1 m2 ⊕
      MPECCompIdx K n m1 m2 → ℝ}
    (hkkt : ∀ k, (P.scholtesNLP (τ k)).IsKKTPoint (v k) Empty.elim (lam k)) :
    P.toCompactMPEC.IsFeasible vStar ∧
      ∃ (lamStar : MPECIneqIdx n → ℝ) (γStar νStar : MPECCompIdx K n m1 m2 → ℝ),
        P.toCompactMPEC.IsCStationary vStar lamStar γStar νStar :=
  P.toCompactMPEC.isCStationary_of_scholtes_affine
    (toCompactMPEC_obj_sub P) (toCompactMPEC_ineqCon_sub P)
    (toCompactMPEC_compG_sub P) (toCompactMPEC_compH_sub P)
    hτ_pos hτ_lim hv_lim hkkt

/-- Split-multiplier form of `tendsto_scholtes_isCStationary_unconditional` for sequences
satisfying `P.IsScholtesKKT (τ k)`. -/
theorem tendsto_isScholtesKKT_isCStationary_unconditional (P : SVCProblem K n m1 m2)
    {τ : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τ k) (hτ_lim : Tendsto τ atTop (𝓝 0))
    {v : ℕ → MPECVar K n m1 m2} {vStar : MPECVar K n m1 m2} (hv_lim : Tendsto v atTop (𝓝 vStar))
    {lamG : ℕ → MPECIneqIdx n → ℝ}
    {lamGcomp lamHcomp lamGH : ℕ → MPECCompIdx K n m1 m2 → ℝ}
    (hkkt : ∀ k, P.IsScholtesKKT (τ k) (v k) (lamG k) (lamGcomp k) (lamHcomp k) (lamGH k)) :
    P.toCompactMPEC.IsFeasible vStar ∧
      ∃ (lamStar : MPECIneqIdx n → ℝ) (γStar νStar : MPECCompIdx K n m1 m2 → ℝ),
        P.toCompactMPEC.IsCStationary vStar lamStar γStar νStar :=
  tendsto_scholtes_isCStationary_unconditional P hτ_pos hτ_lim hv_lim
    fun k ↦ (isScholtesKKT_iff_isKKTPoint P (τ k) (v k) (lamG k) (lamGcomp k)
      (lamHcomp k) (lamGH k)).1 (hkkt k)

/-- Accumulation-point convergence of exact Scholtes KKT iterates for affine MPECs: every
accumulation point `vStar` of exact KKT points of `P.scholtesNLP (τ k)` (`0 < τ k`, `τ k → 0`) is
MPEC-feasible and Clarke stationary without requiring any constraint qualification. -/
theorem isCStationary_of_scholtes_accum_unconditional (P : SVCProblem K n m1 m2)
    {τ : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τ k) (hτ_lim : Tendsto τ atTop (𝓝 0))
    {v : ℕ → MPECVar K n m1 m2} {vStar : MPECVar K n m1 m2}
    {lam : ℕ → MPECIneqIdx n ⊕ MPECCompIdx K n m1 m2 ⊕ MPECCompIdx K n m1 m2 ⊕
      MPECCompIdx K n m1 m2 → ℝ}
    (hkkt : ∀ k, (P.scholtesNLP (τ k)).IsKKTPoint (v k) Empty.elim (lam k))
    (hv_cluster : MapClusterPt vStar atTop v) :
    P.toCompactMPEC.IsFeasible vStar ∧
      ∃ (lamStar : MPECIneqIdx n → ℝ) (γStar νStar : MPECCompIdx K n m1 m2 → ℝ),
        P.toCompactMPEC.IsCStationary vStar lamStar γStar νStar := by
  obtain ⟨φ, hφ_mono, hv_sub⟩ := hv_cluster.tendsto_subseq
  exact tendsto_scholtes_isCStationary_unconditional P (fun k ↦ hτ_pos (φ k))
    (hτ_lim.comp hφ_mono.tendsto_atTop) hv_sub (fun k ↦ hkkt (φ k))

/-- Split-multiplier form of `isCStationary_of_scholtes_accum_unconditional` for sequences
satisfying `P.IsScholtesKKT (τ k)`. -/
theorem isCStationary_of_isScholtesKKT_accum_unconditional (P : SVCProblem K n m1 m2)
    {τ : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τ k) (hτ_lim : Tendsto τ atTop (𝓝 0))
    {v : ℕ → MPECVar K n m1 m2} {vStar : MPECVar K n m1 m2}
    {lamG : ℕ → MPECIneqIdx n → ℝ}
    {lamGcomp lamHcomp lamGH : ℕ → MPECCompIdx K n m1 m2 → ℝ}
    (hkkt : ∀ k, P.IsScholtesKKT (τ k) (v k) (lamG k) (lamGcomp k) (lamHcomp k) (lamGH k))
    (hv_cluster : MapClusterPt vStar atTop v) :
    P.toCompactMPEC.IsFeasible vStar ∧
      ∃ (lamStar : MPECIneqIdx n → ℝ) (γStar νStar : MPECCompIdx K n m1 m2 → ℝ),
        P.toCompactMPEC.IsCStationary vStar lamStar γStar νStar :=
  isCStationary_of_scholtes_accum_unconditional P hτ_pos hτ_lim
    (fun k ↦ (isScholtesKKT_iff_isKKTPoint P (τ k) (v k) (lamG k) (lamGcomp k)
      (lamHcomp k) (lamGH k)).1 (hkkt k))
    hv_cluster

/-- Accumulation-point convergence of exact Scholtes KKT iterates under `HasMPECMFCQ`. -/
theorem isCStationary_of_scholtes_accum_of_hasMPECMFCQ (P : SVCProblem K n m1 m2)
    {τ : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τ k) (hτ_lim : Tendsto τ atTop (𝓝 0))
    {v : ℕ → MPECVar K n m1 m2} {vStar : MPECVar K n m1 m2}
    {lam : ℕ → MPECIneqIdx n ⊕ MPECCompIdx K n m1 m2 ⊕ MPECCompIdx K n m1 m2 ⊕
      MPECCompIdx K n m1 m2 → ℝ}
    (hkkt : ∀ k, (P.scholtesNLP (τ k)).IsKKTPoint (v k) Empty.elim (lam k))
    (hv_cluster : MapClusterPt vStar atTop v) (hMFCQ : P.toCompactMPEC.HasMPECMFCQ vStar) :
    P.toCompactMPEC.IsFeasible vStar ∧
      ∃ (lamStar : MPECIneqIdx n → ℝ) (γStar νStar : MPECCompIdx K n m1 m2 → ℝ),
        P.toCompactMPEC.IsCStationary vStar lamStar γStar νStar :=
  P.toCompactMPEC.isCStationary_of_scholtes_kkt_of_hasMPECMFCQ
    (contDiffAt_toCompactMPEC_obj P vStar)
    (fun j ↦ contDiffAt_toCompactMPEC_ineqCon P j vStar)
    (fun i ↦ contDiffAt_toCompactMPEC_compG P i vStar)
    (fun i ↦ contDiffAt_toCompactMPEC_compH P i vStar)
    hτ_pos hτ_lim hkkt hv_cluster hMFCQ

/-- Outer-loop convergence of convergent exact Scholtes KKT iterates under `HasMPECMFCQ`. -/
theorem tendsto_scholtes_isCStationary_of_hasMPECMFCQ (P : SVCProblem K n m1 m2)
    {τ : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τ k) (hτ_lim : Tendsto τ atTop (𝓝 0))
    {v : ℕ → MPECVar K n m1 m2} {vStar : MPECVar K n m1 m2} (hv_lim : Tendsto v atTop (𝓝 vStar))
    {lam : ℕ → MPECIneqIdx n ⊕ MPECCompIdx K n m1 m2 ⊕ MPECCompIdx K n m1 m2 ⊕
      MPECCompIdx K n m1 m2 → ℝ}
    (hkkt : ∀ k, (P.scholtesNLP (τ k)).IsKKTPoint (v k) Empty.elim (lam k))
    (hMFCQ : P.toCompactMPEC.HasMPECMFCQ vStar) :
    P.toCompactMPEC.IsFeasible vStar ∧
      ∃ (lamStar : MPECIneqIdx n → ℝ) (γStar νStar : MPECCompIdx K n m1 m2 → ℝ),
        P.toCompactMPEC.IsCStationary vStar lamStar γStar νStar :=
  isCStationary_of_scholtes_accum_of_hasMPECMFCQ P hτ_pos hτ_lim hkkt hv_lim.mapClusterPt hMFCQ

end ExactConvergence

/-! ### 4. Inexact Scholtes KKT Stopping Criterion and Accumulation-Point Convergence -/

section InexactConvergence

variable {K n m1 m2 : ℕ}

/-- Inexact inner-loop KKT stopping condition (`z̃ ∈ Ω̃` and `‖F_τ(z̃)‖_∞ ≤ ε`) at relaxation
parameter `τ` and tolerance `ε`, with slack vector `u` approximating `τ - G(v) ⊙ H(v)`. -/
def SVCProblem.IsInexactScholtesKKT (P : SVCProblem K n m1 m2) (τ ε : ℝ)
    (v : MPECVar K n m1 m2) (lamG : MPECIneqIdx n → ℝ)
    (lamGcomp lamHcomp lamGH u : MPECCompIdx K n m1 m2 → ℝ) : Prop :=
  ‖P.scholtesLagrangianGrad v lamG lamGcomp lamHcomp lamGH‖ ≤ ε ∧
  (∀ i, |u i - (τ - P.toCompactMPEC.compG i v * P.toCompactMPEC.compH i v)| ≤ ε) ∧
  (∀ j, 0 ≤ lamG j ∧ 0 ≤ P.toCompactMPEC.ineqCon j v ∧
    min (lamG j) (P.toCompactMPEC.ineqCon j v) ≤ ε) ∧
  (∀ i, 0 ≤ lamGcomp i ∧ 0 ≤ P.toCompactMPEC.compG i v ∧
    min (lamGcomp i) (P.toCompactMPEC.compG i v) ≤ ε) ∧
  (∀ i, 0 ≤ lamHcomp i ∧ 0 ≤ P.toCompactMPEC.compH i v ∧
    min (lamHcomp i) (P.toCompactMPEC.compH i v) ≤ ε) ∧
  (∀ i, 0 ≤ lamGH i ∧ 0 ≤ u i ∧ min (lamGH i) (u i) ≤ ε)

lemma SVCProblem.isInexactScholtesKKT_def (P : SVCProblem K n m1 m2) (τ ε : ℝ)
    (v : MPECVar K n m1 m2) (lamG : MPECIneqIdx n → ℝ)
    (lamGcomp lamHcomp lamGH u : MPECCompIdx K n m1 m2 → ℝ) :
    P.IsInexactScholtesKKT τ ε v lamG lamGcomp lamHcomp lamGH u =
      (‖P.scholtesLagrangianGrad v lamG lamGcomp lamHcomp lamGH‖ ≤ ε ∧
        (∀ i, |u i - (τ - P.toCompactMPEC.compG i v * P.toCompactMPEC.compH i v)| ≤ ε) ∧
        (∀ j, 0 ≤ lamG j ∧ 0 ≤ P.toCompactMPEC.ineqCon j v ∧
          min (lamG j) (P.toCompactMPEC.ineqCon j v) ≤ ε) ∧
        (∀ i, 0 ≤ lamGcomp i ∧ 0 ≤ P.toCompactMPEC.compG i v ∧
          min (lamGcomp i) (P.toCompactMPEC.compG i v) ≤ ε) ∧
        (∀ i, 0 ≤ lamHcomp i ∧ 0 ≤ P.toCompactMPEC.compH i v ∧
          min (lamHcomp i) (P.toCompactMPEC.compH i v) ≤ ε) ∧
        (∀ i, 0 ≤ lamGH i ∧ 0 ≤ u i ∧ min (lamGH i) (u i) ≤ ε)) := rfl

@[simp, grind =] lemma SVCProblem.isInexactScholtesKKT_iff (P : SVCProblem K n m1 m2) (τ ε : ℝ)
    (v : MPECVar K n m1 m2) (lamG : MPECIneqIdx n → ℝ)
    (lamGcomp lamHcomp lamGH u : MPECCompIdx K n m1 m2 → ℝ) :
    P.IsInexactScholtesKKT τ ε v lamG lamGcomp lamHcomp lamGH u ↔
      ‖P.scholtesLagrangianGrad v lamG lamGcomp lamHcomp lamGH‖ ≤ ε ∧
      (∀ i, |u i - (τ - P.toCompactMPEC.compG i v * P.toCompactMPEC.compH i v)| ≤ ε) ∧
      (∀ j, 0 ≤ lamG j ∧ 0 ≤ P.toCompactMPEC.ineqCon j v ∧
        min (lamG j) (P.toCompactMPEC.ineqCon j v) ≤ ε) ∧
      (∀ i, 0 ≤ lamGcomp i ∧ 0 ≤ P.toCompactMPEC.compG i v ∧
        min (lamGcomp i) (P.toCompactMPEC.compG i v) ≤ ε) ∧
      (∀ i, 0 ≤ lamHcomp i ∧ 0 ≤ P.toCompactMPEC.compH i v ∧
        min (lamHcomp i) (P.toCompactMPEC.compH i v) ≤ ε) ∧
      (∀ i, 0 ≤ lamGH i ∧ 0 ≤ u i ∧ min (lamGH i) (u i) ≤ ε) := Iff.rfl

/-- Any tolerance `ε` admitting an `IsInexactScholtesKKT` iterate is nonnegative. -/
theorem SVCProblem.IsInexactScholtesKKT.eps_nonneg {P : SVCProblem K n m1 m2} {τ ε : ℝ}
    {v : MPECVar K n m1 m2} {lamG : MPECIneqIdx n → ℝ}
    {lamGcomp lamHcomp lamGH u : MPECCompIdx K n m1 m2 → ℝ}
    (h : P.IsInexactScholtesKKT τ ε v lamG lamGcomp lamHcomp lamGH u) : 0 ≤ ε :=
  (norm_nonneg _).trans h.1

/-- At zero tolerance `ε = 0`, `IsInexactScholtesKKT` reduces to `IsScholtesKKT` together with
exact slack equality `u i = τ - G_i(v) * H_i(v)`. -/
theorem isInexactScholtesKKT_zero_iff_isScholtesKKT (P : SVCProblem K n m1 m2) (τ : ℝ)
    (v : MPECVar K n m1 m2) (lamG : MPECIneqIdx n → ℝ)
    (lamGcomp lamHcomp lamGH u : MPECCompIdx K n m1 m2 → ℝ) :
    P.IsInexactScholtesKKT τ 0 v lamG lamGcomp lamHcomp lamGH u ↔
      P.IsScholtesKKT τ v lamG lamGcomp lamHcomp lamGH ∧
        ∀ i, u i = τ - P.toCompactMPEC.compG i v * P.toCompactMPEC.compH i v := by
  rw [SVCProblem.isInexactScholtesKKT_iff, isScholtesKKT_iff_min_eq_zero]
  have hnorm : ‖P.scholtesLagrangianGrad v lamG lamGcomp lamHcomp lamGH‖ ≤ 0 ↔
      P.scholtesLagrangianGrad v lamG lamGcomp lamHcomp lamGH = 0 := norm_le_zero_iff
  have hu : (∀ i, |u i - (τ - P.toCompactMPEC.compG i v * P.toCompactMPEC.compH i v)| ≤ 0) ↔
      ∀ i, u i = τ - P.toCompactMPEC.compG i v * P.toCompactMPEC.compH i v :=
    forall_congr' fun _ ↦ (abs_nonpos_iff.trans sub_eq_zero)
  have hmin : ∀ a b : ℝ, (0 ≤ a ∧ 0 ≤ b ∧ min a b ≤ 0) ↔ min a b = 0 := fun a b ↦
    ⟨fun ⟨ha, hb, hm⟩ ↦ le_antisymm hm (le_min ha hb),
      fun hm ↦ ⟨hm ▸ min_le_left a b, hm ▸ min_le_right a b, hm.le⟩⟩
  rw [hnorm, hu]
  simp only [hmin]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨h1, h3, h4, h5, fun i ↦ by rw [← h2 i]; exact h6 i⟩, h2⟩
  · rintro ⟨⟨h1, h3, h4, h5, h6⟩, h2⟩
    exact ⟨h1, h2, h3, h4, h5, fun i ↦ by rw [h2 i]; exact h6 i⟩

/-- Any exact `IsScholtesKKT` iterate with exact slack `u i = τ - G_i(v) * H_i(v)` satisfies
`IsInexactScholtesKKT τ ε` for every `0 ≤ ε`. -/
theorem SVCProblem.IsScholtesKKT.isInexactScholtesKKT {P : SVCProblem K n m1 m2} {τ ε : ℝ}
    {v : MPECVar K n m1 m2} {lamG : MPECIneqIdx n → ℝ}
    {lamGcomp lamHcomp lamGH : MPECCompIdx K n m1 m2 → ℝ}
    (hkkt : P.IsScholtesKKT τ v lamG lamGcomp lamHcomp lamGH) (hε : 0 ≤ ε) :
    P.IsInexactScholtesKKT τ ε v lamG lamGcomp lamHcomp lamGH
      (fun i ↦ τ - P.toCompactMPEC.compG i v * P.toCompactMPEC.compH i v) := by
  obtain ⟨hgrad, hmg, hmG, hmH, hmGH⟩ := (isScholtesKKT_iff_min_eq_zero P τ v lamG lamGcomp
    lamHcomp lamGH).1 hkkt
  refine ⟨by simp [hgrad, hε], fun _ ↦ by simp [hε],
    fun j ↦ ⟨(hmg j) ▸ min_le_left _ _, (hmg j) ▸ min_le_right _ _, (hmg j).trans_le hε⟩,
    fun i ↦ ⟨(hmG i) ▸ min_le_left _ _, (hmG i) ▸ min_le_right _ _, (hmG i).trans_le hε⟩,
    fun i ↦ ⟨(hmH i) ▸ min_le_left _ _, (hmH i) ▸ min_le_right _ _, (hmH i).trans_le hε⟩,
    fun i ↦ ⟨(hmGH i) ▸ min_le_left _ _, (hmGH i) ▸ min_le_right _ _, (hmGH i).trans_le hε⟩⟩

/-- Dual operator-norm stationarity bounds imply `IsInexactScholtesKKT` on `MPECVar K n m1 m2`. -/
theorem isInexactScholtesKKT_of_norm_fderiv_le (P : SVCProblem K n m1 m2) {τ ε : ℝ}
    {v : MPECVar K n m1 m2} {lamG : MPECIneqIdx n → ℝ}
    {lamGcomp lamHcomp lamGH u : MPECCompIdx K n m1 m2 → ℝ}
    (hstat : ‖fderiv ℝ (fun w ↦ P.scholtesLagrangian τ w lamG lamGcomp lamHcomp lamGH) v‖ ≤ ε)
    (hu : ∀ i, |u i - (τ - P.toCompactMPEC.compG i v * P.toCompactMPEC.compH i v)| ≤ ε)
    (hg : ∀ j, 0 ≤ lamG j ∧ 0 ≤ P.toCompactMPEC.ineqCon j v ∧
      min (lamG j) (P.toCompactMPEC.ineqCon j v) ≤ ε)
    (hG : ∀ i, 0 ≤ lamGcomp i ∧ 0 ≤ P.toCompactMPEC.compG i v ∧
      min (lamGcomp i) (P.toCompactMPEC.compG i v) ≤ ε)
    (hH : ∀ i, 0 ≤ lamHcomp i ∧ 0 ≤ P.toCompactMPEC.compH i v ∧
      min (lamHcomp i) (P.toCompactMPEC.compH i v) ≤ ε)
    (hGH : ∀ i, 0 ≤ lamGH i ∧ 0 ≤ u i ∧ min (lamGH i) (u i) ≤ ε) :
    P.IsInexactScholtesKKT τ ε v lamG lamGcomp lamHcomp lamGH u := by
  rw [fderiv_scholtesLagrangian] at hstat
  exact ⟨(norm_le_norm_dotDual _).trans hstat, hu, hg, hG, hH, hGH⟩

/-- Outer-loop convergence of inexact Scholtes KKT iterates: for any sequence of `ε_k`-inexact
Scholtes KKT points with `0 < τ k`, `τ k → 0`, and `ε =O[atTop] fun k ↦ (τ k) ^ 2`, every
accumulation point `vStar` of `v` at which `P.toCompactMPEC.HasMPECMFCQ vStar` holds is
MPEC-feasible and Clarke stationary. -/
theorem isCStationary_of_inexact_scholtes_accum_of_hasMPECMFCQ (P : SVCProblem K n m1 m2)
    {τ ε : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τ k) (hτ_lim : Tendsto τ atTop (𝓝 0))
    (hε : ε =O[atTop] fun k ↦ (τ k) ^ 2)
    {v : ℕ → MPECVar K n m1 m2} {lamG : ℕ → MPECIneqIdx n → ℝ}
    {lamGcomp lamHcomp lamGH u : ℕ → MPECCompIdx K n m1 m2 → ℝ}
    (hinexact : ∀ k, P.IsInexactScholtesKKT (τ k) (ε k) (v k) (lamG k) (lamGcomp k)
      (lamHcomp k) (lamGH k) (u k))
    {vStar : MPECVar K n m1 m2} (hv_cluster : MapClusterPt vStar atTop v)
    (hMFCQ : P.toCompactMPEC.HasMPECMFCQ vStar) :
    P.toCompactMPEC.IsFeasible vStar ∧
      ∃ (lamStar : MPECIneqIdx n → ℝ) (γStar νStar : MPECCompIdx K n m1 m2 → ℝ),
        P.toCompactMPEC.IsCStationary vStar lamStar γStar νStar := by
  let N : ℝ := max 1 (Fintype.card (MPECVarIdx K n m1 m2) : ℝ)
  let ε' : ℕ → ℝ := fun k ↦ N * ε k
  have hε_le : ∀ k, ε k ≤ ε' k := fun k ↦ by
    have hnn : 0 ≤ ε k := (hinexact k).eps_nonneg
    calc ε k = 1 * ε k := (one_mul _).symm
      _ ≤ N * ε k := mul_le_mul_of_nonneg_right (le_max_left 1 _) hnn
  have hε' : ε' =O[atTop] fun k ↦ (τ k) ^ 2 := hε.const_mul_left N
  refine P.toCompactMPEC.isCStationary_of_scholtes_inexact_of_hasMPECMFCQ
    (contDiffAt_toCompactMPEC_obj P vStar)
    (fun j ↦ contDiffAt_toCompactMPEC_ineqCon P j vStar)
    (fun i ↦ contDiffAt_toCompactMPEC_compG P i vStar)
    (fun i ↦ contDiffAt_toCompactMPEC_compH P i vStar)
    hτ_pos hτ_lim hε'
    (lamG := lamG) (lamGcomp := lamGcomp) (lamHcomp := lamHcomp) (lamGH := lamGH) (u := u)
    (fun k ↦ ?_)
    (fun k j ↦ ⟨((hinexact k).2.2.1 j).1, ((hinexact k).2.2.1 j).2.1,
      ((hinexact k).2.2.1 j).2.2.trans (hε_le k)⟩)
    (fun k i ↦ ⟨((hinexact k).2.2.2.1 i).1, ((hinexact k).2.2.2.1 i).2.1,
      ((hinexact k).2.2.2.1 i).2.2.trans (hε_le k)⟩)
    (fun k i ↦ ⟨((hinexact k).2.2.2.2.1 i).1, ((hinexact k).2.2.2.2.1 i).2.1,
      ((hinexact k).2.2.2.2.1 i).2.2.trans (hε_le k)⟩)
    (fun k i ↦ ⟨((hinexact k).2.2.2.2.2 i).1, ((hinexact k).2.2.2.2.2 i).2.1,
      ((hinexact k).2.2.2.2.2 i).2.2.trans (hε_le k)⟩)
    (fun k i ↦ ((hinexact k).2.1 i).trans (hε_le k))
    hv_cluster hMFCQ
  rw [← dotDual_scholtesLagrangianGrad]
  calc ‖dotDual (P.scholtesLagrangianGrad (v k) (lamG k) (lamGcomp k) (lamHcomp k) (lamGH k))‖
      ≤ (Fintype.card (MPECVarIdx K n m1 m2) : ℝ) *
          ‖P.scholtesLagrangianGrad (v k) (lamG k) (lamGcomp k) (lamHcomp k) (lamGH k)‖ :=
        norm_dotDual_le_card_mul_norm _
    _ ≤ N * ‖P.scholtesLagrangianGrad (v k) (lamG k) (lamGcomp k) (lamHcomp k) (lamGH k)‖ :=
        mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg _)
    _ ≤ N * ε k := mul_le_mul_of_nonneg_left (hinexact k).1
        (le_trans zero_le_one (le_max_left 1 _))

/-- Explicit quadratic-tolerance form (`∃ C, ∀ k, ε k ≤ C * (τ k) ^ 2`) of
`isCStationary_of_inexact_scholtes_accum_of_hasMPECMFCQ`. -/
theorem isCStationary_of_inexact_scholtes_accum_of_le_sq_of_hasMPECMFCQ (P : SVCProblem K n m1 m2)
    {τ ε : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τ k) (hτ_lim : Tendsto τ atTop (𝓝 0))
    (hε_sq : ∃ C : ℝ, ∀ k, ε k ≤ C * (τ k) ^ 2)
    {v : ℕ → MPECVar K n m1 m2} {lamG : ℕ → MPECIneqIdx n → ℝ}
    {lamGcomp lamHcomp lamGH u : ℕ → MPECCompIdx K n m1 m2 → ℝ}
    (hinexact : ∀ k, P.IsInexactScholtesKKT (τ k) (ε k) (v k) (lamG k) (lamGcomp k)
      (lamHcomp k) (lamGH k) (u k))
    {vStar : MPECVar K n m1 m2} (hv_cluster : MapClusterPt vStar atTop v)
    (hMFCQ : P.toCompactMPEC.HasMPECMFCQ vStar) :
    P.toCompactMPEC.IsFeasible vStar ∧
      ∃ (lamStar : MPECIneqIdx n → ℝ) (γStar νStar : MPECCompIdx K n m1 m2 → ℝ),
        P.toCompactMPEC.IsCStationary vStar lamStar γStar νStar := by
  obtain ⟨C, hC⟩ := hε_sq
  have hεO : ε =O[atTop] fun k ↦ (τ k) ^ 2 := IsBigO.of_bound (max C 0) <|
    Eventually.of_forall fun k ↦ by
      have hnn : 0 ≤ ε k := (hinexact k).eps_nonneg
      rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (sq_nonneg (τ k))]
      exact (hC k).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg (τ k)))
  exact isCStationary_of_inexact_scholtes_accum_of_hasMPECMFCQ P hτ_pos hτ_lim hεO hinexact
    hv_cluster hMFCQ

/-- Primal feasibility of any accumulation point `vStar` of inexact Scholtes KKT iterates
satisfying `0 < τ k`, `τ k → 0`, and `ε =O[atTop] fun k ↦ (τ k) ^ 2`. -/
theorem isFeasible_of_inexact_scholtes_accum (P : SVCProblem K n m1 m2)
    {τ ε : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τ k) (hτ_lim : Tendsto τ atTop (𝓝 0))
    (hε : ε =O[atTop] fun k ↦ (τ k) ^ 2)
    {v : ℕ → MPECVar K n m1 m2} {lamG : ℕ → MPECIneqIdx n → ℝ}
    {lamGcomp lamHcomp lamGH u : ℕ → MPECCompIdx K n m1 m2 → ℝ}
    (hinexact : ∀ k, P.IsInexactScholtesKKT (τ k) (ε k) (v k) (lamG k) (lamGcomp k)
      (lamHcomp k) (lamGH k) (u k))
    {vStar : MPECVar K n m1 m2} (hv_cluster : MapClusterPt vStar atTop v) :
    P.toCompactMPEC.IsFeasible vStar := by
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := hε.bound
    refine squeeze_zero' (g := fun k ↦ C * (τ k) ^ 2)
      (Eventually.of_forall fun k ↦ (hinexact k).eps_nonneg) ?_ ?_
    · refine hC.mono fun k hk ↦ ?_
      rw [Real.norm_of_nonneg (hinexact k).eps_nonneg,
        Real.norm_of_nonneg (sq_pos_of_pos (hτ_pos k)).le] at hk
      exact hk
    · have h0 : C * ((0 : ℝ) * 0) = 0 := by ring
      exact h0 ▸ ((hτ_lim.mul hτ_lim).congr fun k ↦ (sq (τ k)).symm).const_mul C
  obtain ⟨φ, hφ_mono, hv_sub⟩ := hv_cluster.tendsto_subseq
  have hτ_sub : Tendsto (τ ∘ φ) atTop (𝓝 0) := hτ_lim.comp hφ_mono.tendsto_atTop
  have hε_sub : Tendsto (ε ∘ φ) atTop (𝓝 0) := hε_lim.comp hφ_mono.tendsto_atTop
  have hineq_cont : ∀ j, ContinuousAt (P.toCompactMPEC.ineqCon j) vStar := fun j ↦
    (hasFDerivAt_toCompactMPEC_ineqCon P j vStar).continuousAt
  have hG_cont : ∀ i, ContinuousAt (P.toCompactMPEC.compG i) vStar := fun i ↦
    (hasFDerivAt_toCompactMPEC_compG P i vStar).continuousAt
  have hH_cont : ∀ i, ContinuousAt (P.toCompactMPEC.compH i) vStar := fun i ↦
    (hasFDerivAt_toCompactMPEC_compH P i vStar).continuousAt
  rw [MPEC.isFeasible_iff]
  refine ⟨fun j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · exact le_of_tendsto_of_tendsto' tendsto_const_nhds
      ((hineq_cont j).tendsto.comp hv_sub)
      fun k ↦ ((hinexact (φ k)).2.2.1 j).2.1
  · exact le_of_tendsto_of_tendsto' tendsto_const_nhds
      ((hG_cont i).tendsto.comp hv_sub)
      fun k ↦ ((hinexact (φ k)).2.2.2.1 i).2.1
  · exact le_of_tendsto_of_tendsto' tendsto_const_nhds
      ((hH_cont i).tendsto.comp hv_sub)
      fun k ↦ ((hinexact (φ k)).2.2.2.2.1 i).2.1
  · have hnonneg : 0 ≤ P.toCompactMPEC.compG i vStar * P.toCompactMPEC.compH i vStar :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds
        (((hG_cont i).mul (hH_cont i)).tendsto.comp hv_sub)
        fun k ↦ mul_nonneg ((hinexact (φ k)).2.2.2.1 i).2.1
          ((hinexact (φ k)).2.2.2.2.1 i).2.1
    have hle : P.toCompactMPEC.compG i vStar * P.toCompactMPEC.compH i vStar ≤ 0 := by
      have hlim0 : Tendsto (fun k ↦ τ (φ k) + ε (φ k)) atTop (𝓝 0) := by
        simpa using hτ_sub.add hε_sub
      refine le_of_tendsto_of_tendsto'
        (((hG_cont i).mul (hH_cont i)).tendsto.comp hv_sub) hlim0 fun k ↦ ?_
      have hu0 : 0 ≤ u (φ k) i := ((hinexact (φ k)).2.2.2.2.2 i).2.1
      have habs := (abs_le.mp ((hinexact (φ k)).2.1 i)).2
      dsimp only [Function.comp_apply, Pi.mul_apply]
      linarith
    exact le_antisymm hle hnonneg

/-- End-to-end outer-loop convergence of inexact Scholtes KKT iterates under Theorem 1's
explicit problem-data hypotheses: strict hyperparameter box bounds `C_lb < C_ub` and
`w̄_lb < w̄_ub`, validation non-boundary `x_iᵀ w^t ≠ 0`, strict feature bounds `-w̄ < w^t < w̄`,
positive definiteness of `B̄`, and `P.toCompactMPEC.iGHSet vStar = ∅`. -/
theorem isCStationary_of_inexact_scholtes_accum_of_strict_bounds_of_posDef_of_iGHSet_eq_empty
    (P : SVCProblem K n m1 m2) (hK : 0 < K) (hm1 : 0 < m1)
    {τ ε : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τ k) (hτ_lim : Tendsto τ atTop (𝓝 0))
    (hε : ε =O[atTop] fun k ↦ (τ k) ^ 2)
    {v : ℕ → MPECVar K n m1 m2} {lamG : ℕ → MPECIneqIdx n → ℝ}
    {lamGcomp lamHcomp lamGH u : ℕ → MPECCompIdx K n m1 m2 → ℝ}
    (hinexact : ∀ k, P.IsInexactScholtesKKT (τ k) (ε k) (v k) (lamG k) (lamGcomp k)
      (lamHcomp k) (lamGH k) (u k))
    {vStar : MPECVar K n m1 m2} (hv_cluster : MapClusterPt vStar atTop v)
    (hcBox : P.cLb < P.cUb)
    (hwbarBox : ∀ j, P.wbarLb j < P.wbarUb j)
    (hnb : ∀ (t : Fin K) (i : Fin m1),
      P.xVal t i ⬝ᵥ P.wHat t (vStar.alpha t) (vStar.beta t) (vStar.gamma t) ≠ 0)
    (hwStrict : ∀ (t : Fin K) (j : Fin n),
      -vStar.wbar j < P.wHat t (vStar.alpha t) (vStar.beta t) (vStar.gamma t) j ∧
        P.wHat t (vStar.alpha t) (vStar.beta t) (vStar.gamma t) j < vStar.wbar j)
    (hBBar : (P.bBarMatrix vStar).PosDef)
    (hempty : P.toCompactMPEC.iGHSet vStar = ∅) :
    P.toCompactMPEC.IsFeasible vStar ∧
      ∃ (lamStar : MPECIneqIdx n → ℝ) (γStar νStar : MPECCompIdx K n m1 m2 → ℝ),
        P.toCompactMPEC.IsCStationary vStar lamStar γStar νStar := by
  have hv_feas : P.toCompactMPEC.IsFeasible vStar :=
    isFeasible_of_inexact_scholtes_accum P hτ_pos hτ_lim hε hinexact hv_cluster
  have hMFCQ : P.toCompactMPEC.HasMPECMFCQ vStar :=
    P.hasMPECMFCQ_of_strict_bounds_of_posDef_of_iGHSet_eq_empty hK hm1 hv_feas hcBox hwbarBox
      hnb hwStrict hBBar hempty
  exact isCStationary_of_inexact_scholtes_accum_of_hasMPECMFCQ P hτ_pos hτ_lim hε hinexact
    hv_cluster hMFCQ

end InexactConvergence

/-! ### 5. Intended-Domain Non-Vacuity Witness -/

section Witness

private def witnessSVC : SVCProblem 1 1 1 1 where
  xVal _ _ _ := 1
  yVal _ _ := 1
  yVal_pm _ _ := Or.inl rfl
  xTrain _ _ _ := 1
  yTrain _ _ := 1
  yTrain_pm _ _ := Or.inl rfl
  cLb := 1
  cUb := 3
  cLb_nonneg := zero_le_one
  cUb_nonneg := by norm_num
  wbarLb _ := 1
  wbarUb _ := 3
  wbarLb_nonneg _ := zero_le_one
  wbarUb_nonneg _ := by norm_num

private def witnessPt (cVal zetaVal : ℝ) : MPECVar 1 1 1 1
  | .C => cVal
  | .wbar _ => 2
  | .zeta _ _ => zetaVal
  | .z _ _ => 0
  | .alpha _ _ => 1
  | .xi _ _ => 0
  | .beta _ _ => 0
  | .gamma _ _ => 0

private def witnessLamH : MPECCompIdx 1 1 1 1 → ℝ
  | .part1 _ _ => 1
  | _ => 0

private lemma witnessSVC_wHat (v : MPECVar 1 1 1 1) (t j : Fin 1) :
    witnessSVC.wHat t (v.alpha t) (v.beta t) (v.gamma t) j =
      v (.alpha t 0) + v (.beta t j) - v (.gamma t j) := by
  rw [Subsingleton.elim t 0, Subsingleton.elim j 0, SVCProblem.wHat_apply]
  simp [witnessSVC]

private lemma witnessSVC_ineqCon (cVal zetaVal : ℝ) (j : MPECIneqIdx 1) :
    witnessSVC.toCompactMPEC.ineqCon j (witnessPt cVal zetaVal) =
      match j with
      | .cUpper => 3 - cVal
      | .cLower => cVal - 1
      | .wbarUpper _ => 1
      | .wbarLower _ => 1 := by
  cases j <;> simp [witnessSVC, witnessPt] <;> norm_num

private lemma witnessSVC_compG (cVal zetaVal : ℝ) (i : MPECCompIdx 1 1 1 1) :
    witnessSVC.toCompactMPEC.compG i (witnessPt cVal zetaVal) =
      match i with
      | .part1 _ _ => 1
      | .part2 _ _ => 1 - zetaVal
      | .part3 _ _ => 0
      | .part4 _ _ => cVal - 1
      | .part5 _ _ => 3
      | .part6 _ _ => 1 := by
  cases i with
  | part1 t k =>
    simp [toCompactMPEC_compG_part1, witnessSVC, witnessPt,
      dotProduct, Subsingleton.elim k 0]
  | part2 t k => simp [witnessPt]
  | part3 t k =>
    simp [toCompactMPEC_compG_part3, witnessSVC, witnessPt,
      dotProduct, Subsingleton.elim k 0]
  | part4 t k => simp [witnessPt]
  | part5 t k =>
    simp [toCompactMPEC_compG_part5, witnessSVC, witnessPt]
    norm_num
  | part6 t k =>
    simp [toCompactMPEC_compG_part6, witnessSVC, witnessPt]
    norm_num

private lemma witnessSVC_compH (cVal zetaVal : ℝ) (i : MPECCompIdx 1 1 1 1) :
    witnessSVC.toCompactMPEC.compH i (witnessPt cVal zetaVal) =
      match i with
      | .part1 _ _ => zetaVal
      | .part3 _ _ => 1
      | _ => 0 := by
  cases i <;> simp [witnessPt]

private lemma witnessSVC_grad_zero (w : MPECVar 1 1 1 1) :
    witnessSVC.scholtesLagrangianGrad w 0 0 witnessLamH 0 = 0 := by
  rw [← dotDual_eq_zero_iff, dotDual_scholtesLagrangianGrad]
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero, add_zero]
  ext d
  have hobj : (fderiv ℝ witnessSVC.toCompactMPEC.obj w) d = d (.zeta 0 0) := by
    have hsub := toCompactMPEC_obj_sub witnessSVC d 0
    rw [sub_zero] at hsub
    rw [fderiv_toCompactMPEC_obj, ← hsub]
    simp
  have hsum : (∑ i : MPECCompIdx 1 1 1 1,
      witnessLamH i • fderiv ℝ (witnessSVC.toCompactMPEC.compH i) w) d = d (.zeta 0 0) := by
    rw [Finset.sum_eq_single (.part1 0 0)
      (fun i _ hi ↦ by
        cases i with
        | part1 t k =>
          exact absurd (by rw [Subsingleton.elim t 0, Subsingleton.elim k 0]) hi
        | _ => simp [witnessLamH])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hsub := toCompactMPEC_compH_sub witnessSVC (.part1 0 0) d 0
    rw [sub_zero] at hsub
    rw [show witnessLamH (.part1 0 0) = 1 from rfl, one_smul, fderiv_toCompactMPEC_compH, ← hsub]
    simp
  rw [sub_apply, hobj, hsum, sub_self, zero_apply]

/-- Concrete non-degenerate `SVCProblem 1 1 1 1` witness simultaneously inhabiting `HasMPECMFCQ`,
strictly varying exact Scholtes KKT iterates, and strictly positive-tolerance inexact Scholtes KKT
iterates converging to a Clarke-stationary limit with nonzero classifier weights. -/
theorem exists_nontrivial_scholtes_convergence_witness :
    ∃ (P : SVCProblem 1 1 1 1) (τ ε : ℕ → ℝ) (vExact vInexact : ℕ → MPECVar 1 1 1 1)
      (vStar : MPECVar 1 1 1 1) (lamHcomp : MPECCompIdx 1 1 1 1 → ℝ)
      (u : ℕ → MPECCompIdx 1 1 1 1 → ℝ),
      (∀ k, 0 < τ k) ∧ (∀ k, 0 < ε k) ∧ Tendsto τ atTop (𝓝 0) ∧
      (∀ k, ε k ≤ (τ k) ^ 2) ∧
      (∀ k, vExact k ≠ vStar) ∧ (∀ k, vInexact k ≠ vStar) ∧
      Tendsto vExact atTop (𝓝 vStar) ∧ Tendsto vInexact atTop (𝓝 vStar) ∧
      (∀ k, P.IsScholtesKKT (τ k) (vExact k) 0 0 lamHcomp 0) ∧
      (∀ k, P.IsInexactScholtesKKT (τ k) (ε k) (vInexact k) 0 0 lamHcomp 0 (u k)) ∧
      P.toCompactMPEC.HasMPECMFCQ vStar ∧
      P.wHat 0 (vStar.alpha 0) (vStar.beta 0) (vStar.gamma 0) 0 ≠ 0 ∧
      P.toCompactMPEC.IsFeasible vStar ∧
      ∃ lamStar γStar νStar, P.toCompactMPEC.IsCStationary vStar lamStar γStar νStar := by
  classical
  let τ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  let ε : ℕ → ℝ := fun k ↦ (τ k) ^ 2
  let vStar : MPECVar 1 1 1 1 := witnessPt 2 0
  let vExact : ℕ → MPECVar 1 1 1 1 := fun k ↦ witnessPt (2 + τ k) 0
  let vInexact : ℕ → MPECVar 1 1 1 1 := fun k ↦ witnessPt (2 + τ k) (ε k)
  let u : ℕ → MPECCompIdx 1 1 1 1 → ℝ := fun k i ↦
    τ k - witnessSVC.toCompactMPEC.compG i (vInexact k) *
      witnessSVC.toCompactMPEC.compH i (vInexact k)
  have hτ_pos : ∀ k, 0 < τ k := fun k ↦ by dsimp only [τ]; positivity
  have hτ_le : ∀ k, τ k ≤ 1 / 2 := fun k ↦
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hτ_lim : Tendsto τ atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    exact h1.congr fun k ↦ by dsimp only [τ]; push_cast; ring
  have hkkt_ex : ∀ k, witnessSVC.IsScholtesKKT (τ k) (vExact k) 0 0 witnessLamH 0 := fun k ↦ by
    rw [isScholtesKKT_iff_compl_slackness]
    have hτk := hτ_pos k; have hτh := hτ_le k
    refine ⟨witnessSVC_grad_zero _,
      fun j ↦ by rw [witnessSVC_ineqCon]; cases j <;> linarith,
      fun _ ↦ le_rfl, fun _ ↦ zero_mul _,
      fun i ↦ by rw [witnessSVC_compG]; cases i <;> linarith,
      fun _ ↦ le_rfl, fun _ ↦ zero_mul _,
      fun i ↦ by rw [witnessSVC_compH]; cases i <;> linarith,
      fun i ↦ by cases i <;> simp [witnessLamH],
      fun i ↦ by rw [witnessSVC_compH]; cases i <;> simp [witnessLamH],
      fun i ↦ by rw [witnessSVC_compG, witnessSVC_compH]; cases i <;> nlinarith,
      fun _ ↦ le_rfl, fun _ ↦ zero_mul _⟩
  have hkkt_inex : ∀ k, witnessSVC.IsInexactScholtesKKT (τ k) (ε k) (vInexact k) 0 0
      witnessLamH 0 (u k) := fun k ↦ by
    have hτk := hτ_pos k; have hτh := hτ_le k
    have hεk : 0 ≤ ε k := sq_nonneg (τ k)
    have hε_le_τ : ε k ≤ τ k := by dsimp only [ε]; nlinarith
    refine ⟨by simp [witnessSVC_grad_zero, hεk], fun _ ↦ by simp [u, hεk],
      fun j ↦ ⟨le_rfl, by rw [witnessSVC_ineqCon]; cases j <;> linarith,
        (min_le_left _ _).trans hεk⟩,
      fun i ↦ ⟨le_rfl, by rw [witnessSVC_compG]; cases i <;> linarith,
        (min_le_left _ _).trans hεk⟩,
      fun i ↦ ⟨by cases i <;> simp [witnessLamH],
        by rw [witnessSVC_compH]; cases i <;> linarith,
        by rw [witnessSVC_compH]; cases i <;> simp [witnessLamH, hεk, min_le_right 1 (ε k)]⟩,
      fun i ↦ ⟨le_rfl, by
        dsimp only [u]
        rw [witnessSVC_compG, witnessSVC_compH]
        cases i <;> nlinarith, (min_le_left _ _).trans hεk⟩⟩
  have hvEx_lim : Tendsto vExact atTop (𝓝 vStar) :=
    tendsto_pi_nhds.2 fun c ↦ by
      cases c with
      | C => simpa [vExact, vStar, witnessPt] using tendsto_const_nhds.add hτ_lim
      | _ => simp [vExact, vStar, witnessPt]
  have hvIn_lim : Tendsto vInexact atTop (𝓝 vStar) :=
    tendsto_pi_nhds.2 fun c ↦ by
      cases c with
      | C => simpa [vInexact, vStar, witnessPt] using tendsto_const_nhds.add hτ_lim
      | zeta t i => simpa [vInexact, vStar, witnessPt, ε] using hτ_lim.pow 2
      | _ => simp [vInexact, vStar, witnessPt]
  have hmfcq : witnessSVC.toCompactMPEC.HasMPECMFCQ vStar := by
    rw [MPEC.hasMPECMFCQ_iff, positiveLinearIndependent_iff_fintype]
    intro a b _ hsum
    have ha0 : a = 0 := funext fun ⟨j, hj⟩ ↦ by
      rw [MPEC.mem_igSet_iff, witnessSVC_ineqCon] at hj
      cases j <;> norm_num at hj
    rw [ha0] at hsum
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hsum
    have hnotG : ∀ i : MPECCompIdx 1 1 1 1,
        i ∈ witnessSVC.toCompactMPEC.iGSet vStar ∪ witnessSVC.toCompactMPEC.iGHSet vStar ↔
          i = .part3 0 0 := fun i ↦ by
      simp only [Set.mem_union, MPEC.mem_iGSet_iff, MPEC.mem_iGHSet_iff, vStar,
        witnessSVC_compG, witnessSVC_compH]
      cases i with
      | part3 t k =>
        rw [Subsingleton.elim t 0, Subsingleton.elim k 0]; norm_num
      | _ => norm_num
    have hnotH3 : (.part3 0 0 : MPECCompIdx 1 1 1 1) ∉
        witnessSVC.toCompactMPEC.iHSet vStar ∪ witnessSVC.toCompactMPEC.iGHSet vStar := by
      simp [MPEC.mem_iHSet_iff, MPEC.mem_iGHSet_iff, vStar, witnessSVC_compG, witnessSVC_compH]
    have hbG0 : ∀ x : ↥(witnessSVC.toCompactMPEC.iGSet vStar ∪
        witnessSVC.toCompactMPEC.iGHSet vStar), b (.inl x) = 0 := fun x ↦ by
      have hx : x.1 = .part3 0 0 := (hnotG x.1).1 x.2
      have hev := congr_arg (fun L : StrongDual ℝ (MPECVar 1 1 1 1) ↦
        L (Pi.single (.alpha 0 0) 1)) hsum
      simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, zero_apply] at hev
      have hH_alpha : ∀ y : ↥(witnessSVC.toCompactMPEC.iHSet vStar ∪
          witnessSVC.toCompactMPEC.iGHSet vStar),
          (fderiv ℝ (witnessSVC.toCompactMPEC.compH y.1) vStar)
            (Pi.single (.alpha 0 0) 1) = 0 := fun y ↦ by
        have hsub := toCompactMPEC_compH_sub witnessSVC y.1 (Pi.single (.alpha 0 0) 1) 0
        rw [sub_zero] at hsub
        rw [fderiv_toCompactMPEC_compH, ← hsub]
        cases h : y.1 with
        | part3 t k =>
          rw [Subsingleton.elim t 0, Subsingleton.elim k 0] at h
          exact absurd (h ▸ y.2) hnotH3
        | _ => simp
      have hG_alpha : (fderiv ℝ (witnessSVC.toCompactMPEC.compG (.part3 0 0)) vStar)
          (Pi.single (.alpha 0 0) 1) = 1 := by
        have hsub := toCompactMPEC_compG_sub witnessSVC (.part3 0 0) (Pi.single (.alpha 0 0) 1) 0
        rw [sub_zero] at hsub
        rw [fderiv_toCompactMPEC_compG, ← hsub]
        simp [witnessSVC, dotProduct]
      rw [Finset.sum_eq_single x (fun x' _ hx' ↦ absurd (Subtype.ext
          (((hnotG x'.1).1 x'.2).trans hx.symm)) hx') (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_zero fun y _ ↦ by rw [hH_alpha y, mul_zero]] at hev
      rw [hx, hG_alpha, mul_one, add_zero] at hev
      exact hev
    have hsumH : ∑ y : ↥(witnessSVC.toCompactMPEC.iHSet vStar ∪
        witnessSVC.toCompactMPEC.iGHSet vStar),
        b (.inr y) • fderiv ℝ (witnessSVC.toCompactMPEC.compH y.1) vStar = 0 := by
      have hz : ∑ x : ↥(witnessSVC.toCompactMPEC.iGSet vStar ∪
          witnessSVC.toCompactMPEC.iGHSet vStar),
          b (.inl x) • fderiv ℝ (witnessSVC.toCompactMPEC.compG x.1) vStar = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by rw [hbG0 x, zero_smul]
      rw [hz, zero_add] at hsum
      exact hsum
    have hbH0 : ∀ y : ↥(witnessSVC.toCompactMPEC.iHSet vStar ∪
        witnessSVC.toCompactMPEC.iGHSet vStar), b (.inr y) = 0 := fun y ↦ by
      let coord : MPECCompIdx 1 1 1 1 → MPECVarIdx 1 1 1 1
        | .part1 t k => .zeta t k
        | .part2 t k => .z t k
        | .part3 t k => .alpha t k
        | .part4 t k => .xi t k
        | .part5 t k => .beta t k
        | .part6 t k => .gamma t k
      have hev := congr_arg (fun L : StrongDual ℝ (MPECVar 1 1 1 1) ↦
        L (Pi.single (coord y.1) 1)) hsumH
      simp only [sum_apply, smul_apply, smul_eq_mul, zero_apply] at hev
      rw [Finset.sum_eq_single y (fun y' _ hy' ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ _) h)] at hev
      · have hsub := toCompactMPEC_compH_sub witnessSVC y.1 (Pi.single (coord y.1) 1) 0
        rw [sub_zero] at hsub
        have hdiag : (fderiv ℝ (witnessSVC.toCompactMPEC.compH y.1) vStar)
            (Pi.single (coord y.1) 1) = 1 := by
          rw [fderiv_toCompactMPEC_compH, ← hsub]
          cases y.1 <;> simp [coord]
        rw [hdiag, mul_one] at hev
        exact hev
      · have hsub := toCompactMPEC_compH_sub witnessSVC y'.1 (Pi.single (coord y.1) 1) 0
        rw [sub_zero] at hsub
        have hoff : (fderiv ℝ (witnessSVC.toCompactMPEC.compH y'.1) vStar)
            (Pi.single (coord y.1) 1) = 0 := by
          rw [fderiv_toCompactMPEC_compH, ← hsub]
          have hne : y'.1 ≠ y.1 := fun heq ↦ hy' (Subtype.ext heq)
          rcases h1 : y'.1 with ⟨t1, k1⟩ | ⟨t1, k1⟩ | ⟨t1, k1⟩ | ⟨t1, k1⟩ | ⟨t1, k1⟩ | ⟨t1, k1⟩ <;>
            rcases h2 : y.1 with ⟨t2, k2⟩ | ⟨t2, k2⟩ | ⟨t2, k2⟩ | ⟨t2, k2⟩ | ⟨t2, k2⟩ | ⟨t2, k2⟩ <;>
            simp only [Subsingleton.elim t1 0, Subsingleton.elim k1 0,
              Subsingleton.elim t2 0, Subsingleton.elim k2 0] at h1 h2 ⊢
          all_goals first | exact absurd (h1.trans h2.symm) hne | simp [coord]
        rw [hoff, mul_zero]
    exact ⟨ha0, funext fun s ↦ by rcases s with x | y; exacts [hbG0 x, hbH0 y]⟩
  obtain ⟨hfeas, hCstat⟩ := isCStationary_of_inexact_scholtes_accum_of_le_sq_of_hasMPECMFCQ
    witnessSVC hτ_pos hτ_lim ⟨1, fun k ↦ by simp [ε]⟩ hkkt_inex hvIn_lim.mapClusterPt hmfcq
  refine ⟨witnessSVC, τ, ε, vExact, vInexact, vStar, witnessLamH, u,
    hτ_pos, fun k ↦ sq_pos_of_pos (hτ_pos k), hτ_lim, fun k ↦ le_rfl,
    fun k h ↦ ?_, fun k h ↦ ?_, hvEx_lim, hvIn_lim, hkkt_ex, hkkt_inex, hmfcq,
    by rw [witnessSVC_wHat]; simp [vStar, witnessPt], hfeas, hCstat⟩
  · have hc := congr_fun h .C; dsimp only [vExact, vStar, witnessPt] at hc; linarith [hτ_pos k]
  · have hc := congr_fun h .C; dsimp only [vInexact, vStar, witnessPt] at hc; linarith [hτ_pos k]

end Witness

end Papers.arxiv_2312_10848
