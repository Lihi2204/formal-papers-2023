module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian J. Eckhardt, Patrick Kappl, Anna
   Kauch, Karsten Held, "A functional-analysis derivation of the parquet equation",
   arXiv:2305.16050 (v1), https://arxiv.org/abs/2305.16050, DOI:
   https://doi.org/10.21468/SciPostPhys.15.5.203. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2305_16050.Defs
public import Papers.arxiv_2305_16050.Legendre
public import Papers.arxiv_2305_16050.SecondLegendre
public import Papers.arxiv_2305_16050.Parquet
public import Papers.arxiv_2305_16050.Phi4Integral

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Papers.arxiv_2305_16050.GaussianModel
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Instantiation of the Parquet Equation on the Repulsive $\Phi^4$ Model

Instantiates the complete 1-particle (`Legendre`), 2-particle (`SecondLegendre`), and parquet
(`Parquet`) theory on the genuine repulsive $\Phi^4$ path integral `phi4FreeEnergy N V₄` over
`posDefNegDomain p`, establishes Eq. (5) for `n = 4` (`hasDerivWithinAt_phi4FreeEnergy_quartic`),
derives the exact Gaussian first Legendre transform and vanishing self-energy (`V₄ = 0`), and
exhibits non-vacuity and concrete interacting witnesses (`V₄ ≠ 0`) for `p = 1` and `p = 2`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

In `namespace Papers.arxiv_2305_16050`:
* Fixed-`V₂` field slice and first-Legendre instantiation: `phi4FieldFreeEnergy`,
  `contDiff_phi4FieldFreeEnergy`, `phi4FieldFreeEnergy_even`,
  `fderiv_snd_phi4FieldFreeEnergy_pos`, `connectedGreen1_phi4FieldFreeEnergy_eq` ..
  `connectedGreen4_phi4FieldFreeEnergy_eq`, `phi4_dysonEquation`,
  `phi4_connectedGreen3_via_onePI`, `phi4_connectedGreen4_via_onePI_of_even`,
  `Lambda1_phi4FieldFreeEnergy_gaussian`, `onePIVertex2_phi4FieldFreeEnergy_gaussian`,
  `selfEnergy_phi4_gaussian_zero`.
* Full second-Legendre & parquet instantiation and Eq. (5): `isEvenInV1_phi4FreeEnergy`,
  `posDefNegDomain_neg_v1_mem`, `paramG1_phi4_zero`, `paramG3_phi4_zero`,
  `phi4_effMass2Matrix_eq_neg_inv_G2`, `phi4_betheSalpeter`,
  `phi4_connectedGreen4_via_hatLambda2`, `phi4_mixed_third_deriv_eq_two_partial2_lambda2Int`,
  `phi4_parquetEquation`, `phi4_parquetEquation_of_hatDomain`,
  `partial2_paramG2_phi4_eq_of_v1_zero`, `hasDerivWithinAt_phi4FreeEnergy_quartic`.
* Interacting repulsive $\Phi^4$ witnesses: `repulsiveQuarticDiag`,
  `isSymm4Tensor_repulsiveQuarticDiag`, `isRepulsive4Tensor_repulsiveQuarticDiag`,
  `phi4_nonvacuity_witness`, `phi4_parquetEquation_diag_one`, `phi4_betheSalpeter_diag_one`.

## Source correspondence

Connects Section 2 (`eq:action`–`eq:defAlphaN` / Eq. 5), Section 3 (Eqs. 14–18), Section 4
(`eq:mybeta-4`–`eq:parquet-equation`, Eqs. 31–33), and Appendix A/B (`eq:BSEfinalfinal`, Eq. 41,
and Eqs. 42–46) of `Paper.tex` (`arXiv:2305.16050v1`) on the genuine
$\Phi^4$ integral model. See `README.md#formalization-notes` for the source-discrepancy repairs.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace ContDiff

namespace Papers.arxiv_2305_16050

/-! ### 1. Fixed-`V₂` Field Slice and First-Legendre Instantiation -/

section FieldSlice

variable {p : ℕ}

/-- Fixed-`V₂` field-space slice `v₁ ↦ phi4FreeEnergy N V₄ (v₁, V₂)` of the $\Phi^4$ free
energy. -/
def phi4FieldFreeEnergy (N : ℝ) (V₂ : SymMat p)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (v₁ : FieldSpace p) : ℝ :=
  phi4FreeEnergy N V₄ (v₁, V₂)

theorem phi4FieldFreeEnergy_def (N : ℝ) (V₂ : SymMat p)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (v₁ : FieldSpace p) :
    phi4FieldFreeEnergy N V₂ V₄ v₁ = phi4FreeEnergy N V₄ (v₁, V₂) := by
  rfl

private lemma mem_posDefNegDomain_pair {V₂ : SymMat p}
    (hV₂ : (-(V₂ : Matrix (Fin p) (Fin p) ℝ)).PosDef) (v₁ : FieldSpace p) :
    (v₁, V₂) ∈ posDefNegDomain p :=
  (mem_posDefNegDomain_iff (v₁, V₂)).mpr hV₂

private lemma contDiffOn_phi4FreeEnergy_nat {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄) (n : ℕ) :
    ContDiffOn ℝ (n : ℕ) (phi4FreeEnergy N V₄) (posDefNegDomain p) :=
  (contDiffOn_phi4FreeEnergy hN hV₄).of_le (by simp)

/-- Global `C^∞` smoothness of `phi4FieldFreeEnergy N V₂ V₄` on `FieldSpace p`. -/
theorem contDiff_phi4FieldFreeEnergy {N : ℝ} (hN : 0 < N) {V₂ : SymMat p}
    (hV₂ : (-(V₂ : Matrix (Fin p) (Fin p) ℝ)).PosDef)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄) :
    ContDiff ℝ ∞ (phi4FieldFreeEnergy N V₂ V₄) := by
  rw [← contDiffOn_univ]
  exact (contDiffOn_phi4FreeEnergy hN hV₄).comp
    (contDiff_id.prodMk contDiff_const).contDiffOn
    fun v₁ _ ↦ mem_posDefNegDomain_pair hV₂ v₁

/-- Even parity of `phi4FieldFreeEnergy N V₂ V₄` under `v₁ ↦ -v₁`. -/
theorem phi4FieldFreeEnergy_even (N : ℝ) (V₂ : SymMat p)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (v₁ : FieldSpace p) :
    phi4FieldFreeEnergy N V₂ V₄ (-v₁) = phi4FieldFreeEnergy N V₂ V₄ v₁ :=
  phi4FreeEnergy_even_v1 N V₄ v₁ V₂

/-- Strict convexity of `phi4FieldFreeEnergy N V₂ V₄` on `FieldSpace p`. -/
theorem fderiv_snd_phi4FieldFreeEnergy_pos {N : ℝ} (hN : 0 < N) {V₂ : SymMat p}
    (hV₂ : (-(V₂ : Matrix (Fin p) (Fin p) ℝ)).PosDef)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    (v₁ : FieldSpace p) {h : FieldSpace p} (hh : h ≠ 0) :
    0 < fderiv ℝ (fun w₁ ↦ fderiv ℝ (phi4FieldFreeEnergy N V₂ V₄) w₁ h) v₁ h :=
  fderiv_snd_phi4FreeEnergy_v1_pos hN hV₄ (mem_posDefNegDomain_pair hV₂ v₁) hh

private lemma dE_slice_eq_partial1 {F : ParamSpace p → ℝ} {V₂ : SymMat p} {v₁ : FieldSpace p}
    (hF : DifferentiableAt ℝ F (v₁, V₂)) (a : Fin p) :
    dE (fun w₁ ↦ F (w₁, V₂)) a v₁ = partial1 F a (v₁, V₂) := by
  have hι : HasFDerivAt (fun w₁ : FieldSpace p ↦ (w₁, V₂))
      (ContinuousLinearMap.inl ℝ (FieldSpace p) (SymMat p)) v₁ :=
    (hasFDerivAt_id v₁).prodMk (hasFDerivAt_const V₂ v₁)
  rw [dE_def, partial1_def]
  change fderiv ℝ (F ∘ fun w₁ : FieldSpace p ↦ (w₁, V₂)) v₁ (eVec a) = _
  rw [(hF.hasFDerivAt.comp v₁ hι).fderiv]
  rfl

/-- Connected 1-point Green's function of the field slice equals `paramG1`. -/
theorem connectedGreen1_phi4FieldFreeEnergy_eq {N : ℝ} (hN : 0 < N) {V₂ : SymMat p}
    (hV₂ : (-(V₂ : Matrix (Fin p) (Fin p) ℝ)).PosDef)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    (v₁ : FieldSpace p) (a : Fin p) :
    connectedGreen1 (phi4FieldFreeEnergy N V₂ V₄) v₁ a =
      paramG1 (phi4FreeEnergy N V₄) (v₁, V₂) a := by
  have hdiff : DifferentiableAt ℝ (phi4FreeEnergy N V₄) (v₁, V₂) :=
    ((contDiffOn_phi4FreeEnergy_nat hN hV₄ 1).contDiffAt
      ((isOpen_posDefNegDomain p).mem_nhds (mem_posDefNegDomain_pair hV₂ v₁))).differentiableAt
      one_ne_zero
  rw [connectedGreen1_def, paramG1_def]
  exact dE_slice_eq_partial1 hdiff a

/-- Connected 2-point Green's function of the field slice equals `paramG2`. -/
theorem connectedGreen2_phi4FieldFreeEnergy_eq {N : ℝ} (hN : 0 < N) {V₂ : SymMat p}
    (hV₂ : (-(V₂ : Matrix (Fin p) (Fin p) ℝ)).PosDef)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    (v₁ : FieldSpace p) (a b : Fin p) :
    connectedGreen2 (phi4FieldFreeEnergy N V₂ V₄) v₁ a b =
      paramG2 (phi4FreeEnergy N V₄) (v₁, V₂) a b := by
  have heq : dE (phi4FieldFreeEnergy N V₂ V₄) a =
      fun w₁ ↦ partial1 (phi4FreeEnergy N V₄) a (w₁, V₂) := by
    ext w₁
    simpa [connectedGreen1_def, paramG1_def] using
      connectedGreen1_phi4FieldFreeEnergy_eq hN hV₂ hV₄ w₁ a
  have hdiff : DifferentiableAt ℝ (partial1 (phi4FreeEnergy N V₄) a) (v₁, V₂) :=
    ((contDiffOn_partial1 (isOpen_posDefNegDomain p) (m := 1)
      (contDiffOn_phi4FreeEnergy_nat hN hV₄ 2) a).contDiffAt
      ((isOpen_posDefNegDomain p).mem_nhds (mem_posDefNegDomain_pair hV₂ v₁))).differentiableAt
      one_ne_zero
  rw [connectedGreen2_def, heq, paramG2_def]
  exact dE_slice_eq_partial1 hdiff b

/-- Connected 3-point Green's function of the field slice equals `paramG3`. -/
theorem connectedGreen3_phi4FieldFreeEnergy_eq {N : ℝ} (hN : 0 < N) {V₂ : SymMat p}
    (hV₂ : (-(V₂ : Matrix (Fin p) (Fin p) ℝ)).PosDef)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    (v₁ : FieldSpace p) (a b c : Fin p) :
    connectedGreen3 (phi4FieldFreeEnergy N V₂ V₄) v₁ a b c =
      paramG3 (phi4FreeEnergy N V₄) (v₁, V₂) a b c := by
  have heq : (fun w₁ ↦ connectedGreen2 (phi4FieldFreeEnergy N V₂ V₄) w₁ a b) =
      fun w₁ ↦ paramG2 (phi4FreeEnergy N V₄) (w₁, V₂) a b :=
    funext fun w₁ ↦ connectedGreen2_phi4FieldFreeEnergy_eq hN hV₂ hV₄ w₁ a b
  have hdiff : DifferentiableAt ℝ (fun w ↦ paramG2 (phi4FreeEnergy N V₄) w a b) (v₁, V₂) :=
    ((contDiffOn_paramG2 (isOpen_posDefNegDomain p) (m := 1)
      (contDiffOn_phi4FreeEnergy_nat hN hV₄ 3) a b).contDiffAt
      ((isOpen_posDefNegDomain p).mem_nhds (mem_posDefNegDomain_pair hV₂ v₁))).differentiableAt
      one_ne_zero
  rw [connectedGreen3_def, heq, paramG3_def]
  exact dE_slice_eq_partial1 hdiff c

/-- Connected 4-point Green's function of the field slice equals `paramG4`. -/
theorem connectedGreen4_phi4FieldFreeEnergy_eq {N : ℝ} (hN : 0 < N) {V₂ : SymMat p}
    (hV₂ : (-(V₂ : Matrix (Fin p) (Fin p) ℝ)).PosDef)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    (v₁ : FieldSpace p) (a b c d : Fin p) :
    connectedGreen4 (phi4FieldFreeEnergy N V₂ V₄) v₁ a b c d =
      paramG4 (phi4FreeEnergy N V₄) (v₁, V₂) a b c d := by
  have heq : (fun w₁ ↦ connectedGreen3 (phi4FieldFreeEnergy N V₂ V₄) w₁ a b c) =
      fun w₁ ↦ paramG3 (phi4FreeEnergy N V₄) (w₁, V₂) a b c :=
    funext fun w₁ ↦ connectedGreen3_phi4FieldFreeEnergy_eq hN hV₂ hV₄ w₁ a b c
  have hdiff : DifferentiableAt ℝ (fun w ↦ paramG3 (phi4FreeEnergy N V₄) w a b c) (v₁, V₂) :=
    ((contDiffOn_paramG3 (isOpen_posDefNegDomain p) (m := 1)
      (contDiffOn_phi4FreeEnergy_nat hN hV₄ 4) a b c).contDiffAt
      ((isOpen_posDefNegDomain p).mem_nhds (mem_posDefNegDomain_pair hV₂ v₁))).differentiableAt
      one_ne_zero
  rw [connectedGreen4_def, heq, paramG4_def]
  exact dE_slice_eq_partial1 hdiff d

/-- Dyson equation (Eqs. 14–16) for the repulsive $\Phi^4$ field slice with `G₀⁻¹ = -V₂`. -/
theorem phi4_dysonEquation {N : ℝ} (hN : 0 < N) {V₂ : SymMat p}
    (hV₂ : (-(V₂ : Matrix (Fin p) (Fin p) ℝ)).PosDef)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    (v₁ : FieldSpace p) :
    connectedGreen2Matrix (phi4FieldFreeEnergy N V₂ V₄) v₁ =
      (-(V₂ : Matrix (Fin p) (Fin p) ℝ) -
        selfEnergy (phi4FieldFreeEnergy N V₂ V₄) Set.univ
          (-(V₂ : Matrix (Fin p) (Fin p) ℝ))
          (fieldGrad (phi4FieldFreeEnergy N V₂ V₄) v₁))⁻¹ :=
  dysonEquation isOpen_univ convex_univ
    ((contDiff_phi4FieldFreeEnergy hN hV₂ hV₄).contDiffOn.of_le (by simp))
    (fun w₁ _ _ hh ↦ fderiv_snd_phi4FieldFreeEnergy_pos hN hV₂ hV₄ w₁ hh)
    (-(V₂ : Matrix (Fin p) (Fin p) ℝ)) (Set.mem_univ v₁)

/-- 1PI decomposition of `G₃` (Eq. 17) for the repulsive $\Phi^4$ field slice. -/
theorem phi4_connectedGreen3_via_onePI {N : ℝ} (hN : 0 < N) {V₂ : SymMat p}
    (hV₂ : (-(V₂ : Matrix (Fin p) (Fin p) ℝ)).PosDef)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    (v₁ : FieldSpace p) (a b c : Fin p) :
    connectedGreen3 (phi4FieldFreeEnergy N V₂ V₄) v₁ a b c =
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p,
        connectedGreen2 (phi4FieldFreeEnergy N V₂ V₄) v₁ a e *
          connectedGreen2 (phi4FieldFreeEnergy N V₂ V₄) v₁ c g *
          onePIVertex3 (phi4FieldFreeEnergy N V₂ V₄) Set.univ
            (fieldGrad (phi4FieldFreeEnergy N V₂ V₄) v₁) e f g *
          connectedGreen2 (phi4FieldFreeEnergy N V₂ V₄) v₁ f b :=
  connectedGreen3_via_onePI isOpen_univ convex_univ
    ((contDiff_phi4FieldFreeEnergy hN hV₂ hV₄).contDiffOn.of_le (by simp))
    (fun w₁ _ _ hh ↦ fderiv_snd_phi4FieldFreeEnergy_pos hN hV₂ hV₄ w₁ hh)
    (Set.mem_univ v₁) a b c

/-- 1PI decomposition of `G₄` at `v₁ = 0` (Eq. 18) for the repulsive $\Phi^4$ field slice. -/
theorem phi4_connectedGreen4_via_onePI_of_even {N : ℝ} (hN : 0 < N) {V₂ : SymMat p}
    (hV₂ : (-(V₂ : Matrix (Fin p) (Fin p) ℝ)).PosDef)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    (a b c d : Fin p) :
    connectedGreen4 (phi4FieldFreeEnergy N V₂ V₄) 0 a b c d =
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        connectedGreen2 (phi4FieldFreeEnergy N V₂ V₄) 0 a e *
          connectedGreen2 (phi4FieldFreeEnergy N V₂ V₄) 0 c g *
          onePIVertex4 (phi4FieldFreeEnergy N V₂ V₄) Set.univ 0 e f g h *
          connectedGreen2 (phi4FieldFreeEnergy N V₂ V₄) 0 f b *
          connectedGreen2 (phi4FieldFreeEnergy N V₂ V₄) 0 h d :=
  connectedGreen4_via_onePI_of_even isOpen_univ convex_univ (Set.mem_univ 0)
    (fun w₁ _ ↦ Set.mem_univ (-w₁)) (fun w₁ _ ↦ phi4FieldFreeEnergy_even N V₂ V₄ w₁)
    ((contDiff_phi4FieldFreeEnergy hN hV₂ hV₄).contDiffOn.of_le (by simp))
    (fun w₁ _ _ hh ↦ fderiv_snd_phi4FieldFreeEnergy_pos hN hV₂ hV₄ w₁ hh) a b c d

private lemma toEuclideanLin_mul_apply' (A B : Matrix (Fin p) (Fin p) ℝ) (v : FieldSpace p) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i
  simp only [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply,
    Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma toEuclideanLin_one_apply' (v : FieldSpace p) :
    (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin v = v := by
  ext i
  simp only [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma invFieldGrad_phi4FieldFreeEnergy_gaussian {N : ℝ} (hN : 0 < N) {V₂ : SymMat p}
    (hV₂ : (-(V₂ : Matrix (Fin p) (Fin p) ℝ)).PosDef) (g₁ : FieldSpace p) :
    invFieldGrad (phi4FieldFreeEnergy N V₂ 0) Set.univ g₁ =
      (-(V₂ : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin g₁ := by
  let A : Matrix (Fin p) (Fin p) ℝ := -(V₂ : Matrix (Fin p) (Fin p) ℝ)
  have hfg : fieldGrad (phi4FieldFreeEnergy N V₂ 0) (A.toEuclideanLin g₁) = g₁ := by
    have hinv : A⁻¹ * A = 1 :=
      Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hV₂.det_pos.ne')
    ext a
    rw [fieldGrad_apply, ← connectedGreen1_def,
      connectedGreen1_phi4FieldFreeEnergy_eq hN hV₂ isRepulsive4Tensor_zero, paramG1_def,
      partial1_phi4FreeEnergy_gaussian hN (mem_posDefNegDomain_pair hV₂ _) a,
      ← toEuclideanLin_mul_apply', hinv, toEuclideanLin_one_apply']
  have hdiffeo := fieldGrad_diffeo isOpen_univ convex_univ (n := 1) le_rfl
    ((contDiff_phi4FieldFreeEnergy hN hV₂ isRepulsive4Tensor_zero).contDiffOn.of_le (by simp))
    (fun w₁ _ _ hh ↦ fderiv_snd_phi4FieldFreeEnergy_pos hN hV₂ isRepulsive4Tensor_zero w₁ hh)
  have hinv_g := hdiffeo.2.2.2.2.1 (A.toEuclideanLin g₁) (Set.mem_univ _)
  rwa [hfg] at hinv_g

/-- Exact Gaussian (`V₄ = 0`) first Legendre transform `Λ₁(g₁)`. -/
theorem Lambda1_phi4FieldFreeEnergy_gaussian {N : ℝ} (hN : 0 < N) {V₂ : SymMat p}
    (hV₂ : (-(V₂ : Matrix (Fin p) (Fin p) ℝ)).PosDef) (g₁ : FieldSpace p) :
    Lambda1 (phi4FieldFreeEnergy N V₂ 0) Set.univ g₁ =
      Real.log (N * (2 * Real.pi) ^ ((p : ℝ) / 2)) -
        (1 / 2 : ℝ) * Real.log (-(V₂ : Matrix (Fin p) (Fin p) ℝ)).det -
        (1 / 2 : ℝ) * ⟪g₁, (-(V₂ : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin g₁⟫ := by
  let A : Matrix (Fin p) (Fin p) ℝ := -(V₂ : Matrix (Fin p) (Fin p) ℝ)
  have hinv : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hV₂.det_pos.ne')
  have hcancel : A⁻¹.toEuclideanLin (A.toEuclideanLin g₁) = g₁ := by
    rw [← toEuclideanLin_mul_apply', hinv, toEuclideanLin_one_apply']
  rw [Lambda1_def, invFieldGrad_phi4FieldFreeEnergy_gaussian hN hV₂ g₁,
    phi4FieldFreeEnergy_def, phi4FreeEnergy_gaussian hN (mem_posDefNegDomain_pair hV₂ _)]
  dsimp only
  rw [show -(V₂ : Matrix (Fin p) (Fin p) ℝ) = A from rfl, hcancel,
    real_inner_comm (A.toEuclideanLin g₁) g₁]
  ring

/-- Exact Gaussian (`V₄ = 0`) 2-point 1PI vertex `C₂ = V₂ = -G₀⁻¹`. -/
theorem onePIVertex2_phi4FieldFreeEnergy_gaussian {N : ℝ} (hN : 0 < N) {V₂ : SymMat p}
    (hV₂ : (-(V₂ : Matrix (Fin p) (Fin p) ℝ)).PosDef) (g₁ : FieldSpace p) (a b : Fin p) :
    onePIVertex2 (phi4FieldFreeEnergy N V₂ 0) Set.univ g₁ a b =
      (V₂ : Matrix (Fin p) (Fin p) ℝ) a b := by
  let A : Matrix (Fin p) (Fin p) ℝ := -(V₂ : Matrix (Fin p) (Fin p) ℝ)
  have hW2 : ContDiffOn ℝ 2 (phi4FieldFreeEnergy N V₂ 0) Set.univ :=
    (contDiff_phi4FieldFreeEnergy hN hV₂ isRepulsive4Tensor_zero).contDiffOn.of_le (by simp)
  have hhess : ∀ w₁ ∈ (Set.univ : Set (FieldSpace p)), ∀ h ≠ 0,
      0 < fderiv ℝ (fun y ↦ fderiv ℝ (phi4FieldFreeEnergy N V₂ 0) y h) w₁ h :=
    fun w₁ _ _ hh ↦ fderiv_snd_phi4FieldFreeEnergy_pos hN hV₂ isRepulsive4Tensor_zero w₁ hh
  have hev : dE (Lambda1 (phi4FieldFreeEnergy N V₂ 0) Set.univ) a =
      fun g ↦ -((A.toEuclideanLin g) a) := by
    ext g
    have hg_mem : g ∈ fieldGrad (phi4FieldFreeEnergy N V₂ 0) '' Set.univ := by
      refine ⟨A.toEuclideanLin g, Set.mem_univ _, ?_⟩
      have hinv : A⁻¹ * A = 1 :=
        Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hV₂.det_pos.ne')
      ext i
      rw [fieldGrad_apply, ← connectedGreen1_def,
        connectedGreen1_phi4FieldFreeEnergy_eq hN hV₂ isRepulsive4Tensor_zero, paramG1_def,
        partial1_phi4FreeEnergy_gaussian hN (mem_posDefNegDomain_pair hV₂ _) i,
        ← toEuclideanLin_mul_apply', hinv, toEuclideanLin_one_apply']
    rw [dE_Lambda1 isOpen_univ convex_univ hW2 hhess hg_mem a,
      invFieldGrad_phi4FieldFreeEnergy_gaussian hN hV₂ g]
  let L : FieldSpace p →L[ℝ] ℝ :=
    -((EuclideanSpace.proj a).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) A))
  have hL : (fun g ↦ -((A.toEuclideanLin g) a)) = L := by
    ext g
    simp [L, Matrix.toEuclideanCLM_apply]
  rw [onePIVertex2_def, hev, hL, dE_def, L.fderiv]
  change -((Matrix.toEuclideanCLM (𝕜 := ℝ) A (eVec b)) a) = (V₂ : Matrix (Fin p) (Fin p) ℝ) a b
  rw [Matrix.toEuclideanCLM_apply_apply]
  simp_rw [eVec_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single b (fun j _ hj ↦ by simp [hj]) (fun hb ↦ absurd (Finset.mem_univ b) hb)]
  simp [A]

/-- Vanishing Gaussian (`V₄ = 0`) self-energy `Σ = 0` relative to `G₀⁻¹ = -V₂`. -/
theorem selfEnergy_phi4_gaussian_zero {N : ℝ} (hN : 0 < N) {V₂ : SymMat p}
    (hV₂ : (-(V₂ : Matrix (Fin p) (Fin p) ℝ)).PosDef) (g₁ : FieldSpace p) :
    selfEnergy (phi4FieldFreeEnergy N V₂ 0) Set.univ
      (-(V₂ : Matrix (Fin p) (Fin p) ℝ)) g₁ = 0 := by
  ext a b
  simp [selfEnergy_apply, onePIVertex2_phi4FieldFreeEnergy_gaussian hN hV₂ g₁ a b]

end FieldSlice

/-! ### 2. Full Second-Legendre, Parquet Equation, and Eq. (5) on `phi4FreeEnergy` -/

section SecondLegendreAndParquet

variable {p : ℕ}

/-- The $\Phi^4$ free energy is even in the source field `V₁` on `posDefNegDomain p`. -/
theorem isEvenInV1_phi4FreeEnergy (N : ℝ) (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) :
    IsEvenInV1 (phi4FreeEnergy N V₄) (posDefNegDomain p) :=
  (IsEvenInV1_iff _ _).mpr fun z _ ↦ phi4FreeEnergy_even_v1 N V₄ z.1 z.2

/-- Negating `V₁` preserves membership in `posDefNegDomain p`. -/
theorem posDefNegDomain_neg_v1_mem {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) :
    (-z.1, z.2) ∈ posDefNegDomain p := by
  simpa [mem_posDefNegDomain_iff] using hz

/-- Vanishing connected 1-point Green's function `G₁(0, V₂) = 0` in the $\Phi^4$ theory. -/
theorem paramG1_phi4_zero {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {V₂ : SymMat p} (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (a : Fin p) :
    paramG1 (phi4FreeEnergy N V₄) (0, V₂) a = 0 :=
  paramG1_zero_of_isEvenInV1 (isOpen_posDefNegDomain p)
    (fun _ hz ↦ posDefNegDomain_neg_v1_mem hz) (isEvenInV1_phi4FreeEnergy N V₄)
    ((contDiffOn_phi4FreeEnergy hN hV₄).of_le (by simp)) hV₂ a

/-- Vanishing connected 3-point Green's function `G₃(0, V₂) = 0` in the $\Phi^4$ theory. -/
theorem paramG3_phi4_zero {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {V₂ : SymMat p} (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (a b c : Fin p) :
    paramG3 (phi4FreeEnergy N V₄) (0, V₂) a b c = 0 :=
  paramG3_zero_of_isEvenInV1 (isOpen_posDefNegDomain p)
    (fun _ hz ↦ posDefNegDomain_neg_v1_mem hz) (isEvenInV1_phi4FreeEnergy N V₄)
    ((contDiffOn_phi4FreeEnergy hN hV₄).of_le (by simp)) hV₂ a b c

/-- Effective `(1, 1)`-block second derivative `effMass2Matrix` equals `-(G₂⁻¹)` at `(0, V₂)`. -/
theorem phi4_effMass2Matrix_eq_neg_inv_G2 {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {V₂ : SymMat p} (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) :
    effMass2Matrix (phi4FreeEnergy N V₄) (posDefNegDomain p)
        (paramHatGrad (phi4FreeEnergy N V₄) (0, V₂)) =
      -(paramG2Matrix (phi4FreeEnergy N V₄) (0, V₂))⁻¹ :=
  effMass2Matrix_eq_neg_inv_paramG2Matrix (isOpen_posDefNegDomain p) (convex_posDefNegDomain p)
    ((contDiffOn_phi4FreeEnergy hN hV₄).of_le (by simp))
    (fun _ hz _ hh ↦ fderiv_snd_phi4FreeEnergy_pos hN hV₄ hz hh)
    (hasSchwinger2Rel_phi4FreeEnergy hN hV₄) hV₂ (paramG3_phi4_zero hN hV₄ hV₂)

/-- Bethe-Salpeter equation (Eq. 41) for the repulsive $\Phi^4$ model at `V₁ = 0`. -/
theorem phi4_betheSalpeter {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {V₂ : SymMat p} (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (a b c d : Fin p) :
    ∑ e : Fin p, ∑ f : Fin p,
        paramG4 (phi4FreeEnergy N V₄) (0, V₂) a b e f *
          (paramG2Matrix (phi4FreeEnergy N V₄) (0, V₂))⁻¹ e c *
          (paramG2Matrix (phi4FreeEnergy N V₄) (0, V₂))⁻¹ f d =
      4 * ∑ e : Fin p, ∑ f : Fin p,
          paramG2 (phi4FreeEnergy N V₄) (0, V₂) a e *
            paramG2 (phi4FreeEnergy N V₄) (0, V₂) b f *
            partial2 (partial2 (Lambda2Int (phi4FreeEnergy N V₄) (posDefNegDomain p)) c d) e f
              (paramHatGrad (phi4FreeEnergy N V₄) (0, V₂)) +
        2 * ∑ e : Fin p, ∑ f : Fin p,
          paramG4 (phi4FreeEnergy N V₄) (0, V₂) a b e f *
            partial2 (partial2 (Lambda2Int (phi4FreeEnergy N V₄) (posDefNegDomain p)) d c) e f
              (paramHatGrad (phi4FreeEnergy N V₄) (0, V₂)) :=
  betheSalpeter_of_even (isOpen_posDefNegDomain p) (convex_posDefNegDomain p)
    (fun _ hz ↦ posDefNegDomain_neg_v1_mem hz)
    ((IsEvenInV1_iff _ _).mp (isEvenInV1_phi4FreeEnergy N V₄))
    ((contDiffOn_phi4FreeEnergy hN hV₄).of_le (by simp))
    (fun _ hz _ hh ↦ fderiv_snd_phi4FreeEnergy_pos hN hV₄ hz hh)
    (hasSchwinger2Rel_phi4FreeEnergy hN hV₄) hV₂ a b c d

/-- Eq. (31) (`eq:mybeta-4`): expresses `G₄` in terms of `G₂`, `G₄`, and derivatives of
`hatLambda2`. -/
theorem phi4_connectedGreen4_via_hatLambda2 {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {V₂ : SymMat p} (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (a b c d : Fin p) :
    paramG4 (phi4FreeEnergy N V₄) (0, V₂) a b c d =
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG2 (phi4FreeEnergy N V₄) (0, V₂) a e *
          paramG2 (phi4FreeEnergy N V₄) (0, V₂) b f *
          partial1 (partial1 (partial1 (partial1
            (hatLambda2 (phi4FreeEnergy N V₄) (posDefNegDomain p)) e) f) g) h
            (paramHatGrad (phi4FreeEnergy N V₄) (0, V₂)) *
          paramG2 (phi4FreeEnergy N V₄) (0, V₂) g c *
          paramG2 (phi4FreeEnergy N V₄) (0, V₂) h d +
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG4 (phi4FreeEnergy N V₄) (0, V₂) b d e f *
          partial2 (partial1 (partial1
            (hatLambda2 (phi4FreeEnergy N V₄) (posDefNegDomain p)) g) h) e f
            (paramHatGrad (phi4FreeEnergy N V₄) (0, V₂)) *
          paramG2 (phi4FreeEnergy N V₄) (0, V₂) g a *
          paramG2 (phi4FreeEnergy N V₄) (0, V₂) h c +
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG4 (phi4FreeEnergy N V₄) (0, V₂) a b e f *
          partial2 (partial1 (partial1
            (hatLambda2 (phi4FreeEnergy N V₄) (posDefNegDomain p)) g) h) e f
            (paramHatGrad (phi4FreeEnergy N V₄) (0, V₂)) *
          paramG2 (phi4FreeEnergy N V₄) (0, V₂) g c *
          paramG2 (phi4FreeEnergy N V₄) (0, V₂) h d +
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG4 (phi4FreeEnergy N V₄) (0, V₂) a d e f *
          partial2 (partial1 (partial1
            (hatLambda2 (phi4FreeEnergy N V₄) (posDefNegDomain p)) g) h) e f
            (paramHatGrad (phi4FreeEnergy N V₄) (0, V₂)) *
          paramG2 (phi4FreeEnergy N V₄) (0, V₂) g c *
          paramG2 (phi4FreeEnergy N V₄) (0, V₂) h b :=
  connectedGreen4_via_hatLambda2 (isOpen_posDefNegDomain p) (convex_posDefNegDomain p)
    (fun _ hz ↦ posDefNegDomain_neg_v1_mem hz) (isEvenInV1_phi4FreeEnergy N V₄)
    ((contDiffOn_phi4FreeEnergy hN hV₄).of_le (by simp))
    (fun _ hz _ hh ↦ fderiv_snd_phi4FreeEnergy_pos hN hV₄ hz hh)
    (hasSchwinger2Rel_phi4FreeEnergy hN hV₄) hV₂ a b c d

/-- Eq. (32) / Eq. (46): mixed third derivative of `hatLambda2` equals `2 ∂₂² Λ₂^{int}` for
the repulsive $\Phi^4$ model at `V₁ = 0`. -/
theorem phi4_mixed_third_deriv_eq_two_partial2_lambda2Int {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {V₂ : SymMat p} (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (a b c d : Fin p) :
    partial2 (partial1 (partial1 (hatLambda2 (phi4FreeEnergy N V₄) (posDefNegDomain p)) a) b) c d
        (paramHatGrad (phi4FreeEnergy N V₄) (0, V₂)) =
      2 * partial2 (partial2 (Lambda2Int (phi4FreeEnergy N V₄) (posDefNegDomain p)) c d) a b
        (paramHatGrad (phi4FreeEnergy N V₄) (0, V₂)) :=
  mixed_third_deriv_eq_two_partial2_lambda2Int (isOpen_posDefNegDomain p)
    (convex_posDefNegDomain p) (fun _ hz ↦ posDefNegDomain_neg_v1_mem hz)
    (isEvenInV1_phi4FreeEnergy N V₄) ((contDiffOn_phi4FreeEnergy hN hV₄).of_le (by simp))
    (fun _ hz _ hh ↦ fderiv_snd_phi4FreeEnergy_pos hN hV₄ hz hh)
    (hasSchwinger2Rel_phi4FreeEnergy hN hV₄) hV₂ a b c d

/-- **Main Theorem — The Parquet Equation (Eq. 33)** for the genuine repulsive $\Phi^4$ path
integral `phi4FreeEnergy N V₄` at `z = (0, V₂) ∈ posDefNegDomain p`. -/
theorem phi4_parquetEquation {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {V₂ : SymMat p} (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (a b c d : Fin p) :
    paramG4 (phi4FreeEnergy N V₄) (0, V₂) a b c d =
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG2 (phi4FreeEnergy N V₄) (0, V₂) a e *
          paramG2 (phi4FreeEnergy N V₄) (0, V₂) b f *
          partial1 (partial1 (partial1 (partial1
            (Lambda2Int (phi4FreeEnergy N V₄) (posDefNegDomain p)) e) f) g) h
            (paramHatGrad (phi4FreeEnergy N V₄) (0, V₂)) *
          paramG2 (phi4FreeEnergy N V₄) (0, V₂) g c *
          paramG2 (phi4FreeEnergy N V₄) (0, V₂) h d +
      2 * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG4 (phi4FreeEnergy N V₄) (0, V₂) b d e f *
          partial2 (partial2 (Lambda2Int (phi4FreeEnergy N V₄) (posDefNegDomain p)) g h) e f
            (paramHatGrad (phi4FreeEnergy N V₄) (0, V₂)) *
          paramG2 (phi4FreeEnergy N V₄) (0, V₂) g a *
          paramG2 (phi4FreeEnergy N V₄) (0, V₂) h c +
      2 * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG4 (phi4FreeEnergy N V₄) (0, V₂) a b e f *
          partial2 (partial2 (Lambda2Int (phi4FreeEnergy N V₄) (posDefNegDomain p)) g h) e f
            (paramHatGrad (phi4FreeEnergy N V₄) (0, V₂)) *
          paramG2 (phi4FreeEnergy N V₄) (0, V₂) g c *
          paramG2 (phi4FreeEnergy N V₄) (0, V₂) h d +
      2 * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG4 (phi4FreeEnergy N V₄) (0, V₂) a d e f *
          partial2 (partial2 (Lambda2Int (phi4FreeEnergy N V₄) (posDefNegDomain p)) g h) e f
            (paramHatGrad (phi4FreeEnergy N V₄) (0, V₂)) *
          paramG2 (phi4FreeEnergy N V₄) (0, V₂) g c *
          paramG2 (phi4FreeEnergy N V₄) (0, V₂) h b :=
  parquetEquation (isOpen_posDefNegDomain p) (convex_posDefNegDomain p)
    (fun _ hz ↦ posDefNegDomain_neg_v1_mem hz) (isEvenInV1_phi4FreeEnergy N V₄)
    ((contDiffOn_phi4FreeEnergy hN hV₄).of_le (by simp))
    (fun _ hz _ hh ↦ fderiv_snd_phi4FreeEnergy_pos hN hV₄ hz hh)
    (hasSchwinger2Rel_phi4FreeEnergy hN hV₄) hV₂ a b c d

/-- Parquet equation (Eq. 33) for the repulsive $\Phi^4$ model evaluated directly at any
`(0, G₂) ∈ hatDomain (phi4FreeEnergy N V₄) (posDefNegDomain p)`. -/
theorem phi4_parquetEquation_of_hatDomain {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {G₂ : SymMat p}
    (hG₂ : ((0 : FieldSpace p), G₂) ∈ hatDomain (phi4FreeEnergy N V₄) (posDefNegDomain p))
    (a b c d : Fin p) :
    let W := phi4FreeEnergy N V₄
    let U := posDefNegDomain p
    paramG4 W (invHatGrad W U (0, G₂)) a b c d =
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        (G₂ : Matrix (Fin p) (Fin p) ℝ) a e * (G₂ : Matrix (Fin p) (Fin p) ℝ) b f *
          partial1 (partial1 (partial1 (partial1 (Lambda2Int W U) e) f) g) h (0, G₂) *
          (G₂ : Matrix (Fin p) (Fin p) ℝ) g c * (G₂ : Matrix (Fin p) (Fin p) ℝ) h d +
      2 * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG4 W (invHatGrad W U (0, G₂)) b d e f *
          partial2 (partial2 (Lambda2Int W U) g h) e f (0, G₂) *
          (G₂ : Matrix (Fin p) (Fin p) ℝ) g a * (G₂ : Matrix (Fin p) (Fin p) ℝ) h c +
      2 * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG4 W (invHatGrad W U (0, G₂)) a b e f *
          partial2 (partial2 (Lambda2Int W U) g h) e f (0, G₂) *
          (G₂ : Matrix (Fin p) (Fin p) ℝ) g c * (G₂ : Matrix (Fin p) (Fin p) ℝ) h d +
      2 * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG4 W (invHatGrad W U (0, G₂)) a d e f *
          partial2 (partial2 (Lambda2Int W U) g h) e f (0, G₂) *
          (G₂ : Matrix (Fin p) (Fin p) ℝ) g c * (G₂ : Matrix (Fin p) (Fin p) ℝ) h b := by
  intro W U
  have hW4 : ContDiffOn ℝ 4 W U := (contDiffOn_phi4FreeEnergy hN hV₄).of_le (by simp)
  have hW2 : ContDiffOn ℝ 2 W U := hW4.of_le (by norm_num)
  have hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h :=
    fun _ hz _ hh ↦ fderiv_snd_phi4FreeEnergy_pos hN hV₄ hz hh
  have hSch := hasSchwinger2Rel_phi4FreeEnergy hN hV₄
  obtain ⟨_, _, _, hinv_mem, _, _⟩ :=
    paramHatGrad_diffeo (isOpen_posDefNegDomain p) (convex_posDefNegDomain p)
      (n := 3) (by norm_num) hW4 hhess hSch
  obtain ⟨hinv_u, hhat_eq⟩ := hinv_mem ((0 : FieldSpace p), G₂) (by rwa [← hatDomain_def])
  have hfst : (invHatGrad W U (0, G₂)).1 = 0 :=
    invHatGrad_at_v1_zero_fst (isOpen_posDefNegDomain p) (convex_posDefNegDomain p)
      (fun _ hz ↦ posDefNegDomain_neg_v1_mem hz) (isEvenInV1_phi4FreeEnergy N V₄) hW2
      hhess hSch hG₂
  have hz_eq : ((0 : FieldSpace p), (invHatGrad W U (0, G₂)).2) = invHatGrad W U (0, G₂) :=
    Prod.ext hfst.symm rfl
  have hv₂_mem : ((0 : FieldSpace p), (invHatGrad W U (0, G₂)).2) ∈ U := hz_eq ▸ hinv_u
  have hG2_eq : paramG2 W (invHatGrad W U (0, G₂)) = (G₂ : Matrix (Fin p) (Fin p) ℝ) := by
    have hinv_at := hW2.contDiffAt ((isOpen_posDefNegDomain p).mem_nhds hinv_u)
    ext i j
    rw [← paramHatGrad_snd_apply hinv_at i j, hhat_eq]
  have hpq := phi4_parquetEquation hN hV₄ hv₂_mem a b c d
  rw [hz_eq, hhat_eq, hG2_eq] at hpq
  exact hpq

/-- Appendix A Schwinger identity at `V₁ = 0`:
`∂₂^{cd} G₂^{ab} = (1 / 2) * (G₄^{abcd} + G₂^{ac} G₂^{bd} + G₂^{ad} G₂^{bc})`. -/
theorem partial2_paramG2_phi4_eq_of_v1_zero {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {V₂ : SymMat p} (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p)
    (a b c d : Fin p) :
    partial2 (fun w ↦ paramG2 (phi4FreeEnergy N V₄) w a b) c d (0, V₂) =
      (1 / 2 : ℝ) * (paramG4 (phi4FreeEnergy N V₄) (0, V₂) a b c d +
        paramG2 (phi4FreeEnergy N V₄) (0, V₂) a c *
          paramG2 (phi4FreeEnergy N V₄) (0, V₂) b d +
        paramG2 (phi4FreeEnergy N V₄) (0, V₂) a d *
          paramG2 (phi4FreeEnergy N V₄) (0, V₂) b c) :=
  partial2_paramG2_eq_of_v1_zero (isOpen_posDefNegDomain p)
    ((contDiffOn_phi4FreeEnergy hN hV₄).of_le (by simp))
    (hasSchwinger2Rel_phi4FreeEnergy hN hV₄) hV₂ (paramG1_phi4_zero hN hV₄ hV₂) a b c d

private lemma abs_phi4Quartic_le' (H₄ : Fin p → Fin p → Fin p → Fin p → ℝ) :
    ∃ C₄ ≥ 0, ∀ x : FieldSpace p, |phi4Quartic H₄ x| ≤ C₄ * (1 + ‖x‖) ^ 4 := by
  let C₄ : ℝ :=
    (1 / 24 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, |H₄ a b c d|
  refine ⟨C₄, by positivity, fun x ↦ ?_⟩
  rw [phi4Quartic_def, abs_mul, abs_of_nonneg (by norm_num)]
  have hx (i : Fin p) : |x i| ≤ 1 + ‖x‖ :=
    (PiLp.norm_apply_le x i).trans (by linarith [norm_nonneg x])
  have hsum : |∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
      H₄ a b c d * x a * x b * x c * x d| ≤
      ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, |H₄ a b c d| * (1 + ‖x‖) ^ 4 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_))))
    simp only [abs_mul]
    have ha := hx a; have hb := hx b; have hc := hx c; have hd := hx d
    exact (by gcongr : |H₄ a b c d| * |x a| * |x b| * |x c| * |x d| ≤
      |H₄ a b c d| * (1 + ‖x‖) * (1 + ‖x‖) * (1 + ‖x‖) * (1 + ‖x‖)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans_eq
    (by simp only [C₄, ← Finset.sum_mul]; ring)

/-- **Eq. (5) for `n = 4`**: right-hand coupling derivative of `phi4FreeEnergy` along any
repulsive 4-point perturbation `V₄ + t H₄` at `t = 0` equals the expectation
`⟨phi4Quartic H₄⟩`. -/
theorem hasDerivWithinAt_phi4FreeEnergy_quartic {N : ℝ} (hN : 0 < N)
    {V₄ H₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (hV₄ : IsRepulsive4Tensor V₄) (hH₄ : IsRepulsive4Tensor H₄)
    {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) :
    HasDerivWithinAt
      (fun t : ℝ ↦ phi4FreeEnergy N (fun a b c d ↦ V₄ a b c d + t * H₄ a b c d) z)
      (phi4Expect V₄ z (phi4Quartic H₄)) (Ici 0) 0 := by
  let F : ℝ → FieldSpace p → ℝ :=
    fun t x ↦ Real.exp (phi4Action z.1 z.2 V₄ x) * taylorExpCut 1 (t * phi4Quartic H₄ x)
  let F' : ℝ → FieldSpace p → ℝ :=
    fun t x ↦ Real.exp (phi4Action z.1 z.2 V₄ x) *
      (taylorExpCut 0 (t * phi4Quartic H₄ x) * phi4Quartic H₄ x)
  let bound : FieldSpace p → ℝ := fun x ↦ ‖phi4Quartic H₄ x * Real.exp (phi4Action z.1 z.2 V₄ x)‖
  obtain ⟨C₄, _, hq_bound⟩ := abs_phi4Quartic_le' H₄
  have hq_int : Integrable (fun x : FieldSpace p ↦
      phi4Quartic H₄ x * Real.exp (phi4Action z.1 z.2 V₄ x)) volume :=
    integrable_mul_exp_phi4Action hV₄ hz (continuous_phi4Quartic H₄)
      ⟨C₄, 4, fun x ↦ by simpa [Real.norm_eq_abs] using hq_bound x⟩
  have hF0 : F 0 = fun x ↦ Real.exp (phi4Action z.1 z.2 V₄ x) := by ext x; simp [F]
  have hF'0 : F' 0 = fun x ↦ phi4Quartic H₄ x * Real.exp (phi4Action z.1 z.2 V₄ x) := by
    ext x; simp [F', mul_comm]
  have hint := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (x₀ := (0 : ℝ)) (bound := bound) univ_mem
    (Filter.Eventually.of_forall fun t ↦
      ((Real.continuous_exp.comp (continuous_phi4Action z.1 z.2 V₄)).mul
        ((continuous_taylorExpCut 1).comp
          (continuous_const.mul (continuous_phi4Quartic H₄)))).aestronglyMeasurable)
    (hF0 ▸ integrable_exp_phi4Action hV₄ hz) (hF'0 ▸ hq_int.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x t _ ↦ by
      have hcut : |taylorExpCut 0 (t * phi4Quartic H₄ x)| ≤ 1 := by
        simpa using abs_taylorExpCut_le 0 (t * phi4Quartic H₄ x)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul]
      calc Real.exp (phi4Action z.1 z.2 V₄ x) *
            (|taylorExpCut 0 (t * phi4Quartic H₄ x)| * |phi4Quartic H₄ x|)
          ≤ Real.exp (phi4Action z.1 z.2 V₄ x) * (1 * |phi4Quartic H₄ x|) := by gcongr
        _ = bound x := by
            simp only [bound, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]; ring)
    hq_int.norm
    (Filter.Eventually.of_forall fun x t _ ↦ by
      have hcut := (hasDerivAt_taylorExpCut 0 (t * phi4Quartic H₄ x)).comp t
        ((hasDerivAt_id t).mul_const (phi4Quartic H₄ x))
      simpa [F, F', mul_assoc] using hcut.const_mul (Real.exp (phi4Action z.1 z.2 V₄ x)))
  have hZ0_ne : N * ∫ x : FieldSpace p, F 0 x ≠ 0 := by
    rw [hF0, ← phi4Partition_def]; exact phi4Partition_ne_zero hN hV₄ hz
  have hlog := ((hint.2.const_mul N).log hZ0_ne).hasDerivWithinAt (s := Ici 0)
  have heq_on : Set.EqOn
      (fun t : ℝ ↦ phi4FreeEnergy N (fun a b c d ↦ V₄ a b c d + t * H₄ a b c d) z)
      (fun t : ℝ ↦ Real.log (N * ∫ x : FieldSpace p, F t x)) (Ici 0) := fun t ht ↦ by
    dsimp only; rw [phi4FreeEnergy_def, phi4Partition_def]; congr 2
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hq_add : phi4Quartic (fun a b c d ↦ V₄ a b c d + t * H₄ a b c d) x =
        phi4Quartic V₄ x + t * phi4Quartic H₄ x := by
      simp only [phi4Quartic_def, add_mul, Finset.sum_add_distrib, mul_assoc]
      simp only [← Finset.mul_sum]; ring
    dsimp only [F]
    rw [taylorExpCut_of_nonpos 1 (mul_nonpos_of_nonneg_of_nonpos ht (hH₄.phi4Quartic_nonpos x)),
      ← Real.exp_add, phi4Action_def, phi4Action_def, hq_add]; ring_nf
  have hderiv_val : (N * ∫ x : FieldSpace p, F' 0 x) / (N * ∫ x : FieldSpace p, F 0 x) =
      phi4Expect V₄ z (phi4Quartic H₄) := by
    rw [phi4Expect_eq_div_phi4Partition hN.ne', phi4Partition_def, hF0, hF'0]
  exact (hlog.congr heq_on (heq_on Set.self_mem_Ici)).congr_deriv hderiv_val

end SecondLegendreAndParquet

/-! ### 3. Concrete Nontrivial Interacting Repulsive $\Phi^4$ Witnesses (`p = 1`, `p = 2`) -/

section Witnesses

/-- Diagonal repulsive quartic coupling tensor `V₄^{abcd} = -lam * δ_{abcd}`. -/
def repulsiveQuarticDiag (p : ℕ) (lam : ℝ) (a b c d : Fin p) : ℝ :=
  if a = b ∧ b = c ∧ c = d then -lam else 0

theorem repulsiveQuarticDiag_def (p : ℕ) (lam : ℝ) (a b c d : Fin p) :
    repulsiveQuarticDiag p lam a b c d = if a = b ∧ b = c ∧ c = d then -lam else 0 := by rfl

@[simp]
theorem repulsiveQuarticDiag_apply (p : ℕ) (lam : ℝ) (a b c d : Fin p) :
    repulsiveQuarticDiag p lam a b c d = if a = b ∧ b = c ∧ c = d then -lam else 0 := by rfl

/-- Full permutation symmetry of `repulsiveQuarticDiag`. -/
theorem isSymm4Tensor_repulsiveQuarticDiag (p : ℕ) (lam : ℝ) :
    IsSymm4Tensor (repulsiveQuarticDiag p lam) := by
  rw [IsSymm4Tensor_def]; intro σ idx
  have hall (f : Fin 4 → Fin p) :
      (f 0 = f 1 ∧ f 1 = f 2 ∧ f 2 = f 3) ↔ ∀ i : Fin 4, f i = f 0 :=
    ⟨fun ⟨h01, h12, h23⟩ i ↦ by fin_cases i <;> simp [h01, h12, h23],
     fun h ↦ ⟨(h 1).symm, (h 1).trans (h 2).symm, (h 2).trans (h 3).symm⟩⟩
  have hiff : (idx (σ 0) = idx (σ 1) ∧ idx (σ 1) = idx (σ 2) ∧ idx (σ 2) = idx (σ 3)) ↔
      (idx 0 = idx 1 ∧ idx 1 = idx 2 ∧ idx 2 = idx 3) := by
    rw [hall (fun i ↦ idx (σ i)), hall idx]
    exact ⟨fun h i ↦ by
        have h1 := h (σ.symm i); have h2 := h (σ.symm 0); simpa using h1.trans h2.symm,
      fun h i ↦ (h (σ i)).trans (h (σ 0)).symm⟩
  simp only [repulsiveQuarticDiag_apply, hiff]

/-- Repulsivity of `repulsiveQuarticDiag p lam` whenever `0 ≤ lam`. -/
theorem isRepulsive4Tensor_repulsiveQuarticDiag (p : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsRepulsive4Tensor (repulsiveQuarticDiag p lam) := by
  rw [IsRepulsive4Tensor_def]; intro x; refine Finset.sum_nonpos fun a _ ↦ ?_
  have hbc (b : Fin p) :
      (∑ c : Fin p, ∑ d : Fin p,
        repulsiveQuarticDiag p lam a b c d * x a * x b * x c * x d) =
        if a = b then -lam * (x a) ^ 4 else 0 := by
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), Finset.sum_eq_single a
        (fun c _ hc ↦ Finset.sum_eq_zero fun d _ ↦ by simp [hc.symm]) (by simp),
        Finset.sum_eq_single a (fun d _ hd ↦ by simp [hd.symm]) (by simp)]
      simp; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab)]
      exact Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ by simp [hab]
  simp_rw [hbc]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  nlinarith [sq_nonneg ((x a) ^ 2), show (x a) ^ 4 = ((x a) ^ 2) ^ 2 by ring]

/-- Non-vacuity witness for any positive dimension `0 < p`: `((0, -I)) ∈ posDefNegDomain p` and
`repulsiveQuarticDiag p 1` is a nonzero repulsive 4-tensor. -/
theorem phi4_nonvacuity_witness (p : ℕ) (hp : 0 < p) :
    ((0 : FieldSpace p), -(⟨1, IsSelfAdjoint.one _⟩ : SymMat p)) ∈ posDefNegDomain p ∧
      repulsiveQuarticDiag p 1 ≠ 0 ∧ IsRepulsive4Tensor (repulsiveQuarticDiag p 1) := by
  refine ⟨?_, ?_, isRepulsive4Tensor_repulsiveQuarticDiag p zero_le_one⟩
  · simp only [mem_posDefNegDomain_iff, NegMemClass.coe_neg, neg_neg]
    exact Matrix.PosDef.one
  · intro h0
    let z0 : Fin p := ⟨0, hp⟩
    have hv := congrFun (congrFun (congrFun (congrFun h0 z0) z0) z0) z0
    simp [repulsiveQuarticDiag_apply] at hv

private lemma neg_one_mem_posDefNegDomain (p : ℕ) :
    ((0 : FieldSpace p), -(⟨1, IsSelfAdjoint.one _⟩ : SymMat p)) ∈ posDefNegDomain p := by
  simp only [mem_posDefNegDomain_iff, NegMemClass.coe_neg, neg_neg]
  exact Matrix.PosDef.one

/-- Concrete interacting repulsive $\Phi^4$ instantiation of the parquet equation (Eq. 33)
with `N = 1`, `V₂ = -I`, and `V₄ = repulsiveQuarticDiag p 1`. -/
theorem phi4_parquetEquation_diag_one (p : ℕ) (a b c d : Fin p) :
    let W := phi4FreeEnergy 1 (repulsiveQuarticDiag p 1)
    let U := posDefNegDomain p
    let V₂ : SymMat p := -(⟨1, IsSelfAdjoint.one _⟩ : SymMat p)
    paramG4 W (0, V₂) a b c d =
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG2 W (0, V₂) a e * paramG2 W (0, V₂) b f *
          partial1 (partial1 (partial1 (partial1 (Lambda2Int W U) e) f) g) h
            (paramHatGrad W (0, V₂)) *
          paramG2 W (0, V₂) g c * paramG2 W (0, V₂) h d +
      2 * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG4 W (0, V₂) b d e f *
          partial2 (partial2 (Lambda2Int W U) g h) e f (paramHatGrad W (0, V₂)) *
          paramG2 W (0, V₂) g a * paramG2 W (0, V₂) h c +
      2 * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG4 W (0, V₂) a b e f *
          partial2 (partial2 (Lambda2Int W U) g h) e f (paramHatGrad W (0, V₂)) *
          paramG2 W (0, V₂) g c * paramG2 W (0, V₂) h d +
      2 * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG4 W (0, V₂) a d e f *
          partial2 (partial2 (Lambda2Int W U) g h) e f (paramHatGrad W (0, V₂)) *
          paramG2 W (0, V₂) g c * paramG2 W (0, V₂) h b :=
  phi4_parquetEquation one_pos (isRepulsive4Tensor_repulsiveQuarticDiag p zero_le_one)
    (neg_one_mem_posDefNegDomain p) a b c d

/-- Concrete interacting repulsive $\Phi^4$ instantiation of the Bethe-Salpeter equation (Eq. 41)
with `N = 1`, `V₂ = -I`, and `V₄ = repulsiveQuarticDiag p 1`. -/
theorem phi4_betheSalpeter_diag_one (p : ℕ) (a b c d : Fin p) :
    let W := phi4FreeEnergy 1 (repulsiveQuarticDiag p 1)
    let U := posDefNegDomain p
    let V₂ : SymMat p := -(⟨1, IsSelfAdjoint.one _⟩ : SymMat p)
    ∑ e : Fin p, ∑ f : Fin p,
        paramG4 W (0, V₂) a b e f * (paramG2Matrix W (0, V₂))⁻¹ e c *
          (paramG2Matrix W (0, V₂))⁻¹ f d =
      4 * ∑ e : Fin p, ∑ f : Fin p,
          paramG2 W (0, V₂) a e * paramG2 W (0, V₂) b f *
            partial2 (partial2 (Lambda2Int W U) c d) e f (paramHatGrad W (0, V₂)) +
        2 * ∑ e : Fin p, ∑ f : Fin p,
          paramG4 W (0, V₂) a b e f *
            partial2 (partial2 (Lambda2Int W U) d c) e f (paramHatGrad W (0, V₂)) :=
  phi4_betheSalpeter one_pos (isRepulsive4Tensor_repulsiveQuarticDiag p zero_le_one)
    (neg_one_mem_posDefNegDomain p) a b c d

/-- Explicit `p = 1` interacting repulsive $\Phi^4$ parquet witness (`V₄ ≠ 0`). -/
theorem phi4_parquetEquation_diag_one_p1 :
    let W := phi4FreeEnergy 1 (repulsiveQuarticDiag 1 1)
    let U := posDefNegDomain 1
    let V₂ : SymMat 1 := -(⟨1, IsSelfAdjoint.one _⟩ : SymMat 1)
    repulsiveQuarticDiag 1 1 ≠ 0 ∧
      paramG4 W (0, V₂) 0 0 0 0 =
        ∑ e : Fin 1, ∑ f : Fin 1, ∑ g : Fin 1, ∑ h : Fin 1,
          paramG2 W (0, V₂) 0 e * paramG2 W (0, V₂) 0 f *
            partial1 (partial1 (partial1 (partial1 (Lambda2Int W U) e) f) g) h
              (paramHatGrad W (0, V₂)) *
            paramG2 W (0, V₂) g 0 * paramG2 W (0, V₂) h 0 +
        2 * ∑ e : Fin 1, ∑ f : Fin 1, ∑ g : Fin 1, ∑ h : Fin 1,
          paramG4 W (0, V₂) 0 0 e f *
            partial2 (partial2 (Lambda2Int W U) g h) e f (paramHatGrad W (0, V₂)) *
            paramG2 W (0, V₂) g 0 * paramG2 W (0, V₂) h 0 +
        2 * ∑ e : Fin 1, ∑ f : Fin 1, ∑ g : Fin 1, ∑ h : Fin 1,
          paramG4 W (0, V₂) 0 0 e f *
            partial2 (partial2 (Lambda2Int W U) g h) e f (paramHatGrad W (0, V₂)) *
            paramG2 W (0, V₂) g 0 * paramG2 W (0, V₂) h 0 +
        2 * ∑ e : Fin 1, ∑ f : Fin 1, ∑ g : Fin 1, ∑ h : Fin 1,
          paramG4 W (0, V₂) 0 0 e f *
            partial2 (partial2 (Lambda2Int W U) g h) e f (paramHatGrad W (0, V₂)) *
            paramG2 W (0, V₂) g 0 * paramG2 W (0, V₂) h 0 :=
  ⟨(phi4_nonvacuity_witness 1 Nat.one_pos).2.1, phi4_parquetEquation_diag_one 1 0 0 0 0⟩

/-- Explicit `p = 2` interacting repulsive $\Phi^4$ parquet witness (`V₄ ≠ 0`). -/
theorem phi4_parquetEquation_diag_one_p2 (a b c d : Fin 2) :
    let W := phi4FreeEnergy 1 (repulsiveQuarticDiag 2 1)
    let U := posDefNegDomain 2
    let V₂ : SymMat 2 := -(⟨1, IsSelfAdjoint.one _⟩ : SymMat 2)
    repulsiveQuarticDiag 2 1 ≠ 0 ∧
      paramG4 W (0, V₂) a b c d =
        ∑ e : Fin 2, ∑ f : Fin 2, ∑ g : Fin 2, ∑ h : Fin 2,
          paramG2 W (0, V₂) a e * paramG2 W (0, V₂) b f *
            partial1 (partial1 (partial1 (partial1 (Lambda2Int W U) e) f) g) h
              (paramHatGrad W (0, V₂)) *
            paramG2 W (0, V₂) g c * paramG2 W (0, V₂) h d +
        2 * ∑ e : Fin 2, ∑ f : Fin 2, ∑ g : Fin 2, ∑ h : Fin 2,
          paramG4 W (0, V₂) b d e f *
            partial2 (partial2 (Lambda2Int W U) g h) e f (paramHatGrad W (0, V₂)) *
            paramG2 W (0, V₂) g a * paramG2 W (0, V₂) h c +
        2 * ∑ e : Fin 2, ∑ f : Fin 2, ∑ g : Fin 2, ∑ h : Fin 2,
          paramG4 W (0, V₂) a b e f *
            partial2 (partial2 (Lambda2Int W U) g h) e f (paramHatGrad W (0, V₂)) *
            paramG2 W (0, V₂) g c * paramG2 W (0, V₂) h d +
        2 * ∑ e : Fin 2, ∑ f : Fin 2, ∑ g : Fin 2, ∑ h : Fin 2,
          paramG4 W (0, V₂) a d e f *
            partial2 (partial2 (Lambda2Int W U) g h) e f (paramHatGrad W (0, V₂)) *
            paramG2 W (0, V₂) g c * paramG2 W (0, V₂) h b :=
  ⟨(phi4_nonvacuity_witness 2 Nat.two_pos).2.1, phi4_parquetEquation_diag_one 2 a b c d⟩

/-- Explicit `p = 1` and `p = 2` interacting repulsive $\Phi^4$ Bethe-Salpeter witnesses
(`V₄ ≠ 0`). -/
theorem phi4_betheSalpeter_diag_one_p1_p2 :
    (repulsiveQuarticDiag 1 1 ≠ 0 ∧
      let W := phi4FreeEnergy 1 (repulsiveQuarticDiag 1 1)
      let U := posDefNegDomain 1
      let V₂ : SymMat 1 := -(⟨1, IsSelfAdjoint.one _⟩ : SymMat 1)
      ∑ e : Fin 1, ∑ f : Fin 1,
          paramG4 W (0, V₂) 0 0 e f * (paramG2Matrix W (0, V₂))⁻¹ e 0 *
            (paramG2Matrix W (0, V₂))⁻¹ f 0 =
        4 * ∑ e : Fin 1, ∑ f : Fin 1,
            paramG2 W (0, V₂) 0 e * paramG2 W (0, V₂) 0 f *
              partial2 (partial2 (Lambda2Int W U) 0 0) e f (paramHatGrad W (0, V₂)) +
          2 * ∑ e : Fin 1, ∑ f : Fin 1,
            paramG4 W (0, V₂) 0 0 e f *
              partial2 (partial2 (Lambda2Int W U) 0 0) e f (paramHatGrad W (0, V₂))) ∧
    (repulsiveQuarticDiag 2 1 ≠ 0 ∧
      ∀ a b c d : Fin 2,
        let W := phi4FreeEnergy 1 (repulsiveQuarticDiag 2 1)
        let U := posDefNegDomain 2
        let V₂ : SymMat 2 := -(⟨1, IsSelfAdjoint.one _⟩ : SymMat 2)
        ∑ e : Fin 2, ∑ f : Fin 2,
            paramG4 W (0, V₂) a b e f * (paramG2Matrix W (0, V₂))⁻¹ e c *
              (paramG2Matrix W (0, V₂))⁻¹ f d =
          4 * ∑ e : Fin 2, ∑ f : Fin 2,
              paramG2 W (0, V₂) a e * paramG2 W (0, V₂) b f *
                partial2 (partial2 (Lambda2Int W U) c d) e f (paramHatGrad W (0, V₂)) +
            2 * ∑ e : Fin 2, ∑ f : Fin 2,
              paramG4 W (0, V₂) a b e f *
                partial2 (partial2 (Lambda2Int W U) d c) e f (paramHatGrad W (0, V₂))) :=
  ⟨⟨(phi4_nonvacuity_witness 1 Nat.one_pos).2.1, phi4_betheSalpeter_diag_one 1 0 0 0 0⟩,
   ⟨(phi4_nonvacuity_witness 2 Nat.two_pos).2.1, fun a b c d ↦
     phi4_betheSalpeter_diag_one 2 a b c d⟩⟩

end Witnesses

end Papers.arxiv_2305_16050
