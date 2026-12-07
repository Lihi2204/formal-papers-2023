module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Bertsimas, Kimberly Villalobos
   Carballo, "Multistage Stochastic Optimization via Kernels", arXiv:2303.06515,
   https://arxiv.org/abs/2303.06515. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06515.Convergence
public import PaperLib.NumericalAnalysis.Approximation.Kernel
import PaperLib.Analysis.PositiveDefinite.Universal
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Compiled Source Discrepancy Counterexamples

Formalizes concrete, zero-`sorry`, standard-Lean-axioms counterexamples for compiled source
discrepancies in Dimitris Bertsimas and Kimberly Villalobos Carballo, *"Multistage Stochastic
Optimization via Kernels"* (`arXiv:2303.06515v1`). See `NonvacuityWitnesses.lean` for the
2-stage compact Gaussian RKHS joint non-vacuity witnesses.

## Main declarations

* `erratum_fsgd_append_sign`, `erratum_ls_solution_transpose`, `erratum_komp_incremental_drift`,
  `erratum_assumption1_kappa_vs_kappa_sq`, `erratum_squared_hinge_not_globally_lipschitz`,
  `erratum_convex_constraint_squared_hinge_not_globally_lipschitz`,
  `erratum_representer_unattained_lambda_zero`, `erratum_representer_unattained_discontinuous`,
  `erratum_lemma2b_large_stepsize`, `erratum_lemma6_missing_square`,
  `erratum_theorem1_unbounded_below_rate`, `erratum_lemma7_missing_lower_bound`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InnerProductSpace Filter Set
open scoped BigOperators Topology NNReal ENNReal Matrix

namespace Papers.arxiv_2303_06515

/-! ### Private Helpers for 1-Stage Unit RKHS Counterexamples -/

section UnitRKHSHelpers

private abbrev unitW : Fin 1 → Type := fun _ ↦ Unit
private abbrev unitR : Fin 1 → ℕ := fun _ ↦ 1
private abbrev unitZ : FullData Unit unitW := ((), fun _ ↦ ())

private def unitVec (a : ℝ) : DecisionVec 1 unitR :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ a

private lemma unitVec_apply (a : ℝ) (t : Fin 1) (i : Fin 1) : unitVec a t i = a := rfl

private lemma decisionVec_one_norm_eq_abs (v : DecisionVec 1 unitR) : ‖v‖ = |v 0 0| := by
  have hsq : ‖v‖ ^ 2 = (v 0 0) ^ 2 := by rw [decisionVec_norm_sq]; simp
  nlinarith [norm_nonneg v, abs_nonneg (v 0 0), sq_abs (v 0 0)]

private lemma hasGradientAt_coord00 (v₀ : DecisionVec 1 unitR) :
    HasGradientAt (fun v : DecisionVec 1 unitR ↦ v 0 0) (unitVec 1) v₀ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq : (fun v : DecisionVec 1 unitR ↦ v 0 0) =
      fun v ↦ (toDual ℝ (DecisionVec 1 unitR) (unitVec 1)) v := by
    funext v
    rw [toDual_apply_apply, PiLp.inner_apply]
    simp [PiLp.inner_apply, unitVec_apply]
  rw [heq]
  exact ContinuousLinearMap.hasFDerivAt _

private lemma hasGradientAt_neg_coord00 (v₀ : DecisionVec 1 unitR) :
    HasGradientAt (fun v : DecisionVec 1 unitR ↦ -(v 0 0)) (-(unitVec 1)) v₀ := by
  rw [hasGradientAt_iff_hasFDerivAt, map_neg]
  exact (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_coord00 v₀)).neg

private lemma unitRKHS_eq_smul_scalarKer {Z : Type*} [Subsingleton Z] (z₀ : Z)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H Z ℝ] (hk1 : RKHS.kernel H z₀ z₀ 1 = 1) (f : H) :
    f = (f z₀) • RKHS.scalarKer H z₀ := by
  refine DFunLike.ext f _ fun z ↦ ?_
  rw [Subsingleton.elim z z₀]
  simp only [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, RKHS.scalarKer_apply, hk1, mul_one]

private lemma unitProductRKHS_eq_smul_atom
    (H : Fin 1 → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
    [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData Unit unitW t) ℝ]
    (hk1 : stageKernel H 0 (prefixDataProj 0 unitZ) (prefixDataProj 0 unitZ) = 1)
    (u : ProductRKHS H unitR) :
    u = (evalDecision H u unitZ 0 0) • productAtom H unitR 0 0 (prefixDataProj 0 unitZ) := by
  refine PiLp.ext fun t ↦ PiLp.ext fun i ↦ ?_
  rw [Fin.eq_zero t, Fin.eq_zero i]
  have h1 : RKHS.kernel (H 0) (prefixDataProj 0 unitZ) (prefixDataProj 0 unitZ) 1 = 1 := by
    rwa [← stageKernel_def]
  have hsub : Subsingleton (PrefixData Unit unitW 0) :=
    ⟨fun a b ↦ Prod.ext (Subsingleton.elim _ _) (funext fun j ↦ j.elim0)⟩
  have hf := unitRKHS_eq_smul_scalarKer (prefixDataProj 0 unitZ) h1 (u 0 0)
  rw [WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, productAtom_def,
    coordEmbed_apply_same, evalDecision_apply, evalStage_apply]
  exact hf

private lemma norm_unitProductRKHS_sq
    (H : Fin 1 → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
    [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData Unit unitW t) ℝ]
    (hk1 : stageKernel H 0 (prefixDataProj 0 unitZ) (prefixDataProj 0 unitZ) = 1)
    (u : ProductRKHS H unitR) :
    ‖u‖ ^ 2 = (evalDecision H u unitZ 0 0) ^ 2 := by
  conv_lhs => rw [unitProductRKHS_eq_smul_atom H hk1 u]
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_productAtom_sq, hk1, mul_one]

private lemma evalDecision_smul_atom
    (H : Fin 1 → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
    [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData Unit unitW t) ℝ]
    (a : ℝ) :
    evalDecision H (a • productAtom H unitR 0 0 (prefixDataProj 0 unitZ)) unitZ 0 0 =
      a * stageKernel H 0 (prefixDataProj 0 unitZ) (prefixDataProj 0 unitZ) := by
  rw [evalDecision_smul, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, evalDecision_apply, evalStage_apply, productAtom_def, coordEmbed_apply_same,
    scalarKer_apply_eq_stageKernel]

private lemma fullGradAtom_unitVec
    (H : Fin 1 → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
    [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData Unit unitW t) ℝ]
    (a : ℝ) :
    fullGradAtom H (unitVec a) unitZ =
      a • productAtom H unitR 0 0 (prefixDataProj 0 unitZ) := by
  rw [fullGradAtom_def, Fin.sum_univ_one, stageGradAtom_def, Fin.sum_univ_one, unitVec_apply]

private lemma productAtom_mem_singleton_dictListSpan {X : Type*}
    (H : Fin 1 → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
    [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData X unitW t) ℝ]
    (z : FullData X unitW) :
    productAtom H unitR 0 0 (prefixDataProj 0 z) ∈ dictListSpan (r := unitR) H [z] := by
  rw [dictListSpan_def, mem_multistageSampleSubspace_iff]
  refine ⟨fun _ ↦ Matrix.of fun _ _ ↦ (1 : ℝ), PiLp.ext fun t ↦ PiLp.ext fun i ↦ ?_⟩
  rw [Fin.eq_zero t, Fin.eq_zero i]
  rw [multistageKernelExpansion_def, productAtom_def, coordEmbed_apply_same]
  change RKHS.scalarKer (H 0) (prefixDataProj 0 z) =
    singleKernelExpansion (H := H 0) (fun m : Fin 1 ↦ prefixDataProj 0 ([z].get m)) (fun _ ↦ 1)
  rw [singleKernelExpansion_def, Fin.sum_univ_one]
  simp

private abbrev unitConstPSD (t : Fin 1) :
    Matrix.PosSemidef (fun _ _ : PrefixData Unit unitW t ↦ (1 : ℝ)) :=
  TauCeti.posSemidef_const_one

private abbrev unitConstH (t : Fin 1) : Type := (unitConstPSD t).KolmogorovSpace

private abbrev unitConstRKHS (t : Fin 1) :
    RKHS ℝ (unitConstH t) (PrefixData Unit unitW t) ℝ :=
  (unitConstPSD t).rkhs

private lemma stageKernel_unitConst_zero :
    let _ := unitConstRKHS
    stageKernel unitConstH 0 (prefixDataProj 0 unitZ) (prefixDataProj 0 unitZ) = 1 := by
  intro _
  rw [stageKernel_def, Matrix.PosSemidef.rkhs_kernel_one]

private lemma assumption1_unitConst :
    let _ := unitConstRKHS
    Assumption1 (X := Unit) (W := unitW) unitConstH 1 := by
  let _ := unitConstRKHS
  rw [assumption1_iff]
  refine ⟨zero_le_one, fun t ↦ ?_, fun t ↦ ?_, fun t z ↦ ?_⟩
  · have hconst : (fun p : PrefixData Unit unitW t × PrefixData Unit unitW t ↦
        stageKernel unitConstH t p.1 p.2) = fun _ ↦ 1 :=
      funext fun _ ↦ by rw [stageKernel_def, Matrix.PosSemidef.rkhs_kernel_one]
    rw [hconst]; exact continuous_const
  · have hconst : stageKernel unitConstH t = fun _ _ ↦ 1 :=
      funext fun _ ↦ funext fun _ ↦ by rw [stageKernel_def, Matrix.PosSemidef.rkhs_kernel_one]
    rw [hconst]
    let _ : Unique (PrefixData Unit unitW t) :=
      ⟨⟨((), fun _ ↦ ())⟩, fun p ↦ Prod.ext (Subsingleton.elim _ _) (funext fun _ ↦ rfl)⟩
    exact TauCeti.IsUniversalKernel.of_unique _ isUnit_one
  · rw [stageKernel_def, Matrix.PosSemidef.rkhs_kernel_one]; norm_num

private lemma assumption2_negCoord00 :
    Assumption2 (fun (v : DecisionVec 1 unitR) (_ : FullData Unit unitW) ↦ -(v 0 0)) 1 := by
  rw [assumption2_iff]
  refine ⟨zero_le_one, fun _ v₁ v₂ ↦ ?_⟩
  rw [one_mul, decisionVec_one_norm_eq_abs]
  rw [show -(v₁ 0 0) - -(v₂ 0 0) = -((v₁ - v₂) 0 0) from by
    simp only [WithLp.ofLp_sub, Pi.sub_apply]; ring, abs_neg]

private lemma assumption3_negCoord00 :
    Assumption3 (fun (v : DecisionVec 1 unitR) (_ : FullData Unit unitW) ↦ -(v 0 0)) := by
  rw [assumption3_iff]
  refine fun _ ↦ ⟨⟨convex_univ, fun v₁ _ v₂ _ a b _ _ _ ↦ by simp⟩,
    fun v ↦ (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_neg_coord00 v)).differentiableAt⟩

private abbrev negCoordCost : DecisionVec 1 unitR → FullData Unit unitW → ℝ := fun v _ ↦ -(v 0 0)
private abbrev unitDirac : Measure (FullData Unit unitW) := Measure.dirac unitZ
private abbrev unitE0 : ProductRKHS unitConstH unitR :=
  let _ := unitConstRKHS
  productAtom unitConstH unitR 0 0 (prefixDataProj 0 unitZ)

private lemma regExpectedLoss_negCoord00_eq (lam : ℝ) (u : ProductRKHS unitConstH unitR) :
    let _ := unitConstRKHS
    regExpectedLoss unitConstH negCoordCost unitDirac lam u =
      -(evalDecision unitConstH u unitZ 0 0) +
        (lam / 2) * (evalDecision unitConstH u unitZ 0 0) ^ 2 := by
  intro _
  rw [regExpectedLoss_def, expectedLoss_def, integral_dirac,
    norm_unitProductRKHS_sq unitConstH stageKernel_unitConst_zero u]

private lemma evalDecision_fsgdStep_negCoord00 (lam η : ℝ) (v : ProductRKHS unitConstH unitR) :
    let _ := unitConstRKHS
    evalDecision unitConstH (fsgdStep unitConstH negCoordCost lam η v unitZ)
        unitZ 0 0 =
      (1 - η * lam) * evalDecision unitConstH v unitZ 0 0 + η := by
  intro _
  have hgrad : fullGradAtom unitConstH (gradient (fun w : DecisionVec 1 unitR ↦ -(w 0 0))
      (evalDecision unitConstH v unitZ)) unitZ =
      (-1 : ℝ) • productAtom unitConstH unitR 0 0 (prefixDataProj 0 unitZ) := by
    rw [(hasGradientAt_neg_coord00 _).gradient,
      show -(unitVec 1) = unitVec (-1) from rfl, fullGradAtom_unitVec]
  rw [fsgdStep_def, lossFuncGrad_def, hgrad, evalDecision_sub, evalDecision_smul,
    evalDecision_smul]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [evalDecision_smul_atom, stageKernel_unitConst_zero]; ring

end UnitRKHSHelpers

/-! ### Part 1: Compiled Source Discrepancy Counterexamples -/

section ErrataCounterexamples

/-- **Erratum 1 (Sections 4.1, 4.2, Algorithm 2, lines 306, 314, 371)**:
on a 1-stage RKHS with $K(z, z) = 1$, linear cost $c(v, z) = v_{0,0}$, $\eta = 1$, $\lambda = 0$,
and $\mathbf{u}^0 = 0$, the functional FSGD update `fsgdStep` evaluates to $-1$, whereas the
paper's printed $+\eta \nabla c$ parameter append evaluates to $+1 \ne -1$. -/
theorem erratum_fsgd_append_sign :
    let z₀ : FullData Unit (fun _ : Fin 1 ↦ Unit) := ((), fun _ ↦ ())
    ∃ hk : ∀ t : Fin 1,
        Matrix.PosSemidef (fun _ _ : PrefixData Unit (fun _ : Fin 1 ↦ Unit) t ↦ (1 : ℝ)),
      let H := fun t : Fin 1 ↦ (hk t).KolmogorovSpace
      let _ : ∀ t, RKHS ℝ (H t) (PrefixData Unit (fun _ : Fin 1 ↦ Unit) t) ℝ := fun t ↦ (hk t).rkhs
      let c : DecisionVec 1 (fun _ ↦ 1) → FullData Unit (fun _ : Fin 1 ↦ Unit) → ℝ :=
        fun v _ ↦ v 0 0
      let g : DecisionVec 1 (fun _ ↦ 1) :=
        gradient (fun v ↦ c v z₀) (evalDecision H (0 : ProductRKHS H (fun _ ↦ 1)) z₀)
      let D₀ : Fin 0 → FullData Unit (fun _ : Fin 1 ↦ Unit) := Fin.elim0
      let A_printed : (t : Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
        fun t ↦ Matrix.of fun i _ ↦ (1 : ℝ) * g t i
      let u_fsgd : ProductRKHS H (fun _ ↦ 1) := fsgdStep H c 0 1 0 z₀
      let u_printed : ProductRKHS H (fun _ ↦ 1) :=
        multistageKernelExpansion H (dictSnoc D₀ z₀) A_printed
      evalDecision H u_fsgd z₀ 0 0 = -1 ∧
      evalDecision H u_printed z₀ 0 0 = 1 ∧
      evalDecision H u_fsgd z₀ 0 0 ≠ evalDecision H u_printed z₀ 0 0 ∧
      u_fsgd ≠ u_printed := by
  intro z₀
  refine ⟨unitConstPSD, ?_⟩
  let H := unitConstH
  let _ := unitConstRKHS
  have hk1 : stageKernel H 0 (prefixDataProj 0 unitZ) (prefixDataProj 0 unitZ) = 1 :=
    stageKernel_unitConst_zero
  have hgrad : gradient (fun v : DecisionVec 1 unitR ↦ v 0 0)
      (evalDecision H (0 : ProductRKHS H unitR) unitZ) = unitVec 1 :=
    (hasGradientAt_coord00 _).gradient
  have hfsgd : evalDecision H
      (fsgdStep H (fun (v : DecisionVec 1 unitR) _ ↦ v 0 0) 0 1 0 unitZ) unitZ 0 0 = -1 := by
    have heq : fsgdStep H (fun (v : DecisionVec 1 unitR) _ ↦ v 0 0) 0 1 0 unitZ =
        (-1 : ℝ) • productAtom H unitR 0 0 (prefixDataProj 0 unitZ) := by
      rw [fsgdStep_def, lossFuncGrad_def, hgrad, fullGradAtom_unitVec, smul_zero, zero_sub,
        one_smul, one_smul, neg_smul, one_smul]
    rw [heq, evalDecision_smul_atom, hk1, mul_one]
  have hprinted : evalDecision H
      (multistageKernelExpansion H (dictSnoc (Fin.elim0 : Fin 0 → FullData Unit unitW) unitZ)
        (fun t ↦ Matrix.of fun i _ ↦
          (1 : ℝ) * gradient (fun v : DecisionVec 1 unitR ↦ v 0 0)
            (evalDecision H (0 : ProductRKHS H unitR) unitZ) t i))
      unitZ 0 0 = 1 := by
    rw [evalDecision_apply, evalStage_multistageKernelExpansion, Fin.sum_univ_one]
    simp only [hgrad, dictSnoc_def, Matrix.of_apply, unitVec_apply, hk1, mul_one]
  refine ⟨hfsgd, hprinted, by linarith, fun heq ↦ ?_⟩
  have h := congrArg (fun u ↦ evalDecision H u unitZ 0 0) heq
  linarith

/-- **Erratum 2 (Section 4.2, Eq. (14), line 327)**:
for explicit $2 \times 2$ SPD Gram matrix $K_{DD} = \begin{pmatrix} 2 & 1 \\ 1 & 3 \end{pmatrix}$,
cross matrix $K_{D\tilde{D}} = \begin{pmatrix} 1 & 0 \\ 0 & 2 \end{pmatrix}$, and
$\tilde{A} = \begin{pmatrix} 1 & 2 \\ 0 & 1 \end{pmatrix}$, the paper's left-multiplied formula
$A_{\mathrm{paper}} = K_{DD}^{-1} K_{D\tilde{D}} \tilde{A}$ differs from the true right-multiplied
least-squares solution $A_{\mathrm{true}} = (K_{DD}^{-1} K_{D\tilde{D}} \tilde{A}^\top)^\top$ and
fails both forms of the normal equation $A K_{DD} = \tilde{A} K_{D\tilde{D}}^\top$ and
$K_{DD} A^\top = K_{D\tilde{D}} \tilde{A}^\top$. -/
theorem erratum_ls_solution_transpose :
    let K_DD : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 3]
    let K_cross : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]
    let A_tilde : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 0, 1]
    let A_true : Matrix (Fin 2) (Fin 2) ℝ := (K_DD⁻¹ * K_cross * A_tildeᵀ)ᵀ
    let A_paper : Matrix (Fin 2) (Fin 2) ℝ := K_DD⁻¹ * K_cross * A_tilde
    K_DD.PosDef ∧
    A_true * K_DD = A_tilde * K_crossᵀ ∧
    K_DD * A_trueᵀ = K_cross * A_tildeᵀ ∧
    A_paper ≠ A_true ∧
    A_paper * K_DD ≠ A_tilde * K_crossᵀ ∧
    K_DD * A_paperᵀ ≠ K_cross * A_tildeᵀ := by
  intro K_DD K_cross A_tilde A_true A_paper
  have hK_symm : K_DDᵀ = K_DD := by ext i j; fin_cases i <;> fin_cases j <;> simp [K_DD]
  have hdet : K_DD.det = 5 := by simp [K_DD, Matrix.det_fin_two]; norm_num
  have hunit : IsUnit K_DD.det := hdet ▸ (by norm_num : IsUnit (5 : ℝ))
  have hposdef : K_DD.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by simpa [Matrix.IsHermitian,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hK_symm,
      fun x hx ↦ ?_⟩
    have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    simp only [K_DD, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
    rcases hx_ne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1)]
  have hK_inv : K_DD⁻¹ = !![(3 : ℝ) / 5, -1 / 5; -1 / 5, 2 / 5] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [K_DD, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte]; norm_num)
  have hKC : K_DD⁻¹ * K_cross = !![(3 : ℝ) / 5, -2 / 5; -1 / 5, 4 / 5] := by
    rw [hK_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [K_cross, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; norm_num)
  have hApaper : A_paper = !![(3 : ℝ) / 5, 4 / 5; -1 / 5, 2 / 5] := by
    change (K_DD⁻¹ * K_cross) * A_tilde = _
    rw [hKC]
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [A_tilde, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; norm_num)
  have hAtrue : A_true = !![(-1 : ℝ) / 5, 7 / 5; -2 / 5, 4 / 5] := by
    change ((K_DD⁻¹ * K_cross) * A_tildeᵀ)ᵀ = _
    rw [hKC]
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [A_tilde, Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue]; norm_num)
  have hnorm_right : K_DD * A_trueᵀ = K_cross * A_tildeᵀ := by
    dsimp [A_true]
    rw [Matrix.transpose_transpose, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv_cancel_left _ _ hunit]
  have hnorm_left : A_true * K_DD = A_tilde * K_crossᵀ := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, hK_symm] using
      congrArg Matrix.transpose hnorm_right
  have hne : A_paper ≠ A_true := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    rw [hApaper, hAtrue] at h00; norm_num at h00
  have hfail_left : A_paper * K_DD ≠ A_tilde * K_crossᵀ := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    rw [hApaper] at h00
    simp only [K_DD, K_cross, A_tilde, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue] at h00
    norm_num at h00
  have hfail_right : K_DD * A_paperᵀ ≠ K_cross * A_tildeᵀ := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    rw [hApaper] at h00
    simp only [K_DD, K_cross, A_tilde, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue] at h00
    norm_num at h00
  exact ⟨hposdef, hnorm_left, hnorm_right, hne, hfail_left, hfail_right⟩

/-- **Erratum 3 (Section 4.2 Algorithm 1 lines 339–349 vs. Appendix B Lemma 4
line 925)**: in a 2-dimensional RKHS on `Fin 2` with identity kernel, for any $\varepsilon > 0$
and $\tilde{\mathbf{u}} = \varepsilon \mathbf{e}_0 + \varepsilon \mathbf{e}_1$, incremental
one-atom-at-a-time pruning accepts two consecutive removals each of error $\varepsilon \le
\varepsilon$, arriving at $0$ with total error $\|\tilde{\mathbf{u}} - 0\|_{\mathcal{H}} =
\sqrt{2}\,\varepsilon > \varepsilon$, whereas total-error `komp` satisfies
$\|\tilde{\mathbf{u}} - \mathrm{komp}(\tilde{\mathbf{u}}, \varepsilon, D)\|_{\mathcal{H}} \le
\varepsilon$. -/
theorem erratum_komp_incremental_drift {ε : ℝ} (hε : 0 < ε) :
    let W : Fin 1 → Type := fun _ ↦ Unit
    let r : Fin 1 → ℕ := fun _ ↦ 1
    let K : (t : Fin 1) → PrefixData (Fin 2) W t → PrefixData (Fin 2) W t → ℝ :=
      fun _ p q ↦ if p.1 = q.1 then 1 else 0
    ∃ hk : ∀ t : Fin 1, Matrix.PosSemidef (K t),
      let H : Fin 1 → Type := fun t ↦ (hk t).KolmogorovSpace
      let _ : ∀ t : Fin 1, RKHS ℝ (H t) (PrefixData (Fin 2) W t) ℝ := fun t ↦ (hk t).rkhs
      let z₀ : FullData (Fin 2) W := (0, fun _ ↦ ())
      let z₁ : FullData (Fin 2) W := (1, fun _ ↦ ())
      let e₀ : ProductRKHS H r := productAtom H r 0 0 (prefixDataProj 0 z₀)
      let e₁ : ProductRKHS H r := productAtom H r 0 0 (prefixDataProj 0 z₁)
      let u_tilde : ProductRKHS H r := ε • e₀ + ε • e₁
      let u_mid : ProductRKHS H r := dictProj H [z₁] u_tilde
      let u_final : ProductRKHS H r := dictProj H [] u_mid
      u_mid = ε • e₁ ∧
      u_final = 0 ∧
      ‖u_tilde - u_mid‖ = ε ∧
      ‖u_mid - u_final‖ = ε ∧
      ‖u_tilde - u_final‖ = √2 * ε ∧
      ε < ‖u_tilde - u_final‖ ∧
      ‖u_tilde - komp H u_tilde ε [z₀, z₁]‖ ≤ ε := by
  have hpsd : ∀ t : Fin 1,
      Matrix.PosSemidef (fun p q : PrefixData (Fin 2) unitW t ↦
        if p.1 = q.1 then (1 : ℝ) else 0) := fun t ↦ by
    have h1 := (Matrix.PosSemidef.one (n := Fin 2) (R := ℝ)).submatrix
      (Prod.fst : PrefixData (Fin 2) unitW t → Fin 2)
    exact h1
  refine ⟨hpsd, ?_⟩
  let H : Fin 1 → Type := fun t ↦ (hpsd t).KolmogorovSpace
  let _ : ∀ t : Fin 1, RKHS ℝ (H t) (PrefixData (Fin 2) unitW t) ℝ := fun t ↦ (hpsd t).rkhs
  let z₀ : FullData (Fin 2) unitW := (0, fun _ ↦ ())
  let z₁ : FullData (Fin 2) unitW := (1, fun _ ↦ ())
  let e₀ : ProductRKHS H unitR := productAtom H unitR 0 0 (prefixDataProj 0 z₀)
  let e₁ : ProductRKHS H unitR := productAtom H unitR 0 0 (prefixDataProj 0 z₁)
  let u_tilde : ProductRKHS H unitR := ε • e₀ + ε • e₁
  have hk00 : stageKernel H 0 (prefixDataProj 0 z₀) (prefixDataProj 0 z₀) = 1 := by
    rw [stageKernel_def, Matrix.PosSemidef.rkhs_kernel_one]; simp [z₀]
  have hk11 : stageKernel H 0 (prefixDataProj 0 z₁) (prefixDataProj 0 z₁) = 1 := by
    rw [stageKernel_def, Matrix.PosSemidef.rkhs_kernel_one]; simp [z₁]
  have hk01 : stageKernel H 0 (prefixDataProj 0 z₀) (prefixDataProj 0 z₁) = 0 := by
    rw [stageKernel_def, Matrix.PosSemidef.rkhs_kernel_one]; simp [z₀, z₁]
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by rw [norm_productAtom_sq, hk00]
    nlinarith [norm_nonneg e₀]
  have he₁_norm : ‖e₁‖ = 1 := by
    have hsq : ‖e₁‖ ^ 2 = 1 := by rw [norm_productAtom_sq, hk11]
    nlinarith [norm_nonneg e₁]
  have horth01 : ⟪e₀, e₁⟫_ℝ = 0 := by rw [inner_productAtom_same, hk01]
  have he₁_mem : e₁ ∈ dictListSpan (r := unitR) H [z₁] :=
    productAtom_mem_singleton_dictListSpan H z₁
  have he₀_orth : e₀ ∈ (dictListSpan (r := unitR) H [z₁])ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    rw [dictListSpan_def, mem_multistageSampleSubspace_iff] at hv
    rcases hv with ⟨A, rfl⟩
    have hv_eq : multistageKernelExpansion H (fun i : Fin 1 ↦ ([z₁] : List _).get i) A =
        (A 0 0 0) • e₁ := by
      refine PiLp.ext fun t ↦ PiLp.ext fun i ↦ ?_
      rw [Fin.eq_zero t, Fin.eq_zero i]
      dsimp only [e₁]
      rw [multistageKernelExpansion_def, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_smul,
        Pi.smul_apply, productAtom_def, coordEmbed_apply_same]
      change singleKernelExpansion (H := H 0) (fun m : Fin 1 ↦ prefixDataProj 0 ([z₁].get m))
        (fun m ↦ A 0 0 m) = _
      rw [singleKernelExpansion_def, Fin.sum_univ_one]; rfl
    rw [hv_eq, inner_smul_left, real_inner_comm, horth01, mul_zero]
  have hu_mid : dictProj H [z₁] u_tilde = ε • e₁ := by
    rw [dictProj_def]
    simp only [u_tilde, map_add, map_smul,
      (Submodule.starProjection_apply_eq_zero_iff _).mpr he₀_orth,
      Submodule.starProjection_eq_self_iff.mpr he₁_mem, smul_zero, zero_add]
  have hu_final : dictProj H [] (dictProj H [z₁] u_tilde) = 0 := by
    rw [dictProj_nil, zero_apply]
  have hnorm_step1 : ‖u_tilde - dictProj H [z₁] u_tilde‖ = ε := by
    rw [hu_mid, show u_tilde - ε • e₁ = ε • e₀ by simp [u_tilde], norm_smul,
      Real.norm_of_nonneg hε.le, he₀_norm, mul_one]
  have hnorm_step2 : ‖dictProj H [z₁] u_tilde - dictProj H [] (dictProj H [z₁] u_tilde)‖ = ε := by
    rw [hu_final, hu_mid, sub_zero, norm_smul, Real.norm_of_nonneg hε.le, he₁_norm, mul_one]
  have hnorm_total : ‖u_tilde - dictProj H [] (dictProj H [z₁] u_tilde)‖ = √2 * ε := by
    rw [hu_final, sub_zero]
    have hsq : ‖u_tilde‖ ^ 2 = (√2 * ε) ^ 2 := by
      rw [show u_tilde = ε • e₀ + ε • e₁ from rfl, norm_add_sq_real, norm_smul, norm_smul,
        Real.norm_of_nonneg hε.le, he₀_norm, he₁_norm, inner_smul_left, inner_smul_right,
        horth01, conj_trivial]
      simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    nlinarith [norm_nonneg u_tilde, mul_nonneg (Real.sqrt_nonneg 2) hε.le]
  have hgt : ε < ‖u_tilde - dictProj H [] (dictProj H [z₁] u_tilde)‖ := by
    rw [hnorm_total]
    have hsqrt2 : (1 : ℝ) < √2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith
  have hu_mem : u_tilde ∈ dictListSpan (r := unitR) H [z₀, z₁] := by
    rw [dictListSpan_def, mem_multistageSampleSubspace_iff]
    refine ⟨fun _ ↦ Matrix.of fun _ _ ↦ ε, PiLp.ext fun t ↦ PiLp.ext fun i ↦ ?_⟩
    rw [Fin.eq_zero t, Fin.eq_zero i]
    dsimp only [u_tilde, e₀, e₁]
    rw [multistageKernelExpansion_def, WithLp.ofLp_add, Pi.add_apply,
      WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_smul,
      Pi.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_smul, Pi.smul_apply,
      productAtom_def, coordEmbed_apply_same, productAtom_def, coordEmbed_apply_same]
    change ε • RKHS.scalarKer (H 0) (prefixDataProj 0 z₀) +
        ε • RKHS.scalarKer (H 0) (prefixDataProj 0 z₁) =
      singleKernelExpansion (H := H 0) (fun m : Fin 2 ↦ prefixDataProj 0 ([z₀, z₁].get m))
        (fun _ ↦ ε)
    rw [singleKernelExpansion_def, Fin.sum_univ_two]; rfl
  exact ⟨hu_mid, hu_final, hnorm_step1, hnorm_step2, hnorm_total, hgt,
    norm_sub_komp_le H hε.le hu_mem⟩

/-- **Erratum 4 (Section 5 Assumption 1 line 386 vs. Appendix B Lemma 1 lines 842, 849)**:
on a 1-stage RKHS with constant kernel $K(z, z) = 1/4 \le \kappa$ for $\kappa = 1/4$, the atom
$\mathbf{u} = K(z_0, \cdot)$ satisfies $\|\mathbf{u}(\mathbf{z}_0)\|_2 = \frac{1}{2}
\|\mathbf{u}\|_{\mathcal{H}} > \kappa \|\mathbf{u}\|_{\mathcal{H}}$. -/
theorem erratum_assumption1_kappa_vs_kappa_sq :
    let κ : ℝ := 1 / 4
    let W : Fin 1 → Type := fun _ ↦ Unit
    let r : Fin 1 → ℕ := fun _ ↦ 1
    let K : (t : Fin 1) → PrefixData Unit W t → PrefixData Unit W t → ℝ := fun _ _ _ ↦ 1 / 4
    ∃ hk : ∀ t : Fin 1, Matrix.PosSemidef (K t),
      let H : Fin 1 → Type := fun t ↦ (hk t).KolmogorovSpace
      let _ : ∀ t : Fin 1, RKHS ℝ (H t) (PrefixData Unit W t) ℝ := fun t ↦ (hk t).rkhs
      (∀ (t : Fin 1) (z : FullData Unit W),
        stageKernel H t (prefixDataProj t z) (prefixDataProj t z) ≤ κ) ∧
      ∃ (u : ProductRKHS H r) (z : FullData Unit W),
        ‖evalDecision H u z‖ = (1 / 2 : ℝ) * ‖u‖ ∧
        κ * ‖u‖ < ‖evalDecision H u z‖ := by
  have hpsd : ∀ t : Fin 1,
      Matrix.PosSemidef (fun _ _ : PrefixData Unit unitW t ↦ (1 / 4 : ℝ)) :=
    fun _ ↦ TauCeti.posSemidef_const_of_nonneg (by norm_num)
  refine ⟨hpsd, ?_⟩
  let H : Fin 1 → Type := fun t ↦ (hpsd t).KolmogorovSpace
  let _ : ∀ t : Fin 1, RKHS ℝ (H t) (PrefixData Unit unitW t) ℝ := fun t ↦ (hpsd t).rkhs
  have hk_eq : ∀ (t : Fin 1) (p q : PrefixData Unit unitW t), stageKernel H t p q = 1 / 4 :=
    fun t p q ↦ by rw [stageKernel_def, Matrix.PosSemidef.rkhs_kernel_one]
  refine ⟨fun t z ↦ by rw [hk_eq], productAtom H unitR 0 0 (prefixDataProj 0 unitZ), unitZ, ?_⟩
  have hnorm_u : ‖productAtom H unitR 0 0 (prefixDataProj 0 unitZ)‖ = 1 / 2 := by
    have hsq : ‖productAtom H unitR 0 0 (prefixDataProj 0 unitZ)‖ ^ 2 = 1 / 4 := by
      rw [norm_productAtom_sq, hk_eq]
    nlinarith [norm_nonneg (productAtom H unitR 0 0 (prefixDataProj 0 unitZ))]
  have heval_u : ‖evalDecision H (productAtom H unitR 0 0 (prefixDataProj 0 unitZ)) unitZ‖ =
      1 / 4 := by
    rw [decisionVec_one_norm_eq_abs, evalDecision_apply, evalStage_apply, productAtom_def,
      coordEmbed_apply_same, scalarKer_apply_eq_stageKernel, hk_eq]
    norm_num
  rw [hnorm_u, heval_u]
  constructor <;> norm_num

/-- **Erratum 5 (Section 5 line 400 vs. Eq. (20) lines 462, 831)**:
for $T = 1$, $r = (1)$, zero cost $c \equiv 0$, and the 1-Lipschitz convex linear constraint
$g_0(v) = v_{0,0}$, the squared-hinge penalized loss `penalizedLoss c g ψ` fails global
`Assumption2` for every $C \in \mathbb{R}$ and every $\psi > 0$. -/
theorem erratum_squared_hinge_not_globally_lipschitz {ψ : ℝ} (hψ : 0 < ψ) :
    let W : Fin 1 → Type := fun _ ↦ Unit
    let r : Fin 1 → ℕ := fun _ ↦ 1
    let c : DecisionVec 1 r → FullData Unit W → ℝ := fun _ _ ↦ 0
    let g : Fin 1 → DecisionVec 1 r → ℝ := fun _ v ↦ v 0 0
    Assumption2 c 0 ∧
    Assumption3 c ∧
    (∀ q, ConvexOn ℝ Set.univ (g q)) ∧
    (∀ q v₁ v₂, |g q v₁ - g q v₂| ≤ ‖v₁ - v₂‖) ∧
    ∀ C : ℝ, ¬ Assumption2 (penalizedLoss c g ψ) C := by
  intro W r c g
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [assumption2_iff]; exact ⟨le_rfl, fun _ _ _ ↦ by simp [c]⟩
  · rw [assumption3_iff]; exact fun _ ↦ ⟨convexOn_const 0 convex_univ, differentiable_const 0⟩
  · intro q; exact ⟨convex_univ, fun v₁ _ v₂ _ a b _ _ _ ↦ by simp [g]⟩
  · intro q v₁ v₂
    have h : g q v₁ - g q v₂ = (v₁ - v₂) 0 0 := rfl
    rw [h, ← decisionVec_one_norm_eq_abs]
  · intro C hA2
    rcases (assumption2_iff _ C).mp hA2 with ⟨hC, hlip⟩
    let a : ℝ := max 1 (C / ψ + 1)
    have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have ha_ge : C / ψ + 1 ≤ a := le_max_right _ _
    have hbound := hlip unitZ (unitVec a) 0
    have h0 : penalizedLoss c g ψ 0 unitZ = 0 := by
      simp [penalizedLoss_def, constraintViolation_def, c, g]
    have ha : penalizedLoss c g ψ (unitVec a) unitZ = ψ * a ^ 2 := by
      rw [penalizedLoss_def, constraintViolation_def, Fin.sum_univ_one]
      simp only [c, g, unitVec_apply, zero_add, max_eq_right ha_pos.le]
    have hnorm : ‖unitVec a - 0‖ = a := by
      rw [sub_zero, decisionVec_one_norm_eq_abs, unitVec_apply, abs_of_pos ha_pos]
    rw [ha, h0, sub_zero, abs_of_pos (mul_pos hψ (sq_pos_of_pos ha_pos)), hnorm] at hbound
    have h1 : ψ * a ≤ C := by nlinarith
    have h2 : C + ψ ≤ ψ * a := by
      have := mul_le_mul_of_nonneg_left ha_ge hψ.le
      field_simp [hψ.ne'] at this; linarith
    linarith

/-- **Erratum 5b (Section 5 line 400 vs. Eq. (20) lines 462, 831)**:
moreover, for any nonempty data space, any globally Lipschitz cost $c$, and any convex constraint
$g_{q_0}$ admitting both a feasible point ($g_{q_0}(v_0) \le 0$) and an infeasible point
($g_{q_0}(v_1) > 0$), the squared-hinge penalized loss `penalizedLoss c g ψ` fails `Assumption2`
for every $\psi > 0$ and every $C \in \mathbb{R}$. -/
theorem erratum_convex_constraint_squared_hinge_not_globally_lipschitz
    {X : Type*} {T Q : ℕ} {W : Fin T → Type*} {r : Fin T → ℕ}
    [Nonempty (FullData X W)]
    {c : DecisionVec T r → FullData X W → ℝ} {C_c : ℝ} (hc : Assumption2 c C_c)
    {g : Fin Q → DecisionVec T r → ℝ} {q₀ : Fin Q} (hg_conv : ConvexOn ℝ Set.univ (g q₀))
    {v₀ v₁ : DecisionVec T r} (hv₀ : g q₀ v₀ ≤ 0) (hv₁ : 0 < g q₀ v₁)
    {ψ : ℝ} (hψ : 0 < ψ) (C : ℝ) :
    ¬ Assumption2 (penalizedLoss c g ψ) C := by
  intro hA2
  obtain ⟨z⟩ := ‹Nonempty (FullData X W)›
  rcases (assumption2_iff _ C_c).mp hc with ⟨_, hclip⟩
  rcases (assumption2_iff _ C).mp hA2 with ⟨_, hpenlip⟩
  set d := v₁ - v₀
  set A : ℝ := ψ * (g q₀ v₁) ^ 2
  set B : ℝ := (C_c + C) * ‖d‖
  set K₀ : ℝ := ψ * constraintViolation g v₀
  have hApos : 0 < A := mul_pos hψ (sq_pos_of_pos hv₁)
  have hK₀ : 0 ≤ K₀ := mul_nonneg hψ.le (constraintViolation_nonneg g v₀)
  set t : ℝ := max 1 ((B + K₀) / A + 1)
  have ht1 : 1 ≤ t := le_max_left _ _
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have htge : (B + K₀) / A + 1 ≤ t := le_max_right _ _
  set w := v₀ + t • d
  have hconv_ineq : g q₀ v₁ ≤ (1 - 1 / t) * g q₀ v₀ + (1 / t) * g q₀ w := by
    have ha0 : 0 ≤ 1 - 1 / t := sub_nonneg.mpr (div_le_one_of_le₀ ht1 htpos.le)
    have hb0 : 0 ≤ 1 / t := by positivity
    have hab : (1 - 1 / t) + (1 / t) = 1 := by ring
    have hw_comb : (1 - 1 / t) • v₀ + (1 / t) • w = v₁ := by
      dsimp only [w, d]
      rw [smul_add, smul_smul, one_div_mul_cancel htpos.ne', one_smul,
        ← add_assoc, ← add_smul, sub_add_cancel, one_smul, add_sub_cancel]
    have h := hg_conv.2 (Set.mem_univ v₀) (Set.mem_univ w) ha0 hb0 hab
    simpa only [hw_comb, smul_eq_mul] using h
  have hnonpos : (1 - 1 / t) * g q₀ v₀ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (div_le_one_of_le₀ ht1 htpos.le)) hv₀
  have hgw_ge : t * g q₀ v₁ ≤ g q₀ w := by
    have h1 : g q₀ v₁ ≤ (1 / t) * g q₀ w := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 htpos.le
    rwa [← mul_assoc, mul_one_div_cancel htpos.ne', one_mul] at h2
  have hviol_w : (t * g q₀ v₁) ^ 2 ≤ constraintViolation g w := by
    rw [constraintViolation_def]
    have hterm : max (0 : ℝ) (g q₀ w) ^ 2 ≤ ∑ q : Fin Q, max (0 : ℝ) (g q w) ^ 2 :=
      Finset.single_le_sum (f := fun q : Fin Q ↦ max (0 : ℝ) (g q w) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ q₀)
    have hsq : (t * g q₀ v₁) ^ 2 ≤ max (0 : ℝ) (g q₀ w) ^ 2 := by
      have hpos_tg : 0 ≤ t * g q₀ v₁ := mul_nonneg htpos.le hv₁.le
      exact sq_le_sq' (by linarith [le_max_left (0 : ℝ) (g q₀ w)])
        (le_trans hgw_ge (le_max_right _ _))
    exact hsq.trans hterm
  have hnorm_w : ‖w - v₀‖ = t * ‖d‖ := by
    rw [show w - v₀ = t • d from add_sub_cancel_left v₀ (t • d), norm_smul,
      Real.norm_of_nonneg htpos.le]
  have hc_bound := hclip z w v₀
  have hpen_bound := hpenlip z w v₀
  rw [hnorm_w] at hc_bound hpen_bound
  have hpen_diff : penalizedLoss c g ψ w z - penalizedLoss c g ψ v₀ z ≤ C * (t * ‖d‖) :=
    (le_abs_self _).trans hpen_bound
  have hc_diff : -(C_c * (t * ‖d‖)) ≤ c w z - c v₀ z := by
    have := neg_le_of_abs_le hc_bound
    linarith
  have hlower : A * t ^ 2 - C_c * (t * ‖d‖) - K₀ ≤
      penalizedLoss c g ψ w z - penalizedLoss c g ψ v₀ z := by
    rw [penalizedLoss_def, penalizedLoss_def]
    have hmul := mul_le_mul_of_nonneg_left hviol_w hψ.le
    have hAt : A * t ^ 2 = ψ * (t * g q₀ v₁) ^ 2 := by dsimp only [A]; ring
    linarith
  have hquad : A * t * t ≤ B * t + K₀ := by
    have hB_eq : B * t = (C_c + C) * (t * ‖d‖) := by dsimp only [B]; ring
    linarith
  have hlin : B * t + K₀ ≤ (B + K₀) * t := by nlinarith [ht1, hK₀]
  have hstrict : B + K₀ < A * t := by
    have hmul := mul_le_mul_of_nonneg_left htge hApos.le
    have h1 : A * ((B + K₀) / A + 1) = B + K₀ + A := by
      rw [mul_add, mul_div_cancel₀ _ hApos.ne', mul_one]
    linarith
  nlinarith

/-- **Erratum 6a (Appendix A Proposition 1 line 806)**:
on a concrete RKHS with $K(0, 0) = 1$, when $\lambda = 0$ and $c(y, z) = e^{-y}$, the empirical
objective `singleEmpRegObj` admits no minimizer on `Set.univ`. -/
theorem erratum_representer_unattained_lambda_zero :
    let K : Unit → Unit → ℝ := fun _ _ ↦ 1
    ∃ hk : Matrix.PosSemidef K,
      let _ : RKHS ℝ hk.KolmogorovSpace Unit ℝ := hk.rkhs
      let c : ℝ → Unit → ℝ := fun y _ ↦ Real.exp (-y)
      let z : Fin 1 → Unit := fun _ ↦ ()
      ∀ h : hk.KolmogorovSpace, ¬ IsMinOn (singleEmpRegObj c z 0) Set.univ h := by
  refine ⟨TauCeti.posSemidef_const_one, ?_⟩
  dsimp only
  let hk : Matrix.PosSemidef (fun _ _ : Unit ↦ (1 : ℝ)) := TauCeti.posSemidef_const_one
  let _ : RKHS ℝ hk.KolmogorovSpace Unit ℝ := hk.rkhs
  intro h hmin
  let e : hk.KolmogorovSpace := RKHS.scalarKer hk.KolmogorovSpace ()
  have he_eval : e () = 1 := by rw [RKHS.scalarKer_apply, Matrix.PosSemidef.rkhs_kernel_one]
  have hle : singleEmpRegObj (fun y _ ↦ Real.exp (-y)) (fun _ : Fin 1 ↦ ()) 0 h ≤
      singleEmpRegObj (fun y _ ↦ Real.exp (-y)) (fun _ : Fin 1 ↦ ()) 0 (h + e) :=
    hmin (Set.mem_univ (h + e))
  simp only [singleEmpRegObj_def, Fin.sum_univ_one, Nat.cast_one, div_one, one_mul, zero_div,
    zero_mul, add_zero, RKHS.coe_add, Pi.add_apply, he_eval] at hle
  linarith [Real.exp_lt_exp.mpr (by linarith : -(h () + 1) < -h ())]

/-- **Erratum 6b (Appendix A Proposition 1 line 806)**:
on a concrete RKHS with $K(0, 0) = 1$, even for $\lambda = 1 > 0$, the discontinuous bounded loss
$c(y, z) = \mathbf{1}_{y \le 0}$ makes `singleEmpRegObj` fail to attain its infimum on `Set.univ`.
-/
theorem erratum_representer_unattained_discontinuous :
    let K : Unit → Unit → ℝ := fun _ _ ↦ 1
    ∃ hk : Matrix.PosSemidef K,
      let _ : RKHS ℝ hk.KolmogorovSpace Unit ℝ := hk.rkhs
      let c : ℝ → Unit → ℝ := fun y _ ↦ if y ≤ 0 then 1 else 0
      let z : Fin 1 → Unit := fun _ ↦ ()
      ∀ h : hk.KolmogorovSpace, ¬ IsMinOn (singleEmpRegObj c z 1) Set.univ h := by
  refine ⟨TauCeti.posSemidef_const_one, ?_⟩
  dsimp only
  let hk : Matrix.PosSemidef (fun _ _ : Unit ↦ (1 : ℝ)) := TauCeti.posSemidef_const_one
  let _ : RKHS ℝ hk.KolmogorovSpace Unit ℝ := hk.rkhs
  intro h hmin
  let e : hk.KolmogorovSpace := RKHS.scalarKer hk.KolmogorovSpace ()
  have hk1 : RKHS.kernel hk.KolmogorovSpace () () 1 = 1 :=
    Matrix.PosSemidef.rkhs_kernel_one hk () ()
  have he_eval : e () = 1 := by rw [RKHS.scalarKer_apply, hk1]
  have he_norm : ‖e‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, RKHS.inner_scalarKer_left, he_eval]
  have hnorm_sq : ∀ a : ℝ, ‖a • e‖ ^ 2 = a ^ 2 := fun a ↦ by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he_norm, mul_one]
  by_cases hy : h () ≤ 0
  · have hle : singleEmpRegObj (fun y _ ↦ if y ≤ 0 then 1 else 0) (fun _ : Fin 1 ↦ ()) 1 h ≤
        singleEmpRegObj (fun y _ ↦ if y ≤ 0 then 1 else 0) (fun _ : Fin 1 ↦ ()) 1
          ((1 / 2 : ℝ) • e) :=
      hmin (Set.mem_univ ((1 / 2 : ℝ) • e))
    simp only [singleEmpRegObj_def, Fin.sum_univ_one, Nat.cast_one, div_one, one_mul,
      RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, he_eval, mul_one] at hle
    rw [ite_eq_left hy, ite_eq_right (by norm_num : ¬((1 / 2 : ℝ) ≤ 0)), hnorm_sq (1 / 2)] at hle
    nlinarith [sq_nonneg ‖h‖]
  · push Not at hy
    have hle : singleEmpRegObj (fun y _ ↦ if y ≤ 0 then 1 else 0) (fun _ : Fin 1 ↦ ()) 1 h ≤
        singleEmpRegObj (fun y _ ↦ if y ≤ 0 then 1 else 0) (fun _ : Fin 1 ↦ ()) 1
          ((h () / 2) • e) :=
      hmin (Set.mem_univ ((h () / 2) • e))
    simp only [singleEmpRegObj_def, Fin.sum_univ_one, Nat.cast_one, div_one, one_mul,
      RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, he_eval, mul_one] at hle
    rw [ite_eq_right (not_le.mpr hy), ite_eq_right (not_le.mpr (half_pos hy)),
      hnorm_sq (h () / 2)] at hle
    have hh_sq : ‖h‖ ^ 2 = (h ()) ^ 2 := by
      conv_lhs => rw [unitRKHS_eq_smul_scalarKer () hk1 h]
      exact hnorm_sq (h ())
    rw [hh_sq] at hle
    nlinarith [sq_pos_of_pos hy]

/-- **Erratum 7 (Appendix B Lemma 2b lines 862–887)**:
omitting the step-size bound $\eta_n \lambda \le 1$ makes Lemma 2b false: with $c \equiv 0$,
$C = 1$, $\kappa = 1$, $\lambda = 1$, $\eta_0 = 3$, $\varepsilon_0 = 0$, and
$\|\mathbf{u}^0\|_{\mathcal{H}} = 1 \le \kappa C / \lambda = 1$, one SMOK step yields
$\|\mathbf{u}^1\|_{\mathcal{H}} = 2 > 1 = \kappa C / \lambda$. -/
theorem erratum_lemma2b_large_stepsize :
    ∃ hk : ∀ t : Fin 1,
        Matrix.PosSemidef (fun _ _ : PrefixData Unit (fun _ : Fin 1 ↦ Unit) t ↦ (1 : ℝ)),
      let H : Fin 1 → Type := fun t ↦ (hk t).KolmogorovSpace
      let _ : ∀ t : Fin 1, RKHS ℝ (H t) (PrefixData Unit (fun _ : Fin 1 ↦ Unit) t) ℝ :=
        fun t ↦ (hk t).rkhs
      let z₀ : FullData Unit (fun _ : Fin 1 ↦ Unit) := ((), fun _ ↦ ())
      let c : DecisionVec 1 (fun _ ↦ 1) → FullData Unit (fun _ : Fin 1 ↦ Unit) → ℝ := fun _ _ ↦ 0
      let it₀ : SMOKIterate Unit (fun _ : Fin 1 ↦ Unit) H (fun _ ↦ 1) :=
        ⟨[z₀], productAtom H (fun _ ↦ 1) 0 0 (prefixDataProj 0 z₀)⟩
      let S : Fin 1 → FullData Unit (fun _ : Fin 1 ↦ Unit) := fun _ ↦ z₀
      Assumption2 c 1 ∧
      it₀.MemSpan H ∧
      ‖it₀.u‖ = 1 ∧
      ‖smokIterate H c 1 (fun _ ↦ 3) (fun _ ↦ 0) it₀ S 1‖ = 2 ∧
      (1 : ℝ) * 1 / 1 < ‖smokIterate H c 1 (fun _ ↦ 3) (fun _ ↦ 0) it₀ S 1‖ := by
  refine ⟨unitConstPSD, ?_⟩
  let H := unitConstH
  let _ := unitConstRKHS
  let c : DecisionVec 1 unitR → FullData Unit unitW → ℝ := fun _ _ ↦ 0
  let e₀ : ProductRKHS H unitR := productAtom H unitR 0 0 (prefixDataProj 0 unitZ)
  let it₀ : SMOKIterate Unit unitW H unitR := ⟨[unitZ], e₀⟩
  let S : Fin 1 → FullData Unit unitW := fun _ ↦ unitZ
  have hk1 : stageKernel H 0 (prefixDataProj 0 unitZ) (prefixDataProj 0 unitZ) = 1 :=
    stageKernel_unitConst_zero
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by rw [norm_productAtom_sq, hk1]
    nlinarith [norm_nonneg e₀]
  have hc2 : Assumption2 c 1 := by
    rw [assumption2_iff]; exact ⟨zero_le_one, fun _ _ _ ↦ by simp [c, norm_nonneg]⟩
  have hmem0 : it₀.MemSpan H := by
    rw [SMOKIterate.memSpan_iff]; exact productAtom_mem_singleton_dictListSpan H unitZ
  have hgrad0 : lossFuncGrad H c unitZ e₀ = 0 := by
    rw [lossFuncGrad_def]
    have hg : gradient (fun v : DecisionVec 1 unitR ↦ c v unitZ) (evalDecision H e₀ unitZ) = 0 := by
      have h0 : HasGradientAt (fun _ : DecisionVec 1 unitR ↦ (0 : ℝ)) 0
          (evalDecision H e₀ unitZ) := by
        rw [hasGradientAt_iff_hasFDerivAt, map_zero]; exact hasFDerivAt_const (0 : ℝ) _
      exact h0.gradient
    rw [hg, fullGradAtom_def, Fin.sum_univ_one, stageGradAtom_def, Fin.sum_univ_one]; simp
  have hfsgd : fsgdStep H c 1 3 e₀ unitZ = (-2 : ℝ) • e₀ := by
    rw [fsgdStep_def, hgrad0, smul_zero, sub_zero]; norm_num
  have hstep_mem : fsgdStep H c 1 3 e₀ unitZ ∈ dictListSpan (r := unitR) H ([unitZ] ++ [unitZ]) :=
    fsgdStep_mem_dictListSpan_append H c 1 3 ((SMOKIterate.memSpan_iff H it₀).mp hmem0) unitZ
  have hkomp : komp H (fsgdStep H c 1 3 e₀ unitZ) 0 ([unitZ] ++ [unitZ]) = (-2 : ℝ) • e₀ := by
    have h0 := norm_le_zero_iff.mp (norm_sub_komp_le H (le_refl (0 : ℝ)) hstep_mem)
    rw [← hfsgd]; exact (sub_eq_zero.mp h0).symm
  have hu1 : smokIterate H c 1 (fun _ ↦ 3) (fun _ ↦ 0) it₀ S 1 = (-2 : ℝ) • e₀ := by
    change smokIterate H c 1 (fun _ ↦ 3) (fun _ ↦ 0) it₀ S (0 : Fin 1).succ = _
    rw [smokIterate_succ, show (Fin.castSucc (0 : Fin 1)) = 0 from rfl, smokIterateSeq_zero,
      smokStep_u_eq_komp]
    exact hkomp
  have hnorm1 : ‖smokIterate H c 1 (fun _ ↦ 3) (fun _ ↦ 0) it₀ S 1‖ = 2 := by
    rw [hu1, norm_smul, Real.norm_eq_abs, he₀_norm]; norm_num
  exact ⟨hc2, hmem0, he₀_norm, hnorm1, by linarith⟩

/-- **Erratum 8 (Appendix B Lemma 6 lines 978, 992–995, 1004)**:
dropping the exponent $2$ on $\|\mathbf{u}^\lambda - \mathbf{u}^0\|_{\mathcal{H}}^2$ makes the
printed inequality false: on a deterministic 1-stage RKHS with $K = 1$ ($\kappa = 1$),
$c(v, z) = -v_{0,0}$ ($C = 1$), $\lambda = 1/1000$, $\eta = 10$ ($\eta\lambda = 1/100 \le 1$),
$P_2 = 0$, and $\mathbf{u}^0 = 0$, the regularized minimizer satisfies $\|\mathbf{u}^\lambda\| =
1000$, while the $N = 1$ SMOK iterate $\mathbf{u}^1$ has excess regularized risk
$E^\lambda(\mathbf{u}^1) - E^\lambda(\mathbf{u}^\lambda) = 490.05 > 90 =
\frac{\|\mathbf{u}^\lambda - \mathbf{u}^0\|_{\mathcal{H}}}{2\eta} + 4\eta\kappa^2 C^2$. -/
theorem erratum_lemma6_missing_square :
    ∃ hk : ∀ t : Fin 1,
        Matrix.PosSemidef (fun _ _ : PrefixData Unit (fun _ : Fin 1 ↦ Unit) t ↦ (1 : ℝ)),
      let H : Fin 1 → Type := fun t ↦ (hk t).KolmogorovSpace
      let _ : ∀ t : Fin 1, RKHS ℝ (H t) (PrefixData Unit (fun _ : Fin 1 ↦ Unit) t) ℝ :=
        fun t ↦ (hk t).rkhs
      let z₀ : FullData Unit (fun _ : Fin 1 ↦ Unit) := ((), fun _ ↦ ())
      let c : DecisionVec 1 (fun _ ↦ 1) → FullData Unit (fun _ : Fin 1 ↦ Unit) → ℝ :=
        fun v _ ↦ -(v 0 0)
      let μ : Measure (FullData Unit (fun _ : Fin 1 ↦ Unit)) := Measure.dirac z₀
      let lam : ℝ := 1 / 1000
      let η : ℝ := 10
      let S : Fin 1 → FullData Unit (fun _ : Fin 1 ↦ Unit) := fun _ ↦ z₀
      let u₁ : ProductRKHS H (fun _ ↦ 1) :=
        smokEmpiricalMin H c lam (fun _ ↦ η) (fun _ ↦ 0) (smokZeroInit H) S
      let u_lam : ProductRKHS H (fun _ ↦ 1) :=
        (1000 : ℝ) • productAtom H (fun _ ↦ 1) 0 0 (prefixDataProj 0 z₀)
      Assumption1 (X := Unit) (W := fun _ : Fin 1 ↦ Unit) H 1 ∧
      Assumption2 c 1 ∧
      Assumption3 c ∧
      η * lam ≤ 1 ∧
      IsMinOn (regExpectedLoss H c μ lam) Set.univ u_lam ∧
      ‖u_lam‖ = 1000 ∧
      regExpectedLoss H c μ lam u₁ - regExpectedLoss H c μ lam u_lam = 9801 / 20 ∧
      ‖u_lam - 0‖ / (2 * η) + 4 * η * 1 ^ 2 * 1 ^ 2 = 90 ∧
      ‖u_lam - 0‖ / (2 * η) + 4 * η * 1 ^ 2 * 1 ^ 2 <
        regExpectedLoss H c μ lam u₁ - regExpectedLoss H c μ lam u_lam := by
  refine ⟨unitConstPSD, ?_⟩
  let _ := unitConstRKHS
  have hk1 : stageKernel unitConstH 0 (prefixDataProj 0 unitZ) (prefixDataProj 0 unitZ) = 1 :=
    stageKernel_unitConst_zero
  have he₀_norm : ‖unitE0‖ = 1 := by
    have hsq : ‖unitE0‖ ^ 2 = 1 := by rw [norm_productAtom_sq, hk1]
    nlinarith [norm_nonneg unitE0]
  have hreg_eq := regExpectedLoss_negCoord00_eq (1 / 1000)
  have hmin : IsMinOn (regExpectedLoss unitConstH negCoordCost unitDirac (1 / 1000))
      Set.univ ((1000 : ℝ) • unitE0) := by
    intro u _
    change regExpectedLoss unitConstH negCoordCost unitDirac (1 / 1000) ((1000 : ℝ) • unitE0) ≤
      regExpectedLoss unitConstH negCoordCost unitDirac (1 / 1000) u
    rw [hreg_eq, hreg_eq, evalDecision_smul_atom, hk1, mul_one]
    nlinarith [sq_nonneg (evalDecision unitConstH u unitZ 0 0 - 1000)]
  have hnorm_lam : ‖(1000 : ℝ) • unitE0‖ = 1000 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one]
  have hfsgd : fsgdStep unitConstH negCoordCost (1 / 1000) 10
      (0 : ProductRKHS unitConstH unitR) unitZ = (10 : ℝ) • unitE0 := by
    rw [fsgdStep_def, lossFuncGrad_def, (hasGradientAt_neg_coord00 _).gradient,
      show -(unitVec 1) = unitVec (-1) from rfl, fullGradAtom_unitVec, smul_zero, zero_sub,
      smul_smul, ← neg_smul]; norm_num
  have hu1_eq : smokEmpiricalMin (M := 0) unitConstH negCoordCost (1 / 1000) (fun _ ↦ 10)
      (fun _ ↦ 0) (smokZeroInit unitConstH) (fun _ : Fin 1 ↦ unitZ) = (10 : ℝ) • unitE0 := by
    rw [smokEmpiricalMin_def]; dsimp only; rw [Fin.eq_zero (argminFin _)]
    change smokIterate unitConstH negCoordCost (1 / 1000) (fun _ ↦ 10) (fun _ ↦ 0)
      (smokZeroInit unitConstH) (fun _ : Fin 1 ↦ unitZ) (0 : Fin 1).succ = (10 : ℝ) • unitE0
    rw [smokIterate_succ, show (Fin.castSucc (0 : Fin 1)) = 0 from rfl, smokIterateSeq_zero,
      smokStep_u_eq_komp, smokZeroInit_u, smokZeroInit_dict, List.nil_append]
    have hmem : fsgdStep unitConstH negCoordCost (1 / 1000) 10
        (0 : ProductRKHS unitConstH unitR) unitZ ∈
        dictListSpan (r := unitR) unitConstH [unitZ] := by
      simpa only [List.nil_append] using fsgdStep_mem_dictListSpan_append unitConstH negCoordCost
        (1 / 1000) 10 (Submodule.zero_mem (dictListSpan (r := unitR) unitConstH [])) unitZ
    have h0 := norm_le_zero_iff.mp (norm_sub_komp_le unitConstH (le_refl (0 : ℝ)) hmem)
    rw [← hfsgd]; exact (sub_eq_zero.mp h0).symm
  have hdiff : regExpectedLoss unitConstH negCoordCost unitDirac (1 / 1000)
        (smokEmpiricalMin (M := 0) unitConstH negCoordCost (1 / 1000) (fun _ ↦ 10) (fun _ ↦ 0)
          (smokZeroInit unitConstH) (fun _ : Fin 1 ↦ unitZ)) -
      regExpectedLoss unitConstH negCoordCost unitDirac (1 / 1000) ((1000 : ℝ) • unitE0) =
      9801 / 20 := by
    rw [hu1_eq, hreg_eq, hreg_eq, evalDecision_smul_atom, evalDecision_smul_atom, hk1]; norm_num
  have hrhs : ‖(1000 : ℝ) • unitE0 - 0‖ / (2 * 10) + 4 * 10 * 1 ^ 2 * 1 ^ 2 = 90 := by
    rw [sub_zero, hnorm_lam]; norm_num
  exact ⟨assumption1_unitConst, assumption2_negCoord00, assumption3_negCoord00, by norm_num,
    hmin, hnorm_lam, hdiff, hrhs, by linarith⟩

/-- **Erratum 8b (Section 5 Theorem 1 lines 405–415)**:
for every fixed constant $B \in \mathbb{R}$, without a lower bound $E_* \le E(\mathbf{u})$ on
the expected loss, Theorem 1's uniform $\mathcal{O}(\eta / \lambda)$ rate fails even when
$\lambda \le 1$, $\eta \le 1$, $\eta\lambda \le 1$, $\eta = P_1 / \sqrt{N}$ ($P_1 = 1/4$), and
$\varepsilon = P_2 \eta^2$ ($P_2 = 1$). -/
theorem erratum_theorem1_unbounded_below_rate (B : ℝ) :
    let z₀ : FullData Unit (fun _ : Fin 1 ↦ Unit) := ((), fun _ ↦ ())
    let c : DecisionVec 1 (fun _ ↦ 1) → FullData Unit (fun _ : Fin 1 ↦ Unit) → ℝ :=
      fun v _ ↦ -(v 0 0)
    let μ : Measure (FullData Unit (fun _ : Fin 1 ↦ Unit)) := Measure.dirac z₀
    ∃ (M : ℕ) (hk : ∀ t : Fin 1,
        Matrix.PosSemidef (fun _ _ : PrefixData Unit (fun _ : Fin 1 ↦ Unit) t ↦ (1 : ℝ))),
      let H : Fin 1 → Type := fun t ↦ (hk t).KolmogorovSpace
      let _ : ∀ t : Fin 1, RKHS ℝ (H t) (PrefixData Unit (fun _ : Fin 1 ↦ Unit) t) ℝ :=
        fun t ↦ (hk t).rkhs
      let lam : ℝ := 1 / √(M + 1 : ℝ)
      let η : ℝ := (1 / 4 : ℝ) / √(M + 1 : ℝ)
      let u_lam : ProductRKHS H (fun _ ↦ 1) :=
        (1 / lam) • productAtom H (fun _ ↦ 1) 0 0 (prefixDataProj 0 z₀)
      Assumption1 (X := Unit) (W := fun _ : Fin 1 ↦ Unit) H 1 ∧ Assumption2 c 1 ∧ Assumption3 c ∧
      0 < lam ∧ lam ≤ 1 ∧ 0 < η ∧ η ≤ 1 ∧ η * lam ≤ 1 ∧
      IsMinOn (regExpectedLoss H c μ lam) Set.univ u_lam ∧
      B * (η / lam) < ∫ S', (regExpectedLoss H c μ lam
          (smokEmpiricalMin H c lam (fun _ ↦ η) (fun _ ↦ 1 * η ^ 2) (smokZeroInit H) S') -
        regExpectedLoss H c μ lam u_lam) ∂(Measure.pi fun _ : Fin (M + 1) ↦ μ) := by
  have hexM : ∃ M : ℕ, 8 * max B 0 + 1 < √(M + 1 : ℝ) := by
    refine ⟨Nat.ceil ((8 * max B 0 + 1) ^ 2), Real.lt_sqrt_of_sq_lt ?_⟩
    exact lt_of_le_of_lt (Nat.le_ceil ((8 * max B 0 + 1) ^ 2)) (by linarith)
  obtain ⟨M, hrt_gt⟩ := hexM
  refine ⟨M, unitConstPSD, ?_⟩
  let _ := unitConstRKHS
  set rt : ℝ := √(M + 1 : ℝ)
  set lam : ℝ := 1 / rt
  set η : ℝ := (1 / 4 : ℝ) / rt
  have hMpos : (0 : ℝ) < (M + 1 : ℝ) := by positivity
  have hrt1 : (1 : ℝ) ≤ rt := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) M])
  have hlam_pos : 0 < lam := by positivity
  have hlam1 : lam ≤ 1 := div_le_one_of_le₀ hrt1 (by positivity)
  have hη_pos : 0 < η := by positivity
  have hη1 : η ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hηlam : η * lam ≤ 1 := by nlinarith
  have hmin : IsMinOn (regExpectedLoss unitConstH negCoordCost unitDirac lam)
      Set.univ ((1 / lam) • unitE0) := by
    intro u _
    change regExpectedLoss unitConstH negCoordCost unitDirac lam ((1 / lam) • unitE0) ≤
      regExpectedLoss unitConstH negCoordCost unitDirac lam u
    rw [regExpectedLoss_negCoord00_eq, regExpectedLoss_negCoord00_eq, evalDecision_smul_atom,
      stageKernel_unitConst_zero, mul_one]
    have hsq : 0 ≤ (lam / 2) * (evalDecision unitConstH u unitZ 0 0 - 1 / lam) ^ 2 := by
      positivity
    have hid : -(1 / lam) + lam / 2 * (1 / lam) ^ 2 +
        lam / 2 * (evalDecision unitConstH u unitZ 0 0 - 1 / lam) ^ 2 =
        -(evalDecision unitConstH u unitZ 0 0) +
          lam / 2 * (evalDecision unitConstH u unitZ 0 0) ^ 2 := by
      field_simp [hlam_pos.ne']; ring
    linarith
  let S : Fin (M + 1) → FullData Unit unitW := fun _ ↦ unitZ
  have hstep : ∀ n : Fin (M + 2),
      evalDecision unitConstH (smokIterate unitConstH negCoordCost lam (fun _ ↦ η)
        (fun _ ↦ 1 * η ^ 2) (smokZeroInit unitConstH) S n) unitZ 0 0 ≤
        (n.1 : ℝ) * (η + η ^ 2) := by
    refine Fin.induction (by simp [smokIterate_def, smokIterateSeq_zero, smokZeroInit_u]) ?_
    intro i ih
    rw [smokIterate_succ, smokStep_u_eq_komp]
    set cur := smokIterateSeq unitConstH negCoordCost lam (fun _ ↦ η) (fun _ ↦ 1 * η ^ 2)
      (smokZeroInit unitConstH) S i.castSucc
    have hSi : S i = unitZ := rfl
    have hmem : fsgdStep unitConstH negCoordCost lam η cur.u (S i) ∈
        dictListSpan (r := unitR) unitConstH (cur.dict ++ [S i]) :=
      fsgdStep_mem_dictListSpan_append unitConstH negCoordCost lam η
        ((SMOKIterate.memSpan_iff unitConstH _).mp
          (smokIterateSeq_memSpan unitConstH _ _ _ _ (smokZeroInit_memSpan unitConstH) _ _))
        (S i)
    set fstep := fsgdStep unitConstH negCoordCost lam η cur.u (S i)
    set kstep := komp unitConstH fstep (1 * η ^ 2) (cur.dict ++ [S i])
    have hkomp : ‖kstep - fstep‖ ≤ 1 * η ^ 2 := by
      have hk : ‖fstep - kstep‖ ≤ 1 * η ^ 2 := norm_sub_komp_le unitConstH (by positivity) hmem
      rwa [norm_sub_rev] at hk
    have hdiff_le : evalDecision unitConstH kstep unitZ 0 0 -
        evalDecision unitConstH fstep unitZ 0 0 ≤ η ^ 2 := by
      have hdiff_eq : evalDecision unitConstH kstep unitZ 0 0 -
          evalDecision unitConstH fstep unitZ 0 0 =
          evalDecision unitConstH (kstep - fstep) unitZ 0 0 := by
        rw [evalDecision_sub]; rfl
      rw [hdiff_eq]
      set w := kstep - fstep
      have hsq : (evalDecision unitConstH w unitZ 0 0) ^ 2 = ‖w‖ ^ 2 :=
        (norm_unitProductRKHS_sq unitConstH stageKernel_unitConst_zero w).symm
      nlinarith [norm_nonneg w, hkomp]
    have hfsgd : evalDecision unitConstH fstep unitZ 0 0 =
        (1 - η * lam) * evalDecision unitConstH cur.u unitZ 0 0 + η := by
      change evalDecision unitConstH (fsgdStep unitConstH negCoordCost lam η cur.u (S i))
          unitZ 0 0 = _
      rw [hSi]; exact evalDecision_fsgdStep_negCoord00 lam η cur.u
    have h1ml : 0 ≤ 1 - η * lam := sub_nonneg.mpr hηlam
    have h1ml1 : 1 - η * lam ≤ 1 := sub_le_self 1 (by positivity)
    rw [smokIterate_def] at ih
    have hprod : (1 - η * lam) * evalDecision unitConstH cur.u unitZ 0 0 ≤
        (i.1 : ℝ) * (η + η ^ 2) :=
      (mul_le_mul_of_nonneg_left ih h1ml).trans (mul_le_of_le_one_left (by positivity) h1ml1)
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
    change evalDecision unitConstH kstep unitZ 0 0 ≤ ((i.1 : ℝ) + 1) * (η + η ^ 2)
    linarith
  set u_emp := smokEmpiricalMin unitConstH negCoordCost lam (fun _ ↦ η) (fun _ ↦ 1 * η ^ 2)
    (smokZeroInit unitConstH) S
  have hu_le : evalDecision unitConstH u_emp unitZ 0 0 ≤ rt / 2 := by
    change evalDecision unitConstH (smokEmpiricalMin unitConstH negCoordCost lam (fun _ ↦ η)
      (fun _ ↦ 1 * η ^ 2) (smokZeroInit unitConstH) S) unitZ 0 0 ≤ rt / 2
    rw [smokEmpiricalMin_def]; dsimp only
    let j := argminFin fun k : Fin (M + 1) ↦ regEmpiricalLoss unitConstH negCoordCost S lam
      (smokIterate unitConstH negCoordCost lam (fun _ ↦ η) (fun _ ↦ 1 * η ^ 2)
        (smokZeroInit unitConstH) S k.succ)
    have hj_le : (j.succ.1 : ℝ) ≤ (M + 1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    have hle := (hstep j.succ).trans (mul_le_mul_of_nonneg_right hj_le (by positivity))
    have hmul : ((M + 1 : ℝ)) * (η + η ^ 2) = rt / 4 + 1 / 16 := by
      have hsq : rt * rt = (M + 1 : ℝ) := Real.mul_self_sqrt hMpos.le
      dsimp only [η]; rw [← hsq]; field_simp [(by positivity : rt ≠ 0)]; ring
    linarith
  have hgap : rt / 8 ≤ regExpectedLoss unitConstH negCoordCost unitDirac lam u_emp -
      regExpectedLoss unitConstH negCoordCost unitDirac lam ((1 / lam) • unitE0) := by
    rw [regExpectedLoss_negCoord00_eq, regExpectedLoss_negCoord00_eq, evalDecision_smul_atom,
      stageKernel_unitConst_zero, mul_one]
    have h1lam : 1 / lam = rt := by dsimp only [lam]; field_simp
    have hsq : (rt / 2) ^ 2 ≤ (evalDecision unitConstH u_emp unitZ 0 0 - 1 / lam) ^ 2 := by
      rw [h1lam]; nlinarith
    have hid : -(evalDecision unitConstH u_emp unitZ 0 0) +
          lam / 2 * (evalDecision unitConstH u_emp unitZ 0 0) ^ 2 -
        (-(1 / lam) + lam / 2 * (1 / lam) ^ 2) =
        lam / 2 * (evalDecision unitConstH u_emp unitZ 0 0 - 1 / lam) ^ 2 := by
      field_simp [hlam_pos.ne']; ring
    rw [hid]
    calc rt / 8 = (1 / rt) / 2 * (rt / 2) ^ 2 := by field_simp [(by positivity : rt ≠ 0)]; ring
      _ ≤ lam / 2 * (evalDecision unitConstH u_emp unitZ 0 0 - 1 / lam) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
  have hint : ∫ S', (regExpectedLoss unitConstH negCoordCost unitDirac lam
          (smokEmpiricalMin unitConstH negCoordCost lam (fun _ ↦ η) (fun _ ↦ 1 * η ^ 2)
            (smokZeroInit unitConstH) S') -
        regExpectedLoss unitConstH negCoordCost unitDirac lam ((1 / lam) • unitE0))
        ∂(Measure.pi fun _ : Fin (M + 1) ↦ unitDirac) =
      regExpectedLoss unitConstH negCoordCost unitDirac lam
        (smokEmpiricalMin unitConstH negCoordCost lam (fun _ ↦ η) (fun _ ↦ 1 * η ^ 2)
          (smokZeroInit unitConstH) S) -
      regExpectedLoss unitConstH negCoordCost unitDirac lam ((1 / lam) • unitE0) := by
    have : IsProbabilityMeasure (Measure.pi fun _ : Fin (M + 1) ↦ unitDirac) := inferInstance
    have hS_all : ∀ S' : Fin (M + 1) → FullData Unit unitW, S' = S := fun S' ↦
      funext fun k ↦ by rcases S' k with ⟨⟨⟩, f⟩; exact Prod.ext rfl (funext fun _ ↦ rfl)
    simp_rw [hS_all]; simp
  have hB : B * (η / lam) < rt / 8 := by
    have hratio : η / lam = 1 / 4 := by dsimp only [η, lam]; field_simp
    rw [hratio]; linarith [le_max_left B 0]
  exact ⟨assumption1_unitConst, assumption2_negCoord00, assumption3_negCoord00, hlam_pos, hlam1,
    hη_pos, hη1, hηlam, hmin, hB.trans_le (hgap.trans_eq hint.symm)⟩

/-- **Erratum 9 (Appendix B Lemma 7 line 1018)**:
omitting the lower-bound term $-c_0$ from the violation numerator makes the literal inequality
false for costs taking negative values: with $K = 1$, $c(v, z) = -v_{0,0}$, $g_0(v) = v_{0,0}$,
feasible $\hat{\mathbf{u}} = 0$ ($C_0 = 0$), $\lambda = 1$, and $\psi = 1$, the regularized
penalized minimizer $\mathbf{u}^{\lambda, \psi}$ achieves
$\psi \mathbb{E}[\max(0, g_0(\mathbf{u}^{\lambda, \psi}(\mathbf{z})))^2] = 1/9 > 0 =
C_0 + \frac{\lambda}{2} \|\hat{\mathbf{u}}\|_{\mathcal{H}}^2$. -/
theorem erratum_lemma7_missing_lower_bound :
    ∃ hk : ∀ t : Fin 1,
        Matrix.PosSemidef (fun _ _ : PrefixData Unit (fun _ : Fin 1 ↦ Unit) t ↦ (1 : ℝ)),
      let H : Fin 1 → Type := fun t ↦ (hk t).KolmogorovSpace
      let _ : ∀ t : Fin 1, RKHS ℝ (H t) (PrefixData Unit (fun _ : Fin 1 ↦ Unit) t) ℝ :=
        fun t ↦ (hk t).rkhs
      let z₀ : FullData Unit (fun _ : Fin 1 ↦ Unit) := ((), fun _ ↦ ())
      let c : DecisionVec 1 (fun _ ↦ 1) → FullData Unit (fun _ : Fin 1 ↦ Unit) → ℝ :=
        fun v _ ↦ -(v 0 0)
      let g : Fin 1 → DecisionVec 1 (fun _ ↦ 1) → ℝ := fun _ v ↦ v 0 0
      let μ : Measure (FullData Unit (fun _ : Fin 1 ↦ Unit)) := Measure.dirac z₀
      let u_hat : ProductRKHS H (fun _ ↦ 1) := 0
      let u_min : ProductRKHS H (fun _ ↦ 1) :=
        (1 / 3 : ℝ) • productAtom H (fun _ ↦ 1) 0 0 (prefixDataProj 0 z₀)
      (∀ z, IsVecFeasible g (evalDecision H u_hat z)) ∧
      (∀ z, c (evalDecision H u_hat z) z ≤ 0) ∧
      IsMinOn (regExpectedLoss H (penalizedLoss c g 1) μ 1) Set.univ u_min ∧
      (1 : ℝ) * (∫ z, constraintViolation g (evalDecision H u_min z) ∂μ) = 1 / 9 ∧
      (0 : ℝ) + ((1 : ℝ) / 2) * ‖u_hat‖ ^ 2 <
        (1 : ℝ) * (∫ z, constraintViolation g (evalDecision H u_min z) ∂μ) := by
  refine ⟨unitConstPSD, ?_⟩
  let _ := unitConstRKHS
  let g : Fin 1 → DecisionVec 1 unitR → ℝ := fun _ v ↦ v 0 0
  have hk1 : stageKernel unitConstH 0 (prefixDataProj 0 unitZ) (prefixDataProj 0 unitZ) = 1 :=
    stageKernel_unitConst_zero
  have hfeas : ∀ z, IsVecFeasible g
      (evalDecision unitConstH (0 : ProductRKHS unitConstH unitR) z) :=
    fun z ↦ by rw [isVecFeasible_iff]; intro _; simp [g]
  have hC0 : ∀ z, negCoordCost (evalDecision unitConstH (0 : ProductRKHS unitConstH unitR) z) z ≤
      0 := fun _ ↦ by simp [negCoordCost]
  have hreg_eq : ∀ u : ProductRKHS unitConstH unitR,
      regExpectedLoss unitConstH (penalizedLoss negCoordCost g 1) unitDirac 1 u =
        -(evalDecision unitConstH u unitZ 0 0) +
          max (0 : ℝ) (evalDecision unitConstH u unitZ 0 0) ^ 2 +
          (1 / 2 : ℝ) * (evalDecision unitConstH u unitZ 0 0) ^ 2 := by
    intro u
    rw [regExpectedLoss_def, expectedLoss_def, integral_dirac, penalizedLoss_def,
      constraintViolation_def, Fin.sum_univ_one, norm_unitProductRKHS_sq unitConstH hk1 u]
    simp only [negCoordCost, g, one_mul]
  have hmin : IsMinOn (regExpectedLoss unitConstH (penalizedLoss negCoordCost g 1) unitDirac 1)
      Set.univ ((1 / 3 : ℝ) • unitE0) := by
    intro u _
    change regExpectedLoss unitConstH (penalizedLoss negCoordCost g 1) unitDirac 1
        ((1 / 3 : ℝ) • unitE0) ≤
      regExpectedLoss unitConstH (penalizedLoss negCoordCost g 1) unitDirac 1 u
    rw [hreg_eq, hreg_eq, evalDecision_smul_atom, hk1, mul_one,
      max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    set a := evalDecision unitConstH u unitZ 0 0
    rcases le_or_gt a 0 with ha | ha
    · rw [max_eq_left ha]; nlinarith [sq_nonneg a]
    · rw [max_eq_right ha.le]; nlinarith [sq_nonneg (a - 1 / 3)]
  have hviol : (1 : ℝ) * (∫ z, constraintViolation g
      (evalDecision unitConstH ((1 / 3 : ℝ) • unitE0) z) ∂unitDirac) = 1 / 9 := by
    rw [one_mul, integral_dirac, constraintViolation_def, Fin.sum_univ_one]
    change max (0 : ℝ) (evalDecision unitConstH ((1 / 3 : ℝ) • unitE0) unitZ 0 0) ^ 2 = 1 / 9
    rw [evalDecision_smul_atom, hk1, mul_one, max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    norm_num
  refine ⟨hfeas, hC0, hmin, hviol, ?_⟩
  rw [hviol, norm_zero]; norm_num

end ErrataCounterexamples

end Papers.arxiv_2303_06515
