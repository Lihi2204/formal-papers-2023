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
public import Papers.arxiv_2303_06515.Complexity
public import PaperLib.Analysis.PositiveDefinite.Universal
public import PaperLib.NumericalAnalysis.Approximation.Kernel
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Compiled Source Discrepancy Counterexamples and Two-Stage Gaussian RKHS Non-Vacuity Witnesses

Formalizes concrete, zero-`sorry`, standard-Lean-axioms counterexamples for every Case-1
discrepancy in Dimitris Bertsimas and Kimberly Villalobos Carballo, *"Multistage Stochastic
Optimization via Kernels"* (`arXiv:2303.06515v1`), together with genuine 2-stage compact Gaussian
RKHS non-vacuity witnesses verifying simultaneous satisfiability of all unconstrained and
constrained convergence, constraint-violation, and complexity-covering hypotheses.

## Main declarations

* Part 1 (compiled source discrepancies): `erratum_fsgd_append_sign`,
  `erratum_ls_solution_transpose`,
  `erratum_komp_incremental_drift`, `erratum_assumption1_kappa_vs_kappa_sq`,
  `erratum_squared_hinge_not_globally_lipschitz`, `erratum_representer_unattained_lambda_zero`,
  `erratum_representer_unattained_discontinuous`, `erratum_lemma2b_large_stepsize`,
  `erratum_lemma6_missing_square`, `erratum_lemma7_missing_lower_bound`.
* Part 2 (2-stage compact Gaussian RKHS non-vacuity): `intended_domain_nonvacuity_unconstrained`,
  `intended_domain_nonvacuity_constrained`.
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

end UnitRKHSHelpers

/-! ### Part 1: Compiled Source Discrepancy Counterexamples (Case 1) -/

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

/-- **Erratum 2 (Section 4.2, `\eqref{LSsolution}`, line 327)**:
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

/-- **Erratum 3 (Section 4.2 Algorithm 1 `\label{KOMP}` lines 339–349 vs. Appendix B Lemma 4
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

/-- **Erratum 5 (Section 5 line 400 vs. `\eqref{augmented_loss}` lines 462, 831)**:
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

/-- **Erratum 6a (Appendix A Proposition 1 `\label{repthmsingle}`, line 806)**:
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

/-- **Erratum 6b (Appendix A Proposition 1 `\label{repthmsingle}`, line 806)**:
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

/-- **Erratum 7 (Appendix B Lemma 2b `\label{lemma2b}`, lines 862–887)**:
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

/-- **Erratum 8 (Appendix B Lemma 6 `\label{rate_conv}`, lines 978, 992–995, 1004)**:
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
  let H := unitConstH
  let _ := unitConstRKHS
  let c : DecisionVec 1 unitR → FullData Unit unitW → ℝ := fun v _ ↦ -(v 0 0)
  let μ : Measure (FullData Unit unitW) := Measure.dirac unitZ
  let e₀ : ProductRKHS H unitR := productAtom H unitR 0 0 (prefixDataProj 0 unitZ)
  have hk1 : stageKernel H 0 (prefixDataProj 0 unitZ) (prefixDataProj 0 unitZ) = 1 :=
    stageKernel_unitConst_zero
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by rw [norm_productAtom_sq, hk1]
    nlinarith [norm_nonneg e₀]
  have hA1 : Assumption1 (X := Unit) (W := unitW) H 1 := by
    rw [assumption1_iff]
    refine ⟨zero_le_one, fun t ↦ ?_, fun t ↦ ?_, fun t z ↦ ?_⟩
    · have hconst : (fun p : PrefixData Unit unitW t × PrefixData Unit unitW t ↦
          stageKernel H t p.1 p.2) = fun _ ↦ 1 :=
        funext fun _ ↦ by rw [stageKernel_def, Matrix.PosSemidef.rkhs_kernel_one]
      rw [hconst]; exact continuous_const
    · have hconst : stageKernel H t = fun _ _ ↦ 1 :=
        funext fun _ ↦ funext fun _ ↦ by rw [stageKernel_def, Matrix.PosSemidef.rkhs_kernel_one]
      rw [hconst]
      let _ : Unique (PrefixData Unit unitW t) :=
        ⟨⟨((), fun _ ↦ ())⟩, fun p ↦ Prod.ext (Subsingleton.elim _ _) (funext fun _ ↦ rfl)⟩
      exact TauCeti.IsUniversalKernel.of_unique _ isUnit_one
    · rw [stageKernel_def, Matrix.PosSemidef.rkhs_kernel_one]; norm_num
  have hc2 : Assumption2 c 1 := by
    rw [assumption2_iff]
    refine ⟨zero_le_one, fun _ v₁ v₂ ↦ ?_⟩
    rw [one_mul, decisionVec_one_norm_eq_abs]
    have h : -(v₁ 0 0) - -(v₂ 0 0) = -((v₁ - v₂) 0 0) := by
      simp only [WithLp.ofLp_sub, Pi.sub_apply]; ring
    rw [h, abs_neg]
  have hc3 : Assumption3 c := by
    rw [assumption3_iff]
    refine fun _ ↦ ⟨⟨convex_univ, fun v₁ _ v₂ _ a b _ _ _ ↦ by simp [c]⟩,
      fun v ↦ (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_neg_coord00 v)).differentiableAt⟩
  have hreg_eq : ∀ u : ProductRKHS H unitR,
      regExpectedLoss H c μ (1 / 1000) u =
        -(evalDecision H u unitZ 0 0) + (1 / 2000 : ℝ) * (evalDecision H u unitZ 0 0) ^ 2 := by
    intro u
    rw [regExpectedLoss_def, expectedLoss_def, integral_dirac, norm_unitProductRKHS_sq H hk1 u]
    simp only [c]; ring
  have hmin : IsMinOn (regExpectedLoss H c μ (1 / 1000)) Set.univ ((1000 : ℝ) • e₀) := by
    intro u _
    change regExpectedLoss H c μ (1 / 1000) ((1000 : ℝ) • e₀) ≤
      regExpectedLoss H c μ (1 / 1000) u
    rw [hreg_eq, hreg_eq, evalDecision_smul_atom, hk1, mul_one]
    nlinarith [sq_nonneg (evalDecision H u unitZ 0 0 - 1000)]
  have hnorm_lam : ‖(1000 : ℝ) • e₀‖ = 1000 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one]
  have hfsgd : fsgdStep H c (1 / 1000) 10 (0 : ProductRKHS H unitR) unitZ = (10 : ℝ) • e₀ := by
    rw [fsgdStep_def, lossFuncGrad_def, (hasGradientAt_neg_coord00 _).gradient]
    have hneg : fullGradAtom H (-(unitVec 1)) unitZ = (-1 : ℝ) • e₀ := by
      have hvec : -(unitVec 1) = unitVec (-1) := rfl
      rw [hvec, fullGradAtom_unitVec]
    rw [hneg, smul_zero, zero_sub, smul_smul, ← neg_smul]; norm_num
  have hu1_eq : smokEmpiricalMin (M := 0) H c (1 / 1000) (fun _ ↦ 10) (fun _ ↦ 0) (smokZeroInit H)
      (fun _ : Fin 1 ↦ unitZ) = (10 : ℝ) • e₀ := by
    rw [smokEmpiricalMin_def]; dsimp only; rw [Fin.eq_zero (argminFin _)]
    change smokIterate H c (1 / 1000) (fun _ ↦ 10) (fun _ ↦ 0) (smokZeroInit H)
      (fun _ : Fin 1 ↦ unitZ) (0 : Fin 1).succ = (10 : ℝ) • e₀
    rw [smokIterate_succ, show (Fin.castSucc (0 : Fin 1)) = 0 from rfl, smokIterateSeq_zero,
      smokStep_u_eq_komp, smokZeroInit_u, smokZeroInit_dict, List.nil_append]
    have hmem : fsgdStep H c (1 / 1000) 10 (0 : ProductRKHS H unitR) unitZ ∈
        dictListSpan (r := unitR) H [unitZ] := by
      have h0mem : (0 : ProductRKHS H unitR) ∈ dictListSpan (r := unitR) H [] :=
        Submodule.zero_mem _
      simpa only [List.nil_append] using
        fsgdStep_mem_dictListSpan_append H c (1 / 1000) 10 h0mem unitZ
    have h0 := norm_le_zero_iff.mp (norm_sub_komp_le H (le_refl (0 : ℝ)) hmem)
    rw [← hfsgd]; exact (sub_eq_zero.mp h0).symm
  have hdiff : regExpectedLoss H c μ (1 / 1000)
        (smokEmpiricalMin (M := 0) H c (1 / 1000) (fun _ ↦ 10) (fun _ ↦ 0) (smokZeroInit H)
          (fun _ : Fin 1 ↦ unitZ)) -
      regExpectedLoss H c μ (1 / 1000) ((1000 : ℝ) • e₀) = 9801 / 20 := by
    rw [hu1_eq, hreg_eq, hreg_eq, evalDecision_smul_atom, evalDecision_smul_atom, hk1]; norm_num
  have hrhs : ‖(1000 : ℝ) • e₀ - 0‖ / (2 * 10) + 4 * 10 * 1 ^ 2 * 1 ^ 2 = 90 := by
    rw [sub_zero, hnorm_lam]; norm_num
  exact ⟨hA1, hc2, hc3, by norm_num, hmin, hnorm_lam, hdiff, hrhs, by linarith⟩

/-- **Erratum 9 (Appendix B Lemma 7 `\label{const-violation}`, line 1018)**:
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
  let H := unitConstH
  let _ := unitConstRKHS
  let c : DecisionVec 1 unitR → FullData Unit unitW → ℝ := fun v _ ↦ -(v 0 0)
  let g : Fin 1 → DecisionVec 1 unitR → ℝ := fun _ v ↦ v 0 0
  let μ : Measure (FullData Unit unitW) := Measure.dirac unitZ
  let e₀ : ProductRKHS H unitR := productAtom H unitR 0 0 (prefixDataProj 0 unitZ)
  have hk1 : stageKernel H 0 (prefixDataProj 0 unitZ) (prefixDataProj 0 unitZ) = 1 :=
    stageKernel_unitConst_zero
  have hfeas : ∀ z, IsVecFeasible g (evalDecision H (0 : ProductRKHS H unitR) z) := fun z ↦ by
    rw [isVecFeasible_iff]; intro _; simp [g]
  have hC0 : ∀ z, c (evalDecision H (0 : ProductRKHS H unitR) z) z ≤ 0 := fun _ ↦ by simp [c]
  have hreg_eq : ∀ u : ProductRKHS H unitR,
      regExpectedLoss H (penalizedLoss c g 1) μ 1 u =
        -(evalDecision H u unitZ 0 0) + max (0 : ℝ) (evalDecision H u unitZ 0 0) ^ 2 +
          (1 / 2 : ℝ) * (evalDecision H u unitZ 0 0) ^ 2 := by
    intro u
    rw [regExpectedLoss_def, expectedLoss_def, integral_dirac, penalizedLoss_def,
      constraintViolation_def, Fin.sum_univ_one, norm_unitProductRKHS_sq H hk1 u]
    simp only [c, g, one_mul]
  have hmin : IsMinOn (regExpectedLoss H (penalizedLoss c g 1) μ 1) Set.univ
      ((1 / 3 : ℝ) • e₀) := by
    intro u _
    change regExpectedLoss H (penalizedLoss c g 1) μ 1 ((1 / 3 : ℝ) • e₀) ≤
      regExpectedLoss H (penalizedLoss c g 1) μ 1 u
    rw [hreg_eq, hreg_eq, evalDecision_smul_atom, hk1, mul_one,
      max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    set a := evalDecision H u unitZ 0 0
    rcases le_or_gt a 0 with ha | ha
    · rw [max_eq_left ha]; nlinarith [sq_nonneg a]
    · rw [max_eq_right ha.le]; nlinarith [sq_nonneg (a - 1 / 3)]
  have hviol : (1 : ℝ) * (∫ z, constraintViolation g
      (evalDecision H ((1 / 3 : ℝ) • e₀) z) ∂μ) = 1 / 9 := by
    rw [one_mul, integral_dirac, constraintViolation_def, Fin.sum_univ_one]
    change max (0 : ℝ) (evalDecision H ((1 / 3 : ℝ) • e₀) unitZ 0 0) ^ 2 = 1 / 9
    rw [evalDecision_smul_atom, hk1, mul_one, max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    norm_num
  refine ⟨hfeas, hC0, hmin, hviol, ?_⟩
  rw [hviol, norm_zero]; norm_num

end ErrataCounterexamples

/-! ### Part 2: Two-Stage Compact Gaussian RKHS Non-Vacuity Witnesses -/

section TwoStageGaussianWitness

private abbrev unitIcc : Type := Set.Icc (0 : ℝ) 1
private abbrev witnessW : Fin 2 → Type := fun _ ↦ unitIcc
private abbrev witnessR : Fin 2 → ℕ := fun _ ↦ 1

private def witnessZero : unitIcc := ⟨0, le_rfl, zero_le_one⟩
private def witnessOne : unitIcc := ⟨1, zero_le_one, le_rfl⟩
private def witnessZ0 : FullData unitIcc witnessW := (witnessZero, fun _ ↦ witnessZero)
private def witnessZ1 : FullData unitIcc witnessW := (witnessOne, fun _ ↦ witnessOne)

private abbrev witnessGauss1D (x y : unitIcc) : ℝ :=
  Real.exp (-1 * ‖(x : ℝ) - (y : ℝ)‖ ^ 2)

private abbrev witnessStageK (t : Fin 2) (p q : PrefixData unitIcc witnessW t) : ℝ :=
  witnessGauss1D p.1 q.1 * ∏ s : Fin t.1, witnessGauss1D (p.2 s) (q.2 s)

private lemma witnessStageK_posSemidef (t : Fin 2) :
    Matrix.PosSemidef (witnessStageK t) := by
  let emb : PrefixData unitIcc witnessW t → EuclideanSpace ℝ (Fin (t.1 + 1)) :=
    fun p ↦ WithLp.toLp 2 (Fin.cons (p.1 : ℝ) fun s ↦ (p.2 s : ℝ))
  have hpsd := (TauCeti.posSemidef_exp_neg_mul_sq_dist
    (E := EuclideanSpace ℝ (Fin (t.1 + 1))) (by norm_num : (0 : ℝ) ≤ 1)).submatrix emb
  have heq : (fun p q : PrefixData unitIcc witnessW t ↦
      Real.exp (-1 * ‖emb p - emb q‖ ^ 2)) = witnessStageK t := by
    funext p q
    have hnorm : ‖emb p - emb q‖ ^ 2 =
        ‖(p.1 : ℝ) - (q.1 : ℝ)‖ ^ 2 + ∑ s : Fin t.1, ‖(p.2 s : ℝ) - (q.2 s : ℝ)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp [emb, Real.norm_eq_abs, sq_abs]
    rw [hnorm, mul_add, Real.exp_add, Finset.mul_sum, Real.exp_sum]
  change Matrix.PosSemidef (fun p q ↦ Real.exp (-1 * ‖emb p - emb q‖ ^ 2)) at hpsd
  rwa [heq] at hpsd

private lemma assumption1_witness :
    let H : Fin 2 → Type := fun t ↦ (witnessStageK_posSemidef t).KolmogorovSpace
    let _ : ∀ t : Fin 2, RKHS ℝ (H t) (PrefixData unitIcc witnessW t) ℝ :=
      fun t ↦ (witnessStageK_posSemidef t).rkhs
    Assumption1 (X := unitIcc) (W := witnessW) H 1 := by
  let H : Fin 2 → Type := fun t ↦ (witnessStageK_posSemidef t).KolmogorovSpace
  let _ : ∀ t : Fin 2, RKHS ℝ (H t) (PrefixData unitIcc witnessW t) ℝ :=
    fun t ↦ (witnessStageK_posSemidef t).rkhs
  rw [assumption1_iff]
  refine ⟨zero_le_one, fun t ↦ ?_, fun t ↦ ?_, fun t z ↦ ?_⟩
  · have h : (fun p : PrefixData unitIcc witnessW t × PrefixData unitIcc witnessW t ↦
        stageKernel H t p.1 p.2) = fun p ↦ witnessStageK t p.1 p.2 :=
      funext fun _ ↦ by rw [stageKernel_def, Matrix.PosSemidef.rkhs_kernel_one]
    rw [h]; fun_prop
  · have h : stageKernel H t = witnessStageK t :=
      funext fun _ ↦ funext fun _ ↦ by rw [stageKernel_def, Matrix.PosSemidef.rkhs_kernel_one]
    rw [h]
    have hk1 : TauCeti.IsUniversalKernel witnessGauss1D :=
      TauCeti.isUniversalKernel_exp_neg_mul_sq_dist (K := Set.Icc (0 : ℝ) 1) zero_lt_one
    exact hk1.prod (TauCeti.IsUniversalKernel.finPi (fun _ ↦ hk1))
  · rw [stageKernel_def, Matrix.PosSemidef.rkhs_kernel_one]
    simp [witnessStageK, witnessGauss1D]

private def witnessMeasure : Measure (FullData unitIcc witnessW) :=
  (1 / 2 : ENNReal) • Measure.dirac witnessZ0 + (1 / 2 : ENNReal) • Measure.dirac witnessZ1

private lemma isProbabilityMeasure_witnessMeasure : IsProbabilityMeasure witnessMeasure := by
  refine ⟨?_⟩
  simp only [witnessMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.add_halves 1

private lemma integrable_witnessMeasure {f : FullData unitIcc witnessW → ℝ} :
    Integrable f witnessMeasure := by
  have hhalf : (1 / 2 : ENNReal) ≠ ⊤ := by simp
  exact ((integrable_dirac (a := witnessZ0) (by simp)).smul_measure hhalf).add_measure
    ((integrable_dirac (a := witnessZ1) (by simp)).smul_measure hhalf)

private abbrev smoothAbs (s : ℝ) : ℝ := √(1 + s ^ 2)

private lemma one_le_smoothAbs (s : ℝ) : 1 ≤ smoothAbs s :=
  calc (1 : ℝ) = √1 := Real.sqrt_one.symm
    _ ≤ √(1 + s ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s])

private lemma smoothAbs_lip (s₁ s₂ : ℝ) : |smoothAbs s₁ - smoothAbs s₂| ≤ |s₁ - s₂| := by
  have h1 : 0 < smoothAbs s₁ := lt_of_lt_of_le zero_lt_one (one_le_smoothAbs s₁)
  have h2 : 0 < smoothAbs s₂ := lt_of_lt_of_le zero_lt_one (one_le_smoothAbs s₂)
  have hsum_pos : 0 < smoothAbs s₁ + smoothAbs s₂ := add_pos h1 h2
  have hdiff : (smoothAbs s₁ - smoothAbs s₂) * (smoothAbs s₁ + smoothAbs s₂) =
      (s₁ - s₂) * (s₁ + s₂) := by
    have hs1 : smoothAbs s₁ ^ 2 = 1 + s₁ ^ 2 := Real.sq_sqrt (by positivity)
    have hs2 : smoothAbs s₂ ^ 2 = 1 + s₂ ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith
  have habs : ∀ s : ℝ, |s| ≤ smoothAbs s := fun s ↦ by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have hsum_le : |s₁ + s₂| ≤ smoothAbs s₁ + smoothAbs s₂ :=
    (abs_add_le s₁ s₂).trans (add_le_add (habs s₁) (habs s₂))
  have hmul : |smoothAbs s₁ - smoothAbs s₂| * (smoothAbs s₁ + smoothAbs s₂) ≤
      |s₁ - s₂| * (smoothAbs s₁ + smoothAbs s₂) := by
    rw [← abs_of_pos hsum_pos, ← abs_mul, hdiff, abs_mul, abs_of_pos hsum_pos]
    exact mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
  exact le_of_mul_le_mul_right hmul hsum_pos

private lemma convexOn_smoothAbs : ConvexOn ℝ Set.univ smoothAbs := by
  refine ⟨convex_univ, fun s₁ _ s₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, smoothAbs]
  have hrhs_nn : 0 ≤ a * √(1 + s₁ ^ 2) + b * √(1 + s₂ ^ 2) := by positivity
  rw [← Real.sqrt_sq hrhs_nn]
  refine Real.sqrt_le_sqrt ?_
  have hprod : 1 + s₁ * s₂ ≤ √(1 + s₁ ^ 2) * √(1 + s₂ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    rcases le_or_gt (1 + s₁ * s₂) 0 with hle | hgt
    · exact hle.trans (Real.sqrt_nonneg _)
    · rw [← Real.sqrt_sq hgt.le]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (s₁ - s₂)])
  have hs1 : √(1 + s₁ ^ 2) ^ 2 = 1 + s₁ ^ 2 := Real.sq_sqrt (by positivity)
  have hs2 : √(1 + s₂ ^ 2) ^ 2 = 1 + s₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hcs : 0 ≤ 2 * a * b * (√(1 + s₁ ^ 2) * √(1 + s₂ ^ 2) - (1 + s₁ * s₂)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hprod)
  have hsub : (a * √(1 + s₁ ^ 2) + b * √(1 + s₂ ^ 2)) ^ 2 - (1 + (a * s₁ + b * s₂) ^ 2) =
      2 * a * b * (√(1 + s₁ ^ 2) * √(1 + s₂ ^ 2) - (1 + s₁ * s₂)) := by
    linear_combination a ^ 2 * hs1 + b ^ 2 * hs2 + (a + b + 1) * hab
  linarith

private lemma differentiable_smoothAbs : Differentiable ℝ smoothAbs := fun s ↦ by
  have hpos : 1 + s ^ 2 ≠ 0 := by positivity
  have heq : smoothAbs = fun x : ℝ ↦ (1 + x ^ 2) ^ (1 / 2 : ℝ) :=
    funext fun x ↦ Real.sqrt_eq_rpow _
  rw [heq]
  exact ((differentiableAt_const (1 : ℝ)).add (differentiableAt_id.pow 2)).rpow_const (Or.inl hpos)

private abbrev witnessCost (v : DecisionVec 2 witnessR) (z : FullData unitIcc witnessW) : ℝ :=
  smoothAbs (v 0 0 - (z.1 : ℝ)) + smoothAbs (v 0 0 + v 1 0 - (z.1 : ℝ) - (z.2 0 : ℝ))

private lemma two_le_witnessCost (v : DecisionVec 2 witnessR) (z : FullData unitIcc witnessW) :
    2 ≤ witnessCost v z := by
  linarith [one_le_smoothAbs (v 0 0 - (z.1 : ℝ)),
    one_le_smoothAbs (v 0 0 + v 1 0 - (z.1 : ℝ) - (z.2 0 : ℝ))]

private lemma witnessCost_zero_le_four (z : FullData unitIcc witnessW) :
    witnessCost 0 z ≤ 4 := by
  have hx0 : (0 : ℝ) ≤ (z.1 : ℝ) := z.1.2.1
  have hx1 : (z.1 : ℝ) ≤ 1 := z.1.2.2
  have hw0 : (0 : ℝ) ≤ (z.2 0 : ℝ) := (z.2 0).2.1
  have hw1 : (z.2 0 : ℝ) ≤ 1 := (z.2 0).2.2
  have h1 : smoothAbs (0 - (z.1 : ℝ)) ≤ 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h2 : smoothAbs (0 + 0 - (z.1 : ℝ) - (z.2 0 : ℝ)) ≤ 5 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  calc witnessCost 0 z
      = smoothAbs (0 - (z.1 : ℝ)) + smoothAbs (0 + 0 - (z.1 : ℝ) - (z.2 0 : ℝ)) := rfl
    _ ≤ 3 / 2 + 5 / 2 := add_le_add h1 h2
    _ = 4 := by norm_num

private lemma abs_coord_le_norm_decisionVec2 (v : DecisionVec 2 witnessR) (t : Fin 2) :
    |v t 0| ≤ ‖v‖ := by
  have hsq : (v t 0) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [decisionVec_norm_sq, Fin.sum_univ_two]
    fin_cases t <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.sum_univ_one] <;>
      nlinarith [sq_nonneg (v 0 0), sq_nonneg (v 1 0)]
  nlinarith [norm_nonneg v, abs_nonneg (v t 0), sq_abs (v t 0)]

private lemma assumption2_witnessCost : Assumption2 witnessCost 3 := by
  rw [assumption2_iff]
  refine ⟨by norm_num, fun z v₁ v₂ ↦ ?_⟩
  have hd0 : |v₁ 0 0 - v₂ 0 0| ≤ ‖v₁ - v₂‖ := abs_coord_le_norm_decisionVec2 (v₁ - v₂) 0
  have hd1 : |v₁ 1 0 - v₂ 1 0| ≤ ‖v₁ - v₂‖ := abs_coord_le_norm_decisionVec2 (v₁ - v₂) 1
  have h1 := smoothAbs_lip (v₁ 0 0 - (z.1 : ℝ)) (v₂ 0 0 - (z.1 : ℝ))
  have h2 := smoothAbs_lip (v₁ 0 0 + v₁ 1 0 - (z.1 : ℝ) - (z.2 0 : ℝ))
    (v₂ 0 0 + v₂ 1 0 - (z.1 : ℝ) - (z.2 0 : ℝ))
  rw [show (v₁ 0 0 - (z.1 : ℝ)) - (v₂ 0 0 - (z.1 : ℝ)) = v₁ 0 0 - v₂ 0 0 by ring] at h1
  rw [show (v₁ 0 0 + v₁ 1 0 - (z.1 : ℝ) - (z.2 0 : ℝ)) -
      (v₂ 0 0 + v₂ 1 0 - (z.1 : ℝ) - (z.2 0 : ℝ)) =
      (v₁ 0 0 - v₂ 0 0) + (v₁ 1 0 - v₂ 1 0) by ring] at h2
  have htri := abs_add_le (smoothAbs (v₁ 0 0 - (z.1 : ℝ)) - smoothAbs (v₂ 0 0 - (z.1 : ℝ)))
    (smoothAbs (v₁ 0 0 + v₁ 1 0 - (z.1 : ℝ) - (z.2 0 : ℝ)) -
      smoothAbs (v₂ 0 0 + v₂ 1 0 - (z.1 : ℝ) - (z.2 0 : ℝ)))
  have hadd := abs_add_le (v₁ 0 0 - v₂ 0 0) (v₁ 1 0 - v₂ 1 0)
  have heq : witnessCost v₁ z - witnessCost v₂ z =
      (smoothAbs (v₁ 0 0 - (z.1 : ℝ)) - smoothAbs (v₂ 0 0 - (z.1 : ℝ))) +
      (smoothAbs (v₁ 0 0 + v₁ 1 0 - (z.1 : ℝ) - (z.2 0 : ℝ)) -
        smoothAbs (v₂ 0 0 + v₂ 1 0 - (z.1 : ℝ) - (z.2 0 : ℝ))) := by ring
  rw [heq]; linarith

private lemma differentiable_coord_decisionVec2 (t : Fin 2) :
    Differentiable ℝ (fun v : DecisionVec 2 witnessR ↦ v t 0) := by
  let L : DecisionVec 2 witnessR →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1)).comp
      (PiLp.proj 2 (fun s : Fin 2 ↦ EuclideanSpace ℝ (Fin (witnessR s))) t)
  exact L.differentiable

private lemma assumption3_witnessCost : Assumption3 witnessCost := by
  rw [assumption3_iff]
  intro z
  refine ⟨⟨convex_univ, fun v₁ _ v₂ _ a b ha hb hab ↦ ?_⟩, ?_⟩
  · simp only [witnessCost, smul_eq_mul, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul,
      Pi.smul_apply]
    have hc1 := convexOn_smoothAbs.2 (Set.mem_univ (v₁ 0 0 - (z.1 : ℝ)))
      (Set.mem_univ (v₂ 0 0 - (z.1 : ℝ))) ha hb hab
    have hc2 := convexOn_smoothAbs.2
      (Set.mem_univ (v₁ 0 0 + v₁ 1 0 - (z.1 : ℝ) - (z.2 0 : ℝ)))
      (Set.mem_univ (v₂ 0 0 + v₂ 1 0 - (z.1 : ℝ) - (z.2 0 : ℝ))) ha hb hab
    simp only [smul_eq_mul] at hc1 hc2
    have he1 : a * v₁ 0 0 + b * v₂ 0 0 - (z.1 : ℝ) =
        a * (v₁ 0 0 - (z.1 : ℝ)) + b * (v₂ 0 0 - (z.1 : ℝ)) := by
      linear_combination (z.1 : ℝ) * hab
    have he2 : a * v₁ 0 0 + b * v₂ 0 0 + (a * v₁ 1 0 + b * v₂ 1 0) - (z.1 : ℝ) - (z.2 0 : ℝ) =
        a * (v₁ 0 0 + v₁ 1 0 - (z.1 : ℝ) - (z.2 0 : ℝ)) +
          b * (v₂ 0 0 + v₂ 1 0 - (z.1 : ℝ) - (z.2 0 : ℝ)) := by
      have hz0 : (z.2 0 : ℝ) = (z.2 0).1 := rfl
      rw [hz0]
      linear_combination ((z.1 : ℝ) + (z.2 0).1) * hab
    rw [he1, he2]; linarith
  · have h0 := differentiable_coord_decisionVec2 0
    have h1 := differentiable_coord_decisionVec2 1
    exact (differentiable_smoothAbs.comp (h0.sub (differentiable_const _))).add
      (differentiable_smoothAbs.comp
        (((h0.add h1).sub (differentiable_const _)).sub (differentiable_const _)))

private lemma measurable_witnessCost (v : DecisionVec 2 witnessR) :
    Measurable (fun z : FullData unitIcc witnessW ↦ witnessCost v z) := by
  have hcont : Continuous (fun z : FullData unitIcc witnessW ↦ witnessCost v z) := by fun_prop
  exact hcont.measurable

private def witnessUStar : AugmentedRule unitIcc witnessW witnessR := fun t ↦
  match t with
  | ⟨0, _⟩ =>
      ⟨fun p ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (p.1 : ℝ),
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
          continuous_subtype_val.comp continuous_fst)⟩
  | ⟨1, _⟩ =>
      ⟨fun p ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (p.2 (0 : Fin 1) : ℝ),
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
          continuous_subtype_val.comp ((continuous_apply _).comp continuous_snd))⟩

private lemma isMinOn_witnessUStar :
    IsMinOn (uncondExpectedCost witnessCost witnessMeasure) Set.univ witnessUStar := by
  intro u _
  change uncondExpectedCost witnessCost witnessMeasure witnessUStar ≤
    uncondExpectedCost witnessCost witnessMeasure u
  rw [uncondExpectedCost_def, uncondExpectedCost_def]
  have huStar_eq : ∀ z : FullData unitIcc witnessW,
      witnessCost (evalAugmentedRule witnessUStar z) z = 2 := fun z ↦ by
    have h0 : evalAugmentedRule witnessUStar z 0 0 = (z.1 : ℝ) := by
      simp [evalAugmentedRule_apply, witnessUStar, prefixDataProj_def]
    have h1 : evalAugmentedRule witnessUStar z 1 0 = (z.2 0 : ℝ) := by
      simp [evalAugmentedRule_apply, witnessUStar, prefixDataProj_def]
    rw [witnessCost, h0, h1]
    norm_num [smoothAbs]
  refine integral_mono integrable_witnessMeasure integrable_witnessMeasure fun z ↦ ?_
  rw [huStar_eq z]; exact two_le_witnessCost _ z

private def huberPos (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if s ≤ 1 then s ^ 2 / 2 else s - 1 / 2

private lemma huberPos_nonneg (s : ℝ) : 0 ≤ huberPos s := by
  unfold huberPos
  split_ifs with h1 h2
  · exact le_rfl
  · positivity
  · linarith

private lemma huberPos_pos_of_pos {s : ℝ} (hs : 0 < s) : 0 < huberPos s := by
  unfold huberPos
  split_ifs with h1 h2
  · linarith
  · positivity
  · linarith

private lemma hasDerivAt_huberPos (s : ℝ) :
    HasDerivAt huberPos (max 0 (min 1 s)) s := by
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · have hloc : huberPos =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs0] with x hx
      simp [huberPos, le_of_lt hx]
    rw [max_eq_left ((min_le_right 1 s).trans hs0.le)]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hloc
  · rw [show max (0 : ℝ) (min 1 0) = 0 by norm_num, hasDerivAt_iff_tendsto_slope_zero]
    have hloc : (fun t : ℝ ↦ t⁻¹ • (huberPos (0 + t) - huberPos 0)) =ᶠ[𝓝[≠] 0]
        fun t : ℝ ↦ if t ≤ 0 then 0 else t / 2 := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)),
        self_mem_nhdsWithin] with t ht1 ht0
      have htne : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht0
      simp only [zero_add, smul_eq_mul, huberPos, le_refl, ↓reduceIte, sub_zero]
      split_ifs with h1 h2
      · simp
      · field_simp [htne]
      · exfalso; linarith [Set.mem_Iio.mp ht1]
    refine Filter.Tendsto.congr' hloc.symm ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 2 * ε))]
      with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    rw [Real.dist_eq, sub_zero]
    split_ifs
    · simpa using hε
    · rw [abs_div, abs_two]; linarith
  · rcases lt_trichotomy s 1 with hs1 | rfl | hs1
    · have hloc : huberPos =ᶠ[𝓝 s] fun x : ℝ ↦ x ^ 2 / 2 := by
        filter_upwards [Ioo_mem_nhds hs0 hs1] with x hx
        simp [huberPos, not_le.mpr hx.1, hx.2.le]
      rw [min_eq_right hs1.le, max_eq_right hs0.le]
      exact (by simpa using (hasDerivAt_pow 2 s).div_const 2 :
        HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) s s).congr_of_eventuallyEq hloc
    · rw [show max (0 : ℝ) (min 1 1) = 1 by norm_num, hasDerivAt_iff_tendsto_slope_zero]
      have hloc : (fun t : ℝ ↦ t⁻¹ • (huberPos (1 + t) - huberPos 1)) =ᶠ[𝓝[≠] 0]
          fun t : ℝ ↦ if t ≤ 0 then 1 + t / 2 else 1 := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)),
          self_mem_nhdsWithin] with t ht1 ht0
        have htne : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht0
        have hpos : 0 < 1 + t := by linarith [Set.mem_Ioi.mp ht1]
        simp only [smul_eq_mul, huberPos, not_le.mpr zero_lt_one, le_refl, ↓reduceIte, one_pow,
          not_le.mpr hpos]
        split_ifs with h1 h2
        · field_simp [htne]; ring
        · exfalso; linarith
        · exfalso; linarith
        · field_simp [htne]; ring
      refine Filter.Tendsto.congr' hloc.symm ?_
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 2 * ε))]
        with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      rw [Real.dist_eq]
      split_ifs
      · simp only [add_sub_cancel_left, abs_div, abs_two]; linarith
      · simpa using hε
    · have hloc : huberPos =ᶠ[𝓝 s] fun x : ℝ ↦ x - 1 / 2 := by
        filter_upwards [Ioi_mem_nhds hs1] with x hx
        simp [huberPos, not_le.mpr (lt_trans zero_lt_one hx), not_le.mpr hx]
      rw [min_eq_left hs1.le, max_eq_right zero_le_one]
      exact (by simpa using (hasDerivAt_id s).sub_const (1 / 2 : ℝ) :
        HasDerivAt (fun x : ℝ ↦ x - 1 / 2) 1 s).congr_of_eventuallyEq hloc

private lemma convexOn_huberPos : ConvexOn ℝ Set.univ huberPos := by
  refine Monotone.convexOn_univ_of_deriv (fun s ↦ (hasDerivAt_huberPos s).differentiableAt) ?_
  intro a b hab
  rw [(hasDerivAt_huberPos a).deriv, (hasDerivAt_huberPos b).deriv]
  exact max_le_max_left 0 (min_le_min_left 1 hab)

private lemma huberPos_lip (s₁ s₂ : ℝ) : |huberPos s₁ - huberPos s₂| ≤ |s₁ - s₂| := by
  have hbound : ∀ x : ℝ, ‖deriv huberPos x‖ ≤ (1 : ℝ) := fun x ↦ by
    rw [(hasDerivAt_huberPos x).deriv, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  have hlip := Convex.lipschitzOnWith_of_nnNorm_deriv_le (𝕜 := ℝ) (C := 1)
    (fun x _ ↦ (hasDerivAt_huberPos x).differentiableAt)
    (fun x _ ↦ by rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]; exact hbound x)
    convex_univ
  simpa [Real.dist_eq] using hlip.dist_le_mul s₁ (Set.mem_univ s₁) s₂ (Set.mem_univ s₂)

private def witnessConstraint (_ : Fin 1) (v : DecisionVec 2 witnessR) : ℝ :=
  let s := v 0 0 + v 1 0 - 1
  if s ≤ 0 then s else √(huberPos s)

private lemma constraintViolation_witnessConstraint (v : DecisionVec 2 witnessR) :
    constraintViolation witnessConstraint v = huberPos (v 0 0 + v 1 0 - 1) := by
  rw [constraintViolation_def, Fin.sum_univ_one]
  dsimp only [witnessConstraint]
  split_ifs with hs
  · rw [max_eq_left hs, zero_pow two_ne_zero]; simp [huberPos, hs]
  · rw [max_eq_right (Real.sqrt_nonneg _), Real.sq_sqrt (huberPos_nonneg _)]

private lemma witnessConstraint_feasible_iff (v : DecisionVec 2 witnessR) :
    IsVecFeasible witnessConstraint v ↔ v 0 0 + v 1 0 ≤ 1 := by
  rw [isVecFeasible_iff, Fin.forall_fin_one]
  dsimp only [witnessConstraint]
  split_ifs with hs
  · exact ⟨fun _ ↦ by linarith, fun _ ↦ hs⟩
  · push Not at hs
    have hpos : 0 < √(huberPos (v 0 0 + v 1 0 - 1)) :=
      Real.sqrt_pos.mpr (huberPos_pos_of_pos hs)
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma assumption2_penalized_witness {ψ : ℝ} (hψ : 0 < ψ) :
    Assumption2 (penalizedLoss witnessCost witnessConstraint ψ) (3 + √2 * ψ) := by
  rw [assumption2_iff]
  refine ⟨by positivity, fun z v₁ v₂ ↦ ?_⟩
  have hc := ((assumption2_iff witnessCost 3).mp assumption2_witnessCost).2 z v₁ v₂
  have hv12 : |huberPos (v₁ 0 0 + v₁ 1 0 - 1) - huberPos (v₂ 0 0 + v₂ 1 0 - 1)| ≤
      √2 * ‖v₁ - v₂‖ := by
    refine (huberPos_lip _ _).trans ?_
    rw [show (v₁ 0 0 + v₁ 1 0 - 1) - (v₂ 0 0 + v₂ 1 0 - 1) =
      (v₁ 0 0 - v₂ 0 0) + (v₁ 1 0 - v₂ 1 0) by ring]
    have hsq : ((v₁ 0 0 - v₂ 0 0) + (v₁ 1 0 - v₂ 1 0)) ^ 2 ≤ (√2 * ‖v₁ - v₂‖) ^ 2 := by
      have hnsq : ‖v₁ - v₂‖ ^ 2 = (v₁ 0 0 - v₂ 0 0) ^ 2 + (v₁ 1 0 - v₂ 1 0) ^ 2 := by
        rw [decisionVec_norm_sq, Fin.sum_univ_two]; simp
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hnsq]
      nlinarith [sq_nonneg ((v₁ 0 0 - v₂ 0 0) - (v₁ 1 0 - v₂ 1 0))]
    nlinarith [abs_nonneg ((v₁ 0 0 - v₂ 0 0) + (v₁ 1 0 - v₂ 1 0)),
      sq_abs ((v₁ 0 0 - v₂ 0 0) + (v₁ 1 0 - v₂ 1 0)),
      mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg (v₁ - v₂))]
  simp only [penalizedLoss_def, constraintViolation_witnessConstraint]
  have htri : |(witnessCost v₁ z + ψ * huberPos (v₁ 0 0 + v₁ 1 0 - 1)) -
      (witnessCost v₂ z + ψ * huberPos (v₂ 0 0 + v₂ 1 0 - 1))| ≤
      |witnessCost v₁ z - witnessCost v₂ z| +
        ψ * |huberPos (v₁ 0 0 + v₁ 1 0 - 1) - huberPos (v₂ 0 0 + v₂ 1 0 - 1)| := by
    rw [show (witnessCost v₁ z + ψ * huberPos (v₁ 0 0 + v₁ 1 0 - 1)) -
        (witnessCost v₂ z + ψ * huberPos (v₂ 0 0 + v₂ 1 0 - 1)) =
        (witnessCost v₁ z - witnessCost v₂ z) +
          ψ * (huberPos (v₁ 0 0 + v₁ 1 0 - 1) - huberPos (v₂ 0 0 + v₂ 1 0 - 1)) by ring]
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_pos hψ]
  linarith [mul_le_mul_of_nonneg_left hv12 hψ.le]

private def witnessLam (N : ℕ) : ℝ :=
  if N = 0 then 1 else 1 / √(√(N : ℝ))

private lemma witnessLam_pos (N : ℕ) : 0 < witnessLam N := by
  unfold witnessLam; split_ifs with h
  · exact zero_lt_one
  · have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h); positivity

private lemma tendsto_sqrt_atTop : Tendsto (fun x : ℝ ↦ √x) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨max 0 b ^ 2, fun x hx ↦ (le_max_right 0 b).trans ?_⟩
  rw [← Real.sqrt_sq (le_max_left 0 b)]; exact Real.sqrt_le_sqrt hx

private lemma tendsto_witnessLam_zero : Tendsto witnessLam atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ ↦ 1 / √(√(N : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have h0 : N ≠ 0 := by omega
  simp [witnessLam, h0]

private lemma tendsto_witnessLam_mul_sqrt :
    Tendsto (fun N : ℕ ↦ witnessLam (N + 1) * √(N + 1 : ℝ)) atTop atTop := by
  have h1 : Tendsto (fun N : ℕ ↦ √(√(N + 1 : ℝ))) atTop atTop := by
    have hnat : Tendsto (fun N : ℕ ↦ (N + 1 : ℝ)) atTop atTop := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    exact tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp hnat)
  refine h1.congr fun N ↦ ?_
  simp only [witnessLam, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  have hpos : 0 < √(N + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hspos : 0 < √(√(N + 1 : ℝ)) := Real.sqrt_pos.mpr hpos
  field_simp [hspos.ne']
  exact Real.sq_sqrt hpos.le

/-- **Intended-domain non-vacuity (unconstrained 2-stage compact Gaussian RKHS)**:
on compact intervals $X = W_0 = W_1 = [0, 1]$ with universal product Gaussian stage kernels, a
non-degenerate two-point probability mixture $\mu = \frac{1}{2}\delta_{(0,(0,0))} +
\frac{1}{2}\delta_{(1,(1,1))}$, and the smooth convex 3-Lipschitz 2-stage cost
$c(v, z) = \sqrt{1 + (v_0 - x)^2} + \sqrt{1 + (v_0 + v_1 - x - w_0)^2}$, ALL hypotheses and
conclusions of `Assumption1 H 1`, `Assumption2 c 3`, `Assumption3 c`,
`theorem1_convergence_rate_bddBelow`, `corollary1_l1_convergence`, `isCompact_kernelFeatureRange`,
and `coveringNumber_pruningCoverRadius_ne_top` hold simultaneously. -/
theorem intended_domain_nonvacuity_unconstrained :
    let X : Type := Set.Icc (0 : ℝ) 1
    let W : Fin 2 → Type := fun _ ↦ X
    let r : Fin 2 → ℕ := fun _ ↦ 1
    let K : (t : Fin 2) → PrefixData X W t → PrefixData X W t → ℝ :=
      fun t p q ↦
        Real.exp (-1 * ‖(p.1 : ℝ) - (q.1 : ℝ)‖ ^ 2) *
          ∏ s : Fin t.1, Real.exp (-1 * ‖(p.2 s : ℝ) - (q.2 s : ℝ)‖ ^ 2)
    let c : DecisionVec 2 r → FullData X W → ℝ :=
      fun v z ↦ √(1 + (v 0 0 - (z.1 : ℝ)) ^ 2) +
        √(1 + (v 0 0 + v 1 0 - (z.1 : ℝ) - (z.2 0 : ℝ)) ^ 2)
    ∃ (hk : ∀ t : Fin 2, Matrix.PosSemidef (K t))
      (μ : Measure (FullData X W))
      (_ : IsProbabilityMeasure μ)
      (uStar : AugmentedRule X W r)
      (lam : ℕ → ℝ),
      let H : Fin 2 → Type := fun t ↦ (hk t).KolmogorovSpace
      let _ : ∀ t : Fin 2, RKHS ℝ (H t) (PrefixData X W t) ℝ := fun t ↦ (hk t).rkhs
      (∃ z₀ z₁ : FullData X W, z₀ ≠ z₁ ∧ μ {z₀} = 1 / 2 ∧ μ {z₁} = 1 / 2) ∧
      Assumption1 (X := X) (W := W) H 1 ∧
      Assumption2 c 3 ∧
      Assumption3 c ∧
      (∀ v, Measurable (fun z ↦ c v z)) ∧
      Integrable (fun z ↦ c 0 z) μ ∧
      IsMinOn (uncondExpectedCost c μ) Set.univ uStar ∧
      IsCompact (kernelFeatureRange (X := X) (W := W) H) ∧
      Metric.coveringNumber (pruningCoverRadius 1 1 3)
        (kernelFeatureRange (X := X) (W := W) H) ≠ ⊤ ∧
      (∀ (M : ℕ) (u_lam : ProductRKHS H r),
        IsMinOn (regExpectedLoss H c μ (1 / 2)) Set.univ u_lam →
        let η : ℝ := 1 / √(M + 1 : ℝ)
        (∫ S, (regExpectedLoss H c μ (1 / 2)
              (smokEmpiricalMin H c (1 / 2) (fun _ ↦ η) (fun _ ↦ 1 * η ^ 2) (smokZeroInit H) S) -
            regExpectedLoss H c μ (1 / 2) u_lam) ∂(Measure.pi fun _ : Fin (M + 1) ↦ μ)) ≤
          ((expectedLoss H c μ 0 - 2) / 1 ^ 2 + 2 * 1 * 1 * 3 + 8 * 1 ^ 2 * 3 ^ 2 +
            2 * 1 * 1 * 3 + 1 ^ 2 + 2 * rademacherConst 2 r * 1 ^ 2 * 3 ^ 2 / 1) *
            (η / (1 / 2))) ∧
      Tendsto (fun M : ℕ ↦
          let η : ℝ := 1 / √(M + 1 : ℝ)
          ∫ S, |expectedLoss H c μ
              (smokEmpiricalMin H c (lam (M + 1)) (fun _ ↦ η) (fun _ ↦ 1 * η ^ 2)
                (smokZeroInit H) S) - uncondExpectedCost c μ uStar|
            ∂(Measure.pi fun _ : Fin (M + 1) ↦ μ))
        atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  refine ⟨witnessStageK_posSemidef, witnessMeasure, isProbabilityMeasure_witnessMeasure,
    witnessUStar, witnessLam, ?_⟩
  let H : Fin 2 → Type := fun t ↦ (witnessStageK_posSemidef t).KolmogorovSpace
  let _ : ∀ t : Fin 2, RKHS ℝ (H t) (PrefixData unitIcc witnessW t) ℝ :=
    fun t ↦ (witnessStageK_posSemidef t).rkhs
  have hA1 : Assumption1 (X := unitIcc) (W := witnessW) H 1 := assumption1_witness
  have hnondeg : ∃ z₀ z₁ : FullData unitIcc witnessW,
      z₀ ≠ z₁ ∧ witnessMeasure {z₀} = 1 / 2 ∧ witnessMeasure {z₁} = 1 / 2 := by
    have hne : witnessZ0 ≠ witnessZ1 := fun h ↦ by
      have := congrArg (fun z : FullData unitIcc witnessW ↦ (z.1 : ℝ)) h
      simp [witnessZ0, witnessZ1, witnessZero, witnessOne] at this
    refine ⟨witnessZ0, witnessZ1, hne, ?_, ?_⟩
    · simp [witnessMeasure, Measure.dirac_apply' _ (measurableSet_singleton _), hne.symm]
    · simp [witnessMeasure, Measure.dirac_apply' _ (measurableSet_singleton _), hne]
  have hlow : ∀ u : ProductRKHS H witnessR, 2 ≤ expectedLoss H witnessCost witnessMeasure u := by
    intro u
    rw [expectedLoss_def, show (2 : ℝ) = ∫ _z, (2 : ℝ) ∂witnessMeasure by simp [Measure.real_def]]
    exact integral_mono (integrable_const 2) integrable_witnessMeasure fun z ↦
      two_le_witnessCost _ z
  have hthm1 : ∀ (M : ℕ) (u_lam : ProductRKHS H witnessR),
      IsMinOn (regExpectedLoss H witnessCost witnessMeasure (1 / 2)) Set.univ u_lam →
      let η : ℝ := 1 / √(M + 1 : ℝ)
      (∫ S, (regExpectedLoss H witnessCost witnessMeasure (1 / 2)
            (smokEmpiricalMin H witnessCost (1 / 2) (fun _ ↦ η) (fun _ ↦ 1 * η ^ 2)
              (smokZeroInit H) S) -
          regExpectedLoss H witnessCost witnessMeasure (1 / 2) u_lam)
          ∂(Measure.pi fun _ : Fin (M + 1) ↦ witnessMeasure)) ≤
        ((expectedLoss H witnessCost witnessMeasure 0 - 2) / 1 ^ 2 + 2 * 1 * 1 * 3 +
          8 * 1 ^ 2 * 3 ^ 2 + 2 * 1 * 1 * 3 + 1 ^ 2 +
          2 * rademacherConst 2 witnessR * 1 ^ 2 * 3 ^ 2 / 1) * (η / (1 / 2)) := by
    intro M u_lam hmin
    have hsqrt1 : (1 : ℝ) ≤ √(M + 1 : ℝ) :=
      calc (1 : ℝ) = √1 := Real.sqrt_one.symm
        _ ≤ √(M + 1 : ℝ) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) M])
    have hη_le1 : 1 / √(M + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ hsqrt1 (Real.sqrt_nonneg _)
    have hη_lam : (1 / √(M + 1 : ℝ)) * (1 / 2) ≤ 1 := by nlinarith
    exact theorem1_convergence_rate_bddBelow (M := M) H hA1 assumption2_witnessCost
      assumption3_witnessCost measurable_witnessCost integrable_witnessMeasure
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      zero_lt_one zero_le_one hη_le1 hη_lam hlow hmin
  have hcor1 := corollary1_l1_convergence H hA1 assumption2_witnessCost assumption3_witnessCost
    measurable_witnessCost integrable_witnessMeasure zero_lt_one zero_le_one witnessUStar
    isMinOn_witnessUStar witnessLam witnessLam_pos tendsto_witnessLam_zero
    tendsto_witnessLam_mul_sqrt
  exact ⟨hnondeg, hA1, assumption2_witnessCost, assumption3_witnessCost, measurable_witnessCost,
    integrable_witnessMeasure, isMinOn_witnessUStar, isCompact_kernelFeatureRange H hA1,
    coveringNumber_pruningCoverRadius_ne_top H hA1 zero_lt_one zero_lt_one (by norm_num),
    hthm1, hcor1⟩

/-- **Intended-domain non-vacuity (constrained 2-stage compact Gaussian RKHS)**:
on the same 2-stage compact Gaussian RKHS problem with nontrivial Huber-squared-hinge constraint
$g_0(v)$ whose feasible region is $\{v_0 + v_1 \le 1\}$ (satisfied by $\hat{\mathbf{u}} = 0$ with
$c(0, z) \le 4$, and violated by the unconstrained minimizer at $z_1 = (1, (1, 1))$), ALL
hypotheses and conclusions of `lemma7_tendsto_constraintViolation_zero` and
`corollary2a_constraintViolation_eventually_lt` hold simultaneously. -/
theorem intended_domain_nonvacuity_constrained :
    let X : Type := Set.Icc (0 : ℝ) 1
    let W : Fin 2 → Type := fun _ ↦ X
    let r : Fin 2 → ℕ := fun _ ↦ 1
    let K : (t : Fin 2) → PrefixData X W t → PrefixData X W t → ℝ :=
      fun t p q ↦
        Real.exp (-1 * ‖(p.1 : ℝ) - (q.1 : ℝ)‖ ^ 2) *
          ∏ s : Fin t.1, Real.exp (-1 * ‖(p.2 s : ℝ) - (q.2 s : ℝ)‖ ^ 2)
    let c : DecisionVec 2 r → FullData X W → ℝ :=
      fun v z ↦ √(1 + (v 0 0 - (z.1 : ℝ)) ^ 2) +
        √(1 + (v 0 0 + v 1 0 - (z.1 : ℝ) - (z.2 0 : ℝ)) ^ 2)
    ∃ (hk : ∀ t : Fin 2, Matrix.PosSemidef (K t))
      (μ : Measure (FullData X W))
      (_ : IsProbabilityMeasure μ)
      (g : Fin 1 → DecisionVec 2 r → ℝ)
      (lam : ℕ → ℝ)
      (u_lam_psi : ℝ → ProductRKHS (fun t ↦ (hk t).KolmogorovSpace) r),
      let H : Fin 2 → Type := fun t ↦ (hk t).KolmogorovSpace
      let _ : ∀ t : Fin 2, RKHS ℝ (H t) (PrefixData X W t) ℝ := fun t ↦ (hk t).rkhs
      (∀ v, IsVecFeasible g v ↔ v 0 0 + v 1 0 ≤ 1) ∧
      (∀ z, IsVecFeasible g (evalDecision H (0 : ProductRKHS H r) z)) ∧
      (∃ v : DecisionVec 2 r, ¬ IsVecFeasible g v) ∧
      (∀ z, c (evalDecision H (0 : ProductRKHS H r) z) z ≤ 4) ∧
      (∀ ψ > 0, Assumption2 (penalizedLoss c g ψ) (3 + √2 * ψ)) ∧
      (∀ ψ > 0, Assumption3 (penalizedLoss c g ψ)) ∧
      (∀ ψ > 0, IsMinOn (regExpectedLoss H (penalizedLoss c g ψ) μ 1) Set.univ (u_lam_psi ψ)) ∧
      Tendsto (fun ψ : ℝ ↦ ∫ z, constraintViolation g (evalDecision H (u_lam_psi ψ) z) ∂μ)
        atTop (𝓝 0) ∧
      ∀ δ > 0, ∀ᶠ ψ : ℝ in atTop, ∀ᶠ M : ℕ in atTop,
        let η : ℝ := 1 / √(M + 1 : ℝ)
        (∫ S, (∫ z, constraintViolation g (evalDecision H
              (smokEmpiricalMin H (penalizedLoss c g ψ) (lam (M + 1)) (fun _ ↦ η)
                (fun _ ↦ 1 * η ^ 2) (smokZeroInit H) S) z) ∂μ)
            ∂(Measure.pi fun _ : Fin (M + 1) ↦ μ)) < δ := by
  let _ : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  let H : Fin 2 → Type := fun t ↦ (witnessStageK_posSemidef t).KolmogorovSpace
  let _ : ∀ t : Fin 2, RKHS ℝ (H t) (PrefixData unitIcc witnessW t) ℝ :=
    fun t ↦ (witnessStageK_posSemidef t).rkhs
  have hA1 : Assumption1 (X := unitIcc) (W := witnessW) H 1 := assumption1_witness
  have hp3 : ∀ ψ > 0, Assumption3 (penalizedLoss witnessCost witnessConstraint ψ) := by
    intro ψ hψ
    rw [assumption3_iff]
    intro z
    have hcv_conv : ConvexOn ℝ Set.univ (fun v : DecisionVec 2 witnessR ↦
        huberPos (v 0 0 + v 1 0 - 1)) := by
      refine ⟨convex_univ, fun v₁ _ v₂ _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply]
      have hc := convexOn_huberPos.2 (Set.mem_univ (v₁ 0 0 + v₁ 1 0 - 1))
        (Set.mem_univ (v₂ 0 0 + v₂ 1 0 - 1)) ha hb hab
      simp only [smul_eq_mul] at hc
      rw [show a * v₁ 0 0 + b * v₂ 0 0 + (a * v₁ 1 0 + b * v₂ 1 0) - 1 =
        a * (v₁ 0 0 + v₁ 1 0 - 1) + b * (v₂ 0 0 + v₂ 1 0 - 1) by
          linear_combination (1 : ℝ) * hab]
      exact hc
    have hcv_diff : Differentiable ℝ (fun v : DecisionVec 2 witnessR ↦
        huberPos (v 0 0 + v 1 0 - 1)) :=
      Differentiable.comp (fun x ↦ (hasDerivAt_huberPos x).differentiableAt)
        (((differentiable_coord_decisionVec2 0).add
          (differentiable_coord_decisionVec2 1)).sub (differentiable_const 1))
    have hpen_eq : (fun v ↦ penalizedLoss witnessCost witnessConstraint ψ v z) =
        fun v ↦ witnessCost v z + ψ * huberPos (v 0 0 + v 1 0 - 1) :=
      funext fun v ↦ by simp [penalizedLoss_def, constraintViolation_witnessConstraint]
    rw [hpen_eq]
    refine ⟨((assumption3_iff witnessCost).mp assumption3_witnessCost z).1.add
        (hcv_conv.smul hψ.le),
      ((assumption3_iff witnessCost).mp assumption3_witnessCost z).2.add
        ((differentiable_const ψ).mul hcv_diff)⟩
  have hm_p : ∀ ψ > 0, ∀ v,
      Measurable (fun z ↦ penalizedLoss witnessCost witnessConstraint ψ v z) :=
    fun ψ _ v ↦ by
      have heq : (fun z ↦ penalizedLoss witnessCost witnessConstraint ψ v z) =
          fun z ↦ witnessCost v z + ψ * constraintViolation witnessConstraint v :=
        funext fun z ↦ penalizedLoss_def _ _ _ _ _
      rw [heq]; exact (measurable_witnessCost v).add measurable_const
  have hp0 : ∀ ψ > 0, Integrable (fun z ↦ penalizedLoss witnessCost witnessConstraint ψ 0 z)
      witnessMeasure := fun _ _ ↦ integrable_witnessMeasure
  have hex : ∀ ψ : ℝ, 0 < ψ → ∃ u : ProductRKHS H witnessR,
      IsMinOn (regExpectedLoss H (penalizedLoss witnessCost witnessConstraint ψ)
        witnessMeasure 1) Set.univ u := fun ψ hψ ↦
    (existsUnique_isMinOn_regExpectedLoss H hA1 (assumption2_penalized_witness hψ) (hp3 ψ hψ)
      (hm_p ψ hψ) (hp0 ψ hψ) zero_lt_one).exists
  let u_lam_psi : ℝ → ProductRKHS H witnessR := fun ψ ↦
    if hψ : 0 < ψ then (hex ψ hψ).choose else 0
  have hu_min : ∀ ψ > 0,
      IsMinOn (regExpectedLoss H (penalizedLoss witnessCost witnessConstraint ψ)
        witnessMeasure 1) Set.univ (u_lam_psi ψ) := fun ψ hψ ↦ by
    dsimp only [u_lam_psi]
    rw [dite_eq_left hψ]
    exact (hex ψ hψ).choose_spec
  have hfeas0 : ∀ z, IsVecFeasible witnessConstraint
      (evalDecision H (0 : ProductRKHS H witnessR) z) := fun z ↦ by
    rw [witnessConstraint_feasible_iff]; simp
  have hC0 : ∀ z, witnessCost (evalDecision H (0 : ProductRKHS H witnessR) z) z ≤ 4 := fun z ↦ by
    rw [evalDecision_zero]; exact witnessCost_zero_le_four z
  have hinfeas : ∃ v : DecisionVec 2 witnessR, ¬ IsVecFeasible witnessConstraint v := by
    refine ⟨WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℝ), ?_⟩
    rw [witnessConstraint_feasible_iff]; norm_num
  have hlem7 := lemma7_tendsto_constraintViolation_zero H hA1 assumption2_witnessCost
    measurable_witnessCost integrable_witnessMeasure zero_lt_one
    (fun ψ hψ ↦ assumption2_penalized_witness hψ) hm_p hp0 hfeas0 hC0 hu_min
  have hcor2a := corollary2a_constraintViolation_eventually_lt H hA1 assumption2_witnessCost
    measurable_witnessCost integrable_witnessMeasure two_le_witnessCost hfeas0 hC0
    (fun ψ hψ ↦ assumption2_penalized_witness hψ) hp3 hm_p hp0 zero_lt_one zero_le_one
    witnessLam witnessLam_pos tendsto_witnessLam_zero tendsto_witnessLam_mul_sqrt
  exact ⟨witnessStageK_posSemidef, witnessMeasure, isProbabilityMeasure_witnessMeasure,
    witnessConstraint, witnessLam, u_lam_psi,
    witnessConstraint_feasible_iff, hfeas0, hinfeas, hC0,
    fun ψ hψ ↦ assumption2_penalized_witness hψ, hp3, hu_min, hlem7, hcor2a⟩

end TwoStageGaussianWitness

end Papers.arxiv_2303_06515
