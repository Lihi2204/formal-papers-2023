module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Hansen, "Geometric properties for a
   class of deformed trace functions", arXiv:2307.13097, https://arxiv.org/abs/2307.13097, DOI:
   https://doi.org/10.1007/s43034-024-00353-w. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Tsallis
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2307_13097.DeformedLogExp
public import TauCeti.Analysis.Matrix.Entropy

import PaperLib.Analysis.Matrix.WeightedGeometricMean
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Section 2: Quantum Tsallis Entropy, Matrix Deformed Log/Exp, Variational Forms, and Block Lemma

Formalization of the quantum Tsallis entropy relation (Section 1.1, lines 52–66), the matrix
deformed logarithm and exponential and their power-scaling identities, and Section 2 (`Variational
expressions` and `Further preliminaries`, lines 213–321) of Frank Hansen, *Geometric properties for
a class of deformed trace functions* (`arXiv:2307.13097v1`,
`main.tex`), proved under standard Lean axioms over an `RCLike`
field `𝕜`.

## Main declarations

- **Matrix deformed logarithm, exponential, and quantum Tsallis entropy**:
  - `matrixDeformedLog`, `matrixDeformedLog_def`, `matrixDeformedLog_one`,
    `matrixDeformedLog_one_matrix`, `isHermitian_matrixDeformedLog`,
    `matrixDeformedLog_eq_smul_rpow_sub`, `tendsto_matrixDeformedLog_one`.
  - `quantumTsallisEntropy`, `quantumTsallisEntropy_def`, `quantumTsallisEntropy_one`,
    `quantumTsallisEntropy_of_ne_one`, `quantumTsallisEntropy_eq_neg_re_trace_mul_deformedLog`,
    `tendsto_quantumTsallisEntropy_one`, `quantumTsallisEntropy_eq_eigenvalue_tsallisEntropy`.
  - `InMatrixDeformedExpDomain`, `inMatrixDeformedExpDomain_def`,
    `inMatrixDeformedExpDomain_one_iff`, `inMatrixDeformedExpDomain_one`,
    `inMatrixDeformedExpDomain_zero`, `inMatrixDeformedExpDomain_iff_eigenvalues`.
  - `matrixDeformedExp`, `matrixDeformedExp_def`, `matrixDeformedExp_one`,
    `matrixDeformedExp_zero`, `matrixDeformedExp_eq_rpow`, `posDef_matrixDeformedExp`,
    `matrixDeformedExp_matrixDeformedLog`, `matrixDeformedLog_matrixDeformedExp`,
    `inMatrixDeformedExpDomain_matrixDeformedLog`, `tendsto_matrixDeformedExp_one`.
  - `matrixDeformedLog_rpow`, `rpow_matrixDeformedExp`.
- **Variational expressions and Klein's inequality**:
  - `varDeformedObj`, `varDeformedObj_def`, `varDeformedObj_self`, `varDeformedObj_two`,
    `varDeformedObj_le_re_trace`, `re_trace_le_varDeformedObj`, `bddAbove_varDeformedObj`,
    `isGreatest_varDeformedObj`, `re_trace_eq_sSup_varDeformedObj`, `bddBelow_varDeformedObj`,
    `isLeast_varDeformedObj`, `re_trace_eq_sInf_varDeformedObj`,
    `re_trace_eq_sInf_varDeformedObj_of_lt`, `re_trace_sub_le_relativeEntropy`.
- **Block-matrix reduction for $\psi_{L,H}$ and $s < 0$ counterexample**:
  - `psiTraceFun`, `psiTraceFun_def`, `psiTraceFun_zero_left`, `posSemidef_fromBlocks_diagonal`,
    `posDef_fromBlocks_diagonal`, `rpow_fromBlocks`, `rpow_fromBlocks_zero`, `cfc_reindex`,
    `rpow_reindex`, `psiTraceFun_eq_zero_fromBlocks`, `convexOn_psiTraceFun_of_zero_block`,
    `concaveOn_psiTraceFun_of_zero_block`, `forall_convexOn_psiTraceFun_iff_zero`,
    `forall_concaveOn_psiTraceFun_iff_zero`, `psiTraceFun_neg_s_counterexample_fin_two`.

## Source correspondence

- Section 1 (`lines 52–66`), quantum Tsallis entropy $S_p(\rho) = (1 - \mathrm{tr}\,\rho^p)/(p - 1)
  = -\mathrm{tr}(\rho \log_p \rho)$ and convergence $S_p(\rho) \to S(\rho)$ as $p \to 1$:
  `quantumTsallisEntropy`, `quantumTsallisEntropy_of_ne_one`,
  `quantumTsallisEntropy_eq_neg_re_trace_mul_deformedLog`, `tendsto_quantumTsallisEntropy_one`,
  `quantumTsallisEntropy_eq_eigenvalue_tsallisEntropy`.
- Matrix analogue of Section 1.1 (`lines 67–108`), Lemma 1.1:
  `matrixDeformedLog`, `InMatrixDeformedExpDomain`, `matrixDeformedExp`,
  `matrixDeformedLog_rpow`, `rpow_matrixDeformedExp`.
- Section 2 (`lines 218–266`), Proposition 2.1:
  `varDeformedObj`, `varDeformedObj_le_re_trace`, `re_trace_le_varDeformedObj`,
  `isGreatest_varDeformedObj`, `re_trace_eq_sSup_varDeformedObj`, `isLeast_varDeformedObj`,
  `re_trace_eq_sInf_varDeformedObj`, `re_trace_eq_sInf_varDeformedObj_of_lt`.
- Section 2 (`lines 268–272`), relative entropy bound:
  `re_trace_sub_le_relativeEntropy`.
- Section 2.1 (`lines 277–317`), Lemma 2.2:
  `psiTraceFun`, `psiTraceFun_eq_zero_fromBlocks`, `convexOn_psiTraceFun_of_zero_block`,
  `concaveOn_psiTraceFun_of_zero_block`, `forall_convexOn_psiTraceFun_iff_zero`,
  `forall_concaveOn_psiTraceFun_iff_zero`.
- Section 2.1 (`line 319`), $s < 0$ counterexample:
  `psiTraceFun_neg_s_counterexample_fin_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_13097

open Filter InformationTheory Matrix NormedSpace Set Topology
open scoped ComplexOrder MatrixOrder

/-! ### Matrix deformed logarithm, exponential, and quantum Tsallis entropy -/

section DeformedLogExp

section DomainDef

variable {n 𝕜 : Type*} [RCLike 𝕜] [DecidableEq n]

/-- Natural domain of the matrix $p$-deformed exponential $\exp_p$: Hermitian matrices `M`
satisfying `1 + (p - 1) • M > 0` when `p ≠ 1`. -/
def InMatrixDeformedExpDomain (p : ℝ) (M : Matrix n n 𝕜) : Prop :=
  M.IsHermitian ∧ (p = 1 ∨ (1 + (p - 1) • M).PosDef)

/-- Definitional characterization of `InMatrixDeformedExpDomain`. -/
theorem inMatrixDeformedExpDomain_def (p : ℝ) (M : Matrix n n 𝕜) :
    InMatrixDeformedExpDomain p M ↔ M.IsHermitian ∧ (p = 1 ∨ (1 + (p - 1) • M).PosDef) := by
  rfl

@[simp]
theorem inMatrixDeformedExpDomain_one_iff (M : Matrix n n 𝕜) :
    InMatrixDeformedExpDomain 1 M ↔ M.IsHermitian := by
  simp [inMatrixDeformedExpDomain_def]

/-- Every Hermitian matrix belongs to `InMatrixDeformedExpDomain 1`. -/
theorem inMatrixDeformedExpDomain_one {M : Matrix n n 𝕜}
    (hM : M.IsHermitian) : InMatrixDeformedExpDomain 1 M :=
  ⟨hM, Or.inl rfl⟩

/-- The zero matrix lies in `InMatrixDeformedExpDomain p` for every `p : ℝ`. -/
@[simp]
theorem inMatrixDeformedExpDomain_zero (p : ℝ) :
    InMatrixDeformedExpDomain p (0 : Matrix n n 𝕜) :=
  ⟨isHermitian_zero, Or.inr (by simpa using Matrix.PosDef.one)⟩

end DomainDef

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The matrix $p$-deformed logarithm $\log_p X$, defined on Hermitian matrices via the
continuous functional calculus of `deformedLog p`. -/
noncomputable def matrixDeformedLog (p : ℝ) (X : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  cfc (deformedLog p) X

/-- Definitional expansion of `matrixDeformedLog`. -/
theorem matrixDeformedLog_def :
    matrixDeformedLog (n := n) (𝕜 := 𝕜) = fun p X ↦ cfc (deformedLog p) X := by
  rfl

/-- Evaluation of `matrixDeformedLog` on `(p, X)`. -/
theorem matrixDeformedLog_apply (p : ℝ) (X : Matrix n n 𝕜) :
    matrixDeformedLog p X = cfc (deformedLog p) X := by
  rfl

@[simp]
theorem matrixDeformedLog_one (X : Matrix n n 𝕜) :
    matrixDeformedLog 1 X = cfc Real.log X := by
  rw [matrixDeformedLog_apply]
  congr 1
  exact funext deformedLog_one

@[simp]
theorem matrixDeformedLog_one_matrix (p : ℝ) :
    matrixDeformedLog p (1 : Matrix n n 𝕜) = 0 := by
  rw [matrixDeformedLog_apply, cfc_apply_one (R := ℝ), deformedLog_one_right, map_zero]

/-- `matrixDeformedLog p X` is always Hermitian. -/
@[simp]
theorem isHermitian_matrixDeformedLog (p : ℝ) (X : Matrix n n 𝕜) :
    (matrixDeformedLog p X).IsHermitian :=
  isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate (deformedLog p) X)

/-- The quantum Tsallis $p$-entropy $S_p(\rho)$ of a matrix $\rho$: equal to the von Neumann
entropy `Matrix.vonNeumannEntropy ρ` when $p = 1$, and $(1 - \mathrm{Re}\,\mathrm{tr}(\rho^p)) /
(p - 1)$ when $p \ne 1$. -/
noncomputable def quantumTsallisEntropy (p : ℝ) (ρ : Matrix n n 𝕜) : ℝ :=
  if p = 1 then ρ.vonNeumannEntropy else (1 - RCLike.re (ρ ^ p).trace) / (p - 1)

/-- Definitional characterization of `quantumTsallisEntropy`. -/
theorem quantumTsallisEntropy_def :
    quantumTsallisEntropy (n := n) (𝕜 := 𝕜) =
      fun p ρ ↦ if p = 1 then ρ.vonNeumannEntropy else (1 - RCLike.re (ρ ^ p).trace) / (p - 1) := by
  rfl

@[simp]
theorem quantumTsallisEntropy_one (ρ : Matrix n n 𝕜) :
    quantumTsallisEntropy 1 ρ = ρ.vonNeumannEntropy := by
  simp [quantumTsallisEntropy]

/-- Formula for `quantumTsallisEntropy p ρ` when `p ≠ 1`. -/
theorem quantumTsallisEntropy_of_ne_one {p : ℝ} (hp : p ≠ 1) (ρ : Matrix n n 𝕜) :
    quantumTsallisEntropy p ρ = (1 - RCLike.re (ρ ^ p).trace) / (p - 1) := by
  simp [quantumTsallisEntropy, hp]

/-- Agreement with eigenvalue Tsallis entropy (`InformationTheory.tsallisEntropy`) on Hermitian
positive semidefinite matrices. -/
theorem quantumTsallisEntropy_eq_eigenvalue_tsallisEntropy (p : ℝ) {ρ : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) :
    quantumTsallisEntropy p ρ = tsallisEntropy p hρ.isHermitian.eigenvalues := by
  by_cases hp : p = 1
  · subst hp
    rw [quantumTsallisEntropy_one, tsallisEntropy_one,
      hρ.isHermitian.vonNeumannEntropy_eq_sum_negMulLog, finiteShannonEntropy_eq_sum_negMulLog]
  · rw [quantumTsallisEntropy_of_ne_one hp, tsallisEntropy_of_ne_one hp,
      CFC.rpow_eq_cfc_real hρ.nonneg, hρ.isHermitian.trace_cfc, map_sum]
    simp only [RCLike.ofReal_re]

/-- Deformed-logarithm representation $S_p(\rho) = -\mathrm{Re}\,\mathrm{tr}(\rho \log_p \rho)$ for
positive definite density matrices ($\rho > 0$ with $\mathrm{Re}\,\mathrm{tr}(\rho) = 1$). -/
theorem quantumTsallisEntropy_eq_neg_re_trace_mul_deformedLog (p : ℝ) {ρ : Matrix n n 𝕜}
    (hρ : ρ.PosDef) (htr : RCLike.re ρ.trace = 1) :
    quantumTsallisEntropy p ρ = -RCLike.re (ρ * matrixDeformedLog p ρ).trace := by
  by_cases hp : p = 1
  · subst hp
    rw [quantumTsallisEntropy_one, matrixDeformedLog_one,
      hρ.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log]
  · have hcont : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ ρ) := fun f ↦
      ρ.finite_real_spectrum.continuousOn f
    have hlog : matrixDeformedLog p ρ = (p - 1)⁻¹ • (ρ ^ (p - 1) - 1) := by
      rw [matrixDeformedLog_apply, CFC.rpow_eq_cfc_real hρ.posSemidef.nonneg,
        ← cfc_const_one ℝ ρ hρ.isHermitian.isSelfAdjoint,
        ← cfc_sub (fun x : ℝ ↦ x ^ (p - 1)) (fun _ : ℝ ↦ (1 : ℝ)) ρ (hcont _) (hcont _),
        ← cfc_const_mul (p - 1)⁻¹ _ ρ (hcont _)]
      exact cfc_congr fun x _ ↦ by rw [deformedLog_of_ne hp, div_eq_inv_mul]
    have hmul : ρ * ρ ^ (p - 1) = ρ ^ p := by
      calc
        ρ * ρ ^ (p - 1) = ρ ^ (1 : ℝ) * ρ ^ (p - 1) := by
          rw [CFC.rpow_one ρ hρ.posSemidef.nonneg]
        _ = ρ ^ p := by rw [← CFC.rpow_add hρ.isUnit, add_sub_cancel]
    rw [quantumTsallisEntropy_of_ne_one hp, hlog, Matrix.mul_smul, Matrix.mul_sub, hmul,
      Matrix.mul_one, trace_smul, RCLike.smul_re, trace_sub, map_sub, htr]
    ring

/-- Convergence $S_p(\rho) \to S(\rho)$ as $p \to 1$ for any positive semidefinite density matrix
($\rho \ge 0$ with $\mathrm{Re}\,\mathrm{tr}(\rho) = 1$). -/
theorem tendsto_quantumTsallisEntropy_one {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef)
    (htr : RCLike.re ρ.trace = 1) :
    Tendsto (fun p ↦ quantumTsallisEntropy p ρ) (𝓝 1) (𝓝 ρ.vonNeumannEntropy) := by
  have hprob : ProbabilityTheory.IsProbDist hρ.isHermitian.eigenvalues := by
    refine ⟨fun i ↦ hρ.eigenvalues_nonneg i, ?_⟩
    have hsum := congrArg RCLike.re hρ.isHermitian.trace_eq_sum_eigenvalues
    rw [htr, map_sum] at hsum
    simpa only [RCLike.ofReal_re] using hsum.symm
  have heq : (fun p ↦ quantumTsallisEntropy p ρ) =
      fun p ↦ tsallisEntropy p hρ.isHermitian.eigenvalues :=
    funext fun p ↦ quantumTsallisEntropy_eq_eigenvalue_tsallisEntropy p hρ
  rw [heq, hρ.isHermitian.vonNeumannEntropy_eq_sum_negMulLog,
    ← finiteShannonEntropy_eq_sum_negMulLog]
  exact tendsto_tsallisEntropy_one hprob

/-- The matrix $p$-deformed exponential $\exp_p M$, defined via the continuous functional calculus
of `deformedExp p`. -/
noncomputable def matrixDeformedExp (p : ℝ) (M : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  cfc (deformedExp p) M

/-- Definitional expansion of `matrixDeformedExp`. -/
theorem matrixDeformedExp_def :
    matrixDeformedExp (n := n) (𝕜 := 𝕜) = fun p M ↦ cfc (deformedExp p) M := by
  rfl

/-- Evaluation of `matrixDeformedExp` on `(p, M)`. -/
theorem matrixDeformedExp_apply (p : ℝ) (M : Matrix n n 𝕜) :
    matrixDeformedExp p M = cfc (deformedExp p) M := by
  rfl

@[simp]
theorem matrixDeformedExp_zero (p : ℝ) :
    matrixDeformedExp p (0 : Matrix n n 𝕜) = 1 := by
  rw [matrixDeformedExp_apply, cfc_apply_zero (R := ℝ), deformedExp_zero, map_one]

/-- For positive definite `X` and `p ≠ 1`,
`matrixDeformedLog p X = (p - 1)⁻¹ • (X ^ (p - 1) - 1)`. -/
theorem matrixDeformedLog_eq_smul_rpow_sub {p : ℝ} {X : Matrix n n 𝕜} (hX : X.PosDef)
    (hp : p ≠ 1) :
    matrixDeformedLog p X = (p - 1)⁻¹ • (X ^ (p - 1) - 1) := by
  have hcont : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ X) := fun f ↦
    X.finite_real_spectrum.continuousOn f
  rw [matrixDeformedLog_apply, CFC.rpow_eq_cfc_real hX.posSemidef.nonneg,
    ← cfc_const_one ℝ X hX.isHermitian.isSelfAdjoint,
    ← cfc_sub (fun x : ℝ ↦ x ^ (p - 1)) (fun _ : ℝ ↦ (1 : ℝ)) X (hcont _) (hcont _),
    ← cfc_const_mul (p - 1)⁻¹ _ X (hcont _)]
  refine cfc_congr fun x _ ↦ ?_
  rw [deformedLog_of_ne hp, div_eq_inv_mul]

/-- For positive definite `X`, `matrixDeformedLog p X` converges to `cfc Real.log X` as `p → 1`. -/
theorem tendsto_matrixDeformedLog_one {X : Matrix n n 𝕜} (hX : X.PosDef) :
    Tendsto (fun p ↦ matrixDeformedLog p X) (𝓝 1) (𝓝 (cfc Real.log X)) := by
  simp_rw [matrixDeformedLog_apply]
  refine TauCeti.tendsto_cfc_fun_of_finite_spectrum Matrix.finite_real_spectrum fun t ht ↦ ?_
  exact tendsto_deformedLog_one (hX.isStrictlyPositive.spectrum_pos ht)

/-- A Hermitian matrix `M` lies in `InMatrixDeformedExpDomain p` iff each eigenvalue of `M` lies
in `InDeformedExpDomain p`. -/
theorem inMatrixDeformedExpDomain_iff_eigenvalues (p : ℝ) {M : Matrix n n 𝕜} (hM : M.IsHermitian) :
    InMatrixDeformedExpDomain p M ↔ ∀ i, InDeformedExpDomain p (hM.eigenvalues i) := by
  rw [inMatrixDeformedExpDomain_def]
  by_cases hp : p = 1
  · subst hp
    simp [hM]
  · have hEq : (1 : Matrix n n 𝕜) + (p - 1) • M = 1 - (-(p - 1)) • M := by
      rw [neg_smul, sub_neg_eq_add]
    rw [or_iff_right hp, hEq, hM.posDef_one_sub_smul_iff (-(p - 1))]
    simp only [hM, true_and, inDeformedExpDomain_def, or_iff_right hp]
    refine forall_congr' fun i ↦ ?_
    constructor <;> intro hi <;> linarith

/-- At `p = 1`, `matrixDeformedExp 1 M` equals `NormedSpace.exp M` for every Hermitian `M`. -/
@[simp]
theorem matrixDeformedExp_one {M : Matrix n n 𝕜} (hM : M.IsHermitian) :
    matrixDeformedExp 1 M = NormedSpace.exp M := by
  rw [matrixDeformedExp_apply, show deformedExp 1 = Real.exp from funext deformedExp_one]
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  exact CFC.real_exp_eq_normedSpace_exp hM.isSelfAdjoint

/-- When `p ≠ 1` and `1 + (p - 1) • M` is positive definite,
`matrixDeformedExp p M = (1 + (p - 1) • M) ^ (1 / (p - 1))`. -/
theorem matrixDeformedExp_eq_rpow {p : ℝ} {M : Matrix n n 𝕜} (hp : p ≠ 1)
    (hM : (1 + (p - 1) • M).PosDef) :
    matrixDeformedExp p M = (1 + (p - 1) • M) ^ (1 / (p - 1)) := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp
  have hsmul : ((p - 1) • M).IsHermitian := by
    simpa using hM.isHermitian.sub isHermitian_one
  have hMh : M.IsHermitian := by
    simpa [smul_smul, inv_mul_cancel₀ hp1] using
      hsmul.smul (IsSelfAdjoint.all (p - 1)⁻¹)
  have hlin : cfc (fun x : ℝ ↦ 1 + (p - 1) * x) M = 1 + (p - 1) • M := by
    rw [cfc_add M (fun _ : ℝ ↦ (1 : ℝ)) (fun x : ℝ ↦ (p - 1) * x)
        (M.finite_real_spectrum.continuousOn _) (M.finite_real_spectrum.continuousOn _),
      cfc_const_one ℝ M hMh.isSelfAdjoint, cfc_const_mul_id (p - 1) M hMh.isSelfAdjoint]
  rw [CFC.rpow_eq_cfc_real hM.posSemidef.nonneg, ← hlin,
    ← cfc_comp' (fun y : ℝ ↦ y ^ (1 / (p - 1))) (fun x : ℝ ↦ 1 + (p - 1) * x) M
      ((M.finite_real_spectrum.image _).continuousOn _)
      (M.finite_real_spectrum.continuousOn _) hMh.isSelfAdjoint,
    matrixDeformedExp_apply]
  refine cfc_congr fun x _ ↦ ?_
  rw [deformedExp_of_ne hp]
  congr 1
  ring

/-- On `InMatrixDeformedExpDomain p`, `matrixDeformedExp p` takes values in the positive
definite matrices. -/
theorem posDef_matrixDeformedExp {p : ℝ} {M : Matrix n n 𝕜} (hM : InMatrixDeformedExpDomain p M) :
    (matrixDeformedExp p M).PosDef := by
  by_cases hp : p = 1
  · subst hp
    rw [matrixDeformedExp_one hM.1]
    exact hM.1.posDef_exp
  · have hPos : (1 + (p - 1) • M).PosDef := hM.2.resolve_left hp
    rw [matrixDeformedExp_eq_rpow hp hPos]
    exact hPos.rpow_posDef (1 / (p - 1))

/-- `matrixDeformedExp p` is a left inverse to `matrixDeformedLog p` on positive definite
matrices. -/
theorem matrixDeformedExp_matrixDeformedLog (p : ℝ) {X : Matrix n n 𝕜} (hX : X.PosDef) :
    matrixDeformedExp p (matrixDeformedLog p X) = X := by
  rw [matrixDeformedExp_apply, matrixDeformedLog_apply,
    ← cfc_comp' (deformedExp p) (deformedLog p) X
      ((X.finite_real_spectrum.image _).continuousOn _)
      (X.finite_real_spectrum.continuousOn _) hX.isHermitian.isSelfAdjoint]
  calc
    cfc (fun x ↦ deformedExp p (deformedLog p x)) X = cfc id X :=
      cfc_congr fun x hx ↦
        deformedExp_deformedLog (hX.isStrictlyPositive.spectrum_pos hx)
    _ = X := cfc_id' ℝ X hX.isHermitian.isSelfAdjoint

/-- `matrixDeformedLog p` is a left inverse to `matrixDeformedExp p` on
`InMatrixDeformedExpDomain p`. -/
theorem matrixDeformedLog_matrixDeformedExp {p : ℝ} {M : Matrix n n 𝕜}
    (hM : InMatrixDeformedExpDomain p M) :
    matrixDeformedLog p (matrixDeformedExp p M) = M := by
  have hMh : M.IsHermitian := hM.1
  have hdom : ∀ x ∈ spectrum ℝ M, InDeformedExpDomain p x := by
    intro x hx
    rw [hMh.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (inMatrixDeformedExpDomain_iff_eigenvalues p hMh).mp hM i
  rw [matrixDeformedLog_apply, matrixDeformedExp_apply,
    ← cfc_comp' (deformedLog p) (deformedExp p) M
      ((M.finite_real_spectrum.image _).continuousOn _)
      (M.finite_real_spectrum.continuousOn _) hMh.isSelfAdjoint]
  calc
    cfc (fun x ↦ deformedLog p (deformedExp p x)) M = cfc id M :=
      cfc_congr fun x hx ↦ deformedLog_deformedExp (hdom x hx)
    _ = M := cfc_id' ℝ M hMh.isSelfAdjoint

/-- For every positive definite `X`, `matrixDeformedLog p X` belongs to
`InMatrixDeformedExpDomain p`. -/
theorem inMatrixDeformedExpDomain_matrixDeformedLog (p : ℝ) {X : Matrix n n 𝕜} (hX : X.PosDef) :
    InMatrixDeformedExpDomain p (matrixDeformedLog p X) := by
  by_cases hp : p = 1
  · subst hp
    exact inMatrixDeformedExpDomain_one (isHermitian_matrixDeformedLog 1 X)
  · refine ⟨isHermitian_matrixDeformedLog p X, Or.inr ?_⟩
    rw [matrixDeformedLog_eq_smul_rpow_sub hX hp, smul_smul,
      mul_inv_cancel₀ (sub_ne_zero.mpr hp), one_smul, add_sub_cancel]
    exact hX.rpow_posDef (p - 1)

/-- For Hermitian `M`, `matrixDeformedExp p M` converges to `NormedSpace.exp M` as `p → 1`. -/
theorem tendsto_matrixDeformedExp_one {M : Matrix n n 𝕜} (hM : M.IsHermitian) :
    Tendsto (fun p ↦ matrixDeformedExp p M) (𝓝 1) (𝓝 (NormedSpace.exp M)) := by
  rw [← matrixDeformedExp_one hM]
  simp_rw [matrixDeformedExp_apply]
  refine TauCeti.tendsto_cfc_fun_of_finite_spectrum Matrix.finite_real_spectrum fun t _ ↦ ?_
  simpa only [deformedExp_one] using tendsto_deformedExp_one t

/-- Matrix power-scaling identity for the deformed logarithm: for positive definite `X` and all
real `p, q`, $\log_p(X^q) = q \log_{1 + q(p - 1)} X$. -/
theorem matrixDeformedLog_rpow (p q : ℝ) {X : Matrix n n 𝕜} (hX : X.PosDef) :
    matrixDeformedLog p (X ^ q) = q • matrixDeformedLog (1 + q * (p - 1)) X := by
  rw [matrixDeformedLog_apply, matrixDeformedLog_apply, CFC.rpow_eq_cfc_real hX.posSemidef.nonneg,
    ← cfc_comp' (deformedLog p) (fun x : ℝ ↦ x ^ q) X
      ((X.finite_real_spectrum.image _).continuousOn _)
      (X.finite_real_spectrum.continuousOn _) hX.isHermitian.isSelfAdjoint,
    ← cfc_const_mul q (deformedLog (1 + q * (p - 1))) X
      (X.finite_real_spectrum.continuousOn _)]
  exact cfc_congr fun x hx ↦ deformedLog_rpow (hX.isStrictlyPositive.spectrum_pos hx)

/-- Repaired matrix power-scaling identity for the deformed exponential: for `q ≠ 0` and
`M ∈ InMatrixDeformedExpDomain p`, `q • M ∈ InMatrixDeformedExpDomain (1 + (p - 1) / q)` and
$(\exp_p M)^q = \exp_{1 + (p - 1) / q}(qM)$. -/
theorem rpow_matrixDeformedExp {p q : ℝ} {M : Matrix n n 𝕜} (hq : q ≠ 0)
    (hM : InMatrixDeformedExpDomain p M) :
    InMatrixDeformedExpDomain (1 + (p - 1) / q) (q • M) ∧
      (matrixDeformedExp p M) ^ q = matrixDeformedExp (1 + (p - 1) / q) (q • M) := by
  have hMh : M.IsHermitian := hM.1
  have hqMh : (q • M).IsHermitian := hMh.smul (IsSelfAdjoint.all q)
  have hdom_spec : ∀ x ∈ spectrum ℝ M, InDeformedExpDomain p x := by
    intro x hx
    rw [hMh.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (inMatrixDeformedExpDomain_iff_eigenvalues p hMh).mp hM i
  have hDom : InMatrixDeformedExpDomain (1 + (p - 1) / q) (q • M) := by
    by_cases hp : p = 1
    · subst hp
      simpa using inMatrixDeformedExpDomain_one hqMh
    · refine ⟨hqMh, Or.inr ?_⟩
      have heq : (1 : Matrix n n 𝕜) + (1 + (p - 1) / q - 1) • (q • M) =
          1 + (p - 1) • M := by
        rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hq]
      rw [heq]
      exact hM.2.resolve_left hp
  refine ⟨hDom, ?_⟩
  have hExpPos : (matrixDeformedExp p M).PosDef := posDef_matrixDeformedExp hM
  rw [CFC.rpow_eq_cfc_real hExpPos.posSemidef.nonneg, matrixDeformedExp_apply,
    matrixDeformedExp_apply,
    ← cfc_comp' (fun y : ℝ ↦ y ^ q) (deformedExp p) M
      ((M.finite_real_spectrum.image _).continuousOn _)
      (M.finite_real_spectrum.continuousOn _) hMh.isSelfAdjoint,
    ← cfc_comp_const_mul q (deformedExp (1 + (p - 1) / q)) M
      ((M.finite_real_spectrum.image _).continuousOn _) hMh.isSelfAdjoint]
  exact cfc_congr fun x hx ↦ (rpow_deformedExp hq (hdom_spec x hx)).2

end DeformedLogExp

/-! ### Variational expressions for the trace in terms of the deformed logarithm -/

section Variational

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The variational trace objective
$X \mapsto \mathrm{Re}\,\mathrm{tr}(X) - \mathrm{Re}\,\mathrm{tr}(X^{2-q}(\log_q X - \log_q Y))$. -/
noncomputable def varDeformedObj (q : ℝ) (X Y : Matrix n n 𝕜) : ℝ :=
  RCLike.re X.trace -
    RCLike.re (X ^ (2 - q) * (matrixDeformedLog q X - matrixDeformedLog q Y)).trace

/-- Definitional expansion of `varDeformedObj`. -/
theorem varDeformedObj_def :
    varDeformedObj (n := n) (𝕜 := 𝕜) = fun q X Y ↦
      RCLike.re X.trace -
        RCLike.re (X ^ (2 - q) * (matrixDeformedLog q X - matrixDeformedLog q Y)).trace := by
  rfl

/-- Evaluation of `varDeformedObj` on `(q, X, Y)`. -/
theorem varDeformedObj_apply (q : ℝ) (X Y : Matrix n n 𝕜) :
    varDeformedObj q X Y =
      RCLike.re X.trace -
        RCLike.re (X ^ (2 - q) * (matrixDeformedLog q X - matrixDeformedLog q Y)).trace := by
  rfl

@[simp]
theorem varDeformedObj_self (q : ℝ) (X : Matrix n n 𝕜) :
    varDeformedObj q X X = RCLike.re X.trace := by
  simp [varDeformedObj_apply]

/-- At `q = 2`, `varDeformedObj 2 X Y = RCLike.re Y.trace` for positive definite `X` and `Y`. -/
theorem varDeformedObj_two {X Y : Matrix n n 𝕜} (hX : X.PosDef) (hY : Y.PosDef) :
    varDeformedObj 2 X Y = RCLike.re Y.trace := by
  have h21 : (2 : ℝ) ≠ 1 := by norm_num
  have hXlog : matrixDeformedLog 2 X = X - 1 := by
    rw [matrixDeformedLog_eq_smul_rpow_sub hX h21, show (2 : ℝ) - 1 = 1 by norm_num,
      inv_one, one_smul, CFC.rpow_one X hX.posSemidef.nonneg]
  have hYlog : matrixDeformedLog 2 Y = Y - 1 := by
    rw [matrixDeformedLog_eq_smul_rpow_sub hY h21, show (2 : ℝ) - 1 = 1 by norm_num,
      inv_one, one_smul, CFC.rpow_one Y hY.posSemidef.nonneg]
  rw [varDeformedObj_apply, sub_self, CFC.rpow_zero X hX.posSemidef.nonneg, Matrix.one_mul,
    hXlog, hYlog, sub_sub_sub_cancel_right, trace_sub, map_sub]
  ring

private lemma varDeformedObj_of_ne_one {X Y : Matrix n n 𝕜}
    (hX : X.PosDef) (hY : Y.PosDef) {q : ℝ} (hq : q ≠ 1) :
    varDeformedObj q X Y = RCLike.re X.trace -
      (RCLike.re X.trace - RCLike.re (X ^ (2 - q) * Y ^ (1 - (2 - q))).trace) / (q - 1) := by
  have hlog : matrixDeformedLog q X - matrixDeformedLog q Y =
      (q - 1)⁻¹ • (X ^ (q - 1) - Y ^ (q - 1)) := by
    rw [matrixDeformedLog_eq_smul_rpow_sub hX hq, matrixDeformedLog_eq_smul_rpow_sub hY hq,
      ← smul_sub, sub_sub_sub_cancel_right]
  have hprod : X ^ (2 - q) * (matrixDeformedLog q X - matrixDeformedLog q Y) =
      (q - 1)⁻¹ • (X - X ^ (2 - q) * Y ^ (1 - (2 - q))) := by
    rw [hlog, Matrix.mul_smul, Matrix.mul_sub, ← CFC.rpow_add hX.isUnit,
      show (2 - q) + (q - 1) = (1 : ℝ) by ring, CFC.rpow_one X hX.posSemidef.nonneg,
      show (q - 1 : ℝ) = 1 - (2 - q) by ring]
  rw [varDeformedObj_apply, hprod, trace_smul, RCLike.smul_re, trace_sub, map_sub,
    ← div_eq_inv_mul]

/-- For positive definite `X` and `Y` and `q ≤ 2`,
`varDeformedObj q X Y ≤ RCLike.re Y.trace`. -/
theorem varDeformedObj_le_re_trace {X Y : Matrix n n 𝕜} (hX : X.PosDef) (hY : Y.PosDef)
    {q : ℝ} (hq : q ≤ 2) :
    varDeformedObj q X Y ≤ RCLike.re Y.trace := by
  rcases lt_trichotomy q 1 with hq1 | rfl | hq1
  · have hqp : q - 1 < 0 := sub_neg.mpr hq1
    have hy := le_re_trace_rpow_mul_rpow hX hY (p := 2 - q) (Or.inr (by linarith))
    rw [varDeformedObj_of_ne_one hX hY hq1.ne]
    have hdiv : RCLike.re X.trace - RCLike.re Y.trace ≤
        (RCLike.re X.trace - RCLike.re (X ^ (2 - q) * Y ^ (1 - (2 - q))).trace) / (q - 1) :=
      (le_div_iff_of_neg hqp).mpr (by linarith)
    linarith
  · rw [varDeformedObj_apply, show (2 : ℝ) - 1 = 1 by norm_num,
      CFC.rpow_one X hX.posSemidef.nonneg, matrixDeformedLog_one, matrixDeformedLog_one]
    have hklein := hX.posSemidef.re_trace_sub_trace_le_relativeEntropy hY.posSemidef
    rw [relativeEntropy_of_posDef hY, EReal.coe_le_coe_iff, map_sub] at hklein
    linarith
  · have hqp : 0 < q - 1 := sub_pos.mpr hq1
    have hy := re_trace_rpow_mul_rpow_le hX hY (p := 2 - q) (by linarith) (by linarith)
    rw [varDeformedObj_of_ne_one hX hY hq1.ne']
    have hdiv : RCLike.re X.trace - RCLike.re Y.trace ≤
        (RCLike.re X.trace - RCLike.re (X ^ (2 - q) * Y ^ (1 - (2 - q))).trace) / (q - 1) :=
      (le_div_iff₀ hqp).mpr (by linarith)
    linarith

/-- For positive definite `X` and `Y` and `2 ≤ q`,
`RCLike.re Y.trace ≤ varDeformedObj q X Y`. -/
theorem re_trace_le_varDeformedObj {X Y : Matrix n n 𝕜} (hX : X.PosDef) (hY : Y.PosDef)
    {q : ℝ} (hq : 2 ≤ q) :
    RCLike.re Y.trace ≤ varDeformedObj q X Y := by
  have hq1 : q ≠ 1 := by linarith
  have hqp : 0 < q - 1 := by linarith
  have hy := le_re_trace_rpow_mul_rpow hX hY (p := 2 - q) (Or.inl (by linarith))
  rw [varDeformedObj_of_ne_one hX hY hq1]
  have hdiv : (RCLike.re X.trace - RCLike.re (X ^ (2 - q) * Y ^ (1 - (2 - q))).trace) /
      (q - 1) ≤ RCLike.re X.trace - RCLike.re Y.trace :=
    (div_le_iff₀ hqp).mpr (by linarith)
  linarith

/-- For positive definite `Y` and `q ≤ 2`, the variational objective is bounded above on
`{X | X.PosDef}`. -/
theorem bddAbove_varDeformedObj {Y : Matrix n n 𝕜} (hY : Y.PosDef) {q : ℝ} (hq : q ≤ 2) :
    BddAbove ((fun X ↦ varDeformedObj q X Y) '' {X | X.PosDef}) :=
  ⟨RCLike.re Y.trace, by
    rintro _ ⟨X, hX, rfl⟩
    exact varDeformedObj_le_re_trace hX hY hq⟩

/-- For positive definite `Y` and `q ≤ 2`, `RCLike.re Y.trace` is the greatest value of
`varDeformedObj q · Y` on `{X | X.PosDef}`. -/
theorem isGreatest_varDeformedObj {Y : Matrix n n 𝕜} (hY : Y.PosDef) {q : ℝ} (hq : q ≤ 2) :
    IsGreatest ((fun X ↦ varDeformedObj q X Y) '' {X | X.PosDef}) (RCLike.re Y.trace) :=
  ⟨⟨Y, hY, varDeformedObj_self q Y⟩, by
    rintro _ ⟨X, hX, rfl⟩
    exact varDeformedObj_le_re_trace hX hY hq⟩

/-- Variational representation (`q ≤ 2`): for positive definite `Y`,
`RCLike.re Y.trace = sSup ((fun X ↦ varDeformedObj q X Y) '' {X | X.PosDef})`. -/
theorem re_trace_eq_sSup_varDeformedObj {Y : Matrix n n 𝕜} (hY : Y.PosDef)
    {q : ℝ} (hq : q ≤ 2) :
    RCLike.re Y.trace = sSup ((fun X ↦ varDeformedObj q X Y) '' {X | X.PosDef}) :=
  (isGreatest_varDeformedObj hY hq).csSup_eq.symm

/-- For positive definite `Y` and `2 ≤ q`, the variational objective is bounded below on
`{X | X.PosDef}`. -/
theorem bddBelow_varDeformedObj {Y : Matrix n n 𝕜} (hY : Y.PosDef) {q : ℝ} (hq : 2 ≤ q) :
    BddBelow ((fun X ↦ varDeformedObj q X Y) '' {X | X.PosDef}) :=
  ⟨RCLike.re Y.trace, by
    rintro _ ⟨X, hX, rfl⟩
    exact re_trace_le_varDeformedObj hX hY hq⟩

/-- For positive definite `Y` and `2 ≤ q`, `RCLike.re Y.trace` is the least value of
`varDeformedObj q · Y` on `{X | X.PosDef}`. -/
theorem isLeast_varDeformedObj {Y : Matrix n n 𝕜} (hY : Y.PosDef) {q : ℝ} (hq : 2 ≤ q) :
    IsLeast ((fun X ↦ varDeformedObj q X Y) '' {X | X.PosDef}) (RCLike.re Y.trace) :=
  ⟨⟨Y, hY, varDeformedObj_self q Y⟩, by
    rintro _ ⟨X, hX, rfl⟩
    exact re_trace_le_varDeformedObj hX hY hq⟩

/-- Variational representation (`2 ≤ q`): for positive definite `Y`,
`RCLike.re Y.trace = sInf ((fun X ↦ varDeformedObj q X Y) '' {X | X.PosDef})`. -/
theorem re_trace_eq_sInf_varDeformedObj {Y : Matrix n n 𝕜} (hY : Y.PosDef)
    {q : ℝ} (hq : 2 ≤ q) :
    RCLike.re Y.trace = sInf ((fun X ↦ varDeformedObj q X Y) '' {X | X.PosDef}) :=
  (isLeast_varDeformedObj hY hq).csInf_eq.symm

/-- Variational representation (`2 < q`): for positive definite `Y`,
`RCLike.re Y.trace = sInf ((fun X ↦ varDeformedObj q X Y) '' {X | X.PosDef})`. -/
theorem re_trace_eq_sInf_varDeformedObj_of_lt {Y : Matrix n n 𝕜} (hY : Y.PosDef)
    {q : ℝ} (hq : 2 < q) :
    RCLike.re Y.trace = sInf ((fun X ↦ varDeformedObj q X Y) '' {X | X.PosDef}) :=
  re_trace_eq_sInf_varDeformedObj hY hq.le

/-- Klein's trace difference bound for positive definite `X` and `Y`:
$\mathrm{Re}\,\mathrm{tr}(X - Y) \le S(X \mid Y)$. -/
theorem re_trace_sub_le_relativeEntropy {X Y : Matrix n n 𝕜}
    (hX : X.PosDef) (hY : Y.PosDef) :
    ((RCLike.re (X - Y).trace : ℝ) : EReal) ≤ Matrix.relativeEntropy X Y := by
  simpa only [trace_sub] using hX.posSemidef.re_trace_sub_trace_le_relativeEntropy hY.posSemidef

end Variational

/-! ### Block-matrix reduction for $\psi_{L,H}$ -/

section PsiFunction

section General

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The deformed trace functional $\psi_{L,H}(A) = \mathrm{Re}\,\mathrm{tr}((L + H^* A^p H)^s)$. -/
noncomputable def psiTraceFun (L H : Matrix n n 𝕜) (p s : ℝ) (A : Matrix n n 𝕜) : ℝ :=
  RCLike.re ((L + Hᴴ * A ^ p * H) ^ s).trace

/-- Definitional expansion of `psiTraceFun`. -/
theorem psiTraceFun_def :
    psiTraceFun (n := n) (𝕜 := 𝕜) =
      fun L H p s A ↦ RCLike.re ((L + Hᴴ * A ^ p * H) ^ s).trace := by
  rfl

/-- Evaluation of `psiTraceFun` on `(L, H, p, s, A)`. -/
theorem psiTraceFun_apply (L H : Matrix n n 𝕜) (p s : ℝ) (A : Matrix n n 𝕜) :
    psiTraceFun L H p s A = RCLike.re ((L + Hᴴ * A ^ p * H) ^ s).trace := by
  rfl

@[simp]
theorem psiTraceFun_zero_left (H : Matrix n n 𝕜) (p s : ℝ) (A : Matrix n n 𝕜) :
    psiTraceFun 0 H p s A = RCLike.re ((Hᴴ * A ^ p * H) ^ s).trace := by
  simp [psiTraceFun_apply]

end General

section BlockMatrices

section FiniteBlocks

variable {m l 𝕜 : Type*} [RCLike 𝕜] [Finite m] [Finite l]

/-- A block-diagonal matrix with positive semidefinite diagonal blocks is positive
semidefinite. -/
theorem posSemidef_fromBlocks_diagonal {P : Matrix m m 𝕜} {Q : Matrix l l 𝕜}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    (fromBlocks P 0 0 Q).PosSemidef := by
  classical
  let : Fintype m := Fintype.ofFinite m
  let : Fintype l := Fintype.ofFinite l
  have hherm : (fromBlocks P 0 0 Q).IsHermitian := by
    simp only [IsHermitian, fromBlocks_conjTranspose, conjTranspose_zero, hP.isHermitian.eq,
      hQ.isHermitian.eq]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
  have hstar : star (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr)) =
      Sum.elim (star (x ∘ Sum.inl)) (star (x ∘ Sum.inr)) := by
    ext (i | j) <;> rfl
  have hdot : star x ⬝ᵥ (fromBlocks P 0 0 Q) *ᵥ x =
      star (x ∘ Sum.inl) ⬝ᵥ P *ᵥ (x ∘ Sum.inl) +
        star (x ∘ Sum.inr) ⬝ᵥ Q *ᵥ (x ∘ Sum.inr) := by
    conv_lhs => rw [← Sum.elim_comp_inl_inr x]
    rw [fromBlocks_mulVec, zero_mulVec, add_zero, zero_mulVec, zero_add, hstar,
      sumElim_dotProduct_sumElim, Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [hdot]
  exact add_nonneg (hP.dotProduct_mulVec_nonneg _) (hQ.dotProduct_mulVec_nonneg _)

/-- A block-diagonal matrix with positive definite diagonal blocks is positive definite. -/
theorem posDef_fromBlocks_diagonal {P : Matrix m m 𝕜} {Q : Matrix l l 𝕜}
    (hP : P.PosDef) (hQ : Q.PosDef) :
    (fromBlocks P 0 0 Q).PosDef := by
  classical
  let : Fintype m := Fintype.ofFinite m
  let : Fintype l := Fintype.ofFinite l
  have hherm : (fromBlocks P 0 0 Q).IsHermitian :=
    (posSemidef_fromBlocks_diagonal hP.posSemidef hQ.posSemidef).isHermitian
  refine PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
  have hstar : star (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr)) =
      Sum.elim (star (x ∘ Sum.inl)) (star (x ∘ Sum.inr)) := by
    ext (i | j) <;> rfl
  have hdot : star x ⬝ᵥ (fromBlocks P 0 0 Q) *ᵥ x =
      star (x ∘ Sum.inl) ⬝ᵥ P *ᵥ (x ∘ Sum.inl) +
        star (x ∘ Sum.inr) ⬝ᵥ Q *ᵥ (x ∘ Sum.inr) := by
    conv_lhs => rw [← Sum.elim_comp_inl_inr x]
    rw [fromBlocks_mulVec, zero_mulVec, add_zero, zero_mulVec, zero_add, hstar,
      sumElim_dotProduct_sumElim, Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [hdot]
  have h1 : 0 ≤ star (x ∘ Sum.inl) ⬝ᵥ P *ᵥ (x ∘ Sum.inl) :=
    hP.posSemidef.dotProduct_mulVec_nonneg _
  have h2 : 0 ≤ star (x ∘ Sum.inr) ⬝ᵥ Q *ᵥ (x ∘ Sum.inr) :=
    hQ.posSemidef.dotProduct_mulVec_nonneg _
  have hne : x ∘ Sum.inl ≠ 0 ∨ x ∘ Sum.inr ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    ext (i | j)
    · exact congrFun h.1 i
    · exact congrFun h.2 j
  rcases hne with hne₁ | hne₂
  · exact add_pos_of_pos_of_nonneg (hP.dotProduct_mulVec_pos hne₁) h2
  · exact add_pos_of_nonneg_of_pos h1 (hQ.dotProduct_mulVec_pos hne₂)

end FiniteBlocks

variable {m l 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]

/-- Real powers distribute over block-diagonal positive semidefinite matrices. -/
theorem rpow_fromBlocks {P : Matrix m m 𝕜} {Q : Matrix l l 𝕜}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (r : ℝ) :
    (fromBlocks P 0 0 Q) ^ r = fromBlocks (P ^ r) 0 0 (Q ^ r) := by
  set U : Matrix m m 𝕜 := (hP.isHermitian.eigenvectorUnitary : Matrix m m 𝕜)
  set V : Matrix l l 𝕜 := (hQ.isHermitian.eigenvectorUnitary : Matrix l l 𝕜)
  have hU : U ∈ unitaryGroup m 𝕜 := hP.isHermitian.eigenvectorUnitary.2
  have hV : V ∈ unitaryGroup l 𝕜 := hQ.isHermitian.eigenvectorUnitary.2
  have hUU : U * Uᴴ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  have hVV : V * Vᴴ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hV
  set W : Matrix (m ⊕ l) (m ⊕ l) 𝕜 := fromBlocks U 0 0 V
  have hW : W ∈ unitaryGroup (m ⊕ l) 𝕜 := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    simp only [W, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hUU, hVV, fromBlocks_one]
  set dP : m → ℝ := hP.isHermitian.eigenvalues
  set dQ : l → ℝ := hQ.isHermitian.eigenvalues
  set D₁ : Matrix m m 𝕜 := diagonal (fun i ↦ (dP i : 𝕜))
  set D₂ : Matrix l l 𝕜 := diagonal (fun j ↦ (dQ j : 𝕜))
  have hD₁ : D₁.PosSemidef :=
    PosSemidef.diagonal fun i ↦
      RCLike.nonneg_iff.mpr ⟨by simpa using hP.eigenvalues_nonneg i, by simp⟩
  have hD₂ : D₂.PosSemidef :=
    PosSemidef.diagonal fun j ↦
      RCLike.nonneg_iff.mpr ⟨by simpa using hQ.eigenvalues_nonneg j, by simp⟩
  have hsum_nonneg : ∀ k, 0 ≤ Sum.elim dP dQ k := fun k ↦ by
    cases k with
    | inl i => exact hP.eigenvalues_nonneg i
    | inr j => exact hQ.eigenvalues_nonneg j
  have hD : (diagonal (fun k ↦ ((Sum.elim dP dQ k : ℝ) : 𝕜))).PosSemidef := by
    refine PosSemidef.diagonal fun k ↦ ?_
    dsimp only [Pi.zero_apply]
    rw [RCLike.nonneg_iff, RCLike.ofReal_re, RCLike.ofReal_im]
    exact ⟨hsum_nonneg k, rfl⟩
  have hspecP : P = U * D₁ * Uᴴ := by
    have h0 := hP.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h0
    exact h0
  have hspecQ : Q = V * D₂ * Vᴴ := by
    have h0 := hQ.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h0
    exact h0
  have hDblock : fromBlocks D₁ 0 0 D₂ = diagonal (fun k ↦ ((Sum.elim dP dQ k : ℝ) : 𝕜)) := by
    rw [Matrix.fromBlocks_diagonal]
    congr 1
    ext k
    cases k <;> rfl
  have hconj :
      fromBlocks P 0 0 Q = W * diagonal (fun k ↦ ((Sum.elim dP dQ k : ℝ) : 𝕜)) * Wᴴ := by
    rw [← hDblock]
    simp only [W, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [← hspecP, ← hspecQ]
  rw [hconj, hD.rpow_unitary_conj hW, rpow_diagonal_ofReal hsum_nonneg]
  have hDrpow : diagonal (fun k ↦ ((Sum.elim dP dQ k ^ r : ℝ) : 𝕜)) =
      fromBlocks (D₁ ^ r) 0 0 (D₂ ^ r) := by
    rw [rpow_diagonal_ofReal hP.eigenvalues_nonneg, rpow_diagonal_ofReal hQ.eigenvalues_nonneg,
      Matrix.fromBlocks_diagonal]
    congr 1
    ext k
    cases k <;> rfl
  rw [hDrpow]
  simp only [W, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    ← hD₁.rpow_unitary_conj hU, ← hD₂.rpow_unitary_conj hV, ← hspecP, ← hspecQ]

/-- For positive semidefinite `M` and `s ≠ 0`,
`(fromBlocks M 0 0 0) ^ s = fromBlocks (M ^ s) 0 0 0`. -/
theorem rpow_fromBlocks_zero {M : Matrix m m 𝕜} (hM : M.PosSemidef) {s : ℝ}
    (hs : s ≠ 0) :
    (fromBlocks M 0 0 (0 : Matrix l l 𝕜)) ^ s = fromBlocks (M ^ s) 0 0 0 := by
  rw [rpow_fromBlocks hM PosSemidef.zero s,
    CFC.rpow_eq_cfc_real (a := (0 : Matrix l l 𝕜)), cfc_apply_zero (R := ℝ),
    Real.zero_rpow hs, map_zero]

end BlockMatrices

section Lemma22

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Block-matrix reduction for $\psi_{L,H}$**: for `L ≥ 0`, `A > 0`, and `s > 0`,
`psiTraceFun L H p s A = psiTraceFun 0 (fromBlocks (CFC.sqrt L) 0 H 0) p s (fromBlocks 1 0 0 A)`. -/
theorem psiTraceFun_eq_zero_fromBlocks {L : Matrix n n 𝕜} (H : Matrix n n 𝕜) (hL : L.PosSemidef)
    (p : ℝ) {s : ℝ} (hs : 0 < s) {A : Matrix n n 𝕜} (hA : A.PosDef) :
    psiTraceFun L H p s A =
      psiTraceFun 0 (fromBlocks (CFC.sqrt L) 0 H 0) p s (fromBlocks (1 : Matrix n n 𝕜) 0 0 A) := by
  set Hhat : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := fromBlocks (CFC.sqrt L) 0 H 0
  set Ahat : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := fromBlocks (1 : Matrix n n 𝕜) 0 0 A
  have hsqrtH : (CFC.sqrt L).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg L)).isHermitian
  have hAhatPow : Ahat ^ p = fromBlocks (1 : Matrix n n 𝕜) 0 0 (A ^ p) := by
    rw [rpow_fromBlocks PosDef.one.posSemidef hA.posSemidef p, CFC.one_rpow]
  have hinner : Hhatᴴ * Ahat ^ p * Hhat = fromBlocks (L + Hᴴ * A ^ p * H) 0 0 0 := by
    rw [hAhatPow]
    simp only [Hhat, fromBlocks_conjTranspose, conjTranspose_zero, hsqrtH.eq,
      fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
      zero_add, add_zero, CFC.sqrt_mul_sqrt_self L hL.nonneg]
  have hpsd : (L + Hᴴ * A ^ p * H).PosSemidef :=
    hL.add ((hA.rpow_posDef p).posSemidef.conjTranspose_mul_mul_same H)
  have htr : (fromBlocks ((L + Hᴴ * A ^ p * H) ^ s) 0 0 (0 : Matrix n n 𝕜)).trace =
      ((L + Hᴴ * A ^ p * H) ^ s).trace := by
    simp [Matrix.trace, Fintype.sum_sum_type]
  rw [psiTraceFun_apply, psiTraceFun_zero_left, hinner, rpow_fromBlocks_zero hpsd hs.ne', htr]

/-- Doubling implication for convexity: if `psiTraceFun 0 (fromBlocks (CFC.sqrt L) 0 H 0) p s`
is convex on positive definite `(n ⊕ n) × (n ⊕ n)` matrices (`s > 0`), then `psiTraceFun L H p s`
is convex on positive definite `n × n` matrices. -/
theorem convexOn_psiTraceFun_of_zero_block {L H : Matrix n n 𝕜} (hL : L.PosSemidef)
    {p s : ℝ} (hs : 0 < s)
    (hzero : ConvexOn ℝ {B : Matrix (n ⊕ n) (n ⊕ n) 𝕜 | B.PosDef}
      (psiTraceFun 0 (fromBlocks (CFC.sqrt L) 0 H 0) p s)) :
    ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (psiTraceFun L H p s) := by
  refine ⟨TauCeti.convex_setOfPred_posDef, fun A₁ hA₁ A₂ hA₂ a b ha hb hab ↦ ?_⟩
  have hconv : (a • A₁ + b • A₂).PosDef := TauCeti.convex_setOfPred_posDef hA₁ hA₂ ha hb hab
  have hAhat₁ : (fromBlocks (1 : Matrix n n 𝕜) 0 0 A₁).PosDef :=
    posDef_fromBlocks_diagonal PosDef.one hA₁
  have hAhat₂ : (fromBlocks (1 : Matrix n n 𝕜) 0 0 A₂).PosDef :=
    posDef_fromBlocks_diagonal PosDef.one hA₂
  have hcomb : a • fromBlocks (1 : Matrix n n 𝕜) 0 0 A₁ +
      b • fromBlocks (1 : Matrix n n 𝕜) 0 0 A₂ =
      fromBlocks (1 : Matrix n n 𝕜) 0 0 (a • A₁ + b • A₂) := by
    ext (i | i) (j | j) <;> simp [← add_smul, hab]
  rw [psiTraceFun_eq_zero_fromBlocks H hL p hs hconv,
    psiTraceFun_eq_zero_fromBlocks H hL p hs hA₁,
    psiTraceFun_eq_zero_fromBlocks H hL p hs hA₂, ← hcomb]
  exact hzero.2 hAhat₁ hAhat₂ ha hb hab

/-- Doubling implication for concavity: if `psiTraceFun 0 (fromBlocks (CFC.sqrt L) 0 H 0) p s`
is concave on positive definite `(n ⊕ n) × (n ⊕ n)` matrices (`s > 0`), then `psiTraceFun L H p s`
is concave on positive definite `n × n` matrices. -/
theorem concaveOn_psiTraceFun_of_zero_block {L H : Matrix n n 𝕜} (hL : L.PosSemidef)
    {p s : ℝ} (hs : 0 < s)
    (hzero : ConcaveOn ℝ {B : Matrix (n ⊕ n) (n ⊕ n) 𝕜 | B.PosDef}
      (psiTraceFun 0 (fromBlocks (CFC.sqrt L) 0 H 0) p s)) :
    ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (psiTraceFun L H p s) := by
  refine ⟨TauCeti.convex_setOfPred_posDef, fun A₁ hA₁ A₂ hA₂ a b ha hb hab ↦ ?_⟩
  have hconv : (a • A₁ + b • A₂).PosDef := TauCeti.convex_setOfPred_posDef hA₁ hA₂ ha hb hab
  have hAhat₁ : (fromBlocks (1 : Matrix n n 𝕜) 0 0 A₁).PosDef :=
    posDef_fromBlocks_diagonal PosDef.one hA₁
  have hAhat₂ : (fromBlocks (1 : Matrix n n 𝕜) 0 0 A₂).PosDef :=
    posDef_fromBlocks_diagonal PosDef.one hA₂
  have hcomb : a • fromBlocks (1 : Matrix n n 𝕜) 0 0 A₁ +
      b • fromBlocks (1 : Matrix n n 𝕜) 0 0 A₂ =
      fromBlocks (1 : Matrix n n 𝕜) 0 0 (a • A₁ + b • A₂) := by
    ext (i | i) (j | j) <;> simp [← add_smul, hab]
  rw [psiTraceFun_eq_zero_fromBlocks H hL p hs hconv,
    psiTraceFun_eq_zero_fromBlocks H hL p hs hA₁,
    psiTraceFun_eq_zero_fromBlocks H hL p hs hA₂, ← hcomb]
  exact hzero.2 hAhat₁ hAhat₂ ha hb hab

end Lemma22

section ReindexEquivalence

variable {𝕜 : Type*} [RCLike 𝕜]

private def reindexStarAlgHom {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) : Matrix α α 𝕜 →⋆ₐ[ℝ] Matrix β β 𝕜 where
  toAlgHom := (Matrix.reindexAlgEquiv ℝ 𝕜 e).toAlgHom
  map_star' A := by
    ext i j
    simp [Matrix.reindexAlgEquiv, Matrix.reindex_apply]

/-- Continuous functional calculus commutes with simultaneous index reindexing of a Hermitian
matrix. -/
theorem cfc_reindex {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (f : ℝ → ℝ) (e : α ≃ β) {A : Matrix α α 𝕜} (hA : A.IsHermitian) :
    cfc f (A.reindex e e) = (cfc f A).reindex e e := by
  have hcont : Continuous (reindexStarAlgHom (𝕜 := 𝕜) e) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply (e.symm j)).comp (continuous_apply (e.symm i))
  exact (StarAlgHom.map_cfc (reindexStarAlgHom e) f A
    (A.finite_real_spectrum.continuousOn _) hcont hA.isSelfAdjoint
    ((hA.submatrix e.symm).isSelfAdjoint)).symm

/-- Real powers of positive semidefinite matrices commute with simultaneous index reindexing. -/
theorem rpow_reindex {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) {A : Matrix α α 𝕜} (hA : A.PosSemidef) (r : ℝ) :
    (A.reindex e e) ^ r = (A ^ r).reindex e e := by
  have hAe : (A.reindex e e).PosSemidef := hA.submatrix e.symm
  rw [CFC.rpow_eq_cfc_real hAe.nonneg, CFC.rpow_eq_cfc_real hA.nonneg,
    cfc_reindex _ e hA.isHermitian]

private lemma psiTraceFun_reindex {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) {L : Matrix α α 𝕜} (hL : L.PosSemidef)
    (H : Matrix α α 𝕜) (p s : ℝ) {A : Matrix α α 𝕜} (hA : A.PosDef) :
    psiTraceFun (L.reindex e e) (H.reindex e e) p s (A.reindex e e) = psiTraceFun L H p s A := by
  have hconj : (H.reindex e e)ᴴ = Hᴴ.reindex e e := by
    ext i j
    simp [Matrix.reindex_apply]
  have hpsd : (L + Hᴴ * A ^ p * H).PosSemidef :=
    hL.add ((hA.rpow_posDef p).posSemidef.conjTranspose_mul_mul_same H)
  have hinner : L.reindex e e + (H.reindex e e)ᴴ * (A.reindex e e) ^ p * H.reindex e e =
      (L + Hᴴ * A ^ p * H).reindex e e := by
    rw [rpow_reindex e hA.posSemidef p, hconj]
    simp only [← coe_reindexAlgEquiv ℝ 𝕜 e, ← map_mul, ← map_add]
  rw [psiTraceFun_apply, psiTraceFun_apply, hinner, rpow_reindex e hpsd s]
  congr 1
  simpa [Matrix.trace, Matrix.reindex_apply] using
    Fintype.sum_equiv e.symm (fun i ↦ ((L + Hᴴ * A ^ p * H) ^ s) (e.symm i) (e.symm i))
      (fun j ↦ ((L + Hᴴ * A ^ p * H) ^ s) j j) fun _ ↦ rfl

/-- Dimension-universal convexity equivalence for `psiTraceFun`: convexity for all dimensions,
`H`, and `L ≥ 0` holds iff it holds for all dimensions and `H` with `L = 0` (`s > 0`). -/
theorem forall_convexOn_psiTraceFun_iff_zero (p : ℝ) {s : ℝ} (hs : 0 < s) :
    (∀ (m : ℕ) (L H : Matrix (Fin m) (Fin m) 𝕜), L.PosSemidef →
      ConvexOn ℝ {A : Matrix (Fin m) (Fin m) 𝕜 | A.PosDef} (psiTraceFun L H p s)) ↔
    (∀ (m : ℕ) (H : Matrix (Fin m) (Fin m) 𝕜),
      ConvexOn ℝ {A : Matrix (Fin m) (Fin m) 𝕜 | A.PosDef} (psiTraceFun 0 H p s)) := by
  refine ⟨fun h m H ↦ h m 0 H PosSemidef.zero, fun hzero m L H hL ↦ ?_⟩
  refine convexOn_psiTraceFun_of_zero_block hL hs
    ⟨TauCeti.convex_setOfPred_posDef, fun B₁ hB₁ B₂ hB₂ a b ha hb hab ↦ ?_⟩
  set e : Fin m ⊕ Fin m ≃ Fin (m + m) := finSumFinEquiv
  set Hhat : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) 𝕜 := fromBlocks (CFC.sqrt L) 0 H 0
  have hconv := hzero (m + m) (Hhat.reindex e e)
  have hB₁e : (B₁.reindex e e).PosDef := hB₁.submatrix e.symm.injective
  have hB₂e : (B₂.reindex e e).PosDef := hB₂.submatrix e.symm.injective
  have h0e : (0 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) 𝕜).reindex e e = 0 := by ext; simp
  have hcomb : (a • B₁ + b • B₂).reindex e e = a • (B₁.reindex e e) + b • (B₂.reindex e e) := by
    ext i j
    simp [Matrix.reindex_apply]
  have heq₁ := psiTraceFun_reindex e PosSemidef.zero Hhat p s hB₁
  have heq₂ := psiTraceFun_reindex e PosSemidef.zero Hhat p s hB₂
  have heq12 := psiTraceFun_reindex e PosSemidef.zero Hhat p s
    (TauCeti.convex_setOfPred_posDef hB₁ hB₂ ha hb hab)
  rw [h0e] at heq₁ heq₂ heq12
  rw [← heq12, hcomb, ← heq₁, ← heq₂]
  exact hconv.2 hB₁e hB₂e ha hb hab

/-- Dimension-universal concavity equivalence for `psiTraceFun`: concavity for all dimensions,
`H`, and `L ≥ 0` holds iff it holds for all dimensions and `H` with `L = 0` (`s > 0`). -/
theorem forall_concaveOn_psiTraceFun_iff_zero (p : ℝ) {s : ℝ} (hs : 0 < s) :
    (∀ (m : ℕ) (L H : Matrix (Fin m) (Fin m) 𝕜), L.PosSemidef →
      ConcaveOn ℝ {A : Matrix (Fin m) (Fin m) 𝕜 | A.PosDef} (psiTraceFun L H p s)) ↔
    (∀ (m : ℕ) (H : Matrix (Fin m) (Fin m) 𝕜),
      ConcaveOn ℝ {A : Matrix (Fin m) (Fin m) 𝕜 | A.PosDef} (psiTraceFun 0 H p s)) := by
  refine ⟨fun h m H ↦ h m 0 H PosSemidef.zero, fun hzero m L H hL ↦ ?_⟩
  refine concaveOn_psiTraceFun_of_zero_block hL hs
    ⟨TauCeti.convex_setOfPred_posDef, fun B₁ hB₁ B₂ hB₂ a b ha hb hab ↦ ?_⟩
  set e : Fin m ⊕ Fin m ≃ Fin (m + m) := finSumFinEquiv
  set Hhat : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) 𝕜 := fromBlocks (CFC.sqrt L) 0 H 0
  have hconc := hzero (m + m) (Hhat.reindex e e)
  have hB₁e : (B₁.reindex e e).PosDef := hB₁.submatrix e.symm.injective
  have hB₂e : (B₂.reindex e e).PosDef := hB₂.submatrix e.symm.injective
  have h0e : (0 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) 𝕜).reindex e e = 0 := by ext; simp
  have hcomb : (a • B₁ + b • B₂).reindex e e = a • (B₁.reindex e e) + b • (B₂.reindex e e) := by
    ext i j
    simp [Matrix.reindex_apply]
  have heq₁ := psiTraceFun_reindex e PosSemidef.zero Hhat p s hB₁
  have heq₂ := psiTraceFun_reindex e PosSemidef.zero Hhat p s hB₂
  have heq12 := psiTraceFun_reindex e PosSemidef.zero Hhat p s
    (TauCeti.convex_setOfPred_posDef hB₁ hB₂ ha hb hab)
  rw [h0e] at heq₁ heq₂ heq12
  rw [← heq12, hcomb, ← heq₁, ← heq₂]
  exact hconc.2 hB₁e hB₂e ha hb hab

end ReindexEquivalence

section Counterexample

private lemma psiTraceFun_one_one_neg_one_smul {c : ℝ} (hc : 0 < c) :
    psiTraceFun (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (-1) (-1) (c • 1) = 2 * (1 + c⁻¹)⁻¹ := by
  have hpow1 : (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ (-1 : ℝ) = c⁻¹ • 1 := by
    rw [PosDef.one.smul_rpow hc (-1), CFC.one_rpow, Real.rpow_neg_one]
  have hsum : (1 : Matrix (Fin 2) (Fin 2) ℝ) + 1ᴴ * (c • 1) ^ (-1 : ℝ) * 1 = (1 + c⁻¹) • 1 := by
    rw [hpow1, conjTranspose_one, Matrix.one_mul, Matrix.mul_one, add_smul, one_smul]
  have hpos : 0 < 1 + c⁻¹ := by positivity
  rw [psiTraceFun_apply, hsum, PosDef.one.smul_rpow hpos (-1), CFC.one_rpow, Real.rpow_neg_one,
    trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, RCLike.re_to_real]
  ring

/-- Counterexample in `2 × 2` matrices for `s < 0`: `psiTraceFun 0 1 (-1) (-1)` is convex on the
positive definite cone, whereas `psiTraceFun 1 1 (-1) (-1)` is not. -/
theorem psiTraceFun_neg_s_counterexample_fin_two :
    ConvexOn ℝ {A : Matrix (Fin 2) (Fin 2) ℝ | A.PosDef} (psiTraceFun 0 1 (-1) (-1)) ∧
      ¬ ConvexOn ℝ {A : Matrix (Fin 2) (Fin 2) ℝ | A.PosDef} (psiTraceFun 1 1 (-1) (-1)) := by
  refine ⟨?_, ?_⟩
  · refine ⟨TauCeti.convex_setOfPred_posDef, fun A₁ hA₁ A₂ hA₂ a b ha hb hab ↦ ?_⟩
    have hval (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.PosDef) :
        psiTraceFun 0 1 (-1) (-1) A = A.trace := by
      rw [psiTraceFun_zero_left, conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
        CFC.rpow_rpow A (-1) (-1) hA.isStrictlyPositive, neg_mul_neg, one_mul,
        CFC.rpow_one A hA.posSemidef.nonneg, RCLike.re_to_real]
    rw [hval _ (TauCeti.convex_setOfPred_posDef hA₁ hA₂ ha hb hab), hval _ hA₁, hval _ hA₂,
      trace_add, trace_smul, trace_smul]
  · intro hconv
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := PosDef.one
    have h3 : ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
      PosDef.one.smul (by norm_num)
    have hineq := hconv.2 h1 h3 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have hmid : (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (1 / 2 : ℝ) • ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [smul_smul, ← add_smul]
      norm_num
    have hval1 : psiTraceFun (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (-1) (-1) 1 =
        2 * (1 + (1 : ℝ)⁻¹)⁻¹ := by
      simpa using psiTraceFun_one_one_neg_one_smul (by norm_num : (0 : ℝ) < 1)
    rw [hmid, psiTraceFun_one_one_neg_one_smul (by norm_num : (0 : ℝ) < 2), hval1,
      psiTraceFun_one_one_neg_one_smul (by norm_num : (0 : ℝ) < 3)] at hineq
    norm_num at hineq

end Counterexample

end PsiFunction

end Papers.arxiv_2307_13097
