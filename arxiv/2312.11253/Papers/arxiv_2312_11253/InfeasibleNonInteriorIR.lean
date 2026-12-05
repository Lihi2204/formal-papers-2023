module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadhossein Mohammadisiahroudi, Brandon
   Augustino, Pouya Sampourmahani, Tamás Terlaky, "Quantum computing inspired iterative
   refinement for semidefinite optimization", arXiv:2312.11253,
   https://arxiv.org/abs/2312.11253, DOI: https://doi.org/10.1007/s10107-024-02183-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11253.Defs
public import PaperLib.Analysis.Matrix.LowRankTangent
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic

import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning

/-!
# Infeasible Non-Interior Iterative Refinement for SDO

Formalizes the shared primal residual helpers and the infeasible non-interior iterative refinement
framework (`O_IN` and `IR-IN`, Appendix A.1, and `\label{alg:IR-IN}`, lines 1237–1324) of
Mohammadisiahroudi, Augustino, Sampourmahani, and Terlaky (`arXiv:2312.11253`), *Quantum
Computing Inspired Iterative Refinement for Semidefinite Optimization*.

## Main declarations

- **Spectral, Frobenius, and primal residual helpers**: `minEigenvalue_smul_of_nonneg`,
  `matrixFrobNorm_real_eq_sqrt_trace_transpose_mul`, `sdpPrimalResidual`,
  `sdpPrimalResidual_add_inv_smul`, `toLp_sdpPrimalResidual_add_inv_smul`, `sdpPrimalResidualSup`,
  `sdpPrimalResidualSup_nonneg`, `abs_sdpPrimalResidual_le_sup`, `sdpPrimalResidualSup_le_iff`.
- **Infeasible non-interior precision (`\mathcal{PD}_\epsilon^{\mathrm{IN}}`)**:
  `IsSdpInfeasibleNonInteriorPrecise`, `nonneg_of_isSdpInfeasibleNonInteriorPrecise`,
  `IsSdpInfeasibleNonInteriorPrecise.mono`,
  `posSemidef_add_smul_one_of_isSdpInfeasibleNonInteriorPrecise`,
  `isSdpInfeasibleNonInteriorPrecise_zero_iff`,
  `optimal_of_isSdpInfeasibleNonInteriorPrecise_zero`.
- **Refining problem pair and step-update theorem**: `irInRefiningPrimalObj`,
  `IsIrInRefiningPrimalFeasible`, `isIrInRefiningPrimalFeasible_iff_isSdpPrimalFeasible`,
  `irInRefiningDualObj`, `IsIrInRefiningDualFeasible`, `irInRefining_duality_gap_eq`,
  `irInRefining_weak_duality`, `IsIrInRefiningPrecise`,
  `isIrInRefiningPrecise_iff_isSdpInfeasibleNonInteriorPrecise`,
  `isSdpInfeasibleNonInteriorPrecise_update`,
  `isSdpInfeasibleNonInteriorPrecise_update_of_shifted`.
- **Residual characterization, premature-stopping counterexample, and `Fin 2` witnesses**:
  `infeasibleNonInteriorResidual`, `infeasibleNonInteriorResidual_nonneg`,
  `isSdpInfeasibleNonInteriorPrecise_iff_residual`, `exists_alg_ir_in_premature_stop_fin_two`,
  `exists_isSdpInfeasibleNonInteriorPrecise_pos_neg_fin_two`.

## Source correspondence

`sn-article.tex`, Appendix A.1:
- Lines 1241–1251 (`\mathcal{PD}_\epsilon` for $O_{\mathrm{IN}}$):
  `IsSdpInfeasibleNonInteriorPrecise`, `nonneg_of_isSdpInfeasibleNonInteriorPrecise`,
  `posSemidef_add_smul_one_of_isSdpInfeasibleNonInteriorPrecise`,
  `isSdpInfeasibleNonInteriorPrecise_zero_iff`,
  `optimal_of_isSdpInfeasibleNonInteriorPrecise_zero`,
  `exists_isSdpInfeasibleNonInteriorPrecise_pos_neg_fin_two`.
- Definition 4 (`\label{def:IRIN}`, lines 1253–1271): `sdpPrimalResidual`,
  `irInRefiningPrimalObj`, `IsIrInRefiningPrimalFeasible`,
  `isIrInRefiningPrimalFeasible_iff_isSdpPrimalFeasible`, `irInRefiningDualObj`,
  `IsIrInRefiningDualFeasible`, `irInRefining_duality_gap_eq`, `irInRefining_weak_duality`.
- Theorem 8 (`\label{theorem:iterative refinement idea IN}`, lines 1275–1302):
  `IsIrInRefiningPrecise`, `isIrInRefiningPrecise_iff_isSdpInfeasibleNonInteriorPrecise`,
  `isSdpInfeasibleNonInteriorPrecise_update`,
  `isSdpInfeasibleNonInteriorPrecise_update_of_shifted`.
- Algorithm 5 (`\label{alg:IR-IN}`, lines 1304–1324): `infeasibleNonInteriorResidual`,
  `isSdpInfeasibleNonInteriorPrecise_iff_residual`, `exists_alg_ir_in_premature_stop_fin_two`.

## Formalization Notes

1. **Premature `While`-loop termination in Algorithm 5 (`\label{alg:IR-IN}`, line 1310)**: The
   loop guards exclusively on the complementarity inner product
   $X^{(k)} \bullet S^{(k)} > \tilde{\epsilon}$ rather than on the full infeasibility-and-gap
   residual $r^{(k)} > \tilde{\epsilon}$. An initial $\epsilon$-precise infeasible iterate can
   satisfy $X^{(1)} \bullet S^{(1)} \le \tilde{\epsilon}$ while violating primal feasibility by
   $\epsilon > \tilde{\epsilon}$, causing immediate termination outside
   $\mathcal{PD}_{\tilde{\epsilon}}$. Exhibited on `Fin 2` in
   `exists_alg_ir_in_premature_stop_fin_two`; repaired via the residual guard
   $r^{(k)} > \tilde{\epsilon}$ (which also ensures $r^{(k)} > 0$ when forming $1 / r^{(k)}$).
-/

public section

namespace Papers.arxiv_2312_11253

open Matrix

/-! ### 1. Spectral, Frobenius, and SDO Primal Residual Preliminaries -/

section Preliminaries

/-- Nonnegative scalar homogeneity of `Matrix.IsSymm.minEigenvalue` on an arbitrary finite index
type (without requiring `[Nonempty n]`). -/
theorem minEigenvalue_smul_of_nonneg {n : Type*} [Fintype n] {X : Matrix n n ℝ}
    (hX : X.IsSymm) {c : ℝ} (hc : 0 ≤ c) :
    (hX.smul c).minEigenvalue = c * hX.minEigenvalue := by
  by_cases hne : Nonempty n
  · exact hX.minEigenvalue_smul hc
  · have _ : IsEmpty n := not_nonempty_iff.mp hne
    simp only [IsSymm.minEigenvalue_def, Set.range_eq_empty, Real.sInf_empty, mul_zero]

/-- A real symmetric matrix with nonnegative `minEigenvalue` is positive semidefinite. -/
private lemma posSemidef_of_minEigenvalue_nonneg {n : Type*} [Fintype n] {X : Matrix n n ℝ}
    (hX : X.IsSymm) (hmin : 0 ≤ hX.minEigenvalue) :
    X.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hX) fun v ↦ ?_
  rw [star_trivial]
  have hv : 0 ≤ dotProduct v v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  exact (mul_nonneg hmin hv).trans (hX.minEigenvalue_mul_dotProduct_le v)

/-- On real matrices, `Matrix.matrixFrobNorm M` equals `√((Mᵀ * M).trace)`. -/
theorem matrixFrobNorm_real_eq_sqrt_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) :
    matrixFrobNorm M = Real.sqrt ((Mᵀ * M).trace) := by
  rw [← Real.sqrt_sq (matrixFrobNorm_nonneg M), matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial, RCLike.re_to_real]

/-- Primal equality-constraint residual `b i - (A i * X).trace` of a standard-form SDO. -/
def sdpPrimalResidual {n m : Type*} [Fintype n] (A : m → Matrix n n ℝ) (b : m → ℝ)
    (X : Matrix n n ℝ) (i : m) : ℝ :=
  b i - (A i * X).trace

lemma sdpPrimalResidual_def {n m : Type*} [Fintype n] (A : m → Matrix n n ℝ) (b : m → ℝ)
    (X : Matrix n n ℝ) :
    sdpPrimalResidual A b X = fun i ↦ b i - (A i * X).trace := by rfl

@[simp, grind =]
lemma sdpPrimalResidual_apply {n m : Type*} [Fintype n] (A : m → Matrix n n ℝ) (b : m → ℝ)
    (X : Matrix n n ℝ) (i : m) :
    sdpPrimalResidual A b X i = b i - (A i * X).trace := by rfl

/-- Updating `X` to `X + η⁻¹ • XBar` scales the shifted primal residual by `η⁻¹`. -/
theorem sdpPrimalResidual_add_inv_smul {n m : Type*} [Fintype n] (A : m → Matrix n n ℝ)
    (b : m → ℝ) (X XBar : Matrix n n ℝ) {η : ℝ} (hη : η ≠ 0) (i : m) :
    sdpPrimalResidual A b (X + η⁻¹ • XBar) i =
      η⁻¹ * (η * sdpPrimalResidual A b X i - (A i * XBar).trace) := by
  simp only [sdpPrimalResidual_apply, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]
  field_simp [hη]
  ring

/-- Vector form of `sdpPrimalResidual_add_inv_smul` in `EuclideanSpace ℝ m`. -/
theorem toLp_sdpPrimalResidual_add_inv_smul {n m : Type*} [Fintype n]
    (A : m → Matrix n n ℝ) (b : m → ℝ) (X XBar : Matrix n n ℝ) {η : ℝ} (hη : η ≠ 0) :
    WithLp.toLp 2 (sdpPrimalResidual A b (X + η⁻¹ • XBar)) =
      η⁻¹ • WithLp.toLp 2 (fun i ↦ η * sdpPrimalResidual A b X i - (A i * XBar).trace) := by
  ext i
  exact sdpPrimalResidual_add_inv_smul A b X XBar hη i

/-- Nonnegative supremum `max_{i ∈ m} |b i - (A i * X).trace|` of the primal residuals (defaulting
to `0` when `m` is empty). -/
noncomputable def sdpPrimalResidualSup {n m : Type*} [Fintype n] [Fintype m]
    (A : m → Matrix n n ℝ) (b : m → ℝ) (X : Matrix n n ℝ) : ℝ :=
  ((Finset.univ.sup fun i : m ↦ Real.toNNReal |sdpPrimalResidual A b X i|) : NNReal)

lemma sdpPrimalResidualSup_def {n m : Type*} [Fintype n] [Fintype m]
    (A : m → Matrix n n ℝ) (b : m → ℝ) (X : Matrix n n ℝ) :
    sdpPrimalResidualSup A b X =
      ((Finset.univ.sup fun i : m ↦ Real.toNNReal |sdpPrimalResidual A b X i|) : NNReal) := by
  rfl

/-- `sdpPrimalResidualSup` is always nonnegative. -/
theorem sdpPrimalResidualSup_nonneg {n m : Type*} [Fintype n] [Fintype m]
    (A : m → Matrix n n ℝ) (b : m → ℝ) (X : Matrix n n ℝ) :
    0 ≤ sdpPrimalResidualSup A b X := by
  rw [sdpPrimalResidualSup_def]
  exact NNReal.coe_nonneg _

/-- Every coordinate primal residual is bounded by `sdpPrimalResidualSup`. -/
theorem abs_sdpPrimalResidual_le_sup {n m : Type*} [Fintype n] [Fintype m]
    (A : m → Matrix n n ℝ) (b : m → ℝ) (X : Matrix n n ℝ) (i : m) :
    |sdpPrimalResidual A b X i| ≤ sdpPrimalResidualSup A b X := by
  rw [sdpPrimalResidualSup_def, ← Real.coe_toNNReal |sdpPrimalResidual A b X i| (abs_nonneg _)]
  exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j : m ↦
    Real.toNNReal |sdpPrimalResidual A b X j|) (Finset.mem_univ i))

/-- For `0 ≤ r`, `sdpPrimalResidualSup A b X ≤ r` holds iff every coordinate residual is at most
`r`. -/
theorem sdpPrimalResidualSup_le_iff {n m : Type*} [Fintype n] [Fintype m]
    {A : m → Matrix n n ℝ} {b : m → ℝ} {X : Matrix n n ℝ} {r : ℝ} (hr : 0 ≤ r) :
    sdpPrimalResidualSup A b X ≤ r ↔ ∀ i : m, |sdpPrimalResidual A b X i| ≤ r := by
  conv_lhs =>
    rw [sdpPrimalResidualSup_def, ← Real.coe_toNNReal r hr, NNReal.coe_le_coe, Finset.sup_le_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ Real.toNNReal_le_toNNReal (h i)⟩
  have hi := NNReal.coe_le_coe.mpr (h i (Finset.mem_univ i))
  rwa [Real.coe_toNNReal _ (abs_nonneg _), Real.coe_toNNReal r hr] at hi

end Preliminaries

/-! ### 2. Infeasible Non-Interior Iterative Refinement (`O_IN` and `IR-IN`) -/

section InfeasibleNonInterior

section Core
variable {n m : Type*} [Fintype n] [Fintype m]

/-- Membership `(X, y, S) ∈ \mathcal{PD}_\epsilon^{\mathrm{IN}}` for the standard-form SDO
`(A, b, C)`: `X` and `S` are symmetric with smallest eigenvalues at least `-ε`,
`S = sdoDualSlack A C y`, `|sdpPrimalResidual A b X i| ≤ ε` for all `i`, and
`(X * S).trace ≤ ε`. -/
def IsSdpInfeasibleNonInteriorPrecise (A : m → Matrix n n ℝ) (b : m → ℝ) (C : Matrix n n ℝ)
    (ε : ℝ) (X : Matrix n n ℝ) (y : m → ℝ) (S : Matrix n n ℝ) : Prop :=
  ∃ (hX : X.IsSymm) (hS : S.IsSymm),
    -ε ≤ hX.minEigenvalue ∧ -ε ≤ hS.minEigenvalue ∧
    S = sdoDualSlack A C y ∧
    (∀ i : m, |sdpPrimalResidual A b X i| ≤ ε) ∧
    (X * S).trace ≤ ε

lemma isSdpInfeasibleNonInteriorPrecise_def (A : m → Matrix n n ℝ) (b : m → ℝ)
    (C : Matrix n n ℝ) (ε : ℝ) (X : Matrix n n ℝ) (y : m → ℝ) (S : Matrix n n ℝ) :
    IsSdpInfeasibleNonInteriorPrecise A b C ε X y S =
      ∃ (hX : X.IsSymm) (hS : S.IsSymm),
        -ε ≤ hX.minEigenvalue ∧ -ε ≤ hS.minEigenvalue ∧
        S = sdoDualSlack A C y ∧
        (∀ i : m, |sdpPrimalResidual A b X i| ≤ ε) ∧
        (X * S).trace ≤ ε := by rfl

@[simp, grind =]
lemma isSdpInfeasibleNonInteriorPrecise_iff {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C : Matrix n n ℝ} {ε : ℝ} {X : Matrix n n ℝ} {y : m → ℝ} {S : Matrix n n ℝ} :
    IsSdpInfeasibleNonInteriorPrecise A b C ε X y S ↔
      ∃ (hX : X.IsSymm) (hS : S.IsSymm),
        -ε ≤ hX.minEigenvalue ∧ -ε ≤ hS.minEigenvalue ∧
        S = sdoDualSlack A C y ∧
        (∀ i : m, |sdpPrimalResidual A b X i| ≤ ε) ∧
        (X * S).trace ≤ ε := by rfl

/-- Every `ε`-precise infeasible non-interior solution forces `0 ≤ ε` unconditionally (even when
`m` or `n` is empty). -/
theorem nonneg_of_isSdpInfeasibleNonInteriorPrecise {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C : Matrix n n ℝ} {ε : ℝ} {X : Matrix n n ℝ} {y : m → ℝ} {S : Matrix n n ℝ}
    (h : IsSdpInfeasibleNonInteriorPrecise A b C ε X y S) :
    0 ≤ ε := by
  rcases isSdpInfeasibleNonInteriorPrecise_iff.mp h with ⟨hX, hS, hXmin, hSmin, -, -, hXS⟩
  by_contra! hlt
  have hXpsd : X.PosSemidef := posSemidef_of_minEigenvalue_nonneg hX (by linarith)
  have hSpsd : S.PosSemidef := posSemidef_of_minEigenvalue_nonneg hS (by linarith)
  linarith [hXpsd.trace_mul_nonneg hSpsd]

/-- Monotonicity of `IsSdpInfeasibleNonInteriorPrecise` in the tolerance `ε`. -/
theorem IsSdpInfeasibleNonInteriorPrecise.mono {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C : Matrix n n ℝ} {ε₁ ε₂ : ℝ} {X : Matrix n n ℝ} {y : m → ℝ} {S : Matrix n n ℝ}
    (h : IsSdpInfeasibleNonInteriorPrecise A b C ε₁ X y S) (hε : ε₁ ≤ ε₂) :
    IsSdpInfeasibleNonInteriorPrecise A b C ε₂ X y S := by
  rcases isSdpInfeasibleNonInteriorPrecise_iff.mp h with ⟨hX, hS, hXmin, hSmin, hSeq, hb, hXS⟩
  exact isSdpInfeasibleNonInteriorPrecise_iff.mpr
    ⟨hX, hS, by linarith, by linarith, hSeq, fun i ↦ (hb i).trans hε, hXS.trans hε⟩

/-- Shifting `X` and `S` by `ε • 1` makes any `(X, y, S) ∈ \mathcal{PD}_\epsilon^{\mathrm{IN}}`
positive semidefinite and ensures nonnegativity of the shifted trace inner product. -/
theorem posSemidef_add_smul_one_of_isSdpInfeasibleNonInteriorPrecise [DecidableEq n]
    {A : m → Matrix n n ℝ} {b : m → ℝ} {C : Matrix n n ℝ} {ε : ℝ}
    {X : Matrix n n ℝ} {y : m → ℝ} {S : Matrix n n ℝ}
    (h : IsSdpInfeasibleNonInteriorPrecise A b C ε X y S) :
    (X + ε • 1).PosSemidef ∧ (S + ε • 1).PosSemidef ∧
      0 ≤ ((X + ε • 1) * (S + ε • 1)).trace := by
  rcases isSdpInfeasibleNonInteriorPrecise_iff.mp h with ⟨hX, hS, hXmin, hSmin, -, -, -⟩
  have shift_psd : ∀ {M : Matrix n n ℝ} (hM : M.IsSymm), -ε ≤ hM.minEigenvalue →
      (M + ε • 1).PosSemidef := fun {M} hM hMmin ↦ by
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (hM.add (isSymm_one.smul ε))) fun v ↦ ?_
    rw [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    have hv : 0 ≤ dotProduct v v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
    have hlo := hM.minEigenvalue_mul_dotProduct_le v
    nlinarith
  have hX1 := shift_psd hX hXmin
  have hS1 := shift_psd hS hSmin
  exact ⟨hX1, hS1, hX1.trace_mul_nonneg hS1⟩

/-- At `ε = 0`, `IsSdpInfeasibleNonInteriorPrecise` characterizes exact primal and dual feasible
solutions with zero trace inner product `(X * S).trace = 0`. -/
theorem isSdpInfeasibleNonInteriorPrecise_zero_iff {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C : Matrix n n ℝ} {X : Matrix n n ℝ} {y : m → ℝ} {S : Matrix n n ℝ} :
    IsSdpInfeasibleNonInteriorPrecise A b C 0 X y S ↔
      IsSdpPrimalFeasible A b X ∧ IsSdoDualFeasible A C y S ∧ (X * S).trace = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hXp, hyS, htr0⟩ ↦ ?_⟩
  · rcases isSdpInfeasibleNonInteriorPrecise_iff.mp h with
      ⟨hX, hS, hXmin, hSmin, hSeq, hb, hXS⟩
    rw [neg_zero] at hXmin hSmin
    have hXpsd := posSemidef_of_minEigenvalue_nonneg hX hXmin
    have hSpsd := posSemidef_of_minEigenvalue_nonneg hS hSmin
    have hAx : ∀ i : m, (A i * X).trace = b i := fun i ↦ by
      have hi := abs_nonpos_iff.mp (hb i)
      rw [sdpPrimalResidual_apply] at hi
      linarith
    exact ⟨isSdpPrimalFeasible_iff.mpr ⟨hXpsd, hAx⟩, isSdoDualFeasible_iff.mpr ⟨hSeq, hSpsd⟩,
      le_antisymm hXS (hXpsd.trace_mul_nonneg hSpsd)⟩
  · rcases isSdpPrimalFeasible_iff.mp hXp with ⟨hXpsd, hAx⟩
    rcases isSdoDualFeasible_iff.mp hyS with ⟨hSeq, hSpsd⟩
    refine isSdpInfeasibleNonInteriorPrecise_iff.mpr
      ⟨hXpsd.isHermitian.isSymm, hSpsd.isHermitian.isSymm, ?_, ?_, hSeq, ?_, htr0.le⟩
    · simpa using hXpsd.minEigenvalue_nonneg
    · simpa using hSpsd.minEigenvalue_nonneg
    · intro i; simp [sdpPrimalResidual_apply, hAx i]

/-- Every `0`-precise infeasible non-interior solution satisfies exact complementary slackness
`X * S = 0` and `S * X = 0`, zero duality gap `sdpPrimalObj C X = sdpDualObj b y`, primal
optimality `IsSdoPrimalOptimal A b C X`, and dual optimality `IsSdoDualOptimal A b C y S`. -/
theorem optimal_of_isSdpInfeasibleNonInteriorPrecise_zero {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C : Matrix n n ℝ} {X : Matrix n n ℝ} {y : m → ℝ} {S : Matrix n n ℝ}
    (h : IsSdpInfeasibleNonInteriorPrecise A b C 0 X y S) :
    X * S = 0 ∧ S * X = 0 ∧ sdpPrimalObj C X = sdpDualObj b y ∧
      IsSdoPrimalOptimal A b C X ∧ IsSdoDualOptimal A b C y S := by
  obtain ⟨hXp, hyS, htr0⟩ := isSdpInfeasibleNonInteriorPrecise_zero_iff.mp h
  have hcomm0 : X * S = 0 ∧ S * X = 0 :=
    (sdo_complementary_slackness_iff (isSdpPrimalFeasible_iff.mp hXp).1
      (isSdoDualFeasible_iff.mp hyS).2).mp htr0
  have hgap0 : sdpPrimalObj C X = sdpDualObj b y := (sdo_zero_gap_iff hXp hyS).mpr hcomm0
  obtain ⟨hP_opt, hD_opt⟩ := sdo_optimal_of_zero_gap hXp hyS hgap0
  exact ⟨hcomm0.1, hcomm0.2, hgap0, hP_opt, hD_opt⟩

end Core

section RefiningPrimal
variable {n m : Type*} [Fintype n]

/-- Primal objective `η * (S * XBar).trace` of the infeasible non-interior refining problem
`(\bar{P})`. -/
def irInRefiningPrimalObj (S : Matrix n n ℝ) (η : ℝ) (XBar : Matrix n n ℝ) : ℝ :=
  η * (S * XBar).trace

lemma irInRefiningPrimalObj_def (S : Matrix n n ℝ) (η : ℝ) (XBar : Matrix n n ℝ) :
    irInRefiningPrimalObj S η XBar = η * (S * XBar).trace := by rfl

@[simp, grind =]
lemma irInRefiningPrimalObj_zero_right (S : Matrix n n ℝ) (η : ℝ) :
    irInRefiningPrimalObj S η 0 = 0 := by
  simp [irInRefiningPrimalObj_def]

/-- Primal feasibility of `XBar` for the infeasible refining problem `(\bar{P})` (shared by both
non-interior and interior infeasible IR): `(A i * XBar).trace = η * sdpPrimalResidual A b X i` for
all `i` and `(XBar + η • X).PosSemidef`. -/
def IsIrInRefiningPrimalFeasible (A : m → Matrix n n ℝ) (b : m → ℝ) (X : Matrix n n ℝ)
    (η : ℝ) (XBar : Matrix n n ℝ) : Prop :=
  (∀ i : m, (A i * XBar).trace = η * sdpPrimalResidual A b X i) ∧ (XBar + η • X).PosSemidef

lemma isIrInRefiningPrimalFeasible_def (A : m → Matrix n n ℝ) (b : m → ℝ) (X : Matrix n n ℝ)
    (η : ℝ) (XBar : Matrix n n ℝ) :
    IsIrInRefiningPrimalFeasible A b X η XBar =
      ((∀ i : m, (A i * XBar).trace = η * sdpPrimalResidual A b X i) ∧
        (XBar + η • X).PosSemidef) := by rfl

@[simp, grind =]
lemma isIrInRefiningPrimalFeasible_iff {A : m → Matrix n n ℝ} {b : m → ℝ} {X : Matrix n n ℝ}
    {η : ℝ} {XBar : Matrix n n ℝ} :
    IsIrInRefiningPrimalFeasible A b X η XBar ↔
      (∀ i : m, (A i * XBar).trace = η * sdpPrimalResidual A b X i) ∧
        (XBar + η • X).PosSemidef := by rfl

/-- Standard-form reformulation of `(\bar{P})` via the shifted primal variable
`XHat = XBar + η • X`. -/
theorem isIrInRefiningPrimalFeasible_iff_isSdpPrimalFeasible {A : m → Matrix n n ℝ} {b : m → ℝ}
    {X : Matrix n n ℝ} {η : ℝ} {XBar : Matrix n n ℝ} :
    IsIrInRefiningPrimalFeasible A b X η XBar ↔
      IsSdpPrimalFeasible A (η • b) (XBar + η • X) := by
  rw [isIrInRefiningPrimalFeasible_iff, isSdpPrimalFeasible_iff, and_comm]
  refine and_congr_right' (forall_congr' fun i ↦ ?_)
  simp only [sdpPrimalResidual_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_add, Matrix.trace_add,
    Matrix.mul_smul, Matrix.trace_smul]
  constructor <;> intro h <;> linarith

end RefiningPrimal

section RefiningDual
variable {n m : Type*} [Fintype n] [Fintype m]

/-- Dual objective `η * sdpDualObj (sdpPrimalResidual A b X) yBar - η * (X * SBar).trace` of the
infeasible non-interior refining dual `(\bar{D})`. -/
def irInRefiningDualObj (A : m → Matrix n n ℝ) (b : m → ℝ) (X : Matrix n n ℝ) (η : ℝ)
    (yBar : m → ℝ) (SBar : Matrix n n ℝ) : ℝ :=
  η * sdpDualObj (sdpPrimalResidual A b X) yBar - η * (X * SBar).trace

lemma irInRefiningDualObj_def (A : m → Matrix n n ℝ) (b : m → ℝ) (X : Matrix n n ℝ) (η : ℝ)
    (yBar : m → ℝ) (SBar : Matrix n n ℝ) :
    irInRefiningDualObj A b X η yBar SBar =
      η * sdpDualObj (sdpPrimalResidual A b X) yBar - η * (X * SBar).trace := by rfl

@[simp, grind =]
lemma irInRefiningDualObj_zero (A : m → Matrix n n ℝ) (b : m → ℝ) (X : Matrix n n ℝ) (η : ℝ) :
    irInRefiningDualObj A b X η 0 0 = 0 := by
  simp [irInRefiningDualObj_def]

omit [Fintype n] in
/-- Dual feasibility of `(yBar, SBar)` for the infeasible non-interior refining dual `(\bar{D})`:
`(∑ i, yBar i • A i) + SBar = η • S` and `SBar.PosSemidef`. -/
def IsIrInRefiningDualFeasible (A : m → Matrix n n ℝ) (S : Matrix n n ℝ) (η : ℝ)
    (yBar : m → ℝ) (SBar : Matrix n n ℝ) : Prop :=
  (∑ i : m, yBar i • A i) + SBar = η • S ∧ SBar.PosSemidef

omit [Fintype n] in
lemma isIrInRefiningDualFeasible_def (A : m → Matrix n n ℝ) (S : Matrix n n ℝ) (η : ℝ)
    (yBar : m → ℝ) (SBar : Matrix n n ℝ) :
    IsIrInRefiningDualFeasible A S η yBar SBar =
      ((∑ i : m, yBar i • A i) + SBar = η • S ∧ SBar.PosSemidef) := by rfl

omit [Fintype n] in
@[simp, grind =]
lemma isIrInRefiningDualFeasible_iff {A : m → Matrix n n ℝ} {S : Matrix n n ℝ} {η : ℝ}
    {yBar : m → ℝ} {SBar : Matrix n n ℝ} :
    IsIrInRefiningDualFeasible A S η yBar SBar ↔
      (∑ i : m, yBar i • A i) + SBar = η • S ∧ SBar.PosSemidef := by rfl

/-- Exact complementarity and duality-gap identity for `(\bar{P})`–`(\bar{D})`:
`irInRefiningPrimalObj S η XBar - irInRefiningDualObj A b X η yBar SBar` equals
`((XBar + η • X) * SBar).trace`. -/
theorem irInRefining_duality_gap_eq {A : m → Matrix n n ℝ} {b : m → ℝ}
    {X S XBar SBar : Matrix n n ℝ} {η : ℝ} {yBar : m → ℝ}
    (hP : ∀ i : m, (A i * XBar).trace = η * sdpPrimalResidual A b X i)
    (hD : (∑ i : m, yBar i • A i) + SBar = η • S) :
    irInRefiningPrimalObj S η XBar - irInRefiningDualObj A b X η yBar SBar =
      ((XBar + η • X) * SBar).trace := by
  have hSbar : SBar = η • S - ∑ i : m, yBar i • A i := eq_sub_of_add_eq' hD
  have hsum : η * sdpDualObj (sdpPrimalResidual A b X) yBar =
      ((∑ i : m, yBar i • A i) * XBar).trace := by
    rw [sdpDualObj_def, Finset.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc, hP i, mul_comm]
  have hXBarSBar : (XBar * SBar).trace =
      η * (S * XBar).trace - ((∑ i : m, yBar i • A i) * XBar).trace := by
    rw [hSbar, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_mul_comm XBar S, Matrix.mul_sum, Matrix.trace_sum]
    congr 1
    rw [Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_mul_comm]
  rw [irInRefiningPrimalObj_def, irInRefiningDualObj_def, Matrix.add_mul, Matrix.trace_add,
    hXBarSBar, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  linarith

/-- Weak duality for the infeasible non-interior refining pair `(\bar{P})`–`(\bar{D})`. -/
theorem irInRefining_weak_duality {A : m → Matrix n n ℝ} {b : m → ℝ}
    {X S XBar SBar : Matrix n n ℝ} {η : ℝ} {yBar : m → ℝ}
    (hP : IsIrInRefiningPrimalFeasible A b X η XBar)
    (hD : IsIrInRefiningDualFeasible A S η yBar SBar) :
    irInRefiningDualObj A b X η yBar SBar ≤ irInRefiningPrimalObj S η XBar := by
  rcases isIrInRefiningPrimalFeasible_iff.mp hP with ⟨hP1, hP2⟩
  rcases isIrInRefiningDualFeasible_iff.mp hD with ⟨hD1, hD2⟩
  have hnn : 0 ≤ ((XBar + η • X) * SBar).trace := hP2.trace_mul_nonneg hD2
  linarith [irInRefining_duality_gap_eq hP1 hD1]

/-- An `ε`-precise infeasible non-interior solution `(XBar, yBar, SBar)` to the refining pair
`(\bar{P})`–`(\bar{D})`. -/
def IsIrInRefiningPrecise (A : m → Matrix n n ℝ) (b : m → ℝ) (X S : Matrix n n ℝ) (η ε : ℝ)
    (XBar : Matrix n n ℝ) (yBar : m → ℝ) (SBar : Matrix n n ℝ) : Prop :=
  ∃ (hXhat : (XBar + η • X).IsSymm) (hSbar : SBar.IsSymm),
    -ε ≤ hXhat.minEigenvalue ∧ -ε ≤ hSbar.minEigenvalue ∧
    SBar = sdoDualSlack A (η • S) yBar ∧
    (∀ i : m, |η * sdpPrimalResidual A b X i - (A i * XBar).trace| ≤ ε) ∧
    ((XBar + η • X) * SBar).trace ≤ ε

lemma isIrInRefiningPrecise_def (A : m → Matrix n n ℝ) (b : m → ℝ) (X S : Matrix n n ℝ)
    (η ε : ℝ) (XBar : Matrix n n ℝ) (yBar : m → ℝ) (SBar : Matrix n n ℝ) :
    IsIrInRefiningPrecise A b X S η ε XBar yBar SBar =
      ∃ (hXhat : (XBar + η • X).IsSymm) (hSbar : SBar.IsSymm),
        -ε ≤ hXhat.minEigenvalue ∧ -ε ≤ hSbar.minEigenvalue ∧
        SBar = sdoDualSlack A (η • S) yBar ∧
        (∀ i : m, |η * sdpPrimalResidual A b X i - (A i * XBar).trace| ≤ ε) ∧
        ((XBar + η • X) * SBar).trace ≤ ε := by rfl

@[simp, grind =]
lemma isIrInRefiningPrecise_iff {A : m → Matrix n n ℝ} {b : m → ℝ} {X S : Matrix n n ℝ}
    {η ε : ℝ} {XBar : Matrix n n ℝ} {yBar : m → ℝ} {SBar : Matrix n n ℝ} :
    IsIrInRefiningPrecise A b X S η ε XBar yBar SBar ↔
      ∃ (hXhat : (XBar + η • X).IsSymm) (hSbar : SBar.IsSymm),
        -ε ≤ hXhat.minEigenvalue ∧ -ε ≤ hSbar.minEigenvalue ∧
        SBar = sdoDualSlack A (η • S) yBar ∧
        (∀ i : m, |η * sdpPrimalResidual A b X i - (A i * XBar).trace| ≤ ε) ∧
        ((XBar + η • X) * SBar).trace ≤ ε := by rfl

/-- Exact equivalence between `IsIrInRefiningPrecise` for `(XBar, yBar, SBar)` and membership of
the shifted standard-form triple `(XBar + η • X, yBar, SBar)` in
`\mathcal{PD}_\epsilon^{\mathrm{IN}}` for `(A, η • b, η • S)`. -/
theorem isIrInRefiningPrecise_iff_isSdpInfeasibleNonInteriorPrecise {A : m → Matrix n n ℝ}
    {b : m → ℝ} {X S : Matrix n n ℝ} {η ε : ℝ} {XBar : Matrix n n ℝ} {yBar : m → ℝ}
    {SBar : Matrix n n ℝ} :
    IsIrInRefiningPrecise A b X S η ε XBar yBar SBar ↔
      IsSdpInfeasibleNonInteriorPrecise A (η • b) (η • S) ε (XBar + η • X) yBar SBar := by
  rw [isIrInRefiningPrecise_iff, isSdpInfeasibleNonInteriorPrecise_iff]
  refine exists_congr fun _ ↦ exists_congr fun _ ↦
    and_congr_right' (and_congr_right' (and_congr_right' (and_congr_left' ?_)))
  refine forall_congr' fun i ↦ ?_
  have hid : η * sdpPrimalResidual A b X i - (A i * XBar).trace =
      sdpPrimalResidual A (η • b) (XBar + η • X) i := by
    simp only [sdpPrimalResidual_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_add,
      Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul]
    ring
  rw [hid]

/-- **Infeasible non-interior iterative refinement step**: if `(XBar, yBar, SBar)` is an
`ε`-precise solution to the refining problem at scaling `1 ≤ η` (with `S = sdoDualSlack A C y`),
then the updated triple `(X + η⁻¹ • XBar, y + η⁻¹ • yBar, sdoDualSlack A C (y + η⁻¹ • yBar))`
belongs to `\mathcal{PD}_{\epsilon / \eta}^{\mathrm{IN}}` for `(A, b, C)` and satisfies quadratic
complementarity reduction
`((X + η⁻¹ • XBar) * sdoDualSlack A C (y + η⁻¹ • yBar)).trace ≤ ε / η ^ 2`. -/
theorem isSdpInfeasibleNonInteriorPrecise_update {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C X S XBar SBar : Matrix n n ℝ} {y yBar : m → ℝ} {η ε : ℝ}
    (hS_def : S = sdoDualSlack A C y) (hη : 1 ≤ η)
    (href : IsIrInRefiningPrecise A b X S η ε XBar yBar SBar) :
    IsSdpInfeasibleNonInteriorPrecise A b C (ε / η)
      (X + η⁻¹ • XBar) (y + η⁻¹ • yBar) (sdoDualSlack A C (y + η⁻¹ • yBar)) ∧
      ((X + η⁻¹ • XBar) * sdoDualSlack A C (y + η⁻¹ • yBar)).trace ≤ ε / η ^ 2 := by
  have hε0 : 0 ≤ ε := nonneg_of_isSdpInfeasibleNonInteriorPrecise
    (isIrInRefiningPrecise_iff_isSdpInfeasibleNonInteriorPrecise.mp href)
  have hη_pos : 0 < η := lt_of_lt_of_le zero_lt_one hη
  have hη_inv_nn : 0 ≤ η⁻¹ := inv_nonneg.mpr hη_pos.le
  rcases isIrInRefiningPrecise_iff.mp href with
    ⟨hXhat, hSbar, hXhat_min, hSbar_min, hSbar_eq, hb_res, hXS_res⟩
  have hXnew_eq : X + η⁻¹ • XBar = η⁻¹ • (XBar + η • X) := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hη_pos.ne', one_smul, add_comm]
  have hSnew_eq : sdoDualSlack A C (y + η⁻¹ • yBar) = η⁻¹ • SBar := by
    rw [sdoDualSlack_add, ← hS_def, hSbar_eq, sdoDualSlack_def]
    ext j k
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply]
    have hsum : ∑ x : m, η⁻¹ * yBar x * A x j k = η⁻¹ * ∑ x : m, yBar x * A x j k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsum]
    field_simp [hη_pos.ne']
  have hXnew_symm : (X + η⁻¹ • XBar).IsSymm := hXnew_eq ▸ hXhat.smul η⁻¹
  have hSnew_symm : (sdoDualSlack A C (y + η⁻¹ • yBar)).IsSymm := hSnew_eq ▸ hSbar.smul η⁻¹
  have hXnew_min : -(ε / η) ≤ hXnew_symm.minEigenvalue := by
    have hcongr : hXnew_symm.minEigenvalue = (hXhat.smul η⁻¹).minEigenvalue := by
      revert hXnew_symm; rw [hXnew_eq]; intro _; rfl
    rw [hcongr, minEigenvalue_smul_of_nonneg hXhat hη_inv_nn, div_eq_inv_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left hXhat_min hη_inv_nn
  have hSnew_min : -(ε / η) ≤ hSnew_symm.minEigenvalue := by
    have hcongr : hSnew_symm.minEigenvalue = (hSbar.smul η⁻¹).minEigenvalue := by
      revert hSnew_symm; rw [hSnew_eq]; intro _; rfl
    rw [hcongr, minEigenvalue_smul_of_nonneg hSbar hη_inv_nn, div_eq_inv_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left hSbar_min hη_inv_nn
  have hb_new : ∀ i : m, |sdpPrimalResidual A b (X + η⁻¹ • XBar) i| ≤ ε / η := fun i ↦ by
    rw [sdpPrimalResidual_add_inv_smul A b X XBar hη_pos.ne' i, abs_mul, abs_of_nonneg hη_inv_nn,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hb_res i) hη_inv_nn
  have hXS_sq : ((X + η⁻¹ • XBar) * sdoDualSlack A C (y + η⁻¹ • yBar)).trace ≤ ε / η ^ 2 := by
    rw [hXnew_eq, hSnew_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, div_eq_inv_mul, ← inv_pow]
    exact mul_le_mul_of_nonneg_left hXS_res (pow_nonneg hη_inv_nn 2)
  have hsq_le : ε / η ^ 2 ≤ ε / η := div_le_div_of_nonneg_left hε0 hη_pos (by nlinarith)
  exact ⟨isSdpInfeasibleNonInteriorPrecise_iff.mpr
    ⟨hXnew_symm, hSnew_symm, hXnew_min, hSnew_min, rfl, hb_new, hXS_sq.trans hsq_le⟩, hXS_sq⟩

/-- Standard-form shifted formulation of `isSdpInfeasibleNonInteriorPrecise_update` when
`(XBar + η • X, yBar, SBar) ∈ \mathcal{PD}_\epsilon^{\mathrm{IN}}(A, η • b, η • S)`. -/
theorem isSdpInfeasibleNonInteriorPrecise_update_of_shifted {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C X S XBar SBar : Matrix n n ℝ} {y yBar : m → ℝ} {η ε : ℝ}
    (hS_def : S = sdoDualSlack A C y) (hη : 1 ≤ η)
    (href : IsSdpInfeasibleNonInteriorPrecise A (η • b) (η • S) ε (XBar + η • X) yBar SBar) :
    IsSdpInfeasibleNonInteriorPrecise A b C (ε / η)
      (X + η⁻¹ • XBar) (y + η⁻¹ • yBar) (sdoDualSlack A C (y + η⁻¹ • yBar)) ∧
      ((X + η⁻¹ • XBar) * sdoDualSlack A C (y + η⁻¹ • yBar)).trace ≤ ε / η ^ 2 :=
  isSdpInfeasibleNonInteriorPrecise_update hS_def hη
    (isIrInRefiningPrecise_iff_isSdpInfeasibleNonInteriorPrecise.mpr href)

/-- Combined primal, complementarity, and minimum-eigenvalue residual `r` of the infeasible
non-interior iterative refinement method. -/
noncomputable def infeasibleNonInteriorResidual (A : m → Matrix n n ℝ) (b : m → ℝ)
    (X S : Matrix n n ℝ) (hX : X.IsSymm) (hS : S.IsSymm) : ℝ :=
  max (max (sdpPrimalResidualSup A b X) ((X * S).trace))
    (max (max (-hX.minEigenvalue) 0) (max (-hS.minEigenvalue) 0))

lemma infeasibleNonInteriorResidual_def (A : m → Matrix n n ℝ) (b : m → ℝ)
    (X S : Matrix n n ℝ) (hX : X.IsSymm) (hS : S.IsSymm) :
    infeasibleNonInteriorResidual A b X S hX hS =
      max (max (sdpPrimalResidualSup A b X) ((X * S).trace))
        (max (max (-hX.minEigenvalue) 0) (max (-hS.minEigenvalue) 0)) := by rfl

/-- `infeasibleNonInteriorResidual` is always nonnegative. -/
theorem infeasibleNonInteriorResidual_nonneg (A : m → Matrix n n ℝ) (b : m → ℝ)
    (X S : Matrix n n ℝ) (hX : X.IsSymm) (hS : S.IsSymm) :
    0 ≤ infeasibleNonInteriorResidual A b X S hX hS := by
  rw [infeasibleNonInteriorResidual_def]
  exact le_trans (le_max_right _ 0) (le_trans (le_max_left _ _) (le_max_right _ _))

/-- Exact residual characterization of `IsSdpInfeasibleNonInteriorPrecise`:
`(X, y, S) ∈ \mathcal{PD}_r^{\mathrm{IN}}` iff `X` and `S` are symmetric,
`S = sdoDualSlack A C y`, and `infeasibleNonInteriorResidual A b X S hX hS ≤ r`. -/
theorem isSdpInfeasibleNonInteriorPrecise_iff_residual {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C X S : Matrix n n ℝ} {y : m → ℝ} {r : ℝ} :
    IsSdpInfeasibleNonInteriorPrecise A b C r X y S ↔
      ∃ (hX : X.IsSymm) (hS : S.IsSymm),
        S = sdoDualSlack A C y ∧ infeasibleNonInteriorResidual A b X S hX hS ≤ r := by
  refine ⟨fun h ↦ ?_, fun ⟨hX, hS, hSeq, hr⟩ ↦ ?_⟩
  · have hr0 : 0 ≤ r := nonneg_of_isSdpInfeasibleNonInteriorPrecise h
    rcases isSdpInfeasibleNonInteriorPrecise_iff.mp h with ⟨hX, hS, hXmin, hSmin, hSeq, hb, hXS⟩
    refine ⟨hX, hS, hSeq, ?_⟩
    rw [infeasibleNonInteriorResidual_def, max_le_iff, max_le_iff, max_le_iff, max_le_iff,
      max_le_iff, sdpPrimalResidualSup_le_iff hr0]
    exact ⟨⟨hb, hXS⟩, ⟨by linarith, hr0⟩, by linarith, hr0⟩
  · have hr0 : 0 ≤ r := (infeasibleNonInteriorResidual_nonneg A b X S hX hS).trans hr
    rw [infeasibleNonInteriorResidual_def, max_le_iff, max_le_iff, max_le_iff, max_le_iff,
      max_le_iff, sdpPrimalResidualSup_le_iff hr0] at hr
    rcases hr with ⟨⟨hb, hXS⟩, ⟨hXmin, -⟩, hSmin, -⟩
    exact isSdpInfeasibleNonInteriorPrecise_iff.mpr ⟨hX, hS, by linarith, by linarith, hSeq, hb,
      hXS⟩

end RefiningDual

/-! ### 3. Premature-Stopping Counterexample and `Fin 2` Separation Witness -/

/-- **Premature-termination counterexample on `Fin 2`** for the literal `X^{(k)} • S^{(k)} > ε̃`
stopping test in the infeasible non-interior IR loop: for every `0 < ε̃ < ε`, there exist a
strictly primal–dual feasible `2 × 2` SDO `(A, b, C)` (with strictly interior witness
`(X₀, y₀, S₀)`) and an initial `ε`-precise iterate `(X₁, y₁, S₁)` in
`\mathcal{PD}_\epsilon^{\mathrm{IN}}` such that `(X₁ * S₁).trace ≤ ε̃` (terminating the unedited
loop immediately), yet `(X₁, y₁, S₁)` lies outside `\mathcal{PD}_{\tilde{\epsilon}}^{\mathrm{IN}}`
while `infeasibleNonInteriorResidual > ε̃`. -/
theorem exists_alg_ir_in_premature_stop_fin_two {εTilde ε : ℝ}
    (hεTilde : 0 < εTilde) (hεlt : εTilde < ε) :
    ∃ (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 1 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
      (X₀ : Matrix (Fin 2) (Fin 2) ℝ) (y₀ : Fin 1 → ℝ) (S₀ : Matrix (Fin 2) (Fin 2) ℝ)
      (X₁ : Matrix (Fin 2) (Fin 2) ℝ) (y₁ : Fin 1 → ℝ) (S₁ : Matrix (Fin 2) (Fin 2) ℝ)
      (hX₁ : X₁.IsSymm) (hS₁ : S₁.IsSymm),
      (∀ i, (A i).IsSymm) ∧ C.IsSymm ∧
      IsSdoPrimalInterior A b X₀ ∧ IsSdoDualInterior A C y₀ S₀ ∧
      IsSdpInfeasibleNonInteriorPrecise A b C ε X₁ y₁ S₁ ∧
      ¬ ((X₁ * S₁).trace > εTilde) ∧
      ¬ IsSdpInfeasibleNonInteriorPrecise A b C εTilde X₁ y₁ S₁ ∧
      infeasibleNonInteriorResidual A b X₁ S₁ hX₁ hS₁ > εTilde := by
  have hε0 : 0 < ε := hεTilde.trans hεlt
  let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let b : Fin 1 → ℝ := fun _ ↦ ε
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  let X₀ : Matrix (Fin 2) (Fin 2) ℝ := (ε / 2) • 1
  let y₀ : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  let X₁ : Matrix (Fin 2) (Fin 2) ℝ := 0
  let y₁ : Fin 1 → ℝ := 0
  let S₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hX₁ : X₁.IsSymm := isSymm_zero
  have hS₁ : S₁.IsSymm := isSymm_one
  have htr_one : ((1 : Matrix (Fin 2) (Fin 2) ℝ)).trace = 2 := by simp [Matrix.trace]
  have hX₀_int : IsSdoPrimalInterior A b X₀ := by
    refine isSdoPrimalInterior_iff.mpr ⟨PosDef.one.smul (half_pos hε0), fun i ↦ ?_⟩
    fin_cases i
    simp [A, b, X₀, htr_one]
  have hyS₀_int : IsSdoDualInterior A C y₀ S₀ := by
    refine isSdoDualInterior_iff.mpr ⟨?_, PosDef.one.smul (by positivity)⟩
    ext j k
    fin_cases j <;> fin_cases k <;> simp [S₀, C, y₀, A, sdoDualSlack_apply] <;> norm_num
  have hprec : IsSdpInfeasibleNonInteriorPrecise A b C ε X₁ y₁ S₁ := by
    refine isSdpInfeasibleNonInteriorPrecise_iff.mpr ⟨hX₁, hS₁, ?_, ?_, ?_, ?_, ?_⟩
    · have h0 : hX₁.minEigenvalue = 0 := by
        simpa using minEigenvalue_smul_of_nonneg hX₁ (c := 0) le_rfl
      linarith
    · linarith [(PosDef.one (n := Fin 2) (R := ℝ)).isSymm_minEigenvalue_pos]
    · simp [S₁, C, y₁]
    · intro i; fin_cases i; simp [sdpPrimalResidual_apply, b, A, X₁, abs_of_pos hε0]
    · simp [X₁, hε0.le]
  have hnot_prec : ¬ IsSdpInfeasibleNonInteriorPrecise A b C εTilde X₁ y₁ S₁ := by
    intro hbad
    rcases isSdpInfeasibleNonInteriorPrecise_iff.mp hbad with ⟨-, -, -, -, -, hb, -⟩
    have h0 := hb 0
    simp only [sdpPrimalResidual_apply, b, A, X₁, Matrix.mul_zero, Matrix.trace_zero, sub_zero,
      abs_of_pos hε0] at h0
    linarith
  have hres_gt : infeasibleNonInteriorResidual A b X₁ S₁ hX₁ hS₁ > εTilde := by
    by_contra! hle
    exact hnot_prec (isSdpInfeasibleNonInteriorPrecise_iff_residual.mpr ⟨hX₁, hS₁,
      by simp [S₁, C, y₁], hle⟩)
  exact ⟨A, b, C, X₀, y₀, S₀, X₁, y₁, S₁, hX₁, hS₁, fun _ ↦ isSymm_one, isSymm_one,
    hX₀_int, hyS₀_int, hprec, by simp [X₁, hεTilde.le], hnot_prec, hres_gt⟩

/-- Non-vacuity and sharpness witness on `Fin 2` for `IsSdpInfeasibleNonInteriorPrecise`: produces
an SDO `(A, b, C)` with a `(1 / 2)`-precise non-interior iterate whose primal matrix `X` has
strictly negative minimum eigenvalue `-1 / 2` (so `¬ X.PosSemidef`) and therefore violates
tolerance `ε = 1 / 4`. -/
theorem exists_isSdpInfeasibleNonInteriorPrecise_pos_neg_fin_two :
    ∃ (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 1 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
      (X S : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 1 → ℝ),
      S = sdoDualSlack A C y ∧
      IsSdpInfeasibleNonInteriorPrecise A b C (1 / 2) X y S ∧
      ¬ X.PosSemidef ∧
      ¬ IsSdpInfeasibleNonInteriorPrecise A b C (1 / 4) X y S := by
  let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let b : Fin 1 → ℝ := fun _ ↦ -1
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  let X : Matrix (Fin 2) (Fin 2) ℝ := (-1 / 2 : ℝ) • 1
  let y : Fin 1 → ℝ := fun _ ↦ 1
  let S : Matrix (Fin 2) (Fin 2) ℝ := 0
  have hSeq : S = sdoDualSlack A C y := by
    ext j k; fin_cases j <;> fin_cases k <;> simp [S, C, y, A, sdoDualSlack_apply]
  have hXsymm : X.IsSymm := isSymm_one.smul _
  have hSsymm : S.IsSymm := isSymm_zero
  have hXmin : hXsymm.minEigenvalue = -1 / 2 := by
    obtain ⟨v, hv1, heig⟩ := hXsymm.exists_unit_eigenvector_minEigenvalue
    have hdot := congrArg (dotProduct v) heig
    simpa [X, smul_mulVec, one_mulVec, dotProduct_smul, hv1] using hdot.symm
  have hSmin : hSsymm.minEigenvalue = 0 := by
    simpa [S] using minEigenvalue_smul_of_nonneg hSsymm (c := 0) le_rfl
  have htr_one : ((1 : Matrix (Fin 2) (Fin 2) ℝ)).trace = 2 := by simp [Matrix.trace]
  have hprec : IsSdpInfeasibleNonInteriorPrecise A b C (1 / 2) X y S := by
    refine isSdpInfeasibleNonInteriorPrecise_iff.mpr
      ⟨hXsymm, hSsymm, by linarith, by linarith, hSeq, fun i ↦ ?_, by simp [S]⟩
    fin_cases i
    simp [sdpPrimalResidual_apply, A, b, X, htr_one]
  have hnot_psd : ¬ X.PosSemidef := fun hpsd ↦ by
    have hge : 0 ≤ hXsymm.minEigenvalue := by simpa using hpsd.minEigenvalue_nonneg
    linarith
  have hnot_quarter : ¬ IsSdpInfeasibleNonInteriorPrecise A b C (1 / 4) X y S := by
    intro hbad
    rcases isSdpInfeasibleNonInteriorPrecise_iff.mp hbad with ⟨hX', -, hX'min, -, -, -, -⟩
    have heq : hX'.minEigenvalue = hXsymm.minEigenvalue := rfl
    linarith
  exact ⟨A, b, C, X, S, y, hSeq, hprec, hnot_psd, hnot_quarter⟩

end InfeasibleNonInterior

end Papers.arxiv_2312_11253
