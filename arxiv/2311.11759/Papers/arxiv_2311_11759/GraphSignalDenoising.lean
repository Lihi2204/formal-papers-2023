module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong-Min Shin, Won-Yong Shin, "Unveiling
   the Unseen Potential of Graph Learning through MLPs: Effective Graph Learners Using
   Propagation-Embracing MLPs", arXiv:2311.11759 (v1), https://arxiv.org/abs/2311.11759v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11759.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith

/-!
# Graph Signal Denoising Characterization of PPNP and InvKD

Formalization of Section 6.2 (`Graph Smoothing Point of View of I&D`) and Theorem 1
(`\label{theorem:originalgraphsignaldenoising}`,
Equation `\label{ep:graphsignaldenoisingobjective}`) of Yong-Min Shin and Won-Yong Shin,
*Unveiling the Unseen Potential of Graph Learning through MLPs: Effective Graph Learners Using
Propagation-Embracing MLPs* (`arXiv:2311.11759v1`), built on Mathlib's canonical Frobenius matrix
norm (`Matrix.Norms.Frobenius`) and `PaperLib`'s normalized graph Laplacian
`SimpleGraph.normLapMatrix`, under standard Lean axioms.

Given a finite simple graph `G : SimpleGraph V`, a propagation parameter `γ ∈ [0, 1)`, and a noisy
multi-channel vertex signal `S : Matrix V Y ℝ`, the graph signal denoising (GSD) objective is

$$\mathcal{L}_{\mathrm{GSD}}(F) = \|F - S\|_F^2
  + \left(\frac{1}{1 - \gamma} - 1\right) \mathrm{tr}(F^\top L F),$$

where `L = G.normLapMatrix = I - G.normSymmAdjMatrix` is the symmetric normalized graph Laplacian.
Completing the matrix quadratic form around `ppnpProp G γ S = (1 - γ)(I - γ \tilde{A})⁻¹ S` yields
the exact identity

$$\mathcal{L}_{\mathrm{GSD}}(F) - \mathcal{L}_{\mathrm{GSD}}(\Pi_{\mathrm{PPR}}(S; \tilde{A}))
  = \mathrm{tr}\!\left((F - \Pi_{\mathrm{PPR}}(S; \tilde{A}))^\top
    \left(I + \left(\frac{1}{1 - \gamma} - 1\right) L\right)
    (F - \Pi_{\mathrm{PPR}}(S; \tilde{A}))\right),$$

establishing that `ppnpProp G γ S` is the unique global minimizer of `gsdObjective G γ S`.

## Main declarations

- `Papers.arxiv_2311_11759.frobenius_norm_sq_eq_sum`,
  `Papers.arxiv_2311_11759.frobenius_norm_sq_eq_trace`: sum-of-squares and trace identities
  `‖M‖ ^ 2 = ∑ i, ∑ c, (M i c) ^ 2 = Matrix.trace (Mᵀ * M)` for Mathlib's Frobenius matrix norm.
- `Papers.arxiv_2311_11759.trace_transpose_mul_posDef_mul_nonneg`,
  `Papers.arxiv_2311_11759.trace_transpose_mul_posDef_mul_eq_zero_iff`: nonnegativity and
  definiteness of `Matrix.trace (Eᵀ * M * E)` for positive-definite `M`.
- `Papers.arxiv_2311_11759.gsdRegWeight_nonneg`, `posDef_one_add_gsdRegWeight_smul_normLap`,
  `one_sub_smul_normAdj_eq`, `posDef_one_sub_smul_normAdj`, `isUnit_one_sub_smul_normAdj`,
  `gsdSystemMatrix_mul_ppnpProp`: positive definiteness, invertibility, and linear optimality
  system `(I + (1 / (1 - γ) - 1) L) \Pi_{\mathrm{PPR}}(S; \tilde{A}) = S`.
- `Papers.arxiv_2311_11759.gsdObjective`: graph signal denoising objective
  `\mathcal{L}_{\mathrm{GSD}}`.
- `Papers.arxiv_2311_11759.gsdObjective_sub_min`: exact quadratic completion-of-squares identity
  around `ppnpProp G γ S`.
- `Papers.arxiv_2311_11759.ppnpProp_minimizes_gsdObjective`,
  `ppnpProp_unique_minimizer_gsdObjective`, `setOf_isMin_gsdObjective`: global optimality,
  uniqueness, and argmin-singleton characterization of `ppnpProp G γ S`.
- `Papers.arxiv_2311_11759.trace_normLap_eq_half_sum_edges`, `trace_normLap_nonneg`: edgewise
  Dirichlet energy decomposition and nonnegativity of `\mathrm{tr}(F^\top L F)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.11759v1`), Section 6.2
(lines 585–598):
- Equation `\label{ep:graphsignaldenoisingobjective}`: `gsdObjective`,
  `trace_normLap_eq_half_sum_edges`, `trace_normLap_nonneg`.
- Theorem 1: `gsdObjective_sub_min`,
  `ppnpProp_minimizes_gsdObjective`, `ppnpProp_unique_minimizer_gsdObjective`,
  `setOf_isMin_gsdObjective`.
- Section 6.2 smoothing interpretation of InvKD: `invKdOperator_eq_one_add_one_sub_smul_normAdj`,
  `posDef_invKdOperator`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Matrix

namespace Papers.arxiv_2311_11759

open scoped Matrix.Norms.Frobenius

/-! ### 1. Frobenius Matrix Norm Identities and Positive-Definite Trace Quadratic Forms -/

section FrobeniusAndTraceQuadratic

variable {V Y : Type*} [Fintype V] [Fintype Y]

/-- Squared Frobenius norm `‖M‖ ^ 2` of a real matrix `M : Matrix V Y ℝ` equals the entrywise sum
of squares `∑ i : V, ∑ c : Y, (M i c) ^ 2`. -/
theorem frobenius_norm_sq_eq_sum (M : Matrix V Y ℝ) :
    ‖M‖ ^ 2 = ∑ i : V, ∑ c : Y, (M i c) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- Trace representation `‖M‖ ^ 2 = Matrix.trace (Mᵀ * M)` of the squared Frobenius norm. -/
theorem frobenius_norm_sq_eq_trace (M : Matrix V Y ℝ) :
    ‖M‖ ^ 2 = Matrix.trace (Mᵀ * M) := by
  rw [frobenius_norm_sq_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp [Matrix.mul_apply, sq]

/-- Columnwise decomposition of `Matrix.trace (Eᵀ * M * E)` as the sum over columns `c : Y` of the
vector quadratic forms `dotProduct (fun i ↦ E i c) (M *ᵥ fun i ↦ E i c)`. -/
theorem trace_transpose_mul_mul_eq_sum_dotProduct (M : Matrix V V ℝ) (E : Matrix V Y ℝ) :
    Matrix.trace (Eᵀ * M * E) =
      ∑ c : Y, dotProduct (fun i ↦ E i c) (M *ᵥ fun i ↦ E i c) := by
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
    Matrix.mulVec]
  calc
    ∑ j : V, (∑ i : V, E i c * M i j) * E j c =
        ∑ j : V, ∑ i : V, E i c * (M i j * E j c) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
    _ = ∑ i : V, ∑ j : V, E i c * (M i j * E j c) := Finset.sum_comm
    _ = ∑ i : V, E i c * ∑ j : V, M i j * E j c :=
      Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm

/-- For a positive-semidefinite matrix `M : Matrix V V ℝ` and any `E : Matrix V Y ℝ`, the trace
quadratic form `Matrix.trace (Eᵀ * M * E)` is nonnegative. -/
theorem trace_transpose_mul_posSemidef_mul_nonneg {M : Matrix V V ℝ} (hM : M.PosSemidef)
    (E : Matrix V Y ℝ) :
    0 ≤ Matrix.trace (Eᵀ * M * E) := by
  rw [trace_transpose_mul_mul_eq_sum_dotProduct]
  refine Finset.sum_nonneg fun c _ ↦ ?_
  have hc := hM.dotProduct_mulVec_nonneg (fun i ↦ E i c)
  rwa [star_trivial] at hc

/-- For a positive-definite matrix `M : Matrix V V ℝ` and any `E : Matrix V Y ℝ`, the trace
quadratic form `Matrix.trace (Eᵀ * M * E)` is nonnegative. -/
theorem trace_transpose_mul_posDef_mul_nonneg {M : Matrix V V ℝ} (hM : M.PosDef)
    (E : Matrix V Y ℝ) :
    0 ≤ Matrix.trace (Eᵀ * M * E) :=
  trace_transpose_mul_posSemidef_mul_nonneg hM.posSemidef E

/-- For a positive-definite matrix `M : Matrix V V ℝ` and `E : Matrix V Y ℝ`, the trace quadratic
form `Matrix.trace (Eᵀ * M * E)` vanishes if and only if `E = 0`. -/
theorem trace_transpose_mul_posDef_mul_eq_zero_iff {M : Matrix V V ℝ} (hM : M.PosDef)
    (E : Matrix V Y ℝ) :
    Matrix.trace (Eᵀ * M * E) = 0 ↔ E = 0 := by
  refine ⟨fun htr ↦ ?_, fun hE ↦ by simp [hE]⟩
  rw [trace_transpose_mul_mul_eq_sum_dotProduct] at htr
  have hnonneg : ∀ c ∈ (Finset.univ : Finset Y),
      0 ≤ dotProduct (fun i ↦ E i c) (M *ᵥ fun i ↦ E i c) := by
    intro c _
    have hc := hM.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ E i c)
    rwa [star_trivial] at hc
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp htr
  ext i c
  have hcol : (fun j ↦ E j c) = 0 := by
    by_contra hne
    have hpos := hM.dotProduct_mulVec_pos hne
    rw [star_trivial] at hpos
    exact hpos.ne' (hall c (Finset.mem_univ c))
  exact congr_fun hcol i

end FrobeniusAndTraceQuadratic

/-! ### 2. Positive Definiteness, Invertibility, and PPNP Linear System -/

/-- For `γ ∈ [0, 1)`, the graph signal denoising regularization weight `1 / (1 - γ) - 1` is
nonnegative. -/
theorem gsdRegWeight_nonneg {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    0 ≤ 1 / (1 - γ) - 1 := by
  have hpos : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hrew : 1 / (1 - γ) - 1 = γ / (1 - γ) := by
    rw [div_sub_one hpos.ne']
    ring
  rw [hrew]
  exact div_nonneg hγ₀ hpos.le

section SystemMatrix

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Symmetry of the regularized Laplacian system matrix
`1 + (1 / (1 - γ) - 1) • G.normLapMatrix`. -/
theorem isSymm_one_add_gsdRegWeight_smul_normLap (γ : ℝ) :
    ((1 : Matrix V V ℝ) + (1 / (1 - γ) - 1) • G.normLapMatrix).IsSymm :=
  Matrix.isSymm_one.add (G.isSymm_normLapMatrix.smul _)

/-- For `γ ∈ [0, 1)`, the regularized Laplacian system matrix
`1 + (1 / (1 - γ) - 1) • G.normLapMatrix` is positive definite. -/
theorem posDef_one_add_gsdRegWeight_smul_normLap {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ((1 : Matrix V V ℝ) + (1 / (1 - γ) - 1) • G.normLapMatrix).PosDef :=
  Matrix.PosDef.one.add_posSemidef
    (G.posSemidef_normLapMatrix.smul (gsdRegWeight_nonneg hγ₀ hγ₁))

/-- Algebraic factorization relating the PPNP inverse operator `1 - γ • G.normSymmAdjMatrix` to
the regularized normalized Laplacian `1 + (1 / (1 - γ) - 1) • G.normLapMatrix` when `γ < 1`. -/
theorem one_sub_smul_normAdj_eq {γ : ℝ} (hγ₁ : γ < 1) :
    (1 : Matrix V V ℝ) - γ • G.normSymmAdjMatrix =
      (1 - γ) • ((1 : Matrix V V ℝ) + (1 / (1 - γ) - 1) • G.normLapMatrix) := by
  have hne : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  have hmul : (1 - γ) * (1 / (1 - γ) - 1) = γ := by
    rw [mul_sub, mul_one_div_cancel hne, mul_one, sub_sub_cancel]
  rw [G.normSymmAdjMatrix_def, smul_sub, smul_add, smul_smul, hmul, sub_smul, one_smul]
  abel

/-- For `γ ∈ [0, 1)`, the matrix `1 - γ • G.normSymmAdjMatrix` is positive definite. -/
theorem posDef_one_sub_smul_normAdj {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ((1 : Matrix V V ℝ) - γ • G.normSymmAdjMatrix).PosDef := by
  rw [one_sub_smul_normAdj_eq G hγ₁]
  exact (posDef_one_add_gsdRegWeight_smul_normLap G hγ₀ hγ₁).smul (sub_pos.mpr hγ₁)

/-- For `γ ∈ [0, 1)`, the matrix `1 - γ • G.normSymmAdjMatrix` is invertible as a unit in
`Matrix V V ℝ`. -/
theorem isUnit_one_sub_smul_normAdj {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    IsUnit ((1 : Matrix V V ℝ) - γ • G.normSymmAdjMatrix) :=
  (posDef_one_sub_smul_normAdj G hγ₀ hγ₁).isUnit

/-- Decomposition of the InvKD inverse-propagation matrix `invKdOperator G γ` as the
skip-connected sum `1 + (1 - γ • G.normSymmAdjMatrix)`. -/
theorem invKdOperator_eq_one_add_one_sub_smul_normAdj (γ : ℝ) :
    invKdOperator G γ = 1 + ((1 : Matrix V V ℝ) - γ • G.normSymmAdjMatrix) := by
  rw [invKdOperator_def, two_smul, add_sub_assoc]

/-- For `γ ∈ [0, 1)`, the InvKD inverse-propagation operator `invKdOperator G γ` is positive
definite and hence invertible. -/
theorem posDef_invKdOperator {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    (invKdOperator G γ).PosDef := by
  rw [invKdOperator_eq_one_add_one_sub_smul_normAdj]
  exact Matrix.PosDef.one.add (posDef_one_sub_smul_normAdj G hγ₀ hγ₁)

/-- For `γ ∈ [0, 1)` and any `S : Matrix V Y ℝ`, `ppnpProp G γ S` solves the linear stationarity
system `(1 + (1 / (1 - γ) - 1) • G.normLapMatrix) * ppnpProp G γ S = S`. -/
theorem gsdSystemMatrix_mul_ppnpProp {Y : Type*} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (S : Matrix V Y ℝ) :
    ((1 : Matrix V V ℝ) + (1 / (1 - γ) - 1) • G.normLapMatrix) * ppnpProp G γ S = S := by
  have hdet : IsUnit ((1 : Matrix V V ℝ) - γ • G.normSymmAdjMatrix).det :=
    Matrix.isUnit_iff_isUnit_det _ |>.mp (isUnit_one_sub_smul_normAdj G hγ₀ hγ₁)
  rw [ppnpProp_def, ppnpOperator_def, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.smul_mul,
    ← one_sub_smul_normAdj_eq G hγ₁, Matrix.mul_nonsing_inv_cancel_left _ S hdet]

end SystemMatrix

/-! ### 3. Laplacian Dirichlet Energy and Graph Signal Denoising Optimality -/

section DenoisingObjective

variable {V Y : Type*} [Fintype V] [DecidableEq V] [Fintype Y]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Edgewise Dirichlet energy identity expressing `Matrix.trace (Fᵀ * G.normLapMatrix * F)` as
half the sum over channels `c : Y` and oriented adjacent pairs `G.Adj u v` of squared
degree-normalized signal differences `(F u c / √(deg u) - F v c / √(deg v)) ^ 2`. -/
theorem trace_normLap_eq_half_sum_edges (F : Matrix V Y ℝ) :
    Matrix.trace (Fᵀ * G.normLapMatrix * F) =
      2⁻¹ * ∑ c : Y, ∑ u : V, ∑ v : V,
        if G.Adj u v then
          (F u c / Real.sqrt (G.degree u) - F v c / Real.sqrt (G.degree v)) ^ 2
        else 0 := by
  rw [trace_transpose_mul_mul_eq_sum_dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  exact G.dotProduct_normLapMatrix_mulVec_eq_half_sum (fun u ↦ F u c)

/-- Nonnegativity of the normalized Laplacian smoothness regularizer
`Matrix.trace (Fᵀ * G.normLapMatrix * F)`. -/
theorem trace_normLap_nonneg (F : Matrix V Y ℝ) :
    0 ≤ Matrix.trace (Fᵀ * G.normLapMatrix * F) := by
  rw [trace_normLap_eq_half_sum_edges]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_)
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

/-- Graph signal denoising objective
`‖F - S‖ ^ 2 + (1 / (1 - γ) - 1) * Matrix.trace (Fᵀ * G.normLapMatrix * F)` combining squared
Frobenius data-fidelity error with normalized Laplacian smoothing. -/
def gsdObjective (γ : ℝ) (S F : Matrix V Y ℝ) : ℝ :=
  ‖F - S‖ ^ 2 + (1 / (1 - γ) - 1) * Matrix.trace (Fᵀ * G.normLapMatrix * F)

/-- Definitional expansion of `gsdObjective`. -/
theorem gsdObjective_def (γ : ℝ) (S F : Matrix V Y ℝ) :
    gsdObjective G γ S F =
      ‖F - S‖ ^ 2 + (1 / (1 - γ) - 1) * Matrix.trace (Fᵀ * G.normLapMatrix * F) := by
  rfl

/-- Entrywise sum-of-squares expansion of `gsdObjective`. -/
theorem gsdObjective_eq_sum_sq_add_trace (γ : ℝ) (S F : Matrix V Y ℝ) :
    gsdObjective G γ S F =
      (∑ i : V, ∑ c : Y, (F i c - S i c) ^ 2) +
        (1 / (1 - γ) - 1) * Matrix.trace (Fᵀ * G.normLapMatrix * F) := by
  rw [gsdObjective_def, frobenius_norm_sq_eq_sum]
  rfl

/-- At `γ = 0`, `gsdObjective` reduces purely to the squared Frobenius error `‖F - S‖ ^ 2`. -/
@[simp]
theorem gsdObjective_zero_gamma (S F : Matrix V Y ℝ) :
    gsdObjective G 0 S F = ‖F - S‖ ^ 2 := by
  simp [gsdObjective_def]

/-- For `γ ∈ [0, 1)`, `gsdObjective G γ S F` is nonnegative for all signals `S, F`. -/
theorem gsdObjective_nonneg {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (S F : Matrix V Y ℝ) :
    0 ≤ gsdObjective G γ S F :=
  add_nonneg (sq_nonneg _)
    (mul_nonneg (gsdRegWeight_nonneg hγ₀ hγ₁) (trace_normLap_nonneg G F))

/-- Expansion of `gsdObjective G γ S F` in terms of the regularized system matrix
`1 + (1 / (1 - γ) - 1) • G.normLapMatrix`. -/
private theorem gsdObjective_eq_trace_quadratic (γ : ℝ) (S F : Matrix V Y ℝ) :
    gsdObjective G γ S F =
      Matrix.trace (Fᵀ * ((1 : Matrix V V ℝ) + (1 / (1 - γ) - 1) • G.normLapMatrix) * F) -
        Matrix.trace (Fᵀ * S) - Matrix.trace (Sᵀ * F) + Matrix.trace (Sᵀ * S) := by
  have hquad :
      Fᵀ * ((1 : Matrix V V ℝ) + (1 / (1 - γ) - 1) • G.normLapMatrix) * F =
        Fᵀ * F + (1 / (1 - γ) - 1) • (Fᵀ * G.normLapMatrix * F) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hfrob :
      (F - S)ᵀ * (F - S) = Fᵀ * F - Fᵀ * S - Sᵀ * F + Sᵀ * S := by
    rw [Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]
    abel
  rw [gsdObjective_def, frobenius_norm_sq_eq_trace, hfrob, hquad]
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  ring

/-- Exact quadratic completion-of-squares identity expressing the excess GSD objective above
`ppnpProp G γ S` as a positive-definite trace quadratic form in the residual
`F - ppnpProp G γ S`. -/
theorem gsdObjective_sub_min {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (S F : Matrix V Y ℝ) :
    gsdObjective G γ S F - gsdObjective G γ S (ppnpProp G γ S) =
      Matrix.trace ((F - ppnpProp G γ S)ᵀ *
        ((1 : Matrix V V ℝ) + (1 / (1 - γ) - 1) • G.normLapMatrix) *
        (F - ppnpProp G γ S)) := by
  set M : Matrix V V ℝ := 1 + (1 / (1 - γ) - 1) • G.normLapMatrix
  set P : Matrix V Y ℝ := ppnpProp G γ S
  have hMP : M * P = S := gsdSystemMatrix_mul_ppnpProp G hγ₀ hγ₁ S
  have hPM : Pᵀ * M = Sᵀ := by
    have htr := congr_arg Matrix.transpose hMP
    rwa [Matrix.transpose_mul, (isSymm_one_add_gsdRegWeight_smul_normLap G γ).eq] at htr
  have hexp :
      (F - P)ᵀ * M * (F - P) = Fᵀ * M * F - Fᵀ * S - Sᵀ * F + Sᵀ * P := by
    rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.mul_assoc Fᵀ M P, hMP, hPM]
    abel
  have hPS : Pᵀ * S = Sᵀ * P :=
    calc Pᵀ * S = Pᵀ * (M * P) := by rw [hMP]
      _ = (Pᵀ * M) * P := (Matrix.mul_assoc Pᵀ M P).symm
      _ = Sᵀ * P := by rw [hPM]
  have hPM_P : Pᵀ * M * P = Sᵀ * P := by rw [hPM]
  rw [gsdObjective_eq_trace_quadratic G γ S F, gsdObjective_eq_trace_quadratic G γ S P,
    hPM_P, hPS, hexp]
  simp only [Matrix.trace_add, Matrix.trace_sub]
  ring

/-- Personalized PageRank propagation `ppnpProp G γ S` globally minimizes the graph signal
denoising objective `gsdObjective G γ S` over all matrices `F : Matrix V Y ℝ` when
`γ ∈ [0, 1)`. -/
theorem ppnpProp_minimizes_gsdObjective {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (S F : Matrix V Y ℝ) :
    gsdObjective G γ S (ppnpProp G γ S) ≤ gsdObjective G γ S F := by
  refine sub_nonneg.mp ?_
  rw [gsdObjective_sub_min G hγ₀ hγ₁ S F]
  exact trace_transpose_mul_posDef_mul_nonneg
    (posDef_one_add_gsdRegWeight_smul_normLap G hγ₀ hγ₁) (F - ppnpProp G γ S)

/-- For `γ ∈ [0, 1)`, `ppnpProp G γ S` is the unique global minimizer of `gsdObjective G γ S`:
any `F : Matrix V Y ℝ` satisfies `gsdObjective G γ S F ≤ gsdObjective G γ S (ppnpProp G γ S)` if
and only if `F = ppnpProp G γ S`. -/
theorem ppnpProp_unique_minimizer_gsdObjective {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (S F : Matrix V Y ℝ) :
    gsdObjective G γ S F ≤ gsdObjective G γ S (ppnpProp G γ S) ↔ F = ppnpProp G γ S := by
  refine ⟨fun hle ↦ ?_, fun hEq ↦ by rw [hEq]⟩
  have hmin := ppnpProp_minimizes_gsdObjective G hγ₀ hγ₁ S F
  have hdiff : gsdObjective G γ S F - gsdObjective G γ S (ppnpProp G γ S) = 0 := by
    linarith
  rw [gsdObjective_sub_min G hγ₀ hγ₁ S F,
    trace_transpose_mul_posDef_mul_eq_zero_iff
      (posDef_one_add_gsdRegWeight_smul_normLap G hγ₀ hγ₁)] at hdiff
  exact sub_eq_zero.mp hdiff

/-- Set-level `argmin` characterization: for `γ ∈ [0, 1)`, the set of global minimizers of
`gsdObjective G γ S` is the singleton `{ppnpProp G γ S}`. -/
theorem setOf_isMin_gsdObjective {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (S : Matrix V Y ℝ) :
    {F : Matrix V Y ℝ | ∀ F' : Matrix V Y ℝ, gsdObjective G γ S F ≤ gsdObjective G γ S F'} =
      {ppnpProp G γ S} := by
  ext F
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hF ↦ ?_, fun hEq F' ↦ ?_⟩
  · exact (ppnpProp_unique_minimizer_gsdObjective G hγ₀ hγ₁ S F).mp (hF (ppnpProp G γ S))
  · rw [hEq]
    exact ppnpProp_minimizes_gsdObjective G hγ₀ hγ₁ S F'

/-- Equality `gsdObjective G γ S F = gsdObjective G γ S (ppnpProp G γ S)` holds for `γ ∈ [0, 1)`
if and only if `F = ppnpProp G γ S`. -/
theorem gsdObjective_eq_min_iff {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (S F : Matrix V Y ℝ) :
    gsdObjective G γ S F = gsdObjective G γ S (ppnpProp G γ S) ↔ F = ppnpProp G γ S :=
  ⟨fun h ↦ (ppnpProp_unique_minimizer_gsdObjective G hγ₀ hγ₁ S F).mp h.le,
    fun h ↦ by rw [h]⟩

/-- Strict global optimality of `ppnpProp G γ S`: for `γ ∈ [0, 1)` and `F ≠ ppnpProp G γ S`,
`gsdObjective G γ S (ppnpProp G γ S) < gsdObjective G γ S F`. -/
theorem gsdObjective_lt_of_ne {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (S F : Matrix V Y ℝ)
    (hF : F ≠ ppnpProp G γ S) :
    gsdObjective G γ S (ppnpProp G γ S) < gsdObjective G γ S F :=
  lt_of_le_of_ne (ppnpProp_minimizes_gsdObjective G hγ₀ hγ₁ S F)
    (fun h ↦ hF ((gsdObjective_eq_min_iff G hγ₀ hγ₁ S F).mp h.symm))

end DenoisingObjective

end Papers.arxiv_2311_11759
