module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Frangella, Pratik Rathore, Shipu
   Zhao, Madeleine Udell, "PROMISE: Preconditioned Stochastic Optimization Methods by
   Incorporating Scalable Curvature Estimates", arXiv:2309.02014,
   https://arxiv.org/abs/2309.02014. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
public import Papers.arxiv_2309_02014.EffectiveDimension
public import Papers.arxiv_2309_02014.LocalNeighborhood
public import Papers.arxiv_2309_02014.Preconditioner
public import Papers.arxiv_2309_02014.QuadraticRegularity

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Hessian Dissimilarity and Generalized Linear Model Bounds

Formalizes Hessian dissimilarity (`def:hess_sim`), general sample-count and condition-number
upper bounds (`lem:hess_sim`), Loewner domination `H_i(w) ≤ τ · H(w)`, and the GLM coherence ×
effective dimension bound (`prop:hess_sim_glm`) from Zachary Frangella, Pratik Rathore, Shipu Zhao,
and Madeleine Udell, *PROMISE: Preconditioned Stochastic Optimization Methods by Incorporating
Scalable Curvature Estimates*, `arXiv:2309.02014` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2309_02014.matrixDissim`, `one_le_matrixDissim`,
  `matrixDissim_le_samples`, `matrixDissim_le_one_add_div`, `matrix_le_matrixDissim_mul`
* `Papers.arxiv_2309_02014.hessianDissimAt`, `Papers.arxiv_2309_02014.hessianDissim`,
  `one_le_hessianDissim`, `hessianDissim_le_min`, `hessianMatrix_le_of_hessianDissim_le`
* `Papers.arxiv_2309_02014.glmCoherence`, `hessianDissim_glm_le`, `hessianDissim_glm_le_one`
* `Papers.arxiv_2309_02014.exists_hessian_dissim_witness_fin_two`

## Source correspondence

* `theory.tex` (compiled): `\label{def:hess_sim}`, and `\label{prop:hess_sim_glm}`.
* `proofs_appendix.tex` (`\ifpreprint`-only in Appendix A, disabled
  under `\preprintfalse`): `\label{subsec:hess_sim_pfs}` (proofs of `lem:hess_sim` and
  `prop:hess_sim_glm`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset InnerProductSpace Matrix Set
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2309_02014

/-! ### 1. Matrix-Level Dissimilarity and Loewner Domination -/

section MatrixDissimilarity

/-- Symmetric part `(1 / 2) • (M + Mᵀ)` of a square real matrix `M`. -/
def symmPart {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (1 / 2 : ℝ) • (M + Mᵀ)

theorem symmPart_def {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) :
    symmPart M = (1 / 2 : ℝ) • (M + Mᵀ) := rfl

/-- `symmPart M` is always symmetric. -/
theorem isSymm_symmPart {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) : (symmPart M).IsSymm := by
  rw [Matrix.IsSymm, symmPart, transpose_smul, transpose_add, transpose_transpose, add_comm]

/-- For symmetric `M`, `symmPart M = M`. -/
theorem symmPart_eq_self {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsSymm) :
    symmPart M = M := by
  rw [symmPart, hM.eq, ← two_smul ℝ M, smul_smul]; norm_num

private lemma isSymm_inv_sqrt_conj_local {p : ℕ} (P Z : Matrix (Fin p) (Fin p) ℝ) (hZ : Z.IsSymm) :
    ((CFC.sqrt P)⁻¹ * Z * (CFC.sqrt P)⁻¹).IsSymm := by
  have hS : ((CFC.sqrt P)⁻¹).IsSymm := by
    have hsymm : (CFC.sqrt P)ᵀ = CFC.sqrt P := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.eq
    rw [Matrix.IsSymm, transpose_nonsing_inv, hsymm]
  rw [Matrix.IsSymm, transpose_mul, transpose_mul, hS.eq, hZ.eq, Matrix.mul_assoc]

private lemma inv_sqrt_mul_self_inv_sqrt {p : ℕ} {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.PosDef) :
    (CFC.sqrt H)⁻¹ * H * (CFC.sqrt H)⁻¹ = 1 := by
  simpa using hH.inv_sqrt_mul_add_mul_inv_sqrt (0 : Matrix (Fin p) (Fin 0) ℝ) 0

private lemma inv_sqrt_mul_inv_sqrt_eq_inv {p : ℕ} {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.PosDef) :
    (CFC.sqrt H)⁻¹ * (CFC.sqrt H)⁻¹ = H⁻¹ := by
  rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg]

private lemma inv_sqrt_conj_mono_local {p : ℕ} (H : Matrix (Fin p) (Fin p) ℝ)
    {A B : Matrix (Fin p) (Fin p) ℝ} (hAB : A ≤ B) :
    (CFC.sqrt H)⁻¹ * A * (CFC.sqrt H)⁻¹ ≤ (CFC.sqrt H)⁻¹ * B * (CFC.sqrt H)⁻¹ := by
  rw [Matrix.le_iff] at hAB ⊢
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  exact hAB.inv_sqrt_conj H

private lemma cfcSqrt_conj_mono {p : ℕ} (H : Matrix (Fin p) (Fin p) ℝ)
    {A B : Matrix (Fin p) (Fin p) ℝ} (hAB : A ≤ B) :
    CFC.sqrt H * A * CFC.sqrt H ≤ CFC.sqrt H * B * CFC.sqrt H := by
  have hS : (CFC.sqrt H)ᵀ = CFC.sqrt H := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian.eq
  rw [Matrix.le_iff] at hAB ⊢
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  simpa only [conjTranspose_eq_transpose_of_trivial, hS] using hAB.mul_mul_conjTranspose_same
    (CFC.sqrt H)

private lemma cfcSqrt_mul_inv_self {p : ℕ} {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.PosDef) :
    CFC.sqrt H * (CFC.sqrt H)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv (CFC.sqrt H)
    ((Matrix.isUnit_iff_isUnit_det _).mp (hH.isStrictlyPositive.isUnit_cfcSqrt H))

private lemma inv_cfcSqrt_mul_self {p : ℕ} {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.PosDef) :
    (CFC.sqrt H)⁻¹ * CFC.sqrt H = 1 :=
  Matrix.nonsing_inv_mul (CFC.sqrt H)
    ((Matrix.isUnit_iff_isUnit_det _).mp (hH.isStrictlyPositive.isUnit_cfcSqrt H))

/-- Matrix-level Hessian dissimilarity `max_i λ_1(H⁻¹/² H_i H⁻¹/²)` with `H = n⁻¹ • ∑ i, H_i`
(`0` when `n = 0`). -/
def matrixDissim {n p : ℕ} (H_comp : Fin n → Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  if hn : 0 < n then
    let H := (n : ℝ)⁻¹ • ∑ i : Fin n, H_comp i
    let S := (CFC.sqrt H)⁻¹
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun i : Fin n ↦
      (isSymm_symmPart (S * H_comp i * S)).maxEigenvalue
  else 0

theorem matrixDissim_def {n p : ℕ} (H_comp : Fin n → Matrix (Fin p) (Fin p) ℝ) :
    matrixDissim H_comp = if hn : 0 < n then
      let H := (n : ℝ)⁻¹ • ∑ i : Fin n, H_comp i
      let S := (CFC.sqrt H)⁻¹
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun i : Fin n ↦
        (isSymm_symmPart (S * H_comp i * S)).maxEigenvalue
    else 0 := rfl

@[simp]
theorem matrixDissim_zero {p : ℕ} (H_comp : Fin 0 → Matrix (Fin p) (Fin p) ℝ) :
    matrixDissim H_comp = 0 := by simp [matrixDissim_def]

/-- Lower bound `1 ≤ matrixDissim H_comp` when `0 < n`, `0 < p`, component matrices are symmetric,
and the average `H = n⁻¹ • ∑ i, H_comp i` is positive definite. -/
theorem one_le_matrixDissim {n p : ℕ} {H_comp : Fin n → Matrix (Fin p) (Fin p) ℝ} (hn : 0 < n)
    (hp : 0 < p) (hsym : ∀ i : Fin n, (H_comp i).IsSymm)
    (hH : ((n : ℝ)⁻¹ • ∑ i : Fin n, H_comp i).PosDef) :
    1 ≤ matrixDissim H_comp := by
  set H := (n : ℝ)⁻¹ • ∑ i : Fin n, H_comp i
  set S := (CFC.sqrt H)⁻¹
  let v : Fin p → ℝ := Pi.single ⟨0, hp⟩ (1 : ℝ)
  have hv_dot : v ⬝ᵥ v = 1 := by simp [v]
  have hSHS_eq : S * H * S = (n : ℝ)⁻¹ • ∑ i : Fin n, symmPart (S * H_comp i * S) := by
    have hsum : S * H * S = (n : ℝ)⁻¹ • ∑ i : Fin n, (S * H_comp i * S) := by
      simp only [H, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    rw [hsum]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦
      (symmPart_eq_self (isSymm_inv_sqrt_conj_local H _ (hsym i))).symm
  have h1 : (1 : ℝ) = (n : ℝ)⁻¹ * ∑ i : Fin n, v ⬝ᵥ (symmPart (S * H_comp i * S) *ᵥ v) := by
    calc (1 : ℝ) = v ⬝ᵥ ((1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ v) := by rw [one_mulVec, hv_dot]
      _ = v ⬝ᵥ ((S * H * S) *ᵥ v) := by rw [inv_sqrt_mul_self_inv_sqrt hH]
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n, v ⬝ᵥ (symmPart (S * H_comp i * S) *ᵥ v) := by
          rw [hSHS_eq, smul_mulVec, sum_mulVec, dotProduct_smul, dotProduct_sum, smul_eq_mul]
  have hle_sum : (n : ℝ)⁻¹ * ∑ i : Fin n, v ⬝ᵥ (symmPart (S * H_comp i * S) *ᵥ v) ≤
      (n : ℝ)⁻¹ * ∑ _i : Fin n, matrixDissim H_comp := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    have hray := (isSymm_symmPart (S * H_comp i * S)).dotProduct_mulVec_le_maxEigenvalue_mul v
    rw [hv_dot, mul_one] at hray
    refine hray.trans ?_
    simp only [matrixDissim_def, hn, ↓reduceDIte]
    exact Finset.le_sup' (fun j : Fin n ↦ (isSymm_symmPart (S * H_comp j * S)).maxEigenvalue)
      (Finset.mem_univ i)
  have hconst : (n : ℝ)⁻¹ * ∑ _i : Fin n, matrixDissim H_comp = matrixDissim H_comp := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]
  linarith

private lemma maxEigenvalue_le_of_inv_sqrt_conj_le {p : ℕ} {H M : Matrix (Fin p) (Fin p) ℝ}
    (hSym : (symmPart ((CFC.sqrt H)⁻¹ * M * (CFC.sqrt H)⁻¹)).IsSymm)
    (hM_symm : M.IsSymm) {c : ℝ} (hc_nn : 0 ≤ c)
    (hle : (CFC.sqrt H)⁻¹ * M * (CFC.sqrt H)⁻¹ ≤ c • (1 : Matrix (Fin p) (Fin p) ℝ)) :
    hSym.maxEigenvalue ≤ c := by
  by_cases hp : Nonempty (Fin p)
  · refine hSym.maxEigenvalue_le_of_forall_le_dotProduct fun v ↦ ?_
    rw [symmPart_eq_self (isSymm_inv_sqrt_conj_local H M hM_symm)]
    have hq := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg v
    rwa [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, sub_nonneg] at hq
  · have _ : IsEmpty (Fin p) := not_nonempty_iff.mp hp
    rw [IsSymm.maxEigenvalue_def, Set.range_eq_empty, Real.sSup_empty]
    exact hc_nn

/-- Sample-count upper bound `matrixDissim H_comp ≤ n` when all `H_comp i` are positive
semidefinite and `H = n⁻¹ • ∑ i, H_comp i` is positive definite. -/
theorem matrixDissim_le_samples {n p : ℕ} {H_comp : Fin n → Matrix (Fin p) (Fin p) ℝ}
    (hn : 0 < n) (hpsd : ∀ i : Fin n, (H_comp i).PosSemidef)
    (hH : ((n : ℝ)⁻¹ • ∑ i : Fin n, H_comp i).PosDef) :
    matrixDissim H_comp ≤ n := by
  set H := (n : ℝ)⁻¹ • ∑ i : Fin n, H_comp i
  set S := (CFC.sqrt H)⁻¹
  simp only [matrixDissim_def, hn, ↓reduceDIte, Finset.sup'_le_iff, Finset.mem_univ, forall_const]
  intro i
  have hle_sum : H_comp i ≤ (n : ℝ) • H := by
    have hn_H : (n : ℝ) • H = ∑ j : Fin n, H_comp j := by
      dsimp only [H]
      rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul]
    rw [hn_H, Matrix.le_iff]
    have hsub : (∑ j : Fin n, H_comp j) - H_comp i = ∑ j ∈ Finset.univ.erase i, H_comp j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_left]
    rw [hsub]
    exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
      Matrix.PosSemidef.zero fun j _ ↦ hpsd j
  have hconj : S * H_comp i * S ≤ (n : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    calc S * H_comp i * S ≤ S * ((n : ℝ) • H) * S := inv_sqrt_conj_mono_local H hle_sum
      _ = (n : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, inv_sqrt_mul_self_inv_sqrt hH]
  exact maxEigenvalue_le_of_inv_sqrt_conj_le _ (hpsd i).isHermitian.isSymm
    (Nat.cast_nonneg n) hconj

/-- Condition-number upper bound `matrixDissim H_comp ≤ 1 + L_max / ν` when `ν • 1 ≤ H` and
`H_comp i ≤ (L_max + ν) • 1` (`0 < ν`, `0 ≤ L_max`). -/
theorem matrixDissim_le_one_add_div {n p : ℕ} {H_comp : Fin n → Matrix (Fin p) (Fin p) ℝ}
    {ν L_max : ℝ} (hn : 0 < n) (hν : 0 < ν) (hL : 0 ≤ L_max)
    (hsym : ∀ i : Fin n, (H_comp i).IsSymm)
    (hH_lo : ν • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ (n : ℝ)⁻¹ • ∑ i : Fin n, H_comp i)
    (hH_hi : ∀ i : Fin n, H_comp i ≤ (L_max + ν) • (1 : Matrix (Fin p) (Fin p) ℝ)) :
    matrixDissim H_comp ≤ 1 + L_max / ν := by
  set H := (n : ℝ)⁻¹ • ∑ i : Fin n, H_comp i
  set S := (CFC.sqrt H)⁻¹
  have hH : H.PosDef := posDef_of_smul_one_le hν hH_lo
  have hinv_le : H⁻¹ ≤ ν⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    have h1 := ((PosDef.one (n := Fin p) (R := ℝ)).smul hν).inv_le_inv hH_lo
    rwa [inv_smul_posDef_real (PosDef.one (n := Fin p) (R := ℝ)) hν, inv_one] at h1
  simp only [matrixDissim_def, hn, ↓reduceDIte, Finset.sup'_le_iff, Finset.mem_univ, forall_const]
  intro i
  have h1 : S * H_comp i * S ≤ (L_max + ν) • H⁻¹ := by
    calc S * H_comp i * S
        ≤ S * ((L_max + ν) • (1 : Matrix (Fin p) (Fin p) ℝ)) * S :=
          inv_sqrt_conj_mono_local H (hH_hi i)
      _ = (L_max + ν) • H⁻¹ := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, inv_sqrt_mul_inv_sqrt_eq_inv hH]
  have h2 : (L_max + ν) • H⁻¹ ≤ (1 + L_max / ν) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    have hsc : (L_max + ν) • H⁻¹ ≤ (L_max + ν) • (ν⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)) := by
      rw [Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.mp hinv_le).smul (by linarith)
    refine hsc.trans_eq ?_
    rw [smul_smul, show (L_max + ν) * ν⁻¹ = 1 + L_max / ν by field_simp [hν.ne']; ring]
  exact maxEigenvalue_le_of_inv_sqrt_conj_le _ (hsym i) (by positivity) (h1.trans h2)

/-- Loewner domination `H_comp i ≤ matrixDissim H_comp • H` whenever `H_comp i` are symmetric
and `H = n⁻¹ • ∑ i, H_comp i` is positive definite. -/
theorem matrix_le_matrixDissim_mul {n p : ℕ} {H_comp : Fin n → Matrix (Fin p) (Fin p) ℝ}
    (hn : 0 < n) (hsym : ∀ i : Fin n, (H_comp i).IsSymm)
    (hH : ((n : ℝ)⁻¹ • ∑ i : Fin n, H_comp i).PosDef) (i : Fin n) :
    H_comp i ≤ matrixDissim H_comp • ((n : ℝ)⁻¹ • ∑ j : Fin n, H_comp j) := by
  set H := (n : ℝ)⁻¹ • ∑ j : Fin n, H_comp j
  set S := (CFC.sqrt H)⁻¹
  let τ : ℝ := matrixDissim H_comp
  have hSi : (S * H_comp i * S).IsSymm := isSymm_inv_sqrt_conj_local H _ (hsym i)
  have hle_S : S * H_comp i * S ≤ τ • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    rw [Matrix.le_iff]
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr ((isSymm_one.smul τ).sub hSi)) fun v ↦ ?_
    have hray := hSi.dotProduct_mulVec_le_maxEigenvalue_mul v
    have hle_τ : hSi.maxEigenvalue ≤ τ := by
      rw [show hSi.maxEigenvalue = (isSymm_symmPart (S * H_comp i * S)).maxEigenvalue by
        congr 1; exact (symmPart_eq_self hSi).symm]
      dsimp only [τ]
      simp only [matrixDissim_def, hn, ↓reduceDIte]
      exact Finset.le_sup' (fun j : Fin n ↦ (isSymm_symmPart (S * H_comp j * S)).maxEigenvalue)
        (Finset.mem_univ i)
    have hdot_nn : 0 ≤ v ⬝ᵥ v := by
      simpa only [star_trivial] using dotProduct_self_star_nonneg v
    have hmul : hSi.maxEigenvalue * (v ⬝ᵥ v) ≤ τ * (v ⬝ᵥ v) :=
      mul_le_mul_of_nonneg_right hle_τ hdot_nn
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, sub_nonneg]
    exact hray.trans hmul
  have hconj := cfcSqrt_conj_mono H hle_S
  have hlhs : CFC.sqrt H * (S * H_comp i * S) * CFC.sqrt H = H_comp i := by
    calc CFC.sqrt H * (S * H_comp i * S) * CFC.sqrt H
        = (CFC.sqrt H * S) * H_comp i * (S * CFC.sqrt H) := by simp only [Matrix.mul_assoc]
      _ = H_comp i := by
          rw [cfcSqrt_mul_inv_self hH, inv_cfcSqrt_mul_self hH, Matrix.one_mul, Matrix.mul_one]
  have hrhs : CFC.sqrt H * (τ • (1 : Matrix (Fin p) (Fin p) ℝ)) * CFC.sqrt H = τ • H := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg]
  rwa [hlhs, hrhs] at hconj

end MatrixDissimilarity

/-! ### 2. Objective-Level Hessian Dissimilarity (`def:hess_sim`, `lem:hess_sim`) -/

section ObjectiveDissimilarity

variable {n p : ℕ}

/-- Pointwise Hessian dissimilarity at `w` (`def:hess_sim`):
`max_i λ_1(symmPart (H(w)⁻¹/² H_i(w) H(w)⁻¹/²))`, where `H` is the Hessian of
`y ↦ n⁻¹ * ∑ i, F_comp i y` (`0` when `n = 0`). -/
def hessianDissimAt (F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (w : EuclideanSpace ℝ (Fin p)) : ℝ :=
  if hn : 0 < n then
    let H := Optimization.hessianMatrix (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, F_comp i y) w
    let S := (CFC.sqrt H)⁻¹
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun i : Fin n ↦
      (isSymm_symmPart (S * Optimization.hessianMatrix (F_comp i) w * S)).maxEigenvalue
  else 0

theorem hessianDissimAt_def (F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (w : EuclideanSpace ℝ (Fin p)) :
    hessianDissimAt F_comp w = if hn : 0 < n then
      let H := Optimization.hessianMatrix (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, F_comp i y) w
      let S := (CFC.sqrt H)⁻¹
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun i : Fin n ↦
        (isSymm_symmPart (S * Optimization.hessianMatrix (F_comp i) w * S)).maxEigenvalue
    else 0 := rfl

@[simp]
theorem hessianDissimAt_zero (F_comp : Fin 0 → EuclideanSpace ℝ (Fin p) → ℝ)
    (w : EuclideanSpace ℝ (Fin p)) : hessianDissimAt F_comp w = 0 := by
  simp [hessianDissimAt_def]

/-- Bridge between `hessianDissimAt` and `matrixDissim` under component differentiability. -/
theorem hessianDissimAt_eq_matrixDissim (F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    {w : EuclideanSpace ℝ (Fin p)} (hf : ∀ i : Fin n, Differentiable ℝ (F_comp i))
    (hg : ∀ i : Fin n, DifferentiableAt ℝ (gradient (F_comp i)) w) :
    hessianDissimAt F_comp w =
      matrixDissim (fun i ↦ Optimization.hessianMatrix (F_comp i) w) := by
  by_cases hn : 0 < n
  · simp only [hessianDissimAt_def, matrixDissim_def, hn, ↓reduceDIte]
    rw [hessianMatrix_avg_eq F_comp hf hg]
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn; simp

/-- **Hessian dissimilarity** `τ_⋆^ν(C) = sup_{w ∈ C} max_i λ_1(H(w)⁻¹/² H_i(w) H(w)⁻¹/²)`
(`def:hess_sim`, `theory.tex` lines 395–401). -/
def hessianDissim (F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin p))) : ℝ :=
  sSup (hessianDissimAt F_comp '' C)

theorem hessianDissim_def (F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin p))) :
    hessianDissim F_comp C = sSup (hessianDissimAt F_comp '' C) := rfl

@[simp]
theorem hessianDissim_empty (F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ) :
    hessianDissim F_comp ∅ = 0 := by simp [hessianDissim_def]

private lemma differentiable_add_half_mul_norm_sq {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : Differentiable ℝ f) (ν : ℝ) :
    Differentiable ℝ (fun w ↦ f w + (ν / 2) * ‖w‖ ^ 2) :=
  hf.add (Differentiable.const_mul (fun w ↦ (hasStrictFDerivAt_norm_sq w).differentiableAt) _)

private lemma gradient_add_half_mul_norm_sq {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : Differentiable ℝ f) (ν : ℝ) :
    gradient (fun w ↦ f w + (ν / 2) * ‖w‖ ^ 2) = fun w ↦ gradient f w + ν • w := by
  ext w i
  have h1 : HasGradientAt (fun w ↦ f w + (ν / 2) * ‖w‖ ^ 2) (gradient f w + ν • w) w := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hf' := hasGradientAt_iff_hasFDerivAt.mp (hf w).hasGradientAt
    have hq : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin p) ↦ (ν / 2) * ‖u‖ ^ 2)
        (toDual ℝ (EuclideanSpace ℝ (Fin p)) (ν • w)) w := by
      simpa only [add_zero, hasGradientAt_iff_hasFDerivAt] using
        TauCeti.hasGradientAt_mul_norm_sq_add ν 0 w
    have hadd := hf'.add hq
    rwa [← map_add] at hadd
  rw [h1.gradient]

private lemma differentiableAt_gradient_add_half_mul_norm_sq {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : Differentiable ℝ f) {w : EuclideanSpace ℝ (Fin p)}
    (hg : DifferentiableAt ℝ (gradient f) w) (ν : ℝ) :
    DifferentiableAt ℝ (gradient (fun u ↦ f u + (ν / 2) * ‖u‖ ^ 2)) w := by
  rw [gradient_add_half_mul_norm_sq hf ν]
  exact hg.add ((differentiableAt_id).const_smul ν)

/-- Exact Hessian formula `Optimization.hessianMatrix (fun u ↦ f u + (ν / 2) * ‖u‖ ^ 2) w =
Optimization.hessianMatrix f w + ν • 1`. -/
theorem hessianMatrix_add_half_norm_sq {f : EuclideanSpace ℝ (Fin p) → ℝ} (hf : Differentiable ℝ f)
    {w : EuclideanSpace ℝ (Fin p)} (hg : DifferentiableAt ℝ (gradient f) w) (ν : ℝ) :
    Optimization.hessianMatrix (fun u ↦ f u + (ν / 2) * ‖u‖ ^ 2) w =
      Optimization.hessianMatrix f w + ν • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  have hgrad_eq := gradient_add_half_mul_norm_sq hf ν
  have hHop : TauCeti.hessianOperator (fun u ↦ f u + (ν / 2) * ‖u‖ ^ 2) w =
      TauCeti.hessianOperator f w + ν • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p)) := by
    rw [← TauCeti.fderiv_gradient, hgrad_eq]
    have hderiv :
        HasFDerivAt (fun u : EuclideanSpace ℝ (Fin p) ↦ gradient f u + ν • u)
          (TauCeti.hessianOperator f w +
            ν • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p))) w := by
      rw [← TauCeti.fderiv_gradient]
      exact hg.hasFDerivAt.add ((hasFDerivAt_id w).const_smul ν)
    exact hderiv.fderiv
  apply EquivLike.injective (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ))
  rw [toEuclideanCLM_hessianMatrix_eq_adjoint, hHop, map_add, map_smul,
    ContinuousLinearMap.adjoint_id, map_add, map_smul, toEuclideanCLM_hessianMatrix_eq_adjoint]
  have hid : toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin p) (Fin p) ℝ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p)) := by
    ext v i; simp
  rw [hid]

/-- Pointwise bound `hessianDissimAt F_comp w ≤ n` when all component Hessians are positive
semidefinite and the average Hessian is positive definite. -/
theorem hessianDissimAt_le_samples (F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    {w : EuclideanSpace ℝ (Fin p)} (hn : 0 < n)
    (hf : ∀ i : Fin n, Differentiable ℝ (F_comp i))
    (hg : ∀ i : Fin n, DifferentiableAt ℝ (gradient (F_comp i)) w)
    (hpsd : ∀ i : Fin n, (Optimization.hessianMatrix (F_comp i) w).PosSemidef)
    (hH : (Optimization.hessianMatrix (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, F_comp i y) w).PosDef) :
    hessianDissimAt F_comp w ≤ n := by
  rw [hessianDissimAt_eq_matrixDissim F_comp hf hg]
  exact matrixDissim_le_samples hn hpsd ((hessianMatrix_avg_eq F_comp hf hg).symm ▸ hH)

/-- `BddAbove` for `hessianDissimAt F_comp '' C` when every `w ∈ C` satisfies PSD component
Hessians and a positive-definite average Hessian. -/
theorem bddAbove_hessianDissimAt_image (F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin p))) (hn : 0 < n)
    (hf : ∀ i : Fin n, Differentiable ℝ (F_comp i))
    (hg : ∀ w ∈ C, ∀ i : Fin n, DifferentiableAt ℝ (gradient (F_comp i)) w)
    (hpsd : ∀ w ∈ C, ∀ i : Fin n, (Optimization.hessianMatrix (F_comp i) w).PosSemidef)
    (hH : ∀ w ∈ C,
      (Optimization.hessianMatrix (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, F_comp i y) w).PosDef) :
    BddAbove (hessianDissimAt F_comp '' C) :=
  ⟨n, fun _ ⟨w, hw, hy⟩ ↦ hy ▸ hessianDissimAt_le_samples F_comp hn hf (hg w hw) (hpsd w hw)
    (hH w hw)⟩

/-- Lower bound `1 ≤ hessianDissim F_comp C` when `0 < n`, `0 < p`, `C.Nonempty`, and Hessians on
`C` are positive semidefinite with positive-definite average. -/
theorem one_le_hessianDissim (F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin p))) (hn : 0 < n) (hp : 0 < p) (hC : C.Nonempty)
    (hf : ∀ i : Fin n, Differentiable ℝ (F_comp i))
    (hg : ∀ w ∈ C, ∀ i : Fin n, DifferentiableAt ℝ (gradient (F_comp i)) w)
    (hpsd : ∀ w ∈ C, ∀ i : Fin n, (Optimization.hessianMatrix (F_comp i) w).PosSemidef)
    (hH : ∀ w ∈ C,
      (Optimization.hessianMatrix (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, F_comp i y) w).PosDef) :
    1 ≤ hessianDissim F_comp C := by
  obtain ⟨w, hw⟩ := hC
  have h1 : 1 ≤ hessianDissimAt F_comp w := by
    rw [hessianDissimAt_eq_matrixDissim F_comp hf (hg w hw)]
    exact one_le_matrixDissim hn hp (fun i ↦ (hpsd w hw i).isHermitian.isSymm)
      ((hessianMatrix_avg_eq F_comp hf (hg w hw)).symm ▸ hH w hw)
  exact h1.trans (le_csSup (bddAbove_hessianDissimAt_image F_comp C hn hf hg hpsd hH) ⟨w, hw, rfl⟩)

/-- **Uniform Hessian dissimilarity bounds (`lem:hess_sim`, `theory.tex` lines 423–430)**: for
`F_comp i w = f_comp i w + (ν / 2) * ‖w‖ ^ 2` where each `f_comp i` is convex and `L i`-smooth
(`L i ≤ L_max`) with twice-differentiable gradients on `C` and `0 < ν`,
`1 ≤ τ_⋆^ν(C) ≤ min n (1 + L_max / ν)`. -/
theorem hessianDissim_le_min (f_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin p))) {ν L_max : ℝ} {L : Fin n → ℝ}
    (hn : 0 < n) (hp : 0 < p) (hC : C.Nonempty) (hν : 0 < ν)
    (hf_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (f_comp i))
    (hf_smooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f_comp i) (gradient (f_comp i)))
    (hL_le : ∀ i : Fin n, L i ≤ L_max)
    (hg : ∀ w ∈ C, ∀ i : Fin n, DifferentiableAt ℝ (gradient (f_comp i)) w) :
    let F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ := fun i w ↦ f_comp i w + (ν / 2) * ‖w‖ ^ 2
    1 ≤ hessianDissim F_comp C ∧ hessianDissim F_comp C ≤ min (n : ℝ) (1 + L_max / ν) := by
  intro F_comp
  have hf_diff : ∀ i : Fin n, Differentiable ℝ (f_comp i) := fun i ↦
    PaperLib.Optimization.HasLipschitzGrad.differentiable (hf_smooth i)
  have hF_diff : ∀ i : Fin n, Differentiable ℝ (F_comp i) := fun i ↦
    differentiable_add_half_mul_norm_sq (hf_diff i) ν
  have hFg : ∀ w ∈ C, ∀ i : Fin n, DifferentiableAt ℝ (gradient (F_comp i)) w := fun w hw i ↦
    differentiableAt_gradient_add_half_mul_norm_sq (hf_diff i) (hg w hw i) ν
  have hsc0 : ∀ i : Fin n, StrongConvexOn Set.univ 0 (f_comp i) := fun i ↦
    (strongConvexOn_iff_convex).mpr (by simpa using hf_conv i)
  have hf_bnds (w : EuclideanSpace ℝ (Fin p)) (hw : w ∈ C) (i : Fin n) :
      (0 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ Optimization.hessianMatrix (f_comp i) w ∧
        Optimization.hessianMatrix (f_comp i) w ≤ L i • (1 : Matrix (Fin p) (Fin p) ℝ) :=
    hessianMatrix_bounds_of_strongConvexOn_of_hasLipschitzGrad (hsc0 i) (hf_smooth i) (hg w hw i)
  have hL_nn : 0 ≤ L_max := ((hf_smooth ⟨0, hn⟩).nonneg).trans (hL_le ⟨0, hn⟩)
  have hF_bnds (w : EuclideanSpace ℝ (Fin p)) (hw : w ∈ C) (i : Fin n) :
      ν • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ Optimization.hessianMatrix (F_comp i) w ∧
        Optimization.hessianMatrix (F_comp i) w ≤ (L_max + ν) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    rw [hessianMatrix_add_half_norm_sq (hf_diff i) (hg w hw i) ν]
    obtain ⟨h0, hL⟩ := hf_bnds w hw i
    rw [zero_smul] at h0
    refine ⟨?_, ?_⟩
    · rw [Matrix.le_iff, add_sub_cancel_right]
      simpa using Matrix.le_iff.mp h0
    · have hdiff_psd : ((L_max - L i) • (1 : Matrix (Fin p) (Fin p) ℝ)).PosSemidef :=
        Matrix.PosSemidef.one.smul (sub_nonneg.mpr (hL_le i))
      have h1 : Optimization.hessianMatrix (f_comp i) w ≤ L_max • (1 : Matrix (Fin p) (Fin p) ℝ) :=
        hL.trans (Matrix.le_iff.mpr (by simpa only [sub_smul] using hdiff_psd))
      rw [add_smul, Matrix.le_iff]
      simpa only [add_sub_add_right_eq_sub] using Matrix.le_iff.mp h1
  have hpsd (w : EuclideanSpace ℝ (Fin p)) (hw : w ∈ C) (i : Fin n) :
      (Optimization.hessianMatrix (F_comp i) w).PosSemidef :=
    (posDef_of_smul_one_le hν (hF_bnds w hw i).1).posSemidef
  have havg_lo (w : EuclideanSpace ℝ (Fin p)) (hw : w ∈ C) :
      ν • (1 : Matrix (Fin p) (Fin p) ℝ) ≤
        (n : ℝ)⁻¹ • ∑ i : Fin n, Optimization.hessianMatrix (F_comp i) w := by
    rw [Matrix.le_iff]
    have hsum : (n : ℝ)⁻¹ • ∑ i : Fin n, Optimization.hessianMatrix (F_comp i) w - ν • 1 =
        (n : ℝ)⁻¹ • ∑ i : Fin n, (Optimization.hessianMatrix (F_comp i) w - ν • 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul]
    rw [hsum]
    exact (Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
      Matrix.PosSemidef.zero fun i _ ↦ Matrix.le_iff.mp (hF_bnds w hw i).1).smul (by positivity)
  have hH_pd (w : EuclideanSpace ℝ (Fin p)) (hw : w ∈ C) :
      (Optimization.hessianMatrix (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, F_comp i y) w).PosDef := by
    rw [hessianMatrix_avg_eq F_comp hF_diff (hFg w hw)]
    exact posDef_of_smul_one_le hν (havg_lo w hw)
  refine ⟨one_le_hessianDissim F_comp C hn hp hC hF_diff hFg hpsd hH_pd,
    csSup_le (hC.image _) fun y ⟨w, hw, hy⟩ ↦ ?_⟩
  subst hy
  rw [hessianDissimAt_eq_matrixDissim F_comp hF_diff (hFg w hw)]
  refine le_min (matrixDissim_le_samples hn (hpsd w hw) ((hessianMatrix_avg_eq F_comp hF_diff
    (hFg w hw)).symm ▸ hH_pd w hw)) ?_
  exact matrixDissim_le_one_add_div hn hν hL_nn (fun i ↦ (hpsd w hw i).isHermitian.isSymm)
    (havg_lo w hw) (fun i ↦ (hF_bnds w hw i).2)

/-- **Loewner domination from `hessianDissim`**: for `w ∈ C`,
`Optimization.hessianMatrix (F_comp i) w ≤ hessianDissim F_comp C • H(w)`. -/
theorem hessianMatrix_le_of_hessianDissim_le {F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {F : EuclideanSpace ℝ (Fin p) → ℝ} {C : Set (EuclideanSpace ℝ (Fin p))} (hn : 0 < n)
    (hF : ∀ y, F y = (n : ℝ)⁻¹ * ∑ i : Fin n, F_comp i y)
    (hf : ∀ i : Fin n, Differentiable ℝ (F_comp i))
    (hg : ∀ u ∈ C, ∀ i : Fin n, DifferentiableAt ℝ (gradient (F_comp i)) u)
    (hpsd : ∀ u ∈ C, ∀ i : Fin n, (Optimization.hessianMatrix (F_comp i) u).PosSemidef)
    (hH : ∀ u ∈ C, (Optimization.hessianMatrix F u).PosDef) {τ : ℝ}
    (hτ : hessianDissim F_comp C ≤ τ) {w : EuclideanSpace ℝ (Fin p)} (hw : w ∈ C) (i : Fin n) :
    Optimization.hessianMatrix (F_comp i) w ≤ τ • Optimization.hessianMatrix F w := by
  have hF_eq : F = fun y ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, F_comp j y := funext hF
  have hH' : ∀ u ∈ C,
      (Optimization.hessianMatrix (fun y ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, F_comp j y) u).PosDef :=
    fun u hu ↦ hF_eq ▸ hH u hu
  have havg_w : Optimization.hessianMatrix F w =
      (n : ℝ)⁻¹ • ∑ j : Fin n, Optimization.hessianMatrix (F_comp j) w :=
    hF_eq ▸ hessianMatrix_avg_eq F_comp hf (hg w hw)
  have hHw_pd : ((n : ℝ)⁻¹ • ∑ j : Fin n, Optimization.hessianMatrix (F_comp j) w).PosDef :=
    havg_w ▸ hH w hw
  have hdom := matrix_le_matrixDissim_mul hn (fun j ↦ (hpsd w hw j).isHermitian.isSymm) hHw_pd i
  have hdiss_le : matrixDissim (fun j ↦ Optimization.hessianMatrix (F_comp j) w) ≤ τ := by
    rw [← hessianDissimAt_eq_matrixDissim F_comp hf (hg w hw)]
    exact (le_csSup (bddAbove_hessianDissimAt_image F_comp C hn hf hg hpsd hH') ⟨w, hw, rfl⟩).trans
      hτ
  have hstep : matrixDissim (fun j ↦ Optimization.hessianMatrix (F_comp j) w) •
      ((n : ℝ)⁻¹ • ∑ j : Fin n, Optimization.hessianMatrix (F_comp j) w) ≤
      τ • ((n : ℝ)⁻¹ • ∑ j : Fin n, Optimization.hessianMatrix (F_comp j) w) := by
    rw [Matrix.le_iff, ← sub_smul]
    exact hHw_pd.posSemidef.smul (sub_nonneg.mpr hdiss_le)
  exact (hdom.trans hstep).trans_eq (congrArg (τ • ·) havg_w.symm)

end ObjectiveDissimilarity

/-! ### 3. Hessian Dissimilarity for GLMs (`prop:hess_sim_glm`) -/

section GLMHessianDissimilarity

variable {n p : ℕ}

/-- **Uniform GLM ridge leverage coherence** (`prop:hess_sim_glm`, `theory.tex` line 467):
`χ_⋆^ν(C) = sup_{w ∈ C} χ^ν(Φ''(A w)¹/² A)`. -/
def glmCoherence (A : Matrix (Fin n) (Fin p) ℝ) (φ'' : Fin n → ℝ → ℝ) (ν : ℝ)
    (C : Set (EuclideanSpace ℝ (Fin p))) : ℝ :=
  sSup ((fun w : EuclideanSpace ℝ (Fin p) ↦
    ridgeLeverageCoherence
      (diagonal (fun i : Fin n ↦ Real.sqrt (φ'' i ((A *ᵥ w.ofLp) i))) * A) ν) '' C)

theorem glmCoherence_def (A : Matrix (Fin n) (Fin p) ℝ) (φ'' : Fin n → ℝ → ℝ) (ν : ℝ)
    (C : Set (EuclideanSpace ℝ (Fin p))) :
    glmCoherence A φ'' ν C = sSup ((fun w : EuclideanSpace ℝ (Fin p) ↦
      ridgeLeverageCoherence
        (diagonal (fun i : Fin n ↦ Real.sqrt (φ'' i ((A *ᵥ w.ofLp) i))) * A) ν) '' C) := rfl

@[simp]
theorem glmCoherence_empty (A : Matrix (Fin n) (Fin p) ℝ) (φ'' : Fin n → ℝ → ℝ) (ν : ℝ) :
    glmCoherence A φ'' ν ∅ = 0 := by simp [glmCoherence_def]

theorem bddAbove_glmCoherence_image (A : Matrix (Fin n) (Fin p) ℝ) (φ'' : Fin n → ℝ → ℝ) {ν : ℝ}
    (hν : 0 ≤ ν) (C : Set (EuclideanSpace ℝ (Fin p))) :
    BddAbove ((fun w : EuclideanSpace ℝ (Fin p) ↦
      ridgeLeverageCoherence
        (diagonal (fun i : Fin n ↦ Real.sqrt (φ'' i ((A *ᵥ w.ofLp) i))) * A) ν) '' C) :=
  ⟨n, fun _ ⟨_w, _, hy⟩ ↦ hy ▸ ridgeLeverageCoherence_le_samples _ hν⟩

theorem glmCoherence_nonneg (A : Matrix (Fin n) (Fin p) ℝ) (φ'' : Fin n → ℝ → ℝ) {ν : ℝ}
    (hν : 0 ≤ ν) (C : Set (EuclideanSpace ℝ (Fin p))) :
    0 ≤ glmCoherence A φ'' ν C := by
  by_cases hC : C.Nonempty
  · obtain ⟨w, hw⟩ := hC
    set M := diagonal (fun i : Fin n ↦ Real.sqrt (φ'' i ((A *ᵥ w.ofLp) i))) * A
    have hnn : 0 ≤ ridgeLeverageCoherence M ν := by
      rw [ridgeLeverageCoherence_def]
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg n) (effectiveDim_nonneg M hν))
        (maxRidgeLeverageScore_nonneg M hν)
    exact hnn.trans (le_csSup (bddAbove_glmCoherence_image A φ'' hν C) ⟨w, hw, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hC, glmCoherence_empty]

private lemma glm_comp_eq_single_glmObjective (A : Matrix (Fin n) (Fin p) ℝ) (φ : Fin n → ℝ → ℝ)
    (ν : ℝ) (i : Fin n) :
    (fun u : EuclideanSpace ℝ (Fin p) ↦ φ i ((A *ᵥ u.ofLp) i) + (ν / 2) * ‖u‖ ^ 2) =
      glmObjective (Matrix.of fun _ : Fin 1 ↦ A i) (fun _ ↦ φ i) ν := by
  ext u
  have hmul : ((Matrix.of fun _ : Fin 1 ↦ A i) *ᵥ u.ofLp) 0 = (A *ᵥ u.ofLp) i := rfl
  simp [glmObjective_def, glmLoss_def, hmul]

private lemma hessianMatrix_glm_comp_eq (A : Matrix (Fin n) (Fin p) ℝ)
    {φ φ' φ'' : Fin n → ℝ → ℝ} (ν : ℝ)
    (hφ : ∀ i : Fin n, ∀ t : ℝ, HasDerivAt (φ i) (φ' i t) t)
    (hφ' : ∀ i : Fin n, ∀ t : ℝ, HasDerivAt (φ' i) (φ'' i t) t)
    (i : Fin n) (w : EuclideanSpace ℝ (Fin p)) :
    Optimization.hessianMatrix
        (fun u : EuclideanSpace ℝ (Fin p) ↦ φ i ((A *ᵥ u.ofLp) i) + (ν / 2) * ‖u‖ ^ 2) w =
      φ'' i ((A *ᵥ w.ofLp) i) • vecMulVec (A i) (A i) +
        ν • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  let A_i : Matrix (Fin 1) (Fin p) ℝ := Matrix.of fun _ ↦ A i
  have hF_eq := glm_comp_eq_single_glmObjective A φ ν i
  have hHop : TauCeti.hessianOperator
      (fun u : EuclideanSpace ℝ (Fin p) ↦ φ i ((A *ᵥ u.ofLp) i) + (ν / 2) * ‖u‖ ^ 2) w =
      toEuclideanCLM (𝕜 := ℝ) (glmRegHessian A_i (fun _ ↦ φ'' i) ν w) := by
    rw [hF_eq]
    exact hessianOperator_glmObjective A_i ν (fun _ t ↦ hφ i t) (fun _ ↦ hφ' i _)
  have hmat : glmRegHessian A_i (fun _ ↦ φ'' i) ν w =
      φ'' i ((A *ᵥ w.ofLp) i) • vecMulVec (A i) (A i) + ν • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    rw [glmRegHessian_def, glmHessian_eq_sum_vecMulVec]
    have hmul : (A_i *ᵥ w.ofLp) 0 = (A *ᵥ w.ofLp) i := rfl
    have hrow : A_i 0 = A i := rfl
    simp [hmul, hrow]
  have hsym : (glmRegHessian A_i (fun _ ↦ φ'' i) ν w).IsSymm := isSymm_glmRegHessian _ _ _ _
  apply EquivLike.injective (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ))
  rw [toEuclideanCLM_hessianMatrix_eq_adjoint, hHop, Matrix.adjoint_toEuclideanCLM,
    Matrix.conjTranspose_eq_transpose_of_trivial, hsym.eq, hmat]

private lemma vecMulVec_conj_eq {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.IsSymm)
    (c : ℝ) (a : Fin p → ℝ) :
    S * (c • vecMulVec a a) * S = c • vecMulVec (S *ᵥ a) (S *ᵥ a) := by
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  ext j k
  simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  have hSrk : S r k = S k r := congrFun (congrFun hS.eq k) r
  rw [hSrk]
  ring

private lemma maxEigenvalue_smul_vecMulVec_le {p : ℕ} [Nonempty (Fin p)] (u : Fin p → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hSym : (c • vecMulVec u u).IsSymm) :
    hSym.maxEigenvalue ≤ c * (u ⬝ᵥ u) := by
  refine hSym.maxEigenvalue_le_of_forall_le_dotProduct fun v ↦ ?_
  have hquad : v ⬝ᵥ ((c • vecMulVec u u) *ᵥ v) = c * (u ⬝ᵥ v) ^ 2 := by
    simp only [smul_mulVec, dotProduct_smul, smul_eq_mul, vecMulVec_mulVec,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    rw [dotProduct_comm v u]; ring
  have hcs : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
    have hinner := abs_real_inner_le_norm (WithLp.toLp 2 u) (WithLp.toLp 2 v)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hinner 2
    rw [sq_abs, mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at hsq
    simpa only [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm v u] using hsq
  rw [hquad, mul_assoc]
  exact mul_le_mul_of_nonneg_left hcs hc

private lemma row_dot_differentiableAt (A : Matrix (Fin n) (Fin p) ℝ) (i : Fin n)
    (w : EuclideanSpace ℝ (Fin p)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin p) ↦ (A *ᵥ x.ofLp) i)
      (innerSL ℝ (WithLp.toLp 2 (A i))) w := by
  have heq : (fun x : EuclideanSpace ℝ (Fin p) ↦ (A *ᵥ x.ofLp) i) =
      ⇑(innerSL ℝ (WithLp.toLp 2 (A i))) := by
    ext x; simp [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, mulVec,
      dotProduct, mul_comm]
  rw [heq]; exact (innerSL ℝ (WithLp.toLp 2 (A i))).hasFDerivAt

/-- **Hessian dissimilarity bound for GLMs (`prop:hess_sim_glm`, `theory.tex` lines 458–472)**:
for `F_comp i w = φ_i((A w)_i) + (ν / 2) * ‖w‖^2` with `0 < n`, `0 < ν`, `0 < B`, and
`0 ≤ φ''_i(t) ≤ B`, `hessianDissim F_comp C ≤ 1 + glmCoherence A φ'' ν C * effectiveDim A (ν / B)`
on any set `C`. -/
theorem hessianDissim_glm_le (A : Matrix (Fin n) (Fin p) ℝ) {φ φ' φ'' : Fin n → ℝ → ℝ}
    (C : Set (EuclideanSpace ℝ (Fin p))) {ν B : ℝ} (hn : 0 < n) (hν : 0 < ν) (hB : 0 < B)
    (hφ : ∀ i : Fin n, ∀ t : ℝ, HasDerivAt (φ i) (φ' i t) t)
    (hφ' : ∀ i : Fin n, ∀ t : ℝ, HasDerivAt (φ' i) (φ'' i t) t)
    (hφ'' : ∀ i : Fin n, ∀ t : ℝ, 0 ≤ φ'' i t ∧ φ'' i t ≤ B) :
    let F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ :=
      fun i w ↦ φ i ((A *ᵥ w.ofLp) i) + (ν / 2) * ‖w‖ ^ 2
    hessianDissim F_comp C ≤ 1 + glmCoherence A φ'' ν C * effectiveDim A (ν / B) := by
  intro F_comp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hF_diff : ∀ i : Fin n, Differentiable ℝ (F_comp i) := fun i u ↦
    ((hφ i _).comp_hasFDerivAt u (row_dot_differentiableAt A i u)).differentiableAt.add
      ((hasStrictFDerivAt_norm_sq u).differentiableAt.const_mul _)
  have hFg : ∀ u, ∀ i : Fin n, DifferentiableAt ℝ (gradient (F_comp i)) u := fun u i ↦ by
    rw [show F_comp i = glmObjective (Matrix.of fun _ : Fin 1 ↦ A i) (fun _ ↦ φ i) ν from
      glm_comp_eq_single_glmObjective A φ ν i]
    exact (hasFDerivAt_gradient_glmObjective (Matrix.of fun _ : Fin 1 ↦ A i) ν
      (fun _ t ↦ hφ i t) (fun _ ↦ hφ' i _)).differentiableAt
  by_cases hC : C.Nonempty
  · by_cases hp : Nonempty (Fin p)
    · refine csSup_le (hC.image _) fun y ⟨w, hw, hy⟩ ↦ ?_
      subst hy
      rw [hessianDissimAt_eq_matrixDissim F_comp hF_diff (fun i ↦ hFg w i)]
      let M_w : Matrix (Fin n) (Fin p) ℝ :=
        diagonal (fun i : Fin n ↦ Real.sqrt (φ'' i ((A *ᵥ w.ofLp) i))) * A
      have hH_eq : (n : ℝ)⁻¹ • ∑ i : Fin n, Optimization.hessianMatrix (F_comp i) w =
          glmRegHessian A φ'' ν w := by
        have hcomp_eq (i : Fin n) : Optimization.hessianMatrix (F_comp i) w =
            φ'' i ((A *ᵥ w.ofLp) i) • vecMulVec (A i) (A i) + ν • 1 :=
          hessianMatrix_glm_comp_eq A ν hφ hφ' i w
        rw [Finset.sum_congr rfl fun i _ ↦ hcomp_eq i]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul,
          glmRegHessian_def, glmHessian_eq_sum_vecMulVec]
      have hH_pd : (glmRegHessian A φ'' ν w).PosDef :=
        posDef_glmRegHessian hν fun i ↦ (hφ'' i _).1
      set H := glmRegHessian A φ'' ν w
      set S := (CFC.sqrt H)⁻¹
      have hS_symm : S.IsSymm := by
        have hsymm : (CFC.sqrt H)ᵀ = CFC.sqrt H := by
          simpa only [conjTranspose_eq_transpose_of_trivial] using
            (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian.eq
        rw [Matrix.IsSymm, transpose_nonsing_inv, hsymm]
      have hH_gram : H = (n : ℝ)⁻¹ • (M_wᵀ * M_w + ((n : ℝ) * ν) • 1) := by
        dsimp only [H, glmRegHessian_def, glmHessian_def, M_w]
        rw [smul_add, smul_smul, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul,
          transpose_mul_glmHessianDiag_mul_eq_gram fun i ↦ (hφ'' i _).1]
      have hH_inv_gram : H⁻¹ =
          (n : ℝ) • (M_wᵀ * M_w + ((n : ℝ) * ν) • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ := by
        have hG_pd := posDef_transpose_mul_self_add_smul_one M_w (mul_pos hn_pos hν)
        conv_lhs =>
          rw [hH_gram, inv_smul_posDef_real hG_pd (inv_pos.mpr hn_pos), inv_inv]
      have hν_le_H : ν • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ H := by
        rw [Matrix.le_iff, show H - ν • 1 = glmHessian A φ'' w by
          dsimp only [H]; rw [glmRegHessian_def, add_sub_cancel_right]]
        exact posSemidef_glmHessian fun i ↦ (hφ'' i _).1
      have hν_inv : ν • H⁻¹ ≤ (1 : Matrix (Fin p) (Fin p) ℝ) := by
        have hinv := ((PosDef.one (n := Fin p) (R := ℝ)).smul hν).inv_le_inv hν_le_H
        rw [inv_smul_posDef_real (PosDef.one (n := Fin p) (R := ℝ)) hν, inv_one] at hinv
        have hsm := (Matrix.le_iff.mp hinv).smul hν.le
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hν.ne', one_smul] at hsm
        exact Matrix.le_iff.mpr hsm
      have hSS_symm : (S * S).IsSymm := by rw [Matrix.IsSymm, transpose_mul, hS_symm.eq]
      have hN_symm : (ν • (S * S)).IsSymm := hSS_symm.smul ν
      have hN_le : hN_symm.maxEigenvalue ≤ 1 := by
        refine hN_symm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
        have hle' : ν • (S * S) ≤ (1 : Matrix (Fin p) (Fin p) ℝ) := by
          rwa [inv_sqrt_mul_inv_sqrt_eq_inv hH_pd]
        have hq := (Matrix.le_iff.mp hle').dotProduct_mulVec_nonneg c
        rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, sub_nonneg] at hq
        simpa only [one_mul] using hq
      simp only [matrixDissim_def, hn, ↓reduceDIte, Finset.sup'_le_iff, Finset.mem_univ,
        forall_const]
      intro i
      simp only [hH_eq]
      have hcomp_i := hessianMatrix_glm_comp_eq A ν hφ hφ' i w
      have hM_i : S * Optimization.hessianMatrix (F_comp i) w * S =
          φ'' i ((A *ᵥ w.ofLp) i) • vecMulVec (S *ᵥ A i) (S *ᵥ A i) + ν • (S * S) := by
        rw [hcomp_i, Matrix.mul_add, Matrix.add_mul,
          vecMulVec_conj_eq hS_symm (φ'' i ((A *ᵥ w.ofLp) i)) (A i),
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      have hR_symm : (φ'' i ((A *ᵥ w.ofLp) i) • vecMulVec (S *ᵥ A i) (S *ᵥ A i)).IsSymm := by
        ext j k; simp [vecMulVec_apply, mul_comm]
      have hSum_eq : symmPart (S * Optimization.hessianMatrix (F_comp i) w * S) =
          φ'' i ((A *ᵥ w.ofLp) i) • vecMulVec (S *ᵥ A i) (S *ᵥ A i) + ν • (S * S) := by
        rw [hM_i, symmPart_eq_self (hR_symm.add hN_symm)]
      have hadd_le :
          (isSymm_symmPart (S * Optimization.hessianMatrix (F_comp i) w * S)).maxEigenvalue ≤
            hR_symm.maxEigenvalue + hN_symm.maxEigenvalue := by
        have heig :
            (isSymm_symmPart (S * Optimization.hessianMatrix (F_comp i) w * S)).maxEigenvalue =
              (hR_symm.add hN_symm).maxEigenvalue := by congr 1
        exact heig ▸ IsSymm.maxEigenvalue_add_le hR_symm hN_symm
      have hdot_eq : φ'' i ((A *ᵥ w.ofLp) i) * ((S *ᵥ A i) ⬝ᵥ (S *ᵥ A i)) =
          (n : ℝ) * ridgeLeverageScore M_w ν i := by
        have hSdot : (S *ᵥ A i) ⬝ᵥ (S *ᵥ A i) = A i ⬝ᵥ ((S * S) *ᵥ A i) := by
          rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hS_symm.eq, Matrix.mulVec_mulVec,
            dotProduct_comm]
        have hMi : M_w i = Real.sqrt (φ'' i ((A *ᵥ w.ofLp) i)) • A i := by
          ext j; simp [M_w, diagonal_mul, Pi.smul_apply, smul_eq_mul]
        have hMi_dot : M_w i ⬝ᵥ (H⁻¹ *ᵥ M_w i) =
            φ'' i ((A *ᵥ w.ofLp) i) * (A i ⬝ᵥ (H⁻¹ *ᵥ A i)) := by
          rw [hMi, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
            ← mul_assoc, Real.mul_self_sqrt (hφ'' i _).1]
        rw [hSdot, inv_sqrt_mul_inv_sqrt_eq_inv hH_pd, ← hMi_dot, hH_inv_gram,
          smul_mulVec, dotProduct_smul, smul_eq_mul, ridgeLeverageScore_eq_inv hn hν i]
      have hR_le : hR_symm.maxEigenvalue ≤ (n : ℝ) * ridgeLeverageScore M_w ν i :=
        (maxEigenvalue_smul_vecMulVec_le (S *ᵥ A i) (hφ'' i _).1 hR_symm).trans_eq hdot_eq
      have hcomb_rls : (n : ℝ) * ridgeLeverageScore M_w ν i ≤
          glmCoherence A φ'' ν C * effectiveDim A (ν / B) := by
        have h1 : ridgeLeverageScore M_w ν i ≤ maxRidgeLeverageScore M_w ν :=
          ridgeLeverageScore_le_maxRidgeLeverageScore M_w ν i
        by_cases hd0 : effectiveDim M_w ν = 0
        · have hM0 : M_w = 0 := by
            by_contra hne
            exact (effectiveDim_pos_of_ne_zero hne hn hν).ne' hd0
          have h1' : ridgeLeverageScore M_w ν i ≤ 0 := by
            simp [hM0]
          have h0 : (n : ℝ) * ridgeLeverageScore M_w ν i ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hn_pos.le h1'
          exact h0.trans (mul_nonneg (glmCoherence_nonneg A φ'' hν.le C)
            (effectiveDim_nonneg A (div_pos hν hB).le))
        · calc (n : ℝ) * ridgeLeverageScore M_w ν i
              ≤ (n : ℝ) * maxRidgeLeverageScore M_w ν :=
                mul_le_mul_of_nonneg_left h1 hn_pos.le
            _ = ridgeLeverageCoherence M_w ν * effectiveDim M_w ν :=
                (ridgeLeverageCoherence_mul_effectiveDim hd0).symm
            _ ≤ glmCoherence A φ'' ν C * effectiveDim A (ν / B) := by
                have hcoh : ridgeLeverageCoherence M_w ν ≤ glmCoherence A φ'' ν C :=
                  le_csSup (bddAbove_glmCoherence_image A φ'' hν.le C) ⟨w, hw, rfl⟩
                have hdeff : effectiveDim M_w ν ≤ effectiveDim A (ν / B) :=
                  effectiveDim_diag_mul_le A hn hν hB (fun j ↦ hφ'' j _)
                exact mul_le_mul hcoh hdeff (effectiveDim_nonneg M_w hν.le)
                  (glmCoherence_nonneg A φ'' hν.le C)
      linarith
    · have _ : IsEmpty (Fin p) := not_nonempty_iff.mp hp
      refine csSup_le (hC.image _) fun y ⟨w, _, hy⟩ ↦ ?_
      subst hy
      rw [hessianDissimAt_eq_matrixDissim F_comp hF_diff (fun i ↦ hFg w i)]
      simp only [matrixDissim_def, hn, ↓reduceDIte, Finset.sup'_le_iff, Finset.mem_univ,
        forall_const]
      intro i
      rw [IsSymm.maxEigenvalue_def, Set.range_eq_empty, Real.sSup_empty]
      exact (add_nonneg zero_le_one (mul_nonneg (glmCoherence_nonneg A φ'' hν.le C)
        (effectiveDim_nonneg A (div_pos hν hB).le)))
  · rw [Set.not_nonempty_iff_eq_empty.mp hC, hessianDissim_empty]
    exact add_nonneg zero_le_one (mul_nonneg (glmCoherence_nonneg A φ'' hν.le ∅)
      (effectiveDim_nonneg A (div_pos hν hB).le))

/-- Least-squares / logistic-regression specialization (`B = 1`) of `hessianDissim_glm_le`
(`prop:hess_sim_glm`, `theory.tex` lines 468–471): when `0 ≤ φ''_i(t) ≤ 1`,
`hessianDissim F_comp C ≤ 1 + glmCoherence A φ'' ν C * effectiveDim A ν`. -/
theorem hessianDissim_glm_le_one (A : Matrix (Fin n) (Fin p) ℝ) {φ φ' φ'' : Fin n → ℝ → ℝ}
    (C : Set (EuclideanSpace ℝ (Fin p))) {ν : ℝ} (hn : 0 < n) (hν : 0 < ν)
    (hφ : ∀ i : Fin n, ∀ t : ℝ, HasDerivAt (φ i) (φ' i t) t)
    (hφ' : ∀ i : Fin n, ∀ t : ℝ, HasDerivAt (φ' i) (φ'' i t) t)
    (hφ'' : ∀ i : Fin n, ∀ t : ℝ, 0 ≤ φ'' i t ∧ φ'' i t ≤ 1) :
    let F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ :=
      fun i w ↦ φ i ((A *ᵥ w.ofLp) i) + (ν / 2) * ‖w‖ ^ 2
    hessianDissim F_comp C ≤ 1 + glmCoherence A φ'' ν C * effectiveDim A ν := by
  simpa only [div_one] using hessianDissim_glm_le A C hn hν one_pos hφ hφ' hφ''

end GLMHessianDissimilarity

/-! ### 4. Concrete `Fin 2` Non-Vacuity Witness -/

section Witnesses

/-- **Concrete `Fin 2` non-vacuity witness** verifying `hessianDissim`,
`1 ≤ τ ≤ min n (1 + L_max / ν)`, component Hessian Loewner domination `H_i ≤ τ • H`, and the GLM
bound `prop:hess_sim_glm` on anisotropic `A = diagonal ![2, 1]` with `φ_i(t) = (1 / 2) * t ^ 2`
and `ν = 1 / 2`. -/
theorem exists_hessian_dissim_witness_fin_two :
    Nontrivial (Fin 2) ∧
      let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
      let φ : Fin 2 → ℝ → ℝ := fun _ t ↦ (1 / 2 : ℝ) * t ^ 2
      let φ'' : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1
      let F_comp : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
        fun i w ↦ φ i ((A *ᵥ w.ofLp) i) + ((1 / 2 : ℝ) / 2) * ‖w‖ ^ 2
      let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, F_comp i w
      Optimization.hessianMatrix (F_comp 0) 0 ≠ Optimization.hessianMatrix (F_comp 1) 0 ∧
        1 ≤ hessianDissim F_comp Set.univ ∧
        hessianDissim F_comp Set.univ ≤ min (2 : ℝ) (1 + (4 : ℝ) / (1 / 2)) ∧
        hessianDissim F_comp Set.univ ≤
          1 + glmCoherence A φ'' (1 / 2) Set.univ * effectiveDim A (1 / 2) ∧
        (∀ i : Fin 2, Optimization.hessianMatrix (F_comp i) 0 ≤
          hessianDissim F_comp Set.univ • Optimization.hessianMatrix F 0) := by
  refine ⟨⟨0, 1, by decide⟩, ?_⟩
  set A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
  set φ : Fin 2 → ℝ → ℝ := fun _ t ↦ (1 / 2 : ℝ) * t ^ 2
  set φ' : Fin 2 → ℝ → ℝ := fun _ t ↦ t
  set φ'' : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1
  set f_comp : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i w ↦ φ i ((A *ᵥ w.ofLp) i)
  set F_comp : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun i w ↦ f_comp i w + ((1 / 2 : ℝ) / 2) * ‖w‖ ^ 2
  set F : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, F_comp i w
  have hφ : ∀ i : Fin 2, ∀ t : ℝ, HasDerivAt (φ i) (φ' i t) t := fun i t ↦ by
    simpa [φ, φ'] using ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))
  have hφ' : ∀ i : Fin 2, ∀ t : ℝ, HasDerivAt (φ' i) (φ'' i t) t := fun _ t ↦
    hasDerivAt_id t
  have hH0 : Optimization.hessianMatrix (F_comp 0) 0 = diagonal ![9 / 2, 1 / 2] := by
    rw [hessianMatrix_glm_comp_eq A (1 / 2) hφ hφ' 0 0]
    ext j k; fin_cases j <;> fin_cases k <;> simp [φ'', A, vecMulVec_apply]; norm_num
  have hH1 : Optimization.hessianMatrix (F_comp 1) 0 = diagonal ![1 / 2, 3 / 2] := by
    rw [hessianMatrix_glm_comp_eq A (1 / 2) hφ hφ' 1 0]
    ext j k; fin_cases j <;> fin_cases k <;> simp [φ'', A, vecMulVec_apply]; norm_num
  have hH_ne :
      Optimization.hessianMatrix (F_comp 0) 0 ≠ Optimization.hessianMatrix (F_comp 1) 0 := by
    intro h; have h00 := congrFun (congrFun h 0) 0; rw [hH0, hH1] at h00; norm_num at h00
  have hf_diff : ∀ i : Fin 2, Differentiable ℝ (f_comp i) := fun i w ↦
    ((hφ i _).comp_hasFDerivAt w (row_dot_differentiableAt A i w)).differentiableAt
  have hf_grad (i : Fin 2) (w : EuclideanSpace ℝ (Fin 2)) :
      gradient (f_comp i) w = (A *ᵥ w.ofLp) i • WithLp.toLp 2 (A i) := by
    have h1 : HasGradientAt (f_comp i) ((A *ᵥ w.ofLp) i • WithLp.toLp 2 (A i)) w := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine ((hφ i _).comp_hasFDerivAt w (row_dot_differentiableAt A i w)).congr_fderiv ?_
      ext v; simp [φ', innerSL_apply_apply]
    exact h1.gradient
  have hf_gdiff : ∀ w : EuclideanSpace ℝ (Fin 2), ∀ i : Fin 2,
      DifferentiableAt ℝ (gradient (f_comp i)) w := fun w i ↦ by
    rw [funext (hf_grad i)]
    exact (row_dot_differentiableAt A i w).differentiableAt.smul_const _
  have hf_conv : ∀ i : Fin 2, ConvexOn ℝ Set.univ (f_comp i) := fun i ↦ by
    have heq : f_comp i = (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) ∘
        ⇑(innerSL ℝ (WithLp.toLp 2 (A i))).toLinearMap := by
      ext x; simp [f_comp, φ, EuclideanSpace.inner_eq_star_dotProduct, mulVec, dotProduct, mul_comm]
    rw [heq]
    have hsq : ConvexOn ℝ Set.univ (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) :=
      (even_two.convexOn_pow).smul (by norm_num)
    exact hsq.comp_linearMap _
  have hf_smooth : ∀ i : Fin 2,
      TauCeti.HasLipschitzGrad 4 (f_comp i) (gradient (f_comp i)) := fun i ↦ by
    rw [PaperLib.Optimization.hasLipschitzGrad_gradient_iff]
    refine ⟨by norm_num, hf_diff i, fun x y ↦ ?_⟩
    rw [hf_grad i x, hf_grad i y, ← sub_smul, norm_smul, Real.norm_eq_abs]
    have hsub : (A *ᵥ x.ofLp) i - (A *ᵥ y.ofLp) i = (A *ᵥ (x - y).ofLp) i := by
      rw [show (x - y).ofLp = x.ofLp - y.ofLp from rfl, mulVec_sub, Pi.sub_apply]
    rw [hsub]
    have hAi_le : ‖WithLp.toLp 2 (A i)‖ ≤ 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      refine (Real.sqrt_le_sqrt (by fin_cases i <;> simp [A]; norm_num :
        ‖(WithLp.toLp 2 (A i)).ofLp 0‖ ^ 2 +
          ‖(WithLp.toLp 2 (A i)).ofLp 1‖ ^ 2 ≤ 4)).trans_eq ?_
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hdiff_le : |(A *ᵥ (x - y).ofLp) i| ≤ 2 * ‖x - y‖ := by
      have hid : (A *ᵥ (x - y).ofLp) i = ⟪WithLp.toLp 2 (A i), x - y⟫_ℝ := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, mulVec, dotProduct, mul_comm]
      rw [hid]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hAi_le (norm_nonneg _))
    calc |(A *ᵥ (x - y).ofLp) i| * ‖WithLp.toLp 2 (A i)‖
        ≤ (2 * ‖x - y‖) * 2 := mul_le_mul hdiff_le hAi_le (norm_nonneg _) (by positivity)
      _ = 4 * ‖x - y‖ := by ring
  have hmin := hessianDissim_le_min f_comp Set.univ (by decide : 0 < 2) (by decide : 0 < 2)
    ⟨0, Set.mem_univ 0⟩ (by norm_num : (0 : ℝ) < 1 / 2) hf_conv hf_smooth
    (fun _ ↦ le_rfl) (fun w _ i ↦ hf_gdiff w i)
  have hglm := hessianDissim_glm_le_one A Set.univ (by decide : 0 < 2)
    (by norm_num : (0 : ℝ) < 1 / 2) hφ hφ' (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩)
  have hF_diff : ∀ i : Fin 2, Differentiable ℝ (F_comp i) := fun i ↦
    differentiable_add_half_mul_norm_sq (hf_diff i) (1 / 2)
  have hFg : ∀ u ∈ Set.univ, ∀ i : Fin 2, DifferentiableAt ℝ (gradient (F_comp i)) u :=
    fun u _ i ↦ differentiableAt_gradient_add_half_mul_norm_sq (hf_diff i) (hf_gdiff u i) (1 / 2)
  have hpsd : ∀ u ∈ Set.univ, ∀ i : Fin 2, (Optimization.hessianMatrix (F_comp i) u).PosSemidef :=
    fun u _ i ↦ by
      have hm := hessianMatrix_glm_comp_eq A (1 / 2) hφ hφ' i u
      dsimp only [F_comp, f_comp]; rw [hm]
      refine Matrix.PosSemidef.add ?_ (PosSemidef.one.smul (by norm_num))
      simpa only [φ'', one_smul, star_trivial] using posSemidef_vecMulVec_self_star (A i)
  have hH_pd : ∀ u ∈ Set.univ, (Optimization.hessianMatrix F u).PosDef := fun u hu ↦ by
    have hFav : Optimization.hessianMatrix F u =
        (2 : ℝ)⁻¹ • ∑ i : Fin 2, Optimization.hessianMatrix (F_comp i) u := by
      dsimp only [F]; exact hessianMatrix_avg_eq F_comp hF_diff (hFg u hu)
    rw [hFav]
    have hlo : (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
        (2 : ℝ)⁻¹ • ∑ i : Fin 2, Optimization.hessianMatrix (F_comp i) u := by
      rw [Matrix.le_iff]
      have hsub : (2 : ℝ)⁻¹ • ∑ i : Fin 2, Optimization.hessianMatrix (F_comp i) u -
          (1 / 2 : ℝ) • 1 =
          (2 : ℝ)⁻¹ • ∑ i : Fin 2, (Optimization.hessianMatrix (F_comp i) u - (1 / 2 : ℝ) • 1) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul]
        norm_num
      rw [hsub]
      refine (Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
        Matrix.PosSemidef.zero fun i _ ↦ ?_).smul (by norm_num)
      dsimp only [F_comp, f_comp]
      rw [hessianMatrix_glm_comp_eq A (1 / 2) hφ hφ' i u, add_sub_cancel_right]
      simpa [φ'', star_trivial] using posSemidef_vecMulVec_self_star (A i)
    exact posDef_of_smul_one_le (by norm_num) hlo
  have hdom : ∀ i : Fin 2, Optimization.hessianMatrix (F_comp i) 0 ≤
      hessianDissim F_comp Set.univ • Optimization.hessianMatrix F 0 := fun i ↦
    hessianMatrix_le_of_hessianDissim_le (by decide) (fun _ ↦ rfl) hF_diff hFg hpsd hH_pd
      le_rfl (Set.mem_univ 0) i
  exact ⟨hH_ne, hmin.1, hmin.2, hglm, hdom⟩

end Witnesses

end Papers.arxiv_2309_02014
