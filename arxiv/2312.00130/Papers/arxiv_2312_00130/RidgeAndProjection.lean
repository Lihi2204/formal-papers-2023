module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Parzer, Peter Filzmoser, Laura
   Vana-Gür, "Sparse Data-Driven Random Projection in Regression for High-Dimensional Data",
   arXiv:2312.00130 (v2), https://arxiv.org/abs/2312.00130, DOI:
   https://doi.org/10.52933/jdssv.v5i5.138. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00130.Defs

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Ridge Equivalence, HOLP Optimality, CW Projection, and SPAR Metrics (`arXiv:2312.00130v2`)

Formalization of Lemmas 1–3, Ridge limits, Example 1 compound symmetry spectrum and SNR witness,
Clarkson--Woodruff orthogonal projections, proportional diagonal recovery, and SPAR metrics.

## Main declarations

- `Papers.arxiv_2312_00130.altRidge_eq_ridge`, `tendsto_ridgeEstimate_zero_right`,
  `tendsto_altRidgeEstimate_zero_right`, `tendsto_smul_ridgeEstimate_atTop`: Lemma 1 (Woodbury
  equivalence of Ridge forms) and `λ → 0⁺`, `λ → +∞` limits for
  `ProbabilityTheory.ridgeEstimate`.
- `Papers.arxiv_2312_00130.holp_rank_implies_le`, `exists_posDef_mul_transpose_not_lt`,
  `holpEstimate_min_norm`, `isMinOn_holpEstimate_iff`: Lemma 2 (minimum-norm optimality and
  uniqueness of HOLP) and the `n = p = 1` boundary note for `p > n`.
- `Papers.arxiv_2312_00130.cwProjMatrix_countSketchMatrix_mulVec_apply`,
  `cwProjMatrix_effectiveCWMatrix_mulVec_apply`, `cwProjMatrix_proportionalDiag_mulVec`,
  `exists_countSketchMatrix_proportionalDiag_transpose_mulVec`,
  `cwProjMatrix_effective_proportionalDiag_mulVec`: Lemma 3 and exact proportional recovery.
- `Papers.arxiv_2312_00130.compoundSymmetryMatrix_posDef`,
  `smallestEigenvalue_compoundSymmetryMatrix`, `largestEigenvalue_compoundSymmetryMatrix`,
  `eigenvalues₀_compoundSymmetryMatrix_of_pos`, `example1_snr_witness`: Example 1 compound
  symmetry spectrum (via `Optimization.smallestEigenvalue` / `Optimization.largestEigenvalue`) and
  SNR witness.
- `Papers.arxiv_2312_00130.hardThreshold_zero_iff`, `activeSet_sparEnsembleEstimate_subset`,
  `rMSPE_nonneg`, `precisionScore_le_one`, `recallScore_le_one`, `f1Score_le_one`: SPAR
  thresholding and metric bounds.

## Source correspondence

From `ArxivParzerSPAR.tex` (`arXiv:2312.00130v2`):

- `Lemma 1`, `\S 2.1`: `altRidge_eq_ridge` and Ridge limits.
- `Lemma 2`: `holpEstimate_min_norm`, `isMinOn_holpEstimate_iff`,
  `holp_rank_implies_le`.
- `Example 1`: `smallestEigenvalue_compoundSymmetryMatrix`,
  `largestEigenvalue_compoundSymmetryMatrix`, `eigenvalues₀_compoundSymmetryMatrix_of_pos`,
  `example1_snr_witness`.
- `Lemma 3`, `\S 2.2`: `cwProjMatrix_countSketchMatrix_mulVec_apply`,
  `cwProjMatrix_proportionalDiag_mulVec`.
- `\S 2.4`, `\S 3.2`: SPAR and
  evaluation metric bounds.

## Formalization Notes

See `README.md#formalization-notes` (`exists_posDef_mul_transpose_not_lt`).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped Matrix

namespace Papers.arxiv_2312_00130

/-! ### Lemma 1: Alternative Ridge Form and Asymptotic Limits -/

/-- For `λ > 0`, `λ I_n + X Xᵀ` is positive definite. -/
theorem posDef_smul_one_add_mul_transpose {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ}
    (hlam : 0 < lam) : (lam • (1 : Matrix (Fin n) (Fin n) ℝ) + X * Xᵀ).PosDef :=
  ((Matrix.PosDef.one (n := Fin n) (R := ℝ)).smul hlam).add_posSemidef (by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose X)

/-- Woodbury inverse decomposition of `(ProbabilityTheory.ridgeMatrix X lam)⁻¹` for `λ > 0`. -/
theorem inv_ridgeMatrix {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (ProbabilityTheory.ridgeMatrix X lam)⁻¹ =
      lam⁻¹ • ((1 : Matrix (Fin p) (Fin p) ℝ) -
        lam⁻¹ • (Xᵀ * ((1 : Matrix (Fin n) (Fin n) ℝ) + lam⁻¹ • (X * Xᵀ))⁻¹ * X)) := by
  have hPinv : (lam • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ = lam⁻¹ • 1 :=
    Matrix.inv_eq_right_inv (by simp [smul_smul, hlam.ne'])
  have hW := ((Matrix.PosDef.one (n := Fin p) (R := ℝ)).smul hlam)
    |>.woodbury_inv_add_div_smul_conjTranspose_mul_self (d := (1 : ℝ)) (μ := (1 : ℝ))
      zero_lt_one zero_le_one X
  simp only [RCLike.ofReal_real_eq_id, id_eq, div_one, one_smul,
    Matrix.conjTranspose_eq_transpose_of_trivial] at hW
  rw [ProbabilityTheory.ridgeMatrix_def, ProbabilityTheory.gramMatrix_def, add_comm (Xᵀ * X),
    hW, hPinv]
  ext i j; simp [Matrix.mul_smul, Matrix.smul_mul]; ring

/-- Woodbury equivalence of primal and dual Ridge estimators for `λ > 0`:
`ProbabilityTheory.ridgeEstimate X y lam = altRidgeEstimate X y lam`. -/
theorem altRidge_eq_ridge {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) {lam : ℝ}
    (hlam : 0 < lam) : ProbabilityTheory.ridgeEstimate X y lam = altRidgeEstimate X y lam := by
  have hdet : IsUnit (lam • (1 : Matrix (Fin n) (Fin n) ℝ) + X * Xᵀ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_smul_one_add_mul_transpose X hlam).isUnit
  have hscale_inv : ((1 : Matrix (Fin n) (Fin n) ℝ) + lam⁻¹ • (X * Xᵀ))⁻¹ =
      lam • (lam • (1 : Matrix (Fin n) (Fin n) ℝ) + X * Xᵀ)⁻¹ := by
    rw [show (1 : Matrix (Fin n) (Fin n) ℝ) + lam⁻¹ • (X * Xᵀ) =
        lam⁻¹ • (lam • 1 + X * Xᵀ) by simp [smul_add, smul_smul, hlam.ne']]
    exact Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul,
        Matrix.mul_nonsing_inv _ hdet])
  have hsplit : (X * Xᵀ) *ᵥ y = (lam • (1 : Matrix (Fin n) (Fin n) ℝ) + X * Xᵀ) *ᵥ y -
      lam • y := by simp [Matrix.add_mulVec, Matrix.smul_mulVec]
  rw [ProbabilityTheory.ridgeEstimate_def, altRidgeEstimate_def, inv_ridgeMatrix X hlam,
    hscale_inv]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mul_assoc Xᵀ,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec y X Xᵀ, hsplit,
    Matrix.mulVec_sub, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec y (lam • (1 : Matrix (Fin n) (Fin n) ℝ) + X * Xᵀ)⁻¹ _,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul]
  ext i; simp [hlam.ne']

private lemma continuousAt_matrix_inv_of_isUnit_det {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsUnit A.det) :
    ContinuousAt (Inv.inv : Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ) A :=
  continuousAt_matrix_inv A <| by
    simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ (isUnit_iff_ne_zero.mp hA)

private lemma tendsto_add_smul_inv_zero_right {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ)
    (hA : A.PosDef) :
    Tendsto (fun lam : ℝ ↦ (A + lam • B)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) (nhds A⁻¹) := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  have hcont : ContinuousAt (fun lam : ℝ ↦ (A + lam • B)⁻¹) 0 :=
    ContinuousAt.comp (g := Inv.inv) (by simpa using continuousAt_matrix_inv_of_isUnit_det hdet)
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Right-hand limit `ProbabilityTheory.ridgeEstimate X y λ → multipleOlsEstimate X y` as
`λ → 0⁺`. -/
theorem tendsto_ridgeEstimate_zero_right {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (hX : (ProbabilityTheory.gramMatrix X).PosDef) :
    Tendsto (ProbabilityTheory.ridgeEstimate X y) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (ProbabilityTheory.multipleOlsEstimate X y)) := by
  rw [show ProbabilityTheory.ridgeEstimate X y = fun lam ↦
      (ProbabilityTheory.gramMatrix X + lam • 1)⁻¹ *ᵥ (Xᵀ *ᵥ y) from funext fun lam ↦ by
      rw [ProbabilityTheory.ridgeEstimate_def, ProbabilityTheory.ridgeMatrix_def],
    ProbabilityTheory.multipleOlsEstimate_def]
  exact (continuous_id.matrix_mulVec continuous_const).continuousAt.tendsto.comp
    (tendsto_add_smul_inv_zero_right _ 1 hX)

/-- Right-hand limit `altRidgeEstimate X y λ → holpEstimate X y` as `λ → 0⁺`. -/
theorem tendsto_altRidgeEstimate_zero_right {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (hX : (X * Xᵀ).PosDef) :
    Tendsto (altRidgeEstimate X y) (nhdsWithin 0 (Set.Ioi 0)) (nhds (holpEstimate X y)) := by
  have hlin : Continuous fun A : Matrix (Fin n) (Fin n) ℝ ↦ Xᵀ *ᵥ (A *ᵥ y) :=
    continuous_const.matrix_mulVec (continuous_id.matrix_mulVec continuous_const)
  rw [show altRidgeEstimate X y = fun lam ↦ Xᵀ *ᵥ ((X * Xᵀ + lam • 1)⁻¹ *ᵥ y) from
      funext fun lam ↦ by rw [altRidgeEstimate_def, add_comm], holpEstimate_def]
  exact hlin.continuousAt.tendsto.comp (tendsto_add_smul_inv_zero_right _ 1 hX)

/-- Large-penalty limit `λ • ProbabilityTheory.ridgeEstimate X y λ → Xᵀ *ᵥ y` as `λ → +∞`. -/
theorem tendsto_smul_ridgeEstimate_atTop {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) :
    Tendsto (fun lam : ℝ ↦ lam • ProbabilityTheory.ridgeEstimate X y lam)
      Filter.atTop (nhds (Xᵀ *ᵥ y)) := by
  have hev : ∀ᶠ lam : ℝ in Filter.atTop, lam • ProbabilityTheory.ridgeEstimate X y lam =
      (lam⁻¹ • ProbabilityTheory.gramMatrix X + 1)⁻¹ *ᵥ (Xᵀ *ᵥ y) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hdet : IsUnit (ProbabilityTheory.ridgeMatrix X lam).det :=
      ProbabilityTheory.isUnit_det_ridgeMatrix X hlam
    have hinv_eq : lam • (ProbabilityTheory.ridgeMatrix X lam)⁻¹ =
        (lam⁻¹ • ProbabilityTheory.gramMatrix X + (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ :=
      (Matrix.inv_eq_right_inv <| by
        rw [show lam⁻¹ • ProbabilityTheory.gramMatrix X + (1 : Matrix (Fin p) (Fin p) ℝ) =
            lam⁻¹ • ProbabilityTheory.ridgeMatrix X lam by
          rw [ProbabilityTheory.ridgeMatrix_def, smul_add, smul_smul, inv_mul_cancel₀ hlam.ne',
            one_smul],
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul,
          Matrix.mul_nonsing_inv _ hdet]).symm
    rw [ProbabilityTheory.ridgeEstimate_def, ← Matrix.smul_mulVec, hinv_eq]
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  have hmat : Tendsto (fun lam : ℝ ↦ lam⁻¹ • ProbabilityTheory.gramMatrix X +
      (1 : Matrix (Fin p) (Fin p) ℝ)) Filter.atTop (nhds 1) := by
    simpa only [zero_smul, zero_add] using
      ((tendsto_inv_atTop_zero : Tendsto Inv.inv Filter.atTop (nhds (0 : ℝ))).smul_const
        (ProbabilityTheory.gramMatrix X)).add (tendsto_const_nhds (x := 1))
  simpa only [Function.comp_def, id_eq, inv_one, Matrix.one_mulVec] using
    (continuous_id.matrix_mulVec (continuous_const (y := Xᵀ *ᵥ y))).continuousAt.tendsto.comp
      ((continuousAt_matrix_inv_of_isUnit_det (by simp)).tendsto.comp hmat)

/-! ### Lemma 2: Minimum-Norm Optimality of HOLP -/

/-- Full row rank of `X Xᵀ` (`IsUnit (X * Xᵀ).det`) implies `n ≤ p`. -/
theorem holp_rank_implies_le {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : IsUnit (X * Xᵀ).det) : n ≤ p := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).rank ≤ (X * Xᵀ).rank := by
    rw [← Matrix.mul_nonsing_inv (X * Xᵀ) hX]; exact Matrix.rank_mul_le_left _ _
  have h2 : X.rank ≤ p := by simpa using Matrix.rank_le_card_width X
  have h3 : (1 : Matrix (Fin n) (Fin n) ℝ).rank = n := by simp
  have h4 := Matrix.rank_mul_le_left X Xᵀ; omega

/-- Positive definiteness of `X Xᵀ` implies `n ≤ p`. -/
theorem holp_rank_implies_le_of_posDef {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : (X * Xᵀ).PosDef) : n ≤ p :=
  holp_rank_implies_le ((Matrix.isUnit_iff_isUnit_det _).mp hX.isUnit)

/-- Sharp boundary counterexample showing `rank(X Xᵀ) = n` (`0 < n`) does not imply `p > n`:
`n = p = 1`, `X = 1`. -/
theorem exists_posDef_mul_transpose_not_lt :
    ∃ (n p : ℕ) (X : Matrix (Fin n) (Fin p) ℝ),
      0 < n ∧ (X * Xᵀ).PosDef ∧ (X * Xᵀ).rank = n ∧ ¬ n < p :=
  ⟨1, 1, 1, zero_lt_one, by simp [Matrix.PosDef.one], by simp, Nat.lt_irrefl 1⟩

/-- `X *ᵥ holpEstimate X y = y` when `IsUnit (X * Xᵀ).det`. -/
theorem mulVec_holpEstimate {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : IsUnit (X * Xᵀ).det) (y : Fin n → ℝ) : X *ᵥ holpEstimate X y = y := by
  rw [holpEstimate_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hX, Matrix.one_mulVec]

/-- Orthogonality of `holpEstimate X y` to `β - holpEstimate X y` when `X *ᵥ β = y`. -/
theorem holpEstimate_dotProduct_sub_eq_zero {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : IsUnit (X * Xᵀ).det) {y : Fin n → ℝ} {β : Fin p → ℝ} (hβ : X *ᵥ β = y) :
    holpEstimate X y ⬝ᵥ (β - holpEstimate X y) = 0 := by
  rw [holpEstimate_def, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose, Matrix.mulVec_sub, hβ, ← holpEstimate_def,
    mulVec_holpEstimate hX y, sub_self, zero_dotProduct]

/-- Pythagorean identity around `holpEstimate X y` for solutions of `X *ᵥ β = y`. -/
theorem dotProduct_eq_holpEstimate_add {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : IsUnit (X * Xᵀ).det) {y : Fin n → ℝ} {β : Fin p → ℝ} (hβ : X *ᵥ β = y) :
    β ⬝ᵥ β = holpEstimate X y ⬝ᵥ holpEstimate X y +
      (β - holpEstimate X y) ⬝ᵥ (β - holpEstimate X y) := by
  have horth := holpEstimate_dotProduct_sub_eq_zero hX hβ
  have horth' := (dotProduct_comm (β - holpEstimate X y) _).trans horth
  conv_lhs => rw [(add_sub_cancel (holpEstimate X y) β).symm]
  rw [dotProduct_add, add_dotProduct, add_dotProduct, horth, horth']; ring

/-- Minimum-norm optimality: `holpEstimate X y` minimizes squared norm over `{β | X *ᵥ β = y}`. -/
theorem holpEstimate_min_norm {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : IsUnit (X * Xᵀ).det) {y : Fin n → ℝ} {β : Fin p → ℝ} (hβ : X *ᵥ β = y) :
    holpEstimate X y ⬝ᵥ holpEstimate X y ≤ β ⬝ᵥ β := by
  rw [dotProduct_eq_holpEstimate_add hX hβ]
  exact le_add_of_nonneg_right (dotProduct_self_star_nonneg _)

/-- Uniqueness of minimum-norm optimality: equality in `holpEstimate_min_norm` holds iff
`β = holpEstimate X y`. -/
theorem holpEstimate_dotProduct_eq_iff {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : IsUnit (X * Xᵀ).det) {y : Fin n → ℝ} {β : Fin p → ℝ} (hβ : X *ᵥ β = y) :
    β ⬝ᵥ β = holpEstimate X y ⬝ᵥ holpEstimate X y ↔ β = holpEstimate X y :=
  ⟨fun heq ↦ sub_eq_zero.mp <| dotProduct_self_eq_zero.mp <| by
    rwa [dotProduct_eq_holpEstimate_add hX hβ, add_eq_left] at heq, fun heq ↦ by rw [heq]⟩

/-- `holpEstimate X y` minimizes `β ↦ β ⬝ᵥ β` on `{β | X *ᵥ β = y}`. -/
theorem isMinOn_holpEstimate {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : IsUnit (X * Xᵀ).det) (y : Fin n → ℝ) :
    IsMinOn (fun β : Fin p → ℝ ↦ β ⬝ᵥ β) {β : Fin p → ℝ | X *ᵥ β = y} (holpEstimate X y) :=
  fun _ hβ ↦ holpEstimate_min_norm hX hβ

/-- Variational uniqueness of `holpEstimate X y` on `{β | X *ᵥ β = y}`. -/
theorem isMinOn_holpEstimate_iff {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : IsUnit (X * Xᵀ).det) (y : Fin n → ℝ) (β : Fin p → ℝ) :
    (X *ᵥ β = y ∧ IsMinOn (fun v : Fin p → ℝ ↦ v ⬝ᵥ v) {v | X *ᵥ v = y} β) ↔
      β = holpEstimate X y :=
  ⟨fun ⟨hβ, hmin⟩ ↦ (holpEstimate_dotProduct_eq_iff hX hβ).mp
      (le_antisymm (hmin (mulVec_holpEstimate hX y)) (holpEstimate_min_norm hX hβ)),
    fun hβ ↦ hβ ▸ ⟨mulVec_holpEstimate hX y, isMinOn_holpEstimate hX y⟩⟩

/-! ### Lemma 3: CW Projection Matrix, Orthogonal Projection Properties, and Exact Recovery -/

/-- Positive definiteness of `Φ Φᵀ` for `Φ = Matrix.countSketchMatrix h d`. -/
theorem posDef_countSketchMatrix_mul_transpose {m p : ℕ} (h : Fin p → Fin m) (d : Fin p → ℝ)
    (hd : ∀ i : Fin m, 0 < ∑ k ∈ fiber h i, d k ^ 2) :
    (Matrix.countSketchMatrix h d * (Matrix.countSketchMatrix h d)ᵀ).PosDef :=
  (countSketchMatrix_mul_transpose h d).symm ▸ Matrix.PosDef.diagonal hd

/-- Diagonal inverse formula `(Φ Φᵀ)⁻¹ = diag((∑_{k ∈ h⁻¹(i)} d_k²)⁻¹)`. -/
theorem inv_countSketchMatrix_mul_transpose {m p : ℕ} (h : Fin p → Fin m) (d : Fin p → ℝ)
    (hd : ∀ i : Fin m, ∑ k ∈ fiber h i, d k ^ 2 ≠ 0) :
    (Matrix.countSketchMatrix h d * (Matrix.countSketchMatrix h d)ᵀ)⁻¹ =
      Matrix.diagonal fun i : Fin m ↦ (∑ k ∈ fiber h i, d k ^ 2)⁻¹ := by
  rw [countSketchMatrix_mul_transpose]; refine Matrix.inv_eq_right_inv (by
    ext i j; rw [Matrix.diagonal_mul_diagonal, Matrix.one_apply]; split_ifs with hij
    · subst hij; rw [Matrix.diagonal_apply_eq, mul_inv_cancel₀ (hd i)]
    · rw [Matrix.diagonal_apply_ne _ hij])

private lemma countSketchMatrix_mulVec_apply {m p : ℕ} (h : Fin p → Fin m) (d β : Fin p → ℝ)
    (i : Fin m) : (Matrix.countSketchMatrix h d *ᵥ β) i = ∑ k ∈ fiber h i, d k * β k := by
  rw [Matrix.mulVec, dotProduct, show (∑ k : Fin p, Matrix.countSketchMatrix h d i k * β k) =
      ∑ k : Fin p, if h k = i then d k * β k else 0 from
    Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.countSketchMatrix_apply]; split_ifs <;> simp,
    ← Finset.sum_filter]
  exact Finset.sum_congr (by ext k; simp [mem_fiber_iff]) fun _ _ ↦ rfl

private lemma countSketchMatrix_transpose_mulVec_apply {m p : ℕ} (h : Fin p → Fin m)
    (d : Fin p → ℝ) (v : Fin m → ℝ) (j : Fin p) :
    ((Matrix.countSketchMatrix h d)ᵀ *ᵥ v) j = d j * v (h j) := by
  rw [Matrix.mulVec, dotProduct,
    show (∑ i : Fin m, (Matrix.countSketchMatrix h d)ᵀ j i * v i) =
        ∑ i : Fin m, if i = h j then d j * v i else 0 from Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.transpose_apply, Matrix.countSketchMatrix_apply]; by_cases hij : i = h j
      · subst hij; simp
      · simp [hij, Ne.symm hij],
    Finset.sum_ite_eq']
  simp

/-- Explicit coordinate formula for `cwProjMatrix (Matrix.countSketchMatrix h d) *ᵥ β` when
fiber sums of squares are nonzero. -/
theorem cwProjMatrix_countSketchMatrix_mulVec_apply {m p : ℕ} (h : Fin p → Fin m) (d : Fin p → ℝ)
    (hd : ∀ i : Fin m, ∑ k ∈ fiber h i, d k ^ 2 ≠ 0) (β : Fin p → ℝ) (j : Fin p) :
    (cwProjMatrix (Matrix.countSketchMatrix h d) *ᵥ β) j =
      d j * (∑ k ∈ fiber h (h j), d k * β k) / (∑ k ∈ fiber h (h j), d k ^ 2) := by
  rw [cwProjMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    inv_countSketchMatrix_mul_transpose h d hd, countSketchMatrix_transpose_mulVec_apply,
    Matrix.mulVec_diagonal, countSketchMatrix_mulVec_apply]; ring

/-- Fibers of `effectiveMap h` coincide with fibers of `h`. -/
theorem fiber_effectiveMap_eq {m p : ℕ} (h : Fin p → Fin m) (j : Fin p) :
    fiber (effectiveMap h) (effectiveMap h j) = fiber h (h j) :=
  by ext k; rw [mem_fiber_iff, mem_fiber_iff, effectiveMap_eq_iff]

/-- Positive definiteness of `Φ Φᵀ` for `effectiveCWMatrix h d` without surjectivity of `h`. -/
theorem posDef_effectiveCWMatrix_mul_transpose {m p : ℕ} (h : Fin p → Fin m) (d : Fin p → ℝ)
    (hd : ∀ i ∈ effectiveImage h, 0 < ∑ k ∈ fiber h i, d k ^ 2) :
    (effectiveCWMatrix h d * (effectiveCWMatrix h d)ᵀ).PosDef := by
  rw [effectiveCWMatrix_def]
  refine posDef_countSketchMatrix_mul_transpose (effectiveMap h) d fun i' ↦ ?_
  obtain ⟨j, rfl⟩ := effectiveMap_surjective h i'; rw [fiber_effectiveMap_eq]
  exact hd (h j) ((effectiveImage_def h).symm ▸ Finset.mem_image_of_mem h (Finset.mem_univ j))

/-- Explicit coordinate formula for `cwProjMatrix (effectiveCWMatrix h d) *ᵥ β` without
surjectivity of `h`. -/
theorem cwProjMatrix_effectiveCWMatrix_mulVec_apply {m p : ℕ} (h : Fin p → Fin m) (d : Fin p → ℝ)
    (hd : ∀ i ∈ effectiveImage h, ∑ k ∈ fiber h i, d k ^ 2 ≠ 0) (β : Fin p → ℝ) (j : Fin p) :
    (cwProjMatrix (effectiveCWMatrix h d) *ᵥ β) j =
      d j * (∑ k ∈ fiber h (h j), d k * β k) / (∑ k ∈ fiber h (h j), d k ^ 2) := by
  rw [effectiveCWMatrix_def, cwProjMatrix_countSketchMatrix_mulVec_apply (effectiveMap h) d]
  · rw [fiber_effectiveMap_eq]
  · intro i'; obtain ⟨k, rfl⟩ := effectiveMap_surjective h i'; rw [fiber_effectiveMap_eq]
    exact hd (h k) ((effectiveImage_def h).symm ▸ Finset.mem_image_of_mem h (Finset.mem_univ k))

/-- Symmetry of `cwProjMatrix Φ`. -/
theorem cwProjMatrix_isSymm {m p : ℕ} (Φ : Matrix (Fin m) (Fin p) ℝ) :
    (cwProjMatrix Φ).IsSymm := by
  rw [Matrix.IsSymm, cwProjMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Idempotence `P_Φ * P_Φ = P_Φ` when `Φ Φᵀ` is invertible. -/
theorem cwProjMatrix_mul_cwProjMatrix {m p : ℕ} {Φ : Matrix (Fin m) (Fin p) ℝ}
    (hΦ : IsUnit (Φ * Φᵀ)) : cwProjMatrix Φ * cwProjMatrix Φ = cwProjMatrix Φ := by
  rw [cwProjMatrix_def]
  calc (Φᵀ * (Φ * Φᵀ)⁻¹ * Φ) * (Φᵀ * (Φ * Φᵀ)⁻¹ * Φ)
      = Φᵀ * ((Φ * Φᵀ)⁻¹ * (Φ * Φᵀ) * (Φ * Φᵀ)⁻¹) * Φ := by simp only [Matrix.mul_assoc]
    _ = Φᵀ * (Φ * Φᵀ)⁻¹ * Φ := by
        rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hΦ), Matrix.one_mul]

/-- Fixed-point property `P_Φ (Φᵀ γ) = Φᵀ γ` on the row space of `Φ`. -/
theorem cwProjMatrix_mulVec_transpose_mulVec {m p : ℕ} {Φ : Matrix (Fin m) (Fin p) ℝ}
    (hΦ : IsUnit (Φ * Φᵀ)) (γ : Fin m → ℝ) : cwProjMatrix Φ *ᵥ (Φᵀ *ᵥ γ) = Φᵀ *ᵥ γ := by
  rw [cwProjMatrix_def, Matrix.mul_assoc Φᵀ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec γ Φ Φᵀ, Matrix.mulVec_mulVec γ (Φ * Φᵀ)⁻¹ (Φ * Φᵀ),
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hΦ), Matrix.one_mulVec]

/-- Orthogonality `(β - P_Φ β) ⬝ᵥ (Φᵀ γ) = 0` for any `γ`. -/
theorem dotProduct_sub_cwProjMatrix_transpose_mulVec {m p : ℕ} {Φ : Matrix (Fin m) (Fin p) ℝ}
    (hΦ : IsUnit (Φ * Φᵀ)) (β : Fin p → ℝ) (γ : Fin m → ℝ) :
    (β - cwProjMatrix Φ *ᵥ β) ⬝ᵥ (Φᵀ *ᵥ γ) = 0 := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
    Matrix.mulVec_sub, cwProjMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec (M := Φ) (N := Φᵀ), Matrix.mulVec_mulVec (M := Φ * Φᵀ) (N := (Φ * Φᵀ)⁻¹),
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hΦ), Matrix.one_mulVec,
    sub_self, zero_dotProduct]

/-- Pythagorean norm decomposition relative to `cwProjMatrix Φ`. -/
theorem pythagoras_cwProjMatrix {m p : ℕ} {Φ : Matrix (Fin m) (Fin p) ℝ}
    (hΦ : IsUnit (Φ * Φᵀ)) (β : Fin p → ℝ) (γ : Fin m → ℝ) :
    (β - Φᵀ *ᵥ γ) ⬝ᵥ (β - Φᵀ *ᵥ γ) =
      (β - cwProjMatrix Φ *ᵥ β) ⬝ᵥ (β - cwProjMatrix Φ *ᵥ β) +
        (cwProjMatrix Φ *ᵥ β - Φᵀ *ᵥ γ) ⬝ᵥ (cwProjMatrix Φ *ᵥ β - Φᵀ *ᵥ γ) := by
  set r := β - cwProjMatrix Φ *ᵥ β
  have horth : r ⬝ᵥ (cwProjMatrix Φ *ᵥ β - Φᵀ *ᵥ γ) = 0 := by
    rw [show cwProjMatrix Φ *ᵥ β - Φᵀ *ᵥ γ = Φᵀ *ᵥ ((Φ * Φᵀ)⁻¹ *ᵥ (Φ *ᵥ β) - γ) by
      rw [cwProjMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]]
    exact dotProduct_sub_cwProjMatrix_transpose_mulVec hΦ β _
  conv_lhs => rw [show β - Φᵀ *ᵥ γ = r + (cwProjMatrix Φ *ᵥ β - Φᵀ *ᵥ γ) by simp [r]]
  rw [dotProduct_add, add_dotProduct, add_dotProduct, horth,
    dotProduct_comm (cwProjMatrix Φ *ᵥ β - Φᵀ *ᵥ γ) r, horth]; ring

private lemma cwProjMatrix_proportionalDiag_mulVec_coord {m p : ℕ} (h : Fin p → Fin m)
    {β : Fin p → ℝ} {c : ℝ} {s : Fin m → ℝ} (j : Fin p)
    (hsum : ∑ k ∈ fiber h (h j), proportionalDiag h β c s k ^ 2 ≠ 0) :
    proportionalDiag h β c s j * (∑ k ∈ fiber h (h j), proportionalDiag h β c s k * β k) /
      (∑ k ∈ fiber h (h j), proportionalDiag h β c s k ^ 2) = β j := by
  by_cases hβj : β j = 0
  · rw [hβj]; by_cases hex : ∃ k ∈ fiber h (h j), β k ≠ 0
    · rw [proportionalDiag_of_exists_active h β c s hex, hβj, mul_zero, zero_mul, zero_div]
    · have hzero : ∑ k ∈ fiber h (h j), proportionalDiag h β c s k * β k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          simp [show β k = 0 from by_contra fun hne ↦ hex ⟨k, hk, hne⟩]
      rw [hzero, mul_zero, zero_div]
  · have hdk : ∀ k ∈ fiber h (h j), proportionalDiag h β c s k = c * β k := fun k hk ↦
      proportionalDiag_of_exists_active h β c s
        ⟨j, (mem_fiber_iff h (h j) k).mp hk ▸ mem_fiber_self h j, hβj⟩
    rw [show proportionalDiag h β c s j *
          (∑ k ∈ fiber h (h j), proportionalDiag h β c s k * β k) =
        β j * (∑ k ∈ fiber h (h j), proportionalDiag h β c s k ^ 2) by
      rw [hdk j (mem_fiber_self h j), Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [hdk k hk]; ring,
      mul_div_cancel_right₀ _ hsum]

/-- **Proportional diagonal exact recovery** for surjective `h`. -/
theorem cwProjMatrix_proportionalDiag_mulVec {m p : ℕ} (h : Fin p → Fin m)
    (hsurj : h.Surjective) {β : Fin p → ℝ} (hβ : β ≠ 0) {c : ℝ} (hc : c ≠ 0)
    {s : Fin m → ℝ} (hs : ∀ i, s i ≠ 0) :
    cwProjMatrix (Matrix.countSketchMatrix h (proportionalDiag h β c s)) *ᵥ β = β := by
  have hd : ∀ i : Fin m, ∑ k ∈ fiber h i, proportionalDiag h β c s k ^ 2 ≠ 0 := fun i ↦ by
    obtain ⟨k₀, hk₀⟩ := hsurj i
    exact (proportionalDiag_fiber_sum_sq_pos h hβ hc hs ⟨k₀, (mem_fiber_iff h i k₀).mpr hk₀⟩).ne'
  ext j; rw [cwProjMatrix_countSketchMatrix_mulVec_apply h _ hd β j]
  exact cwProjMatrix_proportionalDiag_mulVec_coord h j (hd (h j))

/-- `β` lies in the row space of `Matrix.countSketchMatrix h (proportionalDiag h β c s)`. -/
theorem exists_countSketchMatrix_proportionalDiag_transpose_mulVec {m p : ℕ} (h : Fin p → Fin m)
    (hsurj : h.Surjective) {β : Fin p → ℝ} (hβ : β ≠ 0) {c : ℝ} (hc : c ≠ 0)
    {s : Fin m → ℝ} (hs : ∀ i, s i ≠ 0) :
    ∃ γ : Fin m → ℝ, (Matrix.countSketchMatrix h (proportionalDiag h β c s))ᵀ *ᵥ γ = β :=
  let Φ := Matrix.countSketchMatrix h (proportionalDiag h β c s)
  ⟨(Φ * Φᵀ)⁻¹ *ᵥ (Φ *ᵥ β), by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← cwProjMatrix_def]
    exact cwProjMatrix_proportionalDiag_mulVec h hsurj hβ hc hs⟩

/-- **Proportional diagonal exact recovery without surjectivity** via `effectiveCWMatrix`. -/
theorem cwProjMatrix_effective_proportionalDiag_mulVec {m p : ℕ} (h : Fin p → Fin m)
    {β : Fin p → ℝ} (hβ : β ≠ 0) {c : ℝ} (hc : c ≠ 0) {s : Fin m → ℝ} (hs : ∀ i, s i ≠ 0) :
    cwProjMatrix (effectiveCWMatrix h (proportionalDiag h β c s)) *ᵥ β = β := by
  have hd : ∀ i ∈ effectiveImage h, ∑ k ∈ fiber h i, proportionalDiag h β c s k ^ 2 ≠ 0 := by
    intro i hi; rw [effectiveImage_def, Finset.mem_image] at hi; obtain ⟨k₀, _, rfl⟩ := hi
    exact (proportionalDiag_fiber_sum_sq_pos h hβ hc hs ⟨k₀, mem_fiber_self h k₀⟩).ne'
  ext j; rw [cwProjMatrix_effectiveCWMatrix_mulVec_apply h _ hd β j]
  exact cwProjMatrix_proportionalDiag_mulVec_coord h j
    ((effectiveImage_def h).symm ▸ Finset.mem_image_of_mem h (Finset.mem_univ j) |> hd (h j))

/-- Without surjectivity of `h`, `β` lies in the row space of
`effectiveCWMatrix h (proportionalDiag h β c s)`. -/
theorem exists_effectiveCWMatrix_proportionalDiag_transpose_mulVec {m p : ℕ} (h : Fin p → Fin m)
    {β : Fin p → ℝ} (hβ : β ≠ 0) {c : ℝ} (hc : c ≠ 0) {s : Fin m → ℝ} (hs : ∀ i, s i ≠ 0) :
    ∃ γ : Fin (effectiveImage h).card → ℝ,
      (effectiveCWMatrix h (proportionalDiag h β c s))ᵀ *ᵥ γ = β :=
  let Φ := effectiveCWMatrix h (proportionalDiag h β c s)
  ⟨(Φ * Φᵀ)⁻¹ *ᵥ (Φ *ᵥ β), by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← cwProjMatrix_def]
    exact cwProjMatrix_effective_proportionalDiag_mulVec h hβ hc hs⟩

/-! ### Example 1: Compound Symmetry Covariance Spectrum and SNR Witness -/

private lemma dotProduct_self_pos {p : ℕ} {v : Fin p → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (dotProduct_self_star_nonneg v)
    (Ne.symm fun hz ↦ hv (dotProduct_self_eq_zero.mp hz))

private lemma dotProduct_self_eq_norm_sq_toLp {p : ℕ} (v : Fin p → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [PiLp.norm_sq_eq_of_L2, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]

private lemma inner_toEuclideanLin_toLp_eq_dotProduct {p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (v : Fin p → ℝ) :
    inner ℝ (Matrix.toEuclideanLin Q (WithLp.toLp 2 v)) (WithLp.toLp 2 v) = v ⬝ᵥ (Q *ᵥ v) := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.toLpLin_apply]

private lemma smallestEigenvalue_mul_dotProduct_le {p : ℕ} [NeZero p]
    (Q : Matrix (Fin p) (Fin p) ℝ) (hQ : Q.IsHermitian) (v : Fin p → ℝ) :
    Optimization.smallestEigenvalue Q hQ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Q *ᵥ v) := by
  have h := Optimization.smallestEigenvalue_mul_norm_sq_le Q hQ (WithLp.toLp 2 v)
  rwa [dotProduct_self_eq_norm_sq_toLp, inner_toEuclideanLin_toLp_eq_dotProduct] at h

private lemma dotProduct_le_largestEigenvalue_mul_dotProduct {p : ℕ} [NeZero p]
    (Q : Matrix (Fin p) (Fin p) ℝ) (hQ : Q.IsHermitian) (v : Fin p → ℝ) :
    v ⬝ᵥ (Q *ᵥ v) ≤ Optimization.largestEigenvalue Q hQ * (v ⬝ᵥ v) := by
  have h := Optimization.inner_toEuclideanLin_le_largestEigenvalue Q hQ (WithLp.toLp 2 v)
  rwa [dotProduct_self_eq_norm_sq_toLp, inner_toEuclideanLin_toLp_eq_dotProduct] at h

/-- The compound symmetry matrix `Σ = ρ 1_p 1_pᵀ + (1 - ρ) I_p` is Hermitian. -/
theorem compoundSymmetryMatrix_isHermitian (p : ℕ) (ρ : ℝ) :
    (compoundSymmetryMatrix p ρ).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, compoundSymmetryMatrix_apply]
  by_cases hij : i = j <;> simp [hij, eq_comm]

/-- Coordinate action `(Σ v)_i = (1 - ρ) v_i + ρ ∑_j v_j`. -/
theorem compoundSymmetryMatrix_mulVec_apply (p : ℕ) (ρ : ℝ) (v : Fin p → ℝ) (i : Fin p) :
    (compoundSymmetryMatrix p ρ *ᵥ v) i = (1 - ρ) * v i + ρ * ∑ j : Fin p, v j := by
  rw [Matrix.mulVec, dotProduct, show (∑ j : Fin p, compoundSymmetryMatrix p ρ i j * v j) =
      ∑ j : Fin p, (ρ * v j + if j = i then (1 - ρ) * v j else 0) from
    Finset.sum_congr rfl fun j _ ↦ by
      rw [compoundSymmetryMatrix_apply]; by_cases hji : j = i
      · subst hji; simp; ring
      · simp [hji, Ne.symm hji],
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']; simp; ring

/-- The all-ones vector is an eigenvector with eigenvalue `1 - ρ + p * ρ`. -/
theorem compoundSymmetryMatrix_mulVec_ones (p : ℕ) (ρ : ℝ) :
    compoundSymmetryMatrix p ρ *ᵥ (fun _ : Fin p ↦ (1 : ℝ)) =
      (1 - ρ + (p : ℝ) * ρ) • (fun _ : Fin p ↦ (1 : ℝ)) := by
  ext i; rw [compoundSymmetryMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring

/-- Any zero-sum vector `∑_i v_i = 0` is an eigenvector with eigenvalue `1 - ρ`. -/
theorem compoundSymmetryMatrix_mulVec_of_sum_eq_zero {p : ℕ} (ρ : ℝ) {v : Fin p → ℝ}
    (hv : ∑ i : Fin p, v i = 0) : compoundSymmetryMatrix p ρ *ᵥ v = (1 - ρ) • v := by
  ext i
  rw [compoundSymmetryMatrix_mulVec_apply, hv, mul_zero, add_zero, Pi.smul_apply, smul_eq_mul]

/-- Exact quadratic form `vᵀ Σ v = (1 - ρ) ‖v‖₂² + ρ (∑_i v_i)²`. -/
theorem compoundSymmetryMatrix_dotProduct_eq (p : ℕ) (ρ : ℝ) (v : Fin p → ℝ) :
    v ⬝ᵥ (compoundSymmetryMatrix p ρ *ᵥ v) =
      (1 - ρ) * (v ⬝ᵥ v) + ρ * (∑ i : Fin p, v i) ^ 2 := by
  simp only [dotProduct, compoundSymmetryMatrix_mulVec_apply, mul_add, Finset.sum_add_distrib]
  rw [show (∑ i : Fin p, v i * ((1 - ρ) * v i)) = (1 - ρ) * ∑ i : Fin p, v i * v i by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    show (∑ i : Fin p, v i * (ρ * ∑ j : Fin p, v j)) = ρ * (∑ i : Fin p, v i) ^ 2 by
    rw [← Finset.sum_mul, sq]; ring]

private lemma sum_sq_le_card_mul_dotProduct (p : ℕ) (v : Fin p → ℝ) :
    (∑ i : Fin p, v i) ^ 2 ≤ (p : ℝ) * (v ⬝ᵥ v) := by
  simpa [dotProduct, ← sq] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p)) (fun _ ↦ (1 : ℝ)) v

/-- For `p = 1`, `compoundSymmetryMatrix 1 ρ = 1` is positive definite for every `ρ : ℝ`. -/
theorem compoundSymmetryMatrix_one_posDef (ρ : ℝ) : (compoundSymmetryMatrix 1 ρ).PosDef := by
  rw [show compoundSymmetryMatrix 1 ρ = 1 by
    ext i j; rw [Subsingleton.elim i j]; simp [compoundSymmetryMatrix_apply]]
  exact Matrix.PosDef.one

/-- Compound symmetry matrices with `0 ≤ ρ < 1` are positive definite. -/
theorem compoundSymmetryMatrix_posDef (p : ℕ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    (compoundSymmetryMatrix p ρ).PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos (compoundSymmetryMatrix_isHermitian p ρ) fun v hv ↦ by
    rw [star_trivial, compoundSymmetryMatrix_dotProduct_eq]
    linarith [mul_pos (sub_pos.mpr h1) (dotProduct_self_pos hv),
      mul_nonneg h0 (sq_nonneg (∑ i : Fin p, v i))]

/-- Sharp positive-definiteness criterion for `p ≥ 2`: `-(p - 1)⁻¹ < ρ < 1`. -/
theorem compoundSymmetryMatrix_posDef_of_gt_neg_inv {p : ℕ} (hp : 2 ≤ p) {ρ : ℝ}
    (h0 : -((p : ℝ) - 1)⁻¹ < ρ) (h1 : ρ < 1) : (compoundSymmetryMatrix p ρ).PosDef := by
  by_cases hρ : 0 ≤ ρ
  · exact compoundSymmetryMatrix_posDef p hρ h1
  · push Not at hρ
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (compoundSymmetryMatrix_isHermitian p ρ)
      fun v hv ↦ ?_
    rw [star_trivial, compoundSymmetryMatrix_dotProduct_eq]
    have hmul := mul_le_mul_of_nonpos_left (sum_sq_le_card_mul_dotProduct p v) hρ.le
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ p by exact_mod_cast hp]
    have heig : 0 < 1 - ρ + (p : ℝ) * ρ := by
      have h' := mul_lt_mul_of_pos_left h0 hp1
      rw [mul_neg, mul_inv_cancel₀ hp1.ne'] at h'; linarith
    exact lt_of_lt_of_le (mul_pos heig (dotProduct_self_pos hv)) (by linarith)

/-- Smallest eigenvalue of `compoundSymmetryMatrix p ρ` equals `1 - ρ` (`p ≥ 2`, `0 ≤ ρ`). -/
theorem smallestEigenvalue_compoundSymmetryMatrix {p : ℕ} [NeZero p] (hp : 2 ≤ p) {ρ : ℝ}
    (h0 : 0 ≤ ρ) :
    Optimization.smallestEigenvalue (compoundSymmetryMatrix p ρ)
      (compoundSymmetryMatrix_isHermitian p ρ) = 1 - ρ := by
  set Q := compoundSymmetryMatrix p ρ
  set hCov := compoundSymmetryMatrix_isHermitian p ρ
  have hle : Optimization.smallestEigenvalue Q hCov ≤ 1 - ρ := by
    let i0 : Fin p := ⟨0, by omega⟩; let i1 : Fin p := ⟨1, by omega⟩
    let v : Fin p → ℝ := fun i ↦ (if i = i0 then 1 else 0) + (if i = i1 then -1 else 0)
    have hsum : ∑ i : Fin p, v i = 0 := by
      simp_rw [v, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
    have hvv : 0 < v ⬝ᵥ v := lt_of_lt_of_le (by simp [v, show i0 ≠ i1 by simp [i0, i1]])
      (Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (v i)) (Finset.mem_univ i0))
    have hray := smallestEigenvalue_mul_dotProduct_le Q hCov v
    rw [compoundSymmetryMatrix_mulVec_of_sum_eq_zero ρ hsum, dotProduct_smul, smul_eq_mul] at hray
    exact le_of_mul_le_mul_right hray hvv
  have hge : 1 - ρ ≤ Optimization.smallestEigenvalue Q hCov := by
    rw [Optimization.smallestEigenvalue_def]
    refine Finset.le_inf' _ _ fun i _ ↦ ?_
    let x : EuclideanSpace ℝ (Fin p) := hCov.eigenvectorBasis i
    have hx : x.ofLp ⬝ᵥ x.ofLp = 1 := by
      have hnorm : ‖x‖ ^ 2 = 1 := by rw [hCov.eigenvectorBasis.orthonormal.1 i, one_pow]
      rwa [← dotProduct_self_eq_norm_sq_toLp x.ofLp]
    have hmul : Q *ᵥ x.ofLp = hCov.eigenvalues i • x.ofLp := hCov.mulVec_eigenvectorBasis i
    have hquad : x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) = hCov.eigenvalues i := by
      rw [hmul, dotProduct_smul, smul_eq_mul, hx, mul_one]
    rw [← hquad, compoundSymmetryMatrix_dotProduct_eq, hx, mul_one]
    exact le_add_of_nonneg_right (by positivity)
  exact le_antisymm hle hge

/-- Largest eigenvalue of `compoundSymmetryMatrix p ρ` equals `1 - ρ + p * ρ` (`p ≥ 1`, `0 ≤ ρ`). -/
theorem largestEigenvalue_compoundSymmetryMatrix {p : ℕ} [NeZero p] {ρ : ℝ} (h0 : 0 ≤ ρ) :
    Optimization.largestEigenvalue (compoundSymmetryMatrix p ρ)
      (compoundSymmetryMatrix_isHermitian p ρ) = 1 - ρ + (p : ℝ) * ρ := by
  set Q := compoundSymmetryMatrix p ρ
  set hCov := compoundSymmetryMatrix_isHermitian p ρ
  have hge : 1 - ρ + (p : ℝ) * ρ ≤ Optimization.largestEigenvalue Q hCov := by
    let v : Fin p → ℝ := fun _ ↦ 1
    have hvv : 0 < v ⬝ᵥ v := by
      simpa [v, dotProduct] using (Nat.cast_pos.mpr (NeZero.pos p) : (0 : ℝ) < (p : ℝ))
    have hray := dotProduct_le_largestEigenvalue_mul_dotProduct Q hCov v
    rw [compoundSymmetryMatrix_mulVec_ones, dotProduct_smul, smul_eq_mul] at hray
    exact le_of_mul_le_mul_right hray hvv
  have hle : Optimization.largestEigenvalue Q hCov ≤ 1 - ρ + (p : ℝ) * ρ := by
    rw [Optimization.largestEigenvalue_def]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    let x : EuclideanSpace ℝ (Fin p) := hCov.eigenvectorBasis i
    have hx : x.ofLp ⬝ᵥ x.ofLp = 1 := by
      have hnorm : ‖x‖ ^ 2 = 1 := by rw [hCov.eigenvectorBasis.orthonormal.1 i, one_pow]
      rwa [← dotProduct_self_eq_norm_sq_toLp x.ofLp]
    have hmul : Q *ᵥ x.ofLp = hCov.eigenvalues i • x.ofLp := hCov.mulVec_eigenvectorBasis i
    have hquad : x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) = hCov.eigenvalues i := by
      rw [hmul, dotProduct_smul, smul_eq_mul, hx, mul_one]
    rw [← hquad, compoundSymmetryMatrix_dotProduct_eq, hx, mul_one]
    have hsum_sq := sum_sq_le_card_mul_dotProduct p x.ofLp
    rw [hx, mul_one] at hsum_sq
    linarith [mul_le_mul_of_nonneg_left hsum_sq h0]
  exact le_antisymm hle hge

/-- All remaining eigenvalues `λ_j` (`j ≥ 1`, i.e., `2, …, p` in 1-based indexing) of
`compoundSymmetryMatrix p ρ` equal `1 - ρ` (`p ≥ 2`, `0 ≤ ρ`). -/
theorem eigenvalues₀_compoundSymmetryMatrix_of_pos {p : ℕ} [NeZero p] (hp : 2 ≤ p) {ρ : ℝ}
    (h0 : 0 ≤ ρ) (k : Fin (Fintype.card (Fin p))) (hk : 0 < (k : ℕ)) :
    (compoundSymmetryMatrix_isHermitian p ρ).eigenvalues₀ k = 1 - ρ := by
  classical
  set hCov := compoundSymmetryMatrix_isHermitian p ρ
  let e : Fin (Fintype.card (Fin p)) ≃ Fin p :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
  have htr : ∑ j : Fin (Fintype.card (Fin p)), hCov.eigenvalues₀ j = (p : ℝ) := by
    calc
      ∑ j : Fin (Fintype.card (Fin p)), hCov.eigenvalues₀ j
          = ∑ i : Fin p, hCov.eigenvalues i := by
            refine Fintype.sum_equiv e _ _ fun j ↦ ?_
            exact (hCov.eigenvalues_apply_equivOfCardEq j).symm
      _ = (compoundSymmetryMatrix p ρ).trace := (hCov.trace_eq_sum_eigenvalues).symm
      _ = ∑ i : Fin p, (1 : ℝ) := by
            simp [Matrix.trace, compoundSymmetryMatrix_apply]
      _ = (p : ℝ) := by simp
  let k₀ : Fin (Fintype.card (Fin p)) := ⟨0, by simp [NeZero.pos p]⟩
  have h0_val : hCov.eigenvalues₀ k₀ = 1 - ρ + (p : ℝ) * ρ := by
    rw [← largestEigenvalue_compoundSymmetryMatrix h0, Optimization.largestEigenvalue_def]
    refine le_antisymm ?_ ?_
    · rw [← hCov.eigenvalues_apply_equivOfCardEq k₀]
      exact Finset.le_sup' hCov.eigenvalues (Finset.mem_univ _)
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      rw [← e.apply_symm_apply i, hCov.eigenvalues_apply_equivOfCardEq]
      exact hCov.eigenvalues₀_antitone (Fin.zero_le _)
  have hge_all : ∀ j : Fin (Fintype.card (Fin p)), 1 - ρ ≤ hCov.eigenvalues₀ j := fun j ↦ by
    rw [← smallestEigenvalue_compoundSymmetryMatrix hp h0, Optimization.smallestEigenvalue_def,
      ← hCov.eigenvalues_apply_equivOfCardEq j]
    exact Finset.inf'_le hCov.eigenvalues (Finset.mem_univ _)
  have hsum_nonneg :
      ∑ j ∈ Finset.univ.erase k₀, (hCov.eigenvalues₀ j - (1 - ρ)) = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun j ↦ hCov.eigenvalues₀ j) (Finset.mem_univ k₀)
    have hcard :
        ((Finset.univ.erase k₀ : Finset (Fin (Fintype.card (Fin p)))).card : ℝ) =
          (p : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin,
        Fintype.card_fin, Nat.cast_sub (NeZero.pos p), Nat.cast_one]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    linarith
  have hk_ne : k ≠ k₀ := by
    intro h
    have := congrArg Fin.val h
    simp only [k₀] at this
    omega
  have hterm0 : hCov.eigenvalues₀ k - (1 - ρ) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hge_all j)).mp hsum_nonneg k
      (Finset.mem_erase.mpr ⟨hk_ne, Finset.mem_univ k⟩)
  linarith

/-- Concrete SNR witness for the compound-symmetry model (`n = 200, p = 2000, a = 100, ρ = 1/2`). -/
theorem example1_snr_witness :
    let covMat : Matrix (Fin 2000) (Fin 2000) ℝ := compoundSymmetryMatrix 2000 (1 / 2)
    let β : Fin 2000 → ℝ := fun j ↦ if j.1 < 100 then 1 else 0
    let σSq : ℝ := (β ⬝ᵥ (covMat *ᵥ β)) / 10
    covMat.PosDef ∧
      Optimization.largestEigenvalue covMat (compoundSymmetryMatrix_isHermitian 2000 (1 / 2)) =
        1000.5 ∧
      Optimization.smallestEigenvalue covMat (compoundSymmetryMatrix_isHermitian 2000 (1 / 2)) =
        0.5 ∧
      activeCount β = 100 ∧ 0 < σSq ∧ (β ⬝ᵥ (covMat *ᵥ β)) / σSq = 10 := by
  intro covMat β σSq
  have hPos : covMat.PosDef := compoundSymmetryMatrix_posDef 2000 (by norm_num) (by norm_num)
  have hcount : activeCount β = 100 := by
    have himg : activeSet β = Finset.univ.image fun i : Fin 100 ↦ ⟨i.1, by omega⟩ := by
      ext j; simp only [mem_activeSet_iff, Finset.mem_image, Finset.mem_univ, true_and, β]
      refine ⟨fun hj ↦ ⟨⟨j.1, by by_contra hlt; simp [hlt] at hj⟩, rfl⟩,
        fun ⟨i, hi⟩ ↦ by rw [← hi]; simp [i.isLt]⟩
    rw [activeCount_def, himg, Finset.card_image_of_injective _ fun _ _ h ↦ Fin.ext
      (Fin.mk.inj h), Finset.card_fin]
  have hsig : 0 < β ⬝ᵥ (covMat *ᵥ β) := by
    simpa [star_trivial] using hPos.dotProduct_mulVec_pos (fun h ↦ by simpa [β] using congrFun h 0)
  refine ⟨hPos, ?_, ?_, hcount, by positivity, by dsimp [σSq]; field_simp [hsig.ne']⟩
  · rw [largestEigenvalue_compoundSymmetryMatrix (by norm_num)]; norm_num
  · rw [smallestEigenvalue_compoundSymmetryMatrix (by omega) (by norm_num)]; norm_num

/-! ### SPAR Thresholding and Evaluation Metrics -/

/-- Zero characterization for `hardThreshold lam x`. -/
theorem hardThreshold_zero_iff (lam x : ℝ) : hardThreshold lam x = 0 ↔ |x| < lam ∨ x = 0 := by
  rw [hardThreshold_def]; split_ifs with h <;> simp [h]

/-- Nonzero characterization for `hardThreshold lam x`. -/
theorem hardThreshold_ne_zero_iff (lam x : ℝ) : hardThreshold lam x ≠ 0 ↔ lam ≤ |x| ∧ x ≠ 0 := by
  rw [ne_eq, hardThreshold_zero_iff]; push Not; rfl

/-- Hard thresholding never increases absolute magnitude. -/
theorem abs_hardThreshold_le (lam x : ℝ) : |hardThreshold lam x| ≤ |x| := by
  rw [hardThreshold_def]; split_ifs <;> simp [abs_nonneg]

/-- Active indices of `sparEnsembleEstimate βHat lam` lie in the union of thresholded model
active sets. -/
theorem activeSet_sparEnsembleEstimate_subset {M p : ℕ} (βHat : Fin M → Fin p → ℝ) (lam : ℝ) :
    activeSet (sparEnsembleEstimate βHat lam) ⊆
      Finset.univ.biUnion fun k : Fin M ↦ activeSet fun j ↦ hardThreshold lam (βHat k j) := by
  intro j hj; rw [mem_activeSet_iff, sparEnsembleEstimate_apply, mul_ne_zero_iff] at hj
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj.2
  exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, (mem_activeSet_iff _ j).mpr hk⟩

/-- Active indices of `sparEnsembleEstimate βHat lam` lie in the union of raw model active sets. -/
theorem activeSet_sparEnsembleEstimate_subset_biUnion_activeSet {M p : ℕ}
    (βHat : Fin M → Fin p → ℝ) (lam : ℝ) :
    activeSet (sparEnsembleEstimate βHat lam) ⊆
      Finset.univ.biUnion fun k : Fin M ↦ activeSet (βHat k) := by
  intro j hj
  obtain ⟨k, hk, hjk⟩ := Finset.mem_biUnion.mp (activeSet_sparEnsembleEstimate_subset βHat lam hj)
  rw [mem_activeSet_iff, hardThreshold_ne_zero_iff] at hjk
  exact Finset.mem_biUnion.mpr ⟨k, hk, (mem_activeSet_iff _ j).mpr hjk.2⟩

/-- Relative MSPE is nonnegative. -/
theorem rMSPE_nonneg {nTest : ℕ} (yTest yHat : Fin nTest → ℝ) : 0 ≤ rMSPE yTest yHat :=
  rMSPE_def yTest yHat ▸ div_nonneg (Statistics.residualSumSquares_nonneg _ _)
    (Statistics.totalSumSquares_nonneg _)

/-- Exact predictions attain `rMSPE yTest yTest = 0`. -/
theorem rMSPE_self {nTest : ℕ} (yTest : Fin nTest → ℝ) : rMSPE yTest yTest = 0 := by
  simp [rMSPE_def]

/-- Variable-selection precision is nonnegative. -/
theorem precisionScore_nonneg {p : ℕ} (β βHat : Fin p → ℝ) : 0 ≤ precisionScore β βHat :=
  precisionScore_def β βHat ▸ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Variable-selection precision is at most `1`. -/
theorem precisionScore_le_one {p : ℕ} (β βHat : Fin p → ℝ) : precisionScore β βHat ≤ 1 :=
  precisionScore_def β βHat ▸ div_le_one_of_le₀
    (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right) (Nat.cast_nonneg _)

/-- Variable-selection recall is nonnegative. -/
theorem recallScore_nonneg {p : ℕ} (β βHat : Fin p → ℝ) : 0 ≤ recallScore β βHat :=
  recallScore_def β βHat ▸ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Variable-selection recall is at most `1`. -/
theorem recallScore_le_one {p : ℕ} (β βHat : Fin p → ℝ) : recallScore β βHat ≤ 1 :=
  recallScore_def β βHat ▸ div_le_one_of_le₀
    (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left) (Nat.cast_nonneg _)

/-- Variable-selection F1 score is nonnegative. -/
theorem f1Score_nonneg {p : ℕ} (β βHat : Fin p → ℝ) : 0 ≤ f1Score β βHat :=
  f1Score_def β βHat ▸ div_nonneg (mul_nonneg zero_le_two
      (mul_nonneg (precisionScore_nonneg _ _) (recallScore_nonneg _ _)))
    (add_nonneg (precisionScore_nonneg _ _) (recallScore_nonneg _ _))

/-- Variable-selection F1 score is at most `1`. -/
theorem f1Score_le_one {p : ℕ} (β βHat : Fin p → ℝ) : f1Score β βHat ≤ 1 := by
  rw [f1Score_def]
  have hp0 := precisionScore_nonneg β βHat; have hp1 := precisionScore_le_one β βHat
  have hr0 := recallScore_nonneg β βHat; have hr1 := recallScore_le_one β βHat
  refine div_le_one_of_le₀ ?_ (add_nonneg hp0 hr0)
  nlinarith [mul_nonneg hp0 (sub_nonneg.mpr hr1), mul_nonneg hr0 (sub_nonneg.mpr hp1)]

end Papers.arxiv_2312_00130
