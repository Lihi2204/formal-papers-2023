/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk A Lorenz, Felix Schneppe, Lionel
   Tondji, "Linearly convergent adjoint free solution of least squares problems by random
   descent", arXiv:2306.01946v2, https://arxiv.org/abs/2306.01946, DOI:
   https://doi.org/10.1088/1361-6420/ad08ed. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_01946/README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.LandweberRegularization
public import Papers.arxiv_2306_01946.Spectral.SVDTools

/-!
# Finite-Dimensional Landweber, Rectangular Embeddings, and Inverse Integration

Formalization of finite-dimensional Landweber singular-vector convergence, rectangular-to-square
reductions, and
the discrete cumulative-sum inverse integration operator in
Sections 4 and 5 of `arXiv:2306.01946v2`:

1. **Finite-dimensional Landweber iteration**:
   `landweberStepFinite`, `landweberIterFinite`, exact bridge to `ContinuousLinearMap.landweberIter`
   for `0 ≤ ω`, singular-triple recurrence and closed-form identity, and `exists_svd_fin`
   specialization.
2. **Rectangular-to-square embeddings**: zero-padding rows for
   underdetermined systems (`m ≤ d`) and zero-padding columns for overdetermined systems (`d ≤ m`),
   preserving linear solutions and normal-equation solutions (`Ãᵀ Ã ṽ = Ãᵀ b`).
3. **Discrete inverse integration operator**: cumulative-sum
   matrix `invIntegrationMatrix d` (lower-triangular, `det = 1`, `IsUnit`, `0 < minSingularValue`
   for `[NeZero d]`).

## Main declarations

- **Landweber**: `landweberStepFinite`, `landweberStepFinite_def`, `landweberStepFinite_apply`,
  `landweberIterFinite`, `landweberIterFinite_def`, `landweberIterFinite_zero`,
  `landweberIterFinite_succ`, `landweberStepFinite_eq_landweberStep`,
  `landweberIterFinite_eq_landweberIter`, `landweberIterFinite_eq_landweberIter_clm`,
  `inner_landweberStepFinite_sub_eq`, `inner_landweberIterFinite_sub_eq`,
  `inner_landweberIterFinite_sub_eq_of_sigma_eq_zero`,
  `exists_svd_fin_inner_landweberIterFinite_sub_eq`.
- **Rectangular-to-square embeddings**: `padUnderdetermined`, `padUnderdetermined_def`,
  `padUnderdetermined_apply`, `padVec`, `padVec_def`, `padVec_apply`, `padVec_castLE`,
  `padVec_injective`, `norm_padVec`, `toEuclideanLin_padUnderdetermined`,
  `toEuclideanLin_padUnderdetermined_eq_iff`, `padOverdetermined`, `padOverdetermined_def`,
  `padOverdetermined_apply`, `transpose_padOverdetermined`, `toEuclideanLin_padOverdetermined`,
  `toEuclideanLin_padOverdetermined_eq_iff_of_eq`, `toEuclideanLin_padOverdetermined_eq_iff`,
  `normal_padOverdetermined_eq_iff_of_eq`, `normal_padOverdetermined_eq_iff`.
- **Inverse integration**: `invIntegrationMatrix`, `invIntegrationMatrix_def`,
  `invIntegrationMatrix_apply`, `toEuclideanLin_invIntegrationMatrix_apply`,
  `isLowerTriangular_invIntegrationMatrix`, `isUpperTriangular_transpose_invIntegrationMatrix`,
  `det_invIntegrationMatrix`, `isUnit_invIntegrationMatrix`,
  `injective_toEuclideanLin_invIntegrationMatrix`, `minSingularValue_invIntegrationMatrix_pos`,
  `minPosSingularValue_invIntegrationMatrix_pos`.

## Source correspondence (`ip_article.tex`)

- `\label{thm:conv-singvec-lw}` (Section `\label{sec:illposed}`).
- Underdetermined and overdetermined square reductions (`\label{sec:comparison}`, lines 1016–1035).
- Discrete inverse integration operator (`\label{sec:ill-posed-problems}`, line 1079).

## Formalization Notes

- **Minor `.tex` typos**: line 1034 writes `Ãᵀ A` for `Ãᵀ Ã`; line 1079 writes `∑_{j=1}^i v_i`
  for `∑_{j=1}^i v_j`. Both are stated correctly here.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01946

open Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

section LandweberFinite

/-- One Landweber iteration step for a finite-dimensional real matrix `A : Matrix (Fin m) (Fin d) ℝ`
with noisy right-hand side `b_tilde` and stepsize `ω`: `v - ω • Aᵀ (A v - b_tilde)`. -/
def landweberStepFinite {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin m)) (ω : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  v - ω • Aᵀ.toEuclideanLin (A.toEuclideanLin v - b_tilde)

/-- Definitional expansion of `landweberStepFinite`. -/
theorem landweberStepFinite_def {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin m)) (ω : ℝ) :
    landweberStepFinite A b_tilde ω =
      fun v ↦ v - ω • Aᵀ.toEuclideanLin (A.toEuclideanLin v - b_tilde) := by rfl

/-- Evaluation of `landweberStepFinite`. -/
@[simp, grind =]
theorem landweberStepFinite_apply {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin m)) (ω : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    landweberStepFinite A b_tilde ω v =
      v - ω • Aᵀ.toEuclideanLin (A.toEuclideanLin v - b_tilde) := by rfl

/-- The `k`-th iterate of finite-dimensional Landweber iteration from `v₀` with stepsize `ω` and
right-hand side `b_tilde`. -/
def landweberIterFinite {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin m)) (ω : ℝ) (v₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  (landweberStepFinite A b_tilde ω)^[k] v₀

/-- Definitional expansion of `landweberIterFinite`. -/
theorem landweberIterFinite_def {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin m)) (ω : ℝ) (v₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    landweberIterFinite A b_tilde ω v₀ k = (landweberStepFinite A b_tilde ω)^[k] v₀ := by rfl

/-- Zeroth iterate of `landweberIterFinite` equals `v₀`. -/
@[simp, grind =]
theorem landweberIterFinite_zero {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin m)) (ω : ℝ) (v₀ : EuclideanSpace ℝ (Fin d)) :
    landweberIterFinite A b_tilde ω v₀ 0 = v₀ := by rfl

/-- Successor step of `landweberIterFinite`. -/
@[simp, grind =]
theorem landweberIterFinite_succ {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin m)) (ω : ℝ) (v₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    landweberIterFinite A b_tilde ω v₀ (k + 1) =
      landweberStepFinite A b_tilde ω (landweberIterFinite A b_tilde ω v₀ k) :=
  Function.iterate_succ_apply' (landweberStepFinite A b_tilde ω) k v₀

private lemma toContinuousLinearMap_toEuclideanLin_adjoint {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) :
    A.toEuclideanLin.toContinuousLinearMap.adjoint =
      Aᵀ.toEuclideanLin.toContinuousLinearMap := by
  rw [← LinearMap.adjoint_toContinuousLinearMap, ← Matrix.conjTranspose_eq_transpose_of_trivial A,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

/-- Bridge between one finite-dimensional Landweber step and
`ContinuousLinearMap.landweberStep` for `0 ≤ ω`. -/
theorem landweberStepFinite_eq_landweberStep {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin m)) {ω : ℝ} (hω : 0 ≤ ω)
    (v : EuclideanSpace ℝ (Fin d)) :
    landweberStepFinite A b_tilde ω v =
      (Real.sqrt ω • A.toEuclideanLin.toContinuousLinearMap).landweberStep
        0 (Real.sqrt ω • b_tilde) v := by
  rw [landweberStepFinite_apply, ContinuousLinearMap.landweberStep_def, zero_add]
  have hadj : (Real.sqrt ω • A.toEuclideanLin.toContinuousLinearMap).adjoint =
      Real.sqrt ω • Aᵀ.toEuclideanLin.toContinuousLinearMap := by
    rw [map_smulₛₗ, starRingEnd_apply, star_trivial, toContinuousLinearMap_toEuclideanLin_adjoint]
  have happly₁ : ∀ (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) (c : ℝ)
      (z : EuclideanSpace ℝ (Fin d)), (c • T) z = c • T z := fun _ _ _ ↦ rfl
  have happly₂ : ∀ (T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d)) (c : ℝ)
      (z : EuclideanSpace ℝ (Fin m)), (c • T) z = c • T z := fun _ _ _ ↦ rfl
  rw [hadj, happly₁, happly₂, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_toContinuousLinearMap']
  have hsub : Real.sqrt ω • b_tilde - Real.sqrt ω • A.toEuclideanLin v =
      Real.sqrt ω • (b_tilde - A.toEuclideanLin v) := (smul_sub _ _ _).symm
  rw [hsub, map_smul, smul_smul, Real.mul_self_sqrt hω,
    show b_tilde - A.toEuclideanLin v = -(A.toEuclideanLin v - b_tilde) by abel,
    map_neg, smul_neg, sub_eq_add_neg]

/-- Bridge between `landweberIterFinite` and `ContinuousLinearMap.landweberIter` for `0 ≤ ω`. -/
theorem landweberIterFinite_eq_landweberIter {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin m)) {ω : ℝ} (hω : 0 ≤ ω)
    (v₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    landweberIterFinite A b_tilde ω v₀ k =
      (Real.sqrt ω • A.toEuclideanLin.toContinuousLinearMap).landweberIter
        0 (Real.sqrt ω • b_tilde) v₀ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [landweberIterFinite_succ, ContinuousLinearMap.landweberIter_succ, ih,
        landweberStepFinite_eq_landweberStep A b_tilde hω]

/-- Square-matrix specialization of `landweberIterFinite_eq_landweberIter` using
`Matrix.toEuclideanCLM`. -/
theorem landweberIterFinite_eq_landweberIter_clm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin d)) {ω : ℝ} (hω : 0 ≤ ω)
    (v₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    landweberIterFinite A b_tilde ω v₀ k =
      (Real.sqrt ω • (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A)).landweberIter
        0 (Real.sqrt ω • b_tilde) v₀ k := by
  have hclm : Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A =
      A.toEuclideanLin.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun x ↦
      LinearMap.congr_fun (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin A) x
  rw [hclm]
  exact landweberIterFinite_eq_landweberIter A b_tilde hω v₀ k

/-- One-step singular-vector projection recurrence for finite-dimensional Landweber iteration:
if `A v_hat = b`, `A u = σ • w`, and `(Aᵀ * A) u = σ ^ 2 • u`, then
`⟪landweberStepFinite A (b + r) ω v - v_hat, u⟫ =`
`(1 - ω * σ ^ 2) * ⟪v - v_hat, u⟫ + ω * σ * ⟪r, w⟫`. -/
theorem inner_landweberStepFinite_sub_eq {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {v_hat : EuclideanSpace ℝ (Fin d)}
    (hb : A.toEuclideanLin v_hat = b)
    {u : EuclideanSpace ℝ (Fin d)} {w : EuclideanSpace ℝ (Fin m)} {σ : ℝ}
    (hAu : A.toEuclideanLin u = σ • w)
    (hATA : (Aᵀ * A).toEuclideanLin u = (σ ^ 2) • u)
    (r : EuclideanSpace ℝ (Fin m)) (ω : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪landweberStepFinite A (b + r) ω v - v_hat, u⟫_ℝ =
      (1 - ω * σ ^ 2) * ⟪v - v_hat, u⟫_ℝ + ω * σ * ⟪r, w⟫_ℝ := by
  have hM : (ω • (1 : Matrix (Fin d) (Fin d) ℝ)).IsSymm := by
    rw [IsSymm, transpose_smul, transpose_one]
  have hMu : (ω • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin u = ω • u := by
    rw [map_smul, LinearMap.smul_apply]; simp [toEuclideanLin]
  have hstep : landweberStepFinite A (b + r) ω v =
      v - (ω • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin
        (Aᵀ.toEuclideanLin (A.toEuclideanLin v - (b + r))) := by
    rw [landweberStepFinite_apply, map_smul, LinearMap.smul_apply]; simp [toEuclideanLin]
  rw [hstep]
  exact inner_svd_step_recurrence A hM hAu hATA hMu hb

/-- Singular-vector error decomposition: singular-vector error decomposition for finite-dimensional
Landweber iteration with noisy right-hand side `b + r`, exact solution `A v_hat = b`, and
nonzero singular value `σ ≠ 0`. -/
theorem inner_landweberIterFinite_sub_eq {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {v_hat : EuclideanSpace ℝ (Fin d)}
    (hb : A.toEuclideanLin v_hat = b)
    {u : EuclideanSpace ℝ (Fin d)} {w : EuclideanSpace ℝ (Fin m)} {σ : ℝ}
    (hAu : A.toEuclideanLin u = σ • w) (hATA : (Aᵀ * A).toEuclideanLin u = (σ ^ 2) • u)
    (hσ : σ ≠ 0) (r : EuclideanSpace ℝ (Fin m)) (ω : ℝ) (v₀ : EuclideanSpace ℝ (Fin d))
    (k : ℕ) :
    ⟪landweberIterFinite A (b + r) ω v₀ k - v_hat, u⟫_ℝ =
      (1 - ω * σ ^ 2) ^ k * ⟪v₀ - v_hat, u⟫_ℝ +
        ((1 - (1 - ω * σ ^ 2) ^ k) / σ) * ⟪r, w⟫_ℝ := by
  let seq : ℕ → ℝ := fun j ↦ ⟪landweberIterFinite A (b + r) ω v₀ j - v_hat, u⟫_ℝ
  have hstep (j : ℕ) : seq (j + 1) = (1 - ω * σ ^ 2) * seq j + ω * σ * ⟪r, w⟫_ℝ := by
    dsimp only [seq]; rw [landweberIterFinite_succ]
    exact inner_landweberStepFinite_sub_eq A hb hAu hATA r ω _
  simpa only [seq, landweberIterFinite_zero] using
    svd_affine_recurrence_closed_form seq ω σ ⟪r, w⟫_ℝ hσ hstep k

/-- Nullspace (`σ = 0`) branch: singular-mode projection remains constant at `⟪v₀ - v_hat, u⟫_ℝ` for
all `k : ℕ`. -/
theorem inner_landweberIterFinite_sub_eq_of_sigma_eq_zero {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {v_hat : EuclideanSpace ℝ (Fin d)}
    (hb : A.toEuclideanLin v_hat = b)
    {u : EuclideanSpace ℝ (Fin d)} {w : EuclideanSpace ℝ (Fin m)} {σ : ℝ}
    (hAu : A.toEuclideanLin u = σ • w) (hATA : (Aᵀ * A).toEuclideanLin u = (σ ^ 2) • u)
    (hσ0 : σ = 0) (r : EuclideanSpace ℝ (Fin m)) (ω : ℝ) (v₀ : EuclideanSpace ℝ (Fin d))
    (k : ℕ) :
    ⟪landweberIterFinite A (b + r) ω v₀ k - v_hat, u⟫_ℝ = ⟪v₀ - v_hat, u⟫_ℝ := by
  induction k with
  | zero => simp [landweberIterFinite_zero]
  | succ k ih =>
      rw [landweberIterFinite_succ, inner_landweberStepFinite_sub_eq A hb hAu hATA r ω _, hσ0]
      simpa using ih

/-- Specialization to the canonical singular bases from `exists_svd_fin A`, handling both positive
(`0 < σ i`) and zero (`σ i = 0`) singular modes. -/
theorem exists_svd_fin_inner_landweberIterFinite_sub_eq {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) {b : EuclideanSpace ℝ (Fin m)}
    {v_hat : EuclideanSpace ℝ (Fin d)} (hb : A.toEuclideanLin v_hat = b)
    (r : EuclideanSpace ℝ (Fin m)) (ω : ℝ) (v₀ : EuclideanSpace ℝ (Fin d)) :
    let σ := A.toEuclideanLin.singularValues
    ∃ (u : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
      (w : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))),
      (∀ i : Fin d, (Aᵀ * A).toEuclideanLin (u i) = (σ i ^ 2) • u i) ∧
      (∀ (i : Fin d) (j : Fin m), (i : ℕ) = j →
        A.toEuclideanLin (u i) = σ i • w j ∧
        (0 < σ i → ∀ k : ℕ, ⟪landweberIterFinite A (b + r) ω v₀ k - v_hat, u i⟫_ℝ =
          (1 - ω * σ i ^ 2) ^ k * ⟪v₀ - v_hat, u i⟫_ℝ +
            ((1 - (1 - ω * σ i ^ 2) ^ k) / σ i) * ⟪r, w j⟫_ℝ) ∧
        (σ i = 0 → ∀ k : ℕ, ⟪landweberIterFinite A (b + r) ω v₀ k - v_hat, u i⟫_ℝ =
          ⟪v₀ - v_hat, u i⟫_ℝ)) := by
  dsimp only
  obtain ⟨u, w, _, _, _, hATA, _, hpair, _, _⟩ := exists_svd_fin A
  refine ⟨u, w, hATA, fun i j hij ↦ ⟨(hpair i j hij).1,
    fun hσ k ↦ inner_landweberIterFinite_sub_eq A hb (hpair i j hij).1 (hATA i) hσ.ne' r ω v₀ k,
    fun hσ0 k ↦ inner_landweberIterFinite_sub_eq_of_sigma_eq_zero A hb (hpair i j hij).1 (hATA i)
      hσ0 r ω v₀ k⟩⟩

end LandweberFinite

section RectangularEmbeddings

private lemma fin_addCases_pad {m d : ℕ} {α : Type*} (hm : m ≤ d) (u : Fin m → α) (z : α)
    (i : Fin d) :
    Fin.addCases u (fun _ : Fin (d - m) ↦ z) ((finCongr (Nat.add_sub_cancel' hm)).symm i) =
      if hi : (i : ℕ) < m then u ⟨i, hi⟩ else z := by
  by_cases hi : (i : ℕ) < m
  · rw [show (finCongr (Nat.add_sub_cancel' hm)).symm i = Fin.castAdd (d - m) ⟨i, hi⟩ from rfl,
      Fin.addCases_left]
    simp [hi]
  · rw [show (finCongr (Nat.add_sub_cancel' hm)).symm i =
        Fin.natAdd m ⟨i - m, by omega⟩ from Fin.ext (by simp; omega),
      Fin.addCases_right]
    simp [hi]

/-- Zero-padding the rows of an underdetermined matrix `A : Matrix (Fin m) (Fin d) ℝ` (`m ≤ d`)
to produce a square `d × d` matrix `(A; 0)`. -/
def padUnderdetermined {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (hm : m ≤ d) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun (i : Fin d) (j : Fin d) ↦
    Fin.addCases (fun r : Fin m ↦ A r j) (fun _ : Fin (d - m) ↦ (0 : ℝ))
      ((finCongr (Nat.add_sub_cancel' hm)).symm i)

/-- Definitional expansion of `padUnderdetermined`. -/
theorem padUnderdetermined_def {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (hm : m ≤ d) :
    padUnderdetermined A hm =
      Matrix.of fun (i : Fin d) (j : Fin d) ↦
        Fin.addCases (fun r : Fin m ↦ A r j) (fun _ : Fin (d - m) ↦ (0 : ℝ))
          ((finCongr (Nat.add_sub_cancel' hm)).symm i) := by rfl

/-- Entrywise evaluation of `padUnderdetermined`. -/
@[simp, grind =]
theorem padUnderdetermined_apply {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (hm : m ≤ d)
    (i j : Fin d) :
    padUnderdetermined A hm i j = if hi : (i : ℕ) < m then A ⟨i, hi⟩ j else 0 :=
  fin_addCases_pad hm (fun r : Fin m ↦ A r j) 0 i

/-- Zero-padding a vector `b : EuclideanSpace ℝ (Fin m)` (`m ≤ d`) into `EuclideanSpace ℝ (Fin d)`.
-/
def padVec {m d : ℕ} (b : EuclideanSpace ℝ (Fin m)) (hm : m ≤ d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦
    Fin.addCases (fun r : Fin m ↦ b r) (fun _ : Fin (d - m) ↦ (0 : ℝ))
      ((finCongr (Nat.add_sub_cancel' hm)).symm i)

/-- Definitional expansion of `padVec`. -/
theorem padVec_def {m d : ℕ} (b : EuclideanSpace ℝ (Fin m)) (hm : m ≤ d) :
    padVec b hm =
      WithLp.toLp 2 fun i : Fin d ↦
        Fin.addCases (fun r : Fin m ↦ b r) (fun _ : Fin (d - m) ↦ (0 : ℝ))
          ((finCongr (Nat.add_sub_cancel' hm)).symm i) := by rfl

/-- Coordinatewise evaluation of `padVec`. -/
@[simp, grind =]
theorem padVec_apply {m d : ℕ} (b : EuclideanSpace ℝ (Fin m)) (hm : m ≤ d) (i : Fin d) :
    padVec b hm i = if hi : (i : ℕ) < m then b ⟨i, hi⟩ else 0 :=
  fin_addCases_pad hm (fun r : Fin m ↦ b r) 0 i

/-- `padVec` preserves the original coordinates on `Fin.castLE hm`. -/
theorem padVec_castLE {m d : ℕ} (b : EuclideanSpace ℝ (Fin m)) (hm : m ≤ d) (i : Fin m) :
    padVec b hm (Fin.castLE hm i) = b i := by
  simp [padVec_apply, i.2]

/-- `padVec` is injective when `m ≤ d`. -/
theorem padVec_injective {m d : ℕ} (hm : m ≤ d) :
    Function.Injective (fun b : EuclideanSpace ℝ (Fin m) ↦ padVec b hm) := by
  intro b₁ b₂ hb
  ext i
  have hi := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x (Fin.castLE hm i)) hb
  simpa using hi

private lemma norm_padVec_helper_sum {m d : ℕ} (hm : m ≤ d) (f : Fin m → ℝ) :
    (∑ i : Fin d, if hi : (i : ℕ) < m then f ⟨i, hi⟩ else 0) = ∑ i : Fin m, f i := by
  have heq : (∑ i : Fin d, if hi : (i : ℕ) < m then f ⟨i, hi⟩ else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ (i : ℕ) < m),
        if hi : (i : ℕ) < m then f ⟨i, hi⟩ else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> rfl
  rw [heq]
  refine Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
    (fun j _ ↦ ⟨Fin.castLE hm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
    (fun i hi ↦ ?_)
  have hi' : (i : ℕ) < m := (Finset.mem_filter.mp hi).2
  simp [hi']

/-- `padVec` is an isometric embedding (`‖padVec b hm‖ = ‖b‖`) when `m ≤ d`. -/
theorem norm_padVec {m d : ℕ} (b : EuclideanSpace ℝ (Fin m)) (hm : m ≤ d) :
    ‖padVec b hm‖ = ‖b‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, padVec_apply]
  have hsplit : (∑ i : Fin d, (if hi : (i : ℕ) < m then b ⟨i, hi⟩ else 0) ^ 2) =
      ∑ i : Fin d, if hi : (i : ℕ) < m then b ⟨i, hi⟩ ^ 2 else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  rw [hsplit]
  exact norm_padVec_helper_sum hm (fun i : Fin m ↦ b i ^ 2)

/-- Action of `padUnderdetermined A hm` equals zero-padding `A v`. -/
theorem toEuclideanLin_padUnderdetermined {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (hm : m ≤ d)
    (v : EuclideanSpace ℝ (Fin d)) :
    (padUnderdetermined A hm).toEuclideanLin v = padVec (A.toEuclideanLin v) hm := by
  ext i
  simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, padUnderdetermined_apply,
    padVec_apply]
  split_ifs with hi
  · rfl
  · simp

/-- Underdetermined square reduction: `v` solves `Ã v = b̃` iff it solves `A v = b`. -/
theorem toEuclideanLin_padUnderdetermined_eq_iff {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (hm : m ≤ d) (b : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin d)) :
    (padUnderdetermined A hm).toEuclideanLin v = padVec b hm ↔ A.toEuclideanLin v = b := by
  rw [toEuclideanLin_padUnderdetermined, (padVec_injective hm).eq_iff]

/-- Zero-padding the columns of an overdetermined matrix `A : Matrix (Fin m) (Fin d) ℝ` (`d ≤ m`)
to produce a square `m × m` matrix `(A 0)`. -/
def padOverdetermined {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (hd : d ≤ m) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun (i : Fin m) (j : Fin m) ↦
    Fin.addCases (fun c : Fin d ↦ A i c) (fun _ : Fin (m - d) ↦ (0 : ℝ))
      ((finCongr (Nat.add_sub_cancel' hd)).symm j)

/-- Definitional expansion of `padOverdetermined`. -/
theorem padOverdetermined_def {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (hd : d ≤ m) :
    padOverdetermined A hd =
      Matrix.of fun (i : Fin m) (j : Fin m) ↦
        Fin.addCases (fun c : Fin d ↦ A i c) (fun _ : Fin (m - d) ↦ (0 : ℝ))
          ((finCongr (Nat.add_sub_cancel' hd)).symm j) := by rfl

/-- Entrywise evaluation of `padOverdetermined`. -/
@[simp, grind =]
theorem padOverdetermined_apply {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (hd : d ≤ m)
    (i j : Fin m) :
    padOverdetermined A hd i j = if hj : (j : ℕ) < d then A i ⟨j, hj⟩ else 0 :=
  fin_addCases_pad hd (fun c : Fin d ↦ A i c) 0 j

/-- The transpose of `padOverdetermined A hd` is `padUnderdetermined Aᵀ hd`. -/
theorem transpose_padOverdetermined {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (hd : d ≤ m) :
    (padOverdetermined A hd)ᵀ = padUnderdetermined Aᵀ hd := by
  ext i j
  simp [padOverdetermined_apply, padUnderdetermined_apply]

/-- Action of `padOverdetermined A hd` on `v_tilde` depends only on its first `d` coordinates. -/
theorem toEuclideanLin_padOverdetermined {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (hd : d ≤ m)
    (v_tilde : EuclideanSpace ℝ (Fin m)) :
    (padOverdetermined A hd).toEuclideanLin v_tilde =
      A.toEuclideanLin (WithLp.toLp 2 fun j : Fin d ↦ v_tilde ⟨j, lt_of_lt_of_le j.2 hd⟩) := by
  ext i
  simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, padOverdetermined_apply,
    WithLp.ofLp_toLp]
  have hpt : (∑ j : Fin m, (if hj : (j : ℕ) < d then A i ⟨j, hj⟩ else 0) * v_tilde j) =
      ∑ j : Fin m, if hj : (j : ℕ) < d then A i ⟨j, hj⟩ * v_tilde j else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  rw [hpt]
  exact norm_padVec_helper_sum hd (fun j : Fin d ↦ A i j * v_tilde ⟨j, lt_of_lt_of_le j.2 hd⟩)

/-- Overdetermined square reduction (universal extension form): for any extension `v_tilde = (v, w)`
agreeing with `v` on the first `d` coordinates, `Ã v_tilde = b ↔ A v = b`. -/
theorem toEuclideanLin_padOverdetermined_eq_iff_of_eq {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (hd : d ≤ m) (b : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin d))
    (v_tilde : EuclideanSpace ℝ (Fin m))
    (hv : ∀ j : Fin d, v_tilde ⟨j, lt_of_lt_of_le j.2 hd⟩ = v j) :
    (padOverdetermined A hd).toEuclideanLin v_tilde = b ↔ A.toEuclideanLin v = b := by
  have hv_eq : (WithLp.toLp 2 fun j : Fin d ↦ v_tilde ⟨j, lt_of_lt_of_le j.2 hd⟩) = v := by
    ext j; exact hv j
  rw [toEuclideanLin_padOverdetermined, hv_eq]

/-- Overdetermined square reduction (existential form): there exists an extension `w` extending `v`
such that `Ã (WithLp.toLp 2 w) = b` iff `A v = b`. -/
theorem toEuclideanLin_padOverdetermined_eq_iff {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (hd : d ≤ m) (b : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin d)) :
    (∃ w : Fin m → ℝ, (∀ j : Fin d, w ⟨j, lt_of_lt_of_le j.2 hd⟩ = v j) ∧
        (padOverdetermined A hd).toEuclideanLin (WithLp.toLp 2 w) = b) ↔
      A.toEuclideanLin v = b := by
  constructor
  · rintro ⟨w, hw, hAw⟩
    exact (toEuclideanLin_padOverdetermined_eq_iff_of_eq A hd b v (WithLp.toLp 2 w) hw).mp hAw
  · intro hv
    refine ⟨(padVec v hd).ofLp, fun j ↦ padVec_castLE v hd j, ?_⟩
    exact (toEuclideanLin_padOverdetermined_eq_iff_of_eq A hd b v (padVec v hd)
      (fun j ↦ padVec_castLE v hd j)).mpr hv

/-- Overdetermined normal equations (universal extension form): for any extension `v_tilde = (v, w)`
agreeing with `v` on the first `d` coordinates, `(Ãᵀ * Ã) v_tilde = Ãᵀ b ↔ (Aᵀ * A) v = Aᵀ b`. -/
theorem normal_padOverdetermined_eq_iff_of_eq {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (hd : d ≤ m) (b : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin d))
    (v_tilde : EuclideanSpace ℝ (Fin m))
    (hv : ∀ j : Fin d, v_tilde ⟨j, lt_of_lt_of_le j.2 hd⟩ = v j) :
    ((padOverdetermined A hd)ᵀ * padOverdetermined A hd).toEuclideanLin v_tilde =
        (padOverdetermined A hd)ᵀ.toEuclideanLin b ↔
      (Aᵀ * A).toEuclideanLin v = Aᵀ.toEuclideanLin b := by
  have hcomp_pad :
      ((padOverdetermined A hd)ᵀ * padOverdetermined A hd).toEuclideanLin v_tilde =
        (padOverdetermined A hd)ᵀ.toEuclideanLin
          ((padOverdetermined A hd).toEuclideanLin v_tilde) := by
    ext i; simp [Matrix.mulVec_mulVec]
  have hcomp_A : (Aᵀ * A).toEuclideanLin v = Aᵀ.toEuclideanLin (A.toEuclideanLin v) := by
    ext i; simp [Matrix.mulVec_mulVec]
  have hv_eq : (WithLp.toLp 2 fun j : Fin d ↦ v_tilde ⟨j, lt_of_lt_of_le j.2 hd⟩) = v := by
    ext j; exact hv j
  rw [hcomp_pad, toEuclideanLin_padOverdetermined, hv_eq, transpose_padOverdetermined,
    toEuclideanLin_padUnderdetermined, toEuclideanLin_padUnderdetermined,
    (padVec_injective hd).eq_iff, hcomp_A]

/-- Overdetermined normal equations (existential form): there exists an extension `v_tilde`
extending `v` such that `(Ãᵀ * Ã) v_tilde = Ãᵀ b` iff `(Aᵀ * A) v = Aᵀ b`. -/
theorem normal_padOverdetermined_eq_iff {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (hd : d ≤ m)
    (b : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin d)) :
    (∃ v_tilde : EuclideanSpace ℝ (Fin m),
        (∀ j : Fin d, v_tilde ⟨j, lt_of_lt_of_le j.2 hd⟩ = v j) ∧
        ((padOverdetermined A hd)ᵀ * padOverdetermined A hd).toEuclideanLin v_tilde =
          (padOverdetermined A hd)ᵀ.toEuclideanLin b) ↔
      (Aᵀ * A).toEuclideanLin v = Aᵀ.toEuclideanLin b := by
  constructor
  · rintro ⟨v_tilde, hv, hnorm⟩
    exact (normal_padOverdetermined_eq_iff_of_eq A hd b v v_tilde hv).mp hnorm
  · intro hv
    refine ⟨padVec v hd, fun j ↦ padVec_castLE v hd j, ?_⟩
    exact (normal_padOverdetermined_eq_iff_of_eq A hd b v (padVec v hd)
      (fun j ↦ padVec_castLE v hd j)).mpr hv

end RectangularEmbeddings

section InverseIntegration

/-- The `d × d` discrete cumulative-sum (inverse integration) matrix `(A v)_i = ∑_{j ≤ i} v_j`. -/
def invIntegrationMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ if j ≤ i then 1 else 0

/-- Definitional expansion of `invIntegrationMatrix`. -/
theorem invIntegrationMatrix_def (d : ℕ) :
    invIntegrationMatrix d = Matrix.of fun i j ↦ if j ≤ i then 1 else 0 := by rfl

/-- Entrywise evaluation of `invIntegrationMatrix`. -/
@[simp, grind =]
theorem invIntegrationMatrix_apply (d : ℕ) (i j : Fin d) :
    invIntegrationMatrix d i j = if j ≤ i then 1 else 0 := by rfl

/-- Action formula for the discrete inverse integration operator:
`((invIntegrationMatrix d).toEuclideanLin v) i = ∑ j ∈ Finset.univ.filter (· ≤ i), v j`. -/
theorem toEuclideanLin_invIntegrationMatrix_apply (d : ℕ) (v : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    (invIntegrationMatrix d).toEuclideanLin v i =
      ∑ j ∈ Finset.univ.filter (· ≤ i), v j := by
  simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, invIntegrationMatrix_apply]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- `invIntegrationMatrix d` is lower triangular (`BlockTriangular OrderDual.toDual`). -/
theorem isLowerTriangular_invIntegrationMatrix (d : ℕ) :
    (invIntegrationMatrix d).IsLowerTriangular := by
  intro i j hij
  have hlt : i < j := hij
  simp [invIntegrationMatrix_apply, not_le.mpr hlt]

/-- `(invIntegrationMatrix d)ᵀ` is upper triangular (`BlockTriangular id`). -/
theorem isUpperTriangular_transpose_invIntegrationMatrix (d : ℕ) :
    (invIntegrationMatrix d)ᵀ.IsUpperTriangular :=
  (isLowerTriangular_invIntegrationMatrix d).transpose

/-- The discrete inverse integration matrix has determinant `1`. -/
theorem det_invIntegrationMatrix (d : ℕ) : (invIntegrationMatrix d).det = 1 := by
  rw [det_of_isLowerTriangular (invIntegrationMatrix d) (isLowerTriangular_invIntegrationMatrix d)]
  exact Finset.prod_eq_one fun i _ ↦ by simp

/-- The discrete inverse integration matrix is invertible (`IsUnit`). -/
theorem isUnit_invIntegrationMatrix (d : ℕ) : IsUnit (invIntegrationMatrix d) :=
  (isUnit_iff_isUnit_det _).mpr (by rw [det_invIntegrationMatrix]; exact isUnit_one)

/-- `invIntegrationMatrix d` induces an injective linear map on `EuclideanSpace ℝ (Fin d)`. -/
theorem injective_toEuclideanLin_invIntegrationMatrix (d : ℕ) :
    Function.Injective (invIntegrationMatrix d).toEuclideanLin := by
  intro u v huv
  have hunit := isUnit_invIntegrationMatrix d
  apply WithLp.ofLp_injective 2
  have hmv : (invIntegrationMatrix d) *ᵥ u.ofLp = (invIntegrationMatrix d) *ᵥ v.ofLp :=
    congrArg WithLp.ofLp huv
  have hinv := congrArg ((invIntegrationMatrix d)⁻¹ *ᵥ ·) hmv
  simpa [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hunit)] using hinv

/-- For positive `d` (`[NeZero d]`), the smallest singular value of `invIntegrationMatrix d` is
strictly positive. -/
theorem minSingularValue_invIntegrationMatrix_pos (d : ℕ) [NeZero d] :
    0 < (invIntegrationMatrix d).minSingularValue :=
  (minSingularValue_pos_iff _).mpr
    ⟨inferInstance, injective_toEuclideanLin_invIntegrationMatrix d⟩

/-- For positive `d` (`[NeZero d]`), the smallest positive singular value of
`invIntegrationMatrix d` is strictly positive. -/
theorem minPosSingularValue_invIntegrationMatrix_pos (d : ℕ) [NeZero d] :
    0 < (invIntegrationMatrix d).minPosSingularValue := by
  rw [minPosSingularValue_eq_minSingularValue_of_injective
    (injective_toEuclideanLin_invIntegrationMatrix d)]
  exact minSingularValue_invIntegrationMatrix_pos d

end InverseIntegration

end Papers.arxiv_2306_01946

end

end
