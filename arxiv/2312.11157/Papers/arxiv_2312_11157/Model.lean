module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alaeddine Zahir, Khalide Jbilou, Ahmed
   Ratnani, "A low-rank non-convex norm method for multiview graph clustering", arXiv:2312.11157
   (v1), https://arxiv.org/abs/2312.11157. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorProduct.TProductProximal
public import Papers.arxiv_2312_11157.Defs

import Mathlib.Tactic.FinCases

/-!
# CGMVC-NC and CGL Joint Objectives, Stiefel Feasibility, and Decompositions

Formalization of the joint optimization objectives, Stiefel manifold feasibility constraints,
coercivity/nonnegativity bounds, and viewwise decompositions for Consensus Graph-Based Multi-View
Clustering Using Low-Rank Non-Convex Norm (`CGMVC-NC`) and Consensus Graph Learning (`CGL`), from
Alaeddine Zahir, Khalide Jbilou, and Ahmed Ratnani, *"A low-rank non-convex norm method for
multiview graph clustering"* (`arXiv:2312.11157v1`).

## Main declarations

- `cgmvcObjective`, `cgmvcObjective_def`, `cgmvcObjective_apply`
- `cglObjective`, `cglObjective_def`, `cglObjective_apply`
- `IsFeasibleEmbedding`, `isFeasibleEmbedding_def`, `isFeasibleEmbedding_iff`,
  `IsFeasibleEmbedding.card_le`
- `cgmvcPenalty_nonneg`, `neg_trace_le_cgmvcObjective`, `weightedTNuclearNorm_nonneg`,
  `cglPenalty_nonneg`, `tFrobNormSq_eq_sum_lateralSlice`, `cgmvcObjective_eq_sum_views`
- Concrete non-degenerate witness `cgmvcModel_nondegenerate_witness`.

## Source correspondence

Corresponds to Section 3 and Section 4.3 of `Main.tex` (`arXiv:2312.11157v1`):

- Section 3: `cglObjective`, `weightedTNuclearNorm_nonneg`,
  `cglPenalty_nonneg`.
- Section 4.3: `cgmvcObjective`, `IsFeasibleEmbedding`,
  `IsFeasibleEmbedding.card_le`, `cgmvcPenalty_nonneg`, `neg_trace_le_cgmvcObjective`,
  `tFrobNormSq_eq_sum_lateralSlice`, `cgmvcObjective_eq_sum_views`.

## Formalization Notes

- In Eq., the source prints $A^{(v)} = D^{(v)^{-0.5}} S^{(v)} D^{(v)^{0.5}}$
  with positive exponent $0.5$ on the right factor rather than the symmetric normalization
  $D^{(v)^{-0.5}} S^{(v)} D^{(v)^{-0.5}}$ required for symmetry of $H^{(v)}$ in Section 4.4.
  `cgmvcModel_nondegenerate_witness` exhibits a symmetric nonnegative positive-degree matrix `S`
  for which `normalizedAffinity S` is symmetric whereas `cglPrintedAffinity S` is not symmetric.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2312_11157

/-! ### CGMVC-NC and CGL Objectives, Stiefel Feasibility, and Witness -/

section ObjectivesAndFeasibility

/-- Joint objective function of the Consensus Graph-Based Multi-View Clustering Using Low-Rank
Non-Convex Norm (`CGMVC-NC`) optimization problem:
`-λ ∑_v tr(F^{(v)ᵀ} A^{(v)} F^{(v)}) + (1 / 2) ‖F - T‖_F^2 + ρ ‖T‖_{t-γ}`. -/
noncomputable def cgmvcObjective {n V c : ℕ} [NeZero n]
    (A : Fin V → Matrix (Fin n) (Fin n) ℝ) (lam rho gamma : ℝ)
    (F : Fin V → Matrix (Fin n) (Fin c) ℝ) (T : Matrix.TProduct.Tensor3 n V n ℝ) : ℝ :=
  -lam * (∑ v : Fin V, ((F v)ᵀ * A v * F v).trace) +
    (1 / 2 : ℝ) * Matrix.TProduct.tFrobNormSq (embeddingTensor F - T) +
    rho * Matrix.TProduct.tGammaNorm T gamma

/-- Definitional equality for `cgmvcObjective`. -/
theorem cgmvcObjective_def {n V c : ℕ} [NeZero n]
    (A : Fin V → Matrix (Fin n) (Fin n) ℝ) (lam rho gamma : ℝ)
    (F : Fin V → Matrix (Fin n) (Fin c) ℝ) (T : Matrix.TProduct.Tensor3 n V n ℝ) :
    cgmvcObjective A lam rho gamma F T =
      -lam * (∑ v : Fin V, ((F v)ᵀ * A v * F v).trace) +
        (1 / 2 : ℝ) * Matrix.TProduct.tFrobNormSq (embeddingTensor F - T) +
        rho * Matrix.TProduct.tGammaNorm T gamma :=
  rfl

/-- Evaluation of `cgmvcObjective`. -/
@[simp, grind =]
theorem cgmvcObjective_apply {n V c : ℕ} [NeZero n]
    (A : Fin V → Matrix (Fin n) (Fin n) ℝ) (lam rho gamma : ℝ)
    (F : Fin V → Matrix (Fin n) (Fin c) ℝ) (T : Matrix.TProduct.Tensor3 n V n ℝ) :
    cgmvcObjective A lam rho gamma F T =
      -lam * (∑ v : Fin V, ((F v)ᵀ * A v * F v).trace) +
        (1 / 2 : ℝ) * Matrix.TProduct.tFrobNormSq (embeddingTensor F - T) +
        rho * Matrix.TProduct.tGammaNorm T gamma :=
  rfl

/-- Joint objective function of the Consensus Graph Learning (`CGL`) low-dimensional embedding
subproblem:
`-λ ∑_v tr(F^{(v)ᵀ} A^{(v)} F^{(v)}) + (1 / 2) ‖F - T‖_F^2 + ‖T‖_{w, *}`. -/
noncomputable def cglObjective {n V c : ℕ} [NeZero n]
    (A : Fin V → Matrix (Fin n) (Fin n) ℝ) (w : Fin (min n V) → ℝ) (lam : ℝ)
    (F : Fin V → Matrix (Fin n) (Fin c) ℝ) (T : Matrix.TProduct.Tensor3 n V n ℝ) : ℝ :=
  -lam * (∑ v : Fin V, ((F v)ᵀ * A v * F v).trace) +
    (1 / 2 : ℝ) * Matrix.TProduct.tFrobNormSq (embeddingTensor F - T) +
    Matrix.TProduct.weightedTNuclearNorm T w

/-- Definitional equality for `cglObjective`. -/
theorem cglObjective_def {n V c : ℕ} [NeZero n]
    (A : Fin V → Matrix (Fin n) (Fin n) ℝ) (w : Fin (min n V) → ℝ) (lam : ℝ)
    (F : Fin V → Matrix (Fin n) (Fin c) ℝ) (T : Matrix.TProduct.Tensor3 n V n ℝ) :
    cglObjective A w lam F T =
      -lam * (∑ v : Fin V, ((F v)ᵀ * A v * F v).trace) +
        (1 / 2 : ℝ) * Matrix.TProduct.tFrobNormSq (embeddingTensor F - T) +
        Matrix.TProduct.weightedTNuclearNorm T w :=
  rfl

/-- Evaluation of `cglObjective`. -/
@[simp, grind =]
theorem cglObjective_apply {n V c : ℕ} [NeZero n]
    (A : Fin V → Matrix (Fin n) (Fin n) ℝ) (w : Fin (min n V) → ℝ) (lam : ℝ)
    (F : Fin V → Matrix (Fin n) (Fin c) ℝ) (T : Matrix.TProduct.Tensor3 n V n ℝ) :
    cglObjective A w lam F T =
      -lam * (∑ v : Fin V, ((F v)ᵀ * A v * F v).trace) +
        (1 / 2 : ℝ) * Matrix.TProduct.tFrobNormSq (embeddingTensor F - T) +
        Matrix.TProduct.weightedTNuclearNorm T w :=
  rfl

/-- Joint Stiefel manifold feasibility constraint `F^{(v)} ∈ V_c(ℝ^n)` (`F^{(v)ᵀ} F^{(v)} = I_c`)
across all views `v : Fin V`. -/
def IsFeasibleEmbedding {n V c : ℕ} (F : Fin V → Matrix (Fin n) (Fin c) ℝ) : Prop :=
  ∀ v : Fin V, (F v).IsOrthonormalCols

/-- Definitional equality for `IsFeasibleEmbedding`. -/
theorem isFeasibleEmbedding_def {n V c : ℕ} (F : Fin V → Matrix (Fin n) (Fin c) ℝ) :
    IsFeasibleEmbedding F = ∀ v : Fin V, (F v).IsOrthonormalCols :=
  rfl

/-- Equational characterization of `IsFeasibleEmbedding`. -/
@[simp, grind =]
theorem isFeasibleEmbedding_iff {n V c : ℕ} (F : Fin V → Matrix (Fin n) (Fin c) ℝ) :
    IsFeasibleEmbedding F ↔ ∀ v : Fin V, (F v).IsOrthonormalCols :=
  Iff.rfl

/-- In any nonempty multiview family of feasible Stiefel embeddings `F^{(v)} ∈ V_c(ℝ^n)`, the
embedding dimension satisfies `c ≤ n`. -/
theorem IsFeasibleEmbedding.card_le {n V c : ℕ} [NeZero V]
    {F : Fin V → Matrix (Fin n) (Fin c) ℝ} (hF : IsFeasibleEmbedding F) : c ≤ n :=
  (hF ⟨0, NeZero.pos V⟩).le_of_fin

/-- Nonnegativity of the fidelity plus t-Gamma penalty terms
`(1 / 2) ‖F - T‖_F^2 + ρ ‖T‖_{t-γ}` when `0 ≤ ρ` and `0 < γ`. -/
theorem cgmvcPenalty_nonneg {n V c : ℕ} [NeZero n]
    {rho gamma : ℝ} (hrho : 0 ≤ rho) (hgamma : 0 < gamma)
    (F : Fin V → Matrix (Fin n) (Fin c) ℝ) (T : Matrix.TProduct.Tensor3 n V n ℝ) :
    0 ≤ (1 / 2 : ℝ) * Matrix.TProduct.tFrobNormSq (embeddingTensor F - T) +
      rho * Matrix.TProduct.tGammaNorm T gamma :=
  add_nonneg
    (mul_nonneg (by norm_num) (Matrix.TProduct.tFrobNormSq_nonneg _))
    (mul_nonneg hrho (Matrix.TProduct.tGammaNorm_nonneg T hgamma))

/-- Trace-only lower bound `-λ ∑_v tr(F^{(v)ᵀ} A^{(v)} F^{(v)}) ≤ cgmvcObjective A λ ρ γ F T`
when `0 ≤ ρ` and `0 < γ`. -/
theorem neg_trace_le_cgmvcObjective {n V c : ℕ} [NeZero n]
    (A : Fin V → Matrix (Fin n) (Fin n) ℝ)
    {lam rho gamma : ℝ} (hrho : 0 ≤ rho) (hgamma : 0 < gamma)
    (F : Fin V → Matrix (Fin n) (Fin c) ℝ) (T : Matrix.TProduct.Tensor3 n V n ℝ) :
    -lam * (∑ v : Fin V, ((F v)ᵀ * A v * F v).trace) ≤
      cgmvcObjective A lam rho gamma F T := by
  rw [cgmvcObjective_apply]
  linarith [cgmvcPenalty_nonneg hrho hgamma F T]

/-- Nonnegativity of `weightedTNuclearNorm T w` when all singular-value weights are
nonnegative. -/
theorem weightedTNuclearNorm_nonneg {N₁ N₂ N₃ : ℕ} [NeZero N₃]
    (T : Matrix.TProduct.Tensor3 N₁ N₂ N₃ ℝ)
    {w : Fin (min N₁ N₂) → ℝ} (hw : ∀ i, 0 ≤ w i) :
    0 ≤ Matrix.TProduct.weightedTNuclearNorm T w := by
  rw [Matrix.TProduct.weightedTNuclearNorm_def]
  exact Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hw i)
      ((Matrix.toEuclideanLin (Matrix.TProduct.fft3 T k)).singularValues_nonneg i)

/-- Nonnegativity of the fidelity plus weighted nuclear norm penalty terms in `cglObjective`
when all singular-value weights are nonnegative. -/
theorem cglPenalty_nonneg {n V c : ℕ} [NeZero n]
    {w : Fin (min n V) → ℝ} (hw : ∀ i, 0 ≤ w i)
    (F : Fin V → Matrix (Fin n) (Fin c) ℝ) (T : Matrix.TProduct.Tensor3 n V n ℝ) :
    0 ≤ (1 / 2 : ℝ) * Matrix.TProduct.tFrobNormSq (embeddingTensor F - T) +
      Matrix.TProduct.weightedTNuclearNorm T w :=
  add_nonneg
    (mul_nonneg (by norm_num) (Matrix.TProduct.tFrobNormSq_nonneg _))
    (weightedTNuclearNorm_nonneg T hw)

/-- Decomposition of `Matrix.TProduct.tFrobNormSq X` as the sum of squared Frobenius norms over its
lateral slices `Matrix.TProduct.lateralSlice X v`. -/
theorem tFrobNormSq_eq_sum_lateralSlice {N₁ N₂ N₃ : ℕ}
    (X : Matrix.TProduct.Tensor3 N₁ N₂ N₃ ℝ) :
    Matrix.TProduct.tFrobNormSq X =
      ∑ v : Fin N₂, ∑ i : Fin N₁, ∑ k : Fin N₃,
        (Matrix.TProduct.lateralSlice X v i k) ^ 2 := by
  change (∑ i : Fin N₁, ∑ v : Fin N₂, ∑ k : Fin N₃, (X i v k) ^ 2) = _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.TProduct.lateralSlice_apply]

/-- Viewwise decomposition of `cgmvcObjective`: the trace and Frobenius fidelity terms decompose as
a sum over views `v : Fin V` plus the `tGammaNorm` penalty `ρ ‖T‖_{t-γ}`. -/
theorem cgmvcObjective_eq_sum_views {n V c : ℕ} [NeZero n]
    (A : Fin V → Matrix (Fin n) (Fin n) ℝ) (lam rho gamma : ℝ)
    (F : Fin V → Matrix (Fin n) (Fin c) ℝ) (T : Matrix.TProduct.Tensor3 n V n ℝ) :
    cgmvcObjective A lam rho gamma F T =
      (∑ v : Fin V,
        (-lam * ((F v)ᵀ * A v * F v).trace +
          (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
            (Matrix.TProduct.lateralSlice (embeddingTensor F) v i j -
              Matrix.TProduct.lateralSlice T v i j) ^ 2)) +
      rho * Matrix.TProduct.tGammaNorm T gamma := by
  rw [cgmvcObjective_apply, tFrobNormSq_eq_sum_lateralSlice]
  have hsub : (∑ v : Fin V, ∑ i : Fin n, ∑ j : Fin n,
      (Matrix.TProduct.lateralSlice (embeddingTensor F - T) v i j) ^ 2) =
      ∑ v : Fin V, ∑ i : Fin n, ∑ j : Fin n,
        (Matrix.TProduct.lateralSlice (embeddingTensor F) v i j -
          Matrix.TProduct.lateralSlice T v i j) ^ 2 := rfl
  rw [hsub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

/-- Concrete non-degenerate `2`-view, `3`-sample, `2`-cluster (`V = 2, n = 3, c = 2`) witness
inhabiting `MultiviewSamples`, `IsFeasibleEmbedding`, `embeddingTensor`, `cgmvcObjective`,
`cglObjective`, and separating `normalizedAffinity` (symmetric) from `cglPrintedAffinity`
(asymmetric) on a symmetric nonnegative positive-degree graph. -/
theorem cgmvcModel_nondegenerate_witness :
    ∃ (samples : MultiviewSamples 2 3 ![2, 3])
      (F : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ)
      (S : Matrix (Fin 3) (Fin 3) ℝ),
      samples.viewMatrix 0 ≠ 0 ∧
      IsFeasibleEmbedding F ∧
      F 0 ≠ F 1 ∧
      rowNormSq (normalizeEmbeddingRows (F 0)) 0 = 1 ∧
      rowNormSq (normalizeEmbeddingRows (F 0)) 2 = 0 ∧
      (∀ v : Fin 2, (Matrix.TProduct.lateralSlice (embeddingTensor F) v).IsSymm) ∧
      S.IsNonnegWeightMatrix ∧
      S.IsSymm ∧
      (∀ i : Fin 3, 0 < S.outWeight i) ∧
      (normalizedAffinity S).IsSymm ∧
      ¬ (cglPrintedAffinity S).IsSymm ∧
      0 ≤ cgmvcObjective (fun _ ↦ normalizedAffinity S) 0 1 1 F 0 ∧
      -1 * (∑ v : Fin 2, ((F v)ᵀ * normalizedAffinity S * F v).trace) ≤
        cgmvcObjective (fun _ ↦ normalizedAffinity S) 1 1 1 F 0 ∧
      0 ≤ cglObjective (fun _ ↦ normalizedAffinity S) (fun _ ↦ 1) 0 F 0 := by
  let X0 : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun r i ↦ if r.1 = i.1 then (1 : ℝ) else 0
  let X1 : Matrix (Fin 3) (Fin 3) ℝ := (1 : Matrix (Fin 3) (Fin 3) ℝ)
  let viewMat : (v : Fin 2) → Matrix (Fin (![2, 3] v)) (Fin 3) ℝ
    | ⟨0, _⟩ => X0
    | ⟨1, _⟩ => X1
  let samples : MultiviewSamples 2 3 ![2, 3] := ⟨viewMat⟩
  let F0 : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.1 = j.1 then (1 : ℝ) else 0
  let F1 : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.1 = j.1 + 1 then (1 : ℝ) else 0
  let F : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ := Fin.cases F0 (fun _ ↦ F1)
  let S : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
        then (1 : ℝ) else 0
  have hX0 : samples.viewMatrix 0 ≠ 0 := by
    intro h0
    have h00 : samples.viewMatrix 0 ⟨0, by decide⟩ 0 = (0 : Matrix (Fin 2) (Fin 3) ℝ) 0 0 :=
      congrFun (congrFun h0 ⟨0, by decide⟩) 0
    change X0 0 0 = 0 at h00
    simp [X0] at h00
  have hF0_orth : F0.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, F0]
  have hF1_orth : F1.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, F1]
  have hF_feas : IsFeasibleEmbedding F := by
    rw [isFeasibleEmbedding_iff]
    intro v
    fin_cases v
    · exact hF0_orth
    · exact hF1_orth
  have hF_ne : F 0 ≠ F 1 := by
    intro h01
    have h00 := congrFun (congrFun h01 0) 0
    change F0 0 0 = F1 0 0 at h00
    simp [F0, F1] at h00
  have hrow0 : rowNormSq (F 0) 0 = 1 := by
    rw [rowNormSq_apply, Fin.sum_univ_two]
    simp [F, F0]
  have hnorm0 : rowNormSq (normalizeEmbeddingRows (F 0)) 0 = 1 :=
    rowNormSq_normalizeEmbeddingRows_eq_one (F 0) (by linarith)
  have hnorm2 : rowNormSq (normalizeEmbeddingRows (F 0)) 2 = 0 := by
    rw [rowNormSq_apply, Fin.sum_univ_two]
    simp [normalizeEmbeddingRows_apply, F, F0]
  have hS_nn : S.IsNonnegWeightMatrix := fun i j ↦ by
    dsimp only [S]
    rw [Matrix.of_apply]
    split_ifs <;> norm_num
  have hS_symm : S.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S]
  have hw0 : S.outWeight 0 = 1 := by
    rw [Matrix.outWeight_def, Fin.sum_univ_three]
    simp [S]
  have hw1 : S.outWeight 1 = 2 := by
    rw [Matrix.outWeight_def, Fin.sum_univ_three]
    simp [S]
    norm_num
  have hw2 : S.outWeight 2 = 1 := by
    rw [Matrix.outWeight_def, Fin.sum_univ_three]
    simp [S]
  have hS_pos : ∀ i : Fin 3, 0 < S.outWeight i := fun i ↦ by
    fin_cases i
    · dsimp; rw [hw0]; norm_num
    · dsimp; rw [hw1]; norm_num
    · dsimp; rw [hw2]; norm_num
  have hnot_symm : ¬ (cglPrintedAffinity S).IsSymm := by
    intro hsymm
    have h01 := hsymm.apply 0 1
    rw [cglPrintedAffinity_apply, cglPrintedAffinity_apply, hw0, hw1] at h01
    have hS01 : S 0 1 = 1 := by simp [S]
    have hS10 : S 1 0 = 1 := by simp [S]
    rw [hS01, hS10, Real.sqrt_one, inv_one, one_mul, mul_one, mul_one] at h01
    have hmul := congrArg (fun x ↦ x * Real.sqrt 2) h01
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [inv_mul_cancel₀ hne0, one_mul, hsq] at hmul
    norm_num at hmul
  have hcgmvc_nn : 0 ≤ cgmvcObjective (fun _ ↦ normalizedAffinity S) 0 1 1 F 0 := by
    simpa [cgmvcObjective_apply] using
      cgmvcPenalty_nonneg (rho := 1) (gamma := 1) zero_le_one zero_lt_one F 0
  have hcgmvc_tr1 :
      -1 * (∑ v : Fin 2, ((F v)ᵀ * normalizedAffinity S * F v).trace) ≤
        cgmvcObjective (fun _ ↦ normalizedAffinity S) 1 1 1 F 0 :=
    neg_trace_le_cgmvcObjective (fun _ ↦ normalizedAffinity S) zero_le_one zero_lt_one F 0
  have hcgl_nn : 0 ≤ cglObjective (fun _ ↦ normalizedAffinity S) (fun _ ↦ 1) 0 F 0 := by
    simpa [cglObjective_apply] using
      cglPenalty_nonneg (n := 3) (V := 2) (w := fun _ ↦ 1) (fun _ ↦ zero_le_one) F 0
  exact ⟨samples, F, S, hX0, hF_feas, hF_ne, hnorm0, hnorm2,
    fun v ↦ isSymm_lateralSlice_embeddingTensor F v, hS_nn, hS_symm, hS_pos,
    isSymm_normalizedAffinity hS_symm, hnot_symm, hcgmvc_nn, hcgmvc_tr1, hcgl_nn⟩

end ObjectivesAndFeasibility

end Papers.arxiv_2312_11157

end
