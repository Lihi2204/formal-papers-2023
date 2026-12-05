module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Idema, C. Vuik, "A comparison of Krylov
   methods for Shifted Skew-Symmetric Systems", arXiv:2304.04092,
   https://arxiv.org/abs/2304.04092. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.RestartedGMRES
public import Papers.arxiv_2304_04092.SSS

/-!
# Full GCR and Truncated GCR / Orthomin(1)

This module formalizes Full GCR and Truncated GCR / Orthomin(1) for general and shifted
skew-symmetric linear systems, establishing biorthogonality, step-2 breakdown for skew-symmetric
matrices, Orthomin(1) = Full GCR collapse for shifted skew-symmetric matrices, and exact
equivalence with GMRES under nonzero shifts.

## Main declarations

- `GcrIterate`, `fullGcrSeq`, `truncGcrSeq`, `fullGcrSTilde`, `fullGcrVTilde`, `truncGcrVTilde`:
  Full GCR and Truncated GCR / Orthomin(1) iterate records and pre-normalization vectors.
- `fullGcrSeq_inner_v`, `fullGcrSeq_inner_r_v`, `fullGcrSeq_beta_mul_gamma`:
  orthonormality and residual-orthogonality invariants.
- `fullGcrSeq_vTilde_succ_eq_zero_of_gamma_eq_zero`,
  `fullGcrSeq_beta_succ_eq_zero_of_gamma_eq_zero`, `fullGcrSeq_skewSymm_breakdown`,
  `truncGcrSeq_skewSymm_breakdown`: breakdown characterization and step-2 skew-symmetric breakdown.
- `fullGcrSeq_isMinimalResidual`, `fullGcrSeq_x_eq_gmresIterate`,
  `isGMRESSeq_fullGcrSeq_of_ne_zero`, `fullGcrSeq_x_eq_gmresIterate_of_ne_zero`,
  `truncGcrSeq_x_eq_gmresIterate_of_ne_zero`: minimal-residual optimality and GMRES coincidence.
- `fullGcrSeq_inner_v_toEuclideanLin_r_eq_zero`, `truncGcrSeq_eq_fullGcrSeq_of_ne_zero`:
  Orthomin(1) collapse for shifted skew-symmetric systems.
- `witness_skew_gcr_breakdown_vs_gmres`, `witness_sss_gcr`: concrete `Fin 2` non-vacuity and
  separation witnesses.

## Source correspondence

Corresponds to `mrs3paper.tex` (`arXiv:2304.04092`):
- Section 2.2, Algorithm `\label{algo:truncgcr}`,
  `\eqref{eq:gcr_full_orthogonalization}`--`\eqref{eq:gcr_rv_orthogonal}`,
  Lemma `\label{eq:gcr_breakdown}`, Theorem `\label{th:gcr_breakdown_skewsymm}`,
  Theorem `\label{th:gcr_is_orthomin}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix
open scoped InnerProductSpace MatrixOrder

namespace Papers.arxiv_2304_04092

section Helpers

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma inv_toEuclideanLin_apply {A : Matrix I I ℝ} (hA : IsUnit A)
    (v : EuclideanSpace ℝ I) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v ∧ A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  exact ⟨by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      nonsing_inv_mul A hdet, toLpLin_one, LinearMap.id_apply],
    by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      mul_nonsing_inv A hdet, toLpLin_one, LinearMap.id_apply]⟩

private lemma inner_toEuclideanLin_skewSymm {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    (u v : EuclideanSpace ℝ I) :
    ⟪u, S.toEuclideanLin v⟫_ℝ = -⟪S.toEuclideanLin u, v⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial, hS.transpose_eq, map_neg, LinearMap.neg_apply,
    inner_neg_left]

private lemma inner_toEuclideanLin_transpose {A : Matrix I I ℝ} (u v : EuclideanSpace ℝ I) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = ⟪Aᵀ.toEuclideanLin u, v⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma map_krylovSubspace_le_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : Module.End ℝ E) (v : E) (k : ℕ) :
    (f.krylovSubspace v k).map f ≤ f.krylovSubspace v (k + 1) := by
  rw [Module.End.krylovSubspace_def, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
  change f ((f ^ j) v) ∈ f.krylovSubspace v (k + 1)
  rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← pow_succ']
  exact f.pow_apply_mem_krylovSubspace v (Nat.succ_lt_succ hj)

private lemma krylovSubspace_succ_eq_sup_map {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : Module.End ℝ E) (v : E) (k : ℕ) :
    f.krylovSubspace v (k + 1) = (ℝ ∙ v) ⊔ (f.krylovSubspace v k).map f := by
  refine le_antisymm ?_ (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (f.mem_krylovSubspace_self (Nat.succ_pos k))) (map_krylovSubspace_le_succ f v k))
  rw [Module.End.krylovSubspace_def, Submodule.span_le]
  rintro _ ⟨_ | j, hj, rfl⟩
  · exact Submodule.mem_sup_left (by simp [Submodule.mem_span_singleton_self])
  · refine Submodule.mem_sup_right ⟨(f ^ j) v,
      f.pow_apply_mem_krylovSubspace v (Nat.lt_of_succ_lt_succ hj), ?_⟩
    change f ((f ^ j) v) = (f ^ (j + 1)) v
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]

end Helpers

/-! ### 1. Full GCR and Truncated GCR / Orthomin(1) -/

section GCR

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Iterate produced at step `j` of Full GCR or Truncated GCR / Orthomin(1). At `j = 0`, `x` is
the initial guess `x₀`, `r = b - A x₀`, `v = 0`, `s = 0`, `β = 0`, and `γ = 0`. -/
@[ext]
structure GcrIterate (I : Type*) where
  /-- Current approximate solution `x_j`. -/
  x : EuclideanSpace ℝ I
  /-- Current residual `r_j = b - A x_j`. -/
  r : EuclideanSpace ℝ I
  /-- Normalized search direction `s_j`. -/
  s : EuclideanSpace ℝ I
  /-- Normalized image direction `v_j = A s_j`. -/
  v : EuclideanSpace ℝ I
  /-- Normalization norm `β_j = ‖ṽ_j‖`. -/
  β : ℝ
  /-- Step length `γ_j = ⟪r_{j-1}, v_j⟫`. -/
  γ : ℝ

private def fullGcrNext (A : Matrix I I ℝ) (hist : ℕ → GcrIterate I) (j : ℕ) : GcrIterate I :=
  let rPrev := (hist j).r
  let Ar := A.toEuclideanLin rPrev
  let sTilde := rPrev - ∑ i ∈ Finset.Icc 1 j, ⟪(hist i).v, Ar⟫_ℝ • (hist i).s
  let vTilde := Ar - ∑ i ∈ Finset.Icc 1 j, ⟪(hist i).v, Ar⟫_ℝ • (hist i).v
  let β := ‖vTilde‖
  let s := if β = 0 then 0 else β⁻¹ • sTilde
  let v := if β = 0 then 0 else β⁻¹ • vTilde
  let γ := ⟪rPrev, v⟫_ℝ
  ⟨(hist j).x + γ • s, rPrev - γ • v, s, v, β, γ⟩

private def fullGcrPrefix (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    ℕ → ℕ → GcrIterate I
  | 0 => fun _ ↦ ⟨x₀, b - A.toEuclideanLin x₀, 0, 0, 0, 0⟩
  | n + 1 => fun k ↦
      if k ≤ n then fullGcrPrefix A b x₀ n k else fullGcrNext A (fullGcrPrefix A b x₀ n) n

/-- The `j`-th iterate of the Full GCR algorithm (`j = 0` gives the initial iterate). -/
def fullGcrSeq (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (j : ℕ) : GcrIterate I :=
  fullGcrPrefix A b x₀ j j

private lemma fullGcrPrefix_eq_of_le (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    ∀ n k : ℕ, k ≤ n → fullGcrPrefix A b x₀ n k = fullGcrSeq A b x₀ k
  | 0, k, hk => by
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    rfl
  | n + 1, k, hk => by
    rcases lt_or_eq_of_le hk with hlt | rfl
    · have hkn : k ≤ n := Nat.lt_succ_iff.mp hlt
      simp only [fullGcrPrefix, hkn, ↓reduceIte]
      exact fullGcrPrefix_eq_of_le A b x₀ n k hkn
    · rfl

/-- Initial Full GCR iterate at step `0`. -/
@[simp, grind =]
theorem fullGcrSeq_zero (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    fullGcrSeq A b x₀ 0 = ⟨x₀, b - A.toEuclideanLin x₀, 0, 0, 0, 0⟩ := by rfl

/-- Pre-normalization search direction `s̃_j` of Full GCR at step `j` (`j ≥ 1`). -/
def fullGcrSTilde (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (j : ℕ) :
    EuclideanSpace ℝ I :=
  if j = 0 then 0
  else
    let rPrev := (fullGcrSeq A b x₀ (j - 1)).r
    let Ar := A.toEuclideanLin rPrev
    rPrev - ∑ i ∈ Finset.Icc 1 (j - 1),
      ⟪(fullGcrSeq A b x₀ i).v, Ar⟫_ℝ • (fullGcrSeq A b x₀ i).s

/-- Pre-normalization residual update vector `ṽ_j = β_j v_j` of Full GCR at step `j` (`j ≥ 1`). -/
def fullGcrVTilde (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (j : ℕ) :
    EuclideanSpace ℝ I :=
  if j = 0 then 0
  else
    let Ar := A.toEuclideanLin (fullGcrSeq A b x₀ (j - 1)).r
    Ar - ∑ i ∈ Finset.Icc 1 (j - 1),
      ⟪(fullGcrSeq A b x₀ i).v, Ar⟫_ℝ • (fullGcrSeq A b x₀ i).v

@[simp]
theorem fullGcrSTilde_zero (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    fullGcrSTilde A b x₀ 0 = 0 := by simp [fullGcrSTilde]

@[simp]
theorem fullGcrVTilde_zero (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    fullGcrVTilde A b x₀ 0 = 0 := by simp [fullGcrVTilde]

theorem fullGcrSTilde_succ (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (j : ℕ) :
    fullGcrSTilde A b x₀ (j + 1) =
      (fullGcrSeq A b x₀ j).r - ∑ i ∈ Finset.Icc 1 j,
        ⟪(fullGcrSeq A b x₀ i).v, A.toEuclideanLin (fullGcrSeq A b x₀ j).r⟫_ℝ •
          (fullGcrSeq A b x₀ i).s := by
  simp [fullGcrSTilde]

theorem fullGcrVTilde_succ (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (j : ℕ) :
    fullGcrVTilde A b x₀ (j + 1) =
      A.toEuclideanLin (fullGcrSeq A b x₀ j).r - ∑ i ∈ Finset.Icc 1 j,
        ⟪(fullGcrSeq A b x₀ i).v, A.toEuclideanLin (fullGcrSeq A b x₀ j).r⟫_ℝ •
          (fullGcrSeq A b x₀ i).v := by
  simp [fullGcrVTilde]

/-- Recursive step equation for Full GCR at step `j + 1`. -/
theorem fullGcrSeq_succ (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (j : ℕ) :
    fullGcrSeq A b x₀ (j + 1) =
      let stPrev := fullGcrSeq A b x₀ j
      let sTilde := fullGcrSTilde A b x₀ (j + 1)
      let vTilde := fullGcrVTilde A b x₀ (j + 1)
      let β := ‖vTilde‖
      let s := if β = 0 then 0 else β⁻¹ • sTilde
      let v := if β = 0 then 0 else β⁻¹ • vTilde
      let γ := ⟪stPrev.r, v⟫_ℝ
      ⟨stPrev.x + γ • s, stPrev.r - γ • v, s, v, β, γ⟩ := by
  have hle : ¬ (j + 1 ≤ j) := Nat.not_succ_le_self j
  have hprev : fullGcrPrefix A b x₀ j j = fullGcrSeq A b x₀ j := rfl
  have hstep : fullGcrPrefix A b x₀ (j + 1) (j + 1) =
      fullGcrNext A (fullGcrPrefix A b x₀ j) j := by
    simp only [fullGcrPrefix, hle, ↓reduceIte]
  have hnext : fullGcrNext A (fullGcrPrefix A b x₀ j) j =
      fullGcrNext A (fullGcrSeq A b x₀) j := by
    simp only [fullGcrNext, hprev]
    have hs : (∑ i ∈ Finset.Icc 1 j,
          ⟪(fullGcrPrefix A b x₀ j i).v,
            A.toEuclideanLin (fullGcrSeq A b x₀ j).r⟫_ℝ •
            (fullGcrPrefix A b x₀ j i).s) =
        ∑ i ∈ Finset.Icc 1 j,
          ⟪(fullGcrSeq A b x₀ i).v, A.toEuclideanLin (fullGcrSeq A b x₀ j).r⟫_ℝ •
            (fullGcrSeq A b x₀ i).s :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [fullGcrPrefix_eq_of_le A b x₀ j i (Finset.mem_Icc.mp hi).2]
    have hv : (∑ i ∈ Finset.Icc 1 j,
          ⟪(fullGcrPrefix A b x₀ j i).v,
            A.toEuclideanLin (fullGcrSeq A b x₀ j).r⟫_ℝ •
            (fullGcrPrefix A b x₀ j i).v) =
        ∑ i ∈ Finset.Icc 1 j,
          ⟪(fullGcrSeq A b x₀ i).v, A.toEuclideanLin (fullGcrSeq A b x₀ j).r⟫_ℝ •
            (fullGcrSeq A b x₀ i).v :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [fullGcrPrefix_eq_of_le A b x₀ j i (Finset.mem_Icc.mp hi).2]
    rw [hs, hv]
  change fullGcrPrefix A b x₀ (j + 1) (j + 1) = _
  rw [hstep, hnext, fullGcrNext, fullGcrSTilde_succ, fullGcrVTilde_succ]

/-- Single step of Truncated GCR / Orthomin(1). -/
def truncGcrStep (A : Matrix I I ℝ) (st : GcrIterate I) : GcrIterate I :=
  let Ar := A.toEuclideanLin st.r
  let μ := ⟪st.v, Ar⟫_ℝ
  let sTilde := st.r - μ • st.s
  let vTilde := Ar - μ • st.v
  let β := ‖vTilde‖
  let s := if β = 0 then 0 else β⁻¹ • sTilde
  let v := if β = 0 then 0 else β⁻¹ • vTilde
  let γ := ⟪st.r, v⟫_ℝ
  ⟨st.x + γ • s, st.r - γ • v, s, v, β, γ⟩

/-- Definitional expansion of `truncGcrStep`. -/
theorem truncGcrStep_def (A : Matrix I I ℝ) (st : GcrIterate I) :
    truncGcrStep A st =
      let Ar := A.toEuclideanLin st.r
      let μ := ⟪st.v, Ar⟫_ℝ
      let sTilde := st.r - μ • st.s
      let vTilde := Ar - μ • st.v
      let β := ‖vTilde‖
      let s := if β = 0 then 0 else β⁻¹ • sTilde
      let v := if β = 0 then 0 else β⁻¹ • vTilde
      let γ := ⟪st.r, v⟫_ℝ
      ⟨st.x + γ • s, st.r - γ • v, s, v, β, γ⟩ := by rfl

/-- The `j`-th iterate of Truncated GCR / Orthomin(1) (`j = 0` gives the initial iterate). -/
def truncGcrSeq (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) : ℕ → GcrIterate I
  | 0 => ⟨x₀, b - A.toEuclideanLin x₀, 0, 0, 0, 0⟩
  | j + 1 => truncGcrStep A (truncGcrSeq A b x₀ j)

/-- Definitional expansion of `truncGcrSeq`. -/
theorem truncGcrSeq_def (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    truncGcrSeq A b x₀ = fun j ↦ match j with
      | 0 => ⟨x₀, b - A.toEuclideanLin x₀, 0, 0, 0, 0⟩
      | j + 1 => truncGcrStep A (truncGcrSeq A b x₀ j) := by
  funext j; cases j <;> rfl

/-- Initial Truncated GCR iterate at step `0`. -/
@[simp, grind =]
theorem truncGcrSeq_zero (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    truncGcrSeq A b x₀ 0 = ⟨x₀, b - A.toEuclideanLin x₀, 0, 0, 0, 0⟩ := by rfl

/-- Recursive step equation for `truncGcrSeq`. -/
@[simp, grind =]
theorem truncGcrSeq_succ (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (j : ℕ) :
    truncGcrSeq A b x₀ (j + 1) = truncGcrStep A (truncGcrSeq A b x₀ j) := by rfl

/-- Pre-normalization vector `β_j v_j` of Truncated GCR at step `j` (`j ≥ 1`). -/
def truncGcrVTilde (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (j : ℕ) :
    EuclideanSpace ℝ I :=
  if j = 0 then 0
  else
    let st := truncGcrSeq A b x₀ (j - 1)
    let Ar := A.toEuclideanLin st.r
    Ar - ⟪st.v, Ar⟫_ℝ • st.v

@[simp]
theorem truncGcrVTilde_zero (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    truncGcrVTilde A b x₀ 0 = 0 := by simp [truncGcrVTilde]

theorem truncGcrVTilde_succ (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (j : ℕ) :
    truncGcrVTilde A b x₀ (j + 1) =
      let st := truncGcrSeq A b x₀ j
      let Ar := A.toEuclideanLin st.r
      Ar - ⟪st.v, Ar⟫_ℝ • st.v := by simp [truncGcrVTilde]

private theorem fullGcrSeq_invariants (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    ∀ n : ℕ,
      (∀ k, 1 ≤ k → k ≤ n →
        (fullGcrSeq A b x₀ k).β • (fullGcrSeq A b x₀ k).v = fullGcrVTilde A b x₀ k ∧
        A.toEuclideanLin (fullGcrSeq A b x₀ k).s = (fullGcrSeq A b x₀ k).v ∧
        ((fullGcrSeq A b x₀ k).β ≠ 0 → ‖(fullGcrSeq A b x₀ k).v‖ = 1) ∧
        ((fullGcrSeq A b x₀ k).β = 0 → (fullGcrSeq A b x₀ k).v = 0)) ∧
      (fullGcrSeq A b x₀ n).r = b - A.toEuclideanLin (fullGcrSeq A b x₀ n).x ∧
      (∀ i j, 1 ≤ i → i < j → j ≤ n →
        ⟪(fullGcrSeq A b x₀ i).v, (fullGcrSeq A b x₀ j).v⟫_ℝ = 0)
  | 0 => by
    refine ⟨fun k hk1 hk0 ↦ by omega, ?_, fun i j hi hij hj0 ↦ by omega⟩
    simp
  | n + 1 => by
    obtain ⟨ih1, ihr, ihvv⟩ := fullGcrSeq_invariants A b x₀ n
    set st := fullGcrSeq A b x₀ (n + 1)
    set sTilde := fullGcrSTilde A b x₀ (n + 1)
    set vTilde := fullGcrVTilde A b x₀ (n + 1)
    have hsucc := fullGcrSeq_succ A b x₀ n
    have hAvTilde : A.toEuclideanLin sTilde = vTilde := by
      simp only [sTilde, vTilde, fullGcrSTilde_succ, fullGcrVTilde_succ, map_sub, map_sum, map_smul]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(ih1 i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2).2.1]
    have hβv : st.β • st.v = vTilde := by
      simp only [st, hsucc]
      split_ifs with h0
      · rw [smul_zero]
        change 0 = fullGcrVTilde A b x₀ (n + 1)
        exact (norm_eq_zero.mp h0).symm
      · rw [smul_smul, mul_inv_cancel₀ h0, one_smul]
    have hAs : A.toEuclideanLin st.s = st.v := by
      simp only [st, hsucc]
      split_ifs with h0
      · simp
      · rw [map_smul, hAvTilde]
    have hvnorm : st.β ≠ 0 → ‖st.v‖ = 1 := by
      intro hne
      simp only [st, hsucc] at hne ⊢
      split_ifs with h0
      · exact (hne h0).elim
      · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
          inv_mul_cancel₀ hne]
    have hvzero : st.β = 0 → st.v = 0 := by
      intro h0
      simp only [st, hsucc] at h0 ⊢
      simp [h0]
    have hrx : st.r = b - A.toEuclideanLin st.x := by
      have hr_eq : st.r = (fullGcrSeq A b x₀ n).r - st.γ • st.v := by simp only [st, hsucc]
      have hx_eq : st.x = (fullGcrSeq A b x₀ n).x + st.γ • st.s := by simp only [st, hsucc]
      rw [hr_eq, hx_eq, map_add, map_smul, hAs, ihr]
      abel
    have horth_prev : ∀ i, 1 ≤ i → i ≤ n → ⟪(fullGcrSeq A b x₀ i).v, vTilde⟫_ℝ = 0 := by
      intro i hi1 hin
      by_cases hiv0 : (fullGcrSeq A b x₀ i).β = 0
      · rw [(ih1 i hi1 hin).2.2.2 hiv0, inner_zero_left]
      · have hiv_norm : ‖(fullGcrSeq A b x₀ i).v‖ = 1 := (ih1 i hi1 hin).2.2.1 hiv0
        simp only [vTilde, fullGcrVTilde_succ, inner_sub_right, inner_sum, inner_smul_right]
        rw [Finset.sum_eq_single i]
        · rw [real_inner_self_eq_norm_sq, hiv_norm, one_pow, mul_one, sub_self]
        · intro m hm hmi
          have hm1 := (Finset.mem_Icc.mp hm).1
          have hmn := (Finset.mem_Icc.mp hm).2
          rcases lt_or_gt_of_ne hmi with hlt | hgt
          · have hv0 := ihvv m i hm1 hlt hin
            rw [real_inner_comm] at hv0
            rw [hv0, mul_zero]
          · rw [ihvv i m hi1 hgt hmn, mul_zero]
        · intro hi_mem
          exact (hi_mem (Finset.mem_Icc.mpr ⟨hi1, hin⟩)).elim
    have horth_new : ∀ i, 1 ≤ i → i ≤ n → ⟪(fullGcrSeq A b x₀ i).v, st.v⟫_ℝ = 0 := by
      intro i hi1 hin
      simp only [st, hsucc]
      split_ifs with h0
      · simp
      · rw [inner_smul_right, horth_prev i hi1 hin, mul_zero]
    refine ⟨fun k hk1 hk ↦ ?_, hrx, fun i j hi1 hij hj ↦ ?_⟩
    · rcases eq_or_lt_of_le hk with rfl | hlt
      · exact ⟨hβv, hAs, hvnorm, hvzero⟩
      · exact ih1 k hk1 (Nat.lt_succ_iff.mp hlt)
    · rcases eq_or_lt_of_le hj with rfl | hlt
      · exact horth_new i hi1 (Nat.lt_succ_iff.mp hij)
      · exact ihvv i j hi1 hij (Nat.lt_succ_iff.mp hlt)

/-- Pre-normalization identity `β_j • v_j = fullGcrVTilde A b x₀ j` for `1 ≤ j`. -/
theorem fullGcrSeq_beta_smul_v (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) {j : ℕ}
    (hj : 1 ≤ j) :
    (fullGcrSeq A b x₀ j).β • (fullGcrSeq A b x₀ j).v = fullGcrVTilde A b x₀ j :=
  (fullGcrSeq_invariants A b x₀ j).1 j hj le_rfl |>.1

/-- Search-direction invariant `A s_j = v_j` for `1 ≤ j`. -/
theorem fullGcrSeq_toEuclideanLin_s (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) {j : ℕ}
    (hj : 1 ≤ j) :
    A.toEuclideanLin (fullGcrSeq A b x₀ j).s = (fullGcrSeq A b x₀ j).v :=
  (fullGcrSeq_invariants A b x₀ j).1 j hj le_rfl |>.2.1

/-- Residual invariant `r_j = b - A x_j` in Full GCR for all `j`. -/
theorem fullGcrSeq_r_eq_sub (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (j : ℕ) :
    (fullGcrSeq A b x₀ j).r = b - A.toEuclideanLin (fullGcrSeq A b x₀ j).x :=
  (fullGcrSeq_invariants A b x₀ j).2.1

/-- Normalization of `v_j` when `β_j ≠ 0`. -/
theorem fullGcrSeq_norm_v_eq_one (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) {j : ℕ}
    (hj : 1 ≤ j) (hβ : (fullGcrSeq A b x₀ j).β ≠ 0) :
    ‖(fullGcrSeq A b x₀ j).v‖ = 1 :=
  ((fullGcrSeq_invariants A b x₀ j).1 j hj le_rfl).2.2.1 hβ

/-- Vanishing of `v_j` when `β_j = 0`. -/
theorem fullGcrSeq_v_eq_zero_of_beta_eq_zero (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I)
    {j : ℕ} (hj : 1 ≤ j) (hβ : (fullGcrSeq A b x₀ j).β = 0) :
    (fullGcrSeq A b x₀ j).v = 0 :=
  ((fullGcrSeq_invariants A b x₀ j).1 j hj le_rfl).2.2.2 hβ

/-- Direction orthogonality in Full GCR:
`⟪v_i, v_j⟫_ℝ = 0` for all `1 ≤ i < j`. -/
theorem fullGcrSeq_inner_v (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j) :
    ⟪(fullGcrSeq A b x₀ i).v, (fullGcrSeq A b x₀ j).v⟫_ℝ = 0 :=
  (fullGcrSeq_invariants A b x₀ j).2.2 i j hi hij le_rfl

/-- Residual-direction orthogonality in Full GCR:
`⟪r_j, v_i⟫_ℝ = 0` for all `1 ≤ i ≤ j`. -/
theorem fullGcrSeq_inner_r_v (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) :
    ⟪(fullGcrSeq A b x₀ j).r, (fullGcrSeq A b x₀ i).v⟫_ℝ = 0 := by
  induction j with
  | zero => omega
  | succ n ih =>
    have hsucc := fullGcrSeq_succ A b x₀ n
    have hr_step : (fullGcrSeq A b x₀ (n + 1)).r =
        (fullGcrSeq A b x₀ n).r -
          (fullGcrSeq A b x₀ (n + 1)).γ • (fullGcrSeq A b x₀ (n + 1)).v := by
      simp only [hsucc]
    have hγ_def : (fullGcrSeq A b x₀ (n + 1)).γ =
        ⟪(fullGcrSeq A b x₀ n).r, (fullGcrSeq A b x₀ (n + 1)).v⟫_ℝ := by
      simp only [hsucc]
    rw [hr_step, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · by_cases hβ0 : (fullGcrSeq A b x₀ (n + 1)).β = 0
      · rw [fullGcrSeq_v_eq_zero_of_beta_eq_zero A b x₀ hi hβ0]
        simp [hγ_def]
      · rw [← hγ_def, real_inner_self_eq_norm_sq, fullGcrSeq_norm_v_eq_one A b x₀ hi hβ0, one_pow,
          mul_one, sub_self]
    · have hin : i ≤ n := Nat.lt_succ_iff.mp hlt
      have hv0 := fullGcrSeq_inner_v A b x₀ hi (Nat.lt_succ_of_le hin)
      rw [real_inner_comm] at hv0
      rw [ih hin, hv0, mul_zero, sub_zero]

/-- Product identity `β_j * γ_j = ⟪r_{j-1}, A r_{j-1}⟫_ℝ` for `1 ≤ j`. -/
theorem fullGcrSeq_beta_mul_gamma (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) {j : ℕ}
    (hj : 1 ≤ j) :
    (fullGcrSeq A b x₀ j).β * (fullGcrSeq A b x₀ j).γ =
      ⟪(fullGcrSeq A b x₀ (j - 1)).r,
        A.toEuclideanLin (fullGcrSeq A b x₀ (j - 1)).r⟫_ℝ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hj)
  have hsucc := fullGcrSeq_succ A b x₀ m
  have hγ : (fullGcrSeq A b x₀ (m + 1)).γ =
      ⟪(fullGcrSeq A b x₀ m).r, (fullGcrSeq A b x₀ (m + 1)).v⟫_ℝ := by
    simp only [hsucc]
  calc
    (fullGcrSeq A b x₀ (m + 1)).β * (fullGcrSeq A b x₀ (m + 1)).γ
        = ⟪(fullGcrSeq A b x₀ m).r,
            (fullGcrSeq A b x₀ (m + 1)).β • (fullGcrSeq A b x₀ (m + 1)).v⟫_ℝ := by
          rw [hγ, inner_smul_right]
    _ = ⟪(fullGcrSeq A b x₀ m).r, fullGcrVTilde A b x₀ (m + 1)⟫_ℝ := by
          rw [fullGcrSeq_beta_smul_v A b x₀ (Nat.succ_pos m)]
    _ = ⟪(fullGcrSeq A b x₀ m).r,
          A.toEuclideanLin (fullGcrSeq A b x₀ m).r⟫_ℝ := by
          rw [fullGcrVTilde_succ, inner_sub_right, inner_sum]
          have hsum0 : (∑ i ∈ Finset.Icc 1 m,
              ⟪(fullGcrSeq A b x₀ m).r,
                ⟪(fullGcrSeq A b x₀ i).v,
                  A.toEuclideanLin (fullGcrSeq A b x₀ m).r⟫_ℝ •
                    (fullGcrSeq A b x₀ i).v⟫_ℝ) = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            rw [inner_smul_right,
              fullGcrSeq_inner_r_v A b x₀ (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2,
              mul_zero]
          rw [hsum0, sub_zero]

/-- Breakdown lemma: if `1 ≤ j` and `γ_j = 0` in Full GCR, then the pre-normalization vector
`β_{j+1} v_{j+1}` vanishes (`fullGcrVTilde A b x₀ (j + 1) = 0`) and `β_{j+1} = 0`. -/
theorem fullGcrSeq_vTilde_succ_eq_zero_of_gamma_eq_zero (A : Matrix I I ℝ)
    (b x₀ : EuclideanSpace ℝ I) {j : ℕ} (hj : 1 ≤ j) (hγ : (fullGcrSeq A b x₀ j).γ = 0) :
    fullGcrVTilde A b x₀ (j + 1) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hj)
  have hsucc := fullGcrSeq_succ A b x₀ m
  have hr_eq : (fullGcrSeq A b x₀ (m + 1)).r = (fullGcrSeq A b x₀ m).r := by
    have hr' : (fullGcrSeq A b x₀ (m + 1)).r =
        (fullGcrSeq A b x₀ m).r -
          (fullGcrSeq A b x₀ (m + 1)).γ • (fullGcrSeq A b x₀ (m + 1)).v := by
      simp only [hsucc]
    rw [hr', hγ, zero_smul, sub_zero]
  rw [fullGcrVTilde_succ, hr_eq, Finset.sum_Icc_succ_top hj, ← sub_sub, ← fullGcrVTilde_succ,
    ← fullGcrSeq_beta_smul_v A b x₀ hj]
  have har : A.toEuclideanLin (fullGcrSeq A b x₀ m).r =
      fullGcrVTilde A b x₀ (m + 1) +
        ∑ i ∈ Finset.Icc 1 m,
          ⟪(fullGcrSeq A b x₀ i).v, A.toEuclideanLin (fullGcrSeq A b x₀ m).r⟫_ℝ •
            (fullGcrSeq A b x₀ i).v := by
    rw [fullGcrVTilde_succ, sub_add_cancel]
  have hproj : ⟪(fullGcrSeq A b x₀ (m + 1)).v, A.toEuclideanLin (fullGcrSeq A b x₀ m).r⟫_ℝ =
      (fullGcrSeq A b x₀ (m + 1)).β := by
    rw [har, inner_add_right, inner_sum, ← fullGcrSeq_beta_smul_v A b x₀ hj, inner_smul_right]
    have hsum0 : (∑ i ∈ Finset.Icc 1 m,
        ⟪(fullGcrSeq A b x₀ (m + 1)).v,
          ⟪(fullGcrSeq A b x₀ i).v, A.toEuclideanLin (fullGcrSeq A b x₀ m).r⟫_ℝ •
            (fullGcrSeq A b x₀ i).v⟫_ℝ) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hv0 := fullGcrSeq_inner_v A b x₀ (Finset.mem_Icc.mp hi).1
        (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
      rw [real_inner_comm] at hv0
      rw [inner_smul_right, hv0, mul_zero]
    rw [hsum0, add_zero]
    by_cases hβ0 : (fullGcrSeq A b x₀ (m + 1)).β = 0
    · rw [hβ0, zero_mul]
    · rw [real_inner_self_eq_norm_sq, fullGcrSeq_norm_v_eq_one A b x₀ hj hβ0, one_pow, mul_one]
  rw [hproj, sub_self]

/-- Breakdown scalar form: if `1 ≤ j` and `γ_j = 0`, then `β_{j+1} = 0`. -/
theorem fullGcrSeq_beta_succ_eq_zero_of_gamma_eq_zero (A : Matrix I I ℝ)
    (b x₀ : EuclideanSpace ℝ I) {j : ℕ} (hj : 1 ≤ j) (hγ : (fullGcrSeq A b x₀ j).γ = 0) :
    (fullGcrSeq A b x₀ (j + 1)).β = 0 := by
  have hsucc := fullGcrSeq_succ A b x₀ j
  have hβ : (fullGcrSeq A b x₀ (j + 1)).β = ‖fullGcrVTilde A b x₀ (j + 1)‖ := by
    simp only [hsucc]
  rw [hβ, fullGcrSeq_vTilde_succ_eq_zero_of_gamma_eq_zero A b x₀ hj hγ, norm_zero]

/-- Skew-symmetric step-2 breakdown for Full GCR: for any skew-symmetric `S`, `γ₁ = 0`,
`fullGcrVTilde S b x₀ 2 = 0`, and `β₂ = 0`. -/
theorem fullGcrSeq_skewSymm_breakdown {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    (b x₀ : EuclideanSpace ℝ I) :
    (fullGcrSeq S b x₀ 1).γ = 0 ∧
      fullGcrVTilde S b x₀ 2 = 0 ∧
      (fullGcrSeq S b x₀ 2).β = 0 := by
  have hγ : (fullGcrSeq S b x₀ 1).γ = 0 := by
    have hsucc := fullGcrSeq_succ S b x₀ 0
    have hγ1 : (fullGcrSeq S b x₀ 1).γ =
        ⟪(fullGcrSeq S b x₀ 0).r, (fullGcrSeq S b x₀ 1).v⟫_ℝ := by simp only [hsucc]
    have hv1 : (fullGcrSeq S b x₀ 1).v =
        if ‖fullGcrVTilde S b x₀ 1‖ = 0 then 0
        else ‖fullGcrVTilde S b x₀ 1‖⁻¹ • fullGcrVTilde S b x₀ 1 := by simp only [hsucc]
    have hvT1 : fullGcrVTilde S b x₀ 1 = S.toEuclideanLin (b - S.toEuclideanLin x₀) := by
      simp [fullGcrVTilde_succ]
    rw [hγ1, hv1]
    split_ifs
    · simp
    · rw [inner_smul_right, hvT1, fullGcrSeq_zero,
        hS.inner_toEuclideanLin_self_eq_zero, mul_zero]
  exact ⟨hγ, fullGcrSeq_vTilde_succ_eq_zero_of_gamma_eq_zero S b x₀ le_rfl hγ,
    fullGcrSeq_beta_succ_eq_zero_of_gamma_eq_zero S b x₀ le_rfl hγ⟩

/-- Step `1` and `2` of Truncated GCR agree unconditionally with Full GCR for any matrix `A`. -/
theorem truncGcrSeq_eq_fullGcrSeq_le_two (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    ∀ k ≤ 2, truncGcrSeq A b x₀ k = fullGcrSeq A b x₀ k
  | 0, _ => rfl
  | 1, _ => by
    rw [truncGcrSeq_succ, truncGcrSeq_zero, truncGcrStep]
    conv_rhs => rw [fullGcrSeq_succ, fullGcrSeq_zero, fullGcrSTilde_succ, fullGcrVTilde_succ]
    simp
  | 2, _ => by
    have h1 : truncGcrSeq A b x₀ 1 = fullGcrSeq A b x₀ 1 :=
      truncGcrSeq_eq_fullGcrSeq_le_two A b x₀ 1 (by omega)
    rw [truncGcrSeq_succ, h1, truncGcrStep]
    conv_rhs => rw [fullGcrSeq_succ, fullGcrSTilde_succ, fullGcrVTilde_succ]
    simp

/-- Skew-symmetric step-2 breakdown for Truncated GCR: for any skew-symmetric `S`, `γ₁ = 0`,
`truncGcrVTilde S b x₀ 2 = 0`, and `β₂ = 0`. -/
theorem truncGcrSeq_skewSymm_breakdown {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    (b x₀ : EuclideanSpace ℝ I) :
    (truncGcrSeq S b x₀ 1).γ = 0 ∧
      truncGcrVTilde S b x₀ 2 = 0 ∧
      (truncGcrSeq S b x₀ 2).β = 0 := by
  have h1 := truncGcrSeq_eq_fullGcrSeq_le_two S b x₀ 1 (by omega)
  have h2 := truncGcrSeq_eq_fullGcrSeq_le_two S b x₀ 2 (by omega)
  have hbr := fullGcrSeq_skewSymm_breakdown hS b x₀
  have hvT : truncGcrVTilde S b x₀ 2 = fullGcrVTilde S b x₀ 2 := by
    rw [truncGcrVTilde_succ, fullGcrVTilde_succ, h1]
    simp
  exact ⟨h1 ▸ hbr.1, hvT ▸ hbr.2.1, h2 ▸ hbr.2.2⟩

private lemma fullGcrSeq_krylov_memberships (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    ∀ j : ℕ,
      (fullGcrSeq A b x₀ j).x - x₀ ∈
        Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) j ∧
      (fullGcrSeq A b x₀ j).r ∈
        Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) (j + 1) ∧
      (1 ≤ j →
        (fullGcrSeq A b x₀ j).s ∈
          Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) j ∧
        (fullGcrSeq A b x₀ j).v ∈
          (Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) j).map
            A.toEuclideanLin)
  | 0 => by
    refine ⟨by simp, ?_, fun h ↦ by omega⟩
    simp
  | n + 1 => by
    have ih := fun k (hk : k ≤ n) ↦ fullGcrSeq_krylov_memberships A b x₀ k
    set r₀ := b - A.toEuclideanLin x₀
    set K := Module.End.krylovSubspace A.toEuclideanLin r₀
    have hsTilde : fullGcrSTilde A b x₀ (n + 1) ∈ K (n + 1) := by
      rw [fullGcrSTilde_succ]
      refine Submodule.sub_mem (K (n + 1)) (ih n le_rfl).2.1 (Submodule.sum_mem _ fun i hi ↦ ?_)
      have hi1 := (Finset.mem_Icc.mp hi).1
      have hin := (Finset.mem_Icc.mp hi).2
      exact Submodule.smul_mem _ _
        (Module.End.krylovSubspace_mono _ _ (Nat.le_succ_of_le hin) ((ih i hin).2.2 hi1).1)
    have hsucc := fullGcrSeq_succ A b x₀ n
    have hs_mem : (fullGcrSeq A b x₀ (n + 1)).s ∈ K (n + 1) := by
      simp only [hsucc]
      split_ifs
      · exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ hsTilde
    have hx_mem : (fullGcrSeq A b x₀ (n + 1)).x - x₀ ∈ K (n + 1) := by
      have hx_eq : (fullGcrSeq A b x₀ (n + 1)).x - x₀ =
          ((fullGcrSeq A b x₀ n).x - x₀) +
            (fullGcrSeq A b x₀ (n + 1)).γ • (fullGcrSeq A b x₀ (n + 1)).s := by
        simp only [hsucc]
        abel
      rw [hx_eq]
      exact Submodule.add_mem _
        (Module.End.krylovSubspace_mono _ _ (Nat.le_succ n) (ih n le_rfl).1)
        (Submodule.smul_mem _ _ hs_mem)
    have hv_mem : (fullGcrSeq A b x₀ (n + 1)).v ∈ (K (n + 1)).map A.toEuclideanLin := by
      rw [← fullGcrSeq_toEuclideanLin_s A b x₀ (Nat.succ_pos n)]
      exact Submodule.mem_map_of_mem hs_mem
    have hr_mem : (fullGcrSeq A b x₀ (n + 1)).r ∈ K (n + 2) := by
      have hr_eq : (fullGcrSeq A b x₀ (n + 1)).r =
          (fullGcrSeq A b x₀ n).r -
            (fullGcrSeq A b x₀ (n + 1)).γ • (fullGcrSeq A b x₀ (n + 1)).v := by
        simp only [hsucc]
      rw [hr_eq]
      exact Submodule.sub_mem _
        (Module.End.krylovSubspace_mono _ _ (Nat.le_succ (n + 1)) (ih n le_rfl).2.1)
        (Submodule.smul_mem _ _ (map_krylovSubspace_le_succ _ _ _ hv_mem))
    exact ⟨hx_mem, hr_mem, fun _ ↦ ⟨hs_mem, hv_mem⟩⟩

theorem fullGcrSeq_x_sub_mem_krylovSubspace (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I)
    (j : ℕ) :
    (fullGcrSeq A b x₀ j).x - x₀ ∈
      Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) j :=
  (fullGcrSeq_krylov_memberships A b x₀ j).1

theorem fullGcrSeq_r_mem_krylovSubspace (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (j : ℕ) :
    (fullGcrSeq A b x₀ j).r ∈
      Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) (j + 1) :=
  (fullGcrSeq_krylov_memberships A b x₀ j).2.1

theorem fullGcrSeq_s_mem_krylovSubspace (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) {j : ℕ}
    (hj : 1 ≤ j) :
    (fullGcrSeq A b x₀ j).s ∈
      Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) j :=
  ((fullGcrSeq_krylov_memberships A b x₀ j).2.2 hj).1

private theorem map_krylovSubspace_le_span_v (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    ∀ j : ℕ,
      (∀ k, 1 ≤ k → k ≤ j → (fullGcrSeq A b x₀ k).β ≠ 0) →
      (1 ≤ j →
        Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) j ≤
          Submodule.span ℝ ((fun k ↦ (fullGcrSeq A b x₀ k).r) '' Set.Iio j)) ∧
      (Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) j).map
          A.toEuclideanLin ≤
        Submodule.span ℝ ((fun k ↦ (fullGcrSeq A b x₀ k).v) '' Set.Icc 1 j)
  | 0, _ => by simp
  | 1, hβ => by
    have hr1 : Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) 1 ≤
        Submodule.span ℝ ((fun k ↦ (fullGcrSeq A b x₀ k).r) '' Set.Iio 1) := by
      rw [Module.End.krylovSubspace_one, Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨0, Nat.zero_lt_one, by simp⟩
    have hv1 : (Module.End.krylovSubspace A.toEuclideanLin
          (b - A.toEuclideanLin x₀) 1).map A.toEuclideanLin ≤
        Submodule.span ℝ ((fun k ↦ (fullGcrSeq A b x₀ k).v) '' Set.Icc 1 1) := by
      rw [Module.End.krylovSubspace_one, Submodule.map_span, Set.image_singleton,
        Submodule.span_singleton_le_iff_mem]
      have hAr0 : A.toEuclideanLin (b - A.toEuclideanLin x₀) =
          (fullGcrSeq A b x₀ 1).β • (fullGcrSeq A b x₀ 1).v := by
        rw [fullGcrSeq_beta_smul_v A b x₀ le_rfl, fullGcrVTilde_succ]
        simp
      rw [hAr0]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, Set.mem_Icc.mpr ⟨le_rfl, le_rfl⟩,
        rfl⟩)
    exact ⟨fun _ ↦ hr1, hv1⟩
  | n + 2, hβ => by
    set r₀ := b - A.toEuclideanLin x₀
    set K := Module.End.krylovSubspace A.toEuclideanLin r₀
    have ih := map_krylovSubspace_le_span_v A b x₀ (n + 1)
      (fun k hk1 hk ↦ hβ k hk1 (hk.trans (Nat.le_succ _)))
    have hK_le : K (n + 2) ≤
        Submodule.span ℝ ((fun k ↦ (fullGcrSeq A b x₀ k).r) '' Set.Iio (n + 2)) := by
      change Module.End.krylovSubspace A.toEuclideanLin r₀ (n + 1 + 1) ≤ _
      rw [krylovSubspace_succ_eq_sup_map]
      refine sup_le ?_ ?_
      · rw [Submodule.span_singleton_le_iff_mem]
        exact Submodule.subset_span ⟨0, Nat.succ_pos _, by simp [r₀]⟩
      · refine ih.2.trans (Submodule.span_le.mpr ?_)
        rintro _ ⟨k, hk, rfl⟩
        have hk1 : 1 ≤ k := (Set.mem_Icc.mp hk).1
        have hkn1 : k ≤ n + 1 := (Set.mem_Icc.mp hk).2
        have hγk : (fullGcrSeq A b x₀ k).γ ≠ 0 := fun h0 ↦
          hβ (k + 1) (Nat.succ_pos k) (Nat.succ_le_succ hkn1)
            (fullGcrSeq_beta_succ_eq_zero_of_gamma_eq_zero A b x₀ hk1 h0)
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk1)
        have hsucc := fullGcrSeq_succ A b x₀ m
        have hr_step : (fullGcrSeq A b x₀ (m + 1)).r =
            (fullGcrSeq A b x₀ m).r -
              (fullGcrSeq A b x₀ (m + 1)).γ • (fullGcrSeq A b x₀ (m + 1)).v := by
          simp only [hsucc]
        have hv_eq : (fullGcrSeq A b x₀ (m + 1)).v =
            (fullGcrSeq A b x₀ (m + 1)).γ⁻¹ •
              ((fullGcrSeq A b x₀ m).r - (fullGcrSeq A b x₀ (m + 1)).r) := by
          rw [hr_step, sub_sub_cancel]
          simp [smul_smul, inv_mul_cancel₀ hγk]
        dsimp only
        rw [hv_eq]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _
          (Submodule.subset_span ⟨m, Set.mem_Iio.mpr (by omega), rfl⟩)
          (Submodule.subset_span ⟨m + 1, Set.mem_Iio.mpr (by omega), rfl⟩))
    have hmap_le : (K (n + 2)).map A.toEuclideanLin ≤
        Submodule.span ℝ ((fun k ↦ (fullGcrSeq A b x₀ k).v) '' Set.Icc 1 (n + 2)) := by
      refine (Submodule.map_mono hK_le).trans ?_
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      have hk_lt : k < n + 2 := hk
      have hAr : A.toEuclideanLin (fullGcrSeq A b x₀ k).r =
          (fullGcrSeq A b x₀ (k + 1)).β • (fullGcrSeq A b x₀ (k + 1)).v +
            ∑ i ∈ Finset.Icc 1 k,
              ⟪(fullGcrSeq A b x₀ i).v, A.toEuclideanLin (fullGcrSeq A b x₀ k).r⟫_ℝ •
                (fullGcrSeq A b x₀ i).v := by
        rw [fullGcrSeq_beta_smul_v A b x₀ (Nat.succ_pos k), fullGcrVTilde_succ, sub_add_cancel]
      rw [hAr]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨k + 1, Set.mem_Icc.mpr ⟨Nat.succ_pos k, hk_lt⟩, rfl⟩)) (Submodule.sum_mem _ fun i hi ↦ ?_)
      have hi1 := (Finset.mem_Icc.mp hi).1
      have hik := (Finset.mem_Icc.mp hi).2
      exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i, Set.mem_Icc.mpr ⟨hi1, by omega⟩, rfl⟩)
    exact ⟨fun _ ↦ hK_le, hmap_le⟩

/-- Under non-breakdown up to step `j`, `A(K_j) = span {v_1, ..., v_j}`. -/
theorem map_krylovSubspace_eq_span_fullGcrSeq_v (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I)
    (j : ℕ) (hβ : ∀ k, 1 ≤ k → k ≤ j → (fullGcrSeq A b x₀ k).β ≠ 0) :
    (Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) j).map
        A.toEuclideanLin =
      Submodule.span ℝ ((fun k ↦ (fullGcrSeq A b x₀ k).v) '' Set.Icc 1 j) := by
  refine le_antisymm (map_krylovSubspace_le_span_v A b x₀ j hβ).2 (Submodule.span_le.mpr ?_)
  rintro _ ⟨k, hk, rfl⟩
  exact Submodule.map_mono (Module.End.krylovSubspace_mono _ _ (Set.mem_Icc.mp hk).2)
    ((fullGcrSeq_krylov_memberships A b x₀ k).2.2 (Set.mem_Icc.mp hk).1).2

/-- Residual orthogonality to `A(K_j)` under non-breakdown up to step `j`:
`⟪r_j, A u⟫_ℝ = 0` for every `u ∈ K_j(A, r₀)`. -/
theorem fullGcrSeq_r_inner_toEuclideanLin_eq_zero (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I)
    (j : ℕ) (hβ : ∀ k, 1 ≤ k → k ≤ j → (fullGcrSeq A b x₀ k).β ≠ 0)
    {u : EuclideanSpace ℝ I}
    (hu : u ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) j) :
    ⟪(fullGcrSeq A b x₀ j).r, A.toEuclideanLin u⟫_ℝ = 0 := by
  have hmem : A.toEuclideanLin u ∈
      Submodule.span ℝ ((fun k ↦ (fullGcrSeq A b x₀ k).v) '' Set.Icc 1 j) := by
    rw [← map_krylovSubspace_eq_span_fullGcrSeq_v A b x₀ j hβ]
    exact Submodule.mem_map_of_mem hu
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ by
      rw [inner_add_right, hx, hy, add_zero])
    (fun c _ _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hmem
  rintro _ ⟨k, hk, rfl⟩
  exact fullGcrSeq_inner_r_v A b x₀ (Set.mem_Icc.mp hk).1 (Set.mem_Icc.mp hk).2

/-- **GCR minimal-residual optimality** over `x₀ + K_j(A, r₀)` under non-breakdown up to step `j`
(no invertibility hypothesis required). -/
theorem fullGcrSeq_isMinimalResidual (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (j : ℕ)
    (hβ : ∀ k, 1 ≤ k → k ≤ j → (fullGcrSeq A b x₀ k).β ≠ 0) :
    IsLeast
      {t : ℝ | ∃ y : EuclideanSpace ℝ I,
        y - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) j ∧
        t = ‖b - A.toEuclideanLin y‖}
      ‖b - A.toEuclideanLin (fullGcrSeq A b x₀ j).x‖ := by
  refine ⟨⟨(fullGcrSeq A b x₀ j).x, fullGcrSeq_x_sub_mem_krylovSubspace A b x₀ j, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  set u : EuclideanSpace ℝ I := (fullGcrSeq A b x₀ j).x - y
  have hu_mem : u ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) j := by
    have hdiff : u = ((fullGcrSeq A b x₀ j).x - x₀) - (y - x₀) := by simp [u]
    rw [hdiff]
    exact Submodule.sub_mem _ (fullGcrSeq_x_sub_mem_krylovSubspace A b x₀ j) hy
  have horth : ⟪b - A.toEuclideanLin (fullGcrSeq A b x₀ j).x, A.toEuclideanLin u⟫_ℝ = 0 := by
    rw [← fullGcrSeq_r_eq_sub A b x₀ j]
    exact fullGcrSeq_r_inner_toEuclideanLin_eq_zero A b x₀ j hβ hu_mem
  have hsplit : b - A.toEuclideanLin y =
      (b - A.toEuclideanLin (fullGcrSeq A b x₀ j).x) + A.toEuclideanLin u := by
    simp only [u, map_sub]; abel
  have hpyth : ‖b - A.toEuclideanLin y‖ ^ 2 =
      ‖b - A.toEuclideanLin (fullGcrSeq A b x₀ j).x‖ ^ 2 + ‖A.toEuclideanLin u‖ ^ 2 := by
    rw [hsplit, sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
  rw [← Real.sqrt_sq (norm_nonneg (b - A.toEuclideanLin (fullGcrSeq A b x₀ j).x)),
    ← Real.sqrt_sq (norm_nonneg (b - A.toEuclideanLin y))]
  exact Real.sqrt_le_sqrt (by rw [hpyth]; exact le_add_of_nonneg_right (sq_nonneg _))

/-- Under `IsUnit A` and non-breakdown up to step `j`, Full GCR agrees identically with
`Matrix.gmresIterate` (both iterate and residual norm). -/
theorem fullGcrSeq_x_eq_gmresIterate {A : Matrix I I ℝ} (hA : IsUnit A)
    (b x₀ : EuclideanSpace ℝ I) (j : ℕ)
    (hβ : ∀ k, 1 ≤ k → k ≤ j → (fullGcrSeq A b x₀ k).β ≠ 0) :
    (fullGcrSeq A b x₀ j).x = A.gmresIterate b x₀ j := by
  set xg := A.gmresIterate b x₀ j
  set u : EuclideanSpace ℝ I := (fullGcrSeq A b x₀ j).x - xg
  have hu_mem : u ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) j := by
    have hdiff : u = ((fullGcrSeq A b x₀ j).x - x₀) - (xg - x₀) := by simp [u]
    rw [hdiff]
    exact Submodule.sub_mem _ (fullGcrSeq_x_sub_mem_krylovSubspace A b x₀ j)
      (Matrix.gmresIterate_sub_mem_krylovSubspace hA b x₀ j)
  have horth : ⟪b - A.toEuclideanLin (fullGcrSeq A b x₀ j).x, A.toEuclideanLin u⟫_ℝ = 0 := by
    rw [← fullGcrSeq_r_eq_sub A b x₀ j]
    exact fullGcrSeq_r_inner_toEuclideanLin_eq_zero A b x₀ j hβ hu_mem
  have hsplit : b - A.toEuclideanLin xg =
      (b - A.toEuclideanLin (fullGcrSeq A b x₀ j).x) + A.toEuclideanLin u := by
    simp only [u, map_sub]; abel
  have hpyth : ‖b - A.toEuclideanLin xg‖ ^ 2 =
      ‖b - A.toEuclideanLin (fullGcrSeq A b x₀ j).x‖ ^ 2 + ‖A.toEuclideanLin u‖ ^ 2 := by
    rw [hsplit, sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
  have hle : ‖b - A.toEuclideanLin xg‖ ≤ ‖b - A.toEuclideanLin (fullGcrSeq A b x₀ j).x‖ :=
    (Matrix.isLeast_norm_sub_gmresIterate hA b x₀ j).2
      ⟨(fullGcrSeq A b x₀ j).x, fullGcrSeq_x_sub_mem_krylovSubspace A b x₀ j, rfl⟩
  have hsq_le : ‖b - A.toEuclideanLin xg‖ ^ 2 ≤
      ‖b - A.toEuclideanLin (fullGcrSeq A b x₀ j).x‖ ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])
  have hAu0 : A.toEuclideanLin u = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
  exact sub_eq_zero.mp (by
    calc
      u = A⁻¹.toEuclideanLin (A.toEuclideanLin u) := (inv_toEuclideanLin_apply hA u).1.symm
      _ = 0 := by rw [hAu0, map_zero])

/-- When Full GCR is applied to a shifted skew-symmetric matrix `A` (`IsShiftedSkewSymm A α`),
for any `1 ≤ i < j` with `γ_i ≠ 0`, `⟪v_i, A r_j⟫_ℝ = 0`. -/
theorem fullGcrSeq_inner_v_toEuclideanLin_r_eq_zero {A : Matrix I I ℝ} {α : ℝ}
    (hA : IsShiftedSkewSymm A α) (b x₀ : EuclideanSpace ℝ I) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hγ : (fullGcrSeq A b x₀ i).γ ≠ 0) :
    ⟪(fullGcrSeq A b x₀ i).v, A.toEuclideanLin (fullGcrSeq A b x₀ j).r⟫_ℝ = 0 := by
  rcases hA with ⟨S, hS, rfl⟩
  have hr_vi : ⟪(fullGcrSeq (α • 1 + S) b x₀ i).v,
      (fullGcrSeq (α • 1 + S) b x₀ j).r⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact fullGcrSeq_inner_r_v (α • 1 + S) b x₀ hi hij.le
  have hstep1 : ⟪(fullGcrSeq (α • 1 + S) b x₀ i).v,
        (α • 1 + S).toEuclideanLin (fullGcrSeq (α • 1 + S) b x₀ j).r⟫_ℝ =
      -⟪(α • 1 + S).toEuclideanLin (fullGcrSeq (α • 1 + S) b x₀ i).v,
        (fullGcrSeq (α • 1 + S) b x₀ j).r⟫_ℝ := by
    have h1 : (1 : Matrix I I ℝ).toEuclideanLin = LinearMap.id := by
      ext v k; simp [toEuclideanLin]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h1, LinearMap.id_apply,
      inner_add_right, inner_smul_right, inner_add_left, inner_smul_left, starRingEnd_apply,
      star_trivial, hr_vi, mul_zero, zero_add, inner_toEuclideanLin_skewSymm hS]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hi)
  have hsucc := fullGcrSeq_succ (α • 1 + S) b x₀ m
  have hr_diff : (fullGcrSeq (α • 1 + S) b x₀ i).r =
      (fullGcrSeq (α • 1 + S) b x₀ m).r -
        (fullGcrSeq (α • 1 + S) b x₀ i).γ • (fullGcrSeq (α • 1 + S) b x₀ i).v := by
    rw [hm]; simp only [hsucc]
  have hv_expr : (fullGcrSeq (α • 1 + S) b x₀ i).v =
      (fullGcrSeq (α • 1 + S) b x₀ i).γ⁻¹ •
        ((fullGcrSeq (α • 1 + S) b x₀ m).r - (fullGcrSeq (α • 1 + S) b x₀ i).r) := by
    rw [hr_diff, sub_sub_cancel]; simp [smul_smul, inv_mul_cancel₀ hγ]
  have hAr_orth : ∀ k : ℕ, k < j →
      ⟪(α • 1 + S).toEuclideanLin (fullGcrSeq (α • 1 + S) b x₀ k).r,
        (fullGcrSeq (α • 1 + S) b x₀ j).r⟫_ℝ = 0 := by
    intro k hkj
    have hAr : (α • 1 + S).toEuclideanLin (fullGcrSeq (α • 1 + S) b x₀ k).r =
        (fullGcrSeq (α • 1 + S) b x₀ (k + 1)).β • (fullGcrSeq (α • 1 + S) b x₀ (k + 1)).v +
          ∑ p ∈ Finset.Icc 1 k,
            ⟪(fullGcrSeq (α • 1 + S) b x₀ p).v,
              (α • 1 + S).toEuclideanLin (fullGcrSeq (α • 1 + S) b x₀ k).r⟫_ℝ •
                (fullGcrSeq (α • 1 + S) b x₀ p).v := by
      rw [fullGcrSeq_beta_smul_v (α • 1 + S) b x₀ (Nat.succ_pos k), fullGcrVTilde_succ,
        sub_add_cancel]
    have hk_orth := fullGcrSeq_inner_r_v (α • 1 + S) b x₀ (Nat.succ_pos k) hkj
    rw [real_inner_comm] at hk_orth
    rw [hAr, inner_add_left, sum_inner, inner_smul_left, starRingEnd_apply, star_trivial,
      hk_orth, mul_zero, zero_add]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_orth := fullGcrSeq_inner_r_v (α • 1 + S) b x₀ (Finset.mem_Icc.mp hp).1
      ((Finset.mem_Icc.mp hp).2.trans hkj.le)
    rw [real_inner_comm] at hp_orth
    rw [inner_smul_left, starRingEnd_apply, star_trivial, hp_orth, mul_zero]
  rw [hstep1, hv_expr, map_smul, map_sub, inner_smul_left, starRingEnd_apply, star_trivial,
    inner_sub_left, hAr_orth m (by omega), hAr_orth i hij, sub_self, mul_zero, neg_zero]

private lemma fullGcrSeq_r_eq_zero_preserve (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    ∀ {m k : ℕ}, m ≤ k → (fullGcrSeq A b x₀ m).r = 0 → (fullGcrSeq A b x₀ k).r = 0
  | m, k, hmk, hm0 => by
    induction k, hmk using Nat.le_induction with
    | base => exact hm0
    | succ k _ ih =>
      have hsucc := fullGcrSeq_succ A b x₀ k
      have hvT0 : fullGcrVTilde A b x₀ (k + 1) = 0 := by simp [fullGcrVTilde_succ, ih]
      have hβ0 : ‖fullGcrVTilde A b x₀ (k + 1)‖ = 0 := by rw [hvT0, norm_zero]
      simp [hsucc, ih, hβ0]

/-- If `IsShiftedSkewSymm A α` with `α ≠ 0`, then whenever `r_{j-1} ≠ 0` (`1 ≤ j`), both `β_j ≠ 0`
and `γ_j ≠ 0`. -/
theorem fullGcrSeq_beta_gamma_ne_zero_of_r_ne_zero {A : Matrix I I ℝ} {α : ℝ}
    (hA : IsShiftedSkewSymm A α) (hα : α ≠ 0) (b x₀ : EuclideanSpace ℝ I) {j : ℕ} (hj : 1 ≤ j)
    (hr : (fullGcrSeq A b x₀ (j - 1)).r ≠ 0) :
    (fullGcrSeq A b x₀ j).β ≠ 0 ∧ (fullGcrSeq A b x₀ j).γ ≠ 0 := by
  have hprod : (fullGcrSeq A b x₀ j).β * (fullGcrSeq A b x₀ j).γ =
      α * ‖(fullGcrSeq A b x₀ (j - 1)).r‖ ^ 2 := by
    rw [fullGcrSeq_beta_mul_gamma A b x₀ hj, hA.inner_toEuclideanLin_self_eq]
  have hne : (fullGcrSeq A b x₀ j).β * (fullGcrSeq A b x₀ j).γ ≠ 0 := by
    rw [hprod]
    exact mul_ne_zero hα (pow_ne_zero 2 (norm_ne_zero_iff.mpr hr))
  exact mul_ne_zero_iff.mp hne

private lemma truncGcrSeq_eq_fullGcrSeq_of_orth (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I)
    (n : ℕ) (ihn1 : truncGcrSeq A b x₀ (n + 1) = fullGcrSeq A b x₀ (n + 1))
    (horth : ∀ i, 1 ≤ i → i < n + 1 →
      ⟪(fullGcrSeq A b x₀ i).v, A.toEuclideanLin (fullGcrSeq A b x₀ (n + 1)).r⟫_ℝ = 0) :
    truncGcrSeq A b x₀ (n + 2) = fullGcrSeq A b x₀ (n + 2) := by
  rw [truncGcrSeq_succ, ihn1, truncGcrStep]
  conv_rhs => rw [fullGcrSeq_succ, fullGcrSTilde_succ, fullGcrVTilde_succ]
  have hs : (∑ i ∈ Finset.Icc 1 (n + 1),
        ⟪(fullGcrSeq A b x₀ i).v, A.toEuclideanLin (fullGcrSeq A b x₀ (n + 1)).r⟫_ℝ •
          (fullGcrSeq A b x₀ i).s) =
      ⟪(fullGcrSeq A b x₀ (n + 1)).v, A.toEuclideanLin (fullGcrSeq A b x₀ (n + 1)).r⟫_ℝ •
        (fullGcrSeq A b x₀ (n + 1)).s := by
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n)]
    have h0 : (∑ i ∈ Finset.Icc 1 n,
        ⟪(fullGcrSeq A b x₀ i).v, A.toEuclideanLin (fullGcrSeq A b x₀ (n + 1)).r⟫_ℝ •
          (fullGcrSeq A b x₀ i).s) = 0 := Finset.sum_eq_zero fun i hi ↦ by
      rw [horth i (Finset.mem_Icc.mp hi).1 (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2), zero_smul]
    rw [h0, zero_add]
  have hv : (∑ i ∈ Finset.Icc 1 (n + 1),
        ⟪(fullGcrSeq A b x₀ i).v, A.toEuclideanLin (fullGcrSeq A b x₀ (n + 1)).r⟫_ℝ •
          (fullGcrSeq A b x₀ i).v) =
      ⟪(fullGcrSeq A b x₀ (n + 1)).v, A.toEuclideanLin (fullGcrSeq A b x₀ (n + 1)).r⟫_ℝ •
        (fullGcrSeq A b x₀ (n + 1)).v := by
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n)]
    have h0 : (∑ i ∈ Finset.Icc 1 n,
        ⟪(fullGcrSeq A b x₀ i).v, A.toEuclideanLin (fullGcrSeq A b x₀ (n + 1)).r⟫_ℝ •
          (fullGcrSeq A b x₀ i).v) = 0 := Finset.sum_eq_zero fun i hi ↦ by
      rw [horth i (Finset.mem_Icc.mp hi).1 (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2), zero_smul]
    rw [h0, zero_add]
  rw [hs, hv]

/-- Orthomin(1) / Truncated GCR agrees with Full GCR up to step `j + 1` whenever Full GCR has
nonzero `γ_i` for `1 ≤ i < j`. -/
theorem truncGcrSeq_eq_fullGcrSeq_of_gamma_ne_zero {A : Matrix I I ℝ} {α : ℝ}
    (hA : IsShiftedSkewSymm A α) (b x₀ : EuclideanSpace ℝ I) {j : ℕ}
    (hγ : ∀ i, 1 ≤ i → i < j → (fullGcrSeq A b x₀ i).γ ≠ 0) :
    ∀ k ≤ j + 1, truncGcrSeq A b x₀ k = fullGcrSeq A b x₀ k
  | 0, _ => rfl
  | 1, _ => truncGcrSeq_eq_fullGcrSeq_le_two A b x₀ 1 (by omega)
  | n + 2, hn => truncGcrSeq_eq_fullGcrSeq_of_orth A b x₀ n
      (truncGcrSeq_eq_fullGcrSeq_of_gamma_ne_zero hA b x₀ hγ (n + 1) (by omega))
      fun i hi1 hin1 ↦ fullGcrSeq_inner_v_toEuclideanLin_r_eq_zero hA b x₀ hi1 hin1
        (hγ i hi1 (by omega))

/-- For any shifted skew-symmetric matrix `A` with nonzero shift `α ≠ 0`, Truncated GCR /
Orthomin(1) produces the exact same `(x, r, s, v, β, γ)` sequence as Full GCR for every step `k`. -/
theorem truncGcrSeq_eq_fullGcrSeq_of_ne_zero {A : Matrix I I ℝ} {α : ℝ}
    (hA : IsShiftedSkewSymm A α) (hα : α ≠ 0) (b x₀ : EuclideanSpace ℝ I) :
    ∀ k : ℕ, truncGcrSeq A b x₀ k = fullGcrSeq A b x₀ k
  | 0 => rfl
  | 1 => truncGcrSeq_eq_fullGcrSeq_le_two A b x₀ 1 (by omega)
  | n + 2 => truncGcrSeq_eq_fullGcrSeq_of_orth A b x₀ n
      (truncGcrSeq_eq_fullGcrSeq_of_ne_zero hA hα b x₀ (n + 1)) fun i hi1 hin1 ↦ by
        by_cases hri0 : (fullGcrSeq A b x₀ (i - 1)).r = 0
        · rw [fullGcrSeq_r_eq_zero_preserve A b x₀ (by omega : i - 1 ≤ n + 1) hri0, map_zero,
            inner_zero_right]
        · exact fullGcrSeq_inner_v_toEuclideanLin_r_eq_zero hA b x₀ hi1 hin1
            (fullGcrSeq_beta_gamma_ne_zero_of_r_ne_zero hA hα b x₀ hi1 hri0).2

/-- When `IsShiftedSkewSymm A α` with `α ≠ 0`, Full GCR satisfies `IsGMRESSeq` globally. -/
theorem isGMRESSeq_fullGcrSeq_of_ne_zero {A : Matrix I I ℝ} {α : ℝ}
    (hA : IsShiftedSkewSymm A α) (hα : α ≠ 0) (b x₀ : EuclideanSpace ℝ I) :
    A.IsGMRESSeq b x₀ (fun k ↦ (fullGcrSeq A b x₀ k).x) := by
  rw [Matrix.isGMRESSeq_iff]
  refine ⟨by simp, fun k ↦ ⟨fullGcrSeq_x_sub_mem_krylovSubspace A b x₀ k, fun y hy ↦ ?_⟩⟩
  by_cases hrk : (fullGcrSeq A b x₀ k).r = 0
  · rw [← fullGcrSeq_r_eq_sub A b x₀ k, hrk, norm_zero]; exact norm_nonneg _
  · have hβ : ∀ m, 1 ≤ m → m ≤ k → (fullGcrSeq A b x₀ m).β ≠ 0 := fun m hm1 hmk ↦
      (fullGcrSeq_beta_gamma_ne_zero_of_r_ne_zero hA hα b x₀ hm1
        (fun h0 ↦ hrk (fullGcrSeq_r_eq_zero_preserve A b x₀ (by omega) h0))).1
    exact (fullGcrSeq_isMinimalResidual A b x₀ k hβ).2 ⟨y, hy, rfl⟩

/-- When `IsShiftedSkewSymm A α` with `α ≠ 0`, Truncated GCR / Orthomin(1) satisfies `IsGMRESSeq`
globally. -/
theorem isGMRESSeq_truncGcrSeq_of_ne_zero {A : Matrix I I ℝ} {α : ℝ}
    (hA : IsShiftedSkewSymm A α) (hα : α ≠ 0) (b x₀ : EuclideanSpace ℝ I) :
    A.IsGMRESSeq b x₀ (fun k ↦ (truncGcrSeq A b x₀ k).x) := by
  simpa only [truncGcrSeq_eq_fullGcrSeq_of_ne_zero hA hα b x₀] using
    isGMRESSeq_fullGcrSeq_of_ne_zero hA hα b x₀

/-- When `IsShiftedSkewSymm A α` with `α ≠ 0`, Full GCR and Truncated GCR equal `gmresIterate`
at every step `k`. -/
theorem fullGcrSeq_x_eq_gmresIterate_of_ne_zero {A : Matrix I I ℝ} {α : ℝ}
    (hA : IsShiftedSkewSymm A α) (hα : α ≠ 0) (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    (fullGcrSeq A b x₀ k).x = A.gmresIterate b x₀ k := by
  have hunit := hA.isUnit_of_ne_zero hα
  by_cases hrk : (fullGcrSeq A b x₀ k).r = 0
  · have hres0 : b - A.toEuclideanLin (fullGcrSeq A b x₀ k).x = 0 := by
      rw [← fullGcrSeq_r_eq_sub A b x₀ k, hrk]
    have hgmres_norm : ‖b - A.toEuclideanLin (A.gmresIterate b x₀ k)‖ = 0 := by
      have hle := (Matrix.isLeast_norm_sub_gmresIterate hunit b x₀ k).2
        ⟨(fullGcrSeq A b x₀ k).x, fullGcrSeq_x_sub_mem_krylovSubspace A b x₀ k, rfl⟩
      rw [hres0, norm_zero] at hle; exact le_antisymm hle (norm_nonneg _)
    have hgmres0 : b - A.toEuclideanLin (A.gmresIterate b x₀ k) = 0 := norm_eq_zero.mp hgmres_norm
    have hAu : A.toEuclideanLin ((fullGcrSeq A b x₀ k).x - A.gmresIterate b x₀ k) = 0 := by
      rw [map_sub, show A.toEuclideanLin (fullGcrSeq A b x₀ k).x -
          A.toEuclideanLin (A.gmresIterate b x₀ k) =
          (b - A.toEuclideanLin (A.gmresIterate b x₀ k)) -
            (b - A.toEuclideanLin (fullGcrSeq A b x₀ k).x) by abel, hres0, hgmres0, sub_zero]
    exact sub_eq_zero.mp (by
      calc
        (fullGcrSeq A b x₀ k).x - A.gmresIterate b x₀ k
            = A⁻¹.toEuclideanLin
                (A.toEuclideanLin ((fullGcrSeq A b x₀ k).x - A.gmresIterate b x₀ k)) :=
              (inv_toEuclideanLin_apply hunit _).1.symm
        _ = 0 := by rw [hAu, map_zero])
  · have hβ : ∀ m, 1 ≤ m → m ≤ k → (fullGcrSeq A b x₀ m).β ≠ 0 := fun m hm1 hmk ↦
      (fullGcrSeq_beta_gamma_ne_zero_of_r_ne_zero hA hα b x₀ hm1
        (fun h0 ↦ hrk (fullGcrSeq_r_eq_zero_preserve A b x₀ (by omega) h0))).1
    exact fullGcrSeq_x_eq_gmresIterate hunit b x₀ k hβ

/-- When `IsShiftedSkewSymm A α` with `α ≠ 0`, Truncated GCR equals `gmresIterate` at every step
`k`. -/
theorem truncGcrSeq_x_eq_gmresIterate_of_ne_zero {A : Matrix I I ℝ} {α : ℝ}
    (hA : IsShiftedSkewSymm A α) (hα : α ≠ 0) (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    (truncGcrSeq A b x₀ k).x = A.gmresIterate b x₀ k := by
  rw [truncGcrSeq_eq_fullGcrSeq_of_ne_zero hA hα b x₀ k]
  exact fullGcrSeq_x_eq_gmresIterate_of_ne_zero hA hα b x₀ k

end GCR

/-! ### 2. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- First standard basis vector `![1, 0]` in `EuclideanSpace ℝ (Fin 2)`. -/
def finTwoE0 : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]

/-- Second standard basis vector `![0, 1]` in `EuclideanSpace ℝ (Fin 2)`. -/
def finTwoE1 : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]

/-- Negated second standard basis vector `![0, -1]` in `EuclideanSpace ℝ (Fin 2)`. -/
def finTwoNegE1 : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, -1]

/-- Benchmark `2 × 2` real skew-symmetric matrix `![![0, -1], ![1, 0]]`. -/
def finTwoJ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]

@[simp]
theorem finTwoE0_apply (i : Fin 2) : finTwoE0 i = ![1, 0] i := by simp [finTwoE0]

@[simp]
theorem finTwoE1_apply (i : Fin 2) : finTwoE1 i = ![0, 1] i := by simp [finTwoE1]

@[simp]
theorem finTwoNegE1_apply (i : Fin 2) : finTwoNegE1 i = ![0, -1] i := by simp [finTwoNegE1]

@[simp]
theorem finTwoJ_apply (i j : Fin 2) : finTwoJ i j = ![![0, -1], ![1, 0]] i j := by simp [finTwoJ]

/-- Skew-symmetry of `finTwoJ`. -/
theorem isSkewSymm_finTwoJ : IsSkewSymm finTwoJ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [finTwoJ]

/-- Action of `finTwoJ` on `finTwoE0`. -/
theorem finTwoJ_e0 :
    finTwoJ.toEuclideanLin finTwoE0 = finTwoE1 := by
  ext i; fin_cases i <;> simp [finTwoJ, finTwoE0, finTwoE1, toEuclideanLin, toLpLin_apply]

/-- Action of `finTwoJ` on `finTwoNegE1`. -/
theorem finTwoJ_neg_e1 :
    finTwoJ.toEuclideanLin finTwoNegE1 = finTwoE0 := by
  ext i; fin_cases i <;> simp [finTwoJ, finTwoNegE1, finTwoE0, toEuclideanLin, toLpLin_apply]

/-- Invertibility of `finTwoJ`. -/
theorem isUnit_finTwoJ : IsUnit finTwoJ := by
  rw [Matrix.isUnit_iff_isUnit_det]
  simp [finTwoJ, Matrix.det_fin_two]

/-- Concrete skew-symmetric GCR breakdown vs. GMRES witness: for `S = ![![0, -1], ![1, 0]]`,
`b = ![1, 0]`, `x₀ = 0`, Full GCR breaks down at step `1` (`γ₁ = 0`, `β₂ = 0`, `x₂ = 0`,
residual norm `1`), whereas `gmresIterate` recovers the exact solution `![0, -1]` at step `2`. -/
theorem witness_skew_gcr_breakdown_vs_gmres :
    (fullGcrSeq finTwoJ finTwoE0 0 1).γ = 0 ∧
      (fullGcrSeq finTwoJ finTwoE0 0 2).β = 0 ∧
      (fullGcrSeq finTwoJ finTwoE0 0 2).x = 0 ∧
      ‖finTwoE0 - finTwoJ.toEuclideanLin (fullGcrSeq finTwoJ finTwoE0 0 2).x‖ = 1 ∧
      finTwoJ.gmresIterate finTwoE0 0 2 = finTwoNegE1 ∧
      ‖finTwoE0 - finTwoJ.toEuclideanLin (finTwoJ.gmresIterate finTwoE0 0 2)‖ = 0 := by
  have hbk := fullGcrSeq_skewSymm_breakdown isSkewSymm_finTwoJ finTwoE0 0
  have h1 := hbk.1
  have h2 := hbk.2.2
  have hx1 : (fullGcrSeq finTwoJ finTwoE0 0 1).x = 0 := by
    change (fullGcrSeq finTwoJ finTwoE0 0 0).x +
      (fullGcrSeq finTwoJ finTwoE0 0 1).γ • (fullGcrSeq finTwoJ finTwoE0 0 1).s = 0
    rw [h1, zero_smul, add_zero]; rfl
  have hx2 : (fullGcrSeq finTwoJ finTwoE0 0 2).x = 0 := by
    have hγ2 : (fullGcrSeq finTwoJ finTwoE0 0 2).γ = 0 := by
      change ⟪(fullGcrSeq finTwoJ finTwoE0 0 1).r,
        if ‖fullGcrVTilde finTwoJ finTwoE0 0 2‖ = 0 then 0 else _⟫_ℝ = 0
      split_ifs with hb
      · exact inner_zero_right _
      · exact (hb (by simp [hbk.2.1])).elim
    change (fullGcrSeq finTwoJ finTwoE0 0 1).x +
      (fullGcrSeq finTwoJ finTwoE0 0 2).γ • (fullGcrSeq finTwoJ finTwoE0 0 2).s = 0
    rw [hx1, hγ2, zero_smul, add_zero]
  have hnorm_gcr : ‖finTwoE0 - finTwoJ.toEuclideanLin (fullGcrSeq finTwoJ finTwoE0 0 2).x‖ = 1 := by
    rw [hx2, map_zero, sub_zero]
    have hsq : ‖finTwoE0‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp [finTwoE0]
    nlinarith [norm_nonneg finTwoE0]
  have hmem : finTwoNegE1 - 0 ∈ Module.End.krylovSubspace finTwoJ.toEuclideanLin
      (finTwoE0 - finTwoJ.toEuclideanLin 0) 2 := by
    rw [map_zero, sub_zero, sub_zero]
    have hneg : finTwoNegE1 = -(finTwoJ.toEuclideanLin finTwoE0) := by
      rw [finTwoJ_e0]; ext i; fin_cases i <;> simp [finTwoNegE1, finTwoE1]
    rw [hneg]
    exact Submodule.neg_mem _ (Module.End.pow_apply_mem_krylovSubspace (k := 2) (j := 1)
      finTwoJ.toEuclideanLin finTwoE0 (by omega))
  have hres0 : finTwoE0 - finTwoJ.toEuclideanLin finTwoNegE1 = 0 := by
    rw [finTwoJ_neg_e1, sub_self]
  have hgmres_norm :
      ‖finTwoE0 - finTwoJ.toEuclideanLin (finTwoJ.gmresIterate finTwoE0 0 2)‖ = 0 := by
    have hle := (Matrix.isLeast_norm_sub_gmresIterate isUnit_finTwoJ finTwoE0 0 2).2
      ⟨finTwoNegE1, hmem, rfl⟩
    rw [hres0, norm_zero] at hle
    exact le_antisymm hle (norm_nonneg _)
  have hgmres_eq : finTwoJ.gmresIterate finTwoE0 0 2 = finTwoNegE1 := by
    have hAx : finTwoJ.toEuclideanLin (finTwoJ.gmresIterate finTwoE0 0 2) = finTwoE0 :=
      (sub_eq_zero.mp (norm_eq_zero.mp hgmres_norm)).symm
    have hAy : finTwoJ.toEuclideanLin finTwoNegE1 = finTwoE0 := (sub_eq_zero.mp hres0).symm
    have hdiff0 : finTwoJ.toEuclideanLin (finTwoJ.gmresIterate finTwoE0 0 2 - finTwoNegE1) = 0 := by
      rw [map_sub, hAx, hAy, sub_self]
    exact sub_eq_zero.mp (by
      calc
        finTwoJ.gmresIterate finTwoE0 0 2 - finTwoNegE1
            = finTwoJ⁻¹.toEuclideanLin (finTwoJ.toEuclideanLin
                (finTwoJ.gmresIterate finTwoE0 0 2 - finTwoNegE1)) :=
              (inv_toEuclideanLin_apply isUnit_finTwoJ _).1.symm
        _ = 0 := by rw [hdiff0, map_zero])
  exact ⟨h1, h2, hx2, hnorm_gcr, hgmres_eq, hgmres_norm⟩

/-- Concrete SSS Orthomin(1) = Full GCR = GMRES witness on `finTwoShiftedWitness` (`α = 2 > 0`). -/
theorem witness_sss_gcr (b x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    truncGcrSeq finTwoShiftedWitness b x₀ k = fullGcrSeq finTwoShiftedWitness b x₀ k ∧
      (truncGcrSeq finTwoShiftedWitness b x₀ k).x = finTwoShiftedWitness.gmresIterate b x₀ k :=
  ⟨truncGcrSeq_eq_fullGcrSeq_of_ne_zero isShiftedSkewSymm_finTwoShiftedWitness (by norm_num) b x₀ k,
    truncGcrSeq_x_eq_gmresIterate_of_ne_zero
      isShiftedSkewSymm_finTwoShiftedWitness (by norm_num) b x₀ k⟩

end Witnesses

end Papers.arxiv_2304_04092
