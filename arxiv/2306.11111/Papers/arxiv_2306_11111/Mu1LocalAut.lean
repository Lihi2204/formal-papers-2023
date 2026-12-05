module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakhtiyor Yusupov, "Local automorphisms of
   $p$-filiform Leibniz algebras", arXiv:2306.11111, https://arxiv.org/abs/2306.11111. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11111.Mu1Aut
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Local Automorphisms of the Naturally Graded $(2k)$-Filiform Leibniz Algebra $\mu_1$

Characterization of local automorphisms of the $(m + 2k)$-dimensional naturally graded non-Lie
$(2k)$-filiform right Leibniz algebra $\mu_1$ ($p = 2k$, $m = n - 2k \ge 4$), invertibility
equivalence in block-triangular matrix form, necessity over arbitrary fields and sufficiency over
algebraically closed fields, counterexamples over arbitrary and real fields, an explicit proper
local automorphism, and the linear span and dimension of local automorphisms.

## Main declarations

- `Papers.arxiv_2306_11111.Mu1.IsLocAutMatrixForm`,
  `Papers.arxiv_2306_11111.Mu1.locDiagE`, `Papers.arxiv_2306_11111.Mu1.locBlock22₁`,
  `Papers.arxiv_2306_11111.Mu1.locBlock22₂`, `Papers.arxiv_2306_11111.Mu1.locBlock22₃`,
  `Papers.arxiv_2306_11111.Mu1.locAutSubmodule`: local-automorphism block matrix form and
  submodule of linear operators.
- `Papers.arxiv_2306_11111.Mu1.bijective_iff_diag_isUnit`: bijectivity of an operator in
  `locAutSubmodule K m k` in terms of diagonal entries and `(2, 2)` diagonal blocks.
- `Papers.arxiv_2306_11111.Mu1.isLocalAutomorphism_mp`,
  `Papers.arxiv_2306_11111.Mu1.isLocalAutomorphism_mpr_of_isAlgClosed`,
  `Papers.arxiv_2306_11111.Mu1.isLocalAutomorphism_iff_of_isAlgClosed`: matrix characterization
  of local automorphisms of `Mu1 K m k`.
- `Papers.arxiv_2306_11111.Mu1.thm4_1_zero_counterexample`,
  `Papers.arxiv_2306_11111.Mu1.thm4_1_real_counterexample`: counterexamples showing necessity of
  bijectivity and algebraic closure.
- `Papers.arxiv_2306_11111.Mu1.properExampleMap`,
  `Papers.arxiv_2306_11111.Mu1.properExampleMap_isProperLocalAut`: explicit proper local
  automorphism on `Mu1 K m k`.
- `Papers.arxiv_2306_11111.Mu1.span_isLocalAutomorphism_eq_locAutSubmodule`,
  `Papers.arxiv_2306_11111.Mu1.finrank_locAutSubmodule`,
  `Papers.arxiv_2306_11111.Mu1.two_mul_finrank_locAutSubmodule`,
  `Papers.arxiv_2306_11111.Mu1.finrank_span_isLocalAutomorphism`: linear span and dimension of
  local automorphisms of `Mu1 K m k`.

## Source correspondence

- `main.tex` (`arXiv:2306.11111`):
  - Theorem 4.1 (`\label{sec1.4.2}`, lines 432--454): `IsLocAutMatrixForm`,
    `locAutSubmodule`, `bijective_iff_diag_isUnit`, `isLocalAutomorphism_mp`,
    `isLocalAutomorphism_mpr_of_isAlgClosed`, `isLocalAutomorphism_iff_of_isAlgClosed`.
  - Example 4.4 (`\label{Locaut1}`, lines 653--682): `properExampleMap`,
    `properExampleMap_isProperLocalAut`.
  - Remark 4.5 (`\label{remsec 1.4.2}`, lines 686--694) for $\mu_1$:
    `span_isLocalAutomorphism_eq_locAutSubmodule`, `finrank_locAutSubmodule`,
    `two_mul_finrank_locAutSubmodule`, `finrank_span_isLocalAutomorphism`.

## Formalization Notes

- Literal Theorem 4.1 (`\label{sec1.4.2}`, `main.tex:432--454`) omits invertibility
  $\det \Delta \neq 0$, omits $r$-th root extraction / algebraic closure for $2 \le r \le m$ in
  the sufficiency direction, and prints an out-of-range $\gamma_{i+1,2} e_{i+1,2}$ in
  $\Delta_{2,1}$ and repeated $j$ summation indices in $\Delta_{2,2}$; demonstrated by
  `thm4_1_zero_counterexample` and `thm4_1_real_counterexample`.
-/

public section

universe u

namespace Papers.arxiv_2306_11111

namespace Mu1

open RightLeibnizAlgebra
open scoped Matrix

/-! ### Local-automorphism matrix form and submodule -/

section MatrixForm

variable {K : Type u} {m k : ℕ}

/-- Block-triangular matrix form of linear operators compatible with local automorphisms of
`Mu1 K m k`. -/
def IsLocAutMatrixForm [Zero K] [Fact (4 ≤ m)]
    (M : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) K) : Prop :=
  (∀ j i : Fin m, j.1 < i.1 → M (Sum.inl j) (Sum.inl i) = 0) ∧
    (∀ r : Fin (2 * k), ∀ i : Fin m, 2 ≤ i.1 → M (Sum.inr r) (Sum.inl i) = 0) ∧
    (∀ r : Fin (2 * k), r.1 < k →
      M (Sum.inr r) (Sum.inl ⟨1, by have : 4 ≤ m := Fact.out; omega⟩) = 0) ∧
    (∀ j : Fin m, ∀ s : Fin (2 * k), ¬ (j.1 = m - 1 ∧ s.1 < k) →
      M (Sum.inl j) (Sum.inr s) = 0) ∧
    (∀ r s : Fin (2 * k), r.1 < k → k ≤ s.1 → M (Sum.inr r) (Sum.inr s) = 0)

/-- Definitional unfolding of `IsLocAutMatrixForm`. -/
theorem isLocAutMatrixForm_def [Zero K] [Fact (4 ≤ m)] :
    (IsLocAutMatrixForm :
      Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) K → Prop) = fun M ↦
      (∀ j i : Fin m, j.1 < i.1 → M (Sum.inl j) (Sum.inl i) = 0) ∧
        (∀ r : Fin (2 * k), ∀ i : Fin m, 2 ≤ i.1 → M (Sum.inr r) (Sum.inl i) = 0) ∧
        (∀ r : Fin (2 * k), r.1 < k →
          M (Sum.inr r) (Sum.inl ⟨1, by have : 4 ≤ m := Fact.out; omega⟩) = 0) ∧
        (∀ j : Fin m, ∀ s : Fin (2 * k), ¬ (j.1 = m - 1 ∧ s.1 < k) →
          M (Sum.inl j) (Sum.inr s) = 0) ∧
        (∀ r s : Fin (2 * k), r.1 < k → k ≤ s.1 → M (Sum.inr r) (Sum.inr s) = 0) := by
  unfold IsLocAutMatrixForm; rfl

/-- Characterization of `IsLocAutMatrixForm`. -/
@[simp] theorem isLocAutMatrixForm_iff [Zero K] [Fact (4 ≤ m)]
    (M : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) K) :
    IsLocAutMatrixForm M ↔
      (∀ j i : Fin m, j.1 < i.1 → M (Sum.inl j) (Sum.inl i) = 0) ∧
        (∀ r : Fin (2 * k), ∀ i : Fin m, 2 ≤ i.1 → M (Sum.inr r) (Sum.inl i) = 0) ∧
        (∀ r : Fin (2 * k), r.1 < k →
          M (Sum.inr r) (Sum.inl ⟨1, by have : 4 ≤ m := Fact.out; omega⟩) = 0) ∧
        (∀ j : Fin m, ∀ s : Fin (2 * k), ¬ (j.1 = m - 1 ∧ s.1 < k) →
          M (Sum.inl j) (Sum.inr s) = 0) ∧
        (∀ r s : Fin (2 * k), r.1 < k → k ≤ s.1 → M (Sum.inr r) (Sum.inr s) = 0) := by
  unfold IsLocAutMatrixForm; rfl

/-- Diagonal entries along the filiform block `Fin m` of a matrix on `Mu1 K m k`. -/
def locDiagE (M : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) K) : Fin m → K :=
  fun i ↦ M (Sum.inl i) (Sum.inl i)

/-- Definitional unfolding of `locDiagE`. -/
theorem locDiagE_def :
    (locDiagE : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) K → Fin m → K) =
      fun M i ↦ M (Sum.inl i) (Sum.inl i) := by
  unfold locDiagE; rfl

@[simp] theorem locDiagE_apply (M : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) K)
    (i : Fin m) :
    locDiagE M i = M (Sum.inl i) (Sum.inl i) := by
  unfold locDiagE; rfl

/-- Upper-left `k × k` block of the `(2, 2)` tail submatrix. -/
def locBlock22₁ (M : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) K) :
    Matrix (Fin k) (Fin k) K :=
  Matrix.of fun r s ↦ M (Sum.inr ⟨r.1, by omega⟩) (Sum.inr ⟨s.1, by omega⟩)

/-- Definitional unfolding of `locBlock22₁`. -/
theorem locBlock22₁_def :
    (locBlock22₁ :
      Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) K → Matrix (Fin k) (Fin k) K) =
      fun M ↦ Matrix.of fun r s ↦ M (Sum.inr ⟨r.1, by omega⟩) (Sum.inr ⟨s.1, by omega⟩) := by
  unfold locBlock22₁; rfl

@[simp] theorem locBlock22₁_apply (M : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) K)
    (r s : Fin k) :
    locBlock22₁ M r s = M (Sum.inr ⟨r.1, by omega⟩) (Sum.inr ⟨s.1, by omega⟩) := by
  unfold locBlock22₁; rfl

/-- Lower-left `k × k` block of the `(2, 2)` tail submatrix. -/
def locBlock22₂ (M : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) K) :
    Matrix (Fin k) (Fin k) K :=
  Matrix.of fun r s ↦ M (Sum.inr ⟨k + r.1, by omega⟩) (Sum.inr ⟨s.1, by omega⟩)

/-- Definitional unfolding of `locBlock22₂`. -/
theorem locBlock22₂_def :
    (locBlock22₂ :
      Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) K → Matrix (Fin k) (Fin k) K) =
      fun M ↦ Matrix.of fun r s ↦ M (Sum.inr ⟨k + r.1, by omega⟩) (Sum.inr ⟨s.1, by omega⟩) := by
  unfold locBlock22₂; rfl

@[simp] theorem locBlock22₂_apply (M : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) K)
    (r s : Fin k) :
    locBlock22₂ M r s = M (Sum.inr ⟨k + r.1, by omega⟩) (Sum.inr ⟨s.1, by omega⟩) := by
  unfold locBlock22₂; rfl

/-- Lower-right `k × k` block of the `(2, 2)` tail submatrix. -/
def locBlock22₃ (M : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) K) :
    Matrix (Fin k) (Fin k) K :=
  Matrix.of fun r s ↦ M (Sum.inr ⟨k + r.1, by omega⟩) (Sum.inr ⟨k + s.1, by omega⟩)

/-- Definitional unfolding of `locBlock22₃`. -/
theorem locBlock22₃_def :
    (locBlock22₃ :
      Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) K → Matrix (Fin k) (Fin k) K) =
      fun M ↦
        Matrix.of fun r s ↦ M (Sum.inr ⟨k + r.1, by omega⟩) (Sum.inr ⟨k + s.1, by omega⟩) := by
  unfold locBlock22₃; rfl

@[simp] theorem locBlock22₃_apply (M : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) K)
    (r s : Fin k) :
    locBlock22₃ M r s = M (Sum.inr ⟨k + r.1, by omega⟩) (Sum.inr ⟨k + s.1, by omega⟩) := by
  unfold locBlock22₃; rfl

end MatrixForm

section SubmoduleOps

variable (K : Type u) (m k : ℕ) [Field K] [Fact (4 ≤ m)]

/-- Submodule of `K`-linear endomorphisms of `Mu1 K m k` whose matrices in `Mu1.basis`
satisfy `IsLocAutMatrixForm`. -/
def locAutSubmodule : Submodule K (Mu1 K m k →ₗ[K] Mu1 K m k) where
  carrier := {Δ | IsLocAutMatrixForm (LinearMap.toMatrix Mu1.basis Mu1.basis Δ)}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, map_zero, isLocAutMatrixForm_iff]
    exact ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  add_mem' {Δ₁ Δ₂} h₁ h₂ := by
    rw [Set.mem_ofPred_eq, map_add, isLocAutMatrixForm_iff]
    rw [Set.mem_ofPred_eq, isLocAutMatrixForm_iff] at h₁ h₂
    refine ⟨fun j i hij ↦ ?_, fun r i hi ↦ ?_, fun r hr ↦ ?_, fun j s hjs ↦ ?_,
      fun r s hr hs ↦ ?_⟩
    · simp [h₁.1 j i hij, h₂.1 j i hij]
    · simp [h₁.2.1 r i hi, h₂.2.1 r i hi]
    · simp [h₁.2.2.1 r hr, h₂.2.2.1 r hr]
    · simp [h₁.2.2.2.1 j s hjs, h₂.2.2.2.1 j s hjs]
    · simp [h₁.2.2.2.2 r s hr hs, h₂.2.2.2.2 r s hr hs]
  smul_mem' c {Δ} h := by
    rw [Set.mem_ofPred_eq, map_smul, isLocAutMatrixForm_iff]
    rw [Set.mem_ofPred_eq, isLocAutMatrixForm_iff] at h
    refine ⟨fun j i hij ↦ ?_, fun r i hi ↦ ?_, fun r hr ↦ ?_, fun j s hjs ↦ ?_,
      fun r s hr hs ↦ ?_⟩
    · simp [h.1 j i hij]
    · simp [h.2.1 r i hi]
    · simp [h.2.2.1 r hr]
    · simp [h.2.2.2.1 j s hjs]
    · simp [h.2.2.2.2 r s hr hs]

variable {K m k}

/-- Definitional carrier of `locAutSubmodule`. -/
theorem locAutSubmodule_def :
    (locAutSubmodule K m k : Set (Mu1 K m k →ₗ[K] Mu1 K m k)) =
      {Δ | IsLocAutMatrixForm (LinearMap.toMatrix Mu1.basis Mu1.basis Δ)} := by
  unfold locAutSubmodule; rfl

@[simp] theorem mem_locAutSubmodule_iff {Δ : Mu1 K m k →ₗ[K] Mu1 K m k} :
    Δ ∈ locAutSubmodule K m k ↔
      IsLocAutMatrixForm (LinearMap.toMatrix Mu1.basis Mu1.basis Δ) := by
  unfold locAutSubmodule; rfl

/-- The identity endomorphism belongs to `locAutSubmodule K m k`. -/
theorem id_mem_locAutSubmodule :
    (LinearMap.id : Mu1 K m k →ₗ[K] Mu1 K m k) ∈ locAutSubmodule K m k := by
  rw [mem_locAutSubmodule_iff, LinearMap.toMatrix_id, isLocAutMatrixForm_iff]
  refine ⟨fun j i hij ↦ ?_, fun r i hi ↦ ?_, fun r hr ↦ ?_, fun j s hjs ↦ ?_,
    fun r s hr hs ↦ ?_⟩
  · exact Matrix.one_apply_ne (by simp [Fin.ext_iff]; omega)
  · exact Matrix.one_apply_ne (by simp)
  · exact Matrix.one_apply_ne (by simp)
  · exact Matrix.one_apply_ne (by simp)
  · exact Matrix.one_apply_ne (by simp [Fin.ext_iff]; omega)

end SubmoduleOps

/-! ### Coordinate expansion and bijectivity criterion -/

section Bijectivity

variable {K : Type u} {m k : ℕ} [Field K]

private theorem sum_fin_two_mul {M : Type*} [AddCommMonoid M] (g : Fin (2 * k) → M) :
    (∑ s : Fin (2 * k), g s) =
      (∑ s : Fin k, g ⟨s.1, by omega⟩) + ∑ s : Fin k, g ⟨k + s.1, by omega⟩ := by
  rw [← Equiv.sum_comp (finCongr (two_mul k)).symm g, Fin.sum_univ_add]
  rfl

private theorem eval_e_eq_matrix (Δ : Mu1 K m k →ₗ[K] Mu1 K m k) (x : Mu1 K m k) (j : Fin m) :
    (Δ x).e j =
      (∑ i : Fin m, LinearMap.toMatrix Mu1.basis Mu1.basis Δ (Sum.inl j) (Sum.inl i) * x.e i) +
        ∑ s : Fin (2 * k),
          LinearMap.toMatrix Mu1.basis Mu1.basis Δ (Sum.inl j) (Sum.inr s) * x.f s := by
  conv_lhs => rw [eq_sum_eVec_add_sum_fVec x]
  simp only [map_add, map_sum, map_smul, add_e, sum_e, smul_e, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · rw [mul_comm, ← basis_inl (R := K), ← basis_repr_inl (R := K),
      ← LinearMap.toMatrix_apply Mu1.basis Mu1.basis]
  · rw [mul_comm, ← basis_inr (R := K), ← basis_repr_inl (R := K),
      ← LinearMap.toMatrix_apply Mu1.basis Mu1.basis]

private theorem eval_f_eq_matrix (Δ : Mu1 K m k →ₗ[K] Mu1 K m k) (x : Mu1 K m k)
    (r : Fin (2 * k)) :
    (Δ x).f r =
      (∑ i : Fin m, LinearMap.toMatrix Mu1.basis Mu1.basis Δ (Sum.inr r) (Sum.inl i) * x.e i) +
        ∑ s : Fin (2 * k),
          LinearMap.toMatrix Mu1.basis Mu1.basis Δ (Sum.inr r) (Sum.inr s) * x.f s := by
  conv_lhs => rw [eq_sum_eVec_add_sum_fVec x]
  simp only [map_add, map_sum, map_smul, add_f, sum_f, smul_f, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · rw [mul_comm, ← basis_inl (R := K), ← basis_repr_inr (R := K),
      ← LinearMap.toMatrix_apply Mu1.basis Mu1.basis]
  · rw [mul_comm, ← basis_inr (R := K), ← basis_repr_inr (R := K),
      ← LinearMap.toMatrix_apply Mu1.basis Mu1.basis]

variable [Fact (4 ≤ m)]

private theorem four_le_m : 4 ≤ m := Fact.out

private theorem eval_e_of_form {Δ : Mu1 K m k →ₗ[K] Mu1 K m k}
    (hΔ : Δ ∈ locAutSubmodule K m k) (x : Mu1 K m k) (j : Fin m) :
    (Δ x).e j =
      (∑ i : Fin m, if i.1 ≤ j.1 then
        LinearMap.toMatrix Mu1.basis Mu1.basis Δ (Sum.inl j) (Sum.inl i) * x.e i else 0) +
        if j.1 = m - 1 then
          ∑ s : Fin k,
            LinearMap.toMatrix Mu1.basis Mu1.basis Δ (Sum.inl j) (Sum.inr ⟨s.1, by omega⟩) *
              x.f ⟨s.1, by omega⟩
        else 0 := by
  rw [mem_locAutSubmodule_iff, isLocAutMatrixForm_iff] at hΔ
  rw [eval_e_eq_matrix]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hij : i.1 ≤ j.1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hij h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), hΔ.1 j i (by omega), zero_mul]
  · rw [sum_fin_two_mul]
    have hhi : (∑ s : Fin k, LinearMap.toMatrix Mu1.basis Mu1.basis Δ (Sum.inl j)
        (Sum.inr ⟨k + s.1, by omega⟩) * x.f ⟨k + s.1, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by
        rw [hΔ.2.2.2.1 j ⟨k + s.1, by omega⟩ (by simp), zero_mul]
    rw [hhi, add_zero]
    by_cases hjm : j.1 = m - 1
    · simp [hjm]
    · simp only [hjm, ↓reduceIte]
      exact Finset.sum_eq_zero fun s _ ↦ by
        rw [hΔ.2.2.2.1 j ⟨s.1, by omega⟩ (by simp [hjm]), zero_mul]

private theorem eval_f_lt_of_form {Δ : Mu1 K m k →ₗ[K] Mu1 K m k}
    (hΔ : Δ ∈ locAutSubmodule K m k) (x : Mu1 K m k) (r : Fin k) :
    (Δ x).f ⟨r.1, by omega⟩ =
      LinearMap.toMatrix Mu1.basis Mu1.basis Δ (Sum.inr ⟨r.1, by omega⟩)
          (Sum.inl ⟨0, by have := four_le_m (m := m); omega⟩) *
          x.e ⟨0, by have := four_le_m (m := m); omega⟩ +
        (locBlock22₁ (LinearMap.toMatrix Mu1.basis Mu1.basis Δ) *ᵥ
          fun s : Fin k ↦ x.f ⟨s.1, by omega⟩) r := by
  have hm : 4 ≤ m := four_le_m
  rw [mem_locAutSubmodule_iff, isLocAutMatrixForm_iff] at hΔ
  rw [eval_f_eq_matrix]
  congr 1
  · rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · intro i _ hi
      by_cases hi1 : i.1 = 1
      · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1, hΔ.2.2.1 ⟨r.1, by omega⟩ r.2, zero_mul]
      · rw [hΔ.2.1 ⟨r.1, by omega⟩ i (by have : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h); omega),
          zero_mul]
    · simp
  · rw [sum_fin_two_mul]
    have hhi : (∑ s : Fin k, LinearMap.toMatrix Mu1.basis Mu1.basis Δ (Sum.inr ⟨r.1, by omega⟩)
        (Sum.inr ⟨k + s.1, by omega⟩) * x.f ⟨k + s.1, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by
        rw [hΔ.2.2.2.2 ⟨r.1, by omega⟩ ⟨k + s.1, by omega⟩ r.2 (by simp), zero_mul]
    rw [hhi, add_zero]
    simp [Matrix.mulVec, dotProduct]

private theorem eval_f_ge_of_form {Δ : Mu1 K m k →ₗ[K] Mu1 K m k}
    (hΔ : Δ ∈ locAutSubmodule K m k) (x : Mu1 K m k) (r : Fin k) :
    (Δ x).f ⟨k + r.1, by omega⟩ =
      LinearMap.toMatrix Mu1.basis Mu1.basis Δ (Sum.inr ⟨k + r.1, by omega⟩)
          (Sum.inl ⟨0, by have := four_le_m (m := m); omega⟩) *
          x.e ⟨0, by have := four_le_m (m := m); omega⟩ +
        LinearMap.toMatrix Mu1.basis Mu1.basis Δ (Sum.inr ⟨k + r.1, by omega⟩)
          (Sum.inl ⟨1, by have := four_le_m (m := m); omega⟩) *
          x.e ⟨1, by have := four_le_m (m := m); omega⟩ +
        (locBlock22₂ (LinearMap.toMatrix Mu1.basis Mu1.basis Δ) *ᵥ
          fun s : Fin k ↦ x.f ⟨s.1, by omega⟩) r +
        (locBlock22₃ (LinearMap.toMatrix Mu1.basis Mu1.basis Δ) *ᵥ
          fun s : Fin k ↦ x.f ⟨k + s.1, by omega⟩) r := by
  have hm : 4 ≤ m := four_le_m
  rw [mem_locAutSubmodule_iff, isLocAutMatrixForm_iff] at hΔ
  rw [eval_f_eq_matrix]
  have he_sum : (∑ i : Fin m, LinearMap.toMatrix Mu1.basis Mu1.basis Δ
        (Sum.inr ⟨k + r.1, by omega⟩) (Sum.inl i) * x.e i) =
      LinearMap.toMatrix Mu1.basis Mu1.basis Δ (Sum.inr ⟨k + r.1, by omega⟩)
          (Sum.inl ⟨0, by omega⟩) * x.e ⟨0, by omega⟩ +
        LinearMap.toMatrix Mu1.basis Mu1.basis Δ (Sum.inr ⟨k + r.1, by omega⟩)
          (Sum.inl ⟨1, by omega⟩) * x.e ⟨1, by omega⟩ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, by omega⟩),
      ← Finset.add_sum_erase _ _
        (Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ ⟨1, by omega⟩⟩)]
    have hrest : (∑ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩,
        LinearMap.toMatrix Mu1.basis Mu1.basis Δ (Sum.inr ⟨k + r.1, by omega⟩) (Sum.inl i) *
          x.e i) = 0 := Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hi
      have hi0 : i.1 ≠ 0 := fun h ↦ hi.2.1 (Fin.ext h)
      have hi1 : i.1 ≠ 1 := fun h ↦ hi.1 (Fin.ext h)
      rw [hΔ.2.1 ⟨k + r.1, by omega⟩ i (by omega), zero_mul]
    rw [hrest, add_zero]
  rw [he_sum, sum_fin_two_mul, add_assoc]
  simp [Matrix.mulVec, dotProduct, add_assoc]

private theorem mulVec_eq_zero_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) K} (hA : IsUnit A)
    {v : Fin n → K} (hv : A *ᵥ v = 0) : v = 0 := by
  obtain ⟨u, hu⟩ := hA
  simpa [← hu, Matrix.mulVec_mulVec] using congrArg ((↑u⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ ·) hv

private theorem isUnit_of_mulVec_surjective {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (hsurj : Function.Surjective A.mulVecLin) : IsUnit A :=
  Matrix.mulVec_injective_iff_isUnit.mp (LinearMap.injective_iff_surjective.mpr hsurj)

private theorem e_lt_zero_of_eval_e_zero {Δ : Mu1 K m k →ₗ[K] Mu1 K m k}
    (hΔ : Δ ∈ locAutSubmodule K m k) {r : ℕ} (hr : r ≤ m - 1)
    (hdiag : ∀ i : Fin m, i.1 < r →
      LinearMap.toMatrix Mu1.basis Mu1.basis Δ (Sum.inl i) (Sum.inl i) ≠ 0)
    {x : Mu1 K m k} (hx : ∀ i : Fin m, i.1 < r → (Δ x).e i = 0) :
    ∀ i : Fin m, i.1 < r → x.e i = 0 := by
  have hm : 4 ≤ m := four_le_m
  have hlt : ∀ j : ℕ, (hj : j < r) → x.e ⟨j, by omega⟩ = 0 := fun j ↦ by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      have hj_eq := hx ⟨j, by omega⟩ hj
      rw [eval_e_of_form hΔ, ite_eq_right_iff.mpr (fun h ↦ by simp at h; omega), add_zero,
        Finset.sum_eq_single ⟨j, by omega⟩] at hj_eq
      · simp only [le_refl, ↓reduceIte] at hj_eq
        exact (mul_eq_zero.mp hj_eq).resolve_left (hdiag ⟨j, by omega⟩ hj)
      · intro i _ hi
        by_cases hij : i.1 ≤ j
        · have hiv := ih i.1 (lt_of_le_of_ne hij fun h ↦ hi (Fin.ext h)) (by omega)
          rw [show (⟨i.1, by omega⟩ : Fin m) = i from Fin.ext rfl] at hiv
          simp [hij, hiv]
        · simp [hij]
      · simp
  exact fun i hi ↦ hlt i.1 hi

private theorem f_lo_zero_of_isUnit {Δ : Mu1 K m k →ₗ[K] Mu1 K m k}
    (hΔ : Δ ∈ locAutSubmodule K m k)
    (h1 : IsUnit (locBlock22₁ (LinearMap.toMatrix Mu1.basis Mu1.basis Δ)))
    {x : Mu1 K m k} (hx0 : x.e ⟨0, by have := four_le_m (m := m); omega⟩ = 0)
    (hf : ∀ r : Fin k, (Δ x).f ⟨r.1, by omega⟩ = 0) :
    (fun s : Fin k ↦ x.f ⟨s.1, by omega⟩) = 0 :=
  mulVec_eq_zero_of_isUnit h1 <| by
    ext r; have hr := hf r; rw [eval_f_lt_of_form hΔ, hx0, mul_zero, zero_add] at hr; exact hr

private theorem zero_of_diag_isUnit_eq_zero {Δ : Mu1 K m k →ₗ[K] Mu1 K m k}
    (hΔ : Δ ∈ locAutSubmodule K m k)
    (hdiag : ∀ i : Fin m, LinearMap.toMatrix Mu1.basis Mu1.basis Δ (Sum.inl i) (Sum.inl i) ≠ 0)
    (h1 : IsUnit (locBlock22₁ (LinearMap.toMatrix Mu1.basis Mu1.basis Δ)))
    (h3 : IsUnit (locBlock22₃ (LinearMap.toMatrix Mu1.basis Mu1.basis Δ)))
    {x : Mu1 K m k} (hx : Δ x = 0) : x = 0 := by
  have hm : 4 ≤ m := four_le_m
  have he_lt : ∀ i : Fin m, i.1 < m - 1 → x.e i = 0 :=
    e_lt_zero_of_eval_e_zero hΔ le_rfl (fun i _ ↦ hdiag i)
      fun i _ ↦ by rw [hx, zero_e, Pi.zero_apply]
  have hf_lo_vec : (fun s : Fin k ↦ x.f ⟨s.1, by omega⟩) = 0 :=
    f_lo_zero_of_isUnit hΔ h1 (he_lt ⟨0, by omega⟩ (by simp; omega))
      fun r ↦ by rw [hx, zero_f, Pi.zero_apply]
  have hf_lo : ∀ s : Fin k, x.f ⟨s.1, by omega⟩ = 0 := fun s ↦ congrFun hf_lo_vec s
  have he_last : x.e ⟨m - 1, by omega⟩ = 0 := by
    have hm_eq := congrFun (congrArg Mu1.e hx) ⟨m - 1, by omega⟩
    simp only [eval_e_of_form hΔ, zero_e, Pi.zero_apply, ↓reduceIte] at hm_eq
    have hsum_f : (∑ s : Fin k, LinearMap.toMatrix Mu1.basis Mu1.basis Δ
        (Sum.inl ⟨m - 1, by omega⟩) (Sum.inr ⟨s.1, by omega⟩) * x.f ⟨s.1, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by rw [hf_lo s, mul_zero]
    rw [hsum_f, add_zero, Finset.sum_eq_single ⟨m - 1, by omega⟩] at hm_eq
    · simp only [le_refl, ↓reduceIte] at hm_eq
      exact (mul_eq_zero.mp hm_eq).resolve_left (hdiag ⟨m - 1, by omega⟩)
    · intro i _ hi
      have hne : i.1 ≠ m - 1 := fun h ↦ hi (Fin.ext (by simpa using h))
      simp [he_lt i (by have := i.2; omega)]
    · simp
  have he_all : ∀ i : Fin m, x.e i = 0 := fun i ↦ by
    by_cases him : i.1 < m - 1
    · exact he_lt i him
    · rw [show i = ⟨m - 1, by omega⟩ from Fin.ext (by have := i.2; dsimp; omega), he_last]
  have hf_hi_vec : (fun s : Fin k ↦ x.f ⟨k + s.1, by omega⟩) = 0 :=
    mulVec_eq_zero_of_isUnit h3 <| by
      ext r
      have hr_eq := congrFun (congrArg Mu1.f hx) ⟨k + r.1, by omega⟩
      rw [eval_f_ge_of_form hΔ, he_all ⟨0, by omega⟩, he_all ⟨1, by omega⟩,
        mul_zero, mul_zero, zero_add, zero_add, hf_lo_vec, Matrix.mulVec_zero,
        Pi.zero_apply, zero_add] at hr_eq
      exact hr_eq
  ext t
  · exact he_all t
  · by_cases htk : t.1 < k
    · exact hf_lo ⟨t.1, htk⟩
    · simpa [show (⟨k + (t.1 - k), by omega⟩ : Fin (2 * k)) = t from Fin.ext (by dsimp; omega)]
        using congrFun hf_hi_vec ⟨t.1 - k, by omega⟩

private theorem diag_isUnit_of_surjective {Δ : Mu1 K m k →ₗ[K] Mu1 K m k}
    (hΔ : Δ ∈ locAutSubmodule K m k) (hsurj : Function.Surjective Δ) :
    (∀ i : Fin m, LinearMap.toMatrix Mu1.basis Mu1.basis Δ (Sum.inl i) (Sum.inl i) ≠ 0) ∧
      IsUnit (locBlock22₁ (LinearMap.toMatrix Mu1.basis Mu1.basis Δ)) ∧
      IsUnit (locBlock22₃ (LinearMap.toMatrix Mu1.basis Mu1.basis Δ)) := by
  have hm : 4 ≤ m := four_le_m
  have hdiag_lt : ∀ j : ℕ, (hj : j < m - 1) →
      LinearMap.toMatrix Mu1.basis Mu1.basis Δ (Sum.inl ⟨j, by omega⟩) (Sum.inl ⟨j, by omega⟩) ≠
        0 := fun j ↦ by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      obtain ⟨x, hx⟩ := hsurj (eVec ⟨j, by omega⟩)
      have hx_lt := e_lt_zero_of_eval_e_zero hΔ (by omega) (fun i hi ↦ ih i.1 hi (by omega))
        (fun i hi ↦ by rw [hx, eVec_e, Pi.single_eq_of_ne (by simp [Fin.ext_iff]; omega)])
      have hj_eq := congrFun (congrArg Mu1.e hx) ⟨j, by omega⟩
      rw [eval_e_of_form hΔ, eVec_e, Pi.single_eq_same,
        ite_eq_right_iff.mpr (fun h ↦ by simp at h; omega), add_zero,
        Finset.sum_eq_single ⟨j, by omega⟩] at hj_eq
      · simp only [le_refl, ↓reduceIte] at hj_eq
        intro h0; rw [h0, zero_mul] at hj_eq; exact zero_ne_one hj_eq
      · intro t _ ht
        by_cases htj : t.1 ≤ j
        · simp [htj, hx_lt t (lt_of_le_of_ne htj fun h ↦ ht (Fin.ext h))]
        · simp [htj]
      · simp
  have h1 : IsUnit (locBlock22₁ (LinearMap.toMatrix Mu1.basis Mu1.basis Δ)) :=
    isUnit_of_mulVec_surjective fun w ↦ by
      obtain ⟨x, hx⟩ := hsurj (∑ s : Fin k, w s • fVec ⟨s.1, by omega⟩)
      have hx0 : x.e ⟨0, by omega⟩ = 0 :=
        e_lt_zero_of_eval_e_zero hΔ (r := 1) (by omega)
          (fun i hi ↦ by
            rw [show i = ⟨0, by omega⟩ from Fin.ext (by dsimp; omega)]
            exact hdiag_lt 0 (by omega))
          (fun i _ ↦ by rw [hx, sum_e]; exact Finset.sum_eq_zero fun s _ ↦ by simp)
          ⟨0, by omega⟩ (by simp)
      refine ⟨fun s ↦ x.f ⟨s.1, by omega⟩, ?_⟩
      ext r
      have hr_eq := congrFun (congrArg Mu1.f hx) ⟨r.1, by omega⟩
      rw [eval_f_lt_of_form hΔ, hx0, mul_zero, zero_add, sum_f, Finset.sum_eq_single r] at hr_eq
      · simpa using hr_eq
      · intro s _ hs
        simp [show (⟨s.1, by omega⟩ : Fin (2 * k)) ≠ ⟨r.1, by omega⟩ from
          fun h ↦ hs (Fin.ext (by simpa using congrArg Fin.val h))]
      · simp
  have hdiag_last : LinearMap.toMatrix Mu1.basis Mu1.basis Δ
      (Sum.inl ⟨m - 1, by omega⟩) (Sum.inl ⟨m - 1, by omega⟩) ≠ 0 := by
    obtain ⟨x, hx⟩ := hsurj (eVec ⟨m - 1, by omega⟩)
    have hx_lt := e_lt_zero_of_eval_e_zero hΔ le_rfl (fun i hi ↦ hdiag_lt i.1 hi)
      fun i hi ↦ by rw [hx, eVec_e, Pi.single_eq_of_ne (by simp [Fin.ext_iff]; omega)]
    have hf_lo := f_lo_zero_of_isUnit hΔ h1 (hx_lt ⟨0, by omega⟩ (by simp; omega))
      fun r ↦ by rw [hx, eVec_f, Pi.zero_apply]
    have hm_eq := congrFun (congrArg Mu1.e hx) ⟨m - 1, by omega⟩
    simp only [eval_e_of_form hΔ, eVec_e, Pi.single_eq_same, ↓reduceIte] at hm_eq
    have hsum_f : (∑ s : Fin k, LinearMap.toMatrix Mu1.basis Mu1.basis Δ
        (Sum.inl ⟨m - 1, by omega⟩) (Sum.inr ⟨s.1, by omega⟩) * x.f ⟨s.1, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by rw [congrFun hf_lo s, Pi.zero_apply, mul_zero]
    rw [hsum_f, add_zero, Finset.sum_eq_single ⟨m - 1, by omega⟩] at hm_eq
    · simp only [le_refl, ↓reduceIte] at hm_eq
      intro h0; rw [h0, zero_mul] at hm_eq; exact zero_ne_one hm_eq
    · intro t _ ht
      have hne : t.1 ≠ m - 1 := fun h ↦ ht (Fin.ext (by simpa using h))
      simp [hx_lt t (by have := t.2; omega)]
    · simp
  have hdiag : ∀ i : Fin m,
      LinearMap.toMatrix Mu1.basis Mu1.basis Δ (Sum.inl i) (Sum.inl i) ≠ 0 := fun i ↦ by
    by_cases him : i.1 < m - 1
    · exact hdiag_lt i.1 him
    · rw [show i = ⟨m - 1, by omega⟩ from Fin.ext (by have := i.2; dsimp; omega)]
      exact hdiag_last
  have h3 : IsUnit (locBlock22₃ (LinearMap.toMatrix Mu1.basis Mu1.basis Δ)) :=
    isUnit_of_mulVec_surjective fun w ↦ by
      obtain ⟨x, hx⟩ := hsurj (∑ s : Fin k, w s • fVec ⟨k + s.1, by omega⟩)
      have hx_lt := e_lt_zero_of_eval_e_zero hΔ le_rfl (fun i _ ↦ hdiag i)
        fun i _ ↦ by rw [hx, sum_e]; exact Finset.sum_eq_zero fun s _ ↦ by simp
      have hf_lo := f_lo_zero_of_isUnit hΔ h1 (hx_lt ⟨0, by omega⟩ (by simp; omega)) fun r ↦ by
        rw [hx, sum_f]
        exact Finset.sum_eq_zero fun s _ ↦ by
          simp [show (⟨k + s.1, by omega⟩ : Fin (2 * k)) ≠ ⟨r.1, by omega⟩ from
            fun h ↦ by have hv : k + s.1 = r.1 := congrArg Fin.val h; omega]
      refine ⟨fun s ↦ x.f ⟨k + s.1, by omega⟩, ?_⟩
      ext r
      have hr_eq := congrFun (congrArg Mu1.f hx) ⟨k + r.1, by omega⟩
      rw [eval_f_ge_of_form hΔ, hx_lt ⟨0, by omega⟩ (by simp; omega),
        hx_lt ⟨1, by omega⟩ (by simp; omega), mul_zero, mul_zero, zero_add, zero_add,
        hf_lo, Matrix.mulVec_zero, Pi.zero_apply, zero_add, sum_f,
        Finset.sum_eq_single r] at hr_eq
      · simpa using hr_eq
      · intro s _ hs
        simp [show (⟨k + s.1, by omega⟩ : Fin (2 * k)) ≠ ⟨k + r.1, by omega⟩ from
          fun h ↦ hs (Fin.ext (by have hv : k + s.1 = k + r.1 := congrArg Fin.val h; omega))]
      · simp
  exact ⟨hdiag, h1, h3⟩

/-- An operator in `locAutSubmodule K m k` is bijective if and only if its filiform diagonal
entries are nonzero and both diagonal `(2, 2)` blocks `locBlock22₁` and `locBlock22₃` are
units. -/
theorem bijective_iff_diag_isUnit {Δ : Mu1 K m k →ₗ[K] Mu1 K m k}
    (hΔ : Δ ∈ locAutSubmodule K m k) :
    let M := LinearMap.toMatrix Mu1.basis Mu1.basis Δ
    Function.Bijective Δ ↔
      (∀ i : Fin m, M (Sum.inl i) (Sum.inl i) ≠ 0) ∧
        IsUnit (locBlock22₁ M) ∧ IsUnit (locBlock22₃ M) := by
  refine ⟨fun hbij ↦ diag_isUnit_of_surjective hΔ hbij.2, fun ⟨hdiag, h1, h3⟩ ↦ ?_⟩
  have hinj : Function.Injective Δ :=
    (injective_iff_map_eq_zero Δ).mpr fun _ hx ↦ zero_of_diag_isUnit_eq_zero hΔ hdiag h1 h3 hx
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

end Bijectivity

/-! ### Characterization of local automorphisms -/

section LocalAut

variable {K : Type u} {m k : ℕ} [Field K] [Fact (4 ≤ m)]

/-- Necessity direction of the local automorphism characterization over any field `K`. -/
theorem isLocalAutomorphism_mp {Δ : Mu1 K m k →ₗ[K] Mu1 K m k}
    (hΔ : IsLocalAutomorphism K (Mu1 K m k) Δ) :
    Δ ∈ locAutSubmodule K m k ∧ Function.Bijective Δ := by
  have hm : 4 ≤ m := four_le_m
  refine ⟨?_, hΔ.bijective⟩
  rw [mem_locAutSubmodule_iff, isLocAutMatrixForm_iff]
  have hcol : ∀ (v : Fin m ⊕ Fin (2 * k)),
      ∃ a b c d₁ d₂,
        (fun u ↦ LinearMap.toMatrix Mu1.basis Mu1.basis Δ u v) =
          fun u ↦ autMatrix a b c d₁ d₂ u v := fun v ↦ by
    obtain ⟨φ, hφ⟩ := hΔ (Mu1.basis v)
    obtain ⟨a, b, c, d₁, d₂, _, _, hmat⟩ := exists_autMatrix_of_equiv φ
    refine ⟨a, b, c, d₁, d₂, funext fun u ↦ ?_⟩
    rw [LinearMap.toMatrix_apply, hφ]
    change Mu1.basis.repr ((φ : Mu1 K m k →ₗ[K] Mu1 K m k) (Mu1.basis v)) u = _
    rw [← LinearMap.toMatrix_apply Mu1.basis Mu1.basis, hmat]
  refine ⟨fun j i hij ↦ ?_, fun r i hi ↦ ?_, fun r hr ↦ ?_, fun j s hjs ↦ ?_,
    fun r s hr hs ↦ ?_⟩
  · obtain ⟨a, b, c, d₁, d₂, h⟩ := hcol (Sum.inl i)
    have hu := congrFun h (Sum.inl j)
    rw [autMatrix_inl_inl, ite_eq_right_iff.mpr (by omega)] at hu; exact hu
  · obtain ⟨a, b, c, d₁, d₂, h⟩ := hcol (Sum.inl i)
    have hu := congrFun h (Sum.inr r)
    rw [autMatrix_inr_inl, ite_eq_right_iff.mpr (by omega),
      dite_eq_right (by intro ⟨h1, _⟩; omega)] at hu; exact hu
  · obtain ⟨a, b, c, d₁, d₂, h⟩ := hcol (Sum.inl ⟨1, by omega⟩)
    have hu := congrFun h (Sum.inr r)
    rw [autMatrix_inr_inl, ite_eq_right_iff.mpr (by simp),
      dite_eq_right (by simp; omega)] at hu; exact hu
  · obtain ⟨a, b, c, d₁, d₂, h⟩ := hcol (Sum.inr s)
    have hu := congrFun h (Sum.inl j)
    rw [autMatrix_inl_inr, dite_eq_right hjs] at hu; exact hu
  · obtain ⟨a, b, c, d₁, d₂, h⟩ := hcol (Sum.inr s)
    have hu := congrFun h (Sum.inr r)
    rw [autMatrix_inr_inr, dite_eq_left hr, dite_eq_right (by omega)] at hu; exact hu

private noncomputable def aSeq (Δ : Mu1 K m k →ₗ[K] Mu1 K m k) (x : Mu1 K m k)
    (r : ℕ) (hr : r < m) (a₀ : K) : ℕ → K
  | 0 => a₀
  | t + 1 =>
    if ht : r + (t + 1) < m then
      ((∑ i : Fin m,
          if i.1 ≤ r + (t + 1) then
            LinearMap.toMatrix Mu1.basis Mu1.basis Δ (Sum.inl ⟨r + (t + 1), ht⟩) (Sum.inl i) *
              x.e i
          else 0) -
        ∑ i : Fin m,
          if _ : r < i.1 ∧ i.1 ≤ r + (t + 1) then
            a₀ ^ i.1 * aSeq Δ x r hr a₀ (r + (t + 1) - i.1) * x.e i
          else 0) / (a₀ ^ r * x.e ⟨r, hr⟩)
    else 0
termination_by t => t
decreasing_by omega

omit [Fact (4 ≤ m)] in
private theorem aSeq_zero (Δ : Mu1 K m k →ₗ[K] Mu1 K m k) (x : Mu1 K m k)
    (r : ℕ) (hr : r < m) (a₀ : K) :
    aSeq Δ x r hr a₀ 0 = a₀ := by
  rw [aSeq]

omit [Fact (4 ≤ m)] in
private theorem aSeq_succ (Δ : Mu1 K m k →ₗ[K] Mu1 K m k) (x : Mu1 K m k)
    (r : ℕ) (hr : r < m) (a₀ : K) (t : ℕ) (ht : r + (t + 1) < m) :
    aSeq Δ x r hr a₀ (t + 1) =
      ((∑ i : Fin m,
          if i.1 ≤ r + (t + 1) then
            LinearMap.toMatrix Mu1.basis Mu1.basis Δ (Sum.inl ⟨r + (t + 1), ht⟩) (Sum.inl i) *
              x.e i
          else 0) -
        ∑ i : Fin m,
          if _ : r < i.1 ∧ i.1 ≤ r + (t + 1) then
            a₀ ^ i.1 * aSeq Δ x r hr a₀ (r + (t + 1) - i.1) * x.e i
          else 0) / (a₀ ^ r * x.e ⟨r, hr⟩) := by
  rw [aSeq, dite_eq_left ht]

private theorem autLinearMap_e_eq_of_aSeq {Δ : Mu1 K m k →ₗ[K] Mu1 K m k}
    (hΔ : Δ ∈ locAutSubmodule K m k) {x : Mu1 K m k} {r : ℕ} (hr : r < m)
    (hxr : x.e ⟨r, hr⟩ ≠ 0) (hx_lt : ∀ i : Fin m, i.1 < r → x.e i = 0)
    {a₀ : K} (ha₀ : a₀ ≠ 0)
    (hpow : a₀ ^ (r + 1) =
      LinearMap.toMatrix Mu1.basis Mu1.basis Δ (Sum.inl ⟨r, hr⟩) (Sum.inl ⟨r, hr⟩))
    (b : Fin (2 * k) → K) (d₁ d₂ : Matrix (Fin k) (Fin k) K) (j : Fin m) :
    have hm : 4 ≤ m := four_le_m
    (autLinearMap (fun i : Fin m ↦ aSeq Δ x r hr a₀ i.1) b
      (fun s : Fin k ↦ LinearMap.toMatrix Mu1.basis Mu1.basis Δ
        (Sum.inl ⟨m - 1, by omega⟩) (Sum.inr ⟨s.1, by omega⟩)) d₁ d₂ x).e j =
      (Δ x).e j := by
  intro hm
  let a : Fin m → K := fun i ↦ aSeq Δ x r hr a₀ i.1
  let c : Fin k → K := fun s ↦
    LinearMap.toMatrix Mu1.basis Mu1.basis Δ (Sum.inl ⟨m - 1, by omega⟩) (Sum.inr ⟨s.1, by omega⟩)
  have ha0 : a ⟨0, by omega⟩ = a₀ := aSeq_zero Δ x r hr a₀
  have hc_eq : (if j.1 = m - 1 then ∑ s : Fin k, c s * x.f ⟨s.1, by omega⟩ else 0) =
      if j.1 = m - 1 then
        ∑ s : Fin k,
          LinearMap.toMatrix Mu1.basis Mu1.basis Δ (Sum.inl j) (Sum.inr ⟨s.1, by omega⟩) *
            x.f ⟨s.1, by omega⟩
      else 0 := by
    split_ifs with hj
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [c, show (⟨m - 1, by omega⟩ : Fin m) = j from Fin.ext hj.symm]
    · rfl
  rw [autLinearMap_e, eval_e_of_form hΔ, hc_eq]
  congr 1
  by_cases hjr : j.1 < r
  · have hl : (∑ i : Fin m, (if i.1 ≤ j.1 then a ⟨0, by omega⟩ ^ i.1 *
        a ⟨j.1 - i.1, by omega⟩ else 0) * x.e i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        by_cases hij : i.1 ≤ j.1
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hij h), hx_lt i (by omega), mul_zero]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), zero_mul]
    have hrhs : (∑ i : Fin m, if i.1 ≤ j.1 then
        LinearMap.toMatrix Mu1.basis Mu1.basis Δ (Sum.inl j) (Sum.inl i) * x.e i else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        by_cases hij : i.1 ≤ j.1
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hij h), hx_lt i (by omega), mul_zero]
        · exact ite_eq_right_iff.mpr fun h ↦ absurd h hij
    rw [hl, hrhs]
  · rcases Nat.eq_or_lt_of_le (Nat.not_lt.mp hjr) with heq | hlt
    · have hl : (∑ i : Fin m, (if i.1 ≤ j.1 then a ⟨0, by omega⟩ ^ i.1 *
          a ⟨j.1 - i.1, by omega⟩ else 0) * x.e i) =
          LinearMap.toMatrix Mu1.basis Mu1.basis Δ (Sum.inl j) (Sum.inl j) * x.e j := by
        rw [Finset.sum_eq_single j]
        · simp only [le_refl, ↓reduceIte, Nat.sub_self, ha0, ← pow_succ]
          rw [show j = ⟨r, hr⟩ from Fin.ext heq.symm, hpow]
        · intro i _ hi
          by_cases hij : i.1 ≤ j.1
          · have hne : i.1 ≠ j.1 := fun h ↦ hi (Fin.ext h)
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hij h), hx_lt i (by omega), mul_zero]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), zero_mul]
        · simp
      have hrhs : (∑ i : Fin m, if i.1 ≤ j.1 then
          LinearMap.toMatrix Mu1.basis Mu1.basis Δ (Sum.inl j) (Sum.inl i) * x.e i else 0) =
          LinearMap.toMatrix Mu1.basis Mu1.basis Δ (Sum.inl j) (Sum.inl j) * x.e j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hi
          by_cases hij : i.1 ≤ j.1
          · have hne : i.1 ≠ j.1 := fun h ↦ hi (Fin.ext h)
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hij h), hx_lt i (by omega), mul_zero]
          · exact ite_eq_right_iff.mpr fun h ↦ absurd h hij
        · simp
      rw [hl, hrhs]
    · let t : ℕ := j.1 - r - 1
      have hjt : j.1 = r + (t + 1) := by dsimp [t]; omega
      have hden : a₀ ^ r * x.e ⟨r, hr⟩ ≠ 0 := mul_ne_zero (pow_ne_zero r ha₀) hxr
      have hsplit : (∑ i : Fin m, (if i.1 ≤ j.1 then a ⟨0, by omega⟩ ^ i.1 *
            a ⟨j.1 - i.1, by omega⟩ else 0) * x.e i) =
          a₀ ^ r * aSeq Δ x r hr a₀ (t + 1) * x.e ⟨r, hr⟩ +
            ∑ i : Fin m,
              (if _ : r < i.1 ∧ i.1 ≤ r + (t + 1) then
                a₀ ^ i.1 * aSeq Δ x r hr a₀ (r + (t + 1) - i.1) * x.e i
              else 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨r, hr⟩)]
        congr 1
        · simp only [show (⟨r, hr⟩ : Fin m).1 ≤ j.1 by dsimp; omega, ↓reduceIte, ha0]
          dsimp [a]
          rw [show j.1 - (⟨r, hr⟩ : Fin m).1 = t + 1 by dsimp [t]; omega]
        · have h0 : (if h : r < (⟨r, hr⟩ : Fin m).1 ∧ (⟨r, hr⟩ : Fin m).1 ≤ r + (t + 1) then
              a₀ ^ (⟨r, hr⟩ : Fin m).1 * aSeq Δ x r hr a₀ (r + (t + 1) - (⟨r, hr⟩ : Fin m).1) *
                x.e ⟨r, hr⟩ else 0) = 0 := dite_eq_right (by simp)
          conv_rhs =>
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨r, hr⟩), h0, zero_add]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hir_ne : i.1 ≠ r := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
          by_cases hir : r < i.1
          · by_cases hij : i.1 ≤ j.1
            · simp only [hij, ↓reduceIte, hir, ← hjt, and_self, ↓reduceDIte, ha0]; rfl
            · simp [hij, show ¬ (r < i.1 ∧ i.1 ≤ r + (t + 1)) by omega]
          · simp [hx_lt i (by omega), show ¬ (r < i.1 ∧ i.1 ≤ r + (t + 1)) by omega]
      rw [hsplit]
      have hmul : a₀ ^ r * aSeq Δ x r hr a₀ (t + 1) * x.e ⟨r, hr⟩ =
          aSeq Δ x r hr a₀ (t + 1) * (a₀ ^ r * x.e ⟨r, hr⟩) := by ring
      rw [hmul, aSeq_succ Δ x r hr a₀ t (by omega), div_mul_cancel₀ _ hden, sub_add_cancel]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hij : i.1 ≤ j.1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : i.1 ≤ r + (t + 1)) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hij h),
          show (⟨r + (t + 1), by omega⟩ : Fin m) = j from Fin.ext (by dsimp; exact hjt.symm)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]

private theorem isUnit_smul_matrix {n : ℕ} {c : K} (hc : c ≠ 0) {A : Matrix (Fin n) (Fin n) K}
    (hA : IsUnit A) : IsUnit (c • A) := by
  obtain ⟨u, hu⟩ := hA
  refine ⟨⟨c • A, c⁻¹ • (↑u⁻¹ : Matrix (Fin n) (Fin n) K), ?_, ?_⟩, rfl⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, ← hu,
      Units.mul_inv]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, ← hu,
      Units.inv_mul]

private theorem exists_d_of_e01_zero {Δ : Mu1 K m k →ₗ[K] Mu1 K m k}
    (hΔ : Δ ∈ locAutSubmodule K m k)
    (h1 : IsUnit (locBlock22₁ (LinearMap.toMatrix Mu1.basis Mu1.basis Δ)))
    (h3 : IsUnit (locBlock22₃ (LinearMap.toMatrix Mu1.basis Mu1.basis Δ)))
    {x : Mu1 K m k} (hx0 : x.e ⟨0, by have := four_le_m (m := m); omega⟩ = 0)
    (hx1 : x.e ⟨1, by have := four_le_m (m := m); omega⟩ = 0)
    {a₀ : K} (ha₀ : a₀ ≠ 0) :
    ∃ d₁ d₂ : Matrix (Fin k) (Fin k) K, IsUnit d₁ ∧
      ∀ (a : Fin m → K) (b : Fin (2 * k) → K) (c : Fin k → K),
        a ⟨0, by have := four_le_m (m := m); omega⟩ = a₀ →
          ∀ q : Fin (2 * k), (autLinearMap a b c d₁ d₂ x).f q = (Δ x).f q := by
  have hm : 4 ≤ m := four_le_m
  let M := LinearMap.toMatrix Mu1.basis Mu1.basis Δ
  let f_lo : Fin k → K := fun s ↦ x.f ⟨s.1, by omega⟩
  let f_hi : Fin k → K := fun s ↦ x.f ⟨k + s.1, by omega⟩
  by_cases hfl : ∃ s₀ : Fin k, x.f ⟨s₀.1, by omega⟩ ≠ 0
  · obtain ⟨s₀, hs₀⟩ := hfl
    let w : Fin k → K := fun q' ↦
      (locBlock22₂ M *ᵥ f_lo) q' + (locBlock22₃ M *ᵥ f_hi) q' - a₀ * (locBlock22₁ M *ᵥ f_hi) q'
    let d₂ : Matrix (Fin k) (Fin k) K :=
      Matrix.of fun q' s ↦ if s = s₀ then w q' / x.f ⟨s₀.1, by omega⟩ else 0
    refine ⟨locBlock22₁ M, d₂, h1, fun a b c ha0 q ↦ ?_⟩
    rw [autLinearMap_f]
    by_cases hqk : q.1 < k
    · simp only [hqk, ↓reduceDIte, hx0, mul_zero, zero_add]
      have hf_eq := eval_f_lt_of_form hΔ x ⟨q.1, hqk⟩
      rw [hx0, mul_zero, zero_add] at hf_eq
      simpa [M, f_lo, Matrix.mulVec, dotProduct] using hf_eq.symm
    · simp only [hqk, ↓reduceDIte, hx0, hx1, ha0, mul_zero, zero_add]
      have hf_eq := eval_f_ge_of_form hΔ x ⟨q.1 - k, by omega⟩
      rw [show (⟨k + (q.1 - k), by omega⟩ : Fin (2 * k)) = q from Fin.ext (by dsimp; omega),
        hx0, hx1, mul_zero, mul_zero, zero_add, zero_add] at hf_eq
      rw [hf_eq]
      have hd2_sum : (∑ s : Fin k, d₂ ⟨q.1 - k, by omega⟩ s * x.f ⟨s.1, by omega⟩) =
          w ⟨q.1 - k, by omega⟩ := by
        rw [Finset.sum_eq_single s₀]
        · simp [d₂, div_mul_cancel₀ _ hs₀]
        · intro s _ hs; simp [d₂, hs]
        · simp
      have hd1_sum : (∑ s : Fin k, (a₀ * locBlock22₁ M ⟨q.1 - k, by omega⟩ s) *
          x.f ⟨k + s.1, by omega⟩) = a₀ * (locBlock22₁ M *ᵥ f_hi) ⟨q.1 - k, by omega⟩ := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ by simp [f_hi, mul_assoc]
      rw [hd2_sum, hd1_sum]
      dsimp [w]
      ring
  · have hf_lo0 : ∀ s : Fin k, x.f ⟨s.1, by omega⟩ = 0 := fun s ↦ by
      by_contra hne; exact hfl ⟨s, hne⟩
    refine ⟨a₀⁻¹ • locBlock22₃ M, 0, isUnit_smul_matrix (inv_ne_zero ha₀) h3,
      fun a b c ha0 q ↦ ?_⟩
    rw [autLinearMap_f]
    by_cases hqk : q.1 < k
    · simp only [hqk, ↓reduceDIte, hx0, mul_zero, zero_add]
      have hf_eq := eval_f_lt_of_form hΔ x ⟨q.1, hqk⟩
      rw [hx0, mul_zero, zero_add] at hf_eq
      have hzero : (locBlock22₁ M *ᵥ f_lo) ⟨q.1, hqk⟩ = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_eq_zero fun s _ ↦ by simp [f_lo, hf_lo0 s]
      rw [hf_eq, hzero]
      exact Finset.sum_eq_zero fun s _ ↦ by rw [hf_lo0 s, mul_zero]
    · simp only [hqk, ↓reduceDIte, hx0, hx1, ha0, mul_zero, zero_add, Matrix.zero_apply,
        zero_mul, Finset.sum_const_zero, add_zero]
      have hf_eq := eval_f_ge_of_form hΔ x ⟨q.1 - k, by omega⟩
      rw [show (⟨k + (q.1 - k), by omega⟩ : Fin (2 * k)) = q from Fin.ext (by dsimp; omega),
        hx0, hx1, mul_zero, mul_zero, zero_add, zero_add] at hf_eq
      have hlo0 : (locBlock22₂ M *ᵥ f_lo) ⟨q.1 - k, by omega⟩ = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_eq_zero fun s _ ↦ by simp [f_lo, hf_lo0 s]
      rw [hf_eq, hlo0, zero_add]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [M, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha₀]

private theorem exists_equiv_of_eZero_ne_zero {Δ : Mu1 K m k →ₗ[K] Mu1 K m k}
    (hΔ : Δ ∈ locAutSubmodule K m k)
    (hdiag0 : LinearMap.toMatrix Mu1.basis Mu1.basis Δ
      (Sum.inl ⟨0, by have := four_le_m (m := m); omega⟩)
      (Sum.inl ⟨0, by have := four_le_m (m := m); omega⟩) ≠ 0)
    {x : Mu1 K m k} (hx0 : x.e ⟨0, by have := four_le_m (m := m); omega⟩ ≠ 0) :
    ∃ φ : RightLeibnizEquiv K (Mu1 K m k) (Mu1 K m k), Δ x = φ x := by
  have hm : 4 ≤ m := four_le_m
  let M := LinearMap.toMatrix Mu1.basis Mu1.basis Δ
  let a₀ : K := M (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨0, by omega⟩)
  let a : Fin m → K := fun i ↦ aSeq Δ x 0 (by omega) a₀ i.1
  let c : Fin k → K := fun s ↦ M (Sum.inl ⟨m - 1, by omega⟩) (Sum.inr ⟨s.1, by omega⟩)
  let b_lo : Fin k → K := fun q ↦
    ((Δ x).f ⟨q.1, by omega⟩ - x.f ⟨q.1, by omega⟩) / x.e ⟨0, by omega⟩
  let b : Fin (2 * k) → K := fun q ↦
    if hq : q.1 < k then b_lo ⟨q.1, hq⟩
    else ((Δ x).f q - a₀ * b_lo ⟨q.1 - k, by omega⟩ * x.e ⟨1, by omega⟩ - a₀ * x.f q) /
      x.e ⟨0, by omega⟩
  have ha0_eq : a ⟨0, by omega⟩ = a₀ := aSeq_zero Δ x 0 (by omega) a₀
  have ha0 : a ⟨0, by omega⟩ ≠ 0 := by rw [ha0_eq]; exact hdiag0
  refine ⟨autEquiv a b c 1 0 ha0 isUnit_one, ?_⟩
  rw [autEquiv_apply]
  refine (Mu1.ext (funext fun j ↦ ?_) (funext fun q ↦ ?_)).symm
  · exact autLinearMap_e_eq_of_aSeq hΔ (by omega) hx0 (fun i hi ↦ by omega) hdiag0
      (by simp) b 1 0 j
  · rw [autLinearMap_f]
    by_cases hqk : q.1 < k
    · simp only [hqk, ↓reduceDIte, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hb : b q = b_lo ⟨q.1, hqk⟩ := dite_eq_left hqk
      rw [hb]
      dsimp [b_lo]
      rw [div_mul_cancel₀ _ hx0, sub_add_cancel]
    · simp only [hqk, ↓reduceDIte, ha0_eq, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
        add_zero]
      have h1_sum : (∑ s : Fin k, (a₀ * (1 : Matrix (Fin k) (Fin k) K) ⟨q.1 - k, by omega⟩ s) *
          x.f ⟨k + s.1, by omega⟩) = a₀ * x.f q := by
        rw [Finset.sum_eq_single ⟨q.1 - k, by omega⟩]
        · simp [show (⟨k + (q.1 - k), by omega⟩ : Fin (2 * k)) = q from Fin.ext (by dsimp; omega)]
        · intro s _ hs; simp [Matrix.one_apply_ne (Ne.symm hs)]
        · simp
      have hbq : b q = ((Δ x).f q - a₀ * b_lo ⟨q.1 - k, by omega⟩ * x.e ⟨1, by omega⟩ -
          a₀ * x.f q) / x.e ⟨0, by omega⟩ := dite_eq_right hqk
      have hbqk : b ⟨q.1 - k, by omega⟩ = b_lo ⟨q.1 - k, by omega⟩ :=
        dite_eq_left (by simp; omega)
      rw [h1_sum, hbq, hbqk, div_mul_cancel₀ _ hx0]
      ring

private theorem exists_equiv_of_eOne_ne_zero [IsAlgClosed K] {Δ : Mu1 K m k →ₗ[K] Mu1 K m k}
    (hΔ : Δ ∈ locAutSubmodule K m k)
    (hdiag1 : LinearMap.toMatrix Mu1.basis Mu1.basis Δ
      (Sum.inl ⟨1, by have := four_le_m (m := m); omega⟩)
      (Sum.inl ⟨1, by have := four_le_m (m := m); omega⟩) ≠ 0)
    (h1 : IsUnit (locBlock22₁ (LinearMap.toMatrix Mu1.basis Mu1.basis Δ)))
    {x : Mu1 K m k} (hx0 : x.e ⟨0, by have := four_le_m (m := m); omega⟩ = 0)
    (hx1 : x.e ⟨1, by have := four_le_m (m := m); omega⟩ ≠ 0) :
    ∃ φ : RightLeibnizEquiv K (Mu1 K m k) (Mu1 K m k), Δ x = φ x := by
  have hm : 4 ≤ m := four_le_m
  let M := LinearMap.toMatrix Mu1.basis Mu1.basis Δ
  obtain ⟨a₀, ha₀_sq⟩ := IsAlgClosed.exists_pow_nat_eq
    (M (Sum.inl ⟨1, by omega⟩) (Sum.inl ⟨1, by omega⟩)) (n := 2) (by omega)
  have ha₀ : a₀ ≠ 0 := fun h ↦ by
    rw [h, zero_pow (by omega)] at ha₀_sq; exact hdiag1 ha₀_sq.symm
  let a : Fin m → K := fun i ↦ aSeq Δ x 1 (by omega) a₀ i.1
  let c : Fin k → K := fun s ↦ M (Sum.inl ⟨m - 1, by omega⟩) (Sum.inr ⟨s.1, by omega⟩)
  let b : Fin (2 * k) → K := fun s ↦
    if hs : s.1 < k then
      (M (Sum.inr ⟨k + s.1, by omega⟩) (Sum.inl ⟨1, by omega⟩) * x.e ⟨1, by omega⟩ +
        ∑ t : Fin k, (locBlock22₃ M ⟨s.1, hs⟩ t - a₀ * locBlock22₁ M ⟨s.1, hs⟩ t) *
          x.f ⟨k + t.1, by omega⟩) / (a₀ * x.e ⟨1, by omega⟩)
    else 0
  have ha0_eq : a ⟨0, by omega⟩ = a₀ := aSeq_zero Δ x 1 (by omega) a₀
  have ha0 : a ⟨0, by omega⟩ ≠ 0 := by rw [ha0_eq]; exact ha₀
  refine ⟨autEquiv a b c (locBlock22₁ M) (locBlock22₂ M) ha0 h1, ?_⟩
  rw [autEquiv_apply]
  refine (Mu1.ext (funext fun j ↦ ?_) (funext fun q ↦ ?_)).symm
  · exact autLinearMap_e_eq_of_aSeq hΔ (by omega) hx1
      (fun i hi ↦ by rw [show i = ⟨0, by omega⟩ from Fin.ext (by dsimp; omega), hx0])
      ha₀ ha₀_sq b (locBlock22₁ M) (locBlock22₂ M) j
  · rw [autLinearMap_f]
    by_cases hqk : q.1 < k
    · simp only [hqk, ↓reduceDIte, hx0, mul_zero, zero_add]
      have hf_eq := eval_f_lt_of_form hΔ x ⟨q.1, hqk⟩
      rw [hx0, mul_zero, zero_add] at hf_eq
      simpa [Matrix.mulVec, dotProduct] using hf_eq.symm
    · simp only [hqk, ↓reduceDIte, hx0, ha0_eq, mul_zero, zero_add]
      have hden : a₀ * x.e ⟨1, by omega⟩ ≠ 0 := mul_ne_zero ha₀ hx1
      have hbq : b ⟨q.1 - k, by omega⟩ =
          (M (Sum.inr ⟨k + (q.1 - k), by omega⟩) (Sum.inl ⟨1, by omega⟩) * x.e ⟨1, by omega⟩ +
            ∑ t : Fin k, (locBlock22₃ M ⟨q.1 - k, by omega⟩ t -
                a₀ * locBlock22₁ M ⟨q.1 - k, by omega⟩ t) * x.f ⟨k + t.1, by omega⟩) /
            (a₀ * x.e ⟨1, by omega⟩) :=
        dite_eq_left (by simp; omega)
      have hmul : a₀ * b ⟨q.1 - k, by omega⟩ * x.e ⟨1, by omega⟩ =
          b ⟨q.1 - k, by omega⟩ * (a₀ * x.e ⟨1, by omega⟩) := by ring
      rw [hmul, hbq, div_mul_cancel₀ _ hden]
      have hf_eq := eval_f_ge_of_form hΔ x ⟨q.1 - k, by omega⟩
      rw [show (⟨k + (q.1 - k), by omega⟩ : Fin (2 * k)) = q from Fin.ext (by dsimp; omega),
        hx0, mul_zero, zero_add] at hf_eq
      rw [hf_eq]
      simp only [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
      rw [show (⟨k + (q.1 - k), by omega⟩ : Fin (2 * k)) = q from Fin.ext (by dsimp; omega)]
      have hcancel : (∑ s : Fin k, (a₀ * locBlock22₁ M ⟨q.1 - k, by omega⟩ s) *
          x.f ⟨k + s.1, by omega⟩) =
          ∑ t : Fin k, a₀ * locBlock22₁ M ⟨q.1 - k, by omega⟩ t * x.f ⟨k + t.1, by omega⟩ := rfl
      rw [hcancel]
      ring

/-- Sufficiency direction of the local automorphism characterization over an algebraically closed
field `K`. -/
theorem isLocalAutomorphism_mpr_of_isAlgClosed [IsAlgClosed K]
    {Δ : Mu1 K m k →ₗ[K] Mu1 K m k} (hΔ : Δ ∈ locAutSubmodule K m k)
    (hbij : Function.Bijective Δ) :
    IsLocalAutomorphism K (Mu1 K m k) Δ := by
  have hm : 4 ≤ m := four_le_m
  let M := LinearMap.toMatrix Mu1.basis Mu1.basis Δ
  obtain ⟨hdiag, h1, h3⟩ := (bijective_iff_diag_isUnit hΔ).mp hbij
  intro x
  by_cases hex : ∃ i : Fin m, x.e i ≠ 0
  · let P : ℕ → Prop := fun r ↦ ∃ h : r < m, x.e ⟨r, h⟩ ≠ 0
    have hP : ∃ r : ℕ, P r := let ⟨i, hi⟩ := hex; ⟨i.1, i.2, hi⟩
    classical
    let r : ℕ := Nat.find hP
    obtain ⟨hr, hxr⟩ := Nat.find_spec hP
    have hx_lt : ∀ i : Fin m, i.1 < r → x.e i = 0 := fun i hi ↦ by
      by_contra hne; exact Nat.find_min hP hi ⟨i.2, hne⟩
    by_cases hr0 : r = 0
    · have hxr0 : x.e ⟨0, by omega⟩ ≠ 0 := by
        rwa [← show (⟨r, hr⟩ : Fin m) = ⟨0, by omega⟩ from Fin.ext (by dsimp; exact hr0)]
      exact exists_equiv_of_eZero_ne_zero hΔ (hdiag ⟨0, by omega⟩) hxr0
    · by_cases hr1 : r = 1
      · have hxr1 : x.e ⟨1, by omega⟩ ≠ 0 := by
          rwa [← show (⟨r, hr⟩ : Fin m) = ⟨1, by omega⟩ from Fin.ext (by dsimp; exact hr1)]
        exact exists_equiv_of_eOne_ne_zero hΔ (hdiag ⟨1, by omega⟩) h1
          (hx_lt ⟨0, by omega⟩ (by simp; omega)) hxr1
      · obtain ⟨a₀, ha₀_sq⟩ := IsAlgClosed.exists_pow_nat_eq
          (M (Sum.inl ⟨r, hr⟩) (Sum.inl ⟨r, hr⟩)) (n := r + 1) (Nat.succ_pos r)
        have ha₀ : a₀ ≠ 0 := fun h ↦ by
          rw [h, zero_pow (Nat.succ_ne_zero r)] at ha₀_sq
          exact hdiag ⟨r, hr⟩ ha₀_sq.symm
        obtain ⟨d₁, d₂, hd₁, hd_eq⟩ := exists_d_of_e01_zero hΔ h1 h3
          (hx_lt ⟨0, by omega⟩ (by simp; omega)) (hx_lt ⟨1, by omega⟩ (by simp; omega)) ha₀
        let a : Fin m → K := fun i ↦ aSeq Δ x r hr a₀ i.1
        let c : Fin k → K := fun s ↦ M (Sum.inl ⟨m - 1, by omega⟩) (Sum.inr ⟨s.1, by omega⟩)
        have ha0_eq : a ⟨0, by omega⟩ = a₀ := aSeq_zero Δ x r hr a₀
        have ha0 : a ⟨0, by omega⟩ ≠ 0 := by rw [ha0_eq]; exact ha₀
        refine ⟨autEquiv a 0 c d₁ d₂ ha0 hd₁, ?_⟩
        rw [autEquiv_apply]
        refine (Mu1.ext (funext fun j ↦ ?_) (funext fun q ↦ ?_)).symm
        · exact autLinearMap_e_eq_of_aSeq hΔ hr hxr hx_lt ha₀ ha₀_sq 0 d₁ d₂ j
        · exact hd_eq a 0 c ha0_eq q
  · have hxe0 : ∀ i : Fin m, x.e i = 0 := fun i ↦ by by_contra hne; exact hex ⟨i, hne⟩
    obtain ⟨d₁, d₂, hd₁, hd_eq⟩ := exists_d_of_e01_zero hΔ h1 h3
      (hxe0 ⟨0, by omega⟩) (hxe0 ⟨1, by omega⟩) (one_ne_zero : (1 : K) ≠ 0)
    let a : Fin m → K := fun i ↦ if i.1 = 0 then 1 else 0
    let c : Fin k → K := fun s ↦ M (Sum.inl ⟨m - 1, by omega⟩) (Sum.inr ⟨s.1, by omega⟩)
    have ha0_eq : a ⟨0, by omega⟩ = 1 := ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)
    have ha0 : a ⟨0, by omega⟩ ≠ 0 := by rw [ha0_eq]; exact one_ne_zero
    refine ⟨autEquiv a 0 c d₁ d₂ ha0 hd₁, ?_⟩
    rw [autEquiv_apply]
    refine (Mu1.ext (funext fun j ↦ ?_) (funext fun q ↦ ?_)).symm
    · rw [autLinearMap_e, eval_e_of_form hΔ]
      have hl : (∑ i : Fin m, (if i.1 ≤ j.1 then a ⟨0, by omega⟩ ^ i.1 *
          a ⟨j.1 - i.1, by omega⟩ else 0) * x.e i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hxe0 i, mul_zero]
      have hrhs : (∑ i : Fin m, if i.1 ≤ j.1 then M (Sum.inl j) (Sum.inl i) * x.e i else 0) =
          0 := Finset.sum_eq_zero fun i _ ↦ by rw [hxe0 i, mul_zero, ite_self]
      rw [hl, hrhs, zero_add, zero_add]
      split_ifs with hjm
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp [c, M, show (⟨m - 1, by omega⟩ : Fin m) = j from Fin.ext hjm.symm]
      · rfl
    · exact hd_eq a 0 c ha0_eq q

/-- Full characterization of local automorphisms of `Mu1 K m k` over an algebraically closed
field `K`. -/
theorem isLocalAutomorphism_iff_of_isAlgClosed [IsAlgClosed K]
    {Δ : Mu1 K m k →ₗ[K] Mu1 K m k} :
    IsLocalAutomorphism K (Mu1 K m k) Δ ↔
      Δ ∈ locAutSubmodule K m k ∧ Function.Bijective Δ :=
  ⟨isLocalAutomorphism_mp, fun ⟨hmem, hbij⟩ ↦ isLocalAutomorphism_mpr_of_isAlgClosed hmem hbij⟩

end LocalAut

/-! ### Counterexamples, proper local automorphism, span, and dimension -/

section CounterexamplesAndExamples

variable {K : Type u} {m k : ℕ}

/-- The zero operator lies in `locAutSubmodule K m k` over any field `K`, yet is not a local
automorphism. -/
theorem thm4_1_zero_counterexample [Field K] [Fact (4 ≤ m)] :
    (0 : Mu1 K m k →ₗ[K] Mu1 K m k) ∈ locAutSubmodule K m k ∧
      ¬ IsLocalAutomorphism K (Mu1 K m k) 0 := by
  have hm : 4 ≤ m := Fact.out
  refine ⟨Submodule.zero_mem _, fun hloc ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := hloc (eVec ⟨0, by omega⟩)
  have hzero : eVec (R := K) (m := m) (k := k) ⟨0, by omega⟩ = 0 :=
    φ.injective (hφ.symm.trans (map_zero φ).symm)
  have h1 := congrFun (congrArg Mu1.e hzero) ⟨0, by omega⟩
  simp at h1

/-- Over `ℝ`, the diagonal operator flipping the sign of `e₁` lies in `locAutSubmodule ℝ m k`
and is bijective, yet is not a local automorphism because `-1` has no real square root. -/
theorem thm4_1_real_counterexample [Fact (4 ≤ m)] :
    ∃ Δ : Mu1 ℝ m k →ₗ[ℝ] Mu1 ℝ m k,
      Δ ∈ locAutSubmodule ℝ m k ∧ Function.Bijective Δ ∧
        ¬ IsLocalAutomorphism ℝ (Mu1 ℝ m k) Δ := by
  have hm : 4 ≤ m := Fact.out
  let Δ : Mu1 ℝ m k →ₗ[ℝ] Mu1 ℝ m k :=
    { toFun := fun x ↦ { e := fun i ↦ if i.1 = 1 then -x.e i else x.e i, f := x.f }
      map_add' := fun x y ↦ by
        ext i <;> simp only [add_e, add_f, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun r x ↦ by
        ext i <;> simp only [RingHom.id_apply, smul_e, smul_f, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> ring }
  have hmem : Δ ∈ locAutSubmodule ℝ m k := by
    rw [mem_locAutSubmodule_iff, isLocAutMatrixForm_iff]
    have hmat : ∀ j i : Fin m, LinearMap.toMatrix Mu1.basis Mu1.basis Δ (Sum.inl j) (Sum.inl i) =
        if j = i then (if i.1 = 1 then -1 else 1) else 0 := fun j i ↦ by
      rw [LinearMap.toMatrix_apply, basis_inl, basis_repr_inl]
      dsimp [Δ]
      by_cases hji : j = i <;> simp [hji]
    refine ⟨fun j i hij ↦ ?_, fun r i hi ↦ ?_, fun r hr ↦ ?_, fun j s hjs ↦ ?_,
      fun r s hr hs ↦ ?_⟩
    · rw [hmat, ite_eq_right_iff.mpr (fun h ↦ by subst h; omega)]
    · rw [LinearMap.toMatrix_apply, basis_inl, basis_repr_inr]; rfl
    · rw [LinearMap.toMatrix_apply, basis_inl, basis_repr_inr]; rfl
    · rw [LinearMap.toMatrix_apply, basis_inr, basis_repr_inl]; simp [Δ]
    · rw [LinearMap.toMatrix_apply, basis_inr, basis_repr_inr]
      simp [Δ, show s ≠ r from fun h ↦ by subst h; omega]
  have hinv : Function.Involutive Δ := fun x ↦ by
    ext i
    · dsimp [Δ]; split_ifs <;> simp
    · rfl
  refine ⟨Δ, hmem, hinv.bijective, fun hloc ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := hloc (eVec ⟨1, by omega⟩)
  obtain ⟨a, b, c, d₁, d₂, _, _, hmat⟩ := exists_autMatrix_of_equiv φ
  have h1 : (Δ (eVec ⟨1, by omega⟩)).e ⟨1, by omega⟩ = -1 := by dsimp [Δ]; simp
  have h2 : (φ (eVec ⟨1, by omega⟩)).e ⟨1, by omega⟩ = a ⟨0, by omega⟩ ^ 2 := by
    have he := congrFun (congrFun hmat (Sum.inl ⟨1, by omega⟩)) (Sum.inl ⟨1, by omega⟩)
    rw [LinearMap.toMatrix_apply, basis_inl, basis_repr_inl, autMatrix_inl_inl,
      ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)] at he
    simpa [pow_two] using he
  have hsq : a ⟨0, by omega⟩ ^ 2 = -1 := by
    have hc := congrFun (congrArg Mu1.e hφ) ⟨1, by omega⟩
    linarith
  nlinarith [sq_nonneg (a ⟨0, by omega⟩)]

/-- Explicit proper local automorphism `x ↦ x + x.e 1 • e_{m - 1}` of `Mu1 K m k`. -/
def properExampleMap [CommRing K] [Fact (4 ≤ m)] : Mu1 K m k →ₗ[K] Mu1 K m k where
  toFun x := x + x.e ⟨1, by have : 4 ≤ m := Fact.out; omega⟩ •
    eVec ⟨m - 1, by have : 4 ≤ m := Fact.out; omega⟩
  map_add' x y := by
    ext i
    · simp only [add_e, Pi.add_apply, smul_e, Pi.smul_apply, smul_eq_mul]; ring
    · simp
  map_smul' r x := by
    ext i
    · simp only [RingHom.id_apply, smul_e, add_e, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · simp

/-- Definitional unfolding of `properExampleMap`. -/
theorem properExampleMap_def [CommRing K] [Fact (4 ≤ m)] :
    (properExampleMap : Mu1 K m k →ₗ[K] Mu1 K m k) =
      { toFun := fun x ↦ x + x.e ⟨1, by have : 4 ≤ m := Fact.out; omega⟩ •
          eVec ⟨m - 1, by have : 4 ≤ m := Fact.out; omega⟩
        map_add' := fun x y ↦ by
          ext i
          · simp only [add_e, Pi.add_apply, smul_e, Pi.smul_apply, smul_eq_mul]; ring
          · simp
        map_smul' := fun r x ↦ by
          ext i
          · simp only [RingHom.id_apply, smul_e, add_e, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
          · simp } := by
  unfold properExampleMap; rfl

@[simp] theorem properExampleMap_apply [CommRing K] [Fact (4 ≤ m)] (x : Mu1 K m k) :
    properExampleMap x =
      x + x.e ⟨1, by have : 4 ≤ m := Fact.out; omega⟩ •
        eVec ⟨m - 1, by have : 4 ≤ m := Fact.out; omega⟩ := by
  unfold properExampleMap; rfl

private theorem autLinearMap_shear_eq [Field K] [Fact (4 ≤ m)] (a : Fin m → K)
    (ha0 : a ⟨0, by have : 4 ≤ m := Fact.out; omega⟩ = 1) (x : Mu1 K m k)
    (hm1 : (∑ i ∈ Finset.univ.erase ⟨m - 1, by have : 4 ≤ m := Fact.out; omega⟩,
      (if i.1 ≤ m - 1 then a ⟨m - 1 - i.1, by omega⟩ else 0) * x.e i) =
      x.e ⟨1, by have : 4 ≤ m := Fact.out; omega⟩)
    (hlt : ∀ j : Fin m, j.1 < m - 1 →
      (∑ i ∈ Finset.univ.erase j,
        (if i.1 ≤ j.1 then a ⟨j.1 - i.1, by omega⟩ else 0) * x.e i) = 0) :
    autLinearMap a 0 0 1 0 x = properExampleMap x := by
  have hm : 4 ≤ m := Fact.out
  rw [properExampleMap_apply]
  ext j
  · rw [autLinearMap_e, add_e, smul_e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, eVec_e]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, ite_self, add_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hj_term : (if j.1 ≤ j.1 then a ⟨0, by omega⟩ ^ j.1 *
        a ⟨j.1 - j.1, by omega⟩ else 0) * x.e j = x.e j := by simp [ha0]
    have hsum_eq : (∑ i ∈ Finset.univ.erase j, (if i.1 ≤ j.1 then a ⟨0, by omega⟩ ^ i.1 *
        a ⟨j.1 - i.1, by omega⟩ else 0) * x.e i) =
        ∑ i ∈ Finset.univ.erase j,
          (if i.1 ≤ j.1 then a ⟨j.1 - i.1, by omega⟩ else 0) * x.e i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [ha0]
    rw [hj_term, hsum_eq]
    by_cases hjm : j.1 = m - 1
    · have hm_lt : m - 1 < m := by omega
      have hj_eq : j = ⟨m - 1, hm_lt⟩ := Fin.ext hjm
      rw [hj_eq, Pi.single_eq_same, mul_one, hm1]
    · rw [hlt j (by have := j.2; omega), Pi.single_eq_of_ne (by simp [Fin.ext_iff, hjm]),
        mul_zero, add_zero]
  · rw [autLinearMap_f, add_f, smul_f, Pi.add_apply, Pi.smul_apply, eVec_f, Pi.zero_apply,
      smul_zero, add_zero]
    split_ifs with hj
    · simp [Matrix.one_apply, eq_comm]
    · simp only [Pi.zero_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
        ha0, one_mul]
      rw [Finset.sum_eq_single ⟨j.1 - k, by omega⟩]
      · simp [show (⟨k + (j.1 - k), by omega⟩ : Fin (2 * k)) = j from Fin.ext (by dsimp; omega)]
      · intro s _ hs; simp [Matrix.one_apply_ne (Ne.symm hs)]
      · simp

/-- `properExampleMap` is a proper local automorphism of `Mu1 K m k` over any field `K`. -/
theorem properExampleMap_isProperLocalAut [Field K] [Fact (4 ≤ m)] :
    IsProperLocalAutomorphism K (Mu1 K m k)
      (properExampleMap (K := K) (m := m) (k := k)) := by
  have hm : 4 ≤ m := Fact.out
  rw [isProperLocalAutomorphism_iff]
  refine ⟨fun x ↦ ?_, ?_⟩
  · by_cases hx0 : x.e ⟨0, by omega⟩ = 0
    · let a₁ : Fin m → K := fun i ↦ if i.1 = 0 then 1 else if i.1 = m - 2 then 1 else 0
      have ha₁ : a₁ ⟨0, by omega⟩ ≠ 0 := by simp [a₁]
      have ha₁0 : a₁ ⟨0, by omega⟩ = 1 := by simp [a₁]
      refine ⟨autEquiv a₁ 0 0 1 0 ha₁ isUnit_one, ?_⟩
      rw [autEquiv_apply]
      refine (autLinearMap_shear_eq a₁ ha₁0 x ?_ ?_).symm
      · have h1_mem : (⟨1, by omega⟩ : Fin m) ∈ Finset.univ.erase ⟨m - 1, by omega⟩ :=
          Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff]; omega, Finset.mem_univ _⟩
        rw [Finset.sum_eq_single ⟨1, by omega⟩]
        · simp [a₁, show 1 ≤ m - 1 by omega, show m - 1 - 1 = m - 2 by omega,
            show m - 2 ≠ 0 by omega]
        · intro i hi hne
          by_cases hi0 : i.1 = 0
          · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, hx0, mul_zero]
          · by_cases hij : i.1 ≤ m - 1
            · have hne' : i.1 ≠ m - 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
              have hi1 : i.1 ≠ 1 := fun h ↦ hne (Fin.ext h)
              have hsub : m - 1 - i.1 ≠ 0 ∧ m - 1 - i.1 ≠ m - 2 := by omega
              simp [hij, a₁, hsub.1, hsub.2]
            · simp [hij]
        · intro hnot; exact absurd h1_mem hnot
      · intro j hj
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        by_cases hij : i.1 ≤ j.1
        · have hne : i.1 ≠ j.1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
          by_cases hi0 : i.1 = 0
          · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, hx0, mul_zero]
          · have hsub : j.1 - i.1 ≠ 0 ∧ j.1 - i.1 ≠ m - 2 := by omega
            simp [hij, a₁, hsub.1, hsub.2]
        · simp [hij]
    · let β : K := x.e ⟨1, by omega⟩ / x.e ⟨0, by omega⟩
      let a₂ : Fin m → K := fun i ↦ if i.1 = 0 then 1 else if i.1 = m - 1 then β else 0
      have ha₂ : a₂ ⟨0, by omega⟩ ≠ 0 := by simp [a₂]
      have ha₂0 : a₂ ⟨0, by omega⟩ = 1 := by simp [a₂]
      refine ⟨autEquiv a₂ 0 0 1 0 ha₂ isUnit_one, ?_⟩
      rw [autEquiv_apply]
      refine (autLinearMap_shear_eq a₂ ha₂0 x ?_ ?_).symm
      · have h0_mem : (⟨0, by omega⟩ : Fin m) ∈ Finset.univ.erase ⟨m - 1, by omega⟩ :=
          Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff]; omega, Finset.mem_univ _⟩
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp [a₂, show m - 1 ≠ 0 by omega, β, div_mul_cancel₀ _ hx0]
        · intro i hi hne
          by_cases hij : i.1 ≤ m - 1
          · have hne' : i.1 ≠ m - 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
            have hi0 : i.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
            have hsub : m - 1 - i.1 ≠ 0 ∧ m - 1 - i.1 ≠ m - 1 := by omega
            simp [hij, a₂, hsub.1, hsub.2]
          · simp [hij]
        · intro hnot; exact absurd h0_mem hnot
      · intro j hj
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        by_cases hij : i.1 ≤ j.1
        · have hne : i.1 ≠ j.1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
          have hsub : j.1 - i.1 ≠ 0 ∧ j.1 - i.1 ≠ m - 1 := by omega
          simp [hij, a₂, hsub.1, hsub.2]
        · simp [hij]
  · rintro ⟨φ, hφ⟩
    have h0 : φ (eVec ⟨0, by omega⟩) = eVec ⟨0, by omega⟩ := by
      have h := LinearMap.congr_fun hφ (eVec ⟨0, by omega⟩)
      change φ (eVec ⟨0, by omega⟩) = properExampleMap (eVec ⟨0, by omega⟩) at h
      simpa [properExampleMap_apply, eVec_e, Pi.single_apply] using h
    have h1 : φ (eVec ⟨1, by omega⟩) = eVec ⟨1, by omega⟩ := by
      have hbr := bracket_eVec_eZero (R := K) (m := m) (k := k) (i := 0) (by omega)
      rw [← hbr, φ.map_lie, h0, hbr]
    have h1' : φ (eVec ⟨1, by omega⟩) = eVec ⟨1, by omega⟩ + eVec ⟨m - 1, by omega⟩ := by
      have h := LinearMap.congr_fun hφ (eVec ⟨1, by omega⟩)
      change φ (eVec ⟨1, by omega⟩) = properExampleMap (eVec ⟨1, by omega⟩) at h
      simpa [properExampleMap_apply, eVec_e, Pi.single_apply] using h
    have hm_eq := congrFun (congrArg Mu1.e (h1.symm.trans h1')) ⟨m - 1, by omega⟩
    simp only [add_e, Pi.add_apply, eVec_e, Pi.single_apply, Fin.ext_iff] at hm_eq
    simp [show m - 1 ≠ 1 by omega] at hm_eq

/-- Over an algebraically closed field `K`, the linear span of local automorphisms of `Mu1 K m k`
equals `locAutSubmodule K m k`. -/
theorem span_isLocalAutomorphism_eq_locAutSubmodule [Field K] [IsAlgClosed K] [Fact (4 ≤ m)] :
    Submodule.span K {Δ : Mu1 K m k →ₗ[K] Mu1 K m k | IsLocalAutomorphism K (Mu1 K m k) Δ} =
      locAutSubmodule K m k := by
  refine le_antisymm (Submodule.span_le.mpr fun Δ hΔ ↦ (isLocalAutomorphism_mp hΔ).1) ?_
  intro Δ hΔ
  let M := LinearMap.toMatrix Mu1.basis Mu1.basis Δ
  let p : Polynomial K := M.charpoly
  have hp_ne : p ≠ 0 := (Matrix.charpoly_monic M).ne_zero
  let q : Polynomial K := Polynomial.C 1 + Polynomial.X * p
  have hq_natDeg : 1 ≤ q.natDegree := by
    dsimp [q]; rw [Polynomial.natDegree_C_add, Polynomial.natDegree_X_mul hp_ne]; omega
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q
    (ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hq_natDeg))
  have hroot : 1 + c * p.eval c = 0 := by simpa [q] using hc
  have hmul : c * p.eval c = -1 := eq_neg_of_add_eq_zero_right hroot
  have hc0 : c ≠ 0 := fun h ↦ by
    rw [h, zero_mul] at hmul; exact zero_ne_one (by linear_combination -hmul)
  have hpeval : p.eval c ≠ 0 := fun h ↦ by
    rw [h, mul_zero] at hmul; exact zero_ne_one (by linear_combination -hmul)
  have hsc : Matrix.scalar (Fin m ⊕ Fin (2 * k)) c =
      c • (1 : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) K) := by
    ext i j; simp [Matrix.scalar_apply, Matrix.diagonal, Matrix.one_apply]
  have hdet_ne : (c • (1 : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) K) - M).det ≠
      0 := by
    rw [← hsc, ← Matrix.eval_charpoly]; exact hpeval
  have hunit_mat :
      IsUnit (M - c • (1 : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) K)) := by
    rw [← neg_sub (c • (1 : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) K)) M]
    exact (Matrix.isUnit_iff_isUnit_det _ |>.mpr (Ne.isUnit hdet_ne)).neg
  let idL : Mu1 K m k →ₗ[K] Mu1 K m k := LinearMap.id
  have hsub_bij : Function.Bijective (Δ - c • idL) := by
    have hmat_sub : LinearMap.toMatrix Mu1.basis Mu1.basis (Δ - c • idL) =
        M - c • (1 : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) K) := by
      simp [M, idL, map_sub, map_smul]
    have hunit_lin : IsUnit (Δ - c • idL) := by
      rw [← MulEquiv.isUnit_map (LinearMap.toMatrixAlgEquiv Mu1.basis)]
      change IsUnit (LinearMap.toMatrix Mu1.basis Mu1.basis (Δ - c • idL))
      rw [hmat_sub]; exact hunit_mat
    exact (Module.End.isUnit_iff _).mp hunit_lin
  have hsmul_bij : Function.Bijective (c • idL) := by
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨c⁻¹ • y, ?_⟩⟩
    · simp only [LinearMap.smul_apply, idL, LinearMap.id_apply] at hxy
      exact smul_right_injective (Mu1 K m k) hc0 hxy
    · simp [idL, smul_smul, inv_mul_cancel₀ hc0]
  have hloc1 := isLocalAutomorphism_mpr_of_isAlgClosed
    (Submodule.sub_mem _ hΔ (Submodule.smul_mem _ c id_mem_locAutSubmodule)) hsub_bij
  have hloc2 := isLocalAutomorphism_mpr_of_isAlgClosed
    (Submodule.smul_mem _ c id_mem_locAutSubmodule) hsmul_bij
  rw [← sub_add_cancel Δ (c • idL)]
  exact Submodule.add_mem _ (Submodule.subset_span hloc1) (Submodule.subset_span hloc2)

private abbrev LocAutParam (K : Type u) (m k : ℕ) : Type u :=
  ((Σ j : Fin m, Fin (j.1 + 1)) → K) × (Fin (2 * k) → K) × (Fin k → K) ×
    (Fin k → K) × Matrix (Fin k) (Fin k) K × Matrix (Fin k) (Fin k) K ×
    Matrix (Fin k) (Fin k) K

private noncomputable def locAutParamEquiv [Field K] [Fact (4 ≤ m)] :
    locAutSubmodule K m k ≃ₗ[K] LocAutParam K m k where
  toFun Δ :=
    let M := LinearMap.toMatrix Mu1.basis Mu1.basis Δ.1
    ((fun p ↦ M (Sum.inl p.1) (Sum.inl ⟨p.2.1, by have := p.2.2; omega⟩)),
     (fun r ↦ M (Sum.inr r) (Sum.inl ⟨0, by have := four_le_m (m := m); omega⟩)),
     (fun r ↦ M (Sum.inr ⟨k + r.1, by omega⟩)
       (Sum.inl ⟨1, by have := four_le_m (m := m); omega⟩)),
     (fun s ↦ M (Sum.inl ⟨m - 1, by have := four_le_m (m := m); omega⟩)
       (Sum.inr ⟨s.1, by omega⟩)),
     locBlock22₁ M, locBlock22₂ M, locBlock22₃ M)
  map_add' _ _ := by ext <;> simp [map_add]
  map_smul' _ _ := by ext <;> simp [map_smul]
  invFun p :=
    let hm : 4 ≤ m := four_le_m
    let M : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) K :=
      Matrix.fromBlocks
        (Matrix.of fun j i ↦ if hij : i ≤ j then p.1 ⟨j, ⟨i.1, by omega⟩⟩ else 0)
        (Matrix.of fun j s ↦ if hs : j.1 = m - 1 ∧ s.1 < k then p.2.2.2.1 ⟨s.1, hs.2⟩ else 0)
        (Matrix.of fun r i ↦
          if i.1 = 0 then p.2.1 r
          else if hr : i.1 = 1 ∧ k ≤ r.1 then p.2.2.1 ⟨r.1 - k, by omega⟩
          else 0)
        (Matrix.of fun r s ↦
          if hr : r.1 < k then
            if hs : s.1 < k then p.2.2.2.2.1 ⟨r.1, hr⟩ ⟨s.1, hs⟩ else 0
          else if hs : s.1 < k then p.2.2.2.2.2.1 ⟨r.1 - k, by omega⟩ ⟨s.1, hs⟩
          else p.2.2.2.2.2.2 ⟨r.1 - k, by omega⟩ ⟨s.1 - k, by omega⟩)
    ⟨Matrix.toLin Mu1.basis Mu1.basis M, by
      rw [mem_locAutSubmodule_iff, LinearMap.toMatrix_toLin, isLocAutMatrixForm_iff]
      refine ⟨fun j i hij ↦ ?_, fun r i hi ↦ ?_, fun r hr ↦ ?_, fun j s hjs ↦ ?_,
        fun r s hr hs ↦ ?_⟩
      · simp [M, not_le_of_gt (Fin.lt_def.mpr hij)]
      · simp [M, show i.1 ≠ 0 by omega, show ¬ (i.1 = 1 ∧ k ≤ r.1) by omega]
      · simp [M, show ¬ k ≤ r.1 by omega]
      · simp [M, hjs]
      · simp [M, hr, show ¬ s.1 < k by omega]⟩
  left_inv Δ := by
    ext1
    apply (LinearMap.toMatrix Mu1.basis Mu1.basis).injective
    rw [LinearMap.toMatrix_toLin]
    have hΔ := Δ.2
    rw [mem_locAutSubmodule_iff, isLocAutMatrixForm_iff] at hΔ
    ext u v
    cases u with
    | inl j =>
      cases v with
      | inl i =>
        by_cases hij : i ≤ j
        · simp [hij]
        · simp [hij, hΔ.1 j i (by exact Fin.lt_def.mp (lt_of_not_ge hij))]
      | inr s =>
        by_cases hjs : j.1 = m - 1 ∧ s.1 < k
        · simp [hjs, show (⟨m - 1, by have := four_le_m (m := m); omega⟩ : Fin m) = j from
            Fin.ext hjs.1.symm]
        · simp [hjs, hΔ.2.2.2.1 j s hjs]
    | inr r =>
      cases v with
      | inl i =>
        by_cases hi0 : i.1 = 0
        · simp [hi0, show (⟨0, by have := four_le_m (m := m); omega⟩ : Fin m) = i from
            Fin.ext hi0.symm]
        · by_cases hi1 : i.1 = 1 ∧ k ≤ r.1
          · simp [hi1,
              show (⟨1, by have := four_le_m (m := m); omega⟩ : Fin m) = i from
                Fin.ext hi1.1.symm]
          · simp only [Matrix.fromBlocks_apply₂₁, Matrix.of_apply, hi0, ↓reduceIte, hi1,
              ↓reduceDIte]
            by_cases hi2 : 2 ≤ i.1
            · exact (hΔ.2.1 r i hi2).symm
            · rw [show i = ⟨1, by have := four_le_m (m := m); omega⟩ from
                  Fin.ext (by dsimp; omega)]
              exact (hΔ.2.2.1 r (by omega)).symm
      | inr s =>
        by_cases hr : r.1 < k <;> by_cases hs : s.1 < k
        · simp [hr, hs]
        · simp [hr, hs, hΔ.2.2.2.2 r s hr (by omega)]
        · simp [hr, hs, show (⟨k + (r.1 - k), by omega⟩ : Fin (2 * k)) = r from
            Fin.ext (by dsimp; omega)]
        · simp [hr, hs,
            show (⟨k + (r.1 - k), by omega⟩ : Fin (2 * k)) = r from Fin.ext (by dsimp; omega),
            show (⟨k + (s.1 - k), by omega⟩ : Fin (2 * k)) = s from Fin.ext (by dsimp; omega)]
  right_inv p := by
    rcases p with ⟨a, b₀, b₁, c, d₁, d₂, d₃⟩
    refine Prod.ext (funext fun x ↦ ?_) (Prod.ext (funext fun r ↦ ?_)
      (Prod.ext (funext fun r ↦ ?_) (Prod.ext (funext fun s ↦ ?_)
        (Prod.ext (Matrix.ext fun r s ↦ ?_) (Prod.ext (Matrix.ext fun r s ↦ ?_)
          (Matrix.ext fun r s ↦ ?_))))))
    · dsimp only
      rw [LinearMap.toMatrix_toLin, Matrix.fromBlocks_apply₁₁, Matrix.of_apply,
        dite_eq_left (Fin.le_def.mpr (Nat.lt_succ_iff.mp x.2.2))]
    · simp [LinearMap.toMatrix_toLin]
    · simp [LinearMap.toMatrix_toLin]
    · simp [LinearMap.toMatrix_toLin, s.2]
    · simp [LinearMap.toMatrix_toLin, r.2, s.2]
    · simp [LinearMap.toMatrix_toLin, s.2, show ¬ k + r.1 < k by omega]
    · simp [LinearMap.toMatrix_toLin, show ¬ k + r.1 < k by omega, show ¬ k + s.1 < k by omega]

/-- Dimension of the local-automorphism submodule `locAutSubmodule K m k`. -/
theorem finrank_locAutSubmodule [Field K] [Fact (4 ≤ m)] :
    Module.finrank K (locAutSubmodule K m k) = m * (m + 1) / 2 + 4 * k + 3 * k ^ 2 := by
  rw [(locAutParamEquiv (K := K) (m := m) (k := k)).finrank_eq]
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_prod, Module.finrank_prod]
  rw [Module.finrank_pi, Module.finrank_pi, Module.finrank_pi, Module.finrank_matrix]
  simp only [Fintype.card_sigma, Fintype.card_fin, Module.finrank_self, mul_one]
  have hsum : (∑ j : Fin m, (j.1 + 1)) = m * (m + 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ j + 1) m,
      ← add_zero (∑ j ∈ Finset.range m, (j + 1)),
      ← Finset.sum_range_succ' (fun j ↦ j) m, Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]
  rw [hsum]
  ring

/-- Polynomial identity matching `2 * dim LocAut(μ₁) = n² + 10k² - 4kn + n + 6k` with
`n = m + 2k`. -/
theorem two_mul_finrank_locAutSubmodule [Field K] [Fact (4 ≤ m)] :
    2 * Module.finrank K (locAutSubmodule K m k) + 4 * k * (m + 2 * k) =
      (m + 2 * k) ^ 2 + 10 * k ^ 2 + (m + 2 * k) + 6 * k := by
  rw [finrank_locAutSubmodule (K := K) (m := m) (k := k)]
  have hdiv : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
  linear_combination hdiv

/-- Over an algebraically closed field `K`, the linear span of local automorphisms of `Mu1 K m k`
has dimension `m * (m + 1) / 2 + 4 * k + 3 * k ^ 2`. -/
theorem finrank_span_isLocalAutomorphism [Field K] [IsAlgClosed K] [Fact (4 ≤ m)] :
    Module.finrank K
        (Submodule.span K
          {Δ : Mu1 K m k →ₗ[K] Mu1 K m k | IsLocalAutomorphism K (Mu1 K m k) Δ}) =
      m * (m + 1) / 2 + 4 * k + 3 * k ^ 2 := by
  rw [span_isLocalAutomorphism_eq_locAutSubmodule, finrank_locAutSubmodule]

end CounterexamplesAndExamples

end Mu1

end Papers.arxiv_2306_11111
