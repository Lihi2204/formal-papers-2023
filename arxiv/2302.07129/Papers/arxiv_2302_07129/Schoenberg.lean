module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shazia'Ayn Babul, Renaud Lambiotte, "SHEEP:
   Signed Hamiltonian Eigenvector Embedding for Proximity", arXiv:2302.07129 (v1),
   https://arxiv.org/abs/2302.07129. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07129.Defs

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Schoenberg Euclidean Embedding and Minimal Embedding Dimension

This module formalizes Section V.C of Babul and Lambiotte (`arXiv:2302.07129v1`), characterizing
when a pairwise squared distance matrix `Dhat` embeds isometrically into Euclidean space and
proving that the minimal embedding dimension equals the rank of the `(n - 1) × (n - 1)` centered
Gram matrix `C*` (`EuclideanGeometry.centeredGramMatrix`).

## Main declarations

* `schoenbergCondition`, `centeredGramMatrix`: Schoenberg's negative-type condition on zero-sum
  vectors (Eq. 25) and the full `V × V` centered Gram matrix (Eq. 26).
* `centeredGramMatrix_submatrix_eq`, `rank_centeredGramMatrix_eq_menger`: exact agreement and
  rank equality between `centeredGramMatrix Dhat v₀` and the `(n - 1) × (n - 1)` matrix
  `EuclideanGeometry.centeredGramMatrix (fun i j ↦ Dhat i j) v₀` (Eq. 26).
* `schoenbergCondition_iff_posSemidef_centeredGram`: equivalence between `schoenbergCondition Dhat`
  and positive semidefiniteness of `centeredGramMatrix Dhat v₀`.
* `schoenbergCondition_of_euclidean_embedding`,
  `exists_euclidean_embedding_of_posSemidef_centeredGram`, `schoenberg_euclidean_embedding_iff`:
  full Schoenberg equivalence between negative type and Euclidean distance realizability (Eq. 25).
* `rank_centeredGram_le_of_euclidean_embedding`, `minimal_euclidean_embedding_dim`: proof that
  `k_min = rank(C*)` is the least Euclidean embedding dimension (`IsLeast`, Eq. 27).
* `three_node_collinear_example`: three-node collinear distance matrix (`2, 3, 5`) realized in
  dimension `1` despite three antagonistic factions.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.07129v1`), Section V.C:
* Eqs. (25)–(27): `schoenbergCondition`, `centeredGramMatrix`, `centeredGramMatrix_submatrix_eq`,
  `rank_centeredGramMatrix_eq_menger`, `schoenbergCondition_iff_posSemidef_centeredGram`,
  `schoenbergCondition_of_euclidean_embedding`,
  `exists_euclidean_embedding_of_posSemidef_centeredGram`, `schoenberg_euclidean_embedding_iff`,
  `rank_centeredGram_le_of_euclidean_embedding`, `minimal_euclidean_embedding_dim`, and
  `three_node_collinear_example`.

## Formalization Notes

None; Eq. (25) in `main.tex` writes `N` in place of `n` in the upper limit of `∑_{i=1}^N ξ_i = 0`
for `ξ ∈ ℝ^n` (see `README.md#formalization-notes`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2302_07129

section SchoenbergDimension

/-- Schoenberg negative-type condition on a pairwise squared distance matrix `Dhat` (Eq. 25):
`∑_{i,j} ξ_i Dhat_{ij} ξ_j ≤ 0` for every zero-sum weight vector `ξ`. -/
def schoenbergCondition {V : Type*} [Fintype V] (Dhat : Matrix V V ℝ) : Prop :=
  ∀ ξ : V → ℝ, ∑ i : V, ξ i = 0 → ∑ i : V, ∑ j : V, ξ i * Dhat i j * ξ j ≤ 0

/-- Definitional unfolding of `schoenbergCondition`. -/
lemma schoenbergCondition_def {V : Type*} [Fintype V] (Dhat : Matrix V V ℝ) :
    schoenbergCondition Dhat ↔
      ∀ ξ : V → ℝ, ∑ i : V, ξ i = 0 → ∑ i : V, ∑ j : V, ξ i * Dhat i j * ξ j ≤ 0 := Iff.rfl

/-- Centered Gram matrix `C*_{ij} = (1 / 2) * (Dhat_{i v₀} + Dhat_{j v₀} - Dhat_{ij})`
on `V × V` with respect to reference vertex `v₀` (Eq. 26). -/
@[expose] noncomputable def centeredGramMatrix {V : Type*} (Dhat : Matrix V V ℝ) (v₀ : V) :
    Matrix V V ℝ :=
  Matrix.of fun i j ↦ (1 / 2 : ℝ) * (Dhat i v₀ + Dhat j v₀ - Dhat i j)

/-- Definitional unfolding of `centeredGramMatrix`. -/
lemma centeredGramMatrix_def {V : Type*} (Dhat : Matrix V V ℝ) (v₀ : V) :
    centeredGramMatrix Dhat v₀ =
      Matrix.of fun i j ↦ (1 / 2 : ℝ) * (Dhat i v₀ + Dhat j v₀ - Dhat i j) := rfl

@[simp]
lemma centeredGramMatrix_apply {V : Type*} (Dhat : Matrix V V ℝ) (v₀ : V) (i j : V) :
    centeredGramMatrix Dhat v₀ i j = (1 / 2 : ℝ) * (Dhat i v₀ + Dhat j v₀ - Dhat i j) := rfl

/-- Canonical `(n - 1) × (n - 1)` Menger centered Gram matrix on `{i : V // i ≠ v₀}` with respect
to reference vertex `v₀`: `C*_{ij} = (d v₀ i + d v₀ j - d i j) / 2`. -/
@[expose] noncomputable def EuclideanGeometry.centeredGramMatrix {V : Type*} (d : V → V → ℝ)
    (v₀ : V) : Matrix {i : V // i ≠ v₀} {i : V // i ≠ v₀} ℝ :=
  Matrix.of fun i j ↦ (d v₀ i.1 + d v₀ j.1 - d i.1 j.1) / 2

private lemma EuclideanGeometry.centeredGramMatrix_apply {V : Type*} (d : V → V → ℝ) (v₀ : V)
    (i j : {i : V // i ≠ v₀}) :
    EuclideanGeometry.centeredGramMatrix d v₀ i j =
      (d v₀ i.1 + d v₀ j.1 - d i.1 j.1) / 2 := rfl

/-- Restricting `centeredGramMatrix Dhat v₀` to `{i : V // i ≠ v₀}` recovers the canonical
`(n - 1) × (n - 1)` centered Gram matrix `EuclideanGeometry.centeredGramMatrix` (Eq. 26). -/
theorem centeredGramMatrix_submatrix_eq {V : Type*} {Dhat : Matrix V V ℝ}
    (hsymm : Dhat.IsSymm) (v₀ : V) :
    (centeredGramMatrix Dhat v₀).submatrix Subtype.val Subtype.val =
      EuclideanGeometry.centeredGramMatrix (fun i j ↦ Dhat i j) v₀ := by
  ext i j
  simp only [Matrix.submatrix_apply, centeredGramMatrix_apply,
    EuclideanGeometry.centeredGramMatrix_apply, hsymm.apply v₀ i.1, hsymm.apply v₀ j.1]
  ring

/-- For a symmetric hollow matrix `Dhat`, the `n × n` matrix `centeredGramMatrix Dhat v₀` and the
`(n - 1) × (n - 1)` matrix `EuclideanGeometry.centeredGramMatrix` have the exact same rank. -/
theorem rank_centeredGramMatrix_eq_menger {V : Type*} [Fintype V] [DecidableEq V]
    {Dhat : Matrix V V ℝ} (hsymm : Dhat.IsSymm) (hdiag : ∀ i : V, Dhat i i = 0) (v₀ : V) :
    (centeredGramMatrix Dhat v₀).rank =
      (EuclideanGeometry.centeredGramMatrix (fun i j ↦ Dhat i j) v₀).rank := by
  set C := centeredGramMatrix Dhat v₀
  set C' := EuclideanGeometry.centeredGramMatrix (fun i j ↦ Dhat i j) v₀
  have hsub : C.submatrix Subtype.val Subtype.val = C' := centeredGramMatrix_submatrix_eq hsymm v₀
  have hCv₀_row : ∀ j : V, C v₀ j = 0 := fun j ↦ by
    simp [C, centeredGramMatrix_apply, hdiag v₀, hsymm.apply j v₀]
  have hCv₀_col : ∀ i : V, C i v₀ = 0 := fun i ↦ by
    simp [C, centeredGramMatrix_apply, hdiag v₀]
  let ext0 : ({i : V // i ≠ v₀} → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun w i ↦ if h : i ≠ v₀ then w ⟨i, h⟩ else 0
      map_add' := fun w₁ w₂ ↦ by ext i; dsimp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun r w ↦ by
        ext i; dsimp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
  have hext0_inj : Function.Injective ext0 := by
    intro w₁ w₂ h
    ext ⟨i, hi⟩
    have hi' := congrFun h i
    simp only [ext0, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left hi] at hi'
    exact hi'
  have hcomm : ∀ w : {i : V // i ≠ v₀} → ℝ, C *ᵥ ext0 w = ext0 (C' *ᵥ w) := by
    intro w
    ext i
    by_cases hi : i = v₀
    · subst hi
      simp [ext0, Matrix.mulVec, dotProduct, hCv₀_row]
    · dsimp only [ext0, LinearMap.coe_mk, AddHom.coe_mk]
      rw [dite_eq_left hi]
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀), hCv₀_col i, zero_mul, zero_add]
      have hbij : ∑ j ∈ Finset.univ.erase v₀, C i j * (if h : j ≠ v₀ then w ⟨j, h⟩ else 0) =
          ∑ j : {j : V // j ≠ v₀}, C' ⟨i, hi⟩ j * w j := by
        refine Finset.sum_bij
          (fun j hj ↦ (⟨j, (Finset.mem_erase.mp hj).1⟩ : {j : V // j ≠ v₀}))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun b _ ↦ ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
          (fun j hj ↦ ?_)
        have hj' : j ≠ v₀ := (Finset.mem_erase.mp hj).1
        have hCij : C i j = C' ⟨i, hi⟩ ⟨j, hj'⟩ := by
          rw [← hsub, Matrix.submatrix_apply]
        simp [hj', hCij]
      exact hbij
  have hrange : LinearMap.range C.mulVecLin = (LinearMap.range C'.mulVecLin).map ext0 := by
    ext y
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Submodule.mem_map]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨C' *ᵥ fun j : {j : V // j ≠ v₀} ↦ x j.1, ⟨fun j ↦ x j.1, rfl⟩, ?_⟩
      rw [← hcomm]
      ext i
      simp only [Matrix.mulVec, dotProduct, ext0, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j = v₀
      · subst hj; simp [hCv₀_col i]
      · simp [hj]
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨ext0 w, hcomm w⟩
  dsimp only [Matrix.rank]
  rw [hrange]
  exact ((Submodule.equivMapOfInjective ext0 hext0_inj
    (LinearMap.range C'.mulVecLin)).finrank_eq).symm

private lemma isHermitian_centeredGramMatrix {V : Type*} {Dhat : Matrix V V ℝ}
    (hsymm : Dhat.IsSymm) (v₀ : V) : (centeredGramMatrix Dhat v₀).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  simp only [Matrix.transpose_apply, centeredGramMatrix_apply, hsymm.apply i j]
  ring

private lemma quadForm_centeredGramMatrix_of_sum_zero {V : Type*} [Fintype V]
    (Dhat : Matrix V V ℝ) (v₀ : V) {ξ : V → ℝ} (hξ : ∑ i : V, ξ i = 0) :
    ξ ⬝ᵥ (centeredGramMatrix Dhat v₀ *ᵥ ξ) =
      -(1 / 2 : ℝ) * ∑ i : V, ∑ j : V, ξ i * Dhat i j * ξ j := by
  simp only [dotProduct, Matrix.mulVec, centeredGramMatrix_apply, Finset.mul_sum]
  have hterm : ∀ i j : V,
      ξ i * ((1 / 2 : ℝ) * (Dhat i v₀ + Dhat j v₀ - Dhat i j) * ξ j) =
        (1 / 2 : ℝ) * ((ξ i * Dhat i v₀) * ξ j + ξ i * (Dhat j v₀ * ξ j) - ξ i * Dhat i j * ξ j) :=
    fun i j ↦ by ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, hξ, mul_zero, zero_mul, add_zero, zero_sub]
  ring

private lemma quadForm_centeredGramMatrix_eq {V : Type*} [Fintype V] [DecidableEq V]
    {Dhat : Matrix V V ℝ} (hsymm : Dhat.IsSymm) (hdiag : ∀ i : V, Dhat i i = 0) (v₀ : V)
    (x : V → ℝ) :
    let ξ : V → ℝ := fun i ↦ if i = v₀ then x v₀ - ∑ k : V, x k else x i
    ∑ i : V, ξ i = 0 ∧
      ∑ i : V, ∑ j : V, ξ i * Dhat i j * ξ j = -2 * (x ⬝ᵥ (centeredGramMatrix Dhat v₀ *ᵥ x)) := by
  intro ξ
  have hξ_sum : ∑ i : V, ξ i = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
    have her : ∑ i ∈ Finset.univ.erase v₀, ξ i = ∑ i ∈ Finset.univ.erase v₀, x i :=
      Finset.sum_congr rfl fun i hi ↦ ite_eq_right (Finset.ne_of_mem_erase hi)
    have hx_split := Finset.add_sum_erase Finset.univ x (Finset.mem_univ v₀)
    dsimp only [ξ]
    rw [ite_eq_left rfl, her]
    linarith
  refine ⟨hξ_sum, ?_⟩
  have h1 := quadForm_centeredGramMatrix_of_sum_zero Dhat v₀ hξ_sum
  have hCv₀_row : ∀ j : V, centeredGramMatrix Dhat v₀ v₀ j = 0 := fun j ↦ by
    simp [centeredGramMatrix_apply, hdiag v₀, hsymm.apply j v₀]
  have hCv₀_col : ∀ i : V, centeredGramMatrix Dhat v₀ i v₀ = 0 := fun i ↦ by
    simp [centeredGramMatrix_apply, hdiag v₀]
  have hquad_eq : ξ ⬝ᵥ (centeredGramMatrix Dhat v₀ *ᵥ ξ) =
      x ⬝ᵥ (centeredGramMatrix Dhat v₀ *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = v₀
    · subst hi; simp only [hCv₀_row, mul_zero, zero_mul, Finset.sum_const_zero]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j = v₀
      · subst hj; simp only [hCv₀_col]; ring
      · dsimp only [ξ]; rw [ite_eq_right hi, ite_eq_right hj]
  rw [hquad_eq] at h1
  linarith

/-- Schoenberg's criterion (Eq. 25): a symmetric hollow matrix `Dhat` satisfies the negative-type
condition on zero-sum vectors iff its centered Gram matrix `centeredGramMatrix Dhat v₀` is
positive semidefinite. -/
theorem schoenbergCondition_iff_posSemidef_centeredGram {V : Type*} [Fintype V]
    {Dhat : Matrix V V ℝ} (hsymm : Dhat.IsSymm) (hdiag : ∀ i : V, Dhat i i = 0) (v₀ : V) :
    schoenbergCondition Dhat ↔ (centeredGramMatrix Dhat v₀).PosSemidef := by
  classical
  constructor
  · intro hsch
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_centeredGramMatrix hsymm v₀) fun x ↦ ?_
    obtain ⟨hξ_sum, hquad⟩ := quadForm_centeredGramMatrix_eq hsymm hdiag v₀ x
    have hle := hsch _ hξ_sum
    simp only [star_trivial]
    linarith
  · intro hpsd ξ hξ
    have hnonneg := hpsd.dotProduct_mulVec_nonneg ξ
    simp only [star_trivial] at hnonneg
    have h1 := quadForm_centeredGramMatrix_of_sum_zero Dhat v₀ hξ
    linarith

/-- Necessity direction of Schoenberg's theorem (Eq. 25): any matrix of squared Euclidean
distances satisfies `schoenbergCondition Dhat`. -/
theorem schoenbergCondition_of_euclidean_embedding {V : Type*} [Fintype V]
    {Dhat : Matrix V V ℝ}
    (hex : ∃ (k : ℕ) (x : V → EuclideanSpace ℝ (Fin k)),
      ∀ i j : V, ‖x i - x j‖ ^ 2 = Dhat i j) :
    schoenbergCondition Dhat := by
  obtain ⟨k, x, hx⟩ := hex
  intro ξ hξ
  have hterm : ∀ i j : V, ξ i * Dhat i j * ξ j =
      ξ i * ‖x i‖ ^ 2 * ξ j + ξ i * ‖x j‖ ^ 2 * ξ j - 2 * inner ℝ (ξ i • x i) (ξ j • x j) := by
    intro i j
    rw [← hx i j, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right]
    ring
  have hs1 : ∑ i : V, ∑ j : V, ξ i * ‖x i‖ ^ 2 * ξ j = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.mul_sum, hξ, mul_zero]
  have hs2 : ∑ i : V, ∑ j : V, ξ i * ‖x j‖ ^ 2 * ξ j = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hfac : ∀ i : V, ξ i * ‖x j‖ ^ 2 * ξ j = ξ i * (‖x j‖ ^ 2 * ξ j) := fun i ↦ by ring
    simp_rw [hfac, ← Finset.sum_mul, hξ, zero_mul]
  have hinner : ∑ i : V, ∑ j : V, inner ℝ (ξ i • x i) (ξ j • x j) =
      inner ℝ (∑ i : V, ξ i • x i) (∑ j : V, ξ j • x j) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ (inner_sum _ _ _).symm
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hs1, hs2]
  simp_rw [← Finset.mul_sum]
  rw [hinner, real_inner_self_eq_norm_sq]
  linarith [sq_nonneg ‖∑ i : V, ξ i • x i‖]

/-- Whenever `centeredGramMatrix Dhat v₀` is positive semidefinite, `Dhat` admits an isometric
Euclidean embedding into dimension `(centeredGramMatrix Dhat v₀).rank` (Eq. 27). -/
theorem exists_euclidean_embedding_of_posSemidef_centeredGram {V : Type*} [Fintype V]
    {Dhat : Matrix V V ℝ} (hsymm : Dhat.IsSymm)
    (hdiag : ∀ i : V, Dhat i i = 0) {v₀ : V} (hpsd : (centeredGramMatrix Dhat v₀).PosSemidef) :
    ∃ x : V → EuclideanSpace ℝ (Fin (centeredGramMatrix Dhat v₀).rank),
      ∀ i j : V, ‖x i - x j‖ ^ 2 = Dhat i j := by
  classical
  set C := centeredGramMatrix Dhat v₀
  have hC : C.IsHermitian := hpsd.isHermitian
  have heig_nonneg : ∀ p : V, 0 ≤ hC.eigenvalues p := by
    intro p
    have hnonneg := hpsd.dotProduct_mulVec_nonneg (hC.eigenvectorBasis p).ofLp
    have heig := hC.mulVec_eigenvectorBasis p
    rw [heig, dotProduct_smul, star_trivial, smul_eq_mul] at hnonneg
    have hdot1 : (hC.eigenvectorBasis p).ofLp ⬝ᵥ (hC.eigenvectorBasis p).ofLp = 1 := by
      have hn := hC.eigenvectorBasis.orthonormal.1 p
      rw [EuclideanSpace.norm_eq] at hn
      have hsq : Real.sqrt (∑ i : V, ‖(hC.eigenvectorBasis p).ofLp i‖ ^ 2) ^ 2 = 1 ^ 2 := by
        rw [hn]
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
      simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq
    rw [hdot1, mul_one] at hnonneg
    exact hnonneg
  let e : Fin C.rank ≃ {p : V // hC.eigenvalues p ≠ 0} :=
    (Fintype.equivFinOfCardEq hC.rank_eq_card_non_zero_eigs.symm).symm
  let x : V → EuclideanSpace ℝ (Fin C.rank) := fun i ↦
    WithLp.toLp 2 fun r : Fin C.rank ↦
      Real.sqrt (hC.eigenvalues (e r).1) * (hC.eigenvectorBasis (e r).1).ofLp i
  have hinner : ∀ i j : V, inner ℝ (x i) (x j) = C i j := by
    intro i j
    rw [PiLp.inner_apply]
    simp only [x, RCLike.inner_apply, conj_trivial]
    have hterm : ∀ r : Fin C.rank,
        Real.sqrt (hC.eigenvalues (e r).1) * (hC.eigenvectorBasis (e r).1).ofLp j *
          (Real.sqrt (hC.eigenvalues (e r).1) * (hC.eigenvectorBasis (e r).1).ofLp i) =
          hC.eigenvalues (e r).1 * (hC.eigenvectorBasis (e r).1).ofLp i *
            (hC.eigenvectorBasis (e r).1).ofLp j := by
      intro r
      have hsq : Real.sqrt (hC.eigenvalues (e r).1) * Real.sqrt (hC.eigenvalues (e r).1) =
          hC.eigenvalues (e r).1 := Real.mul_self_sqrt (heig_nonneg _)
      calc Real.sqrt (hC.eigenvalues (e r).1) * (hC.eigenvectorBasis (e r).1).ofLp j *
              (Real.sqrt (hC.eigenvalues (e r).1) * (hC.eigenvectorBasis (e r).1).ofLp i)
          = (Real.sqrt (hC.eigenvalues (e r).1) * Real.sqrt (hC.eigenvalues (e r).1)) *
              (hC.eigenvectorBasis (e r).1).ofLp i *
              (hC.eigenvectorBasis (e r).1).ofLp j := by ring
        _ = hC.eigenvalues (e r).1 * (hC.eigenvectorBasis (e r).1).ofLp i *
              (hC.eigenvectorBasis (e r).1).ofLp j := by rw [hsq]
    simp_rw [hterm]
    rw [Equiv.sum_comp e (fun q : {p : V // hC.eigenvalues p ≠ 0} ↦
      hC.eigenvalues q.1 * (hC.eigenvectorBasis q.1).ofLp i *
        (hC.eigenvectorBasis q.1).ofLp j)]
    have hsub : ∑ q : {p : V // hC.eigenvalues p ≠ 0},
        hC.eigenvalues q.1 * (hC.eigenvectorBasis q.1).ofLp i *
          (hC.eigenvectorBasis q.1).ofLp j =
        ∑ p : V, hC.eigenvalues p * (hC.eigenvectorBasis p).ofLp i *
          (hC.eigenvectorBasis p).ofLp j := by
      let S_nz := Finset.univ.filter fun p : V ↦ hC.eigenvalues p ≠ 0
      let eSub : {p : V // hC.eigenvalues p ≠ 0} ≃ {p : V // p ∈ S_nz} :=
        Equiv.subtypeEquivRight fun p ↦ by simp [S_nz]
      rw [Fintype.sum_equiv eSub
        (fun q : {p : V // hC.eigenvalues p ≠ 0} ↦
          hC.eigenvalues q.1 * (hC.eigenvectorBasis q.1).ofLp i *
            (hC.eigenvectorBasis q.1).ofLp j)
        (fun q : {p : V // p ∈ S_nz} ↦
          hC.eigenvalues q.1 * (hC.eigenvectorBasis q.1).ofLp i *
            (hC.eigenvectorBasis q.1).ofLp j)
        (fun _ ↦ rfl)]
      rw [Finset.sum_coe_sort S_nz (fun p ↦
        hC.eigenvalues p * (hC.eigenvectorBasis p).ofLp i *
          (hC.eigenvectorBasis p).ofLp j)]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : hC.eigenvalues p = 0
      · simp [hp]
      · simp [hp]
    rw [hsub]
    have hspec := congrFun (congrFun hC.spectral_theorem i) j
    rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] at hspec
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Function.comp_apply,
      RCLike.ofReal_real_eq_id, id_eq, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Unitary.coe_star, Matrix.star_apply, Matrix.IsHermitian.eigenvectorUnitary_apply,
      RCLike.star_def, conj_trivial] at hspec
    have hcomm : ∀ p : V,
        (hC.eigenvectorBasis p).ofLp i * hC.eigenvalues p * (hC.eigenvectorBasis p).ofLp j =
          hC.eigenvalues p * (hC.eigenvectorBasis p).ofLp i * (hC.eigenvectorBasis p).ofLp j :=
      fun p ↦ by ring
    simp_rw [hcomm] at hspec
    exact hspec.symm
  refine ⟨x, fun i j ↦ ?_⟩
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    hinner i i, hinner j j, hinner i j]
  simp only [C, centeredGramMatrix_apply, hdiag i, hdiag j, hsymm.apply j i]
  ring

/-- **Schoenberg's Theorem** (Section V.C, Eq. 25): a symmetric hollow matrix `Dhat` on a nonempty
finite vertex set admits an isometric Euclidean embedding into `ℝ^k` for some `k` iff
`schoenbergCondition Dhat` holds. -/
theorem schoenberg_euclidean_embedding_iff {V : Type*} [Fintype V] [Nonempty V]
    {Dhat : Matrix V V ℝ} (hsymm : Dhat.IsSymm) (hdiag : ∀ i : V, Dhat i i = 0) :
    schoenbergCondition Dhat ↔
      ∃ (k : ℕ) (x : V → EuclideanSpace ℝ (Fin k)),
        ∀ i j : V, ‖x i - x j‖ ^ 2 = Dhat i j := by
  refine ⟨fun hsch ↦ ?_, schoenbergCondition_of_euclidean_embedding⟩
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hpsd := (schoenbergCondition_iff_posSemidef_centeredGram hsymm hdiag v₀).mp hsch
  obtain ⟨x, hx⟩ := exists_euclidean_embedding_of_posSemidef_centeredGram hsymm hdiag hpsd
  exact ⟨(centeredGramMatrix Dhat v₀).rank, x, hx⟩

/-- Lower bound on embedding dimension (Eq. 27): any Euclidean embedding of `Dhat` into `ℝ^k`
satisfies `(centeredGramMatrix Dhat v₀).rank ≤ k`. -/
theorem rank_centeredGram_le_of_euclidean_embedding {V : Type*} [Fintype V]
    {Dhat : Matrix V V ℝ} {k : ℕ} (y : V → EuclideanSpace ℝ (Fin k))
    (hy : ∀ i j : V, ‖y i - y j‖ ^ 2 = Dhat i j) (v₀ : V) :
    (centeredGramMatrix Dhat v₀).rank ≤ k := by
  let Y : Matrix V (Fin k) ℝ := Matrix.of fun i r ↦ (y i - y v₀).ofLp r
  have hfactor : centeredGramMatrix Dhat v₀ = Y * Yᵀ := by
    ext i j
    rw [centeredGramMatrix_apply, ← hy i v₀, ← hy j v₀, ← hy i j,
      norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real]
    simp only [← real_inner_self_eq_norm_sq, Matrix.mul_apply, Y, Matrix.of_apply,
      Matrix.transpose_apply, PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hfactor]
  exact (Matrix.rank_mul_le_left Y Yᵀ).trans
    ((Matrix.rank_le_card_width Y).trans (Fintype.card_fin k).le)

/-- **Minimal Euclidean embedding dimension** (Section V.C, Eqs. 26–27): whenever a symmetric
hollow squared distance matrix `Dhat` satisfies Schoenberg's condition, the least dimension `k`
admitting an isometric Euclidean embedding is `k_min = rank(C*)`, the rank of the
`(n - 1) × (n - 1)` centered Gram matrix `EuclideanGeometry.centeredGramMatrix`. -/
theorem minimal_euclidean_embedding_dim {V : Type*} [Fintype V] [DecidableEq V]
    {Dhat : Matrix V V ℝ} (hsymm : Dhat.IsSymm) (hdiag : ∀ i : V, Dhat i i = 0)
    (hsch : schoenbergCondition Dhat) (v₀ : V) :
    IsLeast
      {k : ℕ | ∃ x : V → EuclideanSpace ℝ (Fin k), ∀ i j : V, ‖x i - x j‖ ^ 2 = Dhat i j}
      (EuclideanGeometry.centeredGramMatrix (fun i j ↦ Dhat i j) v₀).rank := by
  rw [← rank_centeredGramMatrix_eq_menger hsymm hdiag v₀]
  refine ⟨?_, ?_⟩
  · have hpsd := (schoenbergCondition_iff_posSemidef_centeredGram hsymm hdiag v₀).mp hsch
    exact exists_euclidean_embedding_of_posSemidef_centeredGram hsymm hdiag hpsd
  · rintro k ⟨y, hy⟩
    exact rank_centeredGram_le_of_euclidean_embedding y hy v₀

/-- Three-node collinear example (Section V.C, line 362): three factions with pairwise target
distances `D*_{01} = 2`, `D*_{02} = 3`, `D*_{12} = 5` have `(centeredGramMatrix (D*∘²) 0).rank = 1`
and admit a `1`-dimensional Euclidean realization (`x₀ = 0, x₁ = -2, x₂ = 3`). -/
theorem three_node_collinear_example :
    let Dstar : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦
        if i = j then 0
        else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 2
        else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 3
        else 5
    let Dhat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ Dstar i j ^ 2
    (centeredGramMatrix Dhat 0).rank = 1 ∧
      ∃ x : Fin 3 → EuclideanSpace ℝ (Fin 1),
        ∀ i j : Fin 3, ‖x i - x j‖ = Dstar i j := by
  intro Dstar Dhat
  let coords : Fin 3 → ℝ := ![0, -2, 3]
  have hC_eq : centeredGramMatrix Dhat 0 = Matrix.vecMulVec coords coords := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [centeredGramMatrix_apply, Dhat, Dstar, coords, Matrix.vecMulVec_apply] <;> norm_num
  have hrank_le : (centeredGramMatrix Dhat 0).rank ≤ 1 := by
    rw [hC_eq]
    exact Matrix.rank_vecMulVec_le coords coords
  have hrank_ne : (centeredGramMatrix Dhat 0).rank ≠ 0 := by
    intro h0
    have hmat0 : centeredGramMatrix Dhat 0 = 0 := by
      ext i j
      have hvec0 : centeredGramMatrix Dhat 0 *ᵥ Pi.single j (1 : ℝ) = 0 := by
        have hmem : centeredGramMatrix Dhat 0 *ᵥ Pi.single j (1 : ℝ) ∈
            LinearMap.range (centeredGramMatrix Dhat 0).mulVecLin := ⟨Pi.single j 1, rfl⟩
        have hbot : LinearMap.range (centeredGramMatrix Dhat 0).mulVecLin = ⊥ :=
          Submodule.finrank_eq_zero.mp h0
        rw [hbot, Submodule.mem_bot] at hmem
        exact hmem
      simpa [Matrix.mulVec_single_one] using congrFun hvec0 i
    have h11 := congrFun (congrFun hmat0 1) 1
    rw [hC_eq] at h11
    simp [coords, Matrix.vecMulVec_apply] at h11
  refine ⟨by omega, fun i ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ coords i), fun i j ↦ ?_⟩
  suffices hsq : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ coords i) -
      WithLp.toLp 2 (fun _ : Fin 1 ↦ coords j)‖ ^ 2 = Dstar i j ^ 2 by
    have hnonneg : 0 ≤ Dstar i j := by
      fin_cases i <;> fin_cases j <;> simp [Dstar]
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun _ : Fin 1 ↦ coords i) -
      WithLp.toLp 2 (fun _ : Fin 1 ↦ coords j))]
  rw [EuclideanSpace.norm_sq_eq]
  fin_cases i <;> fin_cases j <;>
    simp [Dstar, coords, Real.norm_eq_abs] <;> norm_num

end SchoenbergDimension

end Papers.arxiv_2302_07129
