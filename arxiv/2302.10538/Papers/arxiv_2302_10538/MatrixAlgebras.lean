module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. Roberson, Tim Seppelt, "Lasserre
   Hierarchy for Graph Isomorphism and Homomorphism Indistinguishability", arXiv:2302.10538,
   https://arxiv.org/abs/2302.10538, DOI: https://doi.org/10.46298/theoretics.24.20. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import PaperLib.Combinatorics.AssociationScheme.CoherentConfig
public import Papers.arxiv_2302_10538.Bilabelled
public import Papers.arxiv_2302_10538.Defs
public import Papers.arxiv_2302_10538.LinearMaps

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import PaperLib.Algebra.Star.Structure
import PaperLib.Algebra.Star.VeryProper

/-!
# Partially Coherent Algebras, Coherent Algebras, and Matrix-Algebra Equivalences

Formalizes partially coherent algebras $\widehat{\mathcal{A}}_G^t$, $t$-adjacency algebras
$\mathcal{A}_G^t$, partial $t$-equivalence, $t$-equivalence, trace preservation, unitary
conjugation of trace-preserving $*$-isomorphisms (`lem:mg-A.1`), orthogonal projections onto
matrix $*$-subalgebras, and characterizations of partial $t$-equivalence and $t$-equivalence via
level-$t$ $\mathcal{S}_+$- and $\mathcal{DNN}$-isomorphism maps (`thm:partially-equivalent`,
`thm:equivalent`).

## Main declarations

* `IsPartialCoherent`, `IsSelfSymmetrical`, `partialCoherentAlgebra`,
  `mem_partialCoherentAlgebra_iff_mem_span_lasserre`: $\widehat{\mathcal{A}}_G^t$ and
  $\mathcal{L}_t$ span.
* `coherentAlgebraStarSubalgebra`, `adjacencyCoherentAlgebra`,
  `mem_adjacencyCoherentAlgebra_iff_mem_span_lasserrePlus`: $\mathcal{A}_G^t$ and
  $\mathcal{L}_t^+$ span.
* `PartialTEquiv`, `PartiallyTEquivalent`, `TEquiv`, `TEquivalent`: graph equivalences
  (`def:pce`, `def:ce`).
* `partialTEquiv_trace_preserving`, `tEquiv_trace_preserving`,
  `exists_unitary_conj_of_trace_preserving_starAlgEquiv`,
  `exists_orthoProj_cp_tp_unital_of_starSubalgebra`: trace preservation, unitary conjugation,
  and CP-TP orthogonal projection.
* `partiallyTEquivalent_iff_exists_isSPlusIsoMap`, `partiallyTEquivalent_iff_kIsomorphic_sPlus`,
  `tEquivalent_iff_exists_isDNNIsoMap`, `tEquivalent_iff_kIsomorphic_dnn`: main equivalences.

## Source correspondence

Corresponds to Section 2.1 (Lemma 2.3 / `lem:mg-A.1`) and Section 3.4 (`sec:matrix-algebras`,
Definitions 3.10, 3.12 / `def:pce`, `def:ce`, Theorems 3.11, 3.13 / `thm:partially-equivalent`,
`thm:equivalent`) of `final-theoretics.tex` (`arXiv:2302.10538v3`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_10538

open scoped Matrix ComplexOrder InnerProductSpace

universe u

section Helpers

private def diagGraph (t : ℕ) : BilabelledGraph t t where
  Vertex := Fin t; finite := inferInstance; graph := LoopGraph.bot (Fin t)
  inLabel := id; outLabel := id

private lemma isAtomic_diagGraph (t : ℕ) : IsAtomic (diagGraph t) := fun x ↦ .inl ⟨x, rfl⟩

private lemma homTensor_diagGraph {t : ℕ} {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    (diagGraph t).homTensor G = 1 := by
  ext u v; rw [BilabelledGraph.homTensor_apply]; by_cases huv : u = v
  · subst huv; simp only [Matrix.one_apply_eq]
    have hu : Unique {h : (diagGraph t).graph.Hom G //
        (∀ i, h ((diagGraph t).inLabel i) = u i) ∧ (∀ j, h ((diagGraph t).outLabel j) = u j)} :=
      ⟨⟨⟨u, fun h ↦ h.elim⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun ⟨_, hi, _⟩ ↦ by ext i; exact hi i⟩
    rw [Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b ↦ (hu.uniq a).trans (hu.uniq b).symm⟩,
      ⟨hu.default⟩⟩, Nat.cast_one]
  · simp only [Matrix.one_apply_ne huv]
    have hemp : IsEmpty {h : (diagGraph t).graph.Hom G //
        (∀ i, h ((diagGraph t).inLabel i) = u i) ∧ (∀ j, h ((diagGraph t).outLabel j) = v j)} :=
      ⟨fun ⟨_, hi, ho⟩ ↦ huv (funext fun i ↦ (hi i).symm.trans (ho i))⟩
    rw [@Nat.card_of_isEmpty _ hemp, Nat.cast_zero]

private lemma allOnes_eq_assocAllOnes (X : Type*) : allOnes X = AssociationScheme.allOnes X ℂ := rfl
private def permActLinearMap (t : ℕ) (V : Type*) (σ : Equiv.Perm (Fin (2 * t))) :
    Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → V) (Fin t → V) ℂ where
  toFun := permActMatrix σ
  map_add' _ _ := by ext u v; simp [permActMatrix_apply]
  map_smul' _ _ := by ext u v; simp [permActMatrix_apply]
private def hadamardLeftLinearMap {n : Type*} (A : Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X := A ⊙ X
  map_add' _ _ := by ext i j; simp [mul_add]
  map_smul' _ _ := by ext i j; simp [mul_left_comm]
private lemma trace_mul_conjTranspose' {p q : Type*} [Fintype p] [Fintype q]
    (A B : Matrix p q ℂ) : (A * Bᴴ).trace = ∑ i : p, ∑ j : q, A i j * star (B i j) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
private lemma hsAdjoint_comp {m n p : Type*} [Finite m] [Fintype n] [Fintype p]
    (Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix p p ℂ) (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    hsAdjoint (Ψ.comp Φ) = (hsAdjoint Φ).comp (hsAdjoint Ψ) := by
  let _ := Fintype.ofFinite m; symm; rw [hsAdjoint_eq_iff]; intro X Z
  simp only [LinearMap.comp_apply, hsAdjoint_trace_mul_conjTranspose]
private lemma blockTensorMap_comp {r m n p : Type*} (Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix p p ℂ)
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (M : Matrix (r × m) (r × m) ℂ) :
    blockTensorMap (Ψ.comp Φ) M = blockTensorMap Ψ (blockTensorMap Φ M) := rfl
private lemma sum_swap_4 {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (f : α → β → γ → δ → M) :
    (∑ i : α, ∑ j : β, ∑ a : γ, ∑ b : δ, f i j a b) =
      ∑ a : γ, ∑ b : δ, ∑ i : α, ∑ j : β, f i j a b := by
  rw [← Fintype.sum_prod_type (fun p : α × β ↦ ∑ a, ∑ b, f p.1 p.2 a b), Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _)
end Helpers
section MatrixAlgebras
/-- A unital self-adjoint matrix algebra is `S`-partially coherent if it contains the all-ones
matrix and is closed under Schur products with elements of `S`. -/
@[expose] def IsPartialCoherent {n : Type*} [Fintype n] [DecidableEq n]
    (S : Set (Matrix n n ℂ)) (𝒜 : StarSubalgebra ℂ (Matrix n n ℂ)) : Prop :=
  allOnes n ∈ 𝒜 ∧ ∀ A ∈ S, ∀ M ∈ 𝒜, A ⊙ M ∈ 𝒜
lemma isPartialCoherent_def {n : Type*} [Fintype n] [DecidableEq n]
    (S : Set (Matrix n n ℂ)) (𝒜 : StarSubalgebra ℂ (Matrix n n ℂ)) :
    IsPartialCoherent S 𝒜 = (allOnes n ∈ 𝒜 ∧ ∀ A ∈ S, ∀ M ∈ 𝒜, A ⊙ M ∈ 𝒜) := rfl
@[simp, grind =] lemma isPartialCoherent_iff {n : Type*} [Fintype n] [DecidableEq n]
    {S : Set (Matrix n n ℂ)} {𝒜 : StarSubalgebra ℂ (Matrix n n ℂ)} :
    IsPartialCoherent S 𝒜 ↔ allOnes n ∈ 𝒜 ∧ ∀ A ∈ S, ∀ M ∈ 𝒜, A ⊙ M ∈ 𝒜 := Iff.rfl
/-- A matrix $*$-subalgebra on `Fin t → V` is self-symmetrical if it is invariant under label
permutations in $\mathfrak{S}_{2t}$. -/
@[expose] def IsSelfSymmetrical {t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (𝒜 : StarSubalgebra ℂ (Matrix (Fin t → V) (Fin t → V) ℂ)) : Prop :=
  ∀ (σ : Equiv.Perm (Fin (2 * t))) (M : Matrix (Fin t → V) (Fin t → V) ℂ),
    M ∈ 𝒜 → permActMatrix σ M ∈ 𝒜
lemma isSelfSymmetrical_def {t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (𝒜 : StarSubalgebra ℂ (Matrix (Fin t → V) (Fin t → V) ℂ)) :
    IsSelfSymmetrical 𝒜 = (∀ (σ : Equiv.Perm (Fin (2 * t)))
      (M : Matrix (Fin t → V) (Fin t → V) ℂ), M ∈ 𝒜 → permActMatrix σ M ∈ 𝒜) := rfl
@[simp, grind =] lemma isSelfSymmetrical_iff {t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {𝒜 : StarSubalgebra ℂ (Matrix (Fin t → V) (Fin t → V) ℂ)} :
    IsSelfSymmetrical 𝒜 ↔ ∀ (σ : Equiv.Perm (Fin (2 * t)))
      (M : Matrix (Fin t → V) (Fin t → V) ℂ), M ∈ 𝒜 → permActMatrix σ M ∈ 𝒜 := Iff.rfl

/-- The $t$-partially coherent algebra $\widehat{\mathcal{A}}_G^t$ of a finite simple graph
`G`, defined as the smallest self-symmetrical $*$-subalgebra containing `allOnes` and closed
under Schur products with atomic homomorphism tensors. -/
@[expose] def partialCoherentAlgebra (t : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : StarSubalgebra ℂ (Matrix (Fin t → V) (Fin t → V) ℂ) :=
  sInf {𝒜 : StarSubalgebra ℂ (Matrix (Fin t → V) (Fin t → V) ℂ) |
    IsPartialCoherent {M | ∃ A : BilabelledGraph t t, IsAtomic A ∧ M = A.homTensor G} 𝒜 ∧
    IsSelfSymmetrical 𝒜}

lemma partialCoherentAlgebra_le {t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {𝒜 : StarSubalgebra ℂ (Matrix (Fin t → V) (Fin t → V) ℂ)}
    (h1 : IsPartialCoherent {M | ∃ A : BilabelledGraph t t, IsAtomic A ∧ M = A.homTensor G} 𝒜)
    (h2 : IsSelfSymmetrical 𝒜) : partialCoherentAlgebra t G ≤ 𝒜 := sInf_le ⟨h1, h2⟩
lemma partialCoherentAlgebra_isPartialCoherent (t : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    IsPartialCoherent {M | ∃ A : BilabelledGraph t t, IsAtomic A ∧ M = A.homTensor G}
      (partialCoherentAlgebra t G) :=
  ⟨StarSubalgebra.mem_sInf.mpr fun _ h ↦ h.1.1, fun A hA M hM ↦
    StarSubalgebra.mem_sInf.mpr fun 𝒜 h ↦ h.1.2 A hA M (StarSubalgebra.mem_sInf.mp hM 𝒜 h)⟩
lemma partialCoherentAlgebra_isSelfSymmetrical (t : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : IsSelfSymmetrical (partialCoherentAlgebra t G) := fun σ M hM ↦
  StarSubalgebra.mem_sInf.mpr fun 𝒜 h ↦ h.2 σ M (StarSubalgebra.mem_sInf.mp hM 𝒜 h)
lemma allOnes_mem_partialCoherentAlgebra (t : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : allOnes (Fin t → V) ∈ partialCoherentAlgebra t G :=
  (partialCoherentAlgebra_isPartialCoherent t G).1
lemma atomic_hadamard_mem_partialCoherentAlgebra (t : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {A : BilabelledGraph t t} (hA : IsAtomic A)
    {M : Matrix (Fin t → V) (Fin t → V) ℂ} (hM : M ∈ partialCoherentAlgebra t G) :
    A.homTensor G ⊙ M ∈ partialCoherentAlgebra t G :=
  (partialCoherentAlgebra_isPartialCoherent t G).2 (A.homTensor G) ⟨A, hA, rfl⟩ M hM
lemma atomic_homTensor_mem_partialCoherentAlgebra (t : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {A : BilabelledGraph t t} (hA : IsAtomic A) :
    A.homTensor G ∈ partialCoherentAlgebra t G := by
  rw [← hadamard_allOnes (A.homTensor G)]
  exact atomic_hadamard_mem_partialCoherentAlgebra t G hA (allOnes_mem_partialCoherentAlgebra t G)
lemma permAct_mem_partialCoherentAlgebra (t : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (σ : Equiv.Perm (Fin (2 * t)))
    {M : Matrix (Fin t → V) (Fin t → V) ℂ} (hM : M ∈ partialCoherentAlgebra t G) :
    permActMatrix σ M ∈ partialCoherentAlgebra t G :=
  partialCoherentAlgebra_isSelfSymmetrical t G σ M hM

lemma homTensor_mem_partialCoherentAlgebra_of_inLasserre {t : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) {F : BilabelledGraph t t} (hF : InLasserre t F) :
    F.homTensor G ∈ partialCoherentAlgebra t G := by
  induction hF with
  | atomic hA => exact atomic_homTensor_mem_partialCoherentAlgebra t G hA
  | series _ _ i1 i2 =>
    rw [BilabelledGraph.homTensor_series]; exact (partialCoherentAlgebra t G).mul_mem i1 i2
  | parallelAtomic hA _ ih =>
    rw [BilabelledGraph.homTensor_parallel]
    exact atomic_hadamard_mem_partialCoherentAlgebra t G hA ih
  | permAct σ _ ih =>
    rw [BilabelledGraph.homTensor_permAct]; exact permAct_mem_partialCoherentAlgebra t G σ ih
  | iso e _ ih => rw [← e.homTensor_eq G]; exact ih

private lemma span_mul_mem {t : ℕ} {V : Type*} [Fintype V] (G : SimpleGraph V)
    {P : BilabelledGraph t t → Prop} (hser : ∀ F₁ F₂, P F₁ → P F₂ → P (F₁.series F₂))
    {A B : Matrix (Fin t → V) (Fin t → V) ℂ}
    (hA : A ∈ Submodule.span ℂ {N | ∃ F : BilabelledGraph t t, P F ∧ N = F.homTensor G})
    (hB : B ∈ Submodule.span ℂ {N | ∃ F : BilabelledGraph t t, P F ∧ N = F.homTensor G}) :
    A * B ∈ Submodule.span ℂ {N | ∃ F : BilabelledGraph t t, P F ∧ N = F.homTensor G} := by
  induction hA using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨F₁, hF₁, rfl⟩ := hx; induction hB using Submodule.span_induction with
    | mem _ hy => obtain ⟨F₂, hF₂, rfl⟩ := hy; rw [← BilabelledGraph.homTensor_series]
                  exact Submodule.subset_span ⟨F₁.series F₂, hser F₁ F₂ hF₁ hF₂, rfl⟩
    | zero => simp
    | add _ _ _ _ i1 i2 => simpa [Matrix.mul_add] using Submodule.add_mem _ i1 i2
    | smul c _ _ ih => simpa [Matrix.mul_smul] using Submodule.smul_mem _ c ih
  | zero => simp
  | add _ _ _ _ i1 i2 => simpa [Matrix.add_mul] using Submodule.add_mem _ i1 i2
  | smul c _ _ ih => simpa [Matrix.smul_mul] using Submodule.smul_mem _ c ih

private lemma span_hadamard_mem {t : ℕ} {V : Type*} (G : SimpleGraph V)
    {P₁ P₂ P₃ : BilabelledGraph t t → Prop}
    (hpar : ∀ F₁ F₂, P₁ F₁ → P₂ F₂ → P₃ (F₁.parallel F₂))
    {A B : Matrix (Fin t → V) (Fin t → V) ℂ}
    (hA : A ∈ Submodule.span ℂ {N | ∃ F : BilabelledGraph t t, P₁ F ∧ N = F.homTensor G})
    (hB : B ∈ Submodule.span ℂ {N | ∃ F : BilabelledGraph t t, P₂ F ∧ N = F.homTensor G}) :
    A ⊙ B ∈ Submodule.span ℂ {N | ∃ F : BilabelledGraph t t, P₃ F ∧ N = F.homTensor G} := by
  induction hA using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨F₁, hF₁, rfl⟩ := hx; induction hB using Submodule.span_induction with
    | mem _ hy => obtain ⟨F₂, hF₂, rfl⟩ := hy; rw [← BilabelledGraph.homTensor_parallel]
                  exact Submodule.subset_span ⟨F₁.parallel F₂, hpar F₁ F₂ hF₁ hF₂, rfl⟩
    | zero => rw [Matrix.hadamard_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ i1 i2 => rw [Matrix.hadamard_add]; exact Submodule.add_mem _ i1 i2
    | smul c _ _ ih => rw [Matrix.hadamard_smul]; exact Submodule.smul_mem _ c ih
  | zero => rw [Matrix.zero_hadamard]; exact Submodule.zero_mem _
  | add _ _ _ _ i1 i2 => rw [Matrix.add_hadamard]; exact Submodule.add_mem _ i1 i2
  | smul c _ _ ih => rw [Matrix.smul_hadamard]; exact Submodule.smul_mem _ c ih

private lemma span_permAct_mem {t : ℕ} {V : Type*} (G : SimpleGraph V)
    {P : BilabelledGraph t t → Prop} (hperm : ∀ σ F, P F → P (F.permAct σ))
    (σ : Equiv.Perm (Fin (2 * t))) {X : Matrix (Fin t → V) (Fin t → V) ℂ}
    (hX : X ∈ Submodule.span ℂ {N | ∃ F : BilabelledGraph t t, P F ∧ N = F.homTensor G}) :
    permActMatrix σ X ∈ Submodule.span ℂ
      {N | ∃ F : BilabelledGraph t t, P F ∧ N = F.homTensor G} := by
  change permActLinearMap t V σ X ∈ _
  induction hX using Submodule.span_induction with
  | mem _ hy => obtain ⟨F, hF, rfl⟩ := hy; change permActMatrix σ (F.homTensor G) ∈ _
                rw [← BilabelledGraph.homTensor_permAct]
                exact Submodule.subset_span ⟨F.permAct σ, hperm σ F hF, rfl⟩
  | zero => simp
  | add _ _ _ _ i1 i2 => rw [map_add]; exact Submodule.add_mem _ i1 i2
  | smul c _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih

private noncomputable def spanSubalgebra {t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (P : BilabelledGraph t t → Prop) (hdiag : P (diagGraph t))
    (hser : ∀ F₁ F₂, P F₁ → P F₂ → P (F₁.series F₂)) :
    Subalgebra ℂ (Matrix (Fin t → V) (Fin t → V) ℂ) where
  carrier := Submodule.span ℂ {N | ∃ F : BilabelledGraph t t, P F ∧ N = F.homTensor G}
  mul_mem' := span_mul_mem G hser
  one_mem' := by rw [← homTensor_diagGraph G]; exact Submodule.subset_span ⟨_, hdiag, rfl⟩
  add_mem' := Submodule.add_mem _; zero_mem' := Submodule.zero_mem _
  algebraMap_mem' c := by
    change algebraMap ℂ (Matrix _ _ ℂ) c ∈ _
    rw [Algebra.algebraMap_eq_smul_one, ← homTensor_diagGraph G]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨_, hdiag, rfl⟩)

/-- The $t$-partially coherent algebra $\widehat{\mathcal{A}}_G^t$ is spanned over $\mathbb{C}$
by homomorphism tensors of bilabelled graphs in $\mathcal{L}_t$. -/
theorem mem_partialCoherentAlgebra_iff_mem_span_lasserre (t : ℕ) {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (M : Matrix (Fin t → V) (Fin t → V) ℂ) :
    M ∈ partialCoherentAlgebra t G ↔ M ∈ Submodule.span ℂ
      {N : Matrix (Fin t → V) (Fin t → V) ℂ |
        ∃ F : BilabelledGraph t t, InLasserre t F ∧ N = F.homTensor G} := by
  let S := Submodule.span ℂ {N : Matrix (Fin t → V) (Fin t → V) ℂ |
    ∃ F : BilabelledGraph t t, InLasserre t F ∧ N = F.homTensor G}
  constructor
  · intro hM
    let 𝒜 : StarSubalgebra ℂ (Matrix (Fin t → V) (Fin t → V) ℂ) :=
      { toSubalgebra := spanSubalgebra G (InLasserre t) (.atomic (isAtomic_diagGraph t))
          fun _ _ ↦ InLasserre.series
        star_mem' := fun {A} hA ↦ by
          change A ∈ S at hA; change Aᴴ ∈ S; induction hA using Submodule.span_induction with
          | mem _ hx => obtain ⟨F, hF, rfl⟩ := hx
                        rw [← BilabelledGraph.homTensor_swap_conjTranspose]
                        exact Submodule.subset_span ⟨F.swap, hF.swap, rfl⟩
          | zero => simp [S.zero_mem]
          | add _ _ _ _ i1 i2 => rw [Matrix.conjTranspose_add]; exact S.add_mem i1 i2
          | smul c _ _ ih => rw [Matrix.conjTranspose_smul]; exact S.smul_mem (star c) ih }
    refine partialCoherentAlgebra_le (𝒜 := 𝒜) ⟨?_, fun N ⟨A, hA, hN⟩ X hX ↦ ?_⟩
      (fun σ X hX ↦ span_permAct_mem G (fun s F hF ↦ .permAct s hF) σ hX) hM
    · change allOnes (Fin t → V) ∈ S; rw [allOnes_eq_homTensor_atomicJ t G]
      exact Submodule.subset_span ⟨atomicJ t, .atomic (isAtomic_atomicJ t), rfl⟩
    · subst hN; exact span_hadamard_mem G (fun _ _ ↦ InLasserre.parallelAtomic)
        (Submodule.subset_span ⟨A, hA, rfl⟩) hX
  · intro hM
    exact (Submodule.span_le (p := (partialCoherentAlgebra t G).toSubalgebra.toSubmodule)).mpr
      (fun _ hmem ↦ by
        obtain ⟨F, hF, rfl⟩ := hmem
        exact homTensor_mem_partialCoherentAlgebra_of_inLasserre G hF) hM

/-- View an `AssociationScheme.CoherentAlgebra` as a `StarSubalgebra` of complex matrices. -/
@[expose] def coherentAlgebraStarSubalgebra {X : Type*} [Fintype X] [DecidableEq X]
    (W : AssociationScheme.CoherentAlgebra X) : StarSubalgebra ℂ (Matrix X X ℂ) where
  toSubalgebra := W.toSubalgebra; star_mem' hM := W.conjTranspose_mem hM

@[simp, grind =] lemma mem_coherentAlgebraStarSubalgebra {X : Type*} [Fintype X] [DecidableEq X]
    {W : AssociationScheme.CoherentAlgebra X} {M : Matrix X X ℂ} :
    M ∈ coherentAlgebraStarSubalgebra W ↔ M ∈ W := Iff.rfl

/-- The $t$-adjacency coherent algebra $\mathcal{A}_G^t$ of a finite simple graph `G`, defined
as the smallest self-symmetrical coherent algebra containing all atomic homomorphism tensors. -/
@[expose] def adjacencyCoherentAlgebra (t : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : AssociationScheme.CoherentAlgebra (Fin t → V) :=
  sInf {W : AssociationScheme.CoherentAlgebra (Fin t → V) |
    (∀ A : BilabelledGraph t t, IsAtomic A → A.homTensor G ∈ W) ∧
    (∀ (σ : Equiv.Perm (Fin (2 * t))) (M : Matrix (Fin t → V) (Fin t → V) ℂ),
      M ∈ W → permActMatrix σ M ∈ W)}

lemma adjacencyCoherentAlgebra_le {t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {W : AssociationScheme.CoherentAlgebra (Fin t → V)}
    (h1 : ∀ A : BilabelledGraph t t, IsAtomic A → A.homTensor G ∈ W)
    (h2 : ∀ (σ : Equiv.Perm (Fin (2 * t))) (M : Matrix (Fin t → V) (Fin t → V) ℂ),
      M ∈ W → permActMatrix σ M ∈ W) : adjacencyCoherentAlgebra t G ≤ W :=
  AssociationScheme.CoherentAlgebra.le_iff.mpr fun _ hM ↦
    AssociationScheme.CoherentAlgebra.mem_sInf.mp hM W ⟨h1, h2⟩

lemma atomic_homTensor_mem_adjacencyCoherentAlgebra (t : ℕ) {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) {A : BilabelledGraph t t} (hA : IsAtomic A) :
    A.homTensor G ∈ adjacencyCoherentAlgebra t G :=
  AssociationScheme.CoherentAlgebra.mem_sInf.mpr fun _ hW ↦ hW.1 A hA

lemma permAct_mem_adjacencyCoherentAlgebra (t : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (σ : Equiv.Perm (Fin (2 * t)))
    {M : Matrix (Fin t → V) (Fin t → V) ℂ} (hM : M ∈ adjacencyCoherentAlgebra t G) :
    permActMatrix σ M ∈ adjacencyCoherentAlgebra t G :=
  AssociationScheme.CoherentAlgebra.mem_sInf.mpr fun W hW ↦
    hW.2 σ M (AssociationScheme.CoherentAlgebra.mem_sInf.mp hM W hW)

lemma partialCoherentAlgebra_le_adjacencyCoherentAlgebra (t : ℕ) {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) :
    partialCoherentAlgebra t G ≤ coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G) := by
  refine partialCoherentAlgebra_le ⟨?_, fun A ⟨B, hB, hAB⟩ M hM ↦ ?_⟩
    (fun σ M hM ↦ permAct_mem_adjacencyCoherentAlgebra t G σ hM)
  · rw [mem_coherentAlgebraStarSubalgebra, allOnes_eq_assocAllOnes]
    exact (adjacencyCoherentAlgebra t G).allOnes_mem
  · subst hAB; exact (adjacencyCoherentAlgebra t G).hadamard_mem
      (atomic_homTensor_mem_adjacencyCoherentAlgebra t G hB) hM

lemma homTensor_mem_adjacencyCoherentAlgebra_of_inLasserrePlus {t : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) {F : BilabelledGraph t t} (hF : InLasserrePlus t F) :
    F.homTensor G ∈ adjacencyCoherentAlgebra t G := by
  induction hF with
  | atomic hA => exact atomic_homTensor_mem_adjacencyCoherentAlgebra t G hA
  | series _ _ i1 i2 =>
    rw [BilabelledGraph.homTensor_series]; exact (adjacencyCoherentAlgebra t G).mul_mem i1 i2
  | parallel _ _ i1 i2 =>
    rw [BilabelledGraph.homTensor_parallel]
    exact (adjacencyCoherentAlgebra t G).hadamard_mem i1 i2
  | permAct σ _ ih =>
    rw [BilabelledGraph.homTensor_permAct]; exact permAct_mem_adjacencyCoherentAlgebra t G σ ih
  | iso e _ ih => rw [← e.homTensor_eq G]; exact ih

/-- The $t$-adjacency coherent algebra $\mathcal{A}_G^t$ is spanned over $\mathbb{C}$ by
homomorphism tensors of bilabelled graphs in $\mathcal{L}_t^+$. -/
theorem mem_adjacencyCoherentAlgebra_iff_mem_span_lasserrePlus (t : ℕ) {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (M : Matrix (Fin t → V) (Fin t → V) ℂ) :
    M ∈ adjacencyCoherentAlgebra t G ↔ M ∈ Submodule.span ℂ
      {N : Matrix (Fin t → V) (Fin t → V) ℂ |
        ∃ F : BilabelledGraph t t, InLasserrePlus t F ∧ N = F.homTensor G} := by
  let S := Submodule.span ℂ {N : Matrix (Fin t → V) (Fin t → V) ℂ |
    ∃ F : BilabelledGraph t t, InLasserrePlus t F ∧ N = F.homTensor G}
  constructor
  · intro hM
    let W : AssociationScheme.CoherentAlgebra (Fin t → V) :=
      { toSubalgebra := spanSubalgebra G (InLasserrePlus t) (.atomic (isAtomic_diagGraph t))
          fun _ _ ↦ InLasserrePlus.series
        allOnes_mem' := by
          change AssociationScheme.allOnes (Fin t → V) ℂ ∈ S
          rw [← allOnes_eq_assocAllOnes, allOnes_eq_homTensor_atomicJ t G]
          exact Submodule.subset_span ⟨atomicJ t, .atomic (isAtomic_atomicJ t), rfl⟩
        transpose_mem' := fun A hA ↦ by
          change A ∈ S at hA; change Aᵀ ∈ S; induction hA using Submodule.span_induction with
          | mem _ hx => obtain ⟨F, hF, rfl⟩ := hx; rw [← BilabelledGraph.homTensor_swap]
                        exact Submodule.subset_span ⟨F.swap, hF.swap, rfl⟩
          | zero => simp [S.zero_mem]
          | add _ _ _ _ i1 i2 => rw [Matrix.transpose_add]; exact S.add_mem i1 i2
          | smul c _ _ ih => rw [Matrix.transpose_smul]; exact S.smul_mem c ih
        hadamard_mem' := fun A hA B hB ↦
          span_hadamard_mem G (fun _ _ ↦ InLasserrePlus.parallel) hA hB }
    exact adjacencyCoherentAlgebra_le (W := W)
      (fun A hA ↦ Submodule.subset_span ⟨A, .atomic hA, rfl⟩)
      (fun σ X hX ↦ span_permAct_mem G (fun s F hF ↦ .permAct s hF) σ hX) hM
  · intro hM
    exact (Submodule.span_le (p := (adjacencyCoherentAlgebra t G).toSubmodule)).mpr
      (fun _ hmem ↦ by
        obtain ⟨F, hF, rfl⟩ := hmem
        exact homTensor_mem_adjacencyCoherentAlgebra_of_inLasserrePlus G hF) hM

end MatrixAlgebras

section Equivalences

/-- A partial $t$-equivalence between finite simple graphs `G` and `H` is a $*$-algebra
isomorphism $\widehat{\mathcal{A}}_G^t \simeq_{\star} \widehat{\mathcal{A}}_H^t$ mapping
atomic homomorphism tensors of `G` to those of `H`, intertwining Schur products with atomic
tensors, and commuting with $\mathfrak{S}_{2t}$-permutations. -/
structure PartialTEquiv (t : ℕ) {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    (φ : partialCoherentAlgebra t G ≃⋆ₐ[ℂ] partialCoherentAlgebra t H) : Prop where
  /-- $\varphi$ sends each atomic homomorphism tensor of `G` to that of `H`. -/
  map_atomic : ∀ (A : BilabelledGraph t t) (hA : IsAtomic A),
    (φ ⟨A.homTensor G, atomic_homTensor_mem_partialCoherentAlgebra t G hA⟩ :
      Matrix (Fin t → W) (Fin t → W) ℂ) = A.homTensor H
  /-- $\varphi$ intertwines Schur products with atomic homomorphism tensors. -/
  map_atomic_hadamard : ∀ (A : BilabelledGraph t t) (hA : IsAtomic A)
      (M : partialCoherentAlgebra t G),
    (φ ⟨A.homTensor G ⊙ M.1, atomic_hadamard_mem_partialCoherentAlgebra t G hA M.2⟩ :
      Matrix (Fin t → W) (Fin t → W) ℂ) =
      A.homTensor H ⊙ (φ M : Matrix (Fin t → W) (Fin t → W) ℂ)
  /-- $\varphi$ is equivariant under the $\mathfrak{S}_{2t}$-label permutation action. -/
  map_permAct : ∀ (σ : Equiv.Perm (Fin (2 * t))) (M : partialCoherentAlgebra t G),
    (φ ⟨permActMatrix σ M.1, permAct_mem_partialCoherentAlgebra t G σ M.2⟩ :
      Matrix (Fin t → W) (Fin t → W) ℂ) =
      permActMatrix σ (φ M : Matrix (Fin t → W) (Fin t → W) ℂ)

@[simp, grind =] lemma partialTEquiv_iff (t : ℕ) {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    (φ : partialCoherentAlgebra t G ≃⋆ₐ[ℂ] partialCoherentAlgebra t H) :
    PartialTEquiv t G H φ ↔
    (∀ (A : BilabelledGraph t t) (hA : IsAtomic A), (φ ⟨A.homTensor G,
      atomic_homTensor_mem_partialCoherentAlgebra t G hA⟩ : Matrix _ _ ℂ) = A.homTensor H) ∧
    (∀ (A : BilabelledGraph t t) (hA : IsAtomic A) (M : partialCoherentAlgebra t G),
      (φ ⟨A.homTensor G ⊙ M.1, atomic_hadamard_mem_partialCoherentAlgebra t G hA M.2⟩ :
        Matrix _ _ ℂ) = A.homTensor H ⊙ (φ M : Matrix _ _ ℂ)) ∧
    (∀ (σ : Equiv.Perm (Fin (2 * t))) (M : partialCoherentAlgebra t G),
      (φ ⟨permActMatrix σ M.1, permAct_mem_partialCoherentAlgebra t G σ M.2⟩ : Matrix _ _ ℂ) =
        permActMatrix σ (φ M : Matrix (Fin t → W) (Fin t → W) ℂ)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

lemma PartialTEquiv.map_allOnes {t : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    {φ : partialCoherentAlgebra t G ≃⋆ₐ[ℂ] partialCoherentAlgebra t H}
    (hφ : PartialTEquiv t G H φ) :
    (φ ⟨allOnes (Fin t → V), allOnes_mem_partialCoherentAlgebra t G⟩ :
      Matrix (Fin t → W) (Fin t → W) ℂ) = allOnes (Fin t → W) := by
  rw [show (⟨allOnes _, allOnes_mem_partialCoherentAlgebra t G⟩ : partialCoherentAlgebra t G) =
      ⟨(atomicJ t).homTensor G, atomic_homTensor_mem_partialCoherentAlgebra t G
        (isAtomic_atomicJ t)⟩ from Subtype.ext (allOnes_eq_homTensor_atomicJ t G),
    hφ.map_atomic (atomicJ t) (isAtomic_atomicJ t), allOnes_eq_homTensor_atomicJ]
/-- Two finite simple graphs `G` and `H` are partially $t$-equivalent if there exists a partial
$t$-equivalence between $\widehat{\mathcal{A}}_G^t$ and $\widehat{\mathcal{A}}_H^t$. -/
@[expose] def PartiallyTEquivalent (t : ℕ) {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  let _ := Fintype.ofFinite V; let _ := Fintype.ofFinite W
  let _ := Classical.decEq V; let _ := Classical.decEq W
  ∃ φ : partialCoherentAlgebra t G ≃⋆ₐ[ℂ] partialCoherentAlgebra t H, PartialTEquiv t G H φ
lemma partiallyTEquivalent_def (t : ℕ) {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    PartiallyTEquivalent t G H = (let _ := Fintype.ofFinite V; let _ := Fintype.ofFinite W
      let _ := Classical.decEq V; let _ := Classical.decEq W
      ∃ φ : partialCoherentAlgebra t G ≃⋆ₐ[ℂ] partialCoherentAlgebra t H,
        PartialTEquiv t G H φ) := rfl
lemma partiallyTEquivalent_iff_exists {t : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W) :
    PartiallyTEquivalent t G H ↔
      ∃ φ : partialCoherentAlgebra t G ≃⋆ₐ[ℂ] partialCoherentAlgebra t H,
        PartialTEquiv t G H φ := by simp only [partiallyTEquivalent_def]; congr!
/-- A $t$-equivalence between finite simple graphs `G` and `H` is a $*$-algebra isomorphism
$\mathcal{A}_G^t \simeq_{\star} \mathcal{A}_H^t$ mapping atomic homomorphism tensors of `G` to
those of `H`, preserving Schur products, and commuting with $\mathfrak{S}_{2t}$-permutations.
-/
structure TEquiv (t : ℕ) {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    (φ : coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G) ≃⋆ₐ[ℂ]
      coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t H)) : Prop where
  /-- $\varphi$ sends each atomic homomorphism tensor of `G` to that of `H`. -/
  map_atomic : ∀ (A : BilabelledGraph t t) (hA : IsAtomic A),
    (φ ⟨A.homTensor G, atomic_homTensor_mem_adjacencyCoherentAlgebra t G hA⟩ :
      Matrix (Fin t → W) (Fin t → W) ℂ) = A.homTensor H
  /-- $\varphi$ preserves Schur products of elements in $\mathcal{A}_G^t$. -/
  map_hadamard : ∀ M N : coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G),
    (φ ⟨M.1 ⊙ N.1, (adjacencyCoherentAlgebra t G).hadamard_mem M.2 N.2⟩ :
      Matrix (Fin t → W) (Fin t → W) ℂ) =
      (φ M : Matrix (Fin t → W) (Fin t → W) ℂ) ⊙ (φ N : Matrix (Fin t → W) (Fin t → W) ℂ)
  /-- $\varphi$ is equivariant under the $\mathfrak{S}_{2t}$-label permutation action. -/
  map_permAct : ∀ (σ : Equiv.Perm (Fin (2 * t)))
      (M : coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G)),
    (φ ⟨permActMatrix σ M.1, permAct_mem_adjacencyCoherentAlgebra t G σ M.2⟩ :
      Matrix (Fin t → W) (Fin t → W) ℂ) =
      permActMatrix σ (φ M : Matrix (Fin t → W) (Fin t → W) ℂ)
@[simp, grind =] lemma tEquiv_iff (t : ℕ) {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    (φ : coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G) ≃⋆ₐ[ℂ]
      coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t H)) :
    TEquiv t G H φ ↔
    (∀ (A : BilabelledGraph t t) (hA : IsAtomic A), (φ ⟨A.homTensor G,
      atomic_homTensor_mem_adjacencyCoherentAlgebra t G hA⟩ : Matrix _ _ ℂ) = A.homTensor H) ∧
    (∀ M N : coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G),
      (φ ⟨M.1 ⊙ N.1, (adjacencyCoherentAlgebra t G).hadamard_mem M.2 N.2⟩ : Matrix _ _ ℂ) =
        (φ M : Matrix (Fin t → W) (Fin t → W) ℂ) ⊙
          (φ N : Matrix (Fin t → W) (Fin t → W) ℂ)) ∧
    (∀ (σ : Equiv.Perm (Fin (2 * t)))
        (M : coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G)),
      (φ ⟨permActMatrix σ M.1, permAct_mem_adjacencyCoherentAlgebra t G σ M.2⟩ : Matrix _ _ ℂ) =
        permActMatrix σ (φ M : Matrix (Fin t → W) (Fin t → W) ℂ)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩
lemma TEquiv.map_allOnes {t : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    {φ : coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G) ≃⋆ₐ[ℂ]
      coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t H)} (hφ : TEquiv t G H φ) :
    (φ ⟨allOnes (Fin t → V), (adjacencyCoherentAlgebra t G).allOnes_mem⟩ :
      Matrix (Fin t → W) (Fin t → W) ℂ) = allOnes (Fin t → W) := by
  rw [show (⟨allOnes _, (adjacencyCoherentAlgebra t G).allOnes_mem⟩ :
      coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G)) =
      ⟨(atomicJ t).homTensor G, atomic_homTensor_mem_adjacencyCoherentAlgebra t G
        (isAtomic_atomicJ t)⟩ from Subtype.ext (allOnes_eq_homTensor_atomicJ t G),
    hφ.map_atomic (atomicJ t) (isAtomic_atomicJ t), allOnes_eq_homTensor_atomicJ]
lemma TEquiv.map_atomic_hadamard {t : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    {φ : coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G) ≃⋆ₐ[ℂ]
      coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t H)}
    (hφ : TEquiv t G H φ) (A : BilabelledGraph t t) (hA : IsAtomic A)
    (M : coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G)) :
    (φ ⟨A.homTensor G ⊙ M.1, (adjacencyCoherentAlgebra t G).hadamard_mem
        (atomic_homTensor_mem_adjacencyCoherentAlgebra t G hA) M.2⟩ :
      Matrix (Fin t → W) (Fin t → W) ℂ) =
      A.homTensor H ⊙ (φ M : Matrix (Fin t → W) (Fin t → W) ℂ) := by
  rw [hφ.map_hadamard ⟨A.homTensor G, atomic_homTensor_mem_adjacencyCoherentAlgebra t G hA⟩ M,
    hφ.map_atomic A hA]
/-- Two finite simple graphs `G` and `H` are $t$-equivalent if there exists a $t$-equivalence
between $\mathcal{A}_G^t$ and $\mathcal{A}_H^t$. -/
@[expose] def TEquivalent (t : ℕ) {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  let _ := Fintype.ofFinite V; let _ := Fintype.ofFinite W
  let _ := Classical.decEq V; let _ := Classical.decEq W
  ∃ φ : coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G) ≃⋆ₐ[ℂ]
    coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t H), TEquiv t G H φ
lemma tEquivalent_def (t : ℕ) {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    TEquivalent t G H = (let _ := Fintype.ofFinite V; let _ := Fintype.ofFinite W
      let _ := Classical.decEq V; let _ := Classical.decEq W
      ∃ φ : coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G) ≃⋆ₐ[ℂ]
        coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t H), TEquiv t G H φ) := rfl
lemma tEquivalent_iff_exists {t : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W) :
    TEquivalent t G H ↔
      ∃ φ : coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G) ≃⋆ₐ[ℂ]
        coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t H), TEquiv t G H φ := by
  simp only [tEquivalent_def]; congr!

end Equivalences

section TraceAndMatrixStructure

private lemma allOnes_mul_hadamard_one_mul_allOnes {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℂ) :
    allOnes m * ((1 : Matrix m m ℂ) ⊙ M) * allOnes m = M.trace • allOnes m := by
  ext a b; simp only [Matrix.mul_apply, Matrix.hadamard_apply, allOnes_apply, mul_one, one_mul,
    Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Fintype.sum_eq_single x fun y hy ↦ by simp [Matrix.one_apply_ne hy.symm]]; simp

private lemma nonempty_of_starAlgEquiv_matrix {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (A : StarSubalgebra ℂ (Matrix p p ℂ))
    (B : StarSubalgebra ℂ (Matrix q q ℂ)) (ψ : A ≃⋆ₐ[ℂ] B) : Nonempty p → Nonempty q := by
  rintro ⟨i⟩; by_contra h; rw [not_nonempty_iff] at h
  have h01 : (1 : B) = 0 := Subtype.ext (Matrix.ext fun a ↦ (h.false a).elim)
  have h1 := congrArg ψ.symm h01; rw [map_one, map_zero] at h1
  simpa using congrArg (fun X : A ↦ (X : Matrix p p ℂ) i i) h1

private lemma nonempty_iff_of_starAlgEquiv_matrix {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ))
    (ℬ : StarSubalgebra ℂ (Matrix n n ℂ)) (φ : 𝒜 ≃⋆ₐ[ℂ] ℬ) : Nonempty m ↔ Nonempty n :=
  ⟨nonempty_of_starAlgEquiv_matrix 𝒜 ℬ φ, nonempty_of_starAlgEquiv_matrix ℬ 𝒜 φ.symm⟩

private lemma trace_preserving_of_starAlgEquiv_allOnes_hadamard_one {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n] (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ))
    (ℬ : StarSubalgebra ℂ (Matrix n n ℂ)) (φ : 𝒜 ≃⋆ₐ[ℂ] ℬ)
    (hJ_mem : allOnes m ∈ 𝒜) (hJ : (φ ⟨allOnes m, hJ_mem⟩ : Matrix n n ℂ) = allOnes n)
    (hdiag_mem : ∀ X : 𝒜, (1 : Matrix m m ℂ) ⊙ X.1 ∈ 𝒜)
    (hdiag : ∀ X : 𝒜, (φ ⟨(1 : Matrix m m ℂ) ⊙ X.1, hdiag_mem X⟩ : Matrix n n ℂ) =
      (1 : Matrix n n ℂ) ⊙ (φ X : Matrix n n ℂ)) :
    ∀ X : 𝒜, (φ X : Matrix n n ℂ).trace = (X : Matrix m m ℂ).trace := by
  intro X; by_cases hn : Nonempty n
  · obtain ⟨w₀⟩ := hn; let J_A : 𝒜 := ⟨allOnes m, hJ_mem⟩
    have hmul : J_A * ⟨(1 : Matrix m m ℂ) ⊙ X.1, hdiag_mem X⟩ * J_A = X.1.trace • J_A :=
      Subtype.ext (allOnes_mul_hadamard_one_mul_allOnes X.1)
    have hφmul := congrArg (fun Y : ℬ ↦ (Y : Matrix n n ℂ) w₀ w₀) (congrArg φ hmul)
    simp only [map_mul, map_smul] at hφmul
    change ((φ J_A : Matrix n n ℂ) * (φ ⟨(1 : Matrix m m ℂ) ⊙ X.1, hdiag_mem X⟩ : Matrix n n ℂ) *
      (φ J_A : Matrix n n ℂ)) w₀ w₀ = X.1.trace * (φ J_A : Matrix n n ℂ) w₀ w₀ at hφmul
    rw [hJ, hdiag, allOnes_mul_hadamard_one_mul_allOnes] at hφmul; simpa using hφmul
  · have hm : ¬ Nonempty m := by rwa [nonempty_iff_of_starAlgEquiv_matrix 𝒜 ℬ φ]
    rw [not_nonempty_iff] at hm hn; simp [Matrix.trace]

/-- Every partial $t$-equivalence is trace-preserving. -/
theorem partialTEquiv_trace_preserving {t : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    {φ : partialCoherentAlgebra t G ≃⋆ₐ[ℂ] partialCoherentAlgebra t H}
    (hφ : PartialTEquiv t G H φ) (X : partialCoherentAlgebra t G) :
    (φ X : Matrix (Fin t → W) (Fin t → W) ℂ).trace =
      (X : Matrix (Fin t → V) (Fin t → V) ℂ).trace :=
  trace_preserving_of_starAlgEquiv_allOnes_hadamard_one _ _ φ
    (allOnes_mem_partialCoherentAlgebra t G) hφ.map_allOnes
    (fun X ↦ by rw [← homTensor_diagGraph G]
                exact atomic_hadamard_mem_partialCoherentAlgebra t G (isAtomic_diagGraph t) X.2)
    (fun X ↦ by simpa only [homTensor_diagGraph] using
      hφ.map_atomic_hadamard (diagGraph t) (isAtomic_diagGraph t) X) X

/-- Every $t$-equivalence is trace-preserving. -/
theorem tEquiv_trace_preserving {t : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    {φ : coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G) ≃⋆ₐ[ℂ]
      coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t H)}
    (hφ : TEquiv t G H φ) (X : coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G)) :
    (φ X : Matrix (Fin t → W) (Fin t → W) ℂ).trace =
      (X : Matrix (Fin t → V) (Fin t → V) ℂ).trace :=
  trace_preserving_of_starAlgEquiv_allOnes_hadamard_one _ _ φ
    (adjacencyCoherentAlgebra t G).allOnes_mem hφ.map_allOnes
    (fun X ↦ (adjacencyCoherentAlgebra t G).hadamard_mem
      (adjacencyCoherentAlgebra t G).one_mem X.2)
    (fun X ↦ by simpa only [homTensor_diagGraph] using
      hφ.map_atomic_hadamard (diagGraph t) (isAtomic_diagGraph t) X) X

private lemma inner_toEuclideanLin_left {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix n m ℂ) (x : EuclideanSpace ℂ m)
    (y : EuclideanSpace ℂ n) : ⟪A.toEuclideanLin x, y⟫_ℂ = ⟪x, Aᴴ.toEuclideanLin y⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply', Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, map_sum, map_mul, Finset.sum_mul,
    Finset.mul_sum, Complex.star_def]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma matrix_trace_eq_sum_inner_onb {m ι : Type*} [Fintype m] [Fintype ι]
    [DecidableEq m] (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ m)) (A : Matrix m m ℂ) :
    A.trace = ∑ p : ι, ⟪b p, A.toEuclideanLin (b p)⟫_ℂ := by
  have hterm (p : ι) : ⟪b p, A.toEuclideanLin (b p)⟫_ℂ =
      ∑ x : m, ∑ y : m, A x y * (b p y * star (b p x)) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply', Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.star_def]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hterm]; rw [Finset.sum_comm, Matrix.trace]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner (y : m) : (∑ p : ι, A x y * (b p y * star (b p x))) =
      A x y * ⟪EuclideanSpace.basisFun m ℂ y, EuclideanSpace.basisFun m ℂ x⟫_ℂ := by
    rw [← Finset.mul_sum, ← b.sum_inner_mul_inner (EuclideanSpace.basisFun m ℂ y)
      (EuclideanSpace.basisFun m ℂ x)]
    congr 1; exact Finset.sum_congr rfl fun p _ ↦ by
      rw [EuclideanSpace.basisFun_inner, ← inner_conj_symm, EuclideanSpace.basisFun_inner]; rfl
  simp_rw [hinner, orthonormal_iff_ite.mp (EuclideanSpace.basisFun m ℂ).orthonormal]
  rw [Fintype.sum_eq_single x fun y hy ↦ by simp [hy]]; simp

private structure WedderburnDecomp {m : Type*} [Fintype m] [DecidableEq m]
    (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ)) {ℓ : ℕ} {d : Fin ℓ → ℕ}
    (π : 𝒜 ≃⋆ₐ[ℂ] ∀ ρ : Fin ℓ, Matrix (Fin (d ρ)) (Fin (d ρ)) ℂ) where
  E : ∀ ρ : Fin ℓ, Fin (d ρ) → Fin (d ρ) → Matrix m m ℂ
  E_eq : ∀ ρ i j, E ρ i j = (π.symm (Pi.single ρ (Matrix.single i j 1))).1
  E_mem : ∀ ρ i j, E ρ i j ∈ 𝒜
  E_mul_same : ∀ ρ i j k l, E ρ i j * E ρ k l = if j = k then E ρ i l else 0
  E_mul_ne : ∀ {ρ ρ'}, ρ ≠ ρ' → ∀ i j k l, E ρ i j * E ρ' k l = 0
  k : Fin ℓ → ℕ
  hk_pos : ∀ ρ, 0 < k ρ
  b : OrthonormalBasis (Σ ρ : Fin ℓ, Fin (d ρ) × Fin (k ρ)) ℂ (EuclideanSpace ℂ m)
  toEuclideanLin_E_b_same : ∀ ρ i j i' a',
    (E ρ i j).toEuclideanLin (b ⟨ρ, i', a'⟩) = if j = i' then b ⟨ρ, i, a'⟩ else 0
  toEuclideanLin_E_b_ne : ∀ {ρ ρ'}, ρ ≠ ρ' → ∀ i j i' a',
    (E ρ i j).toEuclideanLin (b ⟨ρ', i', a'⟩) = 0
  trace_E_same : ∀ ρ i, (E ρ i i).trace = (k ρ : ℂ)

private lemma eq_sum_E_of_decomp {m : Type*} [Fintype m] [DecidableEq m]
    {𝒜 : StarSubalgebra ℂ (Matrix m m ℂ)} {ℓ : ℕ} {d : Fin ℓ → ℕ}
    (π : 𝒜 ≃⋆ₐ[ℂ] ∀ ρ : Fin ℓ, Matrix (Fin (d ρ)) (Fin (d ρ)) ℂ) (X : 𝒜) :
    X = ∑ ρ : Fin ℓ, ∑ i : Fin (d ρ), ∑ j : Fin (d ρ),
      π X ρ i j • π.symm (Pi.single ρ (Matrix.single i j (1 : ℂ))) := by
  classical
  have hpi : π X = ∑ ρ : Fin ℓ, ∑ i : Fin (d ρ), ∑ j : Fin (d ρ),
      π X ρ i j • Pi.single ρ (Matrix.single i j (1 : ℂ)) := by
    ext ρ a b; simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single ρ (fun ρ' _ hρ' ↦ by simp [hρ'.symm]) (by simp)]
    simp only [Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Pi.single_eq_same]
    rw [Finset.sum_eq_single a (fun i _ hi ↦ by simp [hi]) (by simp),
      Finset.sum_eq_single b (fun j _ hj ↦ by simp [hj]) (by simp)]; simp
  calc X = π.symm (π X) := (π.symm_apply_apply X).symm
    _ = _ := by (conv_lhs => rw [hpi]); simp only [map_sum, map_smul]

private lemma exists_wedderburn_of_starSubalgebra {m : Type*} [Fintype m] [DecidableEq m]
    (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ)) : ∃ (ℓ : ℕ) (d : Fin ℓ → ℕ),
      (∀ ρ, 0 < d ρ) ∧ Nonempty (𝒜 ≃⋆ₐ[ℂ] ∀ ρ : Fin ℓ, Matrix (Fin (d ρ)) (Fin (d ρ)) ℂ) := by
  have _ : FiniteDimensional ℂ 𝒜 :=
    Module.Finite.of_injective 𝒜.subtype.toLinearMap Subtype.val_injective
  have _ : StarModule ℂ 𝒜 := ⟨fun r x ↦ Subtype.ext (star_smul r x.1)⟩
  have _ : PaperLib.IsVeryProperStar 𝒜 :=
    PaperLib.isVeryProperStar_of_injective_starRingHom 𝒜.subtype Subtype.val_injective
  exact StarAlgebra.exists_starAlgEquiv_pi_matrix_complex 𝒜

private noncomputable def buildWedderburnDecomp {m : Type*} [Fintype m] [DecidableEq m]
    (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ)) {ℓ : ℕ} {d : Fin ℓ → ℕ} (hd : ∀ ρ, 0 < d ρ)
    (π : 𝒜 ≃⋆ₐ[ℂ] ∀ ρ : Fin ℓ, Matrix (Fin (d ρ)) (Fin (d ρ)) ℂ) : WedderburnDecomp 𝒜 π := by
  classical
  let eMat (ρ : Fin ℓ) (i j : Fin (d ρ)) : 𝒜 := π.symm (Pi.single ρ (Matrix.single i j 1))
  let E (ρ : Fin ℓ) (i j : Fin (d ρ)) : Matrix m m ℂ := (eMat ρ i j).1
  have hE_ct (ρ i j) : (E ρ i j)ᴴ = E ρ j i := by
    change (star (eMat ρ i j) : 𝒜).1 = _; rw [← map_star]; congr 2; ext ρ' a b
    by_cases hρ : ρ' = ρ <;> [subst hρ; skip] <;> simp [*, Matrix.single_apply, and_comm]
  have hE_mul_same (ρ i j k l) : E ρ i j * E ρ k l = if j = k then E ρ i l else 0 := by
    change ((eMat ρ i j * eMat ρ k l : 𝒜) : Matrix m m ℂ) = _
    rw [← map_mul, show (Pi.single ρ (Matrix.single i j (1 : ℂ)) *
        Pi.single ρ (Matrix.single k l (1 : ℂ)) : ∀ r, Matrix (Fin (d r)) (Fin (d r)) ℂ) =
        Pi.single ρ (Matrix.single i j 1 * Matrix.single k l 1) by
      ext r a b; by_cases h : r = ρ <;> [subst h; skip] <;> simp [*]]
    by_cases hjk : j = k
    · subst hjk; simp [E, eMat, Matrix.single_mul_single_same]
    · simp [E, hjk, Matrix.single_mul_single_of_ne]
  have hE_mul_ne {ρ ρ'} (hρ : ρ ≠ ρ') (i j k l) : E ρ i j * E ρ' k l = 0 := by
    change ((eMat ρ i j * eMat ρ' k l : 𝒜) : Matrix m m ℂ) = 0
    rw [← map_mul, show (Pi.single ρ (Matrix.single i j (1 : ℂ)) *
        Pi.single ρ' (Matrix.single k l (1 : ℂ)) : ∀ r, Matrix (Fin (d r)) (Fin (d r)) ℂ) = 0 by
      ext r a b; by_cases h1 : r = ρ <;> [subst h1; skip] <;> simp [*], map_zero]; rfl
  have hsum_E : ∑ ρ : Fin ℓ, ∑ i : Fin (d ρ), E ρ i i = 1 := by
    have h1 : (∑ ρ : Fin ℓ, ∑ i : Fin (d ρ), (Pi.single ρ (Matrix.single i i (1 : ℂ)) :
        ∀ ρ' : Fin ℓ, Matrix (Fin (d ρ')) (Fin (d ρ')) ℂ)) = 1 := by
      ext ρ a b; simp only [Finset.sum_apply, Pi.one_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single ρ (fun ρ' _ hρ' ↦ by simp [hρ']) (by simp)]
      simp only [Pi.single_eq_same, Matrix.sum_apply]
      rw [Finset.sum_eq_single a (fun i _ hi ↦ by simp [hi]) (by simp)]
      by_cases hab : a = b <;> simp [hab]
    simpa [E, eMat, map_sum] using congrArg 𝒜.subtype (congrArg π.symm h1)
  let i₀ (ρ : Fin ℓ) : Fin (d ρ) := ⟨0, hd ρ⟩
  let V₀ (ρ : Fin ℓ) := LinearMap.range (E ρ (i₀ ρ) (i₀ ρ)).toEuclideanLin
  let k (ρ : Fin ℓ) := Module.finrank ℂ (V₀ ρ); let b₀ (ρ : Fin ℓ) := stdOrthonormalBasis ℂ (V₀ ρ)
  let e : (Σ ρ : Fin ℓ, Fin (d ρ) × Fin (k ρ)) → EuclideanSpace ℂ m :=
    fun ⟨ρ, i, a⟩ ↦ (E ρ i (i₀ ρ)).toEuclideanLin (b₀ ρ a : EuclideanSpace ℂ m)
  have hV₀_idem : ∀ ρ, ∀ u ∈ V₀ ρ, (E ρ (i₀ ρ) (i₀ ρ)).toEuclideanLin u = u := by
    rintro ρ _ ⟨x, rfl⟩; rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hE_mul_same]; simp
  have hon : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]; rintro ⟨ρ, i, a⟩ ⟨ρ', i', a'⟩
    change ⟪(E ρ i (i₀ ρ)).toEuclideanLin (b₀ ρ a : EuclideanSpace ℂ m),
      (E ρ' i' (i₀ ρ')).toEuclideanLin (b₀ ρ' a' : EuclideanSpace ℂ m)⟫_ℂ = _
    rw [inner_toEuclideanLin_left, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hE_ct]
    by_cases hρ : ρ = ρ'
    · subst hρ; rw [hE_mul_same]; by_cases hi : i = i'
      · subst hi; simp only [↓reduceIte, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and]
        rw [hV₀_idem ρ _ (b₀ ρ a').2]; exact (orthonormal_iff_ite.mp (b₀ ρ).orthonormal) a a'
      · simp [hi]
    · rw [hE_mul_ne hρ]; simp [hρ]
  have hbot : (Submodule.span ℂ (Set.range e))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx
    have hcomp (ρ i) : (E ρ i i).toEuclideanLin x = 0 := by
      let z := (E ρ (i₀ ρ) i).toEuclideanLin x
      have hz_mem : z ∈ V₀ ρ := ⟨z, by
        dsimp [z]; rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hE_mul_same]; simp⟩
      have hz_orth (a : Fin (k ρ)) : ⟪b₀ ρ a, (⟨z, hz_mem⟩ : V₀ ρ)⟫_ℂ = 0 := by
        have hxa := (Submodule.mem_orthogonal _ _).mp hx _
          (Submodule.subset_span ⟨⟨ρ, i, a⟩, rfl⟩)
        change ⟪(E ρ i (i₀ ρ)).toEuclideanLin (b₀ ρ a : EuclideanSpace ℂ m), x⟫_ℂ = 0 at hxa
        rwa [inner_toEuclideanLin_left, hE_ct] at hxa
      have hz0 : z = 0 := congrArg Subtype.val
        (by rw [← (b₀ ρ).sum_repr' ⟨z, hz_mem⟩]; simp [hz_orth] : (⟨z, hz_mem⟩ : V₀ ρ) = 0)
      rw [show (E ρ i i).toEuclideanLin x = (E ρ i (i₀ ρ)).toEuclideanLin z by
        dsimp [z]; rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hE_mul_same]; simp,
        hz0, map_zero]
    have hsum_lin : (∑ ρ : Fin ℓ, ∑ i : Fin (d ρ), (E ρ i i).toEuclideanLin) = LinearMap.id := by
      simp_rw [← map_sum]; rw [hsum_E, Matrix.toLpLin_one]
    simpa [hcomp] using (congrArg (fun L : _ →ₗ[ℂ] _ ↦ L x) hsum_lin).symm
  let b := OrthonormalBasis.mkOfOrthogonalEqBot hon hbot
  have hb_coe : ⇑b = e := OrthonormalBasis.coe_of_orthogonal_eq_bot_mk hon hbot
  have hk_pos (ρ : Fin ℓ) : 0 < k ρ := by
    by_contra hle
    have h0 : E ρ (i₀ ρ) (i₀ ρ) = 0 := Matrix.toEuclideanLin.injective (LinearMap.ext fun y ↦ by
      have hy : (E ρ (i₀ ρ) (i₀ ρ)).toEuclideanLin y ∈ V₀ ρ := ⟨y, rfl⟩
      rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_not_pos hle), Submodule.mem_bot] at hy
      simpa using hy)
    have hpi := congrArg (fun x ↦ x ρ (i₀ ρ) (i₀ ρ))
      (congrArg π (Subtype.ext h0 : eMat ρ (i₀ ρ) (i₀ ρ) = 0))
    simp [eMat] at hpi
  have hEb_same (ρ i j i' a') :
      (E ρ i j).toEuclideanLin (b ⟨ρ, i', a'⟩) = if j = i' then b ⟨ρ, i, a'⟩ else 0 := by
    rw [hb_coe]; dsimp [e]; rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hE_mul_same]
    by_cases hj : j = i' <;> simp [hj]
  have hEb_ne {ρ ρ'} (hρ : ρ ≠ ρ') (i j i' a') :
      (E ρ i j).toEuclideanLin (b ⟨ρ', i', a'⟩) = 0 := by
    rw [hb_coe]; dsimp [e]
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hE_mul_ne hρ]; simp
  have htr (ρ i) : (E ρ i i).trace = (k ρ : ℂ) := by
    rw [matrix_trace_eq_sum_inner_onb b, Fintype.sum_sigma, Finset.sum_eq_single ρ
        (fun ρ' _ hρ' ↦ by simp [hEb_ne (Ne.symm hρ')]) (by simp), Fintype.sum_prod_type,
      Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [hEb_same, Ne.symm hi']) (by simp)]
    simp [hEb_same]
  exact ⟨E, fun _ _ _ ↦ rfl, fun ρ i j ↦ (eMat ρ i j).2, hE_mul_same, hE_mul_ne, k, hk_pos, b,
    hEb_same, hEb_ne, htr⟩

/-- **Mančinska–Roberson Lemma A.1**: every trace-preserving $*$-algebra isomorphism between
unital $*$-subalgebras of square complex matrices is implemented by conjugation by a unitary
matrix. -/
theorem exists_unitary_conj_of_trace_preserving_starAlgEquiv {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n] (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ))
    (ℬ : StarSubalgebra ℂ (Matrix n n ℂ)) (φ : 𝒜 ≃⋆ₐ[ℂ] ℬ)
    (htr : ∀ X : 𝒜, (φ X : Matrix n n ℂ).trace = (X : Matrix m m ℂ).trace) :
    ∃ U : Matrix n m ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ∀ X : 𝒜, (φ X : Matrix n n ℂ) = U * (X : Matrix m m ℂ) * Uᴴ := by
  classical
  obtain ⟨ℓ, d, hd, ⟨π⟩⟩ := exists_wedderburn_of_starSubalgebra 𝒜
  let dA := buildWedderburnDecomp 𝒜 hd π; let dB := buildWedderburnDecomp ℬ hd (φ.symm.trans π)
  have hk (ρ : Fin ℓ) : dA.k ρ = dB.k ρ :=
    Nat.cast_injective ((dA.trace_E_same ρ ⟨0, hd ρ⟩).symm.trans
      ((htr ⟨dA.E ρ ⟨0, hd ρ⟩ ⟨0, hd ρ⟩, dA.E_mem ρ _ _⟩).symm.trans (dB.trace_E_same ρ _)))
  let e_idx : (Σ ρ : Fin ℓ, Fin (d ρ) × Fin (dA.k ρ)) ≃
      (Σ ρ : Fin ℓ, Fin (d ρ) × Fin (dB.k ρ)) :=
    Equiv.sigmaCongrRight fun ρ ↦ Equiv.prodCongr (Equiv.refl _) (finCongr (hk ρ))
  let T : EuclideanSpace ℂ m ≃ₗᵢ[ℂ] EuclideanSpace ℂ n := dA.b.equiv dB.b e_idx
  let bm := (EuclideanSpace.basisFun m ℂ).toBasis; let bn := (EuclideanSpace.basisFun n ℂ).toBasis
  let U : Matrix n m ℂ := LinearMap.toMatrix bm bn T.toLinearMap
  let V : Matrix m n ℂ := LinearMap.toMatrix bn bm T.symm.toLinearMap
  have hUV_eq : V = Uᴴ := by
    ext j i; simp only [V, U, Matrix.conjTranspose_apply, LinearMap.toMatrix_apply, bm, bn,
      EuclideanSpace.basisFun_toBasis]
    change T.symm (EuclideanSpace.basisFun n ℂ i) j = star (T (EuclideanSpace.basisFun m ℂ j) i)
    rw [← EuclideanSpace.basisFun_inner m ℂ _ j, ← EuclideanSpace.basisFun_inner n ℂ _ i,
      ← inner_conj_symm]
    simpa using (T.inner_map_map (EuclideanSpace.basisFun m ℂ j)
      (T.symm (EuclideanSpace.basisFun n ℂ i))).symm
  have hVU : Uᴴ * U = 1 := by
    rw [← hUV_eq]; dsimp only [V, U]; rw [← LinearMap.toMatrix_comp bm bn bm,
      show T.symm.toLinearMap.comp T.toLinearMap = LinearMap.id by ext; simp,
      LinearMap.toMatrix_id]
  have hUV : U * Uᴴ = 1 := by
    rw [← hUV_eq]; dsimp only [V, U]; rw [← LinearMap.toMatrix_comp bn bm bn,
      show T.toLinearMap.comp T.symm.toLinearMap = LinearMap.id by ext; simp,
      LinearMap.toMatrix_id]
  have hcomm_E (ρ i j) : T.toLinearMap.comp (dA.E ρ i j).toEuclideanLin =
      (dB.E ρ i j).toEuclideanLin.comp T.toLinearMap := by
    refine dA.b.toBasis.ext fun ⟨ρ', i', a'⟩ ↦ ?_
    simp only [LinearMap.comp_apply, OrthonormalBasis.coe_toBasis]
    change T ((dA.E ρ i j).toEuclideanLin (dA.b ⟨ρ', i', a'⟩)) =
      (dB.E ρ i j).toEuclideanLin (T (dA.b ⟨ρ', i', a'⟩))
    rw [dA.b.equiv_apply_basis dB.b e_idx ⟨ρ', i', a'⟩,
      show e_idx ⟨ρ', i', a'⟩ = ⟨ρ', i', finCongr (hk ρ') a'⟩ from rfl]
    by_cases hρ : ρ = ρ'
    · subst hρ; rw [dA.toEuclideanLin_E_b_same, dB.toEuclideanLin_E_b_same]
      by_cases hj : j = i'
      · subst hj; simp only [↓reduceIte]
        exact (dA.b.equiv_apply_basis dB.b e_idx ⟨ρ, i, a'⟩).trans rfl
      · simp [hj]
    · rw [dA.toEuclideanLin_E_b_ne hρ, dB.toEuclideanLin_E_b_ne hρ, map_zero]
  have hconj_E (ρ i j) : dB.E ρ i j = U * dA.E ρ i j * Uᴴ := by
    have hmat := congrArg (LinearMap.toMatrix bm bn) (hcomm_E ρ i j)
    rw [LinearMap.toMatrix_comp bm bm bn, LinearMap.toMatrix_comp bm bn bn,
      Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.toMatrix_toLin, LinearMap.toMatrix_toLin] at hmat
    calc dB.E ρ i j = (dB.E ρ i j * U) * Uᴴ := by rw [Matrix.mul_assoc, hUV, Matrix.mul_one]
      _ = U * dA.E ρ i j * Uᴴ := by rw [← hmat, Matrix.mul_assoc]
  refine ⟨U, hVU, hUV, fun X ↦ ?_⟩
  let φ_val : 𝒜 →⋆ₐ[ℂ] Matrix n n ℂ := ℬ.subtype.comp φ.toStarAlgHom
  have hX := congrArg 𝒜.subtype (eq_sum_E_of_decomp π X)
  have hφX := congrArg φ_val (eq_sum_E_of_decomp π X)
  simp only [StarSubalgebra.subtype_apply, map_sum, map_smul] at hX hφX
  rw [show (φ X : Matrix n n ℂ) = φ_val X from rfl, hφX]; (conv_rhs => rw [hX])
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  exact Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ by
      rw [show φ_val (π.symm (Pi.single ρ (Matrix.single i j (1 : ℂ)))) = dB.E ρ i j from
        (dB.E_eq ρ i j).symm, hconj_E, ← dA.E_eq]

private def rankOneMat {m : Type*} (u v : EuclideanSpace ℂ m) : Matrix m m ℂ :=
  Matrix.of fun x y ↦ u x * star (v y)

private lemma rankOneMat_conjTranspose {m : Type*} (u v : EuclideanSpace ℂ m) :
    (rankOneMat u v)ᴴ = rankOneMat v u := by ext x y; simp [rankOneMat, mul_comm]

private lemma rankOneMat_mul_mul_rankOneMat {m : Type*} [Fintype m] [DecidableEq m]
    (u₁ v₁ v₂ u₂ : EuclideanSpace ℂ m) (Y : Matrix m m ℂ) :
    rankOneMat u₁ v₁ * Y * rankOneMat v₂ u₂ = ⟪v₁, Y.toEuclideanLin v₂⟫_ℂ • rankOneMat u₁ u₂ := by
  ext x y; simp only [Matrix.mul_apply, rankOneMat, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply', Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, Complex.star_def, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma rankOneMat_toEuclideanLin {m : Type*} [Fintype m] [DecidableEq m]
    (u v w : EuclideanSpace ℂ m) : (rankOneMat u v).toEuclideanLin w = ⟪v, w⟫_ℂ • u := by
  ext x; simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    rankOneMat, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply', Complex.star_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private def blockDiagMat {r m n : Type*} [DecidableEq r] (B : Matrix m n ℂ) :
    Matrix (r × m) (r × n) ℂ := Matrix.of fun p q ↦ if p.1 = q.1 then B p.2 q.2 else 0

private def krausLinearMap {m n ι : Type*} [Fintype ι] [Fintype m] (K : ι → Matrix m n ℂ) :
    Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun Y := ∑ s : ι, (K s)ᴴ * Y * K s
  map_add' A B := by simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c A := by simp [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

private lemma completelySPlus_of_kraus {m n : Type u} {ι : Type*} [Fintype m] [Fintype n]
    [Fintype ι] (K : ι → Matrix m n ℂ) :
    CompletelyKPreserving (fun {_} _ ↦ IsSPlus) (krausLinearMap K) := by
  classical
  intro r M hM; rw [isSPlus_iff] at hM ⊢
  rw [show blockTensorMap (krausLinearMap K) M =
      ∑ s : ι, (blockDiagMat (r := Fin r) (K s))ᴴ * M * blockDiagMat (r := Fin r) (K s) by
    ext ⟨a, x⟩ ⟨b, y⟩; simp only [blockTensorMap_apply, krausLinearMap, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_eq_single b (fun b' _ hb' ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [blockDiagMat, hb']) (by simp)]
    simp_rw [Finset.sum_mul]; conv_rhs => rw [Finset.sum_comm]
    rw [Finset.sum_eq_single a (fun a' _ ha' ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp [blockDiagMat, ha']) (by simp)]
    simp [blockDiagMat]]
  exact Finset.sum_induction _ (fun A ↦ Matrix.PosSemidef A) (fun _ _ ha hb ↦ ha.add hb)
    Matrix.PosSemidef.zero fun s _ ↦ hM.conjTranspose_mul_mul_same _

/-- **Mančinska–Roberson Lemma A.4**: every unital $*$-subalgebra of `Matrix m m ℂ` admits a
completely positive, trace-preserving, unital orthogonal projection onto it with respect to the
Hilbert--Schmidt inner product. -/
theorem exists_orthoProj_cp_tp_unital_of_starSubalgebra {m : Type u} [Fintype m] [DecidableEq m]
    (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ)) :
    ∃ P : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ,
      CompletelyKPreserving (fun {_} _ ↦ IsSPlus) P ∧ IsUnital P ∧ IsTracePreserving P ∧
      hsAdjoint P = P ∧ (∀ Y : Matrix m m ℂ, P Y ∈ 𝒜) ∧ (∀ X ∈ 𝒜, P X = X) := by
  classical
  obtain ⟨ℓ, d, hd, ⟨π⟩⟩ := exists_wedderburn_of_starSubalgebra 𝒜
  let dA := buildWedderburnDecomp 𝒜 hd π
  let K : (Σ ρ : Fin ℓ, Fin (dA.k ρ) × Fin (dA.k ρ)) → Matrix m m ℂ :=
    fun ⟨ρ, a, b⟩ ↦ ((Real.sqrt (dA.k ρ : ℝ) : ℂ)⁻¹) •
      ∑ i : Fin (d ρ), rankOneMat (dA.b ⟨ρ, i, a⟩) (dA.b ⟨ρ, i, b⟩)
  have hK_ct (ρ a b) : (K ⟨ρ, a, b⟩)ᴴ = K ⟨ρ, b, a⟩ := by
    simp only [K, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, rankOneMat_conjTranspose]
    congr 1; simp
  let P : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ := krausLinearMap K
  have hrank_sum_E (ρ) (i j : Fin (d ρ)) :
      ∑ a : Fin (dA.k ρ), rankOneMat (dA.b ⟨ρ, i, a⟩) (dA.b ⟨ρ, j, a⟩) = dA.E ρ i j := by
    apply Matrix.toEuclideanLin.injective; refine dA.b.toBasis.ext fun ⟨ρ', j', c'⟩ ↦ ?_
    simp only [OrthonormalBasis.coe_toBasis, map_sum, LinearMap.sum_apply,
      rankOneMat_toEuclideanLin, orthonormal_iff_ite.mp dA.b.orthonormal]
    by_cases hρ : ρ = ρ'
    · subst hρ; rw [dA.toEuclideanLin_E_b_same]; by_cases hj : j = j'
      · subst hj; simp only [↓reduceIte]
        rw [Finset.sum_eq_single c' (fun a _ ha ↦ by simp [ha]) (by simp)]; simp
      · simp [hj]
    · rw [dA.toEuclideanLin_E_b_ne hρ]; simp [hρ]
  have htr_YE (Y : Matrix m m ℂ) (ρ : Fin ℓ) (i j : Fin (d ρ)) : (Y * dA.E ρ j i).trace =
      ∑ b : Fin (dA.k ρ), ⟪dA.b ⟨ρ, i, b⟩, Y.toEuclideanLin (dA.b ⟨ρ, j, b⟩)⟫_ℂ := by
    rw [matrix_trace_eq_sum_inner_onb dA.b]
    simp_rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [Fintype.sum_sigma, Finset.sum_eq_single ρ (fun ρ' _ hρ' ↦ by
        simp [dA.toEuclideanLin_E_b_ne (Ne.symm hρ')]) (by simp), Fintype.sum_prod_type,
      Finset.sum_eq_single i (fun k _ hk ↦ by simp [dA.toEuclideanLin_E_b_same, Ne.symm hk])
        (by simp)]
    simp [dA.toEuclideanLin_E_b_same]
  have hP_formula (Y : Matrix m m ℂ) : P Y = ∑ ρ : Fin ℓ, ((dA.k ρ : ℂ)⁻¹) •
      ∑ i : Fin (d ρ), ∑ j : Fin (d ρ), (Y * dA.E ρ j i).trace • dA.E ρ i j := by
    change ∑ s, (K s)ᴴ * Y * K s = _; rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_; rw [Fintype.sum_prod_type]
    have hcoeff : ((Real.sqrt (dA.k ρ : ℝ) : ℂ)⁻¹) * ((Real.sqrt (dA.k ρ : ℝ) : ℂ)⁻¹) =
        (dA.k ρ : ℂ)⁻¹ := by
      rw [← mul_inv, show ((Real.sqrt (dA.k ρ : ℝ) : ℂ)) * (Real.sqrt (dA.k ρ : ℝ) : ℂ) =
        (dA.k ρ : ℂ) by norm_cast; exact Real.mul_self_sqrt (Nat.cast_nonneg _)]
    have hterm (a b : Fin (dA.k ρ)) : (K ⟨ρ, a, b⟩)ᴴ * Y * K ⟨ρ, a, b⟩ =
        ((dA.k ρ : ℂ)⁻¹) • ∑ i : Fin (d ρ), ∑ j : Fin (d ρ),
          ⟪dA.b ⟨ρ, i, a⟩, Y.toEuclideanLin (dA.b ⟨ρ, j, a⟩)⟫_ℂ •
            rankOneMat (dA.b ⟨ρ, i, b⟩) (dA.b ⟨ρ, j, b⟩) := by
      rw [hK_ct]; dsimp [K]; simp only [Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum,
        Matrix.sum_mul, Matrix.mul_sum, smul_smul, ← mul_assoc, hcoeff,
        rankOneMat_mul_mul_rankOneMat]; exact Finset.sum_comm
    simp_rw [hterm, ← Finset.smul_sum]; congr 1
    rw [sum_swap_4 (f := fun a b i j ↦ ⟪dA.b ⟨ρ, i, a⟩, Y.toEuclideanLin (dA.b ⟨ρ, j, a⟩)⟫_ℂ •
      rankOneMat (dA.b ⟨ρ, i, b⟩) (dA.b ⟨ρ, j, b⟩))]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [← Finset.smul_sum, hrank_sum_E, ← Finset.sum_smul, htr_YE]
  have htr_E (ρ : Fin ℓ) (a b : Fin (d ρ)) :
      (dA.E ρ a b).trace = if a = b then (dA.k ρ : ℂ) else 0 := by
    by_cases hab : a = b
    · subst hab; simp [dA.trace_E_same]
    · rw [show dA.E ρ a b = dA.E ρ a a * dA.E ρ a b by rw [dA.E_mul_same]; simp,
        Matrix.trace_mul_comm, dA.E_mul_same]; simp [hab, Ne.symm hab]
  have hP_fix : ∀ X ∈ 𝒜, P X = X := fun X hX ↦ by
    have hX_val : X = ∑ ρ, ∑ i, ∑ j, π ⟨X, hX⟩ ρ i j • dA.E ρ i j := by
      simpa [dA.E_eq] using congrArg 𝒜.subtype (eq_sum_E_of_decomp π ⟨X, hX⟩)
    have hP_E (ρ' i' j') : P (dA.E ρ' i' j') = dA.E ρ' i' j' := by
      rw [hP_formula, Finset.sum_eq_single ρ'
        (fun ρ _ hρ ↦ by simp [dA.E_mul_ne hρ.symm]) (by simp)]
      simp_rw [dA.E_mul_same]
      rw [Finset.sum_eq_single i' (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by
          by_cases hj : j' = j <;> simp [hj, htr_E, hi.symm]) (by simp),
        Finset.sum_eq_single j' (fun j _ hj ↦ by simp [hj.symm]) (by simp)]
      simp [htr_E, (dA.hk_pos ρ').ne']
    (conv_lhs => rw [hX_val]); simp_rw [map_sum, map_smul, hP_E]; exact hX_val.symm
  have hadj : hsAdjoint P = P := by
    symm; rw [hsAdjoint_eq_iff]; intro A B
    simp only [P, krausLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Matrix.mul_sum,
      Matrix.trace_sum, Matrix.conjTranspose_sum, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Matrix.conjTranspose_mul, hK_ct, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have hP_mem (Y : Matrix m m ℂ) : P Y ∈ 𝒜 := by
    rw [hP_formula Y]
    exact 𝒜.toSubalgebra.sum_mem fun ρ _ ↦ 𝒜.smul_mem (𝒜.toSubalgebra.sum_mem fun i _ ↦
      𝒜.toSubalgebra.sum_mem fun j _ ↦ 𝒜.smul_mem (dA.E_mem ρ i j) _) _
  exact ⟨P, completelySPlus_of_kraus K, hP_fix 1 𝒜.one_mem,
    by rw [isTracePreserving_iff_hsAdjoint_one, hadj, hP_fix 1 𝒜.one_mem], hadj, hP_mem, hP_fix⟩

private lemma basisAdj_apply_eq {m : Type*} [Fintype m] [DecidableEq m]
    (W : AssociationScheme.CoherentAlgebra m) {c : Quotient W.pairSetoid} {x y : m}
    (h : Quotient.mk W.pairSetoid (x, y) = c) : W.basisAdj c x y = 1 :=
  W.basisAdj_def c ▸ AssociationScheme.relAdjMatrix_apply_of_mem h
private lemma basisAdj_apply_ne {m : Type*} [Fintype m] [DecidableEq m]
    (W : AssociationScheme.CoherentAlgebra m) {c : Quotient W.pairSetoid} {x y : m}
    (h : Quotient.mk W.pairSetoid (x, y) ≠ c) : W.basisAdj c x y = 0 :=
  W.basisAdj_def c ▸ AssociationScheme.relAdjMatrix_apply_of_notMem h
private lemma basisAdj_trace_mul_conjTranspose_same {m : Type*} [Fintype m] [DecidableEq m]
    (W : AssociationScheme.CoherentAlgebra m) (c : Quotient W.pairSetoid) :
    (W.basisAdj c * (W.basisAdj c)ᴴ).trace =
      (Nat.card {p : m × m // Quotient.mk W.pairSetoid p = c} : ℂ) := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp_rw [show ∀ x y : m, W.basisAdj c x y * star (W.basisAdj c x y) =
      if Quotient.mk W.pairSetoid (x, y) = c then (1 : ℂ) else 0 by
    intro x y; by_cases h : Quotient.mk W.pairSetoid (x, y) = c <;>
      [simp [basisAdj_apply_eq W h, h]; simp [basisAdj_apply_ne W h, h]],
    ← Fintype.sum_prod_type', Finset.sum_boole]
  congr 1; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
private lemma basisAdj_trace_mul_conjTranspose_ne {m : Type*} [Fintype m] [DecidableEq m]
    (W : AssociationScheme.CoherentAlgebra m) {c d : Quotient W.pairSetoid} (hcd : c ≠ d) :
    (W.basisAdj c * (W.basisAdj d)ᴴ).trace = 0 := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases h1 : Quotient.mk W.pairSetoid (x, y) = c
  · rw [basisAdj_apply_ne W (fun h ↦ hcd (h1.symm.trans h)), star_zero, mul_zero]
  · rw [basisAdj_apply_ne W h1, zero_mul]

private lemma orthoProj_coherentAlgebra_single {m : Type*} [Fintype m] [DecidableEq m]
    (W : AssociationScheme.CoherentAlgebra m) (P : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hadj : hsAdjoint P = P) (hmem : ∀ Y : Matrix m m ℂ, P Y ∈ W)
    (hfix : ∀ X ∈ W, P X = X) (i j : m) :
    P (Matrix.single i j 1) = ((Nat.card {p : m × m //
      Quotient.mk W.pairSetoid p = Quotient.mk W.pairSetoid (i, j)} : ℝ)⁻¹ : ℂ) •
        W.basisAdj (Quotient.mk W.pairSetoid (i, j)) := by
  classical
  let _ : Fintype (Quotient W.pairSetoid) := Fintype.ofFinite _
  let c := Quotient.mk W.pairSetoid (i, j)
  obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (W.span_basisAdj ▸ W.mem_toSubmodule.mpr (hmem (Matrix.single i j 1)))
  have htr_eq (d : Quotient W.pairSetoid) :
      α d * (Nat.card {p : m × m // Quotient.mk W.pairSetoid p = d} : ℂ) =
        if c = d then 1 else 0 := by
    have hlhs : ((P (Matrix.single i j 1)) * (W.basisAdj d)ᴴ).trace =
        α d * (Nat.card {p : m × m // Quotient.mk W.pairSetoid p = d} : ℂ) := by
      rw [← hα, Finset.sum_mul, Matrix.trace_sum]; simp_rw [Matrix.smul_mul, Matrix.trace_smul]
      rw [Finset.sum_eq_single d (fun _ _ hd' ↦ by simp [basisAdj_trace_mul_conjTranspose_ne W hd'])
          (by simp), basisAdj_trace_mul_conjTranspose_same W d, smul_eq_mul]
    rw [← hlhs, hsAdjoint_trace_mul_conjTranspose, hadj, hfix _ (W.basisAdj_mem d)]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.single_apply]
    rw [Finset.sum_eq_single i (fun _ _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha.symm])
        (by simp), Finset.sum_eq_single j (fun _ _ hb ↦ by simp [hb.symm]) (by simp)]
    by_cases hcd : c = d
    · subst hcd; rw [basisAdj_apply_eq W (rfl : Quotient.mk W.pairSetoid (i, j) = c)]; simp
    · simp [basisAdj_apply_ne W hcd, hcd]
  have hcard_ne (d : Quotient W.pairSetoid) :
      (Nat.card {p : m × m // Quotient.mk W.pairSetoid p = d} : ℂ) ≠ 0 := by
    let _ : Nonempty {p : m × m // Quotient.mk W.pairSetoid p = d} := ⟨⟨d.out, Quotient.out_eq d⟩⟩
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [← hα, Finset.sum_eq_single c
    (fun d _ hd ↦ by
      have hd_eq := htr_eq d; simp only [hd.symm, ↓reduceIte, mul_eq_zero] at hd_eq
      simp [hd_eq.resolve_right (hcard_ne d)]) (by simp)]
  have hc := htr_eq c; simp only [↓reduceIte] at hc
  rw [show α c = ((Nat.card {p : m × m // Quotient.mk W.pairSetoid p = c} : ℝ)⁻¹ : ℂ) from by
    push_cast; exact (mul_eq_one_iff_eq_inv₀ (hcard_ne c)).mp hc]

private lemma entry_zero_or_one_of_hadamard_idem {n : Type*} (M : Matrix n n ℂ)
    (hM : M ⊙ M = M) (a b : n) : M a b = 0 ∨ M a b = 1 := by
  have h := congrArg (fun Z : Matrix n n ℂ ↦ Z a b) hM; simp only [Matrix.hadamard_apply] at h
  rcases mul_eq_zero.mp (by linear_combination h : M a b * (M a b - 1) = 0) with h0 | h1
  · exact .inl h0
  · exact .inr (sub_eq_zero.mp h1)

end TraceAndMatrixStructure

section MainEquivalences

private lemma map_conjTranspose_of_completelySPlus {m n : Type u} [Fintype m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hcp : CompletelyKPreserving (fun {_} _ ↦ IsSPlus) Φ) (X : Matrix m m ℂ) :
    Φ Xᴴ = (Φ X)ᴴ := by
  let _ := Classical.decEq m; let _ := Classical.decEq n
  have hpsd : (choiMatrix Φ).PosSemidef := ((completely_sPlus_preserving_tfae Φ).out 3 2).mp hcp
  ext a b; rw [Matrix.conjTranspose_apply, apply_eq_sum_choiMatrix, apply_eq_sum_choiMatrix]
  simp_rw [star_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hct : choiMatrix Φ (i, a) (j, b) = star (choiMatrix Φ (j, b) (i, a)) := by
    simpa [Matrix.conjTranspose_apply] using
      (congrArg (fun M : Matrix (m × n) (m × n) ℂ ↦ M (i, a) (j, b)) hpsd.isHermitian.eq).symm
  rw [Matrix.conjTranspose_apply, star_mul', hct]

private lemma doublyStochastic_hadamard_of_fixed {m n : Type*} [Finite m] [Fintype n]
    [DecidableEq m] (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hnonneg : ∀ (i j : m) (a b : n),
      (choiMatrix Φ (i, a) (j, b)).im = 0 ∧ 0 ≤ (choiMatrix Φ (i, a) (j, b)).re)
    (hJ1 : Φ (allOnes m) = allOnes n) (hJ2 : hsAdjoint Φ (allOnes n) = allOnes m)
    {X : Matrix m m ℂ} {Y : Matrix n n ℂ} (hΦ : Φ X = Y) (hadj : hsAdjoint Φ Y = X) :
    (∀ W : Matrix m m ℂ, Φ (X ⊙ W) = Y ⊙ Φ W) ∧
      (∀ Z : Matrix n n ℂ, hsAdjoint Φ (Y ⊙ Z) = X ⊙ hsAdjoint Φ Z) := by
  let _ := Fintype.ofFinite m; let C := choiMatrix Φ
  have hrow (a b : n) : (∑ i : m, ∑ j : m, C (i, a) (j, b)) = 1 := by
    have h := congrArg (fun M ↦ M a b) hJ1; rw [apply_eq_sum_choiMatrix] at h
    simpa [C, choiMatrix_apply] using h
  have hcol (i j : m) : (∑ a : n, ∑ b : n, C (i, a) (j, b)) = 1 := by
    have h := congrArg (fun M : Matrix m m ℂ ↦ star (M i j)) hJ2
    rw [hsAdjoint_apply] at h; simpa [C, choiMatrix_apply, star_sum] using h
  have hadj_e (i j : m) : (∑ a : n, ∑ b : n, C (i, a) (j, b) * Y a b) = X i j := by
    have h := congrArg (fun M : Matrix m m ℂ ↦ M i j) hadj; rw [hsAdjoint_apply] at h
    refine (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_).trans h
    have him : (Φ (Matrix.single i j 1) a b).im = 0 := by
      simpa [choiMatrix_apply] using (hnonneg i j a b).1
    rw [show C (i, a) (j, b) = star (Φ (Matrix.single i j 1) a b) from
      Complex.ext (by simp [C, choiMatrix_apply]) (by simp [C, choiMatrix_apply, him])]
  have hsum_zero : ∑ i : m, ∑ j : m, ∑ a : n, ∑ b : n,
      C (i, a) (j, b) * (star (Y a b - X i j) * (Y a b - X i j)) = 0 := by
    have hs1 : (∑ i, ∑ j, ∑ a, ∑ b, C (i, a) (j, b) * (star (Y a b) * Y a b)) =
        ∑ a, ∑ b, star (Y a b) * Y a b := (sum_swap_4 _).trans <| Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ by simp_rw [← Finset.sum_mul]; rw [hrow a b, one_mul]
    have hs2 : (∑ i, ∑ j, ∑ a, ∑ b, C (i, a) (j, b) * (star (Y a b) * X i j)) =
        ∑ a, ∑ b, star (Y a b) * Y a b := (sum_swap_4 _).trans <| Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ by
        rw [← hΦ, apply_eq_sum_choiMatrix, Finset.mul_sum]; simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hs3 : (∑ i, ∑ j, ∑ a, ∑ b, C (i, a) (j, b) * (star (X i j) * Y a b)) =
        ∑ i, ∑ j, star (X i j) * X i j := Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by
        rw [← hadj_e i j, Finset.mul_sum]; simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hs4 : (∑ i, ∑ j, ∑ a, ∑ b, C (i, a) (j, b) * (star (X i j) * X i j)) =
        ∑ i, ∑ j, star (X i j) * X i j := Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by simp_rw [← Finset.sum_mul]; rw [hcol i j, one_mul]
    simp_rw [show ∀ (i j : m) (a b : n),
        C (i, a) (j, b) * (star (Y a b - X i j) * (Y a b - X i j)) =
        C (i, a) (j, b) * (star (Y a b) * Y a b) - C (i, a) (j, b) * (star (Y a b) * X i j) -
        C (i, a) (j, b) * (star (X i j) * Y a b) + C (i, a) (j, b) * (star (X i j) * X i j) by
      intro i j a b; simp only [star_sub]; ring, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hs1, hs2, hs3, hs4]; ring
  have hre_zero : ∑ p : m × m × n × n, (C (p.1, p.2.2.1) (p.2.1, p.2.2.2)).re *
      Complex.normSq (Y p.2.2.1 p.2.2.2 - X p.1 p.2.1) = 0 := by
    have hre := congrArg Complex.re hsum_zero
    simp only [Complex.zero_re, Complex.re_sum, Fintype.sum_prod_type] at hre ⊢
    refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_).trans hre
    rw [show star (Y a b - X i j) * (Y a b - X i j) =
        ((Complex.normSq (Y a b - X i j) : ℝ) : ℂ) by
          rw [Complex.star_def, mul_comm, Complex.mul_conj],
      Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, mul_zero, sub_zero]
  have hhad := (linearMap_hadamard_eq_iff Φ X Y).mpr fun i j a b hne ↦ by
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ mul_nonneg
      (hnonneg p.1 p.2.1 p.2.2.1 p.2.2.2).2 (Complex.normSq_nonneg _)).mp
      hre_zero (i, j, a, b) (Finset.mem_univ _)
    exact Complex.ext ((mul_eq_zero.mp h4).resolve_right
      (mt Complex.normSq_eq_zero.mp (sub_ne_zero.mpr hne))) (hnonneg i j a b).1
  exact ⟨hhad, (linearMap_hadamard_iff_hsAdjoint Φ X Y).mp hhad⟩

private lemma hsAdjoint_permActLinearMap {t : ℕ} {V : Type*} [Fintype V]
    (σ : Equiv.Perm (Fin (2 * t))) :
    hsAdjoint (permActLinearMap t V σ) = permActLinearMap t V σ⁻¹ := by
  symm; rw [hsAdjoint_eq_iff]; intro X Y
  simp only [trace_mul_conjTranspose', permActLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
    permActMatrix_apply, inv_inv]
  let e : (Fin t → V) × (Fin t → V) ≃ (Fin (2 * t) → V) :=
    ⟨fun p ↦ concatTuple p.1 p.2, fun w ↦ (splitLeft w, splitRight w),
      fun p ↦ Prod.ext (splitLeft_concatTuple p.1 p.2) (splitRight_concatTuple p.1 p.2),
      concatTuple_split⟩
  let eσ : (Fin (2 * t) → V) ≃ (Fin (2 * t) → V) := ⟨fun w k ↦ w (σ⁻¹ k), fun w k ↦ w (σ k),
    fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (e.trans (eσ.trans e.symm)) _ _ fun p ↦ ?_
  have hL : (e.trans (eσ.trans e.symm)) p = (splitLeft fun k ↦ concatTuple p.1 p.2 (σ⁻¹ k),
    splitRight fun k ↦ concatTuple p.1 p.2 (σ⁻¹ k)) := rfl
  have hR : (fun k ↦ concatTuple ((e.trans (eσ.trans e.symm)) p).1
      ((e.trans (eσ.trans e.symm)) p).2 (σ k)) = concatTuple p.1 p.2 := by
    rw [hL]; ext k; rw [concatTuple_split]; simp
  rw [hR, splitLeft_concatTuple, splitRight_concatTuple, hL]

private lemma hsAdjoint_hadamardLeftLinearMap_nat {t : ℕ} {V : Type*} [Fintype V]
    (A : BilabelledGraph t t) (G : SimpleGraph V) :
    hsAdjoint (hadamardLeftLinearMap (A.homTensor G)) =
      hadamardLeftLinearMap (A.homTensor G) := by
  symm; rw [hsAdjoint_eq_iff]; intro X Y; simp only [trace_mul_conjTranspose']
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change (A.homTensor G i j * X i j) * star (Y i j) = X i j * star (A.homTensor G i j * Y i j)
  rw [star_mul', show star (A.homTensor G i j) = A.homTensor G i j by
    simp [BilabelledGraph.homTensor_apply]]; ring

private def conjLinearMap {m n : Type*} [Fintype m] (U : Matrix n m ℂ) :
    Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X := U * X * Uᴴ
  map_add' A B := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by simp [Matrix.mul_smul, Matrix.smul_mul]

private lemma hsAdjoint_conjLinearMap {m n : Type*} [Fintype m] [Fintype n]
    (U : Matrix n m ℂ) : hsAdjoint (conjLinearMap U) = conjLinearMap Uᴴ := by
  symm; rw [hsAdjoint_eq_iff]; intro X Y
  simp only [conjLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]

private lemma completelySPlus_conjLinearMap {m n : Type u} [Fintype m] [Fintype n]
    (U : Matrix n m ℂ) : CompletelyKPreserving (fun {_} _ ↦ IsSPlus) (conjLinearMap U) := by
  rw [show conjLinearMap U = krausLinearMap (fun _ : Fin 1 ↦ Uᴴ) by
    ext X a b; simp [conjLinearMap, krausLinearMap]]
  exact completelySPlus_of_kraus _

private lemma orthoProj_comm_of_hsAdjoint {m : Type*} [Fintype m]
    {P L L_adj : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ} (hPadj : hsAdjoint P = P)
    (hLadj : hsAdjoint L = L_adj) (hPL : P.comp (L.comp P) = L.comp P)
    (hPL' : P.comp (L_adj.comp P) = L_adj.comp P) : P.comp L = L.comp P := by
  have h := congrArg hsAdjoint hPL'
  rw [hsAdjoint_comp, hsAdjoint_comp, hPadj, ← hLadj, hsAdjoint_hsAdjoint, LinearMap.comp_assoc]
    at h
  exact h.symm.trans hPL

private lemma build_isSPlusIsoMap_from_equiv {t : ℕ} {V W : Type u} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    (𝒜 : StarSubalgebra ℂ (Matrix (Fin t → V) (Fin t → V) ℂ))
    (ℬ : StarSubalgebra ℂ (Matrix (Fin t → W) (Fin t → W) ℂ)) (φ : 𝒜 ≃⋆ₐ[ℂ] ℬ)
    (htr : ∀ X : 𝒜, (φ X : Matrix (Fin t → W) (Fin t → W) ℂ).trace =
      (X : Matrix (Fin t → V) (Fin t → V) ℂ).trace)
    (hJ_A : allOnes (Fin t → V) ∈ 𝒜)
    (hJ : (φ ⟨allOnes (Fin t → V), hJ_A⟩ : Matrix (Fin t → W) (Fin t → W) ℂ) =
      allOnes (Fin t → W))
    (hatom_mem_A : ∀ (A : BilabelledGraph t t), IsAtomic A → ∀ M ∈ 𝒜, A.homTensor G ⊙ M ∈ 𝒜)
    (hatom_had : ∀ (A : BilabelledGraph t t) (hA : IsAtomic A) (M : 𝒜),
      (φ ⟨A.homTensor G ⊙ M.1, hatom_mem_A A hA M.1 M.2⟩ : Matrix (Fin t → W) (Fin t → W) ℂ) =
        A.homTensor H ⊙ (φ M : Matrix (Fin t → W) (Fin t → W) ℂ))
    (hperm_mem_A : ∀ (σ : Equiv.Perm (Fin (2 * t)))
      (M : Matrix (Fin t → V) (Fin t → V) ℂ), M ∈ 𝒜 → permActMatrix σ M ∈ 𝒜)
    (hperm : ∀ (σ : Equiv.Perm (Fin (2 * t))) (M : 𝒜),
      (φ ⟨permActMatrix σ M.1, hperm_mem_A σ M.1 M.2⟩ : Matrix (Fin t → W) (Fin t → W) ℂ) =
        permActMatrix σ (φ M : Matrix (Fin t → W) (Fin t → W) ℂ)) :
    ∃ (Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ)
      (P : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → V) (Fin t → V) ℂ)
      (φHat : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ),
      Φ = φHat.comp P ∧ hsAdjoint P = P ∧ (∀ Y, P Y ∈ 𝒜) ∧ (∀ X ∈ 𝒜, P X = X) ∧
      (∀ X : 𝒜, φHat X.1 = (φ X : Matrix (Fin t → W) (Fin t → W) ℂ)) ∧
      IsKIsomorphismMap (fun {_} _ ↦ IsSPlus) t G H Φ := by
  obtain ⟨U, hVU, _, hφU⟩ := exists_unitary_conj_of_trace_preserving_starAlgEquiv 𝒜 ℬ φ htr
  obtain ⟨P, hPcp, _, _, hPadj, hPmem, hPfix⟩ := exists_orthoProj_cp_tp_unital_of_starSubalgebra 𝒜
  let φHat := conjLinearMap U; let Φ := φHat.comp P
  have hP_had (A) (hA : IsAtomic A) : P.comp (hadamardLeftLinearMap (A.homTensor G)) =
      (hadamardLeftLinearMap (A.homTensor G)).comp P := orthoProj_comm_of_hsAdjoint hPadj
    (hsAdjoint_hadamardLeftLinearMap_nat A G)
    (LinearMap.ext fun X ↦ hPfix _ (hatom_mem_A A hA _ (hPmem X)))
    (LinearMap.ext fun X ↦ hPfix _ (hatom_mem_A A hA _ (hPmem X)))
  have hP_perm (σ) : P.comp (permActLinearMap t V σ) = (permActLinearMap t V σ).comp P :=
    orthoProj_comm_of_hsAdjoint hPadj (hsAdjoint_permActLinearMap σ)
      (LinearMap.ext fun X ↦ hPfix _ (hperm_mem_A σ _ (hPmem X)))
      (LinearMap.ext fun X ↦ hPfix _ (hperm_mem_A σ⁻¹ _ (hPmem X)))
  refine ⟨Φ, P, φHat, rfl, hPadj, hPmem, hPfix, fun X ↦ (hφU X).symm, ⟨fun r M hM ↦ by
      rw [blockTensorMap_comp]; exact completelySPlus_conjLinearMap U r _ (hPcp r M hM),
    fun A hA X ↦ by
      rw [show Φ (A.homTensor G ⊙ X) = φHat ((P.comp (hadamardLeftLinearMap (A.homTensor G))) X)
        from rfl, hP_had A hA]; change U * (A.homTensor G ⊙ P X) * Uᴴ = _
      rw [← hφU ⟨_, hatom_mem_A A hA _ (hPmem X)⟩, hatom_had A hA ⟨_, hPmem X⟩, hφU]; rfl,
    ⟨by change φHat (P _) = _; rw [hPfix _ hJ_A]; change U * allOnes _ * Uᴴ = _
        rw [← hφU ⟨_, hJ_A⟩]; exact hJ,
     by have h1 : hsAdjoint φHat (allOnes (Fin t → W)) = allOnes (Fin t → V) := by
          rw [show φHat = conjLinearMap U from rfl, hsAdjoint_conjLinearMap]
          dsimp [conjLinearMap]; simp only [Matrix.conjTranspose_conjTranspose]
          rw [hJ.symm.trans (hφU ⟨_, hJ_A⟩)]; simp only [Matrix.mul_assoc]
          rw [hVU, Matrix.mul_one, ← Matrix.mul_assoc, hVU, Matrix.one_mul]
        rw [hsAdjoint_comp, LinearMap.comp_apply, h1, hPadj]; exact hPfix _ hJ_A⟩,
    fun σ X ↦ by
      rw [show Φ (permActMatrix σ X) = φHat ((P.comp (permActLinearMap t V σ)) X) from rfl,
        hP_perm σ]; change U * permActMatrix σ (P X) * Uᴴ = _
      rw [← hφU ⟨_, hperm_mem_A σ _ (hPmem X)⟩, hperm σ ⟨_, hPmem X⟩, hφU]; rfl⟩⟩

private def fixedStarSubalgebra {m n : Type u} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hcp : CompletelyKPreserving (fun {_} _ ↦ IsSPlus) Φ) (htp : IsTracePreserving Φ)
    (hunital : IsUnital Φ) (hcp_adj : CompletelyKPreserving (fun {_} _ ↦ IsSPlus) (hsAdjoint Φ))
    (htp_adj : IsTracePreserving (hsAdjoint Φ)) (hunital_adj : IsUnital (hsAdjoint Φ))
    (ℬ : StarSubalgebra ℂ (Matrix n n ℂ)) : StarSubalgebra ℂ (Matrix m m ℂ) where
  carrier := {X | hsAdjoint Φ (Φ X) = X ∧ Φ X ∈ ℬ}
  mul_mem' := fun {X₁ X₂} ⟨ha1, hb1⟩ ⟨ha2, hb2⟩ ↦ by
    have hm := (mul_eq_of_cp_tp_unital_adjoint_hetero Φ hcp htp hunital rfl ha1 X₂).1
    have h2 := (mul_eq_of_cp_tp_unital_adjoint_hetero (hsAdjoint Φ) hcp_adj htp_adj
      hunital_adj ha1 (by rw [hsAdjoint_hsAdjoint]) (Φ X₂)).1
    exact ⟨by rw [hm, h2, ha1, ha2], by rw [hm]; exact ℬ.mul_mem hb1 hb2⟩
  one_mem' := ⟨by rw [hunital, hunital_adj], by change Φ 1 ∈ ℬ; rw [hunital]; exact ℬ.one_mem⟩
  add_mem' := fun ⟨ha1, hb1⟩ ⟨ha2, hb2⟩ ↦
    ⟨by rw [map_add, map_add, ha1, ha2], by rw [map_add]; exact ℬ.add_mem hb1 hb2⟩
  zero_mem' := ⟨by simp, by change Φ 0 ∈ ℬ; rw [map_zero]; exact ℬ.zero_mem⟩
  algebraMap_mem' c := ⟨by
    change hsAdjoint Φ (Φ (algebraMap ℂ _ c)) = _
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, hunital, hunital_adj], by
    change Φ (algebraMap ℂ _ c) ∈ ℬ
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hunital]; exact ℬ.smul_mem ℬ.one_mem c⟩
  star_mem' := fun {X} ⟨ha, hb⟩ ↦ ⟨by
    change hsAdjoint Φ (Φ Xᴴ) = Xᴴ; rw [map_conjTranspose_of_completelySPlus Φ hcp,
      map_conjTranspose_of_completelySPlus (hsAdjoint Φ) hcp_adj, ha], by
    change Φ Xᴴ ∈ ℬ; rw [map_conjTranspose_of_completelySPlus Φ hcp]; exact ℬ.star_mem' hb⟩

private lemma partialCoherentAlgebra_fixed_by_isSPlusIsoMap {t : ℕ} {V W : Type u}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    {Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ}
    (hΦ : IsKIsomorphismMap (fun {_} _ ↦ IsSPlus) t G H Φ) :
    ∀ X ∈ partialCoherentAlgebra t G,
      hsAdjoint Φ (Φ X) = X ∧ Φ X ∈ partialCoherentAlgebra t H := by
  have hΦadj := (isKIsomorphismMap_iff_hsAdjoint _ (Or.inl fun _ ↦ Iff.rfl) t G H Φ).mp hΦ
  let 𝒜₀ := fixedStarSubalgebra Φ hΦ.completely_kPreserving hΦ.isTracePreserving hΦ.isUnital
    hΦadj.completely_kPreserving hΦadj.isTracePreserving hΦadj.isUnital
    (partialCoherentAlgebra t H)
  exact fun X hX ↦ partialCoherentAlgebra_le (𝒜 := 𝒜₀)
    ⟨⟨by rw [hΦ.allOnes_fixed.1, hΦ.allOnes_fixed.2],
      by simpa [hΦ.allOnes_fixed.1] using allOnes_mem_partialCoherentAlgebra t H⟩,
     by rintro _ ⟨B, hB, rfl⟩ X ⟨ha, hb⟩
        exact ⟨by rw [hΦ.atomic_hadamard B hB X, hΦadj.atomic_hadamard B hB (Φ X), ha],
          by simpa [hΦ.atomic_hadamard B hB X] using
            atomic_hadamard_mem_partialCoherentAlgebra t H hB hb⟩⟩
    (fun σ X ⟨ha, hb⟩ ↦ ⟨by rw [hΦ.perm_equivariant σ X, hΦadj.perm_equivariant σ (Φ X), ha],
      by simpa [hΦ.perm_equivariant σ X] using permAct_mem_partialCoherentAlgebra t H σ hb⟩) hX

private lemma adjacencyCoherentAlgebra_fixed_by_isDNNIsoMap {t : ℕ} {V W : Type u}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    {Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ}
    (hΦ : IsKIsomorphismMap (fun {_} _ ↦ IsDNN) t G H Φ) :
    ∀ X ∈ adjacencyCoherentAlgebra t G,
      hsAdjoint Φ (Φ X) = X ∧ Φ X ∈ adjacencyCoherentAlgebra t H := by
  have hC := ((completely_dnn_preserving_tfae Φ).out 3 2).mp hΦ.completely_kPreserving
  have hcpS := ((completely_sPlus_preserving_tfae Φ).out 2 3).mp hC.1
  have hΦadj := (isKIsomorphismMap_iff_hsAdjoint _ (Or.inr fun _ ↦ Iff.rfl) t G H Φ).mp hΦ
  have hC_adj : IsDNN (choiMatrix (hsAdjoint Φ)) :=
    ((completely_dnn_preserving_tfae (hsAdjoint Φ)).out 3 2).mp hΦadj.completely_kPreserving
  have hcpS_adj := ((completely_sPlus_preserving_tfae (hsAdjoint Φ)).out 2 3).mp hC_adj.1
  let 𝒜₀ := fixedStarSubalgebra Φ hcpS hΦ.isTracePreserving hΦ.isUnital
    hcpS_adj hΦadj.isTracePreserving hΦadj.isUnital
    (coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t H))
  let W₀ : AssociationScheme.CoherentAlgebra (Fin t → V) :=
    { toSubalgebra := 𝒜₀.toSubalgebra
      allOnes_mem' := ⟨by rw [← allOnes_eq_assocAllOnes, hΦ.allOnes_fixed.1, hΦ.allOnes_fixed.2],
        by rw [← allOnes_eq_assocAllOnes, hΦ.allOnes_fixed.1, allOnes_eq_assocAllOnes]
           exact (adjacencyCoherentAlgebra t H).allOnes_mem⟩
      transpose_mem' := fun X ⟨ha, hb⟩ ↦ ⟨by
        rw [← permActMatrix_swapPerm X, hΦ.perm_equivariant, hΦadj.perm_equivariant, ha,
          permActMatrix_swapPerm],
        by rw [← permActMatrix_swapPerm X, hΦ.perm_equivariant, permActMatrix_swapPerm]
           exact (adjacencyCoherentAlgebra t H).transpose_mem hb⟩
      hadamard_mem' := fun X₁ ⟨ha1, hb1⟩ X₂ ⟨ha2, hb2⟩ ↦ by
        have hhad := doublyStochastic_hadamard_of_fixed Φ (fun i j a b ↦ hC.2 (i, a) (j, b))
          hΦ.allOnes_fixed.1 hΦ.allOnes_fixed.2 rfl ha1
        exact ⟨by rw [hhad.1 X₂, hhad.2 (Φ X₂), ha2],
          by simpa [hhad.1 X₂] using (adjacencyCoherentAlgebra t H).hadamard_mem hb1 hb2⟩ }
  exact fun X hX ↦ adjacencyCoherentAlgebra_le (W := W₀)
    (fun A hA ↦ ⟨by rw [hΦ.map_atomic hA, hΦadj.map_atomic hA],
      by simpa [hΦ.map_atomic hA] using atomic_homTensor_mem_adjacencyCoherentAlgebra t H hA⟩)
    (fun σ X ⟨ha, hb⟩ ↦ ⟨by rw [hΦ.perm_equivariant σ X, hΦadj.perm_equivariant σ (Φ X), ha],
      by simpa [hΦ.perm_equivariant σ X] using permAct_mem_adjacencyCoherentAlgebra t H σ hb⟩) hX

private noncomputable def starAlgEquivOfFixed {m n : Type u} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ))
    (ℬ : StarSubalgebra ℂ (Matrix n n ℂ)) (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hcpS : CompletelyKPreserving (fun {_} _ ↦ IsSPlus) Φ) (htp : IsTracePreserving Φ)
    (hunital : IsUnital Φ) (hAG : ∀ X ∈ 𝒜, hsAdjoint Φ (Φ X) = X ∧ Φ X ∈ ℬ)
    (hBH : ∀ Y ∈ ℬ, Φ (hsAdjoint Φ Y) = Y ∧ hsAdjoint Φ Y ∈ 𝒜) : 𝒜 ≃⋆ₐ[ℂ] ℬ where
  toFun X := ⟨Φ X.1, (hAG _ X.2).2⟩; invFun Y := ⟨hsAdjoint Φ Y.1, (hBH _ Y.2).2⟩
  left_inv X := Subtype.ext (hAG _ X.2).1; right_inv Y := Subtype.ext (hBH _ Y.2).1
  map_mul' X₁ X₂ := Subtype.ext
    (mul_eq_of_cp_tp_unital_adjoint_hetero Φ hcpS htp hunital rfl (hAG _ X₁.2).1 X₂.1).1
  map_add' X₁ X₂ := Subtype.ext (map_add Φ X₁.1 X₂.1)
  map_smul' c X := Subtype.ext (map_smul Φ c X.1)
  map_star' X := Subtype.ext (map_conjTranspose_of_completelySPlus Φ hcpS X.1)

/-- For $t \ge 1$, two finite graphs `G` and `H` are partially $t$-equivalent if and only if
there exists a level-$t$ $\mathcal{S}_+$-isomorphism map from `G` to `H`. -/
theorem partiallyTEquivalent_iff_exists_isSPlusIsoMap {t : ℕ} (_ht : 1 ≤ t) {V W : Type u}
    [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    PartiallyTEquivalent t G H ↔
      ∃ Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ,
        IsKIsomorphismMap (fun {_} _ ↦ IsSPlus) t G H Φ := by
  let _ := Classical.decEq V; let _ := Classical.decEq W
  rw [partiallyTEquivalent_iff_exists]; constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨Φ, _, _, _, _, _, _, _, hIso⟩ := build_isSPlusIsoMap_from_equiv G H
      (partialCoherentAlgebra t G) (partialCoherentAlgebra t H) φ
      (partialTEquiv_trace_preserving hφ) (allOnes_mem_partialCoherentAlgebra t G) hφ.map_allOnes
      (fun A hA _ hM ↦ atomic_hadamard_mem_partialCoherentAlgebra t G hA hM)
      hφ.map_atomic_hadamard (fun σ _ hM ↦ permAct_mem_partialCoherentAlgebra t G σ hM)
      hφ.map_permAct
    exact ⟨Φ, hIso⟩
  · rintro ⟨Φ, hΦ⟩
    have hΦadj := (isKIsomorphismMap_iff_hsAdjoint _ (Or.inl fun _ ↦ Iff.rfl) t G H Φ).mp hΦ
    exact ⟨starAlgEquivOfFixed _ _ Φ hΦ.completely_kPreserving hΦ.isTracePreserving hΦ.isUnital
      (partialCoherentAlgebra_fixed_by_isSPlusIsoMap hΦ)
      (fun Y hY ↦ by simpa using partialCoherentAlgebra_fixed_by_isSPlusIsoMap hΦadj Y hY),
      ⟨fun A hA ↦ hΦ.map_atomic hA, fun A hA M ↦ hΦ.atomic_hadamard A hA M.1,
        fun σ M ↦ hΦ.perm_equivariant σ M.1⟩⟩

/-- For $t \ge 1$, two finite graphs `G` and `H` are partially $t$-equivalent if and only if they
are level-$t$ $\mathcal{S}_+$-isomorphic ($G \cong_{\mathcal{S}_+}^t H$). -/
theorem partiallyTEquivalent_iff_kIsomorphic_sPlus {t : ℕ} (ht : 1 ≤ t) {V W : Type u}
    [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    PartiallyTEquivalent t G H ↔ KIsomorphic (fun {_} _ ↦ IsSPlus) t G H := by
  let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype W := Fintype.ofFinite W
  exact (partiallyTEquivalent_iff_exists_isSPlusIsoMap ht G H).trans
    (exists_isKIsomorphismMap_sPlus_iff_kIsomorphic ht G H)

/-- For $t \ge 1$, two finite graphs `G` and `H` are $t$-equivalent if and only if there exists a
level-$t$ $\mathcal{DNN}$-isomorphism map from `G` to `H`. -/
theorem tEquivalent_iff_exists_isDNNIsoMap {t : ℕ} (_ht : 1 ≤ t) {V W : Type u}
    [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    TEquivalent t G H ↔
      ∃ Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ,
        IsKIsomorphismMap (fun {_} _ ↦ IsDNN) t G H Φ := by
  let _ := Classical.decEq V; let _ := Classical.decEq W
  rw [tEquivalent_iff_exists]; constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨Φ, P, _, hΦeq, hPadj, hPmem, hPfix, hφHat, hIso⟩ :=
      build_isSPlusIsoMap_from_equiv G H
        (coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t G))
        (coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t H)) φ
        (tEquiv_trace_preserving hφ) (adjacencyCoherentAlgebra t G).allOnes_mem hφ.map_allOnes
        (fun A hA _ hM ↦ (adjacencyCoherentAlgebra t G).hadamard_mem
          (atomic_homTensor_mem_adjacencyCoherentAlgebra t G hA) hM)
        hφ.map_atomic_hadamard (fun σ _ hM ↦ permAct_mem_adjacencyCoherentAlgebra t G σ hM)
        hφ.map_permAct
    let W_G := adjacencyCoherentAlgebra t G
    have hchoi_dnn : IsDNN (choiMatrix Φ) := by
      refine ⟨((completely_sPlus_preserving_tfae Φ).out 3 2).mp hIso.completely_kPreserving,
        fun ⟨i, a⟩ ⟨j, b⟩ ↦ ?_⟩
      let c := Quotient.mk W_G.pairSetoid (i, j)
      have hB_idem : (W_G.basisAdj c) ⊙ (W_G.basisAdj c) = W_G.basisAdj c := by
        ext x y; rw [Matrix.hadamard_apply, AssociationScheme.CoherentAlgebra.basisAdj_def]
        exact (AssociationScheme.isZeroOneMatrix_relAdjMatrix _).mul_self_entry x y
      have hφB_idem : (φ ⟨W_G.basisAdj c, W_G.basisAdj_mem c⟩ : Matrix _ _ ℂ) ⊙
          (φ ⟨W_G.basisAdj c, W_G.basisAdj_mem c⟩ : Matrix _ _ ℂ) =
          (φ ⟨W_G.basisAdj c, W_G.basisAdj_mem c⟩ : Matrix (Fin t → W) (Fin t → W) ℂ) := by
        rw [← hφ.map_hadamard ⟨W_G.basisAdj c, W_G.basisAdj_mem c⟩
          ⟨W_G.basisAdj c, W_G.basisAdj_mem c⟩]
        exact congrArg (fun M : coherentAlgebraStarSubalgebra (adjacencyCoherentAlgebra t H) ↦
          (M : Matrix (Fin t → W) (Fin t → W) ℂ)) (congrArg φ (Subtype.ext hB_idem))
      rw [choiMatrix_apply, hΦeq, LinearMap.comp_apply,
        orthoProj_coherentAlgebra_single W_G P hPadj hPmem hPfix i j, map_smul,
        hφHat ⟨W_G.basisAdj c, W_G.basisAdj_mem c⟩]; simp only [Matrix.smul_apply, smul_eq_mul]
      rcases entry_zero_or_one_of_hadamard_idem _ hφB_idem a b with h | h <;> simp [h]
    exact ⟨Φ, ⟨((completely_dnn_preserving_tfae Φ).out 2 3).mp hchoi_dnn,
      hIso.atomic_hadamard, hIso.allOnes_fixed, hIso.perm_equivariant⟩⟩
  · rintro ⟨Φ, hΦ⟩
    have hC := ((completely_dnn_preserving_tfae Φ).out 3 2).mp hΦ.completely_kPreserving
    have hcpS := ((completely_sPlus_preserving_tfae Φ).out 2 3).mp hC.1
    have hΦadj := (isKIsomorphismMap_iff_hsAdjoint _ (Or.inr fun _ ↦ Iff.rfl) t G H Φ).mp hΦ
    have hAG := adjacencyCoherentAlgebra_fixed_by_isDNNIsoMap hΦ
    exact ⟨starAlgEquivOfFixed _ _ Φ hcpS hΦ.isTracePreserving hΦ.isUnital hAG
      (fun Y hY ↦ by simpa using adjacencyCoherentAlgebra_fixed_by_isDNNIsoMap hΦadj Y hY),
      ⟨fun A hA ↦ hΦ.map_atomic hA, fun M N ↦ (doublyStochastic_hadamard_of_fixed Φ
        (fun i j a b ↦ hC.2 (i, a) (j, b)) hΦ.allOnes_fixed.1 hΦ.allOnes_fixed.2 rfl
        (hAG _ M.2).1).1 N.1, fun σ M ↦ hΦ.perm_equivariant σ M.1⟩⟩

/-- For $t \ge 1$, two finite graphs `G` and `H` are $t$-equivalent if and only if they are
level-$t$ $\mathcal{DNN}$-isomorphic ($G \cong_{\mathcal{DNN}}^t H$). -/
theorem tEquivalent_iff_kIsomorphic_dnn {t : ℕ} (ht : 1 ≤ t) {V W : Type u}
    [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    TEquivalent t G H ↔ KIsomorphic (fun {_} _ ↦ IsDNN) t G H := by
  let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype W := Fintype.ofFinite W
  exact (tEquivalent_iff_exists_isDNNIsoMap ht G H).trans
    (exists_isKIsomorphismMap_dnn_iff_kIsomorphic ht G H)

end MainEquivalences

end Papers.arxiv_2302_10538
