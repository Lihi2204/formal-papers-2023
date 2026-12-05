module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Mai, "Dual of the Hopf Algebra
   Consisting of the Adjacency Matrices", arXiv:2309.05009 (v1),
   https://arxiv.org/abs/2309.05009. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_05009/README.md.
-/

public import Papers.arxiv_2309_05009.ComponentMonoid

import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quotient of Adjacency Matrices: Definitions, Equivariance, and Connectivity

Formalizes the first half of Section 2.2 of Zhou Mai (`arXiv:2309.05009v1`): single-block quotient
`M / M_I` (Definition 2.3(1), both coordinate-free `SymMat.contractSingle` and `Fin`-indexed
`quotMatrix`), extended quotient `(M, b) / M_I` (Definition 2.3(2)), multi-block contraction
`M / (M_{I_i})` (Remark 2.3(2), `SymMat.contractBlocks`) and its `S_k`-invariance, degree
additivity (Remark 2.4(2)), Lemma 2.1, Proposition 2.3, Corollary 2.4, and Proposition 2.5.

## Main declarations

- `Papers.arxiv_2309_05009.SymMat.contractBlocks`, `SymMat.contractSingle`, `SymMat.quotMatrix`,
  `ExtSymMat.contractBlocks`, `ExtSymMat.contractSingle`, `ExtSymMat.finSubmat`:
  Definition 2.3(1)–(2), Remark 2.3(2), and order-preserving extended submatrices.
- `Papers.arxiv_2309_05009.SymMat.degree_contractBlocks_add`,
  `Papers.arxiv_2309_05009.SymMat.degree_contractSingle_add`: Remark 2.4(2) degree additivity.
- `Papers.arxiv_2309_05009.lemma_2_1_submat_contractSingle`: Lemma 2.1.
- `Papers.arxiv_2309_05009.prop_2_3_permAct_contractSingle`: Proposition 2.3.
- `Papers.arxiv_2309_05009.cor_2_4_ext_permAct_contractSingle`: Corollary 2.4.
- `Papers.arxiv_2309_05009.prop_2_5_contractBlocks_isConn_iff`: Proposition 2.5.

## Source correspondence

Formalizes Section 2.2 (Definition 2.3, Lemma 2.1, Remarks 2.3–2.4, Propositions 2.3 and 2.5,
Corollary 2.4, and Equations (2.4)–(2.7)) of Zhou Mai, *Dual of the Hopf Algebra Consisting of
the Adjacency Matrices*, `arXiv:2309.05009v1` (`main.tex`,
lines 677–1033 and 1133–1160).
-/

public section

namespace Papers.arxiv_2309_05009

open scoped BigOperators

/-! ### Helper equivalences for `Finset` complements and block vertices -/

/-- Vertices of a single-block contraction `M / M_I`: `Sum.inl ()` is the ideal vertex `1*`
representing the collapsed block `I`, and `Sum.inr x` ranges over `x ∈ Iᶜ`. -/
abbrev SingleQuotVert {V : Type*} (I : Finset V) : Type _ :=
  Unit ⊕ {x : V // x ∉ I}

/-- Vertices of a multi-block contraction `M / (M_{I_i})` for a family `P : PartialPartition`:
`Sum.inl B` is the ideal vertex `B*` for each block `B ∈ P.parts`, and `Sum.inr x` ranges over
remaining vertices `x ∉ P.support`. -/
abbrev BlockQuotVert {V : Type*} [Fintype V] [DecidableEq V]
    (P : PartialPartition (Finset.univ : Finset V)) : Type _ :=
  P.parts ⊕ {x : V // x ∉ P.support}

/-- Original-vertex fiber over a vertex of `BlockQuotVert P`: a block `B ∈ P.parts` has fiber `B`,
while an uncontracted vertex `x ∉ P.support` has singleton fiber `{x}`. -/
def blockFiber {V : Type*} [Fintype V] [DecidableEq V]
    (P : PartialPartition (Finset.univ : Finset V)) : BlockQuotVert P → Finset V
  | Sum.inl B => B.1
  | Sum.inr x => {x.1}

@[simp]
lemma blockFiber_inl {V : Type*} [Fintype V] [DecidableEq V]
    (P : PartialPartition (Finset.univ : Finset V)) (B : P.parts) :
    blockFiber P (Sum.inl B) = B.1 := by rfl

@[simp]
lemma blockFiber_inr {V : Type*} [Fintype V] [DecidableEq V]
    (P : PartialPartition (Finset.univ : Finset V)) (x : {v : V // v ∉ P.support}) :
    blockFiber P (Sum.inr x) = {x.1} := by rfl

lemma blockFiber_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (P : PartialPartition (Finset.univ : Finset V)) (z : BlockQuotVert P) :
    (blockFiber P z).Nonempty := by
  cases z with
  | inl B => exact P.nonempty_of_mem B.1 B.2
  | inr x => exact Finset.singleton_nonempty x.1

lemma blockFiber_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    (P : PartialPartition (Finset.univ : Finset V)) {z₁ z₂ : BlockQuotVert P} (hne : z₁ ≠ z₂) :
    Disjoint (blockFiber P z₁) (blockFiber P z₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  cases z₁ with
  | inl B₁ =>
    cases z₂ with
    | inl B₂ =>
      have hneB : B₁.1 ≠ B₂.1 := fun h ↦ hne (congrArg Sum.inl (Subtype.ext h))
      exact Finset.disjoint_left.mp (P.pairwiseDisjoint B₁.2 B₂.2 hneB) hv₁ hv₂
    | inr x₂ =>
      have hx : v = x₂.1 := Finset.mem_singleton.mp hv₂
      subst hx
      exact x₂.2 ((P.mem_support_iff).mpr ⟨B₁.1, B₁.2, hv₁⟩)
  | inr x₁ =>
    cases z₂ with
    | inl B₂ =>
      have hx : v = x₁.1 := Finset.mem_singleton.mp hv₁
      subst hx
      exact x₁.2 ((P.mem_support_iff).mpr ⟨B₂.1, B₂.2, hv₂⟩)
    | inr x₂ =>
      have h1 : v = x₁.1 := Finset.mem_singleton.mp hv₁
      have h2 : v = x₂.1 := Finset.mem_singleton.mp hv₂
      exact hne (congrArg Sum.inr (Subtype.ext (h1.symm.trans h2)))

/-- Projection from `V` to `BlockQuotVert P` sending `v ∈ B` (`B ∈ P.parts`) to `Sum.inl B` and
`v ∉ P.support` to `Sum.inr v`. -/
noncomputable def blockProj {V : Type*} [Fintype V] [DecidableEq V]
    (P : PartialPartition (Finset.univ : Finset V)) (v : V) : BlockQuotVert P :=
  if hv : v ∈ P.support then
    Sum.inl ⟨(P.mem_support_iff.mp hv).choose, (P.mem_support_iff.mp hv).choose_spec.1⟩
  else
    Sum.inr ⟨v, hv⟩

lemma blockProj_of_mem_support {V : Type*} [Fintype V] [DecidableEq V]
    (P : PartialPartition (Finset.univ : Finset V)) {v : V} (hv : v ∈ P.support) :
    blockProj P v =
      Sum.inl ⟨(P.mem_support_iff.mp hv).choose, (P.mem_support_iff.mp hv).choose_spec.1⟩ := by
  simp [blockProj, hv]

lemma blockProj_of_notMem_support {V : Type*} [Fintype V] [DecidableEq V]
    (P : PartialPartition (Finset.univ : Finset V)) {v : V} (hv : v ∉ P.support) :
    blockProj P v = Sum.inr ⟨v, hv⟩ := by
  simp [blockProj, hv]

lemma mem_blockFiber_iff {V : Type*} [Fintype V] [DecidableEq V]
    (P : PartialPartition (Finset.univ : Finset V)) (v : V) (z : BlockQuotVert P) :
    v ∈ blockFiber P z ↔ blockProj P v = z := by
  constructor
  · intro hv
    cases z with
    | inl B =>
      have hsup : v ∈ P.support := P.mem_support_iff.mpr ⟨B.1, B.2, hv⟩
      simp only [blockProj, hsup, ↓reduceDIte, Sum.inl.injEq]
      have hspec := (P.mem_support_iff.mp hsup).choose_spec
      exact Subtype.ext (P.eq_of_subset_parts (Finset.singleton_nonempty v) hspec.1 B.2
        (Finset.singleton_subset_iff.mpr hspec.2) (Finset.singleton_subset_iff.mpr hv))
    | inr x =>
      have hx : v = x.1 := Finset.mem_singleton.mp hv
      subst hx
      simp [blockProj, x.2]
  · rintro rfl
    by_cases hv : v ∈ P.support
    · simp only [blockProj, hv, ↓reduceDIte, blockFiber]
      exact (P.mem_support_iff.mp hv).choose_spec.2
    · simp [blockProj, hv, blockFiber]

/-- Equivalence between `V` and `Σ z : BlockQuotVert P, blockFiber P z`. -/
noncomputable def equivSigmaBlockFiber {V : Type*} [Fintype V] [DecidableEq V]
    (P : PartialPartition (Finset.univ : Finset V)) :
    V ≃ Σ z : BlockQuotVert P, blockFiber P z where
  toFun v := ⟨blockProj P v, ⟨v, (mem_blockFiber_iff P v (blockProj P v)).mpr rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨z, ⟨v, hv⟩⟩
    have hz : blockProj P v = z := (mem_blockFiber_iff P v z).mp hv
    cases hz
    rfl

lemma sum_blockFiber {V : Type*} [Fintype V] [DecidableEq V]
    (P : PartialPartition (Finset.univ : Finset V)) {α : Type*} [AddCommMonoid α] (f : V → α) :
    (∑ z : BlockQuotVert P, ∑ v ∈ blockFiber P z, f v) = ∑ v : V, f v := by
  calc (∑ z : BlockQuotVert P, ∑ v ∈ blockFiber P z, f v)
      _ = ∑ z : BlockQuotVert P, ∑ v : blockFiber P z, f v.1 :=
        Finset.sum_congr rfl fun z _ ↦ (Finset.sum_coe_sort (blockFiber P z) f).symm
      _ = ∑ p : Σ z : BlockQuotVert P, blockFiber P z, f p.2.1 :=
        (Fintype.sum_sigma (fun p : Σ z : BlockQuotVert P, blockFiber P z ↦ f p.2.1)).symm
      _ = ∑ v : V, f v := Fintype.sum_equiv (equivSigmaBlockFiber P).symm _ _ fun _ ↦ rfl

/-! ### Multi-block contraction `SymMat.contractBlocks` and single-block `contractSingle` -/

namespace SymMat

variable {V : Type*}

/-- Multi-block contraction `M / (M_{I_i})` (`main.tex` Remark 2.3(2), lines 829–885): collapses
each block `B ∈ P.parts` to an ideal vertex `Sum.inl B`, summing edge multiplicities between
distinct fibers and setting the diagonal to `0`. -/
def contractBlocks [Fintype V] [DecidableEq V] (M : SymMat V)
    (P : PartialPartition (Finset.univ : Finset V)) : SymMat (BlockQuotVert P) where
  mat := Matrix.of fun z₁ z₂ ↦
    if z₁ = z₂ then 0 else ∑ u ∈ blockFiber P z₁, ∑ v ∈ blockFiber P z₂, M.mat u v
  isSymm := by
    ext z₁ z₂
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases h : z₁ = z₂
    · subst h; simp
    · have h' : z₂ ≠ z₁ := Ne.symm h
      simp only [h, h', ↓reduceIte]
      calc (∑ u ∈ blockFiber P z₂, ∑ v ∈ blockFiber P z₁, M.mat u v)
          _ = ∑ v ∈ blockFiber P z₁, ∑ u ∈ blockFiber P z₂, M.mat u v := Finset.sum_comm
          _ = ∑ u ∈ blockFiber P z₁, ∑ v ∈ blockFiber P z₂, M.mat u v :=
            Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ M.mat_symm u v
  diag_zero z := by simp

@[simp]
lemma contractBlocks_mat [Fintype V] [DecidableEq V] (M : SymMat V)
    (P : PartialPartition (Finset.univ : Finset V)) (z₁ z₂ : BlockQuotVert P) :
    (M.contractBlocks P).mat z₁ z₂ =
      if z₁ = z₂ then 0 else ∑ u ∈ blockFiber P z₁, ∑ v ∈ blockFiber P z₂, M.mat u v := by
  rfl

lemma contractBlocks_mat_ne [Fintype V] [DecidableEq V] (M : SymMat V)
    (P : PartialPartition (Finset.univ : Finset V)) {z₁ z₂ : BlockQuotVert P} (h : z₁ ≠ z₂) :
    (M.contractBlocks P).mat z₁ z₂ =
      ∑ u ∈ blockFiber P z₁, ∑ v ∈ blockFiber P z₂, M.mat u v := by
  simp [h]

lemma contractBlocks_mat_inr_inr [Fintype V] [DecidableEq V] (M : SymMat V)
    (P : PartialPartition (Finset.univ : Finset V)) (x y : {v : V // v ∉ P.support}) :
    (M.contractBlocks P).mat (Sum.inr x) (Sum.inr y) = M.mat x.1 y.1 := by
  by_cases h : x = y
  · subst h; simp
  · have h' : (Sum.inr x : BlockQuotVert P) ≠ Sum.inr y := fun e ↦ h (Sum.inr.inj e)
    simp [h']

/-- Remark 2.4(2) for multi-block contraction: edge degree decomposes additively as
`deg M = deg (M / (M_{I_i})) + ∑_{B ∈ P} deg M_B`. -/
theorem degree_contractBlocks_add [Fintype V] [DecidableEq V] (M : SymMat V)
    (P : PartialPartition (Finset.univ : Finset V)) :
    (M.contractBlocks P).degree + ∑ B : P.parts, (M.submat B.1).degree = M.degree := by
  have h2q : 2 * (M.contractBlocks P).degree =
      ∑ z₁ : BlockQuotVert P, ∑ z₂ : BlockQuotVert P, (M.contractBlocks P).mat z₁ z₂ :=
    two_mul_degree (M.contractBlocks P)
  have h2m : 2 * M.degree = ∑ u : V, ∑ v : V, M.mat u v := two_mul_degree M
  have h2b : 2 * ∑ B : P.parts, (M.submat B.1).degree =
      ∑ B : P.parts, ∑ u ∈ B.1, ∑ v ∈ B.1, M.mat u v := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [two_mul_degree (M.submat B.1)]
    calc (∑ u : B.1, ∑ v : B.1, M.mat u.1 v.1)
        _ = ∑ u : B.1, ∑ v ∈ B.1, M.mat u.1 v :=
          Finset.sum_congr rfl fun u _ ↦ Finset.sum_coe_sort B.1 (M.mat u.1)
        _ = ∑ u ∈ B.1, ∑ v ∈ B.1, M.mat u v :=
          Finset.sum_coe_sort B.1 (fun u ↦ ∑ v ∈ B.1, M.mat u v)
  have hdiag : (∑ z : BlockQuotVert P, ∑ u ∈ blockFiber P z, ∑ v ∈ blockFiber P z, M.mat u v) =
      ∑ B : P.parts, ∑ u ∈ B.1, ∑ v ∈ B.1, M.mat u v := by
    rw [Fintype.sum_sum_type]
    have hzero : (∑ x : {v : V // v ∉ P.support},
        ∑ u ∈ blockFiber P (Sum.inr x), ∑ v ∈ blockFiber P (Sum.inr x), M.mat u v) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp
    rw [hzero, add_zero]
    rfl
  have htotal : (∑ u : V, ∑ v : V, M.mat u v) =
      (∑ z₁ : BlockQuotVert P, ∑ z₂ : BlockQuotVert P, (M.contractBlocks P).mat z₁ z₂) +
      (∑ z : BlockQuotVert P, ∑ u ∈ blockFiber P z, ∑ v ∈ blockFiber P z, M.mat u v) := by
    rw [← sum_blockFiber P fun u ↦ ∑ v : V, M.mat u v]
    have hstep : ∀ z₁ : BlockQuotVert P,
        (∑ u ∈ blockFiber P z₁, ∑ v : V, M.mat u v) =
        (∑ z₂ : BlockQuotVert P, (M.contractBlocks P).mat z₁ z₂) +
        (∑ u ∈ blockFiber P z₁, ∑ v ∈ blockFiber P z₁, M.mat u v) := by
      intro z₁
      have hinner : (∑ u ∈ blockFiber P z₁, ∑ v : V, M.mat u v) =
          ∑ z₂ : BlockQuotVert P, ∑ u ∈ blockFiber P z₁, ∑ v ∈ blockFiber P z₂, M.mat u v := by
        calc (∑ u ∈ blockFiber P z₁, ∑ v : V, M.mat u v)
            _ = ∑ u ∈ blockFiber P z₁, ∑ z₂ : BlockQuotVert P, ∑ v ∈ blockFiber P z₂, M.mat u v :=
              Finset.sum_congr rfl fun u _ ↦ (sum_blockFiber P (M.mat u)).symm
            _ = _ := Finset.sum_comm
      rw [hinner, ← Finset.sum_erase_add _ _ (Finset.mem_univ z₁)]
      congr 1
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ z₁)]
      simp only [contractBlocks_mat, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun z₂ hz₂ ↦ ?_
      have hne : z₁ ≠ z₂ := (Finset.mem_erase.mp hz₂).1.symm
      simp [hne]
    simp_rw [hstep, Finset.sum_add_distrib]
  omega

/-- Coordinate-free single-block contraction `M / M_I` (`main.tex` Definition 2.3(1), Eq. (2.4)).
For `I = ∅` or `I = Finset.univ` it still produces a valid symmetric matrix; in the standard case
`I.Nonempty` it is canonically isomorphic to `contractBlocks` on the singleton partition `{I}`. -/
def contractSingle (M : SymMat V) (I : Finset V) :
    SymMat (SingleQuotVert I) where
  mat := Matrix.of fun z₁ z₂ ↦
    match z₁, z₂ with
    | Sum.inl _, Sum.inl _ => 0
    | Sum.inl _, Sum.inr y => ∑ u ∈ I, M.mat u y.1
    | Sum.inr x, Sum.inl _ => ∑ u ∈ I, M.mat x.1 u
    | Sum.inr x, Sum.inr y => M.mat x.1 y.1
  isSymm := by
    ext z₁ z₂
    cases z₁ with
    | inl _ =>
      cases z₂ with
      | inl _ => rfl
      | inr y =>
        change (∑ u ∈ I, M.mat y.1 u) = ∑ u ∈ I, M.mat u y.1
        exact Finset.sum_congr rfl fun u _ ↦ M.mat_symm u y.1
    | inr x =>
      cases z₂ with
      | inl _ =>
        change (∑ u ∈ I, M.mat u x.1) = ∑ u ∈ I, M.mat x.1 u
        exact Finset.sum_congr rfl fun u _ ↦ M.mat_symm x.1 u
      | inr y =>
        exact M.mat_symm x.1 y.1
  diag_zero z := by
    cases z with
    | inl _ => rfl
    | inr x => exact M.diag_zero x.1

lemma contractSingle_mat_inl_inl (M : SymMat V) (I : Finset V) :
    (M.contractSingle I).mat (Sum.inl ()) (Sum.inl ()) = 0 := by rfl

@[simp]
lemma contractSingle_mat_inl_inr (M : SymMat V) (I : Finset V)
    (y : {x : V // x ∉ I}) :
    (M.contractSingle I).mat (Sum.inl ()) (Sum.inr y) = ∑ u ∈ I, M.mat u y.1 := by rfl

@[simp]
lemma contractSingle_mat_inr_inl (M : SymMat V) (I : Finset V)
    (x : {x : V // x ∉ I}) :
    (M.contractSingle I).mat (Sum.inr x) (Sum.inl ()) = ∑ u ∈ I, M.mat x.1 u := by rfl

@[simp]
lemma contractSingle_mat_inr_inr (M : SymMat V) (I : Finset V)
    (x y : {x : V // x ∉ I}) :
    (M.contractSingle I).mat (Sum.inr x) (Sum.inr y) = M.mat x.1 y.1 := by rfl

/-- Singleton `PartialPartition` `{I}` for nonempty `I : Finset V`. -/
def singletonPartialPartition {V : Type*} [Fintype V] [DecidableEq V]
    (I : Finset V) (hI : I.Nonempty) : PartialPartition (Finset.univ : Finset V) where
  parts := {I}
  subset_base _ _ := Finset.subset_univ _
  nonempty_of_mem B hB := by rw [Finset.mem_singleton.mp hB]; exact hI
  pairwiseDisjoint := by
    rw [Finset.coe_singleton]
    exact Set.pairwiseDisjoint_singleton I id

@[simp]
lemma singletonPartialPartition_parts {V : Type*} [Fintype V] [DecidableEq V]
    (I : Finset V) (hI : I.Nonempty) :
    (singletonPartialPartition I hI).parts = {I} := by rfl

/-- Canonical isomorphism between `contractSingle M I` and `contractBlocks M {I}`. -/
def contractSingleIsoBlocks [Fintype V] [DecidableEq V] (M : SymMat V)
    (I : Finset V) (hI : I.Nonempty) :
    MatrixIso (M.contractSingle I) (M.contractBlocks (singletonPartialPartition I hI)) := by
  let P := singletonPartialPartition I hI
  have hmem : ∀ x : V, x ∈ P.support ↔ x ∈ I := fun x ↦ by
    rw [PartialPartition.mem_support_iff]; simp [P]
  let e : SingleQuotVert I ≃ BlockQuotVert P :=
    Equiv.sumCongr
      { toFun := fun _ ↦ ⟨I, Finset.mem_singleton_self I⟩
        invFun := fun _ ↦ ()
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨B, hB⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hB).symm }
      { toFun := fun x ↦ ⟨x.1, fun hm ↦ x.2 ((hmem x.1).mp hm)⟩
        invFun := fun y ↦ ⟨y.1, fun hm ↦ y.2 ((hmem y.1).mpr hm)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  refine { toEquiv := e, map_mat := fun z₁ z₂ ↦ ?_ }
  cases z₁ with
  | inl u₁ =>
    cases u₁
    cases z₂ with
    | inl u₂ => cases u₂; simp [e]
    | inr y => simp [e]
  | inr x =>
    cases z₂ with
    | inl u₂ => cases u₂; simp [e]
    | inr y =>
      simpa [e] using (contractBlocks_mat_inr_inr M P
        ⟨x.1, fun hm ↦ x.2 ((hmem x.1).mp hm)⟩
        ⟨y.1, fun hm ↦ y.2 ((hmem y.1).mp hm)⟩).symm

/-- Remark 2.4(2) for single-block contraction: `deg (M / M_I) + deg M_I = deg M`. -/
theorem degree_contractSingle_add [Fintype V] [DecidableEq V] (M : SymMat V)
    (I : Finset V) (hI : I.Nonempty) :
    (M.contractSingle I).degree + (M.submat I).degree = M.degree := by
  have hiso := M.contractSingleIsoBlocks I hI
  rw [hiso.degree_eq]
  have h := M.degree_contractBlocks_add (singletonPartialPartition I hI)
  have hsum : (∑ B : (singletonPartialPartition I hI).parts, (M.submat B.1).degree) =
      (M.submat I).degree := by
    let b₀ : (singletonPartialPartition I hI).parts := ⟨I, Finset.mem_singleton_self I⟩
    rw [Finset.sum_eq_single b₀
      (fun b _ hb ↦ (hb (Subtype.ext (Finset.mem_singleton.mp b.2))).elim)
      (fun h' ↦ (h' (Finset.mem_univ b₀)).elim)]
  omega

/-- `Fin`-indexed quotient `𝒬_{m, I}(M) = M / M_I ∈ M_adj(m - |I| + 1, ℕ)` (`main.tex`
Definition 2.3(1), Eq. (2.4)), placing `1*` at index `0` and `Iᶜ` in increasing order at
`1, …, m - |I|`. -/
def quotMatrix {m : ℕ} (I : Finset (Fin m)) (M : AdjMatrix m) :
    AdjMatrix (1 + Iᶜ.card) :=
  (M.contractSingle I).reindex
    (finSumFinEquiv.symm.trans
      (Equiv.sumCongr (Equiv.ofUnique (Fin 1) Unit)
        ((Iᶜ.orderIsoOfFin rfl).toEquiv.trans
          (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl))))

lemma quotMatrix_iso_contractSingle {m : ℕ} (I : Finset (Fin m)) (M : AdjMatrix m) :
    Nonempty (MatrixIso (quotMatrix I M) (M.contractSingle I)) :=
  ⟨MatrixIso.ofReindex _ (M.contractSingle I)⟩

/-- Remark 2.3(2) (`main.tex` lines 881–882): for any ordered list of pairwise disjoint blocks
`B : Fin k → Finset V`, reindexing `B` by `σ : Equiv.Perm (Fin k)` produces an isomorphic
multi-block contraction. -/
theorem contractBlocks_perm_iso [Fintype V] [DecidableEq V] (M : SymMat V)
    {k : ℕ} (B : Fin k → Finset V) (hne : ∀ i, (B i).Nonempty)
    (hdisj : Pairwise fun i j ↦ Disjoint (B i) (B j)) (σ : Equiv.Perm (Fin k)) :
    let P₁ : PartialPartition (Finset.univ : Finset V) :=
      { parts := Finset.univ.image B
        subset_base := fun _ _ ↦ Finset.subset_univ _
        nonempty_of_mem := fun _ h ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h; exact hne i
        pairwiseDisjoint := fun S₁ hS₁ S₂ hS₂ hneS ↦ by
          change Disjoint S₁ S₂
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS₁
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hS₂
          exact hdisj fun hij ↦ hneS (congrArg B hij) }
    let P₂ : PartialPartition (Finset.univ : Finset V) :=
      { parts := Finset.univ.image (B ∘ σ)
        subset_base := fun _ _ ↦ Finset.subset_univ _
        nonempty_of_mem := fun _ h ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h; exact hne (σ i)
        pairwiseDisjoint := fun S₁ hS₁ S₂ hS₂ hneS ↦ by
          change Disjoint S₁ S₂
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS₁
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hS₂
          exact hdisj fun hij ↦ hneS (congrArg B hij) }
    Nonempty (MatrixIso (M.contractBlocks P₁) (M.contractBlocks P₂)) := by
  intro P₁ P₂
  have hP : P₁ = P₂ := by
    ext S
    simp only [P₁, P₂, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by simpa using hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩⟩
  exact ⟨hP ▸ MatrixIso.refl _⟩

end SymMat

/-! ### Extended quotient `(M, b) / M_I` and `(M, b) / (M_{I_i})` (`main.tex` Def. 2.3(2)) -/

namespace ExtSymMat

variable {V : Type*}

/-- Multi-block extended quotient `(M, b) / (M_{I_i})`: collapses internal edges via
`M.contractBlocks P` and sums external-line counts over each block `B ∈ P.parts`. -/
def contractBlocks [Fintype V] [DecidableEq V] (E : ExtSymMat V)
    (P : PartialPartition (Finset.univ : Finset V)) : ExtSymMat (BlockQuotVert P) where
  mat := E.mat.contractBlocks P
  extVec z := ∑ u ∈ blockFiber P z, E.extVec u

@[simp]
lemma contractBlocks_mat [Fintype V] [DecidableEq V] (E : ExtSymMat V)
    (P : PartialPartition (Finset.univ : Finset V)) :
    (E.contractBlocks P).mat = E.mat.contractBlocks P := by rfl

@[simp]
lemma contractBlocks_extVec [Fintype V] [DecidableEq V] (E : ExtSymMat V)
    (P : PartialPartition (Finset.univ : Finset V)) (z : BlockQuotVert P) :
    (E.contractBlocks P).extVec z = ∑ u ∈ blockFiber P z, E.extVec u := by rfl

/-- Single-block extended quotient `(M, b) / M_I` (`main.tex` Def. 2.3(2), Eq. (2.5)). -/
def contractSingle (E : ExtSymMat V) (I : Finset V) :
    ExtSymMat (SingleQuotVert I) where
  mat := E.mat.contractSingle I
  extVec
    | Sum.inl _ => ∑ u ∈ I, E.extVec u
    | Sum.inr x => E.extVec x.1

lemma extLineCount_contractBlocks [Fintype V] [DecidableEq V] (E : ExtSymMat V)
    (P : PartialPartition (Finset.univ : Finset V)) :
    (E.contractBlocks P).extLineCount = E.extLineCount := by
  simp only [extLineCount_def, contractBlocks]
  exact sum_blockFiber P E.extVec

/-- Order-preserving principal submatrix `(M_I, a_I)` of `(M, a) : ExtAdjMatrix m`. -/
@[expose] def finSubmat {m : ℕ} (I : Finset (Fin m)) (E : ExtAdjMatrix m) :
    ExtAdjMatrix I.card :=
  (E.submat I).reindex (I.orderIsoOfFin rfl).toEquiv

@[simp]
lemma finSubmat_mat {m : ℕ} (I : Finset (Fin m)) (E : ExtAdjMatrix m) :
    (E.finSubmat I).mat = SymMat.finSubmatHom I E.mat := by
  rfl

@[simp]
lemma finSubmat_extVec {m : ℕ} (I : Finset (Fin m)) (E : ExtAdjMatrix m) (a : Fin I.card) :
    (E.finSubmat I).extVec a = E.extVec (I.orderIsoOfFin rfl a) := by
  rfl

end ExtSymMat

/-! ### Lemma 2.1, Proposition 2.3, and Corollary 2.4 -/

/-- Lemma 2.1 (`main.tex` lines 735–788): for `I ⊆ K ⊆ Finset.univ`, letting
`J = {1*} ∪ (K \ I)`, we have `M_K / M_I ≃ (M / M_I)_J`. -/
theorem lemma_2_1_submat_contractSingle {V : Type*} [Fintype V] [DecidableEq V]
    (M : SymMat V) {I K : Finset V} (hIK : I ⊆ K) :
    let I' : Finset K := K.attach.filter fun x ↦ x.1 ∈ I
    let J : Finset (SingleQuotVert I) :=
      Finset.univ.filter fun z ↦ Sum.elim (fun _ ↦ true) (fun x ↦ decide (x.1 ∈ K)) z = true
    Nonempty (MatrixIso ((M.submat K).contractSingle I') ((M.contractSingle I).submat J)) := by
  intro I' J
  have hmemJ : ∀ z : SingleQuotVert I, z ∈ J ↔
      (Sum.elim (fun _ ↦ true) (fun x : {v : V // v ∉ I} ↦ decide (x.1 ∈ K)) z = true) :=
    fun z ↦ by simp [J]
  let e : SingleQuotVert I' ≃ J :=
    { toFun := fun z ↦ match z with
        | Sum.inl _ => ⟨Sum.inl (), (hmemJ _).mpr rfl⟩
        | Sum.inr x =>
          ⟨Sum.inr ⟨x.1.1, fun hxI ↦ x.2 (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hxI⟩)⟩,
            (hmemJ _).mpr (decide_eq_true x.1.2)⟩
      invFun := fun z ↦ match h : z.1 with
        | Sum.inl _ => Sum.inl ()
        | Sum.inr x =>
          have hxK : x.1 ∈ K := by
            have hz := (hmemJ z.1).mp z.2
            rw [h] at hz
            exact of_decide_eq_true hz
          Sum.inr ⟨⟨x.1, hxK⟩, fun hxI' ↦ x.2 (Finset.mem_filter.mp hxI').2⟩
      left_inv := fun z ↦ by cases z <;> rfl
      right_inv := fun ⟨z, hz⟩ ↦ by cases z <;> rfl }
  refine ⟨{ toEquiv := e, map_mat := fun z₁ z₂ ↦ ?_ }⟩
  have hsum : ∀ y : V, (∑ u ∈ I', M.mat u.1 y) = ∑ u ∈ I, M.mat u y := fun y ↦ by
    refine Finset.sum_nbij Subtype.val
      (fun u hu ↦ (Finset.mem_filter.mp hu).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun u hu ↦ ⟨⟨u, hIK hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hu⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  cases z₁ with
  | inl _ =>
    cases z₂ with
    | inl _ => rfl
    | inr y =>
      change ∑ u ∈ I', M.mat u.1 y.1.1 = ∑ u ∈ I, M.mat u y.1.1
      exact hsum y.1.1
  | inr x =>
    cases z₂ with
    | inl _ =>
      change ∑ u ∈ I', M.mat x.1.1 u.1 = ∑ u ∈ I, M.mat x.1.1 u
      calc (∑ u ∈ I', M.mat x.1.1 u.1)
          _ = ∑ u ∈ I', M.mat u.1 x.1.1 := Finset.sum_congr rfl fun u _ ↦ M.mat_symm u.1 x.1.1
          _ = ∑ u ∈ I, M.mat u x.1.1 := hsum x.1.1
          _ = ∑ u ∈ I, M.mat x.1.1 u := Finset.sum_congr rfl fun u _ ↦ M.mat_symm x.1.1 u
    | inr y => rfl

/-- Permutation image of a `PartialPartition` under a vertex bijection `e : V ≃ W`. -/
def PartialPartition.mapEquiv {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (P : PartialPartition (Finset.univ : Finset V)) :
    PartialPartition (Finset.univ : Finset W) where
  parts := P.parts.image (Finset.map e.toEmbedding)
  subset_base _ _ := Finset.subset_univ _
  nonempty_of_mem _ hC := by
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨v, hv⟩ := P.nonempty_of_mem B hB
    exact ⟨e v, Finset.mem_map.mpr ⟨v, hv, rfl⟩⟩
  pairwiseDisjoint := fun C₁ hC₁ C₂ hC₂ hne ↦ by
    change Disjoint C₁ C₂
    obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp hC₁
    obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp hC₂
    have hneB : B₁ ≠ B₂ := fun h ↦ hne (congrArg (Finset.map e.toEmbedding) h)
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_map.mp hw₁
    obtain ⟨u₂, hu₂, hEq⟩ := Finset.mem_map.mp hw₂
    have hu : u₁ = u₂ := e.injective hEq.symm
    subst hu
    exact Finset.disjoint_left.mp (P.pairwiseDisjoint hB₁ hB₂ hneB) hu₁ hu₂

@[simp]
lemma PartialPartition.mapEquiv_parts {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (e : V ≃ W) (P : PartialPartition (Finset.univ : Finset V)) :
    (P.mapEquiv e).parts = P.parts.image (Finset.map e.toEmbedding) := by
  rfl

lemma PartialPartition.mem_support_mapEquiv {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (e : V ≃ W) (P : PartialPartition (Finset.univ : Finset V))
    {w : W} :
    w ∈ (P.mapEquiv e).support ↔ e.symm w ∈ P.support := by
  rw [PartialPartition.mem_support_iff, PartialPartition.mem_support_iff]
  simp only [PartialPartition.mapEquiv_parts, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨B, hB, rfl⟩, hw⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
    exact ⟨B, hB, by simpa using hv⟩
  · rintro ⟨B, hB, hv⟩
    exact ⟨B.map e.toEmbedding, ⟨B, hB, rfl⟩,
      Finset.mem_map.mpr ⟨e.symm w, hv, e.apply_symm_apply w⟩⟩

/-- Isomorphism invariance of multi-block contraction: a matrix isomorphism `e : M ≃ N` induces
`M / (M_{B}) ≃ N / (N_{e(B)})`. -/
def MatrixIso.contractBlocksIso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {M : SymMat V} {N : SymMat W} (e : MatrixIso M N)
    (P : PartialPartition (Finset.univ : Finset V)) :
    MatrixIso (M.contractBlocks P) (N.contractBlocks (P.mapEquiv e.toEquiv)) := by
  let eqParts : P.parts ≃ (P.mapEquiv e.toEquiv).parts :=
    { toFun := fun B ↦ ⟨B.1.map e.toEquiv.toEmbedding, Finset.mem_image.mpr ⟨B.1, B.2, rfl⟩⟩
      invFun := fun C ↦ ⟨C.1.map e.toEquiv.symm.toEmbedding, by
        obtain ⟨B, hB, hBC⟩ := Finset.mem_image.mp C.2
        have hEq : C.1.map e.toEquiv.symm.toEmbedding = B := by
          rw [← hBC]; ext x; simp
        rwa [hEq]⟩
      left_inv := fun B ↦ Subtype.ext (by ext x; simp)
      right_inv := fun C ↦ Subtype.ext (by ext y; simp) }
  let eqRest : {v : V // v ∉ P.support} ≃ {w : W // w ∉ (P.mapEquiv e.toEquiv).support} :=
    { toFun := fun x ↦ ⟨e.toEquiv x.1, fun hm ↦ by
        have hm' := (PartialPartition.mem_support_mapEquiv e.toEquiv P).mp hm
        exact x.2 (by simpa using hm')⟩
      invFun := fun y ↦ ⟨e.toEquiv.symm y.1, fun hm ↦
        y.2 ((PartialPartition.mem_support_mapEquiv e.toEquiv P).mpr hm)⟩
      left_inv := fun x ↦ Subtype.ext (e.toEquiv.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.toEquiv.apply_symm_apply y.1) }
  let eqVert : BlockQuotVert P ≃ BlockQuotVert (P.mapEquiv e.toEquiv) :=
    Equiv.sumCongr eqParts eqRest
  have hfiber : ∀ z : BlockQuotVert P,
      blockFiber (P.mapEquiv e.toEquiv) (eqVert z) =
        (blockFiber P z).map e.toEquiv.toEmbedding := by
    intro z
    cases z with
    | inl B => rfl
    | inr x => ext w; simp [eqVert, eqRest]
  refine { toEquiv := eqVert, map_mat := fun z₁ z₂ ↦ ?_ }
  simp only [SymMat.contractBlocks_mat, eqVert.apply_eq_iff_eq]
  by_cases h : z₁ = z₂
  · simp [h]
  · simp only [h, ↓reduceIte, hfiber, Finset.sum_map]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ e.map_mat u v

/-- Proposition 2.3 (`main.tex` lines 893–975): for `M ∈ M_adj(m, ℕ)`, `I ⊆ [m]`, and
`π ∈ S_m`, there is an induced permutation `π_I ∈ S_{|I|}` such that
`π_I(M_I) = π(M)_{π⁻¹(I)}` and `M / M_I ≃ π(M) / π(M)_{π⁻¹(I)}`. -/
theorem prop_2_3_permAct_contractSingle {m : ℕ} (M : AdjMatrix m) (I : Finset (Fin m))
    (π : Equiv.Perm (Fin m)) :
    let J : Finset (Fin m) := I.map π.symm.toEmbedding
    ∃ (eCard : I.card = J.card) (πI : Equiv.Perm (Fin I.card)),
      (SymMat.finSubmatHom I M).permAct πI =
        (SymMat.finSubmatHom J (M.permAct π)).reindex (Fin.castOrderIso eCard).toEquiv ∧
      Nonempty (MatrixIso (M.contractSingle I) ((M.permAct π).contractSingle J)) := by
  intro J
  have hcard : I.card = J.card := (Finset.card_map _).symm
  let eqIJ : I ≃ J :=
    { toFun := fun x ↦ ⟨π.symm x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨π y.1, by
        obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp y.2
        change π.symm x = y.1 at hxy
        simpa [← hxy] using hx⟩
      left_inv := fun x ↦ Subtype.ext (π.apply_symm_apply x.1)
      right_inv := fun y ↦ Subtype.ext (π.symm_apply_apply y.1) }
  let πI : Equiv.Perm (Fin I.card) :=
    ((Fin.castOrderIso hcard).toEquiv.trans (J.orderIsoOfFin rfl).toEquiv).trans
      (eqIJ.symm.trans (I.orderIsoOfFin rfl).symm.toEquiv)
  refine ⟨hcard, πI, ?_, ?_⟩
  · ext a b
    have hval : ∀ c : Fin I.card,
        (I.orderIsoOfFin rfl (πI c)).1 = π ((J.orderIsoOfFin rfl (Fin.castOrderIso hcard c)).1) :=
      fun c ↦ by simp [πI, eqIJ]
    simp only [SymMat.permAct_mat, SymMat.finSubmatHom_apply_mat, SymMat.reindex_mat, hval]
    rfl
  · let e : SingleQuotVert I ≃ SingleQuotVert J :=
      Equiv.sumCongr (Equiv.refl Unit)
        { toFun := fun x ↦ ⟨π.symm x.1, fun h ↦ by
            obtain ⟨u, hu, huEq⟩ := Finset.mem_map.mp h
            exact x.2 (π.symm.injective huEq ▸ hu)⟩
          invFun := fun y ↦
            ⟨π y.1, fun h ↦ y.2 (Finset.mem_map.mpr ⟨π y.1, h, π.symm_apply_apply _⟩)⟩
          left_inv := fun x ↦ Subtype.ext (π.apply_symm_apply x.1)
          right_inv := fun y ↦ Subtype.ext (π.symm_apply_apply y.1) }
    refine ⟨{ toEquiv := e, map_mat := fun z₁ z₂ ↦ ?_ }⟩
    cases z₁ with
    | inl _ =>
      cases z₂ with
      | inl _ => rfl
      | inr y =>
        change (∑ u ∈ I, M.mat u y.1) = ∑ v ∈ J, M.mat (π v) (π (π.symm y.1))
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun u _ ↦ by simp
    | inr x =>
      cases z₂ with
      | inl _ =>
        change (∑ u ∈ I, M.mat x.1 u) = ∑ v ∈ J, M.mat (π (π.symm x.1)) (π v)
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun u _ ↦ by simp
      | inr y =>
        change M.mat x.1 y.1 = M.mat (π (π.symm x.1)) (π (π.symm y.1))
        simp

/-- Corollary 2.4 (`main.tex` lines 977–994): for `(M, a) ∈ M_adj(m + 1, ℕ)_{(e)}`, `I ⊆ [m]`,
and `π ∈ S_m`, there is an induced permutation `π_I ∈ S_{|I|}` such that
`(π_I(M_I), π_I(a_I)) = (π(M)_{π⁻¹(I)}, π(a)_{π⁻¹(I)})` and
`(M, a) / M_I ≃ (π(M), π(a)) / π(M)_{π⁻¹(I)}`. -/
theorem cor_2_4_ext_permAct_contractSingle {m : ℕ} (E : ExtAdjMatrix m) (I : Finset (Fin m))
    (π : Equiv.Perm (Fin m)) :
    let J : Finset (Fin m) := I.map π.symm.toEmbedding
    ∃ (eCard : I.card = J.card) (πI : Equiv.Perm (Fin I.card)),
      (E.finSubmat I).permAct πI =
        ((E.permAct π).finSubmat J).reindex (Fin.castOrderIso eCard).toEquiv ∧
      Nonempty (ExtMatrixIso (E.contractSingle I) ((E.permAct π).contractSingle J)) := by
  intro J
  have hcard : I.card = J.card := (Finset.card_map _).symm
  let eqIJ : I ≃ J :=
    { toFun := fun x ↦ ⟨π.symm x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨π y.1, by
        obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp y.2
        change π.symm x = y.1 at hxy
        simpa [← hxy] using hx⟩
      left_inv := fun x ↦ Subtype.ext (π.apply_symm_apply x.1)
      right_inv := fun y ↦ Subtype.ext (π.symm_apply_apply y.1) }
  let πI : Equiv.Perm (Fin I.card) :=
    ((Fin.castOrderIso hcard).toEquiv.trans (J.orderIsoOfFin rfl).toEquiv).trans
      (eqIJ.symm.trans (I.orderIsoOfFin rfl).symm.toEquiv)
  refine ⟨hcard, πI, ?_, ?_⟩
  · have hval : ∀ c : Fin I.card,
        (I.orderIsoOfFin rfl (πI c)).1 =
          π ((J.orderIsoOfFin rfl (Fin.castOrderIso hcard c)).1) :=
      fun c ↦ by simp [πI, eqIJ]
    have hperm_mat : ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)) (F : ExtAdjMatrix n),
        (F.permAct σ).mat = F.mat.reindex σ := fun _ _ ↦ rfl
    have hperm_ext : ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)) (F : ExtAdjMatrix n) (c : Fin n),
        (F.permAct σ).extVec c = F.extVec (σ c) := fun _ _ _ ↦ rfl
    apply ExtSymMat.ext
    · ext a b
      simp only [hperm_mat, ExtSymMat.reindex_mat, ExtSymMat.finSubmat_mat,
        SymMat.reindex_mat, SymMat.finSubmatHom_apply_mat, hval]
      rfl
    · ext a
      simp only [hperm_ext, ExtSymMat.reindex_extVec, ExtSymMat.finSubmat_extVec, hval]
      rfl
  · let e : SingleQuotVert I ≃ SingleQuotVert J :=
      Equiv.sumCongr (Equiv.refl Unit)
        { toFun := fun x ↦ ⟨π.symm x.1, fun h ↦ by
            obtain ⟨u, hu, huEq⟩ := Finset.mem_map.mp h
            exact x.2 (π.symm.injective huEq ▸ hu)⟩
          invFun := fun y ↦
            ⟨π y.1, fun h ↦ y.2 (Finset.mem_map.mpr ⟨π y.1, h, π.symm_apply_apply _⟩)⟩
          left_inv := fun x ↦ Subtype.ext (π.apply_symm_apply x.1)
          right_inv := fun y ↦ Subtype.ext (π.symm_apply_apply y.1) }
    refine ⟨{
      toMatrixIso := { toEquiv := e, map_mat := fun z₁ z₂ ↦ ?_ }
      map_extVec := fun z ↦ ?_ }⟩
    · cases z₁ with
      | inl _ =>
        cases z₂ with
        | inl _ => rfl
        | inr y =>
          change (∑ u ∈ I, E.mat.mat u y.1) = ∑ v ∈ J, E.mat.mat (π v) (π (π.symm y.1))
          rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun u _ ↦ by simp
      | inr x =>
        cases z₂ with
        | inl _ =>
          change (∑ u ∈ I, E.mat.mat x.1 u) = ∑ v ∈ J, E.mat.mat (π (π.symm x.1)) (π v)
          rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun u _ ↦ by simp
        | inr y =>
          change E.mat.mat x.1 y.1 = E.mat.mat (π (π.symm x.1)) (π (π.symm y.1))
          simp
    · cases z with
      | inl _ =>
        change (∑ u ∈ I, E.extVec u) = ∑ v ∈ J, E.extVec (π v)
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun u _ ↦ by simp
      | inr x =>
        change E.extVec x.1 = E.extVec (π (π.symm x.1))
        simp

/-! ### Connectivity of quotients, Proposition 2.4, Proposition 2.5, and Lemma 2.2 -/

/-- Walks in `M` project to walks in `M.contractBlocks P` via `blockProj P`. -/
lemma reachable_contractBlocks_of_reachable {V : Type*} [Fintype V] [DecidableEq V]
    (M : SymMat V) (P : PartialPartition (Finset.univ : Finset V)) {u v : V}
    (h : M.supportGraph.Reachable u v) :
    (M.contractBlocks P).supportGraph.Reachable (blockProj P u) (blockProj P v) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .rfl
  | @cons a c b hadj q ih =>
    by_cases heq : blockProj P a = blockProj P c
    · rw [heq]; exact ih
    · have hpos : 0 < (M.contractBlocks P).mat (blockProj P a) (blockProj P c) := by
        rw [SymMat.contractBlocks_mat_ne M P heq]
        have ha : a ∈ blockFiber P (blockProj P a) := (mem_blockFiber_iff P a _).mpr rfl
        have hc : c ∈ blockFiber P (blockProj P c) := (mem_blockFiber_iff P c _).mpr rfl
        have hle1 : M.mat a c ≤ ∑ v' ∈ blockFiber P (blockProj P c), M.mat a v' :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hc
        have hle2 : (∑ v' ∈ blockFiber P (blockProj P c), M.mat a v') ≤
            ∑ u' ∈ blockFiber P (blockProj P a), ∑ v' ∈ blockFiber P (blockProj P c), M.mat u' v' :=
          Finset.single_le_sum
            (f := fun u' ↦ ∑ v' ∈ blockFiber P (blockProj P c), M.mat u' v')
            (fun _ _ ↦ Nat.zero_le _) ha
        have h0 : 0 < M.mat a c := (SymMat.supportGraph_adj M a c).mp hadj
        omega
      exact (((SymMat.supportGraph_adj _ _ _).mpr hpos).reachable).trans ih

/-- Lifting walks from `M.contractBlocks P` back to `M` when every contracted block `B ∈ P.parts`
is graph-connected. -/
lemma reachable_of_reachable_contractBlocks {V : Type*} [Fintype V] [DecidableEq V]
    (M : SymMat V) (P : PartialPartition (Finset.univ : Finset V))
    (hconn : ∀ B ∈ P.parts, (M.submat B).IsGraphConnected)
    {u v : V} (h : (M.contractBlocks P).supportGraph.Reachable (blockProj P u) (blockProj P v)) :
    M.supportGraph.Reachable u v := by
  have hsubWalk : ∀ {B : Finset V} {x y : B},
      (M.submat B).supportGraph.Walk x y → M.supportGraph.Reachable x.1 y.1 := by
    intro B x y w
    induction w with
    | nil => exact .rfl
    | @cons x y z' hadj _ ih =>
      exact (((SymMat.supportGraph_adj M x.1 y.1).mpr
        ((SymMat.supportGraph_adj (M.submat B) x y).mp hadj)).reachable).trans ih
  have hfiberReach : ∀ (z : BlockQuotVert P) {a b : V},
      a ∈ blockFiber P z → b ∈ blockFiber P z → M.supportGraph.Reachable a b := by
    intro z a b ha hb
    cases z with
    | inl B =>
      obtain ⟨w⟩ :=
        ((SymMat.isGraphConnected_iff _).mp (hconn B.1 B.2)).preconnected ⟨a, ha⟩ ⟨b, hb⟩
      exact hsubWalk w
    | inr x =>
      have h1 : a = x.1 := Finset.mem_singleton.mp ha
      have h2 : b = x.1 := Finset.mem_singleton.mp hb
      rw [h1, h2]
  have hwalk : ∀ {z₁ z₂ : BlockQuotVert P}, (M.contractBlocks P).supportGraph.Walk z₁ z₂ →
      ∀ a ∈ blockFiber P z₁, ∀ b ∈ blockFiber P z₂, M.supportGraph.Reachable a b := by
    intro z₁ z₂ p
    induction p with
    | nil => intro a ha b hb; exact hfiberReach _ ha hb
    | @cons z₁ z₃ z₂ hadj q ih =>
      intro a ha b hb
      have hpos : 0 < (M.contractBlocks P).mat z₁ z₃ :=
        (SymMat.supportGraph_adj _ _ _).mp hadj
      have hne : z₁ ≠ z₃ := by rintro rfl; simp at hpos
      rw [SymMat.contractBlocks_mat_ne M P hne] at hpos
      obtain ⟨a', ha', hrow⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
      obtain ⟨c', hc', hent⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrow
      have hadjM : M.supportGraph.Adj a' c' :=
        (SymMat.supportGraph_adj M a' c').mpr (Nat.pos_of_ne_zero hent)
      exact (hfiberReach z₁ ha ha').trans (hadjM.reachable.trans (ih c' hc' b hb))
  obtain ⟨p⟩ := h
  exact hwalk p u ((mem_blockFiber_iff P u _).mpr rfl) v ((mem_blockFiber_iff P v _).mpr rfl)

/-- Proposition 2.5 (`main.tex` lines 1133–1160): when every contracted block `B ∈ P.parts` is
connected and `M.contractBlocks P` has at least two vertices (i.e., `P.parts ≠ {Finset.univ}`),
`M / (M_{B})` is connected iff `M` is connected. -/
theorem prop_2_5_contractBlocks_isConn_iff {V : Type*} [Fintype V] [DecidableEq V]
    (M : SymMat V) (P : PartialPartition (Finset.univ : Finset V))
    (hconn : ∀ B ∈ P.parts, (M.submat B).IsConn)
    (hntQ : Nontrivial (BlockQuotVert P)) :
    (M.contractBlocks P).IsConn ↔ M.IsConn := by
  have hGconn : ∀ B ∈ P.parts, (M.submat B).IsGraphConnected := fun B hB ↦
    (hconn B hB).isGraphConnected
  have hntV : Nontrivial V := by
    obtain ⟨z₁, z₂, hne⟩ := hntQ
    obtain ⟨u, hu⟩ := blockFiber_nonempty P z₁
    obtain ⟨v, hv⟩ := blockFiber_nonempty P z₂
    refine ⟨⟨u, v, fun huv ↦ ?_⟩⟩
    subst huv
    exact Finset.disjoint_left.mp (blockFiber_disjoint P hne) hu hv
  rw [SymMat.isConn_iff, SymMat.isConn_iff]
  constructor
  · rintro ⟨_, hQ⟩
    refine ⟨hntV, ⟨fun u v ↦ ?_⟩⟩
    exact reachable_of_reachable_contractBlocks M P hGconn
      (hQ.preconnected (blockProj P u) (blockProj P v))
  · rintro ⟨_, hM⟩
    refine ⟨hntQ, ⟨fun z₁ z₂ ↦ ?_⟩⟩
    obtain ⟨u, hu⟩ := blockFiber_nonempty P z₁
    obtain ⟨v, hv⟩ := blockFiber_nonempty P z₂
    have h1 := (mem_blockFiber_iff P u z₁).mp hu
    have h2 := (mem_blockFiber_iff P v z₂).mp hv
    rw [← h1, ← h2]
    exact reachable_contractBlocks_of_reachable M P (hM.preconnected u v)


end Papers.arxiv_2309_05009
