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

public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2309_05009.Isomorphism

import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Partial Partitions, Principal Submatrices, Zero-Extensions, and Indexed Direct Sums

Formalizes partial partitions `part(I)` (`PartialPartition I`) and refinement (`Refines`),
principal submatrix homomorphisms `ℜ_I` (`SymMat.submat`, `finSubmatHom`) and zero-extension
embeddings `ι_I` (`extendZeroHom`, `finExtendZeroHom`), and indexed block-diagonal direct sums
(`SymMat.sigmaSum`, `ExtSymMat.sigmaSum`).

## Main declarations

- `Papers.arxiv_2309_05009.PartialPartition`: families `part(I)` of nonempty pairwise disjoint
  subsets of `I`, with canonical `Finpartition` bridge and refinement `Refines`.
- `Papers.arxiv_2309_05009.SymMat.submat`, `finSubmatHom`, `extendZeroHom`, `finExtendZeroHom`,
  `finSubmatHom_nested`: principal submatrix homomorphisms `ℜ_I`, zero-extension embeddings `ι_I`,
  retraction `(ι_I N)_I = N`, and nested restriction `(M_I)_J = M_J`.
- `Papers.arxiv_2309_05009.SymMat.sigmaSum` and `ExtSymMat.sigmaSum`: indexed block-diagonal
  direct sums and monoid-product compatibility in `AdjClass` and `ExtAdjClass`.

## Source correspondence

Formalizes Section 2.1 (`Part(I)` and `part(I)` on lines 210–236) and Section 2.2 (`ℜ_I`, `ι_I`,
`(ι_I M_I)_I = M_I`, and `(M_I)_J = M_J` on lines 645–676) of Zhou Mai, *Dual of the Hopf Algebra
Consisting of the Adjacency Matrices*, `arXiv:2309.05009v1`.
-/

public section

namespace Papers.arxiv_2309_05009

open scoped BigOperators

/-! ### Partial partitions `part(I)` and refinement -/

/-- A partial partition in `part(I)` (`main.tex` lines 222–230): a finite set of nonempty pairwise
disjoint subsets of `I` (equivalently, a `Finpartition` of its union inside `I`). -/
@[ext]
structure PartialPartition {V : Type*} [DecidableEq V] (I : Finset V) where
  /-- Underlying family of disjoint nonempty blocks. -/
  parts : Finset (Finset V)
  /-- Every block lies inside `I`. -/
  subset_base : ∀ B ∈ parts, B ⊆ I
  /-- Every block is nonempty. -/
  nonempty_of_mem : ∀ B ∈ parts, B.Nonempty
  /-- Distinct blocks are disjoint. -/
  pairwiseDisjoint : (parts : Set (Finset V)).PairwiseDisjoint id

namespace PartialPartition

variable {V : Type*} [DecidableEq V] {I : Finset V}

/-- Support `⋃_{B ∈ P} B ⊆ I` of a partial partition `P ∈ part(I)`. -/
def support (P : PartialPartition I) : Finset V :=
  P.parts.biUnion id

lemma support_subset (P : PartialPartition I) : P.support ⊆ I := by
  intro x hx
  rw [support, Finset.mem_biUnion] at hx
  obtain ⟨B, hB, hxB⟩ := hx
  exact P.subset_base B hB hxB

lemma mem_support_iff (P : PartialPartition I) {x : V} :
    x ∈ P.support ↔ ∃ B ∈ P.parts, x ∈ B := by
  simp [support]

/-- Canonical `Finpartition` of `P.support` associated to `P ∈ part(I)`. -/
def toFinpartition (P : PartialPartition I) : Finpartition P.support where
  parts := P.parts
  supIndep := P.pairwiseDisjoint.supIndep
  sup_parts := by rw [support, Finset.sup_eq_biUnion]
  bot_notMem h0 := by
    obtain ⟨x, hx⟩ := P.nonempty_of_mem ∅ h0
    exact Finset.notMem_empty x hx

@[simp]
lemma toFinpartition_parts (P : PartialPartition I) :
    P.toFinpartition.parts = P.parts := by rfl

/-- View a full `Finpartition S` (`S ⊆ I`) as an element of `part(I)`. -/
def ofFinpartition {S : Finset V} (P : Finpartition S) (hS : S ⊆ I) : PartialPartition I where
  parts := P.parts
  subset_base _ hB := (P.le hB).trans hS
  nonempty_of_mem _ hB := P.nonempty_of_mem_parts hB
  pairwiseDisjoint := P.disjoint

@[simp]
lemma ofFinpartition_parts {S : Finset V} (P : Finpartition S) (hS : S ⊆ I) :
    (ofFinpartition P hS).parts = P.parts := by rfl

/-- Refinement relation `{I_i} ⊂ {J_j}` on `part(I)` (`main.tex` lines 231–235): every block of
`P` is contained in some block of `Q`. -/
def Refines (P Q : PartialPartition I) : Prop :=
  ∀ B ∈ P.parts, ∃ C ∈ Q.parts, B ⊆ C

lemma refines_iff (P Q : PartialPartition I) :
    P.Refines Q ↔ ∀ B ∈ P.parts, ∃ C ∈ Q.parts, B ⊆ C := Iff.rfl

lemma refines_refl (P : PartialPartition I) : P.Refines P :=
  fun B hB ↦ ⟨B, hB, Finset.Subset.refl B⟩

lemma refines_trans {P Q R : PartialPartition I} (hPQ : P.Refines Q) (hQR : Q.Refines R) :
    P.Refines R := by
  intro B hB
  obtain ⟨C, hC, hBC⟩ := hPQ B hB
  obtain ⟨D, hD, hCD⟩ := hQR C hC
  exact ⟨D, hD, hBC.trans hCD⟩

/-- If `B` is nonempty and lies in two blocks `C₁, C₂ ∈ Q.parts`, then `C₁ = C₂`. -/
lemma eq_of_subset_parts {Q : PartialPartition I} {B C₁ C₂ : Finset V}
    (hB : B.Nonempty) (hC₁ : C₁ ∈ Q.parts) (hC₂ : C₂ ∈ Q.parts)
    (h₁ : B ⊆ C₁) (h₂ : B ⊆ C₂) : C₁ = C₂ := by
  by_contra hne
  obtain ⟨x, hx⟩ := hB
  exact Finset.disjoint_left.mp (Q.pairwiseDisjoint hC₁ hC₂ hne) (h₁ hx) (h₂ hx)

end PartialPartition

/-! ### Principal submatrices `ℜ_I`, zero-extensions `ι_I`, and indexed direct sums -/

namespace SymMat

variable {V : Type*}

/-- Coordinate-free principal submatrix `M_s` on a `Finset` of vertices `s : Finset V`. -/
@[expose] def submat (s : Finset V) (M : SymMat V) : SymMat s where
  mat x y := M.mat x.1 y.1
  isSymm := by ext x y; exact M.mat_symm x.1 y.1
  diag_zero x := M.diag_zero x.1

@[simp]
lemma submat_mat (s : Finset V) (M : SymMat V) (x y : s) :
    (M.submat s).mat x y = M.mat x.1 y.1 := by rfl

/-- Principal submatrix homomorphism `M ↦ M_s` on `SymMat V`. -/
def submatHom (s : Finset V) : SymMat V →+ SymMat s where
  toFun := submat s
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl

/-- Order-preserving principal submatrix homomorphism `ℜ_I : M_adj(m, ℕ) →+ M_adj(|I|, ℕ)`
(`main.tex` lines 653–657). -/
@[expose] def finSubmatHom {m : ℕ} (I : Finset (Fin m)) : AdjMatrix m →+ AdjMatrix I.card where
  toFun M := (M.submat I).reindex (I.orderIsoOfFin rfl).toEquiv
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl

@[simp]
lemma finSubmatHom_apply_mat {m : ℕ} (I : Finset (Fin m)) (M : AdjMatrix m)
    (a b : Fin I.card) :
    (finSubmatHom I M).mat a b = M.mat (I.orderIsoOfFin rfl a) (I.orderIsoOfFin rfl b) := by
  rfl

/-- Zero-extension `ι_s : SymMat s →+ SymMat V` padding entries outside `s` by `0`
(`main.tex` lines 660–671). -/
def extendZeroHom [DecidableEq V] (s : Finset V) : SymMat s →+ SymMat V where
  toFun N :=
    { mat := Matrix.of fun i j ↦
        if hi : i ∈ s then if hj : j ∈ s then N.mat ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0
      isSymm := by
        ext i j
        simp only [Matrix.transpose_apply, Matrix.of_apply]
        by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [hi, hj, N.mat_symm]
      diag_zero i := by
        simp only [Matrix.of_apply]
        by_cases hi : i ∈ s <;> simp [hi] }
  map_zero' := by ext i j; simp
  map_add' A B := by
    ext i j
    simp only [add_mat, Matrix.add_apply, Matrix.of_apply]
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [hi, hj]

/-- Order-preserving zero-extension `ι_I : M_adj(|I|, ℕ) →+ M_adj(m, ℕ)` (`main.tex` L660). -/
def finExtendZeroHom {m : ℕ} (I : Finset (Fin m)) : AdjMatrix I.card →+ AdjMatrix m :=
  (extendZeroHom I).comp
    { toFun := fun N ↦ N.reindex (I.orderIsoOfFin rfl).toEquiv.symm
      map_zero' := by ext; rfl
      map_add' := fun _ _ ↦ by ext; rfl }

/-- Retraction identity `(ι_s N)_s = N` (in particular `(ι_I M_I)_I = M_I`, `main.tex` L672). -/
@[simp]
lemma submat_extendZeroHom [DecidableEq V] (s : Finset V) (N : SymMat s) :
    (extendZeroHom s N).submat s = N := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simp [extendZeroHom, hi, hj]

@[simp]
lemma finSubmatHom_finExtendZeroHom {m : ℕ} (I : Finset (Fin m)) (N : AdjMatrix I.card) :
    finSubmatHom I (finExtendZeroHom I N) = N := by
  ext a b
  simp [finSubmatHom, finExtendZeroHom]

/-- Coordinate-free nested submatrix identity for `J ⊆ I`. -/
def submatNestedIso [DecidableEq V] {I J : Finset V} (hJI : J ⊆ I) (M : SymMat V) :
    MatrixIso ((M.submat I).submat (I.attach.filter fun x ↦ x.1 ∈ J)) (M.submat J) where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
      invFun := fun y ↦ ⟨⟨y.1, hJI y.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, y.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_mat _ _ := rfl

/-- Exact matrix equality `(M_I)_{J'} = M_J` on `Fin`-indexed submatrices (`main.tex` L675). -/
theorem finSubmatHom_nested {m : ℕ} {I J : Finset (Fin m)} (hJI : J ⊆ I) (M : AdjMatrix m) :
    let J' : Finset (Fin I.card) :=
      Finset.univ.filter fun a ↦ (I.orderIsoOfFin rfl a : Fin m) ∈ J
    ∃ e : J'.card = J.card,
      (finSubmatHom J' (finSubmatHom I M)).reindex (Fin.castOrderIso e.symm).toEquiv =
        finSubmatHom J M := by
  intro J'
  let φ : J' ≃o J :=
    { toFun := fun a ↦ ⟨(I.orderIsoOfFin rfl a.1).1, (Finset.mem_filter.mp a.2).2⟩
      invFun := fun y ↦
        ⟨(I.orderIsoOfFin rfl).symm ⟨y.1, hJI y.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [y.2]⟩⟩
      left_inv := fun a ↦ Subtype.ext ((I.orderIsoOfFin rfl).symm_apply_apply a.1)
      right_inv := fun y ↦ by ext; simp
      map_rel_iff' := by
        intro a b
        change (I.orderIsoOfFin rfl a.1 : Fin m) ≤ (I.orderIsoOfFin rfl b.1 : Fin m) ↔ a.1 ≤ b.1
        exact (I.orderIsoOfFin rfl).le_iff_le }
  have hcard : J'.card = J.card := by simpa using Fintype.card_congr φ.toEquiv
  refine ⟨hcard, ?_⟩
  have hiso : (Fin.castOrderIso hcard.symm).trans ((J'.orderIsoOfFin rfl).trans φ) =
      J.orderIsoOfFin rfl := Subsingleton.elim _ _
  ext a b
  have ha := congrArg Subtype.val (DFunLike.congr_fun hiso a)
  have hb := congrArg Subtype.val (DFunLike.congr_fun hiso b)
  simp only [OrderIso.trans_apply] at ha hb
  exact congrArg₂ M.mat ha hb

/-- Indexed block-diagonal direct sum `⨁_a F_a` on `Σ a, X a`. -/
@[expose] noncomputable def sigmaSum {ι : Type*} {X : ι → Type*} (F : ∀ a, SymMat (X a)) :
    SymMat (Σ a, X a) where
  mat := Matrix.of fun x y ↦ by
    classical
    exact if h : x.1 = y.1 then (F x.1).mat x.2 (h ▸ y.2) else 0
  isSymm := by
    classical
    ext ⟨a, u⟩ ⟨b, v⟩
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases h : a = b
    · subst h; simp [(F a).mat_symm]
    · have h' : b ≠ a := Ne.symm h
      simp [h, h']
  diag_zero := by
    classical
    rintro ⟨a, u⟩
    simp

@[simp]
lemma sigmaSum_mat_same {ι : Type*} {X : ι → Type*} (F : ∀ a, SymMat (X a))
    (a : ι) (u v : X a) :
    (sigmaSum F).mat ⟨a, u⟩ ⟨a, v⟩ = (F a).mat u v := by
  simp [sigmaSum]

lemma sigmaSum_mat_eq_of_fst_eq {ι : Type*} {X : ι → Type*} (F : ∀ a, SymMat (X a))
    {x y : Σ a, X a} (h : x.1 = y.1) :
    (sigmaSum F).mat x y = (F x.1).mat x.2 (h ▸ y.2) := by
  rcases x with ⟨a, u⟩
  rcases y with ⟨b, v⟩
  dsimp only at h
  subst h
  simp

lemma sigmaSum_mat_ne {ι : Type*} {X : ι → Type*} (F : ∀ a, SymMat (X a))
    {a b : ι} (hab : a ≠ b) (u : X a) (v : X b) :
    (sigmaSum F).mat ⟨a, u⟩ ⟨b, v⟩ = 0 := by
  simp [sigmaSum, hab]

lemma degree_sigmaSum {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ a, Fintype (X a)]
    (F : ∀ a, SymMat (X a)) :
    (sigmaSum F).degree = ∑ a : ι, (F a).degree := by
  classical
  have h1 := two_mul_degree (sigmaSum F)
  have hsum : (∑ x : Σ a, X a, ∑ y : Σ a, X a, (sigmaSum F).mat x y) =
      ∑ a : ι, ∑ u : X a, ∑ v : X a, (F a).mat u v := by
    simp only [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      exact Finset.sum_eq_zero fun v _ ↦ sigmaSum_mat_ne F hba.symm u v
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  have h2 : ∑ a : ι, ∑ u : X a, ∑ v : X a, (F a).mat u v =
      2 * ∑ a : ι, (F a).degree := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ (two_mul_degree (F a)).symm
  omega

lemma noIsolated_sigmaSum_iff {ι : Type*} {X : ι → Type*} (F : ∀ a, SymMat (X a)) :
    (sigmaSum F).NoIsolated ↔ ∀ a : ι, (F a).NoIsolated := by
  simp only [noIsolated_iff]
  constructor
  · intro h a u
    obtain ⟨⟨b, v⟩, hpos⟩ := h ⟨a, u⟩
    by_cases hab : a = b
    · subst hab; exact ⟨v, by simpa using hpos⟩
    · rw [sigmaSum_mat_ne F hab] at hpos; simp at hpos
  · intro h ⟨a, u⟩
    obtain ⟨v, hv⟩ := h a u
    exact ⟨⟨a, v⟩, by simpa using hv⟩

end SymMat

private def insertSigmaEquiv {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    {b : ι} {s : Finset ι} (hb : b ∉ s) :
    (Σ a : (insert b s : Finset ι), X a.1) ≃ X b ⊕ Σ a : s, X a.1 where
  toFun x :=
    if hxb : x.1.1 = b then Sum.inl (hxb ▸ x.2)
    else Sum.inr ⟨⟨x.1.1, (Finset.mem_insert.mp x.1.2).resolve_left hxb⟩, x.2⟩
  invFun
    | Sum.inl u => ⟨⟨b, Finset.mem_insert_self b s⟩, u⟩
    | Sum.inr ⟨⟨a, ha⟩, u⟩ => ⟨⟨a, Finset.mem_insert_of_mem ha⟩, u⟩
  left_inv := fun ⟨⟨a, ha⟩, u⟩ ↦ by
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  right_inv := fun y ↦ by
    cases y with
    | inl u => simp
    | inr z =>
      rcases z with ⟨⟨a, ha⟩, u⟩
      have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
      simp [hab]

private lemma insertSigmaEquiv_apply_eq {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    {b : ι} {s : Finset ι} (hb : b ∉ s) (hb' : b ∈ insert b s) (u : X b) :
    insertSigmaEquiv hb ⟨⟨b, hb'⟩, u⟩ = Sum.inl u := by
  simp [insertSigmaEquiv]

private lemma insertSigmaEquiv_apply_ne {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    {b a : ι} {s : Finset ι} (hb : b ∉ s) (ha : a ∈ insert b s) (hab : a ≠ b) (u : X a) :
    insertSigmaEquiv hb ⟨⟨a, ha⟩, u⟩ =
      Sum.inr ⟨⟨a, (Finset.mem_insert.mp ha).resolve_left hab⟩, u⟩ := by
  simp [insertSigmaEquiv, hab]

private noncomputable def insertSigmaMatrixIso {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    (F : ∀ a, SymMat (X a)) {b : ι} {s : Finset ι} (hb : b ∉ s) :
    MatrixIso (SymMat.sigmaSum fun a : (insert b s : Finset ι) ↦ F a.1)
      ((F b).sum (SymMat.sigmaSum fun a : s ↦ F a.1)) where
  toEquiv := insertSigmaEquiv hb
  map_mat := fun ⟨⟨a₁, ha₁⟩, u₁⟩ ⟨⟨a₂, ha₂⟩, u₂⟩ ↦ by
    by_cases h1 : a₁ = b <;> by_cases h2 : a₂ = b
    · subst h1 h2
      rw [insertSigmaEquiv_apply_eq, insertSigmaEquiv_apply_eq]
      simp
    · subst h1
      have hne : (⟨a₁, ha₁⟩ : (insert a₁ s : Finset ι)) ≠ ⟨a₂, ha₂⟩ := fun h ↦
        h2 (congrArg Subtype.val h).symm
      rw [insertSigmaEquiv_apply_eq, insertSigmaEquiv_apply_ne _ _ h2,
        SymMat.sigmaSum_mat_ne _ hne, SymMat.sum_mat_inl_inr]
    · subst h2
      have hne : (⟨a₁, ha₁⟩ : (insert a₂ s : Finset ι)) ≠ ⟨a₂, ha₂⟩ := fun h ↦
        h1 (congrArg Subtype.val h)
      rw [insertSigmaEquiv_apply_ne _ _ h1, insertSigmaEquiv_apply_eq,
        SymMat.sigmaSum_mat_ne _ hne, SymMat.sum_mat_inr_inl]
    · rw [insertSigmaEquiv_apply_ne _ _ h1, insertSigmaEquiv_apply_ne _ _ h2,
        SymMat.sum_mat_inr_inr]
      by_cases h12 : a₁ = a₂
      · subst h12; simp
      · have hne1 : (⟨a₁, ha₁⟩ : (insert b s : Finset ι)) ≠ ⟨a₂, ha₂⟩ := fun h ↦
          h12 (congrArg Subtype.val h)
        have hne2 : (⟨a₁, (Finset.mem_insert.mp ha₁).resolve_left h1⟩ : s) ≠
            ⟨a₂, (Finset.mem_insert.mp ha₂).resolve_left h2⟩ := fun h ↦
          h12 (congrArg Subtype.val h)
        rw [SymMat.sigmaSum_mat_ne _ hne1, SymMat.sigmaSum_mat_ne _ hne2]

private def univSigmaEquiv (ι : Type*) [Fintype ι] (X : ι → Type*) :
    (Σ a, X a) ≃ Σ a : (Finset.univ : Finset ι), X a.1 where
  toFun x := ⟨⟨x.1, Finset.mem_univ x.1⟩, x.2⟩
  invFun x := ⟨x.1.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma univSigmaEquiv_apply {ι : Type*} [Fintype ι] {X : ι → Type*} (a : ι) (u : X a) :
    univSigmaEquiv ι X ⟨a, u⟩ = ⟨⟨a, Finset.mem_univ a⟩, u⟩ := rfl

private noncomputable def univSigmaMatrixIso {ι : Type*} [Fintype ι] {X : ι → Type*}
    (F : ∀ a, SymMat (X a)) :
    MatrixIso (SymMat.sigmaSum F) (SymMat.sigmaSum fun a : (Finset.univ : Finset ι) ↦ F a.1) where
  toEquiv := univSigmaEquiv ι X
  map_mat := fun ⟨a, u⟩ ⟨b, v⟩ ↦ by
    rw [univSigmaEquiv_apply, univSigmaEquiv_apply]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : (⟨a, Finset.mem_univ a⟩ : (Finset.univ : Finset ι)) ≠
          ⟨b, Finset.mem_univ b⟩ := fun h ↦ hab (congrArg Subtype.val h)
      rw [SymMat.sigmaSum_mat_ne _ hab, SymMat.sigmaSum_mat_ne _ hne]

/-- Class of an indexed block-diagonal direct sum equals the monoid product in `AdjClass`. -/
lemma AdjClass.ofSymMat_sigmaSum {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ a, Fintype (X a)]
    (F : ∀ a, SymMat (X a)) (hF : ∀ a, (F a).NoIsolated)
    (hsum : (SymMat.sigmaSum F).NoIsolated := (SymMat.noIsolated_sigmaSum_iff F).mpr hF) :
    AdjClass.ofSymMat (SymMat.sigmaSum F) hsum =
      ∏ a : ι, AdjClass.ofSymMat (F a) (hF a) := by
  classical
  have hSub : ∀ s : Finset ι,
      AdjClass.ofSymMat (SymMat.sigmaSum fun a : s ↦ F a.1)
        ((SymMat.noIsolated_sigmaSum_iff _).mpr fun a ↦ hF a.1) =
        ∏ a ∈ s, AdjClass.ofSymMat (F a) (hF a) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : IsEmpty (Σ a : (∅ : Finset ι), X a.1) := ⟨fun ⟨a, _⟩ ↦ Finset.notMem_empty a.1 a.2⟩
      simp
    | insert b s hb ih =>
      rw [Finset.prod_insert hb, ← ih, ← AdjClass.ofSymMat_sum, AdjClass.ofSymMat_eq_iff]
      exact ⟨insertSigmaMatrixIso F hb⟩
  rw [← hSub Finset.univ, AdjClass.ofSymMat_eq_iff]
  exact ⟨univSigmaMatrixIso F⟩

/-! ### Extended submatrices and indexed extended direct sums -/

/-- Principal submatrix `(M_s, b_s)` of an extended adjacency matrix `(M, b)` on `s : Finset V`. -/
@[expose] def ExtSymMat.submat {V : Type*} (s : Finset V) (E : ExtSymMat V) : ExtSymMat s where
  mat := E.mat.submat s
  extVec x := E.extVec x.1

/-- Indexed extended direct sum `⨁_a E_a` on `Σ a, X a`. -/
@[expose] noncomputable def ExtSymMat.sigmaSum {ι : Type*} {X : ι → Type*}
    (F : ∀ a, ExtSymMat (X a)) : ExtSymMat (Σ a, X a) where
  mat := SymMat.sigmaSum fun a ↦ (F a).mat
  extVec x := (F x.1).extVec x.2

lemma ExtSymMat.sigmaSum_noIsolated {ι : Type*} {X : ι → Type*}
    {F : ∀ a, ExtSymMat (X a)} (hF : ∀ a, (F a).mat.NoIsolated) :
    (ExtSymMat.sigmaSum F).mat.NoIsolated :=
  (SymMat.noIsolated_sigmaSum_iff fun a ↦ (F a).mat).mpr hF

private noncomputable def insertSigmaExtMatrixIso {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    (F : ∀ a, ExtSymMat (X a)) {b : ι} {s : Finset ι} (hb : b ∉ s) :
    ExtMatrixIso (ExtSymMat.sigmaSum fun a : (insert b s : Finset ι) ↦ F a.1)
      ((F b).sum (ExtSymMat.sigmaSum fun a : s ↦ F a.1)) where
  toMatrixIso := insertSigmaMatrixIso (fun a ↦ (F a).mat) hb
  map_extVec := fun ⟨⟨a, ha⟩, u⟩ ↦ by
    change (F a).extVec u =
      ((F b).sum (ExtSymMat.sigmaSum fun c : s ↦ F c.1)).extVec (insertSigmaEquiv hb ⟨⟨a, ha⟩, u⟩)
    by_cases hab : a = b
    · subst hab
      rw [insertSigmaEquiv_apply_eq]
      rfl
    · rw [insertSigmaEquiv_apply_ne _ _ hab]
      rfl

/-- Class of an indexed extended direct sum equals the monoid product in `ExtAdjClass`. -/
lemma ExtAdjClass.ofExtSymMat_sigmaSum {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ a, Fintype (X a)]
    (F : ∀ a, ExtSymMat (X a)) (hF : ∀ a, (F a).mat.NoIsolated)
    (hsum : (ExtSymMat.sigmaSum F).mat.NoIsolated := ExtSymMat.sigmaSum_noIsolated hF) :
    ExtAdjClass.ofExtSymMat (ExtSymMat.sigmaSum F) hsum =
      ∏ a : ι, ExtAdjClass.ofExtSymMat (F a) (hF a) := by
  classical
  have hSub : ∀ s : Finset ι,
      ExtAdjClass.ofExtSymMat (ExtSymMat.sigmaSum fun a : s ↦ F a.1)
        (ExtSymMat.sigmaSum_noIsolated fun a : s ↦ hF a.1) =
        ∏ a ∈ s, ExtAdjClass.ofExtSymMat (F a) (hF a) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : IsEmpty (Σ a : (∅ : Finset ι), X a.1) := ⟨fun ⟨a, _⟩ ↦ Finset.notMem_empty a.1 a.2⟩
      simp
    | insert b s hb ih =>
      rw [Finset.prod_insert hb, ← ih, ← ExtAdjClass.ofExtSymMat_sum,
        ExtAdjClass.ofExtSymMat_eq_iff]
      exact ⟨insertSigmaExtMatrixIso F hb⟩
  rw [← hSub Finset.univ, ExtAdjClass.ofExtSymMat_eq_iff]
  exact ⟨{ toMatrixIso := univSigmaMatrixIso fun a ↦ (F a).mat, map_extVec := fun _ ↦ rfl }⟩

end Papers.arxiv_2309_05009
