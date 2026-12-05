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

public import Papers.arxiv_2309_05009.Defs

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Matrix Isomorphisms, Automorphism Counts, and Direct-Sum Monoids of Orbits

Formalizes isomorphisms of symmetric zero-diagonal matrices (`MatrixIso`) and extended adjacency
matrices (`ExtMatrixIso`), automorphism cardinalities (`SymMat.autCard`), and the commutative
monoids of isomorphism classes `M_adj(+∞, ℕ)` (`AdjClass`) and `M_adj(+∞, ℕ)_{(e)}`
(`ExtAdjClass`), together with connected classes (`ConnClass`) and finiteness of each fixed-degree
slice `{x : AdjClass // x.degree = n}`.

## Main declarations

- `Papers.arxiv_2309_05009.MatrixIso` and `Papers.arxiv_2309_05009.ExtMatrixIso`: vertex
  bijections preserving internal and external edge multiplicities.
- `Papers.arxiv_2309_05009.SymMat.Aut`, `SymMat.autCard`, `card_matrixIso_eq_autCard`:
  automorphism groups and orbit-stabilizer isomorphism counts.
- `Papers.arxiv_2309_05009.AdjClass` and `Papers.arxiv_2309_05009.ConnClass`: isomorphism
  classes of non-isolated adjacency matrices (with `{0}` represented by `Fin 0`) forming a
  commutative monoid under direct sum, with `Finite {x : AdjClass // x.degree = n}`.
- `Papers.arxiv_2309_05009.ExtAdjClass`: isomorphism classes of extended adjacency matrices with
  non-isolated internal part, forming a commutative monoid under extended direct sum.

## Source correspondence

Formalizes Section 2.1 (permutation equivalence (2.1), orbit classes `{M}` and `{(M, b)}`,
`M_adj(+∞, ℕ)` (2.2), `M_adj(+∞, ℕ)_{(e)}` (2.3), direct-sum commutativity and associativity)
and Section 4.1's finite-dimensionality per degree (`main.tex` lines 294–537 and 3130–3140) of
Zhou Mai, *Dual of the Hopf Algebra Consisting of the Adjacency Matrices*, `arXiv:2309.05009v1`.

## Formalization Notes

Allowing isolated vertices (all-zero rows) in nonzero representatives of `M_adj(+∞, ℕ)` makes
the degree-`1` slice infinite (`K₂ ⊕ 0_r` for all `r : ℕ`) and breaks Definition 2.2 / Proposition
2.2; restricting representatives to `NoIsolated` (with `0 × 0` representing `{0}`) resolves both
issues while keeping every connected graph on `≥ 2` vertices (counterexamples in
`ErrataSection2.lean`).
-/

public section

namespace Papers.arxiv_2309_05009

open scoped BigOperators

/-! ### Matrix isomorphisms and automorphism groups -/

/-- An isomorphism between two symmetric zero-diagonal matrices `M` on `V` and `N` on `W`. -/
@[ext]
structure MatrixIso {V W : Type*} (M : SymMat V) (N : SymMat W) where
  /-- Underlying bijection of vertex sets. -/
  toEquiv : V ≃ W
  /-- Preservation of edge multiplicities. -/
  map_mat : ∀ i j : V, M.mat i j = N.mat (toEquiv i) (toEquiv j)

namespace MatrixIso

variable {V W U : Type*} {M : SymMat V} {N : SymMat W} {P : SymMat U}

/-- Identity isomorphism. -/
def refl (M : SymMat V) : MatrixIso M M where
  toEquiv := Equiv.refl V
  map_mat _ _ := rfl

/-- Inverse isomorphism. -/
def symm (e : MatrixIso M N) : MatrixIso N M where
  toEquiv := e.toEquiv.symm
  map_mat i j := by
    have h := e.map_mat (e.toEquiv.symm i) (e.toEquiv.symm j)
    simpa using h.symm

/-- Composition of matrix isomorphisms. -/
def trans (e₁ : MatrixIso M N) (e₂ : MatrixIso N P) : MatrixIso M P where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_mat i j := (e₁.map_mat i j).trans (e₂.map_mat (e₁.toEquiv i) (e₁.toEquiv j))

@[simp] lemma refl_toEquiv : (refl M).toEquiv = Equiv.refl V := by rfl
@[simp] lemma symm_toEquiv (e : MatrixIso M N) : e.symm.toEquiv = e.toEquiv.symm := by rfl
@[simp] lemma trans_toEquiv (e₁ : MatrixIso M N) (e₂ : MatrixIso N P) :
    (e₁.trans e₂).toEquiv = e₁.toEquiv.trans e₂.toEquiv := by rfl
@[simp] lemma symm_symm (e : MatrixIso M N) : e.symm.symm = e := by ext x; rfl
@[simp] lemma trans_symm (e : MatrixIso M N) : e.trans e.symm = refl M := by ext x; simp
@[simp] lemma symm_trans (e : MatrixIso M N) : e.symm.trans e = refl N := by ext x; simp
@[simp] lemma refl_trans (e : MatrixIso M N) : (refl M).trans e = e := by ext x; rfl
@[simp] lemma trans_refl (e : MatrixIso M N) : e.trans (refl N) = e := by ext x; rfl

lemma trans_assoc {T : Type*} {Q : SymMat T}
    (e₁ : MatrixIso M N) (e₂ : MatrixIso N P) (e₃ : MatrixIso P Q) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := by
  ext x; rfl

/-- Reindexing `M` along `e : W ≃ V` is isomorphic to `M`. -/
def ofReindex (e : W ≃ V) (M : SymMat V) : MatrixIso (M.reindex e) M where
  toEquiv := e
  map_mat _ _ := rfl

@[simp] lemma ofReindex_toEquiv (e : W ≃ V) (M : SymMat V) :
    (ofReindex e M).toEquiv = e := by rfl

/-- Characterization of matrix isomorphism via `reindex`. -/
lemma reindex_eq (e : MatrixIso M N) : N.reindex e.toEquiv = M := by
  ext i j
  exact (e.map_mat i j).symm

/-- Induced isomorphism of simple support graphs. -/
def toSupportGraphIso (e : MatrixIso M N) : M.supportGraph ≃g N.supportGraph where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro a b
    simp only [SymMat.supportGraph_adj]
    rw [e.map_mat]

/-- Direct-sum congruence of matrix isomorphisms. -/
def sumCongr {V₁ V₂ W₁ W₂ : Type*} {M₁ : SymMat V₁} {M₂ : SymMat V₂}
    {N₁ : SymMat W₁} {N₂ : SymMat W₂}
    (e₁ : MatrixIso M₁ N₁) (e₂ : MatrixIso M₂ N₂) : MatrixIso (M₁.sum M₂) (N₁.sum N₂) where
  toEquiv := Equiv.sumCongr e₁.toEquiv e₂.toEquiv
  map_mat i j := by
    cases i <;> cases j
    · exact e₁.map_mat _ _
    · rfl
    · rfl
    · exact e₂.map_mat _ _

@[simp]
lemma sumCongr_toEquiv {V₁ V₂ W₁ W₂ : Type*} {M₁ : SymMat V₁} {M₂ : SymMat V₂}
    {N₁ : SymMat W₁} {N₂ : SymMat W₂}
    (e₁ : MatrixIso M₁ N₁) (e₂ : MatrixIso M₂ N₂) :
    (sumCongr e₁ e₂).toEquiv = Equiv.sumCongr e₁.toEquiv e₂.toEquiv := by rfl

/-- Commutativity of coordinate-free direct sum. -/
def sumComm (M : SymMat V) (N : SymMat W) : MatrixIso (M.sum N) (N.sum M) where
  toEquiv := Equiv.sumComm V W
  map_mat i j := by cases i <;> cases j <;> simp

@[simp]
lemma sumComm_toEquiv (M : SymMat V) (N : SymMat W) :
    (sumComm M N).toEquiv = Equiv.sumComm V W := by rfl

/-- Associativity of coordinate-free direct sum. -/
def sumAssoc (M : SymMat V) (N : SymMat W) (P : SymMat U) :
    MatrixIso ((M.sum N).sum P) (M.sum (N.sum P)) where
  toEquiv := Equiv.sumAssoc V W U
  map_mat i j := by
    rcases i with (v | w) | u <;> rcases j with (v' | w') | u' <;> simp

@[simp]
lemma sumAssoc_toEquiv (M : SymMat V) (N : SymMat W) (P : SymMat U) :
    (sumAssoc M N P).toEquiv = Equiv.sumAssoc V W U := by rfl

/-- Left unit of coordinate-free direct sum with the empty `Fin 0` matrix. -/
def emptySum (M : SymMat V) : MatrixIso ((0 : AdjMatrix 0).sum M) M where
  toEquiv := Equiv.emptySum (Fin 0) V
  map_mat i j := by
    cases i with
    | inl v => exact Fin.elim0 v
    | inr v =>
      cases j with
      | inl w => exact Fin.elim0 w
      | inr w => simp

/-- Right unit of coordinate-free direct sum with the empty `Fin 0` matrix. -/
def sumEmpty (M : SymMat V) : MatrixIso (M.sum (0 : AdjMatrix 0)) M where
  toEquiv := Equiv.sumEmpty V (Fin 0)
  map_mat i j := by
    cases i with
    | inl v =>
      cases j with
      | inl w => simp
      | inr w => exact Fin.elim0 w
    | inr v => exact Fin.elim0 v

/-- Isomorphisms preserve vertex cardinality. -/
lemma card_eq [Fintype V] [Fintype W] (e : MatrixIso M N) :
    Fintype.card V = Fintype.card W :=
  Fintype.card_congr e.toEquiv

/-- Isomorphisms preserve degree. -/
lemma degree_eq [Fintype V] [Fintype W] (e : MatrixIso M N) : M.degree = N.degree := by
  rw [← e.reindex_eq, SymMat.degree_reindex]

/-- Isomorphisms preserve `NoIsolated`. -/
lemma noIsolated_iff (e : MatrixIso M N) : M.NoIsolated ↔ N.NoIsolated := by
  rw [← e.reindex_eq, SymMat.noIsolated_reindex]

/-- Isomorphisms preserve `IsGraphConnected`. -/
lemma isGraphConnected_iff (e : MatrixIso M N) : M.IsGraphConnected ↔ N.IsGraphConnected := by
  rw [← e.reindex_eq, SymMat.isGraphConnected_reindex]

/-- Isomorphisms preserve `IsConn`. -/
lemma isConn_iff (e : MatrixIso M N) : M.IsConn ↔ N.IsConn := by
  rw [← e.reindex_eq, SymMat.isConn_reindex]

/-- Equivalence between `MatrixIso M N` and vertex bijections preserving all entries. -/
def equivSubtype (M : SymMat V) (N : SymMat W) :
    MatrixIso M N ≃ {e : V ≃ W // ∀ i j : V, M.mat i j = N.mat (e i) (e j)} where
  toFun φ := ⟨φ.toEquiv, φ.map_mat⟩
  invFun φ := ⟨φ.1, φ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite type of matrix isomorphisms between finite symmetric matrices. -/
noncomputable instance instFintype [Fintype V] [Fintype W] :
    Fintype (MatrixIso M N) := by
  classical
  have : Fintype (V ≃ W) := Equiv.instFintype
  exact Fintype.ofEquiv _ (equivSubtype M N).symm

/-- Existence of a `MatrixIso` between `AdjMatrix m`s agrees with `permAct` equivalence. -/
lemma nonempty_iff_exists_permAct {m : ℕ} {M₁ M₂ : AdjMatrix m} :
    Nonempty (MatrixIso M₁ M₂) ↔ ∃ π : Equiv.Perm (Fin m), M₁ = SymMat.permAct π M₂ := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.toEquiv, e.reindex_eq.symm⟩
  · rintro ⟨π, rfl⟩
    exact ⟨ofReindex π M₂⟩

end MatrixIso

/-- Automorphisms of `M : SymMat V`. -/
abbrev SymMat.Aut {V : Type*} (M : SymMat V) := MatrixIso M M

/-- Number of automorphisms of a finite adjacency matrix `M`. -/
noncomputable def SymMat.autCard {V : Type*} [Fintype V] (M : SymMat V) : ℕ :=
  Fintype.card (SymMat.Aut M)

lemma SymMat.autCard_pos {V : Type*} [Fintype V] (M : SymMat V) : 0 < M.autCard := by
  unfold SymMat.autCard
  have : Nonempty (SymMat.Aut M) := ⟨MatrixIso.refl M⟩
  exact Fintype.card_pos

lemma MatrixIso.autCard_eq {V W : Type*} [Fintype V] [Fintype W]
    {M : SymMat V} {N : SymMat W} (e : MatrixIso M N) : M.autCard = N.autCard := by
  unfold SymMat.autCard
  refine Fintype.card_congr
    { toFun := fun φ ↦ e.symm.trans (φ.trans e)
      invFun := fun ψ ↦ e.trans (ψ.trans e.symm)
      left_inv := fun φ ↦ by ext x; simp
      right_inv := fun ψ ↦ by ext x; simp }

/-- If `M` and `N` are isomorphic, the number of isomorphisms `M ≃ N` equals `N.autCard`. -/
lemma card_matrixIso_eq_autCard {V W : Type*} [Fintype V] [Fintype W]
    {M : SymMat V} {N : SymMat W}
    (h : Nonempty (MatrixIso M N)) :
    Fintype.card (MatrixIso M N) = N.autCard := by
  obtain ⟨e⟩ := h
  unfold SymMat.autCard
  refine Fintype.card_congr
    { toFun := fun φ ↦ e.symm.trans φ
      invFun := fun ψ ↦ e.trans ψ
      left_inv := fun φ ↦ by ext x; simp
      right_inv := fun ψ ↦ by ext x; simp }

/-- Automorphism count of the empty `0 × 0` matrix is `1`. -/
lemma autCard_zero_fin_zero : (0 : AdjMatrix 0).autCard = 1 := by
  unfold SymMat.autCard
  have : Unique (SymMat.Aut (0 : AdjMatrix 0)) :=
    { default := MatrixIso.refl 0
      uniq := fun φ ↦ by ext x; exact Fin.elim0 x }
  exact Fintype.card_unique

/-! ### Isomorphisms of extended adjacency matrices -/

/-- An isomorphism between extended adjacency matrices `(M₁, b₁)` on `V` and `(M₂, b₂)` on `W`. -/
@[ext]
structure ExtMatrixIso {V W : Type*} (E₁ : ExtSymMat V) (E₂ : ExtSymMat W) where
  /-- Underlying isomorphism of internal adjacency matrices. -/
  toMatrixIso : MatrixIso E₁.mat E₂.mat
  /-- Preservation of external line multiplicities. -/
  map_extVec : ∀ i : V, E₁.extVec i = E₂.extVec (toMatrixIso.toEquiv i)

namespace ExtMatrixIso

variable {V W U : Type*} {E₁ : ExtSymMat V} {E₂ : ExtSymMat W} {E₃ : ExtSymMat U}

/-- Identity extended isomorphism. -/
def refl (E : ExtSymMat V) : ExtMatrixIso E E where
  toMatrixIso := MatrixIso.refl E.mat
  map_extVec _ := rfl

/-- Inverse extended isomorphism. -/
def symm (e : ExtMatrixIso E₁ E₂) : ExtMatrixIso E₂ E₁ where
  toMatrixIso := e.toMatrixIso.symm
  map_extVec i := by
    have h := e.map_extVec (e.toMatrixIso.toEquiv.symm i)
    simpa using h.symm

/-- Composition of extended isomorphisms. -/
def trans (e₁ : ExtMatrixIso E₁ E₂) (e₂ : ExtMatrixIso E₂ E₃) : ExtMatrixIso E₁ E₃ where
  toMatrixIso := e₁.toMatrixIso.trans e₂.toMatrixIso
  map_extVec i := (e₁.map_extVec i).trans (e₂.map_extVec (e₁.toMatrixIso.toEquiv i))

/-- Reindexing `E` along `e : W ≃ V` gives an isomorphic extended matrix. -/
def ofReindex (e : W ≃ V) (E : ExtSymMat V) : ExtMatrixIso (E.reindex e) E where
  toMatrixIso := MatrixIso.ofReindex e E.mat
  map_extVec _ := rfl

lemma reindex_eq (e : ExtMatrixIso E₁ E₂) : E₂.reindex e.toMatrixIso.toEquiv = E₁ := by
  ext x y
  · exact (e.toMatrixIso.map_mat x y).symm
  · exact (e.map_extVec x).symm

/-- Existence of an `ExtMatrixIso` on `Fin m` agrees with `ExtSymMat.permAct` equivalence. -/
lemma nonempty_iff_exists_permAct {m : ℕ} {E₁ E₂ : ExtAdjMatrix m} :
    Nonempty (ExtMatrixIso E₁ E₂) ↔ ∃ π : Equiv.Perm (Fin m), E₁ = ExtSymMat.permAct π E₂ := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.toMatrixIso.toEquiv, e.reindex_eq.symm⟩
  · rintro ⟨π, rfl⟩
    exact ⟨ofReindex π E₂⟩

/-- Direct-sum congruence of extended isomorphisms. -/
def sumCongr {V₁ V₂ W₁ W₂ : Type*} {A₁ : ExtSymMat V₁} {A₂ : ExtSymMat V₂}
    {B₁ : ExtSymMat W₁} {B₂ : ExtSymMat W₂}
    (e₁ : ExtMatrixIso A₁ B₁) (e₂ : ExtMatrixIso A₂ B₂) :
    ExtMatrixIso (A₁.sum A₂) (B₁.sum B₂) where
  toMatrixIso := MatrixIso.sumCongr e₁.toMatrixIso e₂.toMatrixIso
  map_extVec x := by cases x with | inl v => exact e₁.map_extVec v | inr w => exact e₂.map_extVec w

/-- Commutativity of extended direct sum. -/
def sumComm (A : ExtSymMat V) (B : ExtSymMat W) : ExtMatrixIso (A.sum B) (B.sum A) where
  toMatrixIso := MatrixIso.sumComm A.mat B.mat
  map_extVec x := by cases x <;> rfl

/-- Associativity of extended direct sum. -/
def sumAssoc (A : ExtSymMat V) (B : ExtSymMat W) (C : ExtSymMat U) :
    ExtMatrixIso ((A.sum B).sum C) (A.sum (B.sum C)) where
  toMatrixIso := MatrixIso.sumAssoc A.mat B.mat C.mat
  map_extVec x := by rcases x with (v | w) | u <;> rfl

lemma degree_eq [Fintype V] [Fintype W] (e : ExtMatrixIso E₁ E₂) :
    E₁.degree = E₂.degree := by
  simp only [ExtSymMat.degree_eq]
  exact e.toMatrixIso.degree_eq

lemma extLineCount_eq [Fintype V] [Fintype W] (e : ExtMatrixIso E₁ E₂) :
    E₁.extLineCount = E₂.extLineCount := by
  simp only [ExtSymMat.extLineCount_def, e.map_extVec]
  exact Fintype.sum_equiv e.toMatrixIso.toEquiv _ _ fun _ ↦ rfl

lemma isConn_iff (e : ExtMatrixIso E₁ E₂) : E₁.IsConn ↔ E₂.IsConn := by
  simp only [ExtSymMat.isConn_iff]
  exact e.toMatrixIso.isConn_iff

end ExtMatrixIso

/-! ### The commutative monoid `AdjClass` (`M_adj(+∞, ℕ)`) and `ConnClass` -/

/-- Canonical `Type 0` carrier of finite non-isolated `Fin`-indexed adjacency matrices
(where `m = 0` represents `{0}`). -/
abbrev NoIsoAdjCarrier : Type :=
  {p : Σ m : ℕ, AdjMatrix m // p.2.NoIsolated}

/-- Setoid of `MatrixIso` equivalence on `NoIsoAdjCarrier`. -/
def noIsoAdjSetoid : Setoid NoIsoAdjCarrier where
  r p q := Nonempty (MatrixIso p.1.2 q.1.2)
  iseqv :=
    { refl := fun p ↦ ⟨MatrixIso.refl p.1.2⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- Isomorphism classes `M_adj(+∞, ℕ)` of non-isolated adjacency matrices (with `{0}` as the
empty `0 × 0` class `1`). -/
abbrev AdjClass : Type :=
  Quotient noIsoAdjSetoid

namespace AdjClass

/-- Project any finite non-isolated symmetric matrix `M : SymMat V` to its class in `AdjClass`. -/
noncomputable def ofSymMat {V : Type*} [Fintype V] (M : SymMat V) (hM : M.NoIsolated) :
    AdjClass :=
  Quotient.mk noIsoAdjSetoid
    ⟨⟨Fintype.card V, M.reindex (Fintype.equivFin V).symm⟩,
      (SymMat.noIsolated_reindex _ _).mpr hM⟩

/-- Two finite non-isolated symmetric matrices determine the same `AdjClass` iff they are
isomorphic via `MatrixIso`. -/
theorem ofSymMat_eq_iff {V W : Type*} [Fintype V] [Fintype W]
    {M : SymMat V} {N : SymMat W} {hM : M.NoIsolated} {hN : N.NoIsolated} :
    ofSymMat M hM = ofSymMat N hN ↔ Nonempty (MatrixIso M N) := by
  unfold ofSymMat
  rw [Quotient.eq]
  change Nonempty (MatrixIso (M.reindex (Fintype.equivFin V).symm)
    (N.reindex (Fintype.equivFin W).symm)) ↔ Nonempty (MatrixIso M N)
  exact ⟨fun ⟨e⟩ ↦ ⟨((MatrixIso.ofReindex (Fintype.equivFin V).symm M).symm.trans e).trans
      (MatrixIso.ofReindex (Fintype.equivFin W).symm N)⟩,
    fun ⟨e⟩ ↦ ⟨((MatrixIso.ofReindex (Fintype.equivFin V).symm M).trans e).trans
      (MatrixIso.ofReindex (Fintype.equivFin W).symm N).symm⟩⟩

/-- Every `x : AdjClass` is represented by some `M : AdjMatrix m` with `M.NoIsolated`. -/
lemma exists_rep (x : AdjClass) :
    ∃ (m : ℕ) (M : AdjMatrix m) (hM : M.NoIsolated), x = ofSymMat M hM := by
  refine Quotient.inductionOn x fun p ↦ ⟨p.1.1, p.1.2, p.2, ?_⟩
  exact Quotient.sound ⟨(MatrixIso.ofReindex (Fintype.equivFin (Fin p.1.1)).symm p.1.2).symm⟩

lemma emptyNoIso : (0 : AdjMatrix 0).NoIsolated :=
  (SymMat.noIsolated_iff _).mpr fun i ↦ Fin.elim0 i

noncomputable instance instOne : One AdjClass where
  one := ofSymMat (0 : AdjMatrix 0) emptyNoIso

noncomputable instance instMul : Mul AdjClass where
  mul := Quotient.lift₂ (s₁ := noIsoAdjSetoid) (s₂ := noIsoAdjSetoid)
    (fun p q ↦ ofSymMat (p.1.2.sum q.1.2) ((SymMat.noIsolated_sum_iff _ _).mpr ⟨p.2, q.2⟩))
    (by intro _ _ _ _ ⟨e₁⟩ ⟨e₂⟩; exact ofSymMat_eq_iff.mpr ⟨MatrixIso.sumCongr e₁ e₂⟩)

lemma one_eq_ofSymMat_zero : (1 : AdjClass) = ofSymMat (0 : AdjMatrix 0) emptyNoIso := by rfl

lemma ofSymMat_sum {V W : Type*} [Fintype V] [Fintype W]
    (M : SymMat V) (N : SymMat W) (hM : M.NoIsolated) (hN : N.NoIsolated)
    (hsum : (M.sum N).NoIsolated := (SymMat.noIsolated_sum_iff M N).mpr ⟨hM, hN⟩) :
    ofSymMat (M.sum N) hsum = ofSymMat M hM * ofSymMat N hN :=
  (ofSymMat_eq_iff (hM := hsum)
    (hN := (SymMat.noIsolated_sum_iff _ _).mpr
      ⟨(SymMat.noIsolated_reindex _ _).mpr hM, (SymMat.noIsolated_reindex _ _).mpr hN⟩)).mpr
    ⟨(MatrixIso.sumCongr (MatrixIso.ofReindex _ M) (MatrixIso.ofReindex _ N)).symm⟩

lemma ofSymMat_directSum {m n : ℕ} (M : AdjMatrix m) (N : AdjMatrix n)
    (hM : M.NoIsolated) (hN : N.NoIsolated)
    (hsum : (M.directSum N).NoIsolated := (SymMat.noIsolated_directSum_iff M N).mpr ⟨hM, hN⟩) :
    ofSymMat (M.directSum N) hsum = ofSymMat M hM * ofSymMat N hN := by
  rw [← ofSymMat_sum M N hM hN, ofSymMat_eq_iff]
  exact ⟨MatrixIso.ofReindex finSumFinEquiv.symm (M.sum N)⟩

/-- Commutative monoid structure on `AdjClass` given by direct sum `⊕`, with unit `1 = {0}`. -/
noncomputable instance instCommMonoid : CommMonoid AdjClass where
  mul_assoc a b c := by
    obtain ⟨_, M₁, h₁, rfl⟩ := exists_rep a
    obtain ⟨_, M₂, h₂, rfl⟩ := exists_rep b
    obtain ⟨_, M₃, h₃, rfl⟩ := exists_rep c
    rw [← ofSymMat_sum, ← ofSymMat_sum, ← ofSymMat_sum, ← ofSymMat_sum, ofSymMat_eq_iff]
    exact ⟨MatrixIso.sumAssoc M₁ M₂ M₃⟩
  one_mul a := by
    obtain ⟨_, M, hM, rfl⟩ := exists_rep a
    rw [one_eq_ofSymMat_zero, ← ofSymMat_sum, ofSymMat_eq_iff]
    exact ⟨MatrixIso.emptySum M⟩
  mul_one a := by
    obtain ⟨_, M, hM, rfl⟩ := exists_rep a
    rw [one_eq_ofSymMat_zero, ← ofSymMat_sum, ofSymMat_eq_iff]
    exact ⟨MatrixIso.sumEmpty M⟩
  mul_comm a b := by
    obtain ⟨_, M₁, h₁, rfl⟩ := exists_rep a
    obtain ⟨_, M₂, h₂, rfl⟩ := exists_rep b
    rw [← ofSymMat_sum, ← ofSymMat_sum, ofSymMat_eq_iff]
    exact ⟨MatrixIso.sumComm M₁ M₂⟩

@[simp]
lemma ofSymMat_empty {V : Type*} [Fintype V] [IsEmpty V] (M : SymMat V) (hM : M.NoIsolated) :
    ofSymMat M hM = 1 := by
  rw [one_eq_ofSymMat_zero, ofSymMat_eq_iff]
  exact ⟨{ toEquiv := Equiv.equivOfIsEmpty V (Fin 0), map_mat := fun i _ ↦ isEmptyElim i }⟩

/-- Edge degree `deg {M}` of an adjacency matrix class. -/
def degree : AdjClass → ℕ :=
  Quotient.lift (fun p ↦ p.1.2.degree) fun _ _ ⟨e⟩ ↦ e.degree_eq

@[simp]
lemma degree_ofSymMat {V : Type*} [Fintype V] (M : SymMat V) (hM : M.NoIsolated) :
    (ofSymMat M hM).degree = M.degree :=
  SymMat.degree_reindex _ M

@[simp]
lemma degree_one : (1 : AdjClass).degree = 0 := by
  rw [one_eq_ofSymMat_zero, degree_ofSymMat, SymMat.degree_zero]

@[simp]
lemma degree_mul (x y : AdjClass) : (x * y).degree = x.degree + y.degree := by
  obtain ⟨_, M₁, h₁, rfl⟩ := exists_rep x
  obtain ⟨_, M₂, h₂, rfl⟩ := exists_rep y
  rw [← ofSymMat_sum, degree_ofSymMat, degree_ofSymMat, degree_ofSymMat, SymMat.degree_sum]

lemma degree_prod {ι : Type*} (s : Finset ι) (f : ι → AdjClass) :
    (∏ i ∈ s, f i).degree = ∑ i ∈ s, (f i).degree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.prod_insert ha, Finset.sum_insert ha, ih]

/-- In `AdjClass`, degree is `0` iff the class is the unit `{0}`. -/
@[simp]
lemma degree_eq_zero_iff {x : AdjClass} : x.degree = 0 ↔ x = 1 := by
  obtain ⟨m, M, hM, rfl⟩ := exists_rep x
  rw [degree_ofSymMat, SymMat.degree_eq_zero_iff]
  constructor
  · rintro rfl
    cases m with
    | zero => exact ofSymMat_empty 0 hM
    | succ k =>
      exfalso
      obtain ⟨j, hj⟩ := (SymMat.noIsolated_iff _).mp hM 0
      simp at hj
  · intro h
    rw [one_eq_ofSymMat_zero, ofSymMat_eq_iff] at h
    obtain ⟨e⟩ := h
    have hcard := e.card_eq
    simp only [Fintype.card_fin] at hcard
    subst hcard
    ext i j
    exact Fin.elim0 i

/-- Vertex count (matrix order) of a class in `AdjClass`. -/
def order : AdjClass → ℕ :=
  Quotient.lift (fun p ↦ p.1.1) fun _ _ ⟨e⟩ ↦ by simpa using e.card_eq

@[simp]
lemma order_ofSymMat {V : Type*} [Fintype V] (M : SymMat V) (hM : M.NoIsolated) :
    (ofSymMat M hM).order = Fintype.card V := by rfl

@[simp]
lemma order_one : (1 : AdjClass).order = 0 := by
  rw [one_eq_ofSymMat_zero, order_ofSymMat]
  simp

@[simp]
lemma order_mul (x y : AdjClass) : (x * y).order = x.order + y.order := by
  obtain ⟨_, M₁, h₁, rfl⟩ := exists_rep x
  obtain ⟨_, M₂, h₂, rfl⟩ := exists_rep y
  rw [← ofSymMat_sum, order_ofSymMat, order_ofSymMat, order_ofSymMat, Fintype.card_sum]

/-- Automorphism group cardinality `|Aut(M)|` of a class `{M} ∈ AdjClass`. -/
noncomputable def autCard : AdjClass → ℕ :=
  Quotient.lift (fun p ↦ p.1.2.autCard) fun _ _ ⟨e⟩ ↦ e.autCard_eq

@[simp]
lemma autCard_ofSymMat {V : Type*} [Fintype V] (M : SymMat V) (hM : M.NoIsolated) :
    (ofSymMat M hM).autCard = M.autCard :=
  (MatrixIso.ofReindex (Fintype.equivFin V).symm M).autCard_eq

lemma autCard_pos (x : AdjClass) : 0 < x.autCard := by
  obtain ⟨_, M, hM, rfl⟩ := exists_rep x
  rw [autCard_ofSymMat]
  exact M.autCard_pos

@[simp]
lemma autCard_one : (1 : AdjClass).autCard = 1 := by
  rw [one_eq_ofSymMat_zero, autCard_ofSymMat, autCard_zero_fin_zero]

/-- Non-unit connectedness predicate on `AdjClass` (`|V| ≥ 2` and connected support graph). -/
def IsConn : AdjClass → Prop :=
  Quotient.lift (fun p ↦ p.1.2.IsConn) fun _ _ ⟨e⟩ ↦ propext e.isConn_iff

@[simp]
lemma isConn_ofSymMat {V : Type*} [Fintype V] (M : SymMat V) (hM : M.NoIsolated) :
    (ofSymMat M hM).IsConn ↔ M.IsConn :=
  SymMat.isConn_reindex _ M

lemma not_isConn_one : ¬ (1 : AdjClass).IsConn := by
  rw [one_eq_ofSymMat_zero, isConn_ofSymMat, SymMat.isConn_iff]
  rintro ⟨⟨a, _, _⟩, _⟩
  exact Fin.elim0 a

lemma IsConn.ne_one {x : AdjClass} (hx : x.IsConn) : x ≠ 1 := by
  rintro rfl
  exact not_isConn_one hx

lemma IsConn.degree_pos {x : AdjClass} (hx : x.IsConn) : 0 < x.degree :=
  Nat.pos_of_ne_zero (mt degree_eq_zero_iff.mp hx.ne_one)

/-- Finiteness of the set of isomorphism classes in `AdjClass` of any fixed edge degree `n`
(`main.tex` line 3139). -/
instance instFiniteDegreeSlice (n : ℕ) : Finite {x : AdjClass // x.degree = n} := by
  let Raw := {p : NoIsoAdjCarrier // p.1.2.degree = n}
  let Bound := Σ m : Fin (2 * n + 1), Fin m.val → Fin m.val → Fin (n + 1)
  have hInj : Function.Injective (fun r : Raw ↦
      (⟨⟨r.1.1.1, Nat.lt_succ_of_le (by
          have h := r.1.2.card_le_two_mul_degree
          simpa [r.2] using h)⟩,
        fun i j ↦ ⟨r.1.1.2.mat i j, Nat.lt_succ_of_le (by
          simpa [r.2] using r.1.1.2.entry_le_degree i j)⟩⟩ : Bound)) := by
    intro r₁ r₂ h
    rcases r₁ with ⟨⟨⟨m₁, M₁⟩, hM₁⟩, hd₁⟩
    rcases r₂ with ⟨⟨⟨m₂, M₂⟩, hM₂⟩, hd₂⟩
    have hm : m₁ = m₂ := congrArg (fun b : Bound ↦ b.1.val) h
    subst hm
    have hfn : (fun i j ↦ (⟨M₁.mat i j, _⟩ : Fin (n + 1))) =
        (fun i j ↦ (⟨M₂.mat i j, _⟩ : Fin (n + 1))) := eq_of_heq (Sigma.ext_iff.mp h).2
    have hmat : M₁ = M₂ := by
      ext i j
      exact congrArg Fin.val (congrFun (congrFun hfn i) j)
    subst hmat
    rfl
  have : Finite Raw := Finite.of_injective _ hInj
  refine Finite.of_surjective
    (fun r : Raw ↦ (⟨Quotient.mk noIsoAdjSetoid r.1, r.2⟩ : {x : AdjClass // x.degree = n})) ?_
  rintro ⟨x, hx⟩
  refine Quotient.inductionOn x (fun p hp ↦ ⟨⟨p, hp⟩, rfl⟩) hx

end AdjClass

/-- Subtype of non-zero connected isomorphism classes in `AdjClass`. -/
abbrev ConnClass : Type :=
  {x : AdjClass // x.IsConn}

/-! ### The commutative monoid `ExtAdjClass` (`M_adj(+∞, ℕ)_{(e)}`) -/

/-- Canonical `Type 0` carrier of extended adjacency matrices with non-isolated internal part. -/
abbrev NoIsoExtCarrier : Type :=
  {p : Σ m : ℕ, ExtAdjMatrix m // p.2.mat.NoIsolated}

/-- Setoid of `ExtMatrixIso` equivalence on `NoIsoExtCarrier`. -/
def noIsoExtSetoid : Setoid NoIsoExtCarrier where
  r p q := Nonempty (ExtMatrixIso p.1.2 q.1.2)
  iseqv :=
    { refl := fun p ↦ ⟨ExtMatrixIso.refl p.1.2⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- Isomorphism classes `M_adj(+∞, ℕ)_{(e)}` of extended adjacency matrices. -/
abbrev ExtAdjClass : Type :=
  Quotient noIsoExtSetoid

namespace ExtAdjClass

private lemma reindex_noIsolated {V W : Type*} (e : W ≃ V) {E : ExtSymMat V}
    (hE : E.mat.NoIsolated) : (E.reindex e).mat.NoIsolated :=
  (SymMat.noIsolated_reindex e E.mat).mpr hE

/-- Project any finite extended symmetric matrix `E : ExtSymMat V` with `E.mat.NoIsolated` to
`ExtAdjClass`. -/
noncomputable def ofExtSymMat {V : Type*} [Fintype V] (E : ExtSymMat V) (hE : E.mat.NoIsolated) :
    ExtAdjClass :=
  Quotient.mk noIsoExtSetoid
    ⟨⟨Fintype.card V, E.reindex (Fintype.equivFin V).symm⟩,
      reindex_noIsolated (Fintype.equivFin V).symm hE⟩

/-- Two extended symmetric matrices determine the same `ExtAdjClass` iff they are isomorphic. -/
theorem ofExtSymMat_eq_iff {V W : Type*} [Fintype V] [Fintype W]
    {E₁ : ExtSymMat V} {E₂ : ExtSymMat W} {h₁ : E₁.mat.NoIsolated} {h₂ : E₂.mat.NoIsolated} :
    ofExtSymMat E₁ h₁ = ofExtSymMat E₂ h₂ ↔ Nonempty (ExtMatrixIso E₁ E₂) := by
  unfold ofExtSymMat
  rw [Quotient.eq]
  change Nonempty (ExtMatrixIso (E₁.reindex _) (E₂.reindex _)) ↔ Nonempty (ExtMatrixIso E₁ E₂)
  exact ⟨fun ⟨e⟩ ↦
      ⟨((ExtMatrixIso.ofReindex _ E₁).symm.trans e).trans (ExtMatrixIso.ofReindex _ E₂)⟩,
    fun ⟨e⟩ ↦
      ⟨((ExtMatrixIso.ofReindex _ E₁).trans e).trans (ExtMatrixIso.ofReindex _ E₂).symm⟩⟩

lemma exists_rep (x : ExtAdjClass) :
    ∃ (m : ℕ) (E : ExtAdjMatrix m) (hE : E.mat.NoIsolated), x = ofExtSymMat E hE := by
  refine Quotient.inductionOn x fun p ↦ ⟨p.1.1, p.1.2, p.2, ?_⟩
  exact Quotient.sound ⟨(ExtMatrixIso.ofReindex (Fintype.equivFin (Fin p.1.1)).symm p.1.2).symm⟩

/-- Empty `0 × 0` extended adjacency matrix representing `{0}` in `ExtAdjClass`. -/
def emptyExt : ExtAdjMatrix 0 where
  mat := 0
  extVec i := Fin.elim0 i

lemma emptyExt_noIso : emptyExt.mat.NoIsolated :=
  (SymMat.noIsolated_iff _).mpr fun i ↦ Fin.elim0 i

noncomputable instance instOne : One ExtAdjClass where
  one := ofExtSymMat emptyExt emptyExt_noIso

lemma sum_noIsolated {V W : Type*} {E₁ : ExtSymMat V} {E₂ : ExtSymMat W}
    (h₁ : E₁.mat.NoIsolated) (h₂ : E₂.mat.NoIsolated) :
    (E₁.sum E₂).mat.NoIsolated :=
  (SymMat.noIsolated_sum_iff E₁.mat E₂.mat).mpr ⟨h₁, h₂⟩

noncomputable instance instMul : Mul ExtAdjClass where
  mul := Quotient.lift₂ (s₁ := noIsoExtSetoid) (s₂ := noIsoExtSetoid)
    (fun p q ↦ ofExtSymMat (p.1.2.sum q.1.2) (sum_noIsolated p.2 q.2))
    (by intro _ _ _ _ ⟨e₁⟩ ⟨e₂⟩; exact ofExtSymMat_eq_iff.mpr ⟨ExtMatrixIso.sumCongr e₁ e₂⟩)

lemma one_eq_ofExtSymMat_empty :
    (1 : ExtAdjClass) = ofExtSymMat emptyExt emptyExt_noIso := by rfl

lemma ofExtSymMat_sum {V W : Type*} [Fintype V] [Fintype W]
    (E₁ : ExtSymMat V) (E₂ : ExtSymMat W) (h₁ : E₁.mat.NoIsolated) (h₂ : E₂.mat.NoIsolated)
    (hsum : (E₁.sum E₂).mat.NoIsolated := sum_noIsolated h₁ h₂) :
    ofExtSymMat (E₁.sum E₂) hsum = ofExtSymMat E₁ h₁ * ofExtSymMat E₂ h₂ :=
  (ofExtSymMat_eq_iff (h₁ := hsum)
    (h₂ := sum_noIsolated (reindex_noIsolated _ h₁) (reindex_noIsolated _ h₂))).mpr
    ⟨(ExtMatrixIso.sumCongr (ExtMatrixIso.ofReindex _ E₁) (ExtMatrixIso.ofReindex _ E₂)).symm⟩

lemma ofExtSymMat_directSum {m n : ℕ} (E₁ : ExtAdjMatrix m) (E₂ : ExtAdjMatrix n)
    (h₁ : E₁.mat.NoIsolated) (h₂ : E₂.mat.NoIsolated)
    (hsum : (E₁.directSum E₂).mat.NoIsolated :=
      (SymMat.noIsolated_directSum_iff E₁.mat E₂.mat).mpr ⟨h₁, h₂⟩) :
    ofExtSymMat (E₁.directSum E₂) hsum = ofExtSymMat E₁ h₁ * ofExtSymMat E₂ h₂ := by
  rw [← ofExtSymMat_sum E₁ E₂ h₁ h₂, ofExtSymMat_eq_iff]
  exact ⟨ExtMatrixIso.ofReindex finSumFinEquiv.symm (E₁.sum E₂)⟩

/-- Commutative monoid structure on `ExtAdjClass` given by extended direct sum `⊕`. -/
noncomputable instance instCommMonoid : CommMonoid ExtAdjClass where
  mul_assoc a b c := by
    obtain ⟨_, A, hA, rfl⟩ := exists_rep a
    obtain ⟨_, B, hB, rfl⟩ := exists_rep b
    obtain ⟨_, C, hC, rfl⟩ := exists_rep c
    rw [← ofExtSymMat_sum, ← ofExtSymMat_sum, ← ofExtSymMat_sum, ← ofExtSymMat_sum,
      ofExtSymMat_eq_iff]
    exact ⟨ExtMatrixIso.sumAssoc A B C⟩
  one_mul a := by
    obtain ⟨_, A, hA, rfl⟩ := exists_rep a
    rw [one_eq_ofExtSymMat_empty, ← ofExtSymMat_sum, ofExtSymMat_eq_iff]
    exact ⟨{ toMatrixIso := MatrixIso.emptySum A.mat
             map_extVec := fun x ↦ by cases x with | inl i => exact Fin.elim0 i | inr _ => rfl }⟩
  mul_one a := by
    obtain ⟨_, A, hA, rfl⟩ := exists_rep a
    rw [one_eq_ofExtSymMat_empty, ← ofExtSymMat_sum, ofExtSymMat_eq_iff]
    exact ⟨{ toMatrixIso := MatrixIso.sumEmpty A.mat
             map_extVec := fun x ↦ by cases x with | inl _ => rfl | inr i => exact Fin.elim0 i }⟩
  mul_comm a b := by
    obtain ⟨_, A, hA, rfl⟩ := exists_rep a
    obtain ⟨_, B, hB, rfl⟩ := exists_rep b
    rw [← ofExtSymMat_sum, ← ofExtSymMat_sum, ofExtSymMat_eq_iff]
    exact ⟨ExtMatrixIso.sumComm A B⟩

@[simp]
lemma ofExtSymMat_empty {V : Type*} [Fintype V] [IsEmpty V]
    (E : ExtSymMat V) (hE : E.mat.NoIsolated) :
    ofExtSymMat E hE = 1 := by
  rw [one_eq_ofExtSymMat_empty, ofExtSymMat_eq_iff]
  exact ⟨{ toMatrixIso := { toEquiv := Equiv.equivOfIsEmpty V (Fin 0)
                            map_mat := fun i _ ↦ isEmptyElim i }
           map_extVec := fun i ↦ isEmptyElim i }⟩

/-- Internal degree `deg {(M, a)} = deg M` on `ExtAdjClass`. -/
def degree : ExtAdjClass → ℕ :=
  Quotient.lift (fun p ↦ p.1.2.degree) fun _ _ ⟨e⟩ ↦ e.degree_eq

@[simp]
lemma degree_ofExtSymMat {V : Type*} [Fintype V] (E : ExtSymMat V) (hE : E.mat.NoIsolated) :
    (ofExtSymMat E hE).degree = E.degree := by
  change (E.reindex _).degree = E.degree
  simp only [ExtSymMat.degree_eq]
  exact SymMat.degree_reindex _ E.mat

@[simp]
lemma degree_one : (1 : ExtAdjClass).degree = 0 := by
  rw [one_eq_ofExtSymMat_empty, degree_ofExtSymMat, ExtSymMat.degree_eq]
  exact SymMat.degree_zero

@[simp]
lemma degree_mul (x y : ExtAdjClass) : (x * y).degree = x.degree + y.degree := by
  obtain ⟨_, A, hA, rfl⟩ := exists_rep x
  obtain ⟨_, B, hB, rfl⟩ := exists_rep y
  rw [← ofExtSymMat_sum, degree_ofExtSymMat, degree_ofExtSymMat, degree_ofExtSymMat]
  simp only [ExtSymMat.degree_eq]
  exact SymMat.degree_sum A.mat B.mat

@[simp]
lemma degree_eq_zero_iff {x : ExtAdjClass} : x.degree = 0 ↔ x = 1 := by
  obtain ⟨m, E, hE, rfl⟩ := exists_rep x
  rw [degree_ofExtSymMat, ExtSymMat.degree_eq, SymMat.degree_eq_zero_iff]
  constructor
  · intro h0
    cases m with
    | zero => exact ofExtSymMat_empty E hE
    | succ k =>
      exfalso
      obtain ⟨j, hj⟩ := (SymMat.noIsolated_iff _).mp hE 0
      rw [h0] at hj
      simp at hj
  · intro h
    rw [one_eq_ofExtSymMat_empty, ofExtSymMat_eq_iff] at h
    obtain ⟨e⟩ := h
    have hcard := e.toMatrixIso.card_eq
    simp only [Fintype.card_fin] at hcard
    subst hcard
    ext i j
    exact Fin.elim0 i

/-- Total external line count `|a|` on `ExtAdjClass`. -/
def extLineCount : ExtAdjClass → ℕ :=
  Quotient.lift (fun p ↦ p.1.2.extLineCount) fun _ _ ⟨e⟩ ↦ e.extLineCount_eq

@[simp]
lemma extLineCount_ofExtSymMat {V : Type*} [Fintype V] (E : ExtSymMat V) (hE : E.mat.NoIsolated) :
    (ofExtSymMat E hE).extLineCount = E.extLineCount :=
  (ExtMatrixIso.ofReindex (Fintype.equivFin V).symm E).extLineCount_eq

/-- Connectedness predicate on `ExtAdjClass`. -/
def IsConn : ExtAdjClass → Prop :=
  Quotient.lift (fun p ↦ p.1.2.IsConn) fun _ _ ⟨e⟩ ↦ propext e.isConn_iff

@[simp]
lemma isConn_ofExtSymMat {V : Type*} [Fintype V] (E : ExtSymMat V) (hE : E.mat.NoIsolated) :
    (ofExtSymMat E hE).IsConn ↔ E.IsConn := by
  change (E.reindex _).IsConn ↔ E.IsConn
  simp only [ExtSymMat.isConn_iff]
  exact SymMat.isConn_reindex _ E.mat

end ExtAdjClass

end Papers.arxiv_2309_05009
