/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josua Illian, Li Li, "Gr\"obner bases for
   bipartite determinantal ideals", arXiv:2305.01724 (v3), https://arxiv.org/abs/2305.01724v3, DOI:
   https://doi.org/10.1080/00927872.2024.2372686. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.RingTheory.Nullstellensatz
public import Papers.arxiv_2305_01724.BipartiteQuiver
public import Papers.arxiv_2305_01724.TensorFlattening
public import TauCeti.RingTheory.MvPolynomial.Groebner.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Double Determinantal Ideals, Tensor Flattenings, and Triple Determinantal Ideals

This module connects bipartite determinantal ideals on a 2-vertex bipartite quiver to double
determinantal ideals, tensor flattenings of order-3 and order-`n` tensors, and triple
determinantal ideals:

1. **Monomial order and Gröbner basis transport:** `equivMonomialOrder` pushes forward a
   `MonomialOrder` along `e : σ ≃ τ`, and `isGroebnerBasis_renameEquiv` transfers
   `MonomialOrder.IsGroebnerBasis` along `MvPolynomial.renameEquiv`.
2. **Double determinantal quivers and ideals:** `doubleQuiver r` and `doubleDim m n` yield
   `doubleLatticeEquiv`, `doublePolyEquiv`, `doubleMatrixA`, `doubleMatrixB`,
   `doubleDeterminantalGenerators`, `doubleDeterminantalIdeal`, and bridges to
   `bipartiteDeterminantalIdeal` and 3-tensor flattenings (`flattening1`, `flattening2`).
3. **Worked example `m = n = r = u = v = 2`:** `double2222Generators` and
   `doubleDeterminantalIdeal_2222`.
4. **Order-`n` tensor flattening pairs:** `flatteningPairMat1`, `flatteningPairMat2`,
   `flatteningPairOrder`, and `isGroebnerBasis_flatteningPair_of_bipartite`.
5. **Double versus triple determinantal ideals:** `doubleFlatteningIdeal`,
   `tripleDeterminantalIdeal`, strict containment when `(u - 1) * (v - 1) > w - 1` via
   `counterexampleTensor`, and zero-locus / radical equality when `(u - 1) * (v - 1) ≤ w - 1`.

## Main declarations

* `Papers.arxiv_2305_01724.equivMonomialOrder`,
  `Papers.arxiv_2305_01724.isGroebnerBasis_renameEquiv`
* `Papers.arxiv_2305_01724.doubleQuiver`, `Papers.arxiv_2305_01724.doubleDim`,
  `Papers.arxiv_2305_01724.doubleLatticeEquiv`, `Papers.arxiv_2305_01724.doublePolyEquiv`,
  `Papers.arxiv_2305_01724.doubleMatrixA`, `Papers.arxiv_2305_01724.doubleMatrixB`,
  `Papers.arxiv_2305_01724.doubleDeterminantalGenerators`,
  `Papers.arxiv_2305_01724.doubleDeterminantalIdeal`,
  `Papers.arxiv_2305_01724.ideal_map_doublePolyEquiv`,
  `Papers.arxiv_2305_01724.isGroebnerBasis_doubleDeterminantal_of_bipartite`
* `Papers.arxiv_2305_01724.genericTensor3`, `Papers.arxiv_2305_01724.tensor3IdxEquiv`,
  `Papers.arxiv_2305_01724.tensor3PolyEquiv`, `Papers.arxiv_2305_01724.minorIdeal_transpose`
  (with minor ideals via `(LinearMap.range _).minorsIdeal` / `Submodule.minorsIdeal`),
  `Papers.arxiv_2305_01724.double2222Generators`,
  `Papers.arxiv_2305_01724.doubleDeterminantalIdeal_2222`
* `Papers.arxiv_2305_01724.flatteningPairMat1`, `Papers.arxiv_2305_01724.flatteningPairMat2`,
  `Papers.arxiv_2305_01724.flatteningPairOrder`,
  `Papers.arxiv_2305_01724.isGroebnerBasis_flatteningPair_of_bipartite`
* `Papers.arxiv_2305_01724.doubleFlatteningIdeal`,
  `Papers.arxiv_2305_01724.tripleDeterminantalIdeal`,
  `Papers.arxiv_2305_01724.doubleFlatteningIdeal_lt_tripleDeterminantalIdeal`,
  `Papers.arxiv_2305_01724.zeroLocus_doubleFlatteningIdeal_eq`,
  `Papers.arxiv_2305_01724.radical_doubleFlatteningIdeal_eq`

## Source correspondence

Corresponds to `arXiv:2305.01724v3` (`main.tex`), Sections 3.2,
3.3, and 3.4 (, ,
, , and ).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_01724

open MvPolynomial Finset
open scoped MonomialOrder

/-! ### Monomial order and Gröbner basis transport -/

section MonomialOrderTransport

/-- Push forward a monomial order on `σ` along a variable equivalence `e : σ ≃ τ`. -/
noncomputable def equivMonomialOrder {σ τ : Type*} (e : σ ≃ τ) (m : MonomialOrder σ) :
    MonomialOrder τ where
  syn := m.syn
  toSyn := (Finsupp.domCongr e.symm).trans m.toSyn
  toSyn_monotone := fun _ _ hab ↦
    m.toSyn_monotone (show Finsupp.domCongr e.symm _ ≤ Finsupp.domCongr e.symm _ from
      fun x ↦ by simpa using hab (e x))

private lemma domCongr_symm_eq_mapDomain {σ τ : Type*} (e : σ ≃ τ) (a : τ →₀ ℕ) :
    Finsupp.domCongr e.symm a = a.mapDomain e.symm := by
  ext x; rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Finsupp.mapDomain_equiv_apply]

theorem equivMonomialOrder_le_iff {σ τ : Type*} (e : σ ≃ τ) (m : MonomialOrder σ)
    (a b : τ →₀ ℕ) :
    a ≼[equivMonomialOrder e m] b ↔ a.mapDomain e.symm ≼[m] b.mapDomain e.symm := by
  change m.toSyn (Finsupp.domCongr e.symm a) ≤ m.toSyn (Finsupp.domCongr e.symm b) ↔ _
  rw [domCongr_symm_eq_mapDomain, domCongr_symm_eq_mapDomain]

theorem equivMonomialOrder_lt_iff {σ τ : Type*} (e : σ ≃ τ) (m : MonomialOrder σ)
    (a b : τ →₀ ℕ) :
    a ≺[equivMonomialOrder e m] b ↔ a.mapDomain e.symm ≺[m] b.mapDomain e.symm := by
  change m.toSyn (Finsupp.domCongr e.symm a) < m.toSyn (Finsupp.domCongr e.symm b) ↔ _
  rw [domCongr_symm_eq_mapDomain, domCongr_symm_eq_mapDomain]

theorem equivMonomialOrder_mapDomain_le_iff {σ τ : Type*} (e : σ ≃ τ) (m : MonomialOrder σ)
    (a b : σ →₀ ℕ) :
    a.mapDomain e ≼[equivMonomialOrder e m] b.mapDomain e ↔ a ≼[m] b := by
  rw [equivMonomialOrder_le_iff, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]; simp

theorem equivMonomialOrder_mapDomain_lt_iff {σ τ : Type*} (e : σ ≃ τ) (m : MonomialOrder σ)
    (a b : σ →₀ ℕ) :
    a.mapDomain e ≺[equivMonomialOrder e m] b.mapDomain e ↔ a ≺[m] b := by
  rw [equivMonomialOrder_lt_iff, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]; simp

private lemma ideal_map_rename_coe {σ τ R : Type*} [CommSemiring R] (e : σ ≃ τ)
    (I : Ideal (MvPolynomial σ R)) :
    ((I.map (MvPolynomial.rename (R := R) e).toRingHom : Ideal (MvPolynomial τ R)) :
        Set (MvPolynomial τ R)) = MvPolynomial.rename e '' (I : Set (MvPolynomial σ R)) := by
  ext y; simp only [SetLike.mem_coe, Set.mem_image]
  simpa using Ideal.mem_map_iff_of_surjective (MvPolynomial.rename (R := R) e).toRingHom
    (MvPolynomial.rename_surjective e e.surjective) (y := y)

/-- Transfer `MonomialOrder.IsGroebnerBasis` along `MvPolynomial.renameEquiv` whenever the
variable equivalence carries `m` to `m'`. -/
theorem isGroebnerBasis_renameEquiv {σ τ R : Type*} [CommSemiring R]
    {m : MonomialOrder σ} {m' : MonomialOrder τ} (e : σ ≃ τ)
    (hm : ∀ a b : σ →₀ ℕ, a ≼[m] b ↔ a.mapDomain e ≼[m'] b.mapDomain e)
    {G : Set (MvPolynomial σ R)} {I : Ideal (MvPolynomial σ R)}
    (h : m.IsGroebnerBasis G I) :
    m'.IsGroebnerBasis (MvPolynomial.renameEquiv R e '' G)
      (I.map (MvPolynomial.renameEquiv R e).toRingHom) := by
  have heq_set : MvPolynomial.renameEquiv R e '' G = MvPolynomial.rename e '' G := by ext p; simp
  have heq_map : I.map (MvPolynomial.renameEquiv R e).toRingHom =
      I.map (MvPolynomial.rename (R := R) e).toRingHom := rfl
  rw [heq_set, heq_map]
  refine MonomialOrder.IsGroebnerBasis.mk ?_ ?_
  · rintro _ ⟨g, hg, rfl⟩; exact Ideal.mem_map_of_mem _ (h.subset hg)
  · have hcongr : (fun p : MvPolynomial σ R ↦ m'.leadingTerm (MvPolynomial.rename e p)) =
        (fun p : MvPolynomial σ R ↦ MvPolynomial.rename e (m.leadingTerm p)) :=
      funext (MonomialOrder.leadingTerm_rename hm)
    have him_I : m'.leadingTerm ''
        ((I.map (MvPolynomial.rename (R := R) e).toRingHom : Ideal _) : Set _) =
        MvPolynomial.rename e '' (m.leadingTerm '' (I : Set (MvPolynomial σ R))) := by
      rw [ideal_map_rename_coe, Set.image_image, Set.image_image, hcongr]
    have him_G : m'.leadingTerm '' (MvPolynomial.rename e '' G) =
        MvPolynomial.rename e '' (m.leadingTerm '' G) := by
      rw [Set.image_image, Set.image_image, hcongr]
    rw [him_I, him_G, ← Ideal.map_span, ← Ideal.map_span, h.span_leadingTerm_image]

end MonomialOrderTransport

/-! ### Double determinantal quivers, matrices, and ideals -/

section DoubleDeterminantal

/-- The 2-vertex, `r`-arrow bipartite quiver with sink `0`, source `1`, and `r` arrows `1 → 0`. -/
@[reducible]
def doubleQuiver (r : ℕ) : BipartiteQuiver where
  numVertices := 2
  numArrows := r
  isSink := fun | ⟨0, _⟩ => true | ⟨1, _⟩ => false
  src := fun _ ↦ ⟨1, by decide⟩
  tgt := fun _ ↦ ⟨0, by decide⟩
  src_not_sink := fun _ ↦ rfl
  tgt_is_sink := fun _ ↦ rfl

/-- Dimension vector `![m, n]` for `doubleQuiver r`, assigning `m` rows to sink `0` and `n`
columns to source `1`. -/
@[reducible]
def doubleDim (m n : ℕ) : Fin 2 → ℕ := ![m, n]

/-- Equivalence identifying `LatticePoint (doubleQuiver r) (doubleDim m n)` with triples
`(i, j, k) : Fin m × Fin n × Fin r` (row, column, page). -/
def doubleLatticeEquiv (m n r : ℕ) :
    LatticePoint (doubleQuiver r) (doubleDim m n) ≃ Fin m × Fin n × Fin r where
  toFun p := (p.row, p.col, p.page)
  invFun ijk := ⟨ijk.2.2, ijk.1, ijk.2.1⟩
  left_inv p := by cases p; rfl
  right_inv _ := rfl

@[simp] theorem doubleLatticeEquiv_apply (m n r : ℕ)
    (p : LatticePoint (doubleQuiver r) (doubleDim m n)) :
    doubleLatticeEquiv m n r p = (p.row, p.col, p.page) := rfl

@[simp] theorem doubleLatticeEquiv_symm_apply (m n r : ℕ) (ijk : Fin m × Fin n × Fin r) :
    (doubleLatticeEquiv m n r).symm ijk = ⟨ijk.2.2, ijk.1, ijk.2.1⟩ := rfl

/-- Algebra equivalence identifying the bipartite polynomial ring on `doubleQuiver r` with
`MvPolynomial (Fin m × Fin n × Fin r) K`. -/
noncomputable def doublePolyEquiv (K : Type*) [CommSemiring K] (m n r : ℕ) :
    MvPolynomial (LatticePoint (doubleQuiver r) (doubleDim m n)) K ≃ₐ[K]
      MvPolynomial (Fin m × Fin n × Fin r) K :=
  MvPolynomial.renameEquiv K (doubleLatticeEquiv m n r)

@[simp] theorem doublePolyEquiv_X {K : Type*} [CommSemiring K] (m n r : ℕ)
    (p : LatticePoint (doubleQuiver r) (doubleDim m n)) :
    doublePolyEquiv K m n r (MvPolynomial.X p) = MvPolynomial.X (doubleLatticeEquiv m n r p) :=
  MvPolynomial.rename_X _ _

/-- The reading-by-page lexicographic monomial order on `Fin m × Fin n × Fin r` transferred from
`lexOrder (canonicalOrder (doubleQuiver r) (doubleDim m n))`. -/
noncomputable def doubleLexOrder (m n r : ℕ) : MonomialOrder (Fin m × Fin n × Fin r) :=
  equivMonomialOrder (doubleLatticeEquiv m n r)
    (lexOrder (canonicalOrder (doubleQuiver r) (doubleDim m n)))

theorem doubleLexOrder_single_lt_single (m n r : ℕ) (a b : Fin m × Fin n × Fin r) :
    Finsupp.single a 1 ≺[doubleLexOrder m n r] Finsupp.single b 1 ↔
      b.2.2 < a.2.2 ∨ (b.2.2 = a.2.2 ∧ (b.1 < a.1 ∨ (b.1 = a.1 ∧ b.2.1 < a.2.1))) := by
  have ha : Finsupp.single a 1 = (Finsupp.single ((doubleLatticeEquiv m n r).symm a) 1).mapDomain
      (doubleLatticeEquiv m n r) := by rw [Finsupp.mapDomain_single, Equiv.apply_symm_apply]
  have hb : Finsupp.single b 1 = (Finsupp.single ((doubleLatticeEquiv m n r).symm b) 1).mapDomain
      (doubleLatticeEquiv m n r) := by rw [Finsupp.mapDomain_single, Equiv.apply_symm_apply]
  have hlt := @lexOrder_single_lt_single (doubleQuiver r) (doubleDim m n)
    (canonicalOrder (doubleQuiver r) (doubleDim m n))
    ((doubleLatticeEquiv m n r).symm a) ((doubleLatticeEquiv m n r).symm b)
  have hcan := @canonicalOrder_lt_iff (doubleQuiver r) (doubleDim m n)
    ((doubleLatticeEquiv m n r).symm b) ((doubleLatticeEquiv m n r).symm a)
  rw [ha, hb, doubleLexOrder, equivMonomialOrder_mapDomain_lt_iff, hlt, hcan]
  simp only [doubleLatticeEquiv_symm_apply, Fin.ext_iff, Fin.lt_def]

/-- The horizontally concatenated generic matrix `A = [X^{(1)} | ⋯ | X^{(r)}]`. -/
noncomputable def doubleMatrixA (K : Type*) [CommSemiring K] (m n r : ℕ) :
    Matrix (Fin m) (Fin r × Fin n) (MvPolynomial (Fin m × Fin n × Fin r) K) :=
  Matrix.of fun i kj ↦ MvPolynomial.X (i, kj.2, kj.1)

/-- The vertically concatenated generic matrix `B = [X^{(1)}; ⋯; X^{(r)}]`. -/
noncomputable def doubleMatrixB (K : Type*) [CommSemiring K] (m n r : ℕ) :
    Matrix (Fin r × Fin m) (Fin n) (MvPolynomial (Fin m × Fin n × Fin r) K) :=
  Matrix.of fun ki j ↦ MvPolynomial.X (ki.2, j, ki.1)

@[simp] theorem doubleMatrixA_apply {K : Type*} [CommSemiring K] (m n r : ℕ)
    (i : Fin m) (kj : Fin r × Fin n) :
    doubleMatrixA K m n r i kj = MvPolynomial.X (i, kj.2, kj.1) := rfl

@[simp] theorem doubleMatrixB_apply {K : Type*} [CommSemiring K] (m n r : ℕ)
    (ki : Fin r × Fin m) (j : Fin n) :
    doubleMatrixB K m n r ki j = MvPolynomial.X (ki.2, j, ki.1) := rfl

/-- The set of strict `u × u` minors of `doubleMatrixA`. -/
def strictMinorsA (K : Type*) [CommRing K] (m n r u : ℕ) :
    Set (MvPolynomial (Fin m × Fin n × Fin r) K) :=
  { f | ∃ (rows : Fin u → Fin m) (cols : Fin u → Fin r ×ₗ Fin n),
      StrictMono rows ∧ StrictMono cols ∧
      f = ((doubleMatrixA K m n r).submatrix rows (ofLex ∘ cols)).det }

/-- The set of strict `v × v` minors of `doubleMatrixB`. -/
def strictMinorsB (K : Type*) [CommRing K] (m n r v : ℕ) :
    Set (MvPolynomial (Fin m × Fin n × Fin r) K) :=
  { f | ∃ (rows : Fin v → Fin r ×ₗ Fin m) (cols : Fin v → Fin n),
      StrictMono rows ∧ StrictMono cols ∧
      f = ((doubleMatrixB K m n r).submatrix (ofLex ∘ rows) cols).det }

/-- Canonical strict-minor generator set `D_u(A) ∪ D_v(B)` of the double determinantal ideal. -/
def doubleDeterminantalGenerators (K : Type*) [CommRing K] (m n r u v : ℕ) :
    Set (MvPolynomial (Fin m × Fin n × Fin r) K) :=
  strictMinorsA K m n r u ∪ strictMinorsB K m n r v

/-- The double determinantal ideal `I_{m,n,u,v}^{(r)}` generated by `D_u(A) ∪ D_v(B)`. -/
noncomputable def doubleDeterminantalIdeal (K : Type*) [CommRing K] (m n r u v : ℕ) :
    Ideal (MvPolynomial (Fin m × Fin n × Fin r) K) :=
  Ideal.span (doubleDeterminantalGenerators K m n r u v)

private lemma span_strictMinors_eq_minorIdeal {ι κ ι' κ' R : Type*} [CommRing R]
    [Finite ι] [Fintype κ] [LinearOrder ι'] [LinearOrder κ'] (eι : ι ≃ ι') (eκ : κ ≃ κ')
    (M : Matrix ι κ R) (u : ℕ) :
    Ideal.span { f | ∃ (rows : Fin u → ι') (cols : Fin u → κ'),
        StrictMono rows ∧ StrictMono cols ∧
        f = (M.submatrix (eι.symm ∘ rows) (eκ.symm ∘ cols)).det } =
      (LinearMap.range M.mulVecLin).minorsIdeal u := by
  refine le_antisymm (Ideal.span_le.mpr ?_) ?_
  · rintro _ ⟨rows, cols, _, _, rfl⟩
    exact Matrix.det_submatrix_mem_minorsIdeal_range M _ _
  · rw [minorIdeal_eq_span_embeddings, Ideal.span_le]; rintro _ ⟨rows, cols, rfl⟩
    let σ := Tuple.sort (eι ∘ rows); let τ := Tuple.sort (eκ ∘ cols)
    have hrows : StrictMono ((eι ∘ rows) ∘ σ) :=
      (Tuple.monotone_sort (eι ∘ rows)).strictMono_of_injective
        ((eι.injective.comp rows.injective).comp σ.injective)
    have hcols : StrictMono ((eκ ∘ cols) ∘ τ) :=
      (Tuple.monotone_sort (eκ ∘ cols)).strictMono_of_injective
        ((eκ.injective.comp cols.injective).comp τ.injective)
    have hsub : M.submatrix (eι.symm ∘ ((eι ∘ rows) ∘ σ)) (eκ.symm ∘ ((eκ ∘ cols) ∘ τ)) =
        (((M.submatrix rows cols).submatrix σ id).submatrix id τ) := by ext i j; simp
    have hsign : ∀ e : ℤˣ, ((e : ℤ) : R) * (e : ℤ) = 1 := fun e ↦ by
      rcases Int.units_eq_one_or e with rfl | rfl <;> simp
    have hdet : (M.submatrix rows cols).det = ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ)) •
        (M.submatrix (eι.symm ∘ ((eι ∘ rows) ∘ σ)) (eκ.symm ∘ ((eκ ∘ cols) ∘ τ))).det := by
      rw [hsub, Matrix.det_permute', Matrix.det_permute]; simp only [zsmul_eq_mul, Int.cast_mul]
      calc (M.submatrix rows cols).det
          = ((↑↑(Equiv.Perm.sign σ) : R) * ↑↑(Equiv.Perm.sign σ)) *
              ((↑↑(Equiv.Perm.sign τ) : R) * ↑↑(Equiv.Perm.sign τ)) *
              (M.submatrix rows cols).det := by rw [hsign, hsign, one_mul, one_mul]
        _ = _ := by ring
    rw [hdet]; exact Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ⟨_, _, hrows, hcols, rfl⟩)

/-- Strict `u × u` minors of `doubleMatrixA` span
`(LinearMap.range (doubleMatrixA K m n r).mulVecLin).minorsIdeal u`. -/
theorem span_strictMinorsA_eq_minorIdeal (K : Type*) [CommRing K] (m n r u : ℕ) :
    Ideal.span (strictMinorsA K m n r u) =
      (LinearMap.range (doubleMatrixA K m n r).mulVecLin).minorsIdeal u :=
  span_strictMinors_eq_minorIdeal (Equiv.refl (Fin m)) toLex (doubleMatrixA K m n r) u

/-- Strict `v × v` minors of `doubleMatrixB` span
`(LinearMap.range (doubleMatrixB K m n r).mulVecLin).minorsIdeal v`. -/
theorem span_strictMinorsB_eq_minorIdeal (K : Type*) [CommRing K] (m n r v : ℕ) :
    Ideal.span (strictMinorsB K m n r v) =
      (LinearMap.range (doubleMatrixB K m n r).mulVecLin).minorsIdeal v :=
  span_strictMinors_eq_minorIdeal toLex (Equiv.refl (Fin n)) (doubleMatrixB K m n r) v

/-- The double determinantal ideal equals
`(LinearMap.range (doubleMatrixA K m n r).mulVecLin).minorsIdeal u ⊔`
`(LinearMap.range (doubleMatrixB K m n r).mulVecLin).minorsIdeal v`. -/
theorem doubleDeterminantalIdeal_eq_sup_minorIdeal (K : Type*) [CommRing K] (m n r u v : ℕ) :
    doubleDeterminantalIdeal K m n r u v =
      (LinearMap.range (doubleMatrixA K m n r).mulVecLin).minorsIdeal u ⊔
        (LinearMap.range (doubleMatrixB K m n r).mulVecLin).minorsIdeal v := by
  change Ideal.span (strictMinorsA K m n r u ∪ strictMinorsB K m n r v) = _
  rw [Ideal.span_union, span_strictMinorsA_eq_minorIdeal, span_strictMinorsB_eq_minorIdeal]

/-- The double determinantal ideal is spanned by all `u`-minors of `A` and `v`-minors of `B`. -/
theorem doubleDeterminantalIdeal_eq_span_matrixMinors (K : Type*) [CommRing K] (m n r u v : ℕ) :
    doubleDeterminantalIdeal K m n r u v =
      Ideal.span (matrixMinors (doubleMatrixA K m n r) u ∪
        matrixMinors (doubleMatrixB K m n r) v) := by
  rw [doubleDeterminantalIdeal_eq_sup_minorIdeal,
    Matrix.minorsIdeal_range_eq_span_det_submatrix,
    Matrix.minorsIdeal_range_eq_span_det_submatrix, Ideal.span_union]; rfl

private noncomputable def inArrowsOrderIso (r : ℕ) :
    Fin (inArrowsCard (doubleQuiver r) (0 : Fin 2)) ≃o Fin r :=
  OrderIso.ofRelIsoLT
    ⟨Equiv.ofBijective (inArrows (doubleQuiver r) (0 : Fin 2))
        ⟨(inArrows_strictMono (doubleQuiver r) (0 : Fin 2)).injective,
          fun k ↦ exists_inArrows_eq (Q := doubleQuiver r) (γ := (0 : Fin 2)) (k := k) rfl⟩,
      (inArrows (doubleQuiver r) (0 : Fin 2)).lt_iff_lt⟩

private noncomputable def outArrowsOrderIso (r : ℕ) :
    Fin (outArrowsCard (doubleQuiver r) (1 : Fin 2)) ≃o Fin r :=
  OrderIso.ofRelIsoLT
    ⟨Equiv.ofBijective (outArrows (doubleQuiver r) (1 : Fin 2))
        ⟨(outArrows_strictMono (doubleQuiver r) (1 : Fin 2)).injective,
          fun k ↦ exists_outArrows_eq (Q := doubleQuiver r) (γ := (1 : Fin 2)) (k := k) rfl⟩,
      (outArrows (doubleQuiver r) (1 : Fin 2)).lt_iff_lt⟩

private noncomputable def sinkColOrderIso (r : ℕ) (m' : Fin (doubleQuiver r).numVertices → ℕ) :
    SinkColIdx (doubleQuiver r) m' ⟨0, Nat.zero_lt_two⟩ ≃o
      Fin r ×ₗ Fin (m' ⟨1, Nat.one_lt_two⟩) :=
  OrderIso.ofRelIsoLT
    ⟨{ toFun := fun c ↦ toLex (inArrowsOrderIso r c.arrowIdx, c.col)
       invFun := fun kj ↦ ⟨(inArrowsOrderIso r).symm (ofLex kj).1, (ofLex kj).2⟩
       left_inv := fun c ↦ SinkColIdx.ext_val (OrderIso.symm_apply_apply _ _) rfl
       right_inv := fun kj ↦ by apply ofLex.injective; simp },
     fun {a b} ↦ by
       rw [Prod.Lex.lt_iff, SinkColIdx.lt_iff]
       simp only [Equiv.coe_fn_mk, ofLex_toLex, (inArrowsOrderIso r).lt_iff_lt,
         (inArrowsOrderIso r).injective.eq_iff, Fin.lt_def]⟩

private noncomputable def sourceRowOrderIso (r : ℕ) (m' : Fin (doubleQuiver r).numVertices → ℕ) :
    SourceRowIdx (doubleQuiver r) m' ⟨1, Nat.one_lt_two⟩ ≃o
      Fin r ×ₗ Fin (m' ⟨0, Nat.zero_lt_two⟩) :=
  OrderIso.ofRelIsoLT
    ⟨{ toFun := fun c ↦ toLex (outArrowsOrderIso r c.arrowIdx, c.row)
       invFun := fun ki ↦ ⟨(outArrowsOrderIso r).symm (ofLex ki).1, (ofLex ki).2⟩
       left_inv := fun c ↦ SourceRowIdx.ext_val (OrderIso.symm_apply_apply _ _) rfl
       right_inv := fun ki ↦ by apply ofLex.injective; simp },
     fun {a b} ↦ by
       rw [Prod.Lex.lt_iff, SourceRowIdx.lt_iff]
       simp only [Equiv.coe_fn_mk, ofLex_toLex, (outArrowsOrderIso r).lt_iff_lt,
         (outArrowsOrderIso r).injective.eq_iff, Fin.lt_def]⟩

private lemma doublePolyEquiv_pseudoMinor_zero (K : Type*) [CommRing K] (m n r u : ℕ)
    (rows : Fin u → RowIdx (doubleQuiver r) (doubleDim m n) ⟨0, Nat.zero_lt_two⟩)
    (cols : Fin u → ColIdx (doubleQuiver r) (doubleDim m n) ⟨0, Nat.zero_lt_two⟩) :
    doublePolyEquiv K m n r
        (pseudoMinor (doubleQuiver r) (doubleDim m n) K ⟨0, Nat.zero_lt_two⟩ rows cols) =
      ((doubleMatrixA K m n r).submatrix
        ((rowIdxSinkIso (doubleQuiver r) (doubleDim m n)
          (γ := ⟨0, Nat.zero_lt_two⟩) rfl) ∘ rows)
        (ofLex ∘ ((colIdxSinkIso (doubleQuiver r) (doubleDim m n) rfl).trans
          (sinkColOrderIso r (doubleDim m n))) ∘ cols)).det := by
  change doublePolyEquiv K m n r ((pseudoSubmatrix (doubleQuiver r) (doubleDim m n) K
    ⟨0, Nat.zero_lt_two⟩ rows cols).det) = _
  rw [AlgEquiv.map_det]; congr 1; refine Matrix.ext fun i j ↦ ?_
  change (doublePolyEquiv K m n r)
      (pseudoSubmatrix (doubleQuiver r) (doubleDim m n) K ⟨0, Nat.zero_lt_two⟩ rows cols i j) =
    (doubleMatrixA K m n r)
      ((rowIdxSinkIso (doubleQuiver r) (doubleDim m n) (γ := ⟨0, Nat.zero_lt_two⟩) rfl) (rows i))
      (ofLex (((colIdxSinkIso (doubleQuiver r) (doubleDim m n) rfl).trans
        (sinkColOrderIso r (doubleDim m n))) (cols j)))
  rw [pseudoSubmatrix_apply, doublePolyEquiv_X, phi_sink (doubleQuiver r) (doubleDim m n) rfl]
  exact congrArg MvPolynomial.X (Prod.ext (Fin.ext rfl) (Prod.ext (Fin.ext rfl) rfl))

private lemma doublePolyEquiv_pseudoMinor_one (K : Type*) [CommRing K] (m n r v : ℕ)
    (rows : Fin v → RowIdx (doubleQuiver r) (doubleDim m n) ⟨1, Nat.one_lt_two⟩)
    (cols : Fin v → ColIdx (doubleQuiver r) (doubleDim m n) ⟨1, Nat.one_lt_two⟩) :
    doublePolyEquiv K m n r
        (pseudoMinor (doubleQuiver r) (doubleDim m n) K ⟨1, Nat.one_lt_two⟩ rows cols) =
      ((doubleMatrixB K m n r).submatrix
        (ofLex ∘ ((rowIdxSourceIso (doubleQuiver r) (doubleDim m n) rfl).trans
          (sourceRowOrderIso r (doubleDim m n))) ∘ rows)
        ((colIdxSourceIso (doubleQuiver r) (doubleDim m n)
          (γ := ⟨1, Nat.one_lt_two⟩) rfl) ∘ cols)).det := by
  change doublePolyEquiv K m n r ((pseudoSubmatrix (doubleQuiver r) (doubleDim m n) K
    ⟨1, Nat.one_lt_two⟩ rows cols).det) = _
  rw [AlgEquiv.map_det]; congr 1; refine Matrix.ext fun i j ↦ ?_
  change (doublePolyEquiv K m n r)
      (pseudoSubmatrix (doubleQuiver r) (doubleDim m n) K ⟨1, Nat.one_lt_two⟩ rows cols i j) =
    (doubleMatrixB K m n r)
      (ofLex (((rowIdxSourceIso (doubleQuiver r) (doubleDim m n) rfl).trans
        (sourceRowOrderIso r (doubleDim m n))) (rows i)))
      ((colIdxSourceIso (doubleQuiver r) (doubleDim m n) (γ := ⟨1, Nat.one_lt_two⟩) rfl) (cols j))
  rw [pseudoSubmatrix_apply, doublePolyEquiv_X, phi_source (doubleQuiver r) (doubleDim m n) rfl]
  exact congrArg MvPolynomial.X (Prod.ext (Fin.ext rfl) (Prod.ext (Fin.ext rfl) rfl))

/-- Image of the sink minor set `D_u(A₀)` under `doublePolyEquiv`. -/
theorem doublePolyEquiv_image_minorSet_zero (K : Type*) [CommRing K] (m n r u : ℕ) :
    doublePolyEquiv K m n r '' minorSet (doubleQuiver r) (doubleDim m n) K (0 : Fin 2) u =
      strictMinorsA K m n r u := by
  let r0 : RowIdx (doubleQuiver r) (doubleDim m n) ⟨0, Nat.zero_lt_two⟩ ≃o Fin m :=
    rowIdxSinkIso (doubleQuiver r) (doubleDim m n) rfl
  let c0 : ColIdx (doubleQuiver r) (doubleDim m n) ⟨0, Nat.zero_lt_two⟩ ≃o Fin r ×ₗ Fin n :=
    (colIdxSinkIso (doubleQuiver r) (doubleDim m n) rfl).trans (sinkColOrderIso r (doubleDim m n))
  ext f; constructor
  · rintro ⟨_, ⟨rows, cols, hrows, hcols, rfl⟩, rfl⟩
    exact ⟨r0 ∘ rows, c0 ∘ cols, r0.strictMono.comp hrows, c0.strictMono.comp hcols,
      doublePolyEquiv_pseudoMinor_zero K m n r u rows cols⟩
  · rintro ⟨rows, cols, hrows, hcols, rfl⟩
    refine ⟨pseudoMinor (doubleQuiver r) (doubleDim m n) K ⟨0, Nat.zero_lt_two⟩
        (r0.symm ∘ rows) (c0.symm ∘ cols),
      ⟨_, _, r0.symm.strictMono.comp hrows, c0.symm.strictMono.comp hcols, rfl⟩, ?_⟩
    rw [doublePolyEquiv_pseudoMinor_zero]; congr 1; refine Matrix.ext fun i j ↦ ?_
    change ((doubleMatrixA K m n r).submatrix (r0 ∘ r0.symm ∘ rows)
      (ofLex ∘ c0 ∘ c0.symm ∘ cols)) i j = _
    simp only [Matrix.submatrix_apply, Function.comp_apply, OrderIso.apply_symm_apply]

/-- Image of the source minor set `D_v(A₁)` under `doublePolyEquiv`. -/
theorem doublePolyEquiv_image_minorSet_one (K : Type*) [CommRing K] (m n r v : ℕ) :
    doublePolyEquiv K m n r '' minorSet (doubleQuiver r) (doubleDim m n) K (1 : Fin 2) v =
      strictMinorsB K m n r v := by
  let r1 : RowIdx (doubleQuiver r) (doubleDim m n) ⟨1, Nat.one_lt_two⟩ ≃o Fin r ×ₗ Fin m :=
    (rowIdxSourceIso (doubleQuiver r) (doubleDim m n) rfl).trans
      (sourceRowOrderIso r (doubleDim m n))
  let c1 : ColIdx (doubleQuiver r) (doubleDim m n) ⟨1, Nat.one_lt_two⟩ ≃o Fin n :=
    colIdxSourceIso (doubleQuiver r) (doubleDim m n) rfl
  ext f; constructor
  · rintro ⟨_, ⟨rows, cols, hrows, hcols, rfl⟩, rfl⟩
    exact ⟨r1 ∘ rows, c1 ∘ cols, r1.strictMono.comp hrows, c1.strictMono.comp hcols,
      doublePolyEquiv_pseudoMinor_one K m n r v rows cols⟩
  · rintro ⟨rows, cols, hrows, hcols, rfl⟩
    refine ⟨pseudoMinor (doubleQuiver r) (doubleDim m n) K ⟨1, Nat.one_lt_two⟩
        (r1.symm ∘ rows) (c1.symm ∘ cols),
      ⟨_, _, r1.symm.strictMono.comp hrows, c1.symm.strictMono.comp hcols, rfl⟩, ?_⟩
    rw [doublePolyEquiv_pseudoMinor_one]; congr 1; refine Matrix.ext fun i j ↦ ?_
    change ((doubleMatrixB K m n r).submatrix (ofLex ∘ r1 ∘ r1.symm ∘ rows)
      (c1 ∘ c1.symm ∘ cols)) i j = _
    simp only [Matrix.submatrix_apply, Function.comp_apply, OrderIso.apply_symm_apply]

/-- `doublePolyEquiv` maps `naturalGenerators` identically onto `doubleDeterminantalGenerators`. -/
theorem doublePolyEquiv_image_naturalGenerators (K : Type*) [CommRing K]
    (m n r u₀ v₀ : ℕ) :
    doublePolyEquiv K m n r ''
        naturalGenerators (doubleQuiver r) (doubleDim m n) K ![u₀, v₀] =
      doubleDeterminantalGenerators K m n r (u₀ + 1) (v₀ + 1) := by
  have hunion : naturalGenerators (doubleQuiver r) (doubleDim m n) K ![u₀, v₀] =
      minorSet (doubleQuiver r) (doubleDim m n) K (0 : Fin 2) (u₀ + 1) ∪
        minorSet (doubleQuiver r) (doubleDim m n) K (1 : Fin 2) (v₀ + 1) := by
    ext f
    change f ∈ ⋃ γ : Fin 2,
      minorSet (doubleQuiver r) (doubleDim m n) K γ (![u₀, v₀] γ + 1) ↔ _
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨γ, hγ⟩; fin_cases γ <;> [exact Or.inl hγ; exact Or.inr hγ]
    · rintro (h | h) <;> [exact ⟨(0 : Fin 2), h⟩; exact ⟨(1 : Fin 2), h⟩]
  rw [hunion, Set.image_union, doublePolyEquiv_image_minorSet_zero,
    doublePolyEquiv_image_minorSet_one]
  rfl

/-- `doublePolyEquiv` maps `bipartiteDeterminantalIdeal` onto `doubleDeterminantalIdeal`. -/
theorem ideal_map_doublePolyEquiv (K : Type*) [CommRing K] (m n r u₀ v₀ : ℕ) :
    (bipartiteDeterminantalIdeal (doubleQuiver r) (doubleDim m n) K ![u₀, v₀]).map
        (doublePolyEquiv K m n r).toRingHom =
      doubleDeterminantalIdeal K m n r (u₀ + 1) (v₀ + 1) := by
  change (Ideal.span (naturalGenerators (doubleQuiver r) (doubleDim m n) K ![u₀, v₀])).map
    (doublePolyEquiv K m n r).toRingHom = _
  rw [Ideal.map_span]
  exact congrArg Ideal.span (doublePolyEquiv_image_naturalGenerators K m n r u₀ v₀)

/-- Transfer any Gröbner basis statement for `bipartiteDeterminantalIdeal` on `doubleQuiver r` to
`doubleDeterminantalIdeal K m n r (u₀ + 1) (v₀ + 1)` under the transported monomial order. -/
theorem isGroebnerBasis_doubleDeterminantal_of_bipartite (K : Type*) [CommRing K]
    (m n r u₀ v₀ : ℕ) (ord : LinearOrder (LatticePoint (doubleQuiver r) (doubleDim m n)))
    (hgb : (lexOrder ord).IsGroebnerBasis
      (naturalGenerators (doubleQuiver r) (doubleDim m n) K ![u₀, v₀])
      (bipartiteDeterminantalIdeal (doubleQuiver r) (doubleDim m n) K ![u₀, v₀])) :
    (equivMonomialOrder (doubleLatticeEquiv m n r) (lexOrder ord)).IsGroebnerBasis
      (doubleDeterminantalGenerators K m n r (u₀ + 1) (v₀ + 1))
      (doubleDeterminantalIdeal K m n r (u₀ + 1) (v₀ + 1)) := by
  have him := doublePolyEquiv_image_naturalGenerators K m n r u₀ v₀
  have hid := ideal_map_doublePolyEquiv K m n r u₀ v₀
  rw [← him, ← hid]
  exact isGroebnerBasis_renameEquiv (doubleLatticeEquiv m n r)
    (fun a b ↦ (equivMonomialOrder_mapDomain_le_iff _ _ a b).symm) hgb

/-! ### Bridge to 3-tensor flattenings -/

/-- The generic `3`-tensor of variables in `MvPolynomial (Fin m × Fin n × Fin r) K`. -/
noncomputable def genericTensor3 (m n r : ℕ) (K : Type*) [CommSemiring K] :
    Fin m → Fin n → Fin r → MvPolynomial (Fin m × Fin n × Fin r) K :=
  fun i j k ↦ MvPolynomial.X (i, j, k)

@[simp] theorem genericTensor3_apply (m n r : ℕ) (K : Type*) [CommSemiring K]
    (i : Fin m) (j : Fin n) (k : Fin r) :
    genericTensor3 m n r K i j k = MvPolynomial.X (i, j, k) := rfl

/-- The first flattening `F₁(X)` of the generic `3`-tensor equals `doubleMatrixA`. -/
theorem flattening1_genericTensor3 (K : Type*) [CommSemiring K] (m n r : ℕ) :
    flattening1 (genericTensor3 m n r K) = doubleMatrixA K m n r := by ext i kj; simp

/-- The second flattening `F₂(X)` of the generic `3`-tensor equals `(doubleMatrixB)ᵀ`. -/
theorem flattening2_genericTensor3 (K : Type*) [CommSemiring K] (m n r : ℕ) :
    flattening2 (genericTensor3 m n r K) = (doubleMatrixB K m n r).transpose := by ext j ki; simp

/-- Taking the transpose of a matrix leaves its `v`-minor ideal unchanged. -/
theorem minorIdeal_transpose {ι κ R : Type*} [CommRing R] [Fintype ι] [Fintype κ]
    (M : Matrix ι κ R) (v : ℕ) :
    (LinearMap.range M.transpose.mulVecLin).minorsIdeal v =
      (LinearMap.range M.mulVecLin).minorsIdeal v := by
  rw [Matrix.minorsIdeal_range_eq_span_det_submatrix,
    Matrix.minorsIdeal_range_eq_span_det_submatrix]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_) <;>
  · rintro _ ⟨⟨r, c⟩, rfl⟩; dsimp only; rw [← Matrix.det_transpose]
    exact Ideal.subset_span ⟨(c, r), rfl⟩

/-- The `v`-minor ideal of `flattening2 (genericTensor3 m n r K)` equals that of
`doubleMatrixB K m n r`. -/
theorem minorIdeal_flattening2_genericTensor3 (K : Type*) [CommRing K] (m n r v : ℕ) :
    (LinearMap.range (flattening2 (genericTensor3 m n r K)).mulVecLin).minorsIdeal v =
      (LinearMap.range (doubleMatrixB K m n r).mulVecLin).minorsIdeal v := by
  rw [flattening2_genericTensor3, minorIdeal_transpose]

/-- Equivalence between `((i : Fin 3) → Fin (![m, n, r] i))` and `Fin m × Fin n × Fin r`. -/
def tensor3IdxEquiv (m n r : ℕ) :
    ((i : Fin 3) → Fin (![m, n, r] i)) ≃ Fin m × Fin n × Fin r where
  toFun idx := (idx 0, idx 1, idx 2)
  invFun ijk i := match i with | ⟨0, _⟩ => ijk.1 | ⟨1, _⟩ => ijk.2.1 | ⟨2, _⟩ => ijk.2.2
  left_inv idx := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

/-- Polynomial algebra equivalence between the order-`3` `genericTensor` ring and
`MvPolynomial (Fin m × Fin n × Fin r) K`. -/
noncomputable def tensor3PolyEquiv (K : Type*) [CommSemiring K] (m n r : ℕ) :
    MvPolynomial ((i : Fin 3) → Fin (![m, n, r] i)) K ≃ₐ[K]
      MvPolynomial (Fin m × Fin n × Fin r) K :=
  MvPolynomial.renameEquiv K (tensor3IdxEquiv m n r)

/-- View `genericTensor ![m, n, r] K` as a `3`-dimensional array `Fin m → Fin n → Fin r → ...`. -/
noncomputable def genericTensor3OfOrder3 (m n r : ℕ) (K : Type*) [CommSemiring K] :
    Fin m → Fin n → Fin r → MvPolynomial ((i : Fin 3) → Fin (![m, n, r] i)) K :=
  fun i j k ↦ genericTensor ![m, n, r] K ((tensor3IdxEquiv m n r).symm (i, j, k))

private lemma tensor3ToTensor_genericTensor3OfOrder3 (m n r : ℕ) (K : Type*) [CommSemiring K] :
    tensor3ToTensor (genericTensor3OfOrder3 m n r K) = genericTensor ![m, n, r] K := by
  funext idx
  change genericTensor ![m, n, r] K ((tensor3IdxEquiv m n r).symm (tensor3IdxEquiv m n r idx)) = _
  rw [Equiv.symm_apply_apply]

theorem isFlatteningMatrix_flattening1_genericTensor (m n r : ℕ) (K : Type*) [CommSemiring K] :
    IsFlatteningMatrix (genericTensor ![m, n, r] K) 0
      (flattening1 (genericTensor3OfOrder3 m n r K)) := by
  rw [← tensor3ToTensor_genericTensor3OfOrder3]; exact isFlatteningMatrix_flattening1 _

theorem isFlatteningMatrix_flattening2_genericTensor (m n r : ℕ) (K : Type*) [CommSemiring K] :
    IsFlatteningMatrix (genericTensor ![m, n, r] K) 1
      (flattening2 (genericTensor3OfOrder3 m n r K)) := by
  rw [← tensor3ToTensor_genericTensor3OfOrder3]; exact isFlatteningMatrix_flattening2 _

theorem isFlatteningMatrix_flattening3_genericTensor (m n r : ℕ) (K : Type*) [CommSemiring K] :
    IsFlatteningMatrix (genericTensor ![m, n, r] K) 2
      (flattening3 (genericTensor3OfOrder3 m n r K)) := by
  rw [← tensor3ToTensor_genericTensor3OfOrder3]; exact isFlatteningMatrix_flattening3 _

theorem map_flattening1_genericTensor (K : Type*) [CommSemiring K] (m n r : ℕ) :
    (flattening1 (genericTensor3OfOrder3 m n r K)).map (tensor3PolyEquiv K m n r) =
      doubleMatrixA K m n r := by
  refine Matrix.ext fun i kj ↦ ?_
  change (tensor3PolyEquiv K m n r)
    (MvPolynomial.X ((tensor3IdxEquiv m n r).symm (i, kj.2, kj.1))) = _
  simp [tensor3PolyEquiv, doubleMatrixA_apply]

theorem map_flattening2_genericTensor (K : Type*) [CommSemiring K] (m n r : ℕ) :
    (flattening2 (genericTensor3OfOrder3 m n r K)).map (tensor3PolyEquiv K m n r) =
      (doubleMatrixB K m n r).transpose := by
  refine Matrix.ext fun j ki ↦ ?_
  change (tensor3PolyEquiv K m n r)
    (MvPolynomial.X ((tensor3IdxEquiv m n r).symm (ki.2, j, ki.1))) = _
  simp [tensor3PolyEquiv, doubleMatrixB_apply]

private lemma map_minorIdeal {σ τ R : Type*} [CommRing R] (e : σ ≃ τ)
    {p q : Type*} [Finite p] [Fintype q] (M : Matrix p q (MvPolynomial σ R)) (u : ℕ) :
    ((LinearMap.range M.mulVecLin).minorsIdeal u).map (MvPolynomial.renameEquiv R e).toRingHom =
      (LinearMap.range (M.map (MvPolynomial.renameEquiv R e)).mulVecLin).minorsIdeal u := by
  rw [Matrix.minorsIdeal_range_eq_span_det_submatrix,
    Matrix.minorsIdeal_range_eq_span_det_submatrix, Ideal.map_span]
  refine congrArg Ideal.span ?_; ext f; constructor
  · rintro ⟨_, ⟨⟨r, c⟩, rfl⟩, rfl⟩; refine ⟨(r, c), ?_⟩; dsimp only; rw [RingHom.map_det]; rfl
  · rintro ⟨⟨r, c⟩, rfl⟩
    refine ⟨(M.submatrix r c).det, ⟨(r, c), rfl⟩, ?_⟩; dsimp only; rw [RingHom.map_det]; rfl

/-- Any `0`-th and `1`-st flattening matrices of `genericTensor ![m, n, r] K` generate an ideal
that maps under `tensor3PolyEquiv K m n r` onto `doubleDeterminantalIdeal K m n r u v`. -/
theorem ideal_map_tensor3PolyEquiv {K : Type*} [CommRing K] {m n r u v : ℕ}
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {M₁ : Matrix (Fin m) ι₁ (MvPolynomial ((i : Fin 3) → Fin (![m, n, r] i)) K)}
    {M₂ : Matrix (Fin n) ι₂ (MvPolynomial ((i : Fin 3) → Fin (![m, n, r] i)) K)}
    (h₁ : IsFlatteningMatrix (genericTensor ![m, n, r] K) 0 M₁)
    (h₂ : IsFlatteningMatrix (genericTensor ![m, n, r] K) 1 M₂) :
    ((LinearMap.range M₁.mulVecLin).minorsIdeal u ⊔
        (LinearMap.range M₂.mulVecLin).minorsIdeal v).map
        (tensor3PolyEquiv K m n r).toRingHom =
      doubleDeterminantalIdeal K m n r u v := by
  have hm₁ : (LinearMap.range M₁.mulVecLin).minorsIdeal u =
      (LinearMap.range
        (flattening1 (genericTensor3OfOrder3 m n r K)).mulVecLin).minorsIdeal u :=
    h₁.minorIdeal_genericTensor_eq (isFlatteningMatrix_flattening1_genericTensor m n r K) u
  have hm₂ : (LinearMap.range M₂.mulVecLin).minorsIdeal v =
      (LinearMap.range
        (flattening2 (genericTensor3OfOrder3 m n r K)).mulVecLin).minorsIdeal v :=
    h₂.minorIdeal_genericTensor_eq (isFlatteningMatrix_flattening2_genericTensor m n r K) v
  rw [hm₁, hm₂, Ideal.map_sup, tensor3PolyEquiv, map_minorIdeal, map_minorIdeal]
  change (LinearMap.range ((flattening1 (genericTensor3OfOrder3 m n r K)).map
      (tensor3PolyEquiv K m n r)).mulVecLin).minorsIdeal u ⊔
    (LinearMap.range ((flattening2 (genericTensor3OfOrder3 m n r K)).map
      (tensor3PolyEquiv K m n r)).mulVecLin).minorsIdeal v = _
  rw [map_flattening1_genericTensor, map_flattening2_genericTensor, minorIdeal_transpose,
    doubleDeterminantalIdeal_eq_sup_minorIdeal]

end DoubleDeterminantal

/-! ### Worked example: `m = n = r = u = v = 2` -/

section WorkedExample2222

/-- The ten explicit `2 × 2` minors generating `I_{2,2,2,2}^{(2)}`. -/
noncomputable def double2222Generators (K : Type*) [CommRing K] :
    Set (MvPolynomial (Fin 2 × Fin 2 × Fin 2) K) :=
  let x (i j k : Fin 2) : MvPolynomial (Fin 2 × Fin 2 × Fin 2) K := MvPolynomial.X (i, j, k)
  let a := x 0 0 0; let b := x 0 1 0; let c := x 1 0 0; let d := x 1 1 0
  let a' := x 0 0 1; let b' := x 0 1 1; let c' := x 1 0 1; let d' := x 1 1 1
  { a * d - b * c, a' * d' - b' * c',
    a * c' - a' * c, a * d' - b' * c, b * c' - a' * d, b * d' - b' * d,
    a * b' - b * a', a * d' - b * c', c * b' - d * a', c * d' - d * c' }

private lemma strictMono_fin2_fin2 {f : Fin 2 → Fin 2} (hf : StrictMono f) :
    f 0 = 0 ∧ f 1 = 1 := by
  have hlt : f 0 < f 1 := hf (by decide); omega

private lemma lex_pair_lt_cases :
    ∀ x y : Fin 2 ×ₗ Fin 2, x < y →
      (x = toLex (0, 0) ∧ y = toLex (0, 1)) ∨ (x = toLex (0, 0) ∧ y = toLex (1, 0)) ∨
      (x = toLex (0, 0) ∧ y = toLex (1, 1)) ∨ (x = toLex (0, 1) ∧ y = toLex (1, 0)) ∨
      (x = toLex (0, 1) ∧ y = toLex (1, 1)) ∨ (x = toLex (1, 0) ∧ y = toLex (1, 1)) := by
  decide

private lemma strictMinorsA_2222 (K : Type*) [CommRing K] :
    strictMinorsA K 2 2 2 2 =
      let x (i j k : Fin 2) : MvPolynomial (Fin 2 × Fin 2 × Fin 2) K := MvPolynomial.X (i, j, k)
      let a := x 0 0 0; let b := x 0 1 0; let c := x 1 0 0; let d := x 1 1 0
      let a' := x 0 0 1; let b' := x 0 1 1; let c' := x 1 0 1; let d' := x 1 1 1
      { a * d - b * c, a * c' - a' * c, a * d' - b' * c,
        b * c' - a' * d, b * d' - b' * d, a' * d' - b' * c' } := by
  ext f; simp only [strictMinorsA, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rows, cols, hrows, hcols, rfl⟩
    obtain ⟨hr0, hr1⟩ := strictMono_fin2_fin2 hrows
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, Function.comp_apply, hr0, hr1, doubleMatrixA_apply]
    rcases lex_pair_lt_cases (cols 0) (cols 1) (hcols (by decide)) with
      ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩ <;>
      simp only [hc0, hc1, ofLex_toLex] <;> ring_nf <;> tauto
  · have mkA (p q : Fin 2 × Fin 2) (h : StrictMono ![toLex p, toLex q]) :
        ∃ (rows : Fin 2 → Fin 2) (cols : Fin 2 → Fin 2 ×ₗ Fin 2), StrictMono rows ∧
          StrictMono cols ∧
          (MvPolynomial.X (0, p.2, p.1) : MvPolynomial (Fin 2 × Fin 2 × Fin 2) K) *
              MvPolynomial.X (1, q.2, q.1) -
            MvPolynomial.X (0, q.2, q.1) * MvPolynomial.X (1, p.2, p.1) =
            ((doubleMatrixA K 2 2 2).submatrix rows (ofLex ∘ cols)).det :=
      ⟨id, ![toLex p, toLex q], strictMono_id, h, by rw [Matrix.det_fin_two]; simp⟩
    rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact mkA (0, 0) (0, 1) (by decide)
    · exact mkA (0, 0) (1, 0) (by decide)
    · exact mkA (0, 0) (1, 1) (by decide)
    · exact mkA (0, 1) (1, 0) (by decide)
    · exact mkA (0, 1) (1, 1) (by decide)
    · exact mkA (1, 0) (1, 1) (by decide)

private lemma strictMinorsB_2222 (K : Type*) [CommRing K] :
    strictMinorsB K 2 2 2 2 =
      let x (i j k : Fin 2) : MvPolynomial (Fin 2 × Fin 2 × Fin 2) K := MvPolynomial.X (i, j, k)
      let a := x 0 0 0; let b := x 0 1 0; let c := x 1 0 0; let d := x 1 1 0
      let a' := x 0 0 1; let b' := x 0 1 1; let c' := x 1 0 1; let d' := x 1 1 1
      { a * d - b * c, a * b' - b * a', a * d' - b * c',
        c * b' - d * a', c * d' - d * c', a' * d' - b' * c' } := by
  ext f; simp only [strictMinorsB, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rows, cols, hrows, hcols, rfl⟩
    obtain ⟨hc0, hc1⟩ := strictMono_fin2_fin2 hcols
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, Function.comp_apply, hc0, hc1, doubleMatrixB_apply]
    rcases lex_pair_lt_cases (rows 0) (rows 1) (hrows (by decide)) with
      ⟨hr0, hr1⟩ | ⟨hr0, hr1⟩ | ⟨hr0, hr1⟩ | ⟨hr0, hr1⟩ | ⟨hr0, hr1⟩ | ⟨hr0, hr1⟩ <;>
      simp only [hr0, hr1, ofLex_toLex] <;> ring_nf <;> tauto
  · have mkB (p q : Fin 2 × Fin 2) (h : StrictMono ![toLex p, toLex q]) :
        ∃ (rows : Fin 2 → Fin 2 ×ₗ Fin 2) (cols : Fin 2 → Fin 2), StrictMono rows ∧
          StrictMono cols ∧
          (MvPolynomial.X (p.2, 0, p.1) : MvPolynomial (Fin 2 × Fin 2 × Fin 2) K) *
              MvPolynomial.X (q.2, 1, q.1) -
            MvPolynomial.X (p.2, 1, p.1) * MvPolynomial.X (q.2, 0, q.1) =
            ((doubleMatrixB K 2 2 2).submatrix (ofLex ∘ rows) cols).det :=
      ⟨![toLex p, toLex q], id, h, strictMono_id, by rw [Matrix.det_fin_two]; simp⟩
    rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact mkB (0, 0) (0, 1) (by decide)
    · exact mkB (0, 0) (1, 0) (by decide)
    · exact mkB (0, 0) (1, 1) (by decide)
    · exact mkB (0, 1) (1, 0) (by decide)
    · exact mkB (0, 1) (1, 1) (by decide)
    · exact mkB (1, 0) (1, 1) (by decide)

/-- For `m = n = r = u = v = 2`, `doubleDeterminantalGenerators K 2 2 2 2 2` equals the ten
explicit `2 × 2` minors `double2222Generators K`. -/
theorem doubleDeterminantalGenerators_2222 (K : Type*) [CommRing K] :
    doubleDeterminantalGenerators K 2 2 2 2 2 = double2222Generators K := by
  change strictMinorsA K 2 2 2 2 ∪ strictMinorsB K 2 2 2 2 = double2222Generators K
  rw [strictMinorsA_2222, strictMinorsB_2222]
  ext f; simp only [double2222Generators, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- For `m = n = r = u = v = 2`, the double determinantal ideal `I_{2,2,2,2}^{(2)}` equals the
ideal generated by the ten explicit `2 × 2` minors `double2222Generators K`. -/
theorem doubleDeterminantalIdeal_2222 (K : Type*) [CommRing K] :
    doubleDeterminantalIdeal K 2 2 2 2 2 = Ideal.span (double2222Generators K) := by
  change Ideal.span (doubleDeterminantalGenerators K 2 2 2 2 2) = _
  rw [doubleDeterminantalGenerators_2222]

end WorkedExample2222

/-! ### Order-`n` tensor flattening pair setup -/

section OrderNFlattenings

/-- Multi-indices on all tensor axes other than `j` and `k`. -/
abbrev PairRestIdx {n : ℕ} (a : Fin n → ℕ) (j k : Fin n) : Type :=
  (t : {t : Fin n // t ≠ j ∧ t ≠ k}) → Fin (a t.1)

/-- Number of multi-indices on all tensor axes other than `j` and `k`. -/
abbrev pairRestCard {n : ℕ} (a : Fin n → ℕ) (j k : Fin n) : ℕ :=
  Fintype.card (PairRestIdx a j k)

/-- `pairRestCard a j k` equals the product `∏ t ≠ j, k, a t`. -/
theorem pairRestCard_eq_prod {n : ℕ} (a : Fin n → ℕ) (j k : Fin n) :
    pairRestCard a j k = ∏ t ∈ Finset.univ.filter (fun t : Fin n ↦ t ≠ j ∧ t ≠ k), a t := by
  rw [pairRestCard, Fintype.card_pi]; simp only [Fintype.card_fin]
  rw [← Finset.prod_subtype (Finset.univ.filter (fun t : Fin n ↦ t ≠ j ∧ t ≠ k)) (by simp)]

/-- Split an order-`n` multi-index into `(j-coord, k-coord, remaining coords)` for `j ≠ k`. -/
def tensorIdxToTripleEquiv {n : ℕ} (a : Fin n → ℕ) {j k : Fin n} (hjk : j ≠ k) :
    ((t : Fin n) → Fin (a t)) ≃ Fin (a j) × Fin (a k) × PairRestIdx a j k where
  toFun idx := (idx j, idx k, fun t ↦ idx t.1)
  invFun p t :=
    if htj : t = j then htj ▸ p.1 else if htk : t = k then htk ▸ p.2.1 else p.2.2 ⟨t, htj, htk⟩
  left_inv idx := by
    ext t; by_cases htj : t = j
    · subst htj; simp
    · by_cases htk : t = k
      · subst htk; simp [htj]
      · simp [htj, htk]
  right_inv p := by
    rcases p with ⟨pj, pk, prest⟩
    refine Prod.ext (by simp) (Prod.ext (by simp [hjk.symm]) ?_)
    ext ⟨t, htj, htk⟩; simp [htj, htk]

/-- Equivalence identifying order-`n` tensor indices with `Fin (a j) × Fin (a k) × Fin r`. -/
noncomputable def tensorIdxEquiv {n : ℕ} (a : Fin n → ℕ) {j k : Fin n} (hjk : j ≠ k) :
    ((t : Fin n) → Fin (a t)) ≃ Fin (a j) × Fin (a k) × Fin (pairRestCard a j k) :=
  (tensorIdxToTripleEquiv a hjk).trans
    ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (Fintype.equivFin (PairRestIdx a j k))))

/-- Equivalence identifying order-`n` tensor indices with `LatticePoint` of `doubleQuiver`. -/
noncomputable def tensorLatticeEquiv {n : ℕ} (a : Fin n → ℕ) {j k : Fin n} (hjk : j ≠ k) :
    ((t : Fin n) → Fin (a t)) ≃
      LatticePoint (doubleQuiver (pairRestCard a j k)) (doubleDim (a j) (a k)) :=
  (tensorIdxEquiv a hjk).trans (doubleLatticeEquiv (a j) (a k) (pairRestCard a j k)).symm

/-- Algebra equivalence between the bipartite ring on `doubleQuiver` and the order-`n` ring. -/
noncomputable def tensorPairPolyEquiv {n : ℕ} (a : Fin n → ℕ) {j k : Fin n} (hjk : j ≠ k)
    (K : Type*) [CommSemiring K] :
    MvPolynomial (LatticePoint (doubleQuiver (pairRestCard a j k)) (doubleDim (a j) (a k))) K ≃ₐ[K]
      MvPolynomial ((t : Fin n) → Fin (a t)) K :=
  MvPolynomial.renameEquiv K (tensorLatticeEquiv a hjk).symm

/-- Explicit `j`-th flattening matrix `X_j = [Y_1 | ⋯ | Y_r]` of `genericTensor a K`. -/
noncomputable def flatteningPairMat1 {n : ℕ} (a : Fin n → ℕ) {j k : Fin n} (hjk : j ≠ k)
    (K : Type*) [CommSemiring K] :
    Matrix (Fin (a j)) (Fin (pairRestCard a j k) × Fin (a k))
      (MvPolynomial ((t : Fin n) → Fin (a t)) K) :=
  Matrix.of fun p iq ↦ genericTensor a K ((tensorIdxEquiv a hjk).symm (p, iq.2, iq.1))

/-- Explicit `k`-th flattening matrix `X_k = [Y_1ᵀ | ⋯ | Y_rᵀ]` of `genericTensor a K`. -/
noncomputable def flatteningPairMat2 {n : ℕ} (a : Fin n → ℕ) {j k : Fin n} (hjk : j ≠ k)
    (K : Type*) [CommSemiring K] :
    Matrix (Fin (a k)) (Fin (pairRestCard a j k) × Fin (a j))
      (MvPolynomial ((t : Fin n) → Fin (a t)) K) :=
  Matrix.of fun q ip ↦ genericTensor a K ((tensorIdxEquiv a hjk).symm (ip.2, q, ip.1))

@[simp] theorem flatteningPairMat1_apply {n : ℕ} (a : Fin n → ℕ) {j k : Fin n} (hjk : j ≠ k)
    (K : Type*) [CommSemiring K] (p : Fin (a j)) (iq : Fin (pairRestCard a j k) × Fin (a k)) :
    flatteningPairMat1 a hjk K p iq =
      MvPolynomial.X ((tensorIdxEquiv a hjk).symm (p, iq.2, iq.1)) := rfl

@[simp] theorem flatteningPairMat2_apply {n : ℕ} (a : Fin n → ℕ) {j k : Fin n} (hjk : j ≠ k)
    (K : Type*) [CommSemiring K] (q : Fin (a k)) (ip : Fin (pairRestCard a j k) × Fin (a j)) :
    flatteningPairMat2 a hjk K q ip =
      MvPolynomial.X ((tensorIdxEquiv a hjk).symm (ip.2, q, ip.1)) := rfl

/-- `flatteningPairMat1 a hjk K` belongs to the `j`-th flattening class of `genericTensor a K`. -/
theorem isFlatteningMatrix_flatteningPairMat1 {n : ℕ} (a : Fin n → ℕ) {j k : Fin n}
    (hjk : j ≠ k) (K : Type*) [CommSemiring K] :
    IsFlatteningMatrix (genericTensor a K) j (flatteningPairMat1 a hjk K) := by
  let e : (Fin (pairRestCard a j k) × Fin (a k)) ≃ OtherIdx a j :=
    { toFun := fun iq t ↦
        if htk : t.1 = k then iq.2.cast (congrArg a htk.symm)
        else (Fintype.equivFin (PairRestIdx a j k)).symm iq.1 ⟨t.1, t.2, htk⟩
      invFun := fun w ↦
        (Fintype.equivFin (PairRestIdx a j k) (fun t ↦ w ⟨t.1, t.2.1⟩), w ⟨k, hjk.symm⟩)
      left_inv := fun ⟨i, q⟩ ↦ by
        refine Prod.ext ?_ (by simp); dsimp only
        have hfun : (fun t : {t : Fin n // t ≠ j ∧ t ≠ k} ↦
            if htk : t.1 = k then q.cast (congrArg a htk.symm)
            else (Fintype.equivFin (PairRestIdx a j k)).symm i ⟨t.1, t.2.1, htk⟩) =
            (Fintype.equivFin (PairRestIdx a j k)).symm i := by
          ext ⟨t, htj, htk⟩; simp [htk]
        rw [hfun, Equiv.apply_symm_apply]
      right_inv := fun w ↦ by
        ext ⟨t, htj⟩; by_cases htk : t = k
        · subst htk; simp
        · simp [htk] }
  refine ⟨e, fun p ⟨i, q⟩ ↦ ?_⟩
  simp only [flatteningPairMat1_apply, canonicalFlattening_apply]
  change MvPolynomial.X ((tensorIdxEquiv a hjk).symm (p, q, i)) =
    MvPolynomial.X (insertCoord j p (e (i, q)))
  congr 1; ext t; by_cases htj : t = j
  · subst htj; simp [tensorIdxEquiv, tensorIdxToTripleEquiv]
  · rw [insertCoord_ne htj]; by_cases htk : t = k
    · subst htk; simp [e, tensorIdxEquiv, tensorIdxToTripleEquiv, htj]
    · simp [e, tensorIdxEquiv, tensorIdxToTripleEquiv, htj, htk]

/-- `flatteningPairMat2 a hjk K` belongs to the `k`-th flattening class of `genericTensor a K`. -/
theorem isFlatteningMatrix_flatteningPairMat2 {n : ℕ} (a : Fin n → ℕ) {j k : Fin n}
    (hjk : j ≠ k) (K : Type*) [CommSemiring K] :
    IsFlatteningMatrix (genericTensor a K) k (flatteningPairMat2 a hjk K) := by
  let e : (Fin (pairRestCard a j k) × Fin (a j)) ≃ OtherIdx a k :=
    { toFun := fun ip t ↦
        if htj : t.1 = j then ip.2.cast (congrArg a htj.symm)
        else (Fintype.equivFin (PairRestIdx a j k)).symm ip.1 ⟨t.1, htj, t.2⟩
      invFun := fun w ↦
        (Fintype.equivFin (PairRestIdx a j k) (fun t ↦ w ⟨t.1, t.2.2⟩), w ⟨j, hjk⟩)
      left_inv := fun ⟨i, p⟩ ↦ by
        refine Prod.ext ?_ (by simp); dsimp only
        have hfun : (fun t : {t : Fin n // t ≠ j ∧ t ≠ k} ↦
            if htj : t.1 = j then p.cast (congrArg a htj.symm)
            else (Fintype.equivFin (PairRestIdx a j k)).symm i ⟨t.1, htj, t.2.2⟩) =
            (Fintype.equivFin (PairRestIdx a j k)).symm i := by
          ext ⟨t, htj, htk⟩; simp [htj]
        rw [hfun, Equiv.apply_symm_apply]
      right_inv := fun w ↦ by
        ext ⟨t, htk⟩; by_cases htj : t = j
        · subst htj; simp
        · simp [htj] }
  refine ⟨e, fun q ⟨i, p⟩ ↦ ?_⟩
  simp only [flatteningPairMat2_apply, canonicalFlattening_apply]
  change MvPolynomial.X ((tensorIdxEquiv a hjk).symm (p, q, i)) =
    MvPolynomial.X (insertCoord k q (e (i, p)))
  congr 1; ext t; by_cases htk : t = k
  · subst htk; have hkj : t ≠ j := hjk.symm; simp [tensorIdxEquiv, tensorIdxToTripleEquiv, hkj]
  · rw [insertCoord_ne htk]; by_cases htj : t = j
    · subst htj; simp [e, tensorIdxEquiv, tensorIdxToTripleEquiv]
    · simp [e, tensorIdxEquiv, tensorIdxToTripleEquiv, htj, htk]

/-- The explicit lexicographic monomial order on `MvPolynomial ((t : Fin n) → Fin (a t)) K`
comparing `(page, j-coord, k-coord)` lexicographically. -/
noncomputable def flatteningPairOrder {n : ℕ} (a : Fin n → ℕ) {j k : Fin n} (hjk : j ≠ k) :
    MonomialOrder ((t : Fin n) → Fin (a t)) :=
  equivMonomialOrder (tensorLatticeEquiv a hjk).symm
    (lexOrder (canonicalOrder (doubleQuiver (pairRestCard a j k)) (doubleDim (a j) (a k))))

/-- Explicit single-variable comparison for `flatteningPairOrder a hjk`. -/
theorem flatteningPairOrder_single_lt_single {n : ℕ} (a : Fin n → ℕ) {j k : Fin n}
    (hjk : j ≠ k) (idx₁ idx₂ : (t : Fin n) → Fin (a t)) :
    Finsupp.single idx₂ 1 ≺[flatteningPairOrder a hjk] Finsupp.single idx₁ 1 ↔
      let t₁ := tensorIdxEquiv a hjk idx₁
      let t₂ := tensorIdxEquiv a hjk idx₂
      t₁.2.2 < t₂.2.2 ∨
        (t₁.2.2 = t₂.2.2 ∧ (t₁.1 < t₂.1 ∨ (t₁.1 = t₂.1 ∧ t₁.2.1 < t₂.2.1))) := by
  have h1 : Finsupp.single idx₁ 1 = (Finsupp.single (tensorLatticeEquiv a hjk idx₁) 1).mapDomain
      (tensorLatticeEquiv a hjk).symm := by rw [Finsupp.mapDomain_single, Equiv.symm_apply_apply]
  have h2 : Finsupp.single idx₂ 1 = (Finsupp.single (tensorLatticeEquiv a hjk idx₂) 1).mapDomain
      (tensorLatticeEquiv a hjk).symm := by rw [Finsupp.mapDomain_single, Equiv.symm_apply_apply]
  have hlt := @lexOrder_single_lt_single
    (doubleQuiver (pairRestCard a j k)) (doubleDim (a j) (a k))
    (canonicalOrder (doubleQuiver (pairRestCard a j k)) (doubleDim (a j) (a k)))
    (tensorLatticeEquiv a hjk idx₂) (tensorLatticeEquiv a hjk idx₁)
  have hcan := @canonicalOrder_lt_iff
    (doubleQuiver (pairRestCard a j k)) (doubleDim (a j) (a k))
    (tensorLatticeEquiv a hjk idx₁) (tensorLatticeEquiv a hjk idx₂)
  rw [h2, h1, flatteningPairOrder, equivMonomialOrder_mapDomain_lt_iff, hlt, hcan]
  simp only [tensorLatticeEquiv, Equiv.trans_apply, doubleLatticeEquiv_symm_apply,
    Fin.ext_iff, Fin.lt_def]

/-- Strict minor generators of `(flatteningPairMat1, flatteningPairMat2)`. -/
def flatteningPairGenerators {n : ℕ} (a : Fin n → ℕ) {j k : Fin n} (hjk : j ≠ k)
    (K : Type*) [CommRing K] (u v : ℕ) : Set (MvPolynomial ((t : Fin n) → Fin (a t)) K) :=
  { f | ∃ (rows : Fin u → Fin (a j)) (cols : Fin u → Fin (pairRestCard a j k) ×ₗ Fin (a k)),
      StrictMono rows ∧ StrictMono cols ∧
      f = ((flatteningPairMat1 a hjk K).submatrix rows (ofLex ∘ cols)).det } ∪
  { f | ∃ (rows : Fin v → Fin (pairRestCard a j k) ×ₗ Fin (a j)) (cols : Fin v → Fin (a k)),
      StrictMono rows ∧ StrictMono cols ∧
      f = ((flatteningPairMat2 a hjk K).submatrix cols (ofLex ∘ rows)).det }

private lemma tensorPairPolyEquiv_eq_comp (n : ℕ) (a : Fin n → ℕ) {j k : Fin n} (hjk : j ≠ k)
    (K : Type*) [CommSemiring K] :
    (tensorPairPolyEquiv a hjk K).toAlgHom.comp
        ((doublePolyEquiv K (a j) (a k) (pairRestCard a j k)).symm.toAlgHom) =
      (MvPolynomial.renameEquiv K (tensorIdxEquiv a hjk).symm).toAlgHom :=
  MvPolynomial.algHom_ext fun ⟨p, q, i⟩ ↦ by
    simp [tensorPairPolyEquiv, doublePolyEquiv, tensorLatticeEquiv]

private lemma map_doubleMatrixA_eq_flatteningPairMat1 {n : ℕ} (a : Fin n → ℕ) {j k : Fin n}
    (hjk : j ≠ k) (K : Type*) [CommSemiring K] :
    (doubleMatrixA K (a j) (a k) (pairRestCard a j k)).map
        (MvPolynomial.renameEquiv K (tensorIdxEquiv a hjk).symm) =
      flatteningPairMat1 a hjk K := by
  refine Matrix.ext fun p iq ↦ ?_
  rw [Matrix.map_apply, doubleMatrixA_apply, flatteningPairMat1_apply,
    MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]

private lemma map_doubleMatrixB_eq_flatteningPairMat2_transpose {n : ℕ} (a : Fin n → ℕ)
    {j k : Fin n} (hjk : j ≠ k) (K : Type*) [CommSemiring K] :
    (doubleMatrixB K (a j) (a k) (pairRestCard a j k)).map
        (MvPolynomial.renameEquiv K (tensorIdxEquiv a hjk).symm) =
      (flatteningPairMat2 a hjk K).transpose := by
  refine Matrix.ext fun ip q ↦ ?_
  rw [Matrix.map_apply, doubleMatrixB_apply, Matrix.transpose_apply, flatteningPairMat2_apply,
    MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]

/-- `tensorPairPolyEquiv` maps `naturalGenerators` of `doubleQuiver (pairRestCard a j k)` onto
`flatteningPairGenerators a hjk K (u₀ + 1) (v₀ + 1)`. -/
theorem tensorPairPolyEquiv_image_naturalGenerators {n : ℕ} (a : Fin n → ℕ) {j k : Fin n}
    (hjk : j ≠ k) (K : Type*) [CommRing K] (u₀ v₀ : ℕ) :
    tensorPairPolyEquiv a hjk K ''
        naturalGenerators (doubleQuiver (pairRestCard a j k)) (doubleDim (a j) (a k)) K
          ![u₀, v₀] =
      flatteningPairGenerators a hjk K (u₀ + 1) (v₀ + 1) := by
  let ψ := MvPolynomial.renameEquiv K (tensorIdxEquiv a hjk).symm
  have hcomp : ∀ p, tensorPairPolyEquiv a hjk K p = ψ (doublePolyEquiv K _ _ _ p) := fun p ↦ by
    simpa [ψ] using AlgHom.congr_fun (tensorPairPolyEquiv_eq_comp n a hjk K)
      (doublePolyEquiv K _ _ _ p)
  have him : tensorPairPolyEquiv a hjk K ''
        naturalGenerators (doubleQuiver (pairRestCard a j k)) (doubleDim (a j) (a k)) K
          ![u₀, v₀] =
      ψ '' doubleDeterminantalGenerators K (a j) (a k) (pairRestCard a j k) (u₀ + 1) (v₀ + 1) := by
    rw [← doublePolyEquiv_image_naturalGenerators, Set.image_image]
    exact Set.image_congr fun p _ ↦ hcomp p
  rw [him]
  change ψ '' (strictMinorsA K _ _ _ (u₀ + 1) ∪ strictMinorsB K _ _ _ (v₀ + 1)) =
    flatteningPairGenerators a hjk K (u₀ + 1) (v₀ + 1)
  rw [Set.image_union]
  have hmapA : ∀ (rows : Fin (u₀ + 1) → Fin (a j))
      (cols : Fin (u₀ + 1) → Fin (pairRestCard a j k) ×ₗ Fin (a k)),
      ψ ((doubleMatrixA K _ _ _).submatrix rows (ofLex ∘ cols)).det =
        ((flatteningPairMat1 a hjk K).submatrix rows (ofLex ∘ cols)).det := fun rows cols ↦ by
    rw [AlgEquiv.map_det]
    have hm := map_doubleMatrixA_eq_flatteningPairMat1 a hjk K
    change (((doubleMatrixA K _ _ _).map ψ).submatrix rows (ofLex ∘ cols)).det = _; rw [hm]
  have hmapB : ∀ (rows : Fin (v₀ + 1) → Fin (pairRestCard a j k) ×ₗ Fin (a j))
      (cols : Fin (v₀ + 1) → Fin (a k)),
      ψ ((doubleMatrixB K _ _ _).submatrix (ofLex ∘ rows) cols).det =
        ((flatteningPairMat2 a hjk K).submatrix cols (ofLex ∘ rows)).det := fun rows cols ↦ by
    rw [AlgEquiv.map_det]
    have hm := map_doubleMatrixB_eq_flatteningPairMat2_transpose a hjk K
    change (((doubleMatrixB K _ _ _).map ψ).submatrix (ofLex ∘ rows) cols).det = _
    rw [hm, ← Matrix.det_transpose]; rfl
  congr 1
  · ext f; constructor
    · rintro ⟨_, ⟨r, c, hr, hc, rfl⟩, rfl⟩; exact ⟨r, c, hr, hc, hmapA r c⟩
    · rintro ⟨r, c, hr, hc, rfl⟩; exact ⟨_, ⟨r, c, hr, hc, rfl⟩, hmapA r c⟩
  · ext f; constructor
    · rintro ⟨_, ⟨r, c, hr, hc, rfl⟩, rfl⟩; exact ⟨r, c, hr, hc, hmapB r c⟩
    · rintro ⟨r, c, hr, hc, rfl⟩; exact ⟨_, ⟨r, c, hr, hc, rfl⟩, hmapB r c⟩

/-- The ideal spanned by `flatteningPairGenerators a hjk K u v` coincides with
`(LinearMap.range (flatteningPairMat1 a hjk K).mulVecLin).minorsIdeal u ⊔`
`(LinearMap.range (flatteningPairMat2 a hjk K).mulVecLin).minorsIdeal v`. -/
theorem span_flatteningPairGenerators_eq {n : ℕ} (a : Fin n → ℕ) {j k : Fin n} (hjk : j ≠ k)
    (K : Type*) [CommRing K] (u v : ℕ) :
    Ideal.span (flatteningPairGenerators a hjk K u v) =
      (LinearMap.range (flatteningPairMat1 a hjk K).mulVecLin).minorsIdeal u ⊔
        (LinearMap.range (flatteningPairMat2 a hjk K).mulVecLin).minorsIdeal v := by
  rw [flatteningPairGenerators, Ideal.span_union]
  have h1 : Ideal.span { f | ∃ (rows : Fin u → Fin (a j))
      (cols : Fin u → Fin (pairRestCard a j k) ×ₗ Fin (a k)), StrictMono rows ∧ StrictMono cols ∧
      f = ((flatteningPairMat1 a hjk K).submatrix rows (ofLex ∘ cols)).det } =
      (LinearMap.range (flatteningPairMat1 a hjk K).mulVecLin).minorsIdeal u :=
    span_strictMinors_eq_minorIdeal (Equiv.refl (Fin (a j))) toLex (flatteningPairMat1 a hjk K) u
  have h2 := span_strictMinors_eq_minorIdeal toLex (Equiv.refl (Fin (a k)))
    (flatteningPairMat2 a hjk K).transpose v
  rw [minorIdeal_transpose] at h2
  have h2' : Ideal.span { f | ∃ (rows : Fin v → Fin (pairRestCard a j k) ×ₗ Fin (a j))
      (cols : Fin v → Fin (a k)), StrictMono rows ∧ StrictMono cols ∧
      f = ((flatteningPairMat2 a hjk K).submatrix cols (ofLex ∘ rows)).det } =
      (LinearMap.range (flatteningPairMat2 a hjk K).mulVecLin).minorsIdeal v := by
    convert h2 using 3; ext f
    refine exists₂_congr fun rows cols ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    rw [← Matrix.det_transpose]; rfl
  rw [h1, h2']

/-- Transfer any Gröbner basis of `bipartiteDeterminantalIdeal` on `doubleQuiver` to the order-`n`
tensor flattening pair `(flatteningPairMat1, flatteningPairMat2)` under `flatteningPairOrder`. -/
theorem isGroebnerBasis_flatteningPair_of_bipartite {n : ℕ} (a : Fin n → ℕ) {j k : Fin n}
    (hjk : j ≠ k) (K : Type*) [CommRing K] (u₀ v₀ : ℕ)
    (hgb : (lexOrder (canonicalOrder (doubleQuiver (pairRestCard a j k))
        (doubleDim (a j) (a k)))).IsGroebnerBasis
      (naturalGenerators (doubleQuiver (pairRestCard a j k)) (doubleDim (a j) (a k)) K ![u₀, v₀])
      (bipartiteDeterminantalIdeal (doubleQuiver (pairRestCard a j k))
        (doubleDim (a j) (a k)) K ![u₀, v₀])) :
    (flatteningPairOrder a hjk).IsGroebnerBasis
      (flatteningPairGenerators a hjk K (u₀ + 1) (v₀ + 1))
      ((LinearMap.range (flatteningPairMat1 a hjk K).mulVecLin).minorsIdeal (u₀ + 1) ⊔
        (LinearMap.range (flatteningPairMat2 a hjk K).mulVecLin).minorsIdeal (v₀ + 1)) := by
  have him : (bipartiteDeterminantalIdeal (doubleQuiver (pairRestCard a j k))
        (doubleDim (a j) (a k)) K ![u₀, v₀]).map (tensorPairPolyEquiv a hjk K).toRingHom =
      (LinearMap.range (flatteningPairMat1 a hjk K).mulVecLin).minorsIdeal (u₀ + 1) ⊔
        (LinearMap.range (flatteningPairMat2 a hjk K).mulVecLin).minorsIdeal (v₀ + 1) := by
    change (Ideal.span (naturalGenerators (doubleQuiver (pairRestCard a j k))
      (doubleDim (a j) (a k)) K ![u₀, v₀])).map (tensorPairPolyEquiv a hjk K).toRingHom = _
    rw [Ideal.map_span]
    exact (congrArg Ideal.span (tensorPairPolyEquiv_image_naturalGenerators a hjk K u₀ v₀)).trans
      (span_flatteningPairGenerators_eq a hjk K (u₀ + 1) (v₀ + 1))
  rw [← tensorPairPolyEquiv_image_naturalGenerators a hjk K u₀ v₀, ← him]
  exact isGroebnerBasis_renameEquiv (tensorLatticeEquiv a hjk).symm
    (fun c d ↦ (equivMonomialOrder_mapDomain_le_iff _ _ c d).symm) hgb

end OrderNFlattenings

/-! ### Double flattening ideals, triple determinantal ideals, and `I_{u,v}` vs `I_{u,v,w}` -/

section TripleDeterminantal

/-- The double flattening ideal `I_{u,v}` generated by the `u`-minors of `flattening1` and the
`v`-minors of `flattening2` of the generic `m × n × r` tensor. -/
noncomputable def doubleFlatteningIdeal (K : Type*) [CommRing K] (m n r u v : ℕ) :
    Ideal (MvPolynomial (Fin m × Fin n × Fin r) K) :=
  (LinearMap.range (flattening1 (genericTensor3 m n r K)).mulVecLin).minorsIdeal u ⊔
    (LinearMap.range (flattening2 (genericTensor3 m n r K)).mulVecLin).minorsIdeal v

/-- `doubleFlatteningIdeal` coincides with `doubleDeterminantalIdeal`. -/
theorem doubleFlatteningIdeal_eq_doubleDeterminantalIdeal (K : Type*) [CommRing K]
    (m n r u v : ℕ) :
    doubleFlatteningIdeal K m n r u v = doubleDeterminantalIdeal K m n r u v := by
  rw [doubleFlatteningIdeal, flattening1_genericTensor3, minorIdeal_flattening2_genericTensor3,
    doubleDeterminantalIdeal_eq_sup_minorIdeal]

/-- The triple determinantal ideal `I_{u,v,w}` generated by `I_{u,v}` together with all
`w`-minors of `flattening3` of the generic `m × n × r` tensor. -/
noncomputable def tripleDeterminantalIdeal (K : Type*) [CommRing K] (m n r u v w : ℕ) :
    Ideal (MvPolynomial (Fin m × Fin n × Fin r) K) :=
  doubleFlatteningIdeal K m n r u v ⊔
    (LinearMap.range (flattening3 (genericTensor3 m n r K)).mulVecLin).minorsIdeal w

/-- The double flattening ideal is contained in the triple determinantal ideal. -/
theorem doubleFlatteningIdeal_le_tripleDeterminantalIdeal (K : Type*) [CommRing K]
    (m n r u v w : ℕ) :
    doubleFlatteningIdeal K m n r u v ≤ tripleDeterminantalIdeal K m n r u v w := le_sup_left

private lemma minorIdeal_le_ker_aeval_of_rank_le {k K : Type*} [Field k] [Field K] [Algebra k K]
    {m n r : ℕ} {ι κ : Type*} [Finite ι] [Fintype κ] {t : Fin m × Fin n × Fin r → K}
    {M : Matrix ι κ (MvPolynomial (Fin m × Fin n × Fin r) k)} {N : Matrix ι κ K}
    (hmap : ∀ r c, MvPolynomial.aeval t (M r c) = N r c) {u : ℕ} (hu : 1 ≤ u)
    (hrank : N.rank ≤ u - 1) :
    (LinearMap.range M.mulVecLin).minorsIdeal u ≤ RingHom.ker (MvPolynomial.aeval t).toRingHom := by
  rw [minorIdeal_eq_span_embeddings, Ideal.span_le]
  rintro _ ⟨rows, cols, rfl⟩
  simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    AlgHom.map_det]
  change (Matrix.map (M.submatrix rows cols) (MvPolynomial.aeval t)).det = 0
  have heq : Matrix.map (M.submatrix rows cols) (MvPolynomial.aeval t) = N.submatrix rows cols := by
    ext i j; exact hmap (rows i) (cols j)
  rw [heq]
  have hrank' : N.rank ≤ u - 1 := hrank
  rw [Matrix.rank_le_iff_forall_det_submatrix_eq_zero] at hrank'
  have hu' : (u - 1) + 1 = u := by omega
  let castEmb : Fin (u - 1 + 1) ↪ Fin u := ⟨Fin.cast hu', Fin.cast_injective hu'⟩
  have hdet := hrank' (castEmb.trans rows) (castEmb.trans cols)
  have hsub : N.submatrix (castEmb.trans rows) (castEmb.trans cols) =
      (N.submatrix rows cols).submatrix (Fin.cast hu') (Fin.cast hu') := rfl
  have hcast : ∀ {a b : ℕ} (h : a = b) (A : Matrix (Fin b) (Fin b) K),
      (A.submatrix (Fin.cast h) (Fin.cast h)).det = A.det := fun h _ ↦ by subst h; rfl
  rwa [hsub, hcast hu'] at hdet

private lemma rank_le_pred_of_minorIdeal_le_ker {k K : Type*} [Field k] [Field K] [Algebra k K]
    {m n r : ℕ} {ι κ : Type*} [Finite ι] [Fintype κ] {t : Fin m × Fin n × Fin r → K}
    {M : Matrix ι κ (MvPolynomial (Fin m × Fin n × Fin r) k)} {N : Matrix ι κ K}
    (hmap : ∀ r c, MvPolynomial.aeval t (M r c) = N r c) {u : ℕ} (hu : 1 ≤ u)
    (hle : (LinearMap.range M.mulVecLin).minorsIdeal u ≤
      RingHom.ker (MvPolynomial.aeval t).toRingHom) :
    N.rank ≤ u - 1 := by
  rw [Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
  intro rows cols
  have hu' : (u - 1) + 1 = u := by omega
  let castEmb : Fin u ↪ Fin (u - 1 + 1) := ⟨Fin.cast hu'.symm, Fin.cast_injective hu'.symm⟩
  have hzero :=
    hle (Matrix.det_submatrix_mem_minorsIdeal_range M (castEmb.trans rows) (castEmb.trans cols))
  simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    AlgHom.map_det] at hzero
  change (Matrix.map (M.submatrix (castEmb.trans rows) (castEmb.trans cols))
    (MvPolynomial.aeval t)).det = 0 at hzero
  have heq : Matrix.map (M.submatrix (castEmb.trans rows) (castEmb.trans cols))
        (MvPolynomial.aeval t) =
      (N.submatrix rows cols).submatrix (Fin.cast hu'.symm) (Fin.cast hu'.symm) := by
    ext i j; exact hmap _ _
  have hcast : ∀ {a b : ℕ} (h : a = b) (A : Matrix (Fin b) (Fin b) K),
      (A.submatrix (Fin.cast h) (Fin.cast h)).det = A.det := fun h _ ↦ by subst h; rfl
  rw [heq, hcast hu'.symm] at hzero; exact hzero

/-- Necessity direction for equality of double and triple determinantal ideals: when
`(u - 1) * (v - 1) > w - 1`, `doubleFlatteningIdeal K m n r u v` is strictly smaller than
`tripleDeterminantalIdeal K m n r u v w`. -/
theorem doubleFlatteningIdeal_lt_tripleDeterminantalIdeal (K : Type*) [Field K]
    {m n r u v w : ℕ} (hu : 2 ≤ u) (hum : u ≤ min m (r * n)) (hv : 2 ≤ v)
    (hvn : v ≤ min n (m * r)) (hw : 2 ≤ w) (hwr : w ≤ min r (m * n))
    (hgt : w - 1 < (u - 1) * (v - 1)) :
    doubleFlatteningIdeal K m n r u v < tripleDeterminantalIdeal K m n r u v w := by
  refine lt_of_le_of_ne (doubleFlatteningIdeal_le_tripleDeterminantalIdeal K m n r u v w) ?_
  intro heq
  let T := counterexampleTensor m n r u v K
  let t : Fin m × Fin n × Fin r → K := fun ijk ↦ T ijk.1 ijk.2.1 ijk.2.2
  have hranks := le_rank_flattening3_counterexampleTensor K hu hum hv hvn hw hwr hgt
  have hdouble : doubleFlatteningIdeal K m n r u v ≤
      RingHom.ker (MvPolynomial.aeval t).toRingHom :=
    sup_le (minorIdeal_le_ker_aeval_of_rank_le (fun _ _ ↦ by simp [t, T]) (by omega) hranks.1)
      (minorIdeal_le_ker_aeval_of_rank_le (fun _ _ ↦ by simp [t, T]) (by omega) hranks.2.1)
  obtain ⟨rows, cols, hne⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hranks.2.2
  let f : MvPolynomial (Fin m × Fin n × Fin r) K :=
    ((flattening3 (genericTensor3 m n r K)).submatrix rows cols).det
  have hf_mem : f ∈ tripleDeterminantalIdeal K m n r u v w :=
    Ideal.mem_sup_right (Matrix.det_submatrix_mem_minorsIdeal_range _ rows cols)
  rw [← heq] at hf_mem
  have hzero : MvPolynomial.aeval t f = 0 := hdouble hf_mem
  have hdet : MvPolynomial.aeval t f = ((flattening3 T).submatrix rows cols).det := by
    dsimp only [f]; rw [AlgHom.map_det]; congr 1; ext i j; simp [t]
  rw [hdet] at hzero; exact hne hzero

/-- If `doubleFlatteningIdeal K m n r u v = tripleDeterminantalIdeal K m n r u v w` under the
rank-window bounds, then `(u - 1) * (v - 1) ≤ w - 1`. -/
theorem not_gt_of_doubleFlatteningIdeal_eq_tripleDeterminantalIdeal (K : Type*) [Field K]
    {m n r u v w : ℕ} (hu : 2 ≤ u) (hum : u ≤ min m (r * n)) (hv : 2 ≤ v)
    (hvn : v ≤ min n (m * r)) (hw : 2 ≤ w) (hwr : w ≤ min r (m * n))
    (heq : doubleFlatteningIdeal K m n r u v = tripleDeterminantalIdeal K m n r u v w) :
    (u - 1) * (v - 1) ≤ w - 1 := by
  by_contra hlt; push Not at hlt
  exact (doubleFlatteningIdeal_lt_tripleDeterminantalIdeal K hu hum hv hvn hw hwr hlt).ne heq

/-- Geometric zero-locus equality: whenever `(u - 1) * (v - 1) ≤ w - 1` (with `1 ≤ u, v, w`),
the zero loci of `doubleFlatteningIdeal k m n r u v` and `tripleDeterminantalIdeal k m n r u v w`
agree over any field extension `K` of `k`. -/
theorem zeroLocus_doubleFlatteningIdeal_eq (k K : Type*) [Field k] [Field K] [Algebra k K]
    {m n r u v w : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w)
    (hle : (u - 1) * (v - 1) ≤ w - 1) :
    MvPolynomial.zeroLocus K (doubleFlatteningIdeal k m n r u v) =
      MvPolynomial.zeroLocus K (tripleDeterminantalIdeal k m n r u v w) := by
  refine le_antisymm ?_ (MvPolynomial.zeroLocus_anti_mono
    (doubleFlatteningIdeal_le_tripleDeterminantalIdeal k m n r u v w))
  intro t ht; rw [MvPolynomial.mem_zeroLocus_iff] at ht ⊢
  let T : Fin m → Fin n → Fin r → K := fun i j l ↦ t (i, j, l)
  have hker_double : doubleFlatteningIdeal k m n r u v ≤
      RingHom.ker (MvPolynomial.aeval t).toRingHom := fun p hp ↦ ht p hp
  have h1 := rank_le_pred_of_minorIdeal_le_ker (N := flattening1 T)
    (fun _ _ ↦ by simp [T]) hu (le_trans le_sup_left hker_double)
  have h2 := rank_le_pred_of_minorIdeal_le_ker (N := flattening2 T)
    (fun _ _ ↦ by simp [T]) hv (le_trans le_sup_right hker_double)
  have h3_le : (LinearMap.range (flattening3 (genericTensor3 m n r k)).mulVecLin).minorsIdeal w ≤
      RingHom.ker (MvPolynomial.aeval t).toRingHom :=
    minorIdeal_le_ker_aeval_of_rank_le (N := flattening3 T) (fun _ _ ↦ by simp [T]) hw
      ((rank_flattening3_le_pred_mul_pred T h1 h2).trans hle)
  exact fun p hp ↦ (sup_le hker_double h3_le) hp

/-- Radical equality via Hilbert's Nullstellensatz: whenever `(u - 1) * (v - 1) ≤ w - 1` (with
`1 ≤ u, v, w`), `doubleFlatteningIdeal` and `tripleDeterminantalIdeal` have the same radical over
any field `k`. -/
theorem radical_doubleFlatteningIdeal_eq (k : Type*) [Field k] {m n r u v w : ℕ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hle : (u - 1) * (v - 1) ≤ w - 1) :
    (doubleFlatteningIdeal k m n r u v).radical =
      (tripleDeterminantalIdeal k m n r u v w).radical := by
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure k),
    ← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure k),
    zeroLocus_doubleFlatteningIdeal_eq k (AlgebraicClosure k) hu hv hw hle]

end TripleDeterminantal

end Papers.arxiv_2305_01724
