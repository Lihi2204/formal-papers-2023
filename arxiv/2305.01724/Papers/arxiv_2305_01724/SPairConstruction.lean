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

public import Mathlib.GroupTheory.Perm.Sign
public import Papers.arxiv_2305_01724.BipartiteQuiver

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# S-Pair Construction and Pseudominor Factorizations

Formalization of opposite-quiver transpose duality, the `MinorPair` double-sum setup for pairs of
minors `(M, N)` of vertex matrices `A_{γ₁}` (`γ₁` a sink) and `A_{γ₂}` (`γ₂` a source) of a
bipartite quiver, and the pseudominor factorizations of `P_{·, τ}` and `P_{σ, ·}`.

## Main declarations

* `Papers.arxiv_2305_01724.BipartiteQuiver.opposite`,
  `Papers.arxiv_2305_01724.LatticePoint.oppEquiv`, `Papers.arxiv_2305_01724.oppOrder`,
  `Papers.arxiv_2305_01724.isConsistentOrder_oppOrder`,
  `Papers.arxiv_2305_01724.rename_oppEquiv_pseudoMinor`: opposite-quiver duality.
* `Papers.arxiv_2305_01724.MinorPair`, `Papers.arxiv_2305_01724.MinorPair.minorM`,
  `Papers.arxiv_2305_01724.MinorPair.minorN`, `Papers.arxiv_2305_01724.MinorPair.lcmExp`,
  `Papers.arxiv_2305_01724.MinorPair.lcm_exp`, `Papers.arxiv_2305_01724.MinorPair.S_M`,
  `Papers.arxiv_2305_01724.MinorPair.S_N`, `Papers.arxiv_2305_01724.MinorPair.symM`,
  `Papers.arxiv_2305_01724.MinorPair.symN`, `Papers.arxiv_2305_01724.MinorPair.actPt`,
  `Papers.arxiv_2305_01724.MinorPair.actPt_fixed_iff`,
  `Papers.arxiv_2305_01724.MinorPair.P_row`, `Papers.arxiv_2305_01724.MinorPair.P_col`,
  `Papers.arxiv_2305_01724.MinorPair.sum_P_row_eq_sum_P_col`: double-sum construction.
* `Papers.arxiv_2305_01724.MinorPair.P_col_eq`, `Papers.arxiv_2305_01724.MinorPair.P_row_eq`,
  `Papers.arxiv_2305_01724.MinorPair.P_col_one`, `Papers.arxiv_2305_01724.MinorPair.P_row_one`,
  `Papers.arxiv_2305_01724.MinorPair.P_col_one_sub_P_row_one`,
  `Papers.arxiv_2305_01724.MinorPair.P_col_eq_zero_or_monomial_mul_minor`,
  `Papers.arxiv_2305_01724.MinorPair.P_row_eq_zero_or_monomial_mul_minor`: pseudominor
  factorizations.

## Source correspondence

Corresponds to `arXiv:2305.01724v3` (`main.tex`), Sections 2.2–2.3:
* Definition , `\eqref{doublesum}` → `MinorPair`, `S_M`, `S_N`, `symM`, `symN`,
  `actPt`, `actPt_fixed_iff`, `L_poly`, `P_row`, `P_col`, `sum_P_row_eq_sum_P_col`.
* Proposition  → `P_col_eq`, `P_row_eq`, `P_col_one`, `P_row_one`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_01724

open MvPolynomial Finset
open scoped MonomialOrder Matrix

section ImportedBridge
variable {Q : BipartiteQuiver} {m : Fin Q.numVertices → ℕ} {γ : Fin Q.numVertices}
private theorem phiSink_page (r : Fin (m γ)) (c : SinkColIdx Q m γ) :
    (phiSink Q m γ r c).page = inArrows Q γ c.arrowIdx := rfl
private theorem phiSink_row_val (r : Fin (m γ)) (c : SinkColIdx Q m γ) :
    (phiSink Q m γ r c).row.val = r.val := rfl
private theorem phiSink_col_val (r : Fin (m γ)) (c : SinkColIdx Q m γ) :
    (phiSink Q m γ r c).col.val = c.col.val := rfl
private theorem phiSource_page (r : SourceRowIdx Q m γ) (c : Fin (m γ)) :
    (phiSource Q m γ r c).page = outArrows Q γ r.arrowIdx := rfl
private theorem phiSource_row_val (r : SourceRowIdx Q m γ) (c : Fin (m γ)) :
    (phiSource Q m γ r c).row.val = r.row.val := rfl
private theorem phiSource_col_val (r : SourceRowIdx Q m γ) (c : Fin (m γ)) :
    (phiSource Q m γ r c).col.val = c.val := rfl
private theorem pseudoMinor_eq_det (K : Type*) [CommRing K] {u : ℕ}
    (rows : Fin u → RowIdx Q m γ) (cols : Fin u → ColIdx Q m γ) :
    pseudoMinor Q m K γ rows cols = (pseudoSubmatrix Q m K γ rows cols).det := rfl
private theorem isTrivialPseudoMinor_iff {u : ℕ} (rows : Fin u → RowIdx Q m γ)
    (cols : Fin u → ColIdx Q m γ) :
    IsTrivialPseudoMinor rows cols ↔
      ¬ Function.Injective rows ∨ ¬ Function.Injective cols := Iff.rfl
private theorem diagExp_eq_sum {u : ℕ} (rows : Fin u → RowIdx Q m γ)
    (cols : Fin u → ColIdx Q m γ) :
    diagExp Q m γ rows cols = ∑ i : Fin u, Finsupp.single (phi Q m γ (rows i, cols i)) 1 := rfl
private theorem isConsistentOrder_iff {ord : LinearOrder (LatticePoint Q m)} :
    IsConsistentOrder Q m ord ↔ ∀ v, IsConsistentWith Q m ord v := Iff.rfl
private theorem isConsistentWith_iff {ord : LinearOrder (LatticePoint Q m)} :
    IsConsistentWith Q m ord γ ↔
      (∀ (p : RowIdx Q m γ) (q q' : ColIdx Q m γ),
          q < q' → ord.lt (phi Q m γ (p, q)) (phi Q m γ (p, q'))) ∧
        (∀ (p p' : RowIdx Q m γ) (q : ColIdx Q m γ),
          p < p' → ord.lt (phi Q m γ (p, q)) (phi Q m γ (p', q))) := Iff.rfl
end ImportedBridge

/-! ### 1. Opposite bipartite quiver and transpose duality -/

namespace BipartiteQuiver
/-- Opposite bipartite quiver `Qᵒᵖ` reversing arrows (`src ↔ tgt`) and swapping sinks/sources. -/
@[reducible]
def opposite (Q : BipartiteQuiver) : BipartiteQuiver where
  numVertices := Q.numVertices; numArrows := Q.numArrows
  isSink := fun v ↦ !Q.isSink v; src := Q.tgt; tgt := Q.src
  src_not_sink := fun k ↦ by simp [Q.tgt_is_sink k]
  tgt_is_sink := fun k ↦ by simp [Q.src_not_sink k]
@[simp] theorem opposite_isSink (Q : BipartiteQuiver) (v : Fin Q.numVertices) :
    Q.opposite.isSink v = !Q.isSink v := rfl
@[simp] theorem opposite_opposite (Q : BipartiteQuiver) : Q.opposite.opposite = Q := by
  cases Q; simp [opposite]
end BipartiteQuiver

/-- Top-to-bottom linear order on `RowIdx Q.opposite m γ`. -/
instance instLinearOrderRowIdxOpposite (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ)
    (γ : Fin Q.numVertices) : LinearOrder (RowIdx Q.opposite m γ) :=
  linearOrderBoolRec (SourceRowIdx Q.opposite m γ) (Fin (m γ)) (Q.opposite.isSink γ)

/-- Left-to-right linear order on `ColIdx Q.opposite m γ`. -/
instance instLinearOrderColIdxOpposite (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ)
    (γ : Fin Q.numVertices) : LinearOrder (ColIdx Q.opposite m γ) :=
  linearOrderBoolRec (Fin (m γ)) (SinkColIdx Q.opposite m γ) (Q.opposite.isSink γ)

/-- Canonical bijection `LatticePoint Q m ≃ LatticePoint Q.opposite m` transposing coordinates. -/
def LatticePoint.oppEquiv (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ) :
    LatticePoint Q m ≃ LatticePoint Q.opposite m where
  toFun p := ⟨p.page, p.col, p.row⟩; invFun p := ⟨p.page, p.col, p.row⟩
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl

/-- Pullback of `ord : LinearOrder (LatticePoint Q m)` along `LatticePoint.oppEquiv`. -/
@[instance_reducible]
def oppOrder {Q : BipartiteQuiver} {m : Fin Q.numVertices → ℕ}
    (ord : LinearOrder (LatticePoint Q m)) : LinearOrder (LatticePoint Q.opposite m) :=
  let _ := ord
  LinearOrder.lift' (LatticePoint.oppEquiv Q m).symm (LatticePoint.oppEquiv Q m).symm.injective

/-- Order isomorphism identifying `SinkColIdx Q m γ` with `SourceRowIdx Q.opposite m γ`. -/
def sinkColOppIso (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ) (γ : Fin Q.numVertices) :
    SinkColIdx Q m γ ≃o SourceRowIdx Q.opposite m γ where
  toFun c := ⟨c.arrowIdx, c.col⟩; invFun r := ⟨r.arrowIdx, r.row⟩
  left_inv c := by cases c; rfl
  right_inv r := by cases r; rfl
  map_rel_iff' {a b} := by
    change (⟨a.arrowIdx, a.col⟩ : SourceRowIdx Q.opposite m γ) ≤ ⟨b.arrowIdx, b.col⟩ ↔ a ≤ b
    simp only [← not_lt, SourceRowIdx.lt_iff, SinkColIdx.lt_iff]; rfl

/-- Order isomorphism identifying `SourceRowIdx Q m γ` with `SinkColIdx Q.opposite m γ`. -/
def sourceRowOppIso (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ)
    (γ : Fin Q.numVertices) : SourceRowIdx Q m γ ≃o SinkColIdx Q.opposite m γ where
  toFun r := ⟨r.arrowIdx, r.row⟩; invFun c := ⟨c.arrowIdx, c.col⟩
  left_inv r := by cases r; rfl
  right_inv c := by cases c; rfl
  map_rel_iff' {a b} := by
    change (⟨a.arrowIdx, a.row⟩ : SinkColIdx Q.opposite m γ) ≤ ⟨b.arrowIdx, b.row⟩ ↔ a ≤ b
    simp only [← not_lt, SinkColIdx.lt_iff, SourceRowIdx.lt_iff]; rfl

/-- Order isomorphism identifying `RowIdx Q m γ` with `ColIdx Q.opposite m γ`. -/
def rowIdxOppIso (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ) (γ : Fin Q.numVertices) :
    RowIdx Q m γ ≃o ColIdx Q.opposite m γ :=
  if hγ : Q.isSink γ = true then
    (rowIdxSinkIso Q m hγ).trans (colIdxSourceIso Q.opposite m (by simp [hγ])).symm
  else have hγf : Q.isSink γ = false := Bool.eq_false_iff.mpr hγ
    (rowIdxSourceIso Q m hγf).trans
      ((sourceRowOppIso Q m γ).trans (colIdxSinkIso Q.opposite m (by simp [hγf])).symm)

/-- Order isomorphism identifying `ColIdx Q m γ` with `RowIdx Q.opposite m γ`. -/
def colIdxOppIso (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ) (γ : Fin Q.numVertices) :
    ColIdx Q m γ ≃o RowIdx Q.opposite m γ :=
  if hγ : Q.isSink γ = true then
    (colIdxSinkIso Q m hγ).trans
      ((sinkColOppIso Q m γ).trans (rowIdxSourceIso Q.opposite m (by simp [hγ])).symm)
  else have hγf : Q.isSink γ = false := Bool.eq_false_iff.mpr hγ
    (colIdxSourceIso Q m hγf).trans (rowIdxSinkIso Q.opposite m (by simp [hγf])).symm

theorem phi_opp (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ) (γ : Fin Q.numVertices)
    (r : RowIdx Q m γ) (c : ColIdx Q m γ) :
    phi Q.opposite m γ (colIdxOppIso Q m γ c, rowIdxOppIso Q m γ r) =
      LatticePoint.oppEquiv Q m (phi Q m γ (r, c)) := by
  cases hγ : Q.isSink γ
  · have hγ' : Q.opposite.isSink γ = true := by simp [hγ]
    have hc : colIdxOppIso Q m γ c = (rowIdxSinkIso Q.opposite m hγ').symm
        (colIdxSourceIso Q m hγ c) := by simp [colIdxOppIso, hγ]
    have hr : rowIdxOppIso Q m γ r = (colIdxSinkIso Q.opposite m hγ').symm
        (sourceRowOppIso Q m γ (rowIdxSourceIso Q m hγ r)) := by simp [rowIdxOppIso, hγ]
    rw [phi_source Q m hγ, phi_sink Q.opposite m hγ', hc, hr]
    refine LatticePoint.ext_val ?_
      (by simp [LatticePoint.oppEquiv, phiSink_row_val, phiSource_col_val])
      (by rw [phiSink_col_val, (colIdxSinkIso Q.opposite m hγ').apply_symm_apply]; rfl)
    simp only [LatticePoint.oppEquiv, OrderIso.apply_symm_apply, phiSink_page]
    rfl
  · have hγ' : Q.opposite.isSink γ = false := by simp [hγ]
    have hc : colIdxOppIso Q m γ c = (rowIdxSourceIso Q.opposite m hγ').symm
        (sinkColOppIso Q m γ (colIdxSinkIso Q m hγ c)) := by simp [colIdxOppIso, hγ]
    have hr : rowIdxOppIso Q m γ r = (colIdxSourceIso Q.opposite m hγ').symm
        (rowIdxSinkIso Q m hγ r) := by simp [rowIdxOppIso, hγ]
    rw [phi_sink Q m hγ, phi_source Q.opposite m hγ', hc, hr]
    refine LatticePoint.ext_val ?_
      (by rw [phiSource_row_val, (rowIdxSourceIso Q.opposite m hγ').apply_symm_apply]; rfl)
      (by simp [LatticePoint.oppEquiv, phiSource_col_val, phiSink_row_val])
    simp only [LatticePoint.oppEquiv, OrderIso.apply_symm_apply, phiSource_page]
    rfl

/-- Passing to `Q.opposite` and `oppOrder ord` preserves consistency of a linear variable order. -/
theorem isConsistentOrder_oppOrder {Q : BipartiteQuiver} {m : Fin Q.numVertices → ℕ}
    {ord : LinearOrder (LatticePoint Q m)} (hord : IsConsistentOrder Q m ord) :
    IsConsistentOrder Q.opposite m (oppOrder ord) := by
  rw [isConsistentOrder_iff] at hord ⊢; intro γ
  have hγ := isConsistentWith_iff.mp (hord γ); rw [isConsistentWith_iff]; constructor
  · intro p q q' hq; obtain ⟨c, rfl⟩ := (colIdxOppIso Q m γ).surjective p
    obtain ⟨r, rfl⟩ := (rowIdxOppIso Q m γ).surjective q
    obtain ⟨r', rfl⟩ := (rowIdxOppIso Q m γ).surjective q'
    rw [phi_opp, phi_opp]; exact hγ.2 r r' c ((rowIdxOppIso Q m γ).lt_iff_lt.mp hq)
  · intro p p' q hp; obtain ⟨c, rfl⟩ := (colIdxOppIso Q m γ).surjective p
    obtain ⟨c', rfl⟩ := (colIdxOppIso Q m γ).surjective p'
    obtain ⟨r, rfl⟩ := (rowIdxOppIso Q m γ).surjective q
    rw [phi_opp, phi_opp]; exact hγ.1 r c c' ((colIdxOppIso Q m γ).lt_iff_lt.mp hp)

/-- Renaming variables along `LatticePoint.oppEquiv` transposes pseudominors of `A_γ`. -/
theorem rename_oppEquiv_pseudoMinor (Q : BipartiteQuiver) (m : Fin Q.numVertices → ℕ)
    (K : Type*) [CommRing K] (γ : Fin Q.numVertices) {u : ℕ}
    (rows : Fin u → RowIdx Q m γ) (cols : Fin u → ColIdx Q m γ) :
    MvPolynomial.rename (LatticePoint.oppEquiv Q m) (pseudoMinor Q m K γ rows cols) =
      pseudoMinor Q.opposite m K γ (colIdxOppIso Q m γ ∘ cols) (rowIdxOppIso Q m γ ∘ rows) := by
  rw [pseudoMinor_eq_det, pseudoMinor_eq_det, ← Matrix.det_transpose, AlgHom.map_det]
  congr 1; ext i j; simp [pseudoSubmatrix_apply, phi_opp]

/-! ### 2. `MinorPair` setup and diagonal supports -/

/-- Bundled pair of strict minors `M ∈ D_u(A_{γ₁})` (sink `γ₁`) and `N ∈ D_v(A_{γ₂})` (source
`γ₂`) under a consistent linear variable order `ord`. -/
structure MinorPair where
  /-- Underlying bipartite quiver. -/ Q : BipartiteQuiver
  /-- Dimension vector. -/ m : Fin Q.numVertices → ℕ
  /-- Consistent linear variable order. -/ ord : LinearOrder (LatticePoint Q m)
  /-- Consistency witness for `ord`. -/ hord : IsConsistentOrder Q m ord
  /-- Sink vertex `γ₁` (`A = A_{γ₁}`). -/ γ₁ : Fin Q.numVertices
  /-- Sink proof for `γ₁`. -/ hγ₁ : Q.isSink γ₁ = true
  /-- Source vertex `γ₂` (`B = A_{γ₂}`). -/ γ₂ : Fin Q.numVertices
  /-- Source proof for `γ₂`. -/ hγ₂ : Q.isSink γ₂ = false
  /-- Size `u` of `M`. -/ u : ℕ
  /-- Row indices of `M`. -/ rowsM : Fin u → RowIdx Q m γ₁
  /-- Strict monotonicity of `rowsM`. -/ hrowsM : StrictMono rowsM
  /-- Column indices of `M`. -/ colsM : Fin u → ColIdx Q m γ₁
  /-- Strict monotonicity of `colsM`. -/ hcolsM : StrictMono colsM
  /-- Size `v` of `N`. -/ v : ℕ
  /-- Row indices of `N`. -/ rowsN : Fin v → RowIdx Q m γ₂
  /-- Strict monotonicity of `rowsN`. -/ hrowsN : StrictMono rowsN
  /-- Column indices of `N`. -/ colsN : Fin v → ColIdx Q m γ₂
  /-- Strict monotonicity of `colsN`. -/ hcolsN : StrictMono colsN

namespace MinorPair

/-- The strict minor `M ∈ D_u(A_{γ₁})`. -/
noncomputable def minorM (mp : MinorPair) (K : Type*) [CommRing K] :
    MvPolynomial (LatticePoint mp.Q mp.m) K := pseudoMinor mp.Q mp.m K mp.γ₁ mp.rowsM mp.colsM
/-- The strict minor `N ∈ D_v(A_{γ₂})`. -/
noncomputable def minorN (mp : MinorPair) (K : Type*) [CommRing K] :
    MvPolynomial (LatticePoint mp.Q mp.m) K := pseudoMinor mp.Q mp.m K mp.γ₂ mp.rowsN mp.colsN

theorem minorM_mem_minorSet (mp : MinorPair) (K : Type*) [CommRing K] :
    mp.minorM K ∈ minorSet mp.Q mp.m K mp.γ₁ mp.u := ⟨mp.rowsM, mp.colsM, mp.hrowsM, mp.hcolsM, rfl⟩
theorem minorN_mem_minorSet (mp : MinorPair) (K : Type*) [CommRing K] :
    mp.minorN K ∈ minorSet mp.Q mp.m K mp.γ₂ mp.v := ⟨mp.rowsN, mp.colsN, mp.hrowsN, mp.hcolsN, rfl⟩
theorem minorM_ne_zero (mp : MinorPair) (K : Type*) [CommRing K] [Nontrivial K] :
    mp.minorM K ≠ 0 := pseudoMinor_ne_zero K mp.hrowsM mp.hcolsM
theorem minorN_ne_zero (mp : MinorPair) (K : Type*) [CommRing K] [Nontrivial K] :
    mp.minorN K ≠ 0 := pseudoMinor_ne_zero K mp.hrowsN mp.hcolsN

/-- Lattice points on the main diagonal of `M`. -/
def ptsM (mp : MinorPair) : Finset (LatticePoint mp.Q mp.m) :=
  Finset.univ.image fun i ↦ phi mp.Q mp.m mp.γ₁ (mp.rowsM i, mp.colsM i)
theorem ptsM_def (mp : MinorPair) :
    mp.ptsM = Finset.univ.image fun i ↦ phi mp.Q mp.m mp.γ₁ (mp.rowsM i, mp.colsM i) := rfl
/-- Lattice points on the main diagonal of `N`. -/
def ptsN (mp : MinorPair) : Finset (LatticePoint mp.Q mp.m) :=
  Finset.univ.image fun j ↦ phi mp.Q mp.m mp.γ₂ (mp.rowsN j, mp.colsN j)
theorem ptsN_def (mp : MinorPair) :
    mp.ptsN = Finset.univ.image fun j ↦ phi mp.Q mp.m mp.γ₂ (mp.rowsN j, mp.colsN j) := rfl
/-- Variable support `ptsM ∪ ptsN` of `lcm(LM(M), LM(N))`. -/
def ptsL (mp : MinorPair) : Finset (LatticePoint mp.Q mp.m) := mp.ptsM ∪ mp.ptsN
theorem ptsL_def (mp : MinorPair) : mp.ptsL = mp.ptsM ∪ mp.ptsN := rfl
/-- Degree `l = |ptsL|` of `lcm(LM(M), LM(N))`. -/
abbrev l (mp : MinorPair) : ℕ := mp.ptsL.card
theorem l_def (mp : MinorPair) : mp.l = mp.ptsL.card := rfl
/-- `ord`-increasing enumeration `p₀, ..., p_{l-1}` of `ptsL`. -/
noncomputable def pt (mp : MinorPair) (i : Fin mp.l) : LatticePoint mp.Q mp.m :=
  @Finset.orderEmbOfFin (LatticePoint mp.Q mp.m) mp.ord mp.ptsL mp.l rfl i

theorem pt_strictMono (mp : MinorPair) :
    ∀ ⦃i j : Fin mp.l⦄, i < j → mp.ord.lt (mp.pt i) (mp.pt j) := fun _ _ h ↦
  (@OrderEmbedding.strictMono _ _ _ mp.ord.toPreorder
    (@Finset.orderEmbOfFin (LatticePoint mp.Q mp.m) mp.ord mp.ptsL mp.l rfl)) h
theorem pt_injective (mp : MinorPair) : Function.Injective mp.pt :=
  (@Finset.orderEmbOfFin (LatticePoint mp.Q mp.m) mp.ord mp.ptsL mp.l rfl).injective
theorem pt_mem_ptsL (mp : MinorPair) (i : Fin mp.l) : mp.pt i ∈ mp.ptsL :=
  @Finset.orderEmbOfFin_mem (LatticePoint mp.Q mp.m) mp.ord mp.ptsL mp.l rfl i
theorem mem_ptsL_iff_exists_pt (mp : MinorPair) (p : LatticePoint mp.Q mp.m) :
    p ∈ mp.ptsL ↔ ∃ i : Fin mp.l, mp.pt i = p := by
  refine ⟨fun hp ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ mp.pt_mem_ptsL i⟩
  have hr := @Finset.range_orderEmbOfFin (LatticePoint mp.Q mp.m) mp.ord mp.ptsL mp.l rfl
  have hp' : p ∈ Set.range
      (@Finset.orderEmbOfFin (LatticePoint mp.Q mp.m) mp.ord mp.ptsL mp.l rfl) := by
    rw [hr]; exact hp
  exact hp'

/-- Exponent vector `lcm(LM(M), LM(N)) = ∑ i, single (pt i) 1`. -/
noncomputable def lcmExp (mp : MinorPair) : LatticePoint mp.Q mp.m →₀ ℕ :=
  ∑ i : Fin mp.l, Finsupp.single (mp.pt i) 1
theorem lcmExp_def (mp : MinorPair) : mp.lcmExp = ∑ i : Fin mp.l, Finsupp.single (mp.pt i) 1 := rfl

private theorem diagExp_apply_eq_ite {Q : BipartiteQuiver} {m : Fin Q.numVertices → ℕ}
    {γ : Fin Q.numVertices} {u : ℕ} {rows : Fin u → RowIdx Q m γ} {cols : Fin u → ColIdx Q m γ}
    (hrows : StrictMono rows) (p : LatticePoint Q m) : diagExp Q m γ rows cols p =
      if p ∈ Finset.univ.image (fun i : Fin u ↦ phi Q m γ (rows i, cols i)) then 1 else 0 := by
  classical
  have hle := diagExp_apply_le_one (cols := cols) hrows p
  by_cases hp : p ∈ (diagExp Q m γ rows cols).support
  · have heq := le_antisymm hle (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp))
    rw [support_diagExp] at hp; simp [hp, heq]
  · have h0 := Finsupp.notMem_support_iff.mp hp; rw [support_diagExp] at hp; simp [hp, h0]

/-- The supremum of the diagonal exponents of `M` and `N` equals `∑ i, single (pt i) 1`. -/
theorem lcm_exp (mp : MinorPair) :
    diagExp mp.Q mp.m mp.γ₁ mp.rowsM mp.colsM ⊔ diagExp mp.Q mp.m mp.γ₂ mp.rowsN mp.colsN =
      ∑ i : Fin mp.l, Finsupp.single (mp.pt i) 1 := by
  classical
  ext p
  rw [Finsupp.sup_apply, diagExp_apply_eq_ite mp.hrowsM, diagExp_apply_eq_ite mp.hrowsN]
  change max (if p ∈ mp.ptsM then 1 else 0) (if p ∈ mp.ptsN then 1 else 0) = _
  rw [Finset.sum_apply']
  by_cases hp : p ∈ mp.ptsL
  · obtain ⟨i₀, rfl⟩ := (mp.mem_ptsL_iff_exists_pt p).mp hp
    have hsum : (∑ i : Fin mp.l, Finsupp.single (mp.pt i) 1 (mp.pt i₀)) = 1 := by
      rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ Finsupp.single_eq_of_ne
        (mp.pt_injective.ne hi).symm) (fun h ↦ (h (Finset.mem_univ i₀)).elim)]; simp
    rw [hsum]; rcases Finset.mem_union.mp hp with h | h <;> simp [h] <;> split_ifs <;> omega
  · have hsum : (∑ i : Fin mp.l, Finsupp.single (mp.pt i) 1 p) = 0 := Finset.sum_eq_zero
      fun i _ ↦ Finsupp.single_eq_of_ne fun he ↦ hp (he ▸ mp.pt_mem_ptsL i)
    have hM : p ∉ mp.ptsM := fun h ↦ hp (Finset.mem_union_left _ h)
    have hN : p ∉ mp.ptsN := fun h ↦ hp (Finset.mem_union_right _ h)
    simp [hM, hN, hsum]

theorem degree_minorM_sup_degree_minorN (mp : MinorPair) (K : Type*) [CommRing K] [Nontrivial K] :
    (lexOrder mp.ord).degree (mp.minorM K) ⊔
      (lexOrder mp.ord).degree (mp.minorN K) = mp.lcmExp := by
  rw [minorM, minorN, degree_pseudoMinor K (isConsistentOrder_iff.mp mp.hord mp.γ₁) mp.hrowsM
    mp.hcolsM, degree_pseudoMinor K (isConsistentOrder_iff.mp mp.hord mp.γ₂) mp.hrowsN mp.hcolsN,
    mp.lcm_exp, lcmExp_def]

/-- Subset `S_M ⊆ Fin l` indexing variables dividing `LM(M)`. -/
noncomputable def S_M (mp : MinorPair) : Finset (Fin mp.l) :=
  Finset.univ.filter fun i ↦ mp.pt i ∈ mp.ptsM
/-- Subset `S_N ⊆ Fin l` indexing variables dividing `LM(N)`. -/
noncomputable def S_N (mp : MinorPair) : Finset (Fin mp.l) :=
  Finset.univ.filter fun i ↦ mp.pt i ∈ mp.ptsN
@[simp] theorem mem_S_M_iff (mp : MinorPair) (i : Fin mp.l) : i ∈ mp.S_M ↔ mp.pt i ∈ mp.ptsM := by
  simp [S_M]
@[simp] theorem mem_S_N_iff (mp : MinorPair) (i : Fin mp.l) : i ∈ mp.S_N ↔ mp.pt i ∈ mp.ptsN := by
  simp [S_N]
theorem S_M_union_S_N (mp : MinorPair) : mp.S_M ∪ mp.S_N = Finset.univ := by
  ext i; simp only [Finset.mem_union, mem_S_M_iff, mem_S_N_iff, Finset.mem_univ, iff_true]
  exact Finset.mem_union.mp (mp.pt_mem_ptsL i)

private theorem subset_card_of_minor {mp : MinorPair} {γ : Fin mp.Q.numVertices} {k : ℕ}
    {rows : Fin k → RowIdx mp.Q mp.m γ} {cols : Fin k → ColIdx mp.Q mp.m γ}
    (hrows : StrictMono rows) (S : Finset (Fin mp.l))
    (hS : ∀ i, i ∈ S ↔ mp.pt i ∈ Finset.univ.image fun t ↦ phi mp.Q mp.m γ (rows t, cols t))
    (hsub : Finset.univ.image (fun t ↦ phi mp.Q mp.m γ (rows t, cols t)) ⊆ mp.ptsL) :
    S.card = k := by
  let pts := Finset.univ.image fun t ↦ phi mp.Q mp.m γ (rows t, cols t)
  have hbij : S.image mp.pt = pts := by
    ext p; rw [Finset.mem_image]
    refine ⟨fun ⟨i, hi, h⟩ ↦ h ▸ (hS i).mp hi, fun hp ↦ ?_⟩
    obtain ⟨i, hi⟩ := (mp.mem_ptsL_iff_exists_pt p).mp (hsub hp)
    exact ⟨i, (hS i).mpr (hi.symm ▸ hp), hi⟩
  have hpts : pts.card = k := by
    rw [Finset.card_image_of_injective _ fun i j heq ↦
      hrows.injective (Prod.ext_iff.mp (phi_injective mp.Q mp.m γ heq)).1, Finset.card_fin]
  rw [← hpts, ← hbij, Finset.card_image_of_injective _ mp.pt_injective]

theorem S_M_card (mp : MinorPair) : mp.S_M.card = mp.u :=
  subset_card_of_minor mp.hrowsM mp.S_M mp.mem_S_M_iff Finset.subset_union_left
theorem S_N_card (mp : MinorPair) : mp.S_N.card = mp.v :=
  subset_card_of_minor mp.hrowsN mp.S_N mp.mem_S_N_iff Finset.subset_union_right

/-- Strictly increasing enumeration `i₁ < ⋯ < iᵤ` of `S_M`. -/
noncomputable def embM (mp : MinorPair) : Fin mp.u ↪o Fin mp.l := mp.S_M.orderEmbOfFin mp.S_M_card
/-- Strictly increasing enumeration `j₁ < ⋯ < jᵥ` of `S_N`. -/
noncomputable def embN (mp : MinorPair) : Fin mp.v ↪o Fin mp.l := mp.S_N.orderEmbOfFin mp.S_N_card
theorem embM_mem (mp : MinorPair) (t : Fin mp.u) : mp.embM t ∈ mp.S_M :=
  Finset.orderEmbOfFin_mem mp.S_M mp.S_M_card t
theorem embN_mem (mp : MinorPair) (t : Fin mp.v) : mp.embN t ∈ mp.S_N :=
  Finset.orderEmbOfFin_mem mp.S_N mp.S_N_card t
theorem exists_embM_eq {mp : MinorPair} {i : Fin mp.l} (hi : i ∈ mp.S_M) :
    ∃ t : Fin mp.u, mp.embM t = i := by
  have h : i ∈ Set.range mp.embM := by rw [embM, Finset.range_orderEmbOfFin]; exact hi
  exact h
theorem exists_embN_eq {mp : MinorPair} {i : Fin mp.l} (hi : i ∈ mp.S_N) :
    ∃ t : Fin mp.v, mp.embN t = i := by
  have h : i ∈ Set.range mp.embN := by rw [embN, Finset.range_orderEmbOfFin]; exact hi
  exact h

private theorem pt_emb_eq {mp : MinorPair} {γ : Fin mp.Q.numVertices} {k : ℕ}
    {rows : Fin k → RowIdx mp.Q mp.m γ} {cols : Fin k → ColIdx mp.Q mp.m γ}
    (hrows : StrictMono rows) (hcols : StrictMono cols) (emb : Fin k ↪o Fin mp.l)
    (hemb : ∀ t, mp.pt (emb t) ∈ Finset.univ.image fun s ↦ phi mp.Q mp.m γ (rows s, cols s))
    (t : Fin k) : mp.pt (emb t) = phi mp.Q mp.m γ (rows t, cols t) := by
  let pts := Finset.univ.image fun s ↦ phi mp.Q mp.m γ (rows s, cols s)
  have hpts : pts.card = k := by
    rw [Finset.card_image_of_injective _ fun i j heq ↦
      hrows.injective (Prod.ext_iff.mp (phi_injective mp.Q mp.m γ heq)).1, Finset.card_fin]
  have hf₁ : @StrictMono _ _ _ mp.ord.toPreorder (fun s ↦ mp.pt (emb s)) :=
    fun _ _ h ↦ mp.pt_strictMono (emb.strictMono h)
  have hf₂ : @StrictMono _ _ _ mp.ord.toPreorder (fun s ↦ phi mp.Q mp.m γ (rows s, cols s)) :=
    fun a b h ↦
      (isConsistentOrder_iff.mp mp.hord γ).lt_of_le_le_ne (le_of_lt (hrows h)) (le_of_lt (hcols h))
        (fun heq ↦ (ne_of_lt (hrows h)) (Prod.ext_iff.mp heq).1)
  have hu₁ := @Finset.orderEmbOfFin_unique (LatticePoint mp.Q mp.m) mp.ord pts k hpts
    (fun s ↦ mp.pt (emb s)) hemb hf₁
  have hu₂ := @Finset.orderEmbOfFin_unique (LatticePoint mp.Q mp.m) mp.ord pts k hpts
    (fun s ↦ phi mp.Q mp.m γ (rows s, cols s))
    (fun s ↦ Finset.mem_image_of_mem _ (Finset.mem_univ s)) hf₂
  exact congrFun (hu₁.trans hu₂.symm) t

theorem pt_embM (mp : MinorPair) (t : Fin mp.u) :
    mp.pt (mp.embM t) = phi mp.Q mp.m mp.γ₁ (mp.rowsM t, mp.colsM t) :=
  pt_emb_eq mp.hrowsM mp.hcolsM mp.embM (fun s ↦ (mp.mem_S_M_iff _).mp (mp.embM_mem s)) t
theorem pt_embN (mp : MinorPair) (t : Fin mp.v) :
    mp.pt (mp.embN t) = phi mp.Q mp.m mp.γ₂ (mp.rowsN t, mp.colsN t) :=
  pt_emb_eq mp.hrowsN mp.hcolsN mp.embN (fun s ↦ (mp.mem_S_N_iff _).mp (mp.embN_mem s)) t

theorem tgt_page_of_mem_S_M {mp : MinorPair} {i : Fin mp.l} (hi : i ∈ mp.S_M) :
    mp.Q.tgt (mp.pt i).page = mp.γ₁ := by
  obtain ⟨t, rfl⟩ := mp.exists_embM_eq hi
  rw [mp.pt_embM, phi_sink mp.Q mp.m mp.hγ₁, phiSink_page]; exact tgt_inArrows mp.Q mp.γ₁ _
theorem src_page_of_mem_S_N {mp : MinorPair} {i : Fin mp.l} (hi : i ∈ mp.S_N) :
    mp.Q.src (mp.pt i).page = mp.γ₂ := by
  obtain ⟨t, rfl⟩ := mp.exists_embN_eq hi
  rw [mp.pt_embN, phi_source mp.Q mp.m mp.hγ₂, phiSource_page]; exact src_outArrows mp.Q mp.γ₂ _

theorem row_injOn_S_M {mp : MinorPair} {i j : Fin mp.l} (hi : i ∈ mp.S_M) (hj : j ∈ mp.S_M)
    (hrow : (mp.pt i).row.val = (mp.pt j).row.val) : i = j := by
  obtain ⟨t₁, rfl⟩ := mp.exists_embM_eq hi; obtain ⟨t₂, rfl⟩ := mp.exists_embM_eq hj
  rw [mp.pt_embM, mp.pt_embM, phi_sink mp.Q mp.m mp.hγ₁, phi_sink mp.Q mp.m mp.hγ₁,
    phiSink_row_val, phiSink_row_val] at hrow
  rw [mp.hrowsM.injective ((rowIdxSinkIso mp.Q mp.m mp.hγ₁).injective (Fin.ext hrow))]
theorem page_col_injOn_S_M {mp : MinorPair} {i j : Fin mp.l} (hi : i ∈ mp.S_M) (hj : j ∈ mp.S_M)
    (hpage : (mp.pt i).page = (mp.pt j).page) (hcol : (mp.pt i).col.val = (mp.pt j).col.val) :
    i = j := by
  obtain ⟨t₁, rfl⟩ := mp.exists_embM_eq hi; obtain ⟨t₂, rfl⟩ := mp.exists_embM_eq hj
  rw [mp.pt_embM, mp.pt_embM, phi_sink mp.Q mp.m mp.hγ₁, phi_sink mp.Q mp.m mp.hγ₁] at hpage hcol
  rw [mp.hcolsM.injective ((colIdxSinkIso mp.Q mp.m mp.hγ₁).injective
    (SinkColIdx.ext_val ((inArrows mp.Q mp.γ₁).injective hpage) hcol))]
theorem col_injOn_S_N {mp : MinorPair} {i j : Fin mp.l} (hi : i ∈ mp.S_N) (hj : j ∈ mp.S_N)
    (hcol : (mp.pt i).col.val = (mp.pt j).col.val) : i = j := by
  obtain ⟨t₁, rfl⟩ := mp.exists_embN_eq hi; obtain ⟨t₂, rfl⟩ := mp.exists_embN_eq hj
  rw [mp.pt_embN, mp.pt_embN, phi_source mp.Q mp.m mp.hγ₂, phi_source mp.Q mp.m mp.hγ₂,
    phiSource_col_val, phiSource_col_val] at hcol
  rw [mp.hcolsN.injective ((colIdxSourceIso mp.Q mp.m mp.hγ₂).injective (Fin.ext hcol))]
theorem page_row_injOn_S_N {mp : MinorPair} {i j : Fin mp.l} (hi : i ∈ mp.S_N) (hj : j ∈ mp.S_N)
    (hpage : (mp.pt i).page = (mp.pt j).page) (hrow : (mp.pt i).row.val = (mp.pt j).row.val) :
    i = j := by
  obtain ⟨t₁, rfl⟩ := mp.exists_embN_eq hi; obtain ⟨t₂, rfl⟩ := mp.exists_embN_eq hj
  rw [mp.pt_embN, mp.pt_embN, phi_source mp.Q mp.m mp.hγ₂,
    phi_source mp.Q mp.m mp.hγ₂] at hpage hrow
  rw [mp.hrowsN.injective ((rowIdxSourceIso mp.Q mp.m mp.hγ₂).injective
    (SourceRowIdx.ext_val ((outArrows mp.Q mp.γ₂).injective hpage) hrow))]

/-! ### 3. Permutation subgroups, lattice-point action, and the double sum -/

/-- Subgroup of `Equiv.Perm (Fin l)` consisting of permutations fixing every index outside `S`. -/
def fixOutsideSubgroup {l : ℕ} (S : Finset (Fin l)) : Subgroup (Equiv.Perm (Fin l)) where
  carrier := {σ | ∀ i, i ∉ S → σ i = i}; one_mem' _ _ := rfl
  mul_mem' h₁ h₂ i hi := by simp [h₂ i hi, h₁ i hi]
  inv_mem' {σ} h i hi := Equiv.symm_apply_eq σ |>.mpr (h i hi).symm

/-- Subgroup `Sym(S_M) ≤ Sym_l` of permutations fixing every index outside `S_M`. -/
noncomputable def symM (mp : MinorPair) : Subgroup (Equiv.Perm (Fin mp.l)) :=
  fixOutsideSubgroup mp.S_M
/-- Subgroup `Sym(S_N) ≤ Sym_l` of permutations fixing every index outside `S_N`. -/
noncomputable def symN (mp : MinorPair) : Subgroup (Equiv.Perm (Fin mp.l)) :=
  fixOutsideSubgroup mp.S_N
noncomputable instance instDecidablePredMemSymM (mp : MinorPair) : DecidablePred (· ∈ mp.symM) :=
  fun σ ↦ inferInstanceAs (Decidable (∀ i, i ∉ mp.S_M → σ i = i))
noncomputable instance instDecidablePredMemSymN (mp : MinorPair) : DecidablePred (· ∈ mp.symN) :=
  fun τ ↦ inferInstanceAs (Decidable (∀ i, i ∉ mp.S_N → τ i = i))
noncomputable instance instFintypeSymM (mp : MinorPair) : Fintype mp.symM :=
  Subtype.fintype (· ∈ mp.symM)
noncomputable instance instFintypeSymN (mp : MinorPair) : Fintype mp.symN :=
  Subtype.fintype (· ∈ mp.symN)

theorem mem_fixOutside {l : ℕ} {S : Finset (Fin l)} (σ : fixOutsideSubgroup S)
    {i : Fin l} (hi : i ∈ S) : σ.1 i ∈ S := by
  by_contra hnot; have hinv := ((fixOutsideSubgroup S).inv_mem σ.2) (σ.1 i) hnot
  have hinv' : σ.1.symm (σ.1 i) = σ.1 i := hinv
  rw [Equiv.symm_apply_apply] at hinv'; exact hnot (hinv' ▸ hi)
theorem symM_mem_S_M {mp : MinorPair} (σ : mp.symM) {i : Fin mp.l} (hi : i ∈ mp.S_M) :
    σ.1 i ∈ mp.S_M := mem_fixOutside σ hi
theorem symN_mem_S_N {mp : MinorPair} (τ : mp.symN) {i : Fin mp.l} (hi : i ∈ mp.S_N) :
    τ.1 i ∈ mp.S_N := mem_fixOutside τ hi

/-- Group isomorphism `Equiv.Perm (Fin k) ≃* fixOutsideSubgroup S` via `S.orderIsoOfFin`. -/
noncomputable def permEquivFixOutside {l k : ℕ} (S : Finset (Fin l)) (hc : S.card = k) :
    Equiv.Perm (Fin k) ≃* fixOutsideSubgroup S :=
  let f : Fin k ≃ { i : Fin l // i ∈ S } := (S.orderIsoOfFin hc).toEquiv
  { toFun := fun π ↦ ⟨π.extendDomain f, fun _ hi ↦ Equiv.Perm.extendDomain_apply_not_subtype π f hi⟩
    invFun := fun σ ↦ f.symm.permCongr (σ.1.subtypePerm fun i ↦
      ⟨fun h ↦ by by_contra hn; exact hn (σ.2 i hn ▸ h), fun h ↦ mem_fixOutside σ h⟩)
    left_inv := fun π ↦ by
      ext t; simp [Equiv.Perm.subtypePerm_apply, Equiv.Perm.extendDomain_apply_image]
    right_inv := fun σ ↦ Subtype.ext <| Equiv.ext fun i ↦ by
      by_cases hi : i ∈ S
      · rw [Equiv.Perm.extendDomain_apply_subtype _ f hi]
        simp [Equiv.Perm.subtypePerm_apply]
      · rw [Equiv.Perm.extendDomain_apply_not_subtype _ f hi, σ.2 i hi]
    map_mul' := fun π₁ π₂ ↦ Subtype.ext (Equiv.Perm.extendDomain_mul f π₁ π₂).symm }

/-- Group isomorphism `Equiv.Perm (Fin mp.u) ≃* mp.symM` via `embM`. -/
noncomputable def permEquivSymM (mp : MinorPair) : Equiv.Perm (Fin mp.u) ≃* mp.symM :=
  permEquivFixOutside mp.S_M mp.S_M_card
/-- Group isomorphism `Equiv.Perm (Fin mp.v) ≃* mp.symN` via `embN`. -/
noncomputable def permEquivSymN (mp : MinorPair) : Equiv.Perm (Fin mp.v) ≃* mp.symN :=
  permEquivFixOutside mp.S_N mp.S_N_card
theorem permEquivSymM_apply_embM (mp : MinorPair) (π : Equiv.Perm (Fin mp.u)) (t : Fin mp.u) :
    (mp.permEquivSymM π).1 (mp.embM t) = mp.embM (π t) :=
  Equiv.Perm.extendDomain_apply_image π (mp.S_M.orderIsoOfFin mp.S_M_card).toEquiv t
theorem permEquivSymN_apply_embN (mp : MinorPair) (π : Equiv.Perm (Fin mp.v)) (t : Fin mp.v) :
    (mp.permEquivSymN π).1 (mp.embN t) = mp.embN (π t) :=
  Equiv.Perm.extendDomain_apply_image π (mp.S_N.orderIsoOfFin mp.S_N_card).toEquiv t
theorem sign_permEquivSymM (mp : MinorPair) (π : Equiv.Perm (Fin mp.u)) :
    Equiv.Perm.sign (mp.permEquivSymM π).1 = Equiv.Perm.sign π := Equiv.Perm.sign_extendDomain π _
theorem sign_permEquivSymN (mp : MinorPair) (π : Equiv.Perm (Fin mp.v)) :
    Equiv.Perm.sign (mp.permEquivSymN π).1 = Equiv.Perm.sign π := Equiv.Perm.sign_extendDomain π _

theorem tgt_page_act (mp : MinorPair) (σ : mp.symM) (i : Fin mp.l) :
    mp.Q.tgt (mp.pt (σ.1 i)).page = mp.Q.tgt (mp.pt i).page :=
  if hi : i ∈ mp.S_M then by
    rw [mp.tgt_page_of_mem_S_M hi, mp.tgt_page_of_mem_S_M (mp.symM_mem_S_M σ hi)]
  else by rw [σ.2 i hi]
theorem src_page_act (mp : MinorPair) (τ : mp.symN) (i : Fin mp.l) :
    mp.Q.src (mp.pt (τ.1 i)).page = mp.Q.src (mp.pt i).page :=
  if hi : i ∈ mp.S_N then by
    rw [mp.src_page_of_mem_S_N hi, mp.src_page_of_mem_S_N (mp.symN_mem_S_N τ hi)]
  else by rw [τ.2 i hi]

/-- Action of `(σ, τ) ∈ symM × symN` on `p_i`, given by `(α_{σ(i)}, β_{τ(i)}, r_i)`. -/
noncomputable def actPt (mp : MinorPair) (σ : mp.symM) (τ : mp.symN) (i : Fin mp.l) :
    LatticePoint mp.Q mp.m where
  page := (mp.pt i).page
  row := (mp.pt (σ.1 i)).row.cast (by rw [mp.tgt_page_act σ i])
  col := (mp.pt (τ.1 i)).col.cast (by rw [mp.src_page_act τ i])

@[simp] theorem actPt_page (mp : MinorPair) (σ : mp.symM) (τ : mp.symN) (i : Fin mp.l) :
    (mp.actPt σ τ i).page = (mp.pt i).page := rfl
@[simp] theorem actPt_row_val (mp : MinorPair) (σ : mp.symM) (τ : mp.symN) (i : Fin mp.l) :
    (mp.actPt σ τ i).row.val = (mp.pt (σ.1 i)).row.val := rfl
@[simp] theorem actPt_col_val (mp : MinorPair) (σ : mp.symM) (τ : mp.symN) (i : Fin mp.l) :
    (mp.actPt σ τ i).col.val = (mp.pt (τ.1 i)).col.val := rfl
@[simp] theorem actPt_one_one (mp : MinorPair) (i : Fin mp.l) : mp.actPt 1 1 i = mp.pt i :=
  LatticePoint.ext_val rfl rfl rfl

theorem actPt_fixed_iff (mp : MinorPair) (σ : mp.symM) (τ : mp.symN) (i : Fin mp.l) :
    mp.actPt σ τ i = mp.pt i ↔ σ.1 i = i ∧ τ.1 i = i := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hσ, hτ⟩ ↦
    LatticePoint.ext_val rfl (by rw [actPt_row_val, hσ]) (by rw [actPt_col_val, hτ])⟩
  · exact if hi : i ∈ mp.S_M then
      mp.row_injOn_S_M (mp.symM_mem_S_M σ hi) hi (congrArg (fun x ↦ x.row.val) h) else σ.2 i hi
  · exact if hi : i ∈ mp.S_N then
      mp.col_injOn_S_N (mp.symN_mem_S_N τ hi) hi (congrArg (fun x ↦ x.col.val) h) else τ.2 i hi

/-- Exponent vector of `L(σ, τ)`. -/
noncomputable def L_exp (mp : MinorPair) (σ : mp.symM) (τ : mp.symN) :
    LatticePoint mp.Q mp.m →₀ ℕ := ∑ i : Fin mp.l, Finsupp.single (mp.actPt σ τ i) 1
theorem L_exp_def (mp : MinorPair) (σ : mp.symM) (τ : mp.symN) :
    mp.L_exp σ τ = ∑ i : Fin mp.l, Finsupp.single (mp.actPt σ τ i) 1 := rfl
/-- Monomial `L(σ, τ) = ∏ i, X ((σ, τ) p_i)`. -/
noncomputable def L_poly (mp : MinorPair) (K : Type*) [CommRing K] (σ : mp.symM) (τ : mp.symN) :
    MvPolynomial (LatticePoint mp.Q mp.m) K := ∏ i : Fin mp.l, MvPolynomial.X (mp.actPt σ τ i)
theorem L_poly_eq_monomial (mp : MinorPair) (K : Type*) [CommRing K] (σ : mp.symM) (τ : mp.symN) :
    mp.L_poly K σ τ = monomial (mp.L_exp σ τ) 1 := by
  rw [L_poly, L_exp, monomial_sum_one]; exact Finset.prod_congr rfl fun _ _ ↦ rfl

/-- Row-sum polynomial `P_{σ, ·} = ∑ τ ∈ Sym(S_N), sgn(σ) sgn(τ) L(σ, τ)`. -/
noncomputable def P_row (mp : MinorPair) (K : Type*) [CommRing K] (σ : mp.symM) :
    MvPolynomial (LatticePoint mp.Q mp.m) K :=
  ∑ τ : mp.symN, ((Equiv.Perm.sign σ.1 : ℤ) * (Equiv.Perm.sign τ.1 : ℤ)) • mp.L_poly K σ τ
theorem P_row_def (mp : MinorPair) (K : Type*) [CommRing K] (σ : mp.symM) :
    mp.P_row K σ =
      ∑ τ : mp.symN, ((Equiv.Perm.sign σ.1 : ℤ) * (Equiv.Perm.sign τ.1 : ℤ)) •
        mp.L_poly K σ τ := rfl
/-- Column-sum polynomial `P_{·, τ} = ∑ σ ∈ Sym(S_M), sgn(σ) sgn(τ) L(σ, τ)`. -/
noncomputable def P_col (mp : MinorPair) (K : Type*) [CommRing K] (τ : mp.symN) :
    MvPolynomial (LatticePoint mp.Q mp.m) K :=
  ∑ σ : mp.symM, ((Equiv.Perm.sign σ.1 : ℤ) * (Equiv.Perm.sign τ.1 : ℤ)) • mp.L_poly K σ τ
theorem P_col_def (mp : MinorPair) (K : Type*) [CommRing K] (τ : mp.symN) :
    mp.P_col K τ =
      ∑ σ : mp.symM, ((Equiv.Perm.sign σ.1 : ℤ) * (Equiv.Perm.sign τ.1 : ℤ)) •
        mp.L_poly K σ τ := rfl
/-- Double-sum identity `∑ σ ∈ Sym(S_M), P_{σ, ·} = ∑ τ ∈ Sym(S_N), P_{·, τ}`. -/
theorem sum_P_row_eq_sum_P_col (mp : MinorPair) (K : Type*) [CommRing K] :
    ∑ σ : mp.symM, mp.P_row K σ = ∑ τ : mp.symN, mp.P_col K τ := Finset.sum_comm
theorem map_P_row {mp : MinorPair} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (σ : mp.symM) : MvPolynomial.map φ (mp.P_row R σ) = mp.P_row S σ := by
  simp [P_row, zsmul_eq_mul, L_poly]
theorem map_P_col {mp : MinorPair} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (τ : mp.symN) : MvPolynomial.map φ (mp.P_col R τ) = mp.P_col S τ := by
  simp [P_col, zsmul_eq_mul, L_poly]

/-! ### 4. Pseudominor factorization of `P_col` and `P_row` -/

theorem exists_col_phi_eq_actPt_one (mp : MinorPair) (τ : mp.symN) (t : Fin mp.u) :
    ∃ c : ColIdx mp.Q mp.m mp.γ₁,
      phi mp.Q mp.m mp.γ₁ (mp.rowsM t, c) = mp.actPt 1 τ (mp.embM t) := by
  have hmem : mp.actPt 1 τ (mp.embM t) ∈ Set.range (phi mp.Q mp.m mp.γ₁) := by
    rw [mem_range_phi_iff, mp.hγ₁, ite_eq_left rfl, actPt_page]
    exact mp.tgt_page_of_mem_S_M (mp.embM_mem t)
  obtain ⟨⟨r, c⟩, hrc⟩ := hmem
  have hr : r = mp.rowsM t := by
    have h1 : (phi mp.Q mp.m mp.γ₁ (r, c)).row.val =
        (phi mp.Q mp.m mp.γ₁ (mp.rowsM t, mp.colsM t)).row.val := by
      rw [hrc, actPt_row_val, OneMemClass.coe_one, Equiv.Perm.one_apply, mp.pt_embM]
    rw [phi_sink mp.Q mp.m mp.hγ₁, phi_sink mp.Q mp.m mp.hγ₁, phiSink_row_val,
      phiSink_row_val] at h1
    exact (rowIdxSinkIso mp.Q mp.m mp.hγ₁).injective (Fin.ext h1)
  exact ⟨c, hr ▸ hrc⟩

/-- Column tuple `b₁, ..., bᵤ` in `A_{γ₁}` determined by `φ_{γ₁}(rowsM t, bₜ) = (1, τ) p_{iₜ}`. -/
noncomputable def colsTau (mp : MinorPair) (τ : mp.symN) (t : Fin mp.u) : ColIdx mp.Q mp.m mp.γ₁ :=
  (mp.exists_col_phi_eq_actPt_one τ t).choose
theorem phi_rowsM_colsTau (mp : MinorPair) (τ : mp.symN) (t : Fin mp.u) :
    phi mp.Q mp.m mp.γ₁ (mp.rowsM t, mp.colsTau τ t) = mp.actPt 1 τ (mp.embM t) :=
  (mp.exists_col_phi_eq_actPt_one τ t).choose_spec
theorem colsTau_eq_iff (mp : MinorPair) (τ : mp.symN) (t : Fin mp.u)
    (c : ColIdx mp.Q mp.m mp.γ₁) :
    mp.colsTau τ t = c ↔ phi mp.Q mp.m mp.γ₁ (mp.rowsM t, c) = mp.actPt 1 τ (mp.embM t) :=
  ⟨fun h ↦ h ▸ mp.phi_rowsM_colsTau τ t, fun hc ↦
    (Prod.ext_iff.mp (phi_injective mp.Q mp.m mp.γ₁ ((mp.phi_rowsM_colsTau τ t).trans hc.symm))).2⟩
@[simp] theorem colsTau_one (mp : MinorPair) : mp.colsTau 1 = mp.colsM := by
  ext t; rw [colsTau_eq_iff, actPt_one_one, mp.pt_embM]

theorem phi_rowsM_perm_colsTau (mp : MinorPair) (π : Equiv.Perm (Fin mp.u)) (τ : mp.symN)
    (t : Fin mp.u) : phi mp.Q mp.m mp.γ₁ (mp.rowsM (π t), mp.colsTau τ t) =
      mp.actPt (mp.permEquivSymM π) τ (mp.embM t) := by
  have h1 := mp.phi_rowsM_colsTau τ t; have h2 := mp.pt_embM (π t)
  rw [phi_sink mp.Q mp.m mp.hγ₁] at h1 h2 ⊢
  refine LatticePoint.ext_val
    (by
      rw [phiSink_page]
      simpa [phiSink_page] using congrArg LatticePoint.page h1) ?_
    (by
      rw [phiSink_col_val]
      simpa [phiSink_col_val] using congrArg (fun x ↦ x.col.val) h1)
  rw [phiSink_row_val, actPt_row_val, mp.permEquivSymM_apply_embM]
  simpa [phiSink_row_val] using (congrArg (fun x ↦ x.row.val) h2).symm

theorem exists_row_phi_eq_actPt_one (mp : MinorPair) (σ : mp.symM) (t : Fin mp.v) :
    ∃ r : RowIdx mp.Q mp.m mp.γ₂,
      phi mp.Q mp.m mp.γ₂ (r, mp.colsN t) = mp.actPt σ 1 (mp.embN t) := by
  have hmem : mp.actPt σ 1 (mp.embN t) ∈ Set.range (phi mp.Q mp.m mp.γ₂) := by
    rw [mem_range_phi_iff, mp.hγ₂, ite_eq_right Bool.false_ne_true, actPt_page]
    exact mp.src_page_of_mem_S_N (mp.embN_mem t)
  obtain ⟨⟨r, c⟩, hrc⟩ := hmem
  have hc : c = mp.colsN t := by
    have h1 : (phi mp.Q mp.m mp.γ₂ (r, c)).col.val =
        (phi mp.Q mp.m mp.γ₂ (mp.rowsN t, mp.colsN t)).col.val := by
      rw [hrc, actPt_col_val, OneMemClass.coe_one, Equiv.Perm.one_apply, mp.pt_embN]
    rw [phi_source mp.Q mp.m mp.hγ₂, phi_source mp.Q mp.m mp.hγ₂, phiSource_col_val,
      phiSource_col_val] at h1
    exact (colIdxSourceIso mp.Q mp.m mp.hγ₂).injective (Fin.ext h1)
  exact ⟨r, hc ▸ hrc⟩

/-- Row tuple `a₁, ..., aᵥ` in `A_{γ₂}` determined by `φ_{γ₂}(aₜ, colsN t) = (σ, 1) p_{jₜ}`. -/
noncomputable def rowsSigma (mp : MinorPair) (σ : mp.symM) (t : Fin mp.v) :
    RowIdx mp.Q mp.m mp.γ₂ :=
  (mp.exists_row_phi_eq_actPt_one σ t).choose
theorem phi_rowsSigma_colsN (mp : MinorPair) (σ : mp.symM) (t : Fin mp.v) :
    phi mp.Q mp.m mp.γ₂ (mp.rowsSigma σ t, mp.colsN t) = mp.actPt σ 1 (mp.embN t) :=
  (mp.exists_row_phi_eq_actPt_one σ t).choose_spec
theorem rowsSigma_eq_iff (mp : MinorPair) (σ : mp.symM) (t : Fin mp.v)
    (r : RowIdx mp.Q mp.m mp.γ₂) :
    mp.rowsSigma σ t = r ↔ phi mp.Q mp.m mp.γ₂ (r, mp.colsN t) = mp.actPt σ 1 (mp.embN t) :=
  ⟨fun h ↦ h ▸ mp.phi_rowsSigma_colsN σ t, fun hr ↦
    (Prod.ext_iff.mp
      (phi_injective mp.Q mp.m mp.γ₂ ((mp.phi_rowsSigma_colsN σ t).trans hr.symm))).1⟩
@[simp] theorem rowsSigma_one (mp : MinorPair) : mp.rowsSigma 1 = mp.rowsN := by
  ext t; rw [rowsSigma_eq_iff, actPt_one_one, mp.pt_embN]

theorem phi_rowsSigma_colsN_perm (mp : MinorPair) (σ : mp.symM) (π : Equiv.Perm (Fin mp.v))
    (t : Fin mp.v) : phi mp.Q mp.m mp.γ₂ (mp.rowsSigma σ t, mp.colsN (π t)) =
      mp.actPt σ (mp.permEquivSymN π) (mp.embN t) := by
  have h1 := mp.phi_rowsSigma_colsN σ t; have h2 := mp.pt_embN (π t)
  rw [phi_source mp.Q mp.m mp.hγ₂] at h1 h2 ⊢
  refine LatticePoint.ext_val
    (by
      rw [phiSource_page]
      simpa [phiSource_page] using congrArg LatticePoint.page h1)
    (by
      rw [phiSource_row_val]
      simpa [phiSource_row_val] using congrArg (fun x ↦ x.row.val) h1) ?_
  rw [phiSource_col_val, actPt_col_val, mp.permEquivSymN_apply_embN]
  simpa [phiSource_col_val] using (congrArg (fun x ↦ x.col.val) h2).symm

private theorem univ_eq_union_sdiff {l : ℕ} {A B : Finset (Fin l)} (hAB : A ∪ B = Finset.univ) :
    (Finset.univ : Finset (Fin l)) = A ∪ (B \ A) := by
  ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_iff]
  exact if hi : i ∈ A then Or.inl hi else
    (Finset.mem_union.mp (hAB ▸ Finset.mem_univ i)).elim
      (fun h ↦ (hi h).elim) (fun h ↦ Or.inr ⟨h, hi⟩)

/-- Pseudominor factorization of `P_{·, τ}` as a sign times the exterior monomial product times a
`u × u` pseudominor of `A_{γ₁}`. -/
theorem P_col_eq (mp : MinorPair) (K : Type*) [CommRing K] (τ : mp.symN) :
    mp.P_col K τ =
      (Equiv.Perm.sign τ.1 : ℤ) • ((∏ k ∈ mp.S_N \ mp.S_M, MvPolynomial.X (mp.actPt 1 τ k)) *
        pseudoMinor mp.Q mp.m K mp.γ₁ mp.rowsM (mp.colsTau τ)) := by
  rw [P_col, ← Equiv.sum_comp mp.permEquivSymM.toEquiv, pseudoMinor_eq_det, Matrix.det_apply,
    Finset.mul_sum, Finset.smul_sum]
  have himg : mp.S_M = Finset.univ.image mp.embM := by
    ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨mp.exists_embM_eq, fun ⟨t, ht⟩ ↦ ht ▸ mp.embM_mem t⟩
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  change ((Equiv.Perm.sign (mp.permEquivSymM π).1 : ℤ) * (Equiv.Perm.sign τ.1 : ℤ)) •
    mp.L_poly K (mp.permEquivSymM π) τ = _
  rw [mp.sign_permEquivSymM π, L_poly]
  have hprod : ∏ i : Fin mp.l, MvPolynomial.X (mp.actPt (mp.permEquivSymM π) τ i) =
      (∏ k ∈ mp.S_N \ mp.S_M, MvPolynomial.X (mp.actPt 1 τ k)) *
        ∏ t : Fin mp.u, pseudoSubmatrix mp.Q mp.m K mp.γ₁ mp.rowsM (mp.colsTau τ) (π t) t := by
    rw [← Finset.prod_subset (Finset.subset_univ _) (fun _ _ h ↦ (h (Finset.mem_univ _)).elim)]
    nth_rw 1 [univ_eq_union_sdiff mp.S_M_union_S_N]
    rw [Finset.prod_union disjoint_sdiff_self_right, mul_comm]; congr 1
    · refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hfix := (mp.permEquivSymM π).2 k (Finset.mem_sdiff.mp hk).2
      exact congrArg MvPolynomial.X (LatticePoint.ext_val rfl
        (by rw [actPt_row_val, actPt_row_val, hfix, OneMemClass.coe_one, Equiv.Perm.one_apply]) rfl)
    · rw [himg, Finset.prod_image (fun a _ b _ hab ↦ mp.embM.injective hab)]
      exact Finset.prod_congr rfl fun t _ ↦ by rw [pseudoSubmatrix_apply, mp.phi_rowsM_perm_colsTau]
  rw [hprod, Units.smul_def, mul_smul_comm, smul_smul, mul_comm (Equiv.Perm.sign τ.1 : ℤ)]

/-- Pseudominor factorization of `P_{σ, ·}` as a sign times the exterior monomial product times a
`v × v` pseudominor of `A_{γ₂}`. -/
theorem P_row_eq (mp : MinorPair) (K : Type*) [CommRing K] (σ : mp.symM) :
    mp.P_row K σ =
      (Equiv.Perm.sign σ.1 : ℤ) • ((∏ k ∈ mp.S_M \ mp.S_N, MvPolynomial.X (mp.actPt σ 1 k)) *
        pseudoMinor mp.Q mp.m K mp.γ₂ (mp.rowsSigma σ) mp.colsN) := by
  rw [P_row, ← Equiv.sum_comp mp.permEquivSymN.toEquiv, pseudoMinor_eq_det, ← Matrix.det_transpose,
    Matrix.det_apply, Finset.mul_sum, Finset.smul_sum]
  have himg : mp.S_N = Finset.univ.image mp.embN := by
    ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨mp.exists_embN_eq, fun ⟨t, ht⟩ ↦ ht ▸ mp.embN_mem t⟩
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  change ((Equiv.Perm.sign σ.1 : ℤ) * (Equiv.Perm.sign (mp.permEquivSymN π).1 : ℤ)) •
    mp.L_poly K σ (mp.permEquivSymN π) = _
  rw [mp.sign_permEquivSymN π, L_poly]
  have hprod : ∏ i : Fin mp.l, MvPolynomial.X (mp.actPt σ (mp.permEquivSymN π) i) =
      (∏ k ∈ mp.S_M \ mp.S_N, MvPolynomial.X (mp.actPt σ 1 k)) *
        ∏ t : Fin mp.v,
          (pseudoSubmatrix mp.Q mp.m K mp.γ₂ (mp.rowsSigma σ) mp.colsN)ᵀ (π t) t := by
    rw [← Finset.prod_subset (Finset.subset_univ _) (fun _ _ h ↦ (h (Finset.mem_univ _)).elim)]
    nth_rw 1 [univ_eq_union_sdiff (Finset.union_comm mp.S_M mp.S_N ▸ mp.S_M_union_S_N)]
    rw [Finset.prod_union disjoint_sdiff_self_right, mul_comm]; congr 1
    · refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hfix := (mp.permEquivSymN π).2 k (Finset.mem_sdiff.mp hk).2
      exact congrArg MvPolynomial.X (LatticePoint.ext_val rfl rfl
        (by rw [actPt_col_val, actPt_col_val, hfix, OneMemClass.coe_one, Equiv.Perm.one_apply]))
    · rw [himg, Finset.prod_image (fun a _ b _ hab ↦ mp.embN.injective hab)]
      exact Finset.prod_congr rfl fun t _ ↦ by
        rw [Matrix.transpose_apply, pseudoSubmatrix_apply, mp.phi_rowsSigma_colsN_perm]
  rw [hprod, Units.smul_def, mul_smul_comm, smul_smul]

theorem P_col_one (mp : MinorPair) (K : Type*) [CommRing K] :
    mp.P_col K 1 = (∏ k ∈ mp.S_N \ mp.S_M, MvPolynomial.X (mp.pt k)) * mp.minorM K := by
  rw [mp.P_col_eq K 1]; simp [minorM]
theorem P_row_one (mp : MinorPair) (K : Type*) [CommRing K] :
    mp.P_row K 1 = (∏ k ∈ mp.S_M \ mp.S_N, MvPolynomial.X (mp.pt k)) * mp.minorN K := by
  rw [mp.P_row_eq K 1]; simp [minorN]

private theorem lcmExp_sub_diagExp {mp : MinorPair} {γ : Fin mp.Q.numVertices} {k : ℕ}
    {rows : Fin k → RowIdx mp.Q mp.m γ} {cols : Fin k → ColIdx mp.Q mp.m γ}
    {A B : Finset (Fin mp.l)} (hAB : A ∪ B = Finset.univ) (emb : Fin k ↪o Fin mp.l)
    (himg : A = Finset.univ.image emb)
    (hpt : ∀ t, mp.pt (emb t) = phi mp.Q mp.m γ (rows t, cols t)) :
    mp.lcmExp - diagExp mp.Q mp.m γ rows cols = ∑ j ∈ B \ A, Finsupp.single (mp.pt j) 1 := by
  classical
  have hdiag : diagExp mp.Q mp.m γ rows cols = ∑ j ∈ A, Finsupp.single (mp.pt j) 1 := by
    rw [diagExp_eq_sum, himg, Finset.sum_image (fun a _ b _ hab ↦ emb.injective hab)]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [hpt]
  rw [lcmExp_def, univ_eq_union_sdiff hAB, Finset.sum_union disjoint_sdiff_self_right,
    hdiag, add_tsub_cancel_left]

theorem P_col_one_sub_P_row_one (mp : MinorPair) (K : Type*) [CommRing K] :
    mp.P_col K 1 - mp.P_row K 1 = (lexOrder mp.ord).sPolynomial (mp.minorM K) (mp.minorN K) := by
  nontriviality K
  have himgM : mp.S_M = Finset.univ.image mp.embM := by
    ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨mp.exists_embM_eq, fun ⟨t, ht⟩ ↦ ht ▸ mp.embM_mem t⟩
  have himgN : mp.S_N = Finset.univ.image mp.embN := by
    ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨mp.exists_embN_eq, fun ⟨t, ht⟩ ↦ ht ▸ mp.embN_mem t⟩
  rw [MonomialOrder.sPolynomial_def, minorM, minorN,
    degree_pseudoMinor K (isConsistentOrder_iff.mp mp.hord mp.γ₁) mp.hrowsM mp.hcolsM,
    degree_pseudoMinor K (isConsistentOrder_iff.mp mp.hord mp.γ₂) mp.hrowsN mp.hcolsN,
    leadingCoeff_pseudoMinor K (isConsistentOrder_iff.mp mp.hord mp.γ₁) mp.hrowsM mp.hcolsM,
    leadingCoeff_pseudoMinor K (isConsistentOrder_iff.mp mp.hord mp.γ₂) mp.hrowsN mp.hcolsN,
    mp.lcm_exp, ← lcmExp_def, lcmExp_sub_diagExp mp.S_M_union_S_N mp.embM himgM mp.pt_embM,
    lcmExp_sub_diagExp (Finset.union_comm mp.S_M mp.S_N ▸ mp.S_M_union_S_N)
      mp.embN himgN mp.pt_embN,
    mp.P_col_one K, mp.P_row_one K, minorM, minorN]
  congr 1 <;> rw [monomial_sum_one] <;> exact congrArg (· * _) (Finset.prod_congr rfl fun _ _ ↦ rfl)

theorem P_col_eq_zero_of_not_injective (mp : MinorPair) (K : Type*) [CommRing K] (τ : mp.symN)
    (h : ¬ Function.Injective (mp.colsTau τ)) : mp.P_col K τ = 0 := by
  rw [mp.P_col_eq K τ, pseudoMinor_eq_zero_of_isTrivial mp.Q mp.m K
    ((isTrivialPseudoMinor_iff _ _).mpr (Or.inr h)), mul_zero, smul_zero]
theorem P_row_eq_zero_of_not_injective (mp : MinorPair) (K : Type*) [CommRing K] (σ : mp.symM)
    (h : ¬ Function.Injective (mp.rowsSigma σ)) : mp.P_row K σ = 0 := by
  rw [mp.P_row_eq K σ, pseudoMinor_eq_zero_of_isTrivial mp.Q mp.m K
    ((isTrivialPseudoMinor_iff _ _).mpr (Or.inl h)), mul_zero, smul_zero]

private theorem smul_prod_X_mul_minor {ι σ K : Type*} [CommRing K] (s : Finset ι) (g : ι → σ)
    (e₁ e₂ : ℤˣ) (P : MvPolynomial σ K) :
    (e₁ : ℤ) • ((∏ k ∈ s, MvPolynomial.X (g k)) * ((e₂ : ℤ) • P)) =
      monomial (∑ k ∈ s, Finsupp.single (g k) 1) ((e₁ * e₂ : ℤˣ) : K) * P := by
  have hp : (∏ k ∈ s, (MvPolynomial.X (g k) : MvPolynomial σ K)) =
      monomial (∑ k ∈ s, Finsupp.single (g k) 1) (1 : K) := by
    rw [monomial_sum_one]; exact Finset.prod_congr rfl fun _ _ ↦ rfl
  have hc : ∀ z : ℤ, (z : MvPolynomial σ K) = MvPolynomial.C (z : K) :=
    fun z ↦ (map_intCast (MvPolynomial.C : K →+* MvPolynomial σ K) z).symm
  rw [hp, Units.val_mul, Int.cast_mul, zsmul_eq_mul, zsmul_eq_mul, hc e₁, hc e₂,
    ← mul_one ((e₁ : K) * (e₂ : K)), ← C_mul_monomial, map_mul]
  ring

private theorem minor_mul_monomial_ne_zero {Q : BipartiteQuiver} {m : Fin Q.numVertices → ℕ}
    (K : Type*) [CommRing K] [Nontrivial K] {γ : Fin Q.numVertices} {u : ℕ}
    {rows : Fin u → RowIdx Q m γ} {cols : Fin u → ColIdx Q m γ}
    (hrows : StrictMono rows) (hcols : StrictMono cols) (α : LatticePoint Q m →₀ ℕ) (ε : ℤˣ) :
    monomial α (ε : K) * pseudoMinor Q m K γ rows cols ≠ 0 := by
  intro h0; have hcoeff := congrArg (fun f ↦ f.coeff (α + diagExp Q m γ rows cols)) h0
  rw [coeff_monomial_mul, AddMonoidAlgebra.coeff_zero] at hcoeff
  have hc1 : (pseudoMinor Q m K γ rows cols).coeff (diagExp Q m γ rows cols) = 1 := by
    rw [← degree_pseudoMinor K (isConsistentOrder_canonicalOrder Q m γ) hrows hcols]
    exact leadingCoeff_pseudoMinor K (isConsistentOrder_canonicalOrder Q m γ) hrows hcols
  rw [hc1, mul_one] at hcoeff
  exact (Units.isUnit (Units.map (Int.castRingHom K).toMonoidHom ε)).ne_zero hcoeff

theorem P_col_eq_zero_or_monomial_mul_minor (mp : MinorPair) (K : Type*) [CommRing K]
    (τ : mp.symN) :
    mp.P_col K τ = 0 ∨
      ∃ (α : LatticePoint mp.Q mp.m →₀ ℕ) (ε : ℤˣ) (P : MvPolynomial (LatticePoint mp.Q mp.m) K),
        P ∈ minorSet mp.Q mp.m K mp.γ₁ mp.u ∧ mp.P_col K τ = monomial α (ε : K) * P := by
  by_cases hinj : Function.Injective (mp.colsTau τ)
  · right; obtain ⟨rows', cols', ε, hr', hc', hmin⟩ :=
      exists_strictMono_pseudoMinor_eq mp.Q mp.m K mp.hrowsM.injective hinj
    exact ⟨∑ k ∈ mp.S_N \ mp.S_M, Finsupp.single (mp.actPt 1 τ k) 1, Equiv.Perm.sign τ.1 * ε,
      pseudoMinor mp.Q mp.m K mp.γ₁ rows' cols', ⟨rows', cols', hr', hc', rfl⟩,
      by rw [mp.P_col_eq K τ, hmin]; exact smul_prod_X_mul_minor _ _ _ _ _⟩
  · exact Or.inl (mp.P_col_eq_zero_of_not_injective K τ hinj)

theorem P_row_eq_zero_or_monomial_mul_minor (mp : MinorPair) (K : Type*) [CommRing K]
    (σ : mp.symM) :
    mp.P_row K σ = 0 ∨
      ∃ (α : LatticePoint mp.Q mp.m →₀ ℕ) (ε : ℤˣ) (P : MvPolynomial (LatticePoint mp.Q mp.m) K),
        P ∈ minorSet mp.Q mp.m K mp.γ₂ mp.v ∧ mp.P_row K σ = monomial α (ε : K) * P := by
  by_cases hinj : Function.Injective (mp.rowsSigma σ)
  · right; obtain ⟨rows', cols', ε, hr', hc', hmin⟩ :=
      exists_strictMono_pseudoMinor_eq mp.Q mp.m K hinj mp.hcolsN.injective
    exact ⟨∑ k ∈ mp.S_M \ mp.S_N, Finsupp.single (mp.actPt σ 1 k) 1, Equiv.Perm.sign σ.1 * ε,
      pseudoMinor mp.Q mp.m K mp.γ₂ rows' cols', ⟨rows', cols', hr', hc', rfl⟩,
      by rw [mp.P_row_eq K σ, hmin]; exact smul_prod_X_mul_minor _ _ _ _ _⟩
  · exact Or.inl (mp.P_row_eq_zero_of_not_injective K σ hinj)

theorem P_col_ne_zero_iff (mp : MinorPair) (K : Type*) [CommRing K] [Nontrivial K] (τ : mp.symN) :
    mp.P_col K τ ≠ 0 ↔ Function.Injective (mp.colsTau τ) := by
  refine ⟨fun hne ↦ by by_contra hinj; exact hne (mp.P_col_eq_zero_of_not_injective K τ hinj),
    fun hinj ↦ ?_⟩
  obtain ⟨rows', cols', ε, hr', hc', hmin⟩ :=
    exists_strictMono_pseudoMinor_eq mp.Q mp.m K mp.hrowsM.injective hinj
  rw [mp.P_col_eq K τ, hmin, smul_prod_X_mul_minor]; exact minor_mul_monomial_ne_zero K hr' hc' _ _

theorem P_row_ne_zero_iff (mp : MinorPair) (K : Type*) [CommRing K] [Nontrivial K] (σ : mp.symM) :
    mp.P_row K σ ≠ 0 ↔ Function.Injective (mp.rowsSigma σ) := by
  refine ⟨fun hne ↦ by by_contra hinj; exact hne (mp.P_row_eq_zero_of_not_injective K σ hinj),
    fun hinj ↦ ?_⟩
  obtain ⟨rows', cols', ε, hr', hc', hmin⟩ :=
    exists_strictMono_pseudoMinor_eq mp.Q mp.m K hinj mp.hcolsN.injective
  rw [mp.P_row_eq K σ, hmin, smul_prod_X_mul_minor]; exact minor_mul_monomial_ne_zero K hr' hc' _ _


end MinorPair

end Papers.arxiv_2305_01724
