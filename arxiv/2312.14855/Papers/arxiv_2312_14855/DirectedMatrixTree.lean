module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Doyon, Friedrich Hübner, Takato
   Yoshimura, "Generalised $T\bar{T}$-deformations of classical free particles",
   arXiv:2312.14855 (v1), https://arxiv.org/abs/2312.14855. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.Directed
public import PaperLib.Combinatorics.MatrixTree.DirectedLaplacian

import PaperLib.Combinatorics.MatrixTree.ConeGraph

/-!
# Multi-Root Directed Matrix-Tree Theorem (Appendix A)

This module formalizes Appendix A (Theorem A.1) of Doyon–Hübner–Yoshimura
(`arXiv:2312.14855v1`), connecting the principal `(α | α)` minor of an outgoing Laplacian
matrix `outLapMatrix K` to the weighted sum over `α`-rooted in-arborescence forests
(`IsInArborescenceForest` and `RootedInForest`), together with the `Fin 2` asymmetric
counterexample showing that the formula requires in-arborescences rather than out-arborescences.

## Main declarations

- `outLapMatrix`, `sum_row_outLapMatrix`, `det_outLapMatrix_eq_zero`
- `completeDigraph`, `outLapMatrix_eq_outLaplacianMatrix`
- `IsInArborescenceForest`, `inForestWeight`, `RootedInForest`, `rootedInForestEquivChoice`
- `collapsedForestDigraph`, `collapsedEdgeWeight`, `RootedInForest.toCollapsedArborescence`,
  `rootedInForestEquivInArborescence`, `prod_rootedInForestEquivInArborescence`,
  `det_submatrix_outLapMatrix_eq_collapsed_arborescenceWeightSum`
- `det_submatrix_outLapMatrix_eq_sum_inForest`, `det_submatrix_outLapMatrix_eq_sum_rootedInForest`
- `IsOutArborescenceForest`, `appendix_directed_matrix_tree_out_counterexample`

## Source correspondence

- `main.tex`, Appendix A, lines 1527–1545.

## Formalization notes

- Appendix A, Theorem A.1 (`arXiv:2312.14855v1`, lines 1530–1540): `outLapMatrix K` has rows
  summing to zero, so for general asymmetric `K`, its `(α | α)` minor equals the sum over
  `α`-rooted *in-arborescence* forests (`RootedInForest`), not out-arborescences
  (`IsOutArborescenceForest`), as witnessed by `appendix_directed_matrix_tree_out_counterexample`.
-/

public section

open scoped BigOperators Matrix
open SimpleGraph

namespace Papers.arxiv_2312_14855

section DirectedMatrixTree

variable {V R : Type*}

/-- Outgoing Laplacian matrix `L_{ij} = δ_{ij} ∑_{k ≠ i} K_{ik} - (1 - δ_{ij}) K_{ij}` of a
weight matrix `K : Matrix V V R`. -/
@[expose] def outLapMatrix [Fintype V] [DecidableEq V] [CommRing R] (K : Matrix V V R) :
    Matrix V V R :=
  Matrix.of fun i j ↦ if i = j then ∑ k ∈ Finset.univ.erase i, K i k else -K i j

/-- Definitional formula for `outLapMatrix`. -/
theorem outLapMatrix_def [Fintype V] [DecidableEq V] [CommRing R] (K : Matrix V V R) :
    outLapMatrix K =
      Matrix.of fun i j ↦ if i = j then ∑ k ∈ Finset.univ.erase i, K i k else -K i j :=
  rfl

@[simp, grind =]
theorem outLapMatrix_apply_same [Fintype V] [DecidableEq V] [CommRing R] (K : Matrix V V R)
    (i : V) : outLapMatrix K i i = ∑ k ∈ Finset.univ.erase i, K i k := by
  simp [outLapMatrix]

@[simp, grind =]
theorem outLapMatrix_apply_ne [Fintype V] [DecidableEq V] [CommRing R] (K : Matrix V V R)
    {i j : V} (hij : i ≠ j) : outLapMatrix K i j = -K i j := by
  simp [outLapMatrix, hij]

/-- Every row of `outLapMatrix K` sums to `0`. -/
theorem sum_row_outLapMatrix [Fintype V] [DecidableEq V] [CommRing R] (K : Matrix V V R)
    (i : V) : ∑ j : V, outLapMatrix K i j = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), outLapMatrix_apply_same]
  have hoff : ∑ j ∈ Finset.univ.erase i, outLapMatrix K i j =
      ∑ j ∈ Finset.univ.erase i, -K i j :=
    Finset.sum_congr rfl fun j hj ↦ outLapMatrix_apply_ne K (Finset.ne_of_mem_erase hj).symm
  rw [hoff, Finset.sum_neg_distrib, add_neg_cancel]

/-- On a nonempty finite vertex type, `(outLapMatrix K).det = 0`. -/
theorem det_outLapMatrix_eq_zero [Fintype V] [DecidableEq V] [CommRing R] [Nonempty V]
    (K : Matrix V V R) : (outLapMatrix K).det = 0 := by
  obtain ⟨u₀⟩ := ‹Nonempty V›
  have hdet := Matrix.det_updateCol_sum (outLapMatrix K) u₀ (fun _ ↦ (1 : R))
  have hzero : Matrix.updateCol (outLapMatrix K) u₀
      (fun k ↦ ∑ i : V, (1 : R) • outLapMatrix K k i) =
      Matrix.updateCol (outLapMatrix K) u₀ 0 := by
    ext i j
    by_cases hj : j = u₀
    · subst hj
      simp only [Matrix.updateCol_self, Pi.zero_apply, one_smul]
      exact sum_row_outLapMatrix K i
    · simp [hj]
  rw [hzero, Matrix.det_eq_zero_of_column_eq_zero u₀ (fun _ ↦ by simp)] at hdet
  simpa using hdet.symm

/-- A parent-target choice `f : {v : V // v ∉ α} → V` defines an `α`-rooted in-arborescence
forest if every `u ∉ α` reaches some root `r ∈ α` in finitely many steps along `f`. -/
@[expose] def IsInArborescenceForest (α : Finset V) (f : {v : V // v ∉ α} → V) : Prop :=
  ∀ u : {v : V // v ∉ α},
    ∃ r ∈ α, Relation.ReflTransGen (fun x y ↦ ∃ hx : x ∉ α, f ⟨x, hx⟩ = y) u.1 r

/-- Classical decidability instance for `IsInArborescenceForest α`. -/
noncomputable scoped instance instDecidablePredIsInArborescenceForest (α : Finset V) :
    DecidablePred (IsInArborescenceForest α) :=
  Classical.decPred _

/-- Definitional expansion of `IsInArborescenceForest`. -/
theorem isInArborescenceForest_def (α : Finset V) (f : {v : V // v ∉ α} → V) :
    IsInArborescenceForest α f ↔
      ∀ u : {v : V // v ∉ α},
        ∃ r ∈ α, Relation.ReflTransGen (fun x y ↦ ∃ hx : x ∉ α, f ⟨x, hx⟩ = y) u.1 r :=
  Iff.rfl

/-- Weight product of an outgoing choice `f : {v : V // v ∉ α} → V`. -/
@[expose] def inForestWeight [Fintype V] [DecidableEq V] [CommRing R] (K : Matrix V V R)
    (α : Finset V) (f : {v : V // v ∉ α} → V) : R :=
  ∏ u : {v : V // v ∉ α}, K u.1 (f u)

/-- Definitional expansion of `inForestWeight`. -/
theorem inForestWeight_def [Fintype V] [DecidableEq V] [CommRing R] (K : Matrix V V R)
    (α : Finset V) (f : {v : V // v ∉ α} → V) :
    inForestWeight K α f = ∏ u : {v : V // v ∉ α}, K u.1 (f u) :=
  rfl

/-- An explicit directed edge-set `α`-rooted in-arborescence forest on `V`: roots in `α` have no
outgoing edges, every non-root `u ∉ α` has a unique outgoing edge `(u, v)`, and every vertex
reaches `α` along directed edges in `edges`. -/
@[ext]
structure RootedInForest (V : Type*) (α : Finset V) where
  /-- Directed edge set `edges ⊆ V × V`. -/
  edges : Finset (V × V)
  /-- Roots in `α` have no outgoing edges. -/
  src_notMem : ∀ e ∈ edges, e.1 ∉ α
  /-- Every non-root vertex has a unique outgoing edge. -/
  unique_out : ∀ u, u ∉ α → ∃! e ∈ edges, e.1 = u
  /-- Every vertex reaches some root in `α` along `edges`. -/
  reaches : ∀ u : V, ∃ r ∈ α, Relation.ReflTransGen (fun x y ↦ (x, y) ∈ edges) u r

noncomputable instance instFintypeRootedInForest [Fintype V] (α : Finset V) :
    Fintype (RootedInForest V α) := by
  classical
  have : Finite (RootedInForest V α) :=
    Finite.of_injective RootedInForest.edges (fun _ _ h ↦ RootedInForest.ext h)
  exact Fintype.ofFinite _

/-- Bijection between explicit `RootedInForest V α` structures and `IsInArborescenceForest α`
target maps `f : {v : V // v ∉ α} → V`. -/
noncomputable def rootedInForestEquivChoice [Fintype V] [DecidableEq V] (α : Finset V) :
    RootedInForest V α ≃ {f : {v : V // v ∉ α} → V // IsInArborescenceForest α f} := by
  classical
  refine
    { toFun := fun F ↦
        ⟨fun u ↦ (Classical.choose (F.unique_out u.1 u.2).exists).2, fun u ↦ ?_⟩
      invFun := fun f ↦
        ⟨Finset.univ.image (fun u : {v : V // v ∉ α} ↦ (u.1, f.1 u)), ?_, ?_, ?_⟩
      left_inv := fun F ↦ RootedInForest.ext ?_
      right_inv := fun f ↦ Subtype.ext ?_ }
  · obtain ⟨r, hr, hreach⟩ := F.reaches u.1
    have hlift : ∀ x y : V, Relation.ReflTransGen (fun p q ↦ (p, q) ∈ F.edges) x y →
        Relation.ReflTransGen
          (fun p q ↦ ∃ hp : p ∉ α, (Classical.choose (F.unique_out p hp).exists).2 = q) x y := by
      intro x y h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        have hb : b ∉ α := F.src_notMem (b, c) hbc
        have heq : Classical.choose (F.unique_out b hb).exists = (b, c) :=
          (F.unique_out b hb).unique (Classical.choose_spec (F.unique_out b hb).exists) ⟨hbc, rfl⟩
        exact ih.tail ⟨hb, by rw [heq]⟩
    exact ⟨r, hr, hlift u.1 r hreach⟩
  · intro e he
    rcases Finset.mem_image.mp he with ⟨u, -, rfl⟩
    exact u.2
  · intro u hu
    refine ⟨(u, f.1 ⟨u, hu⟩), ⟨Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_univ _, rfl⟩, rfl⟩, ?_⟩
    rintro ⟨a, b⟩ ⟨hab, ha⟩
    rcases Finset.mem_image.mp hab with ⟨w, -, hw⟩
    obtain ⟨hw1, hw2⟩ := Prod.mk.inj hw
    have hw' : w = ⟨u, hu⟩ := Subtype.ext (hw1.trans ha)
    subst hw'
    exact Prod.ext ha hw2.symm
  · intro u
    by_cases hu : u ∈ α
    · exact ⟨u, hu, Relation.ReflTransGen.refl⟩
    · obtain ⟨r, hr, hreach⟩ := f.2 ⟨u, hu⟩
      have hlift : ∀ x y : V,
          Relation.ReflTransGen (fun p q ↦ ∃ hp : p ∉ α, f.1 ⟨p, hp⟩ = q) x y →
          Relation.ReflTransGen
            (fun p q ↦ (p, q) ∈ Finset.univ.image (fun v : {z : V // z ∉ α} ↦ (v.1, f.1 v))) x
            y := by
        intro x y h
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | @tail b c _ hbc ih =>
          obtain ⟨hb, rfl⟩ := hbc
          exact ih.tail (Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_univ _, rfl⟩)
      exact ⟨r, hr, hlift u r hreach⟩
  · ext ⟨a, b⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, hu⟩
      have hspec := Classical.choose_spec (F.unique_out u.1 u.2).exists
      have hpair : (u.1, (Classical.choose (F.unique_out u.1 u.2).exists).2) =
          Classical.choose (F.unique_out u.1 u.2).exists :=
        Prod.ext hspec.2.symm rfl
      rw [← hu, hpair]
      exact hspec.1
    · intro hab
      have ha : a ∉ α := F.src_notMem (a, b) hab
      refine ⟨⟨a, ha⟩, ?_⟩
      have heq : Classical.choose (F.unique_out a ha).exists = (a, b) :=
        (F.unique_out a ha).unique (Classical.choose_spec (F.unique_out a ha).exists) ⟨hab, rfl⟩
      rw [heq]
  · ext u
    have hmem : (u.1, f.1 u) ∈ Finset.univ.image (fun v : {x : V // x ∉ α} ↦ (v.1, f.1 v)) :=
      Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
    have hspec := Classical.choose_spec (show ∃ e ∈
      Finset.univ.image (fun v : {x : V // x ∉ α} ↦ (v.1, f.1 v)), e.1 = u.1 from
      ⟨(u.1, f.1 u), hmem, rfl⟩)
    rcases Finset.mem_image.mp hspec.1 with ⟨v, -, hv⟩
    have hv1 : v = u := Subtype.ext ((congrArg Prod.fst hv).trans hspec.2)
    subst hv1
    exact congrArg Prod.snd hv.symm

private def auxDirectedGraph [DecidableEq V] (α : Finset V) :
    DirectedMultigraph (Option {v : V // v ∉ α}) ({u : V // u ∉ α} × V) where
  src e := some e.1
  tgt e := if h : e.2 ∈ α then none else some ⟨e.2, h⟩

private lemma aux_outEdges_some [Fintype V] [DecidableEq V] (α : Finset V)
    (u : {v : V // v ∉ α}) :
    (auxDirectedGraph α).outEdges (some u) =
      Finset.univ.filter (fun e : {x : V // x ∉ α} × V ↦ e.1 = u) := by
  ext e
  simp [auxDirectedGraph]

private lemma outLaplacianMatrix_auxDirectedGraph [Fintype V] [DecidableEq V] [CommRing R]
    (K : Matrix V V R) (α : Finset V) :
    ((auxDirectedGraph α).outLaplacianMatrix (fun e ↦ K e.1.1 e.2)).submatrix
      (fun x : {y : Option {v : V // v ∉ α} // y ≠ none} ↦ x.1)
      (fun x : {y : Option {v : V // v ∉ α} // y ≠ none} ↦ x.1) =
    ((outLapMatrix K).submatrix (Subtype.val : {v : V // v ∉ α} → V) Subtype.val).submatrix
      (someEquivNeNone {v : V // v ∉ α}).symm (someEquivNeNone {v : V // v ∉ α}).symm := by
  ext x y
  obtain ⟨ux, rfl⟩ : ∃ ux : {v : V // v ∉ α}, x = someEquivNeNone _ ux :=
    ⟨(someEquivNeNone _).symm x, ((someEquivNeNone _).apply_symm_apply x).symm⟩
  obtain ⟨vy, rfl⟩ : ∃ vy : {v : V // v ∉ α}, y = someEquivNeNone _ vy :=
    ⟨(someEquivNeNone _).symm y, ((someEquivNeNone _).apply_symm_apply y).symm⟩
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, someEquivNeNone_apply, someEquivNeNone_apply]
  change (auxDirectedGraph α).outLaplacianMatrix (fun e ↦ K e.1.1 e.2) (some ux) (some vy) =
    outLapMatrix K ux.1 vy.1
  rw [DirectedMultigraph.outLaplacianMatrix_apply, aux_outEdges_some]
  have hsum_all : (∑ e ∈ Finset.univ.filter (fun e : {x : V // x ∉ α} × V ↦ e.1 = ux),
      K e.1.1 e.2) = ∑ k : V, K ux.1 k :=
    Finset.sum_bij (fun e _ ↦ e.2) (fun _ _ ↦ Finset.mem_univ _)
      (fun e₁ he₁ e₂ he₂ heq ↦ Prod.ext
        ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm) heq)
      (fun k _ ↦ ⟨(ux, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      (fun e he ↦ by rw [(Finset.mem_filter.mp he).2])
  have hsum_tgt : (∑ e ∈ (Finset.univ.filter (fun e : {x : V // x ∉ α} × V ↦ e.1 = ux)).filter
      (fun e ↦ (auxDirectedGraph α).tgt e = some vy), K e.1.1 e.2) = K ux.1 vy.1 := by
    rw [Finset.sum_eq_single (ux, vy.1)]
    · intro e he hne
      exfalso
      apply hne
      rcases Finset.mem_filter.mp he with ⟨he1, ht⟩
      have h1 : e.1 = ux := (Finset.mem_filter.mp he1).2
      dsimp only [auxDirectedGraph] at ht
      by_cases hmem : e.2 ∈ α
      · simp [hmem] at ht
      · have h2 := Option.some.inj (by simpa [auxDirectedGraph, hmem] using ht)
        exact Prod.ext h1 (congrArg Subtype.val h2)
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, rfl⟩, ?_⟩
      simp [auxDirectedGraph, vy.2]
  rw [hsum_all, hsum_tgt]
  by_cases hxy : ux = vy
  · subst hxy
    simp only [↓reduceIte, outLapMatrix_apply_same]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ux.1)]
    ring
  · have hs : (some ux : Option {v : V // v ∉ α}) ≠ some vy := fun h ↦ hxy (Option.some.inj h)
    have hv : ux.1 ≠ vy.1 := fun h ↦ hxy (Subtype.ext h)
    simp [hs, outLapMatrix_apply_ne K hv]

private noncomputable def acyclicChoiceEquivInForest [DecidableEq V] (α : Finset V) :
    {ψ : {x : Option {v : V // v ∉ α} // x ≠ none} → ({u : V // u ∉ α} × V) //
      (auxDirectedGraph α).IsAcyclicChoice none ψ} ≃
    {f : {v : V // v ∉ α} → V // IsInArborescenceForest α f} := by
  classical
  refine
    { toFun := fun ψ ↦ ⟨fun u ↦ (ψ.1 (someEquivNeNone _ u)).2, fun u ↦ ?_⟩
      invFun := fun f ↦
        ⟨fun x ↦ ((someEquivNeNone _).symm x, f.1 ((someEquivNeNone _).symm x)),
          fun x ↦ by simp [auxDirectedGraph], fun x ↦ ?_⟩
      left_inv := fun ψ ↦ Subtype.ext <| funext fun x ↦ ?_
      right_inv := fun f ↦ Subtype.ext <| funext fun u ↦ by simp }
  · have hreach := ψ.2.2 (someEquivNeNone _ u)
    change Relation.ReflTransGen
      (fun a b ↦ ∃ hx : a ≠ none, (auxDirectedGraph α).tgt (ψ.1 ⟨a, hx⟩) = b) (some u) none
      at hreach
    have haux : ∀ y : Option {v : V // v ∉ α},
        Relation.ReflTransGen
          (fun a b ↦ ∃ hx : a ≠ none, (auxDirectedGraph α).tgt (ψ.1 ⟨a, hx⟩) = b) (some u) y →
        match y with
        | none => ∃ r ∈ α, Relation.ReflTransGen
            (fun a b ↦ ∃ ha : a ∉ α, (ψ.1 (someEquivNeNone _ ⟨a, ha⟩)).2 = b) u.1 r
        | some v => Relation.ReflTransGen
            (fun a b ↦ ∃ ha : a ∉ α, (ψ.1 (someEquivNeNone _ ⟨a, ha⟩)).2 = b) u.1 v.1 := by
      intro y hy
      induction hy with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hstep ih =>
        rcases hstep with ⟨hb, hbc_eq⟩
        cases b with
        | none => exact absurd rfl hb
        | some vb =>
          have htgt : (auxDirectedGraph α).tgt (ψ.1 ⟨some vb, hb⟩) = c := hbc_eq
          dsimp only [auxDirectedGraph] at htgt
          split_ifs at htgt with hmem
          · cases c
            · exact ⟨(ψ.1 ⟨some vb, hb⟩).2, hmem,
                ih.tail ⟨vb.2, by simp [someEquivNeNone_apply]⟩⟩
            · cases htgt
          · cases c with
            | none => cases htgt
            | some vc =>
              have hvc : (ψ.1 ⟨some vb, hb⟩).2 = vc.1 :=
                congrArg Subtype.val (Option.some.inj htgt)
              exact ih.tail ⟨vb.2, by simpa [someEquivNeNone_apply] using hvc⟩
    exact haux none hreach
  · obtain ⟨ux, rfl⟩ : ∃ ux : {v : V // v ∉ α}, x = someEquivNeNone _ ux :=
      ⟨(someEquivNeNone _).symm x, ((someEquivNeNone _).apply_symm_apply x).symm⟩
    obtain ⟨r, hr, hreach⟩ := f.2 ux
    have hstop : ∀ a b : V,
        Relation.ReflTransGen (fun p q ↦ ∃ hp : p ∉ α, f.1 ⟨p, hp⟩ = q) a b →
        ∀ (ha : a ∉ α), b ∈ α →
        Relation.ReflTransGen (fun y z : Option {v : V // v ∉ α} ↦
          ∃ hy : y ≠ none, (auxDirectedGraph α).tgt
            ((someEquivNeNone _).symm ⟨y, hy⟩, f.1 ((someEquivNeNone _).symm ⟨y, hy⟩)) = z)
          (some ⟨a, ha⟩) none := by
      intro a b hab ha hb
      induction hab using Relation.ReflTransGen.head_induction_on with
      | refl => exact absurd hb ha
      | @head a₁ b₁ hstep _ ih =>
        rcases hstep with ⟨ha₁, rfl⟩
        by_cases hb₁ : f.1 ⟨a₁, ha₁⟩ ∈ α
        · refine Relation.ReflTransGen.single ⟨Option.some_ne_none _, ?_⟩
          simp [auxDirectedGraph, hb₁]
        · have h1 : (auxDirectedGraph α).tgt
              (⟨a₁, ha₁⟩, f.1 ⟨a₁, ha₁⟩) = some ⟨f.1 ⟨a₁, ha₁⟩, hb₁⟩ := by
            simp [auxDirectedGraph, hb₁]
          exact Relation.ReflTransGen.head ⟨Option.some_ne_none _, h1⟩ (ih hb₁)
    exact hstop ux.1 r hreach ux.2 hr
  · obtain ⟨ux, rfl⟩ : ∃ ux : {v : V // v ∉ α}, x = someEquivNeNone _ ux :=
      ⟨(someEquivNeNone _).symm x, ((someEquivNeNone _).apply_symm_apply x).symm⟩
    have hsrc : (auxDirectedGraph α).src (ψ.1 (someEquivNeNone _ ux)) = some ux :=
      ψ.2.1 (someEquivNeNone _ ux)
    exact Prod.ext (Option.some.inj hsrc).symm rfl

/-- **Multi-Root Directed Matrix-Tree Theorem (choice-map form)**: over any commutative ring `R`,
the principal `(α | α)` minor of `outLapMatrix K` equals the sum of `inForestWeight K α f` over
all `α`-rooted in-arborescence choice maps `f : {v : V // v ∉ α} → V`. -/
theorem det_submatrix_outLapMatrix_eq_sum_inForest [Fintype V] [DecidableEq V] [CommRing R]
    (K : Matrix V V R) (α : Finset V) :
    ((outLapMatrix K).submatrix (Subtype.val : {v : V // v ∉ α} → V) Subtype.val).det =
      ∑ f ∈ Finset.univ.filter (IsInArborescenceForest α), inForestWeight K α f := by
  classical
  let G := auxDirectedGraph α
  let w : {u : V // u ∉ α} × V → R := fun e ↦ K e.1.1 e.2
  have hdet := G.det_submatrix_outLaplacianMatrix_eq_arborescenceWeightSum w none
  rw [outLaplacianMatrix_auxDirectedGraph K α,
    Matrix.det_submatrix_equiv_self (someEquivNeNone {v : V // v ∉ α}).symm] at hdet
  rw [hdet, DirectedMultigraph.arborescenceWeightSum_def]
  let e1 := G.inArborescenceEquivAcyclicChoice none
  let e2 := acyclicChoiceEquivInForest α
  let eTotal := e1.trans e2
  refine Finset.sum_bij (fun T hT ↦ (eTotal ⟨T, (Finset.mem_filter.mp hT).2⟩).1)
    (fun T hT ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (eTotal ⟨T, (Finset.mem_filter.mp hT).2⟩).2⟩)
    (fun T₁ hT₁ T₂ hT₂ heq ↦ congrArg Subtype.val (eTotal.injective (Subtype.ext heq)))
    (fun f hf ↦ by
      let T₀ := eTotal.symm ⟨f, (Finset.mem_filter.mp hf).2⟩
      exact ⟨T₀.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, T₀.2⟩,
        congrArg Subtype.val (eTotal.apply_symm_apply ⟨f, (Finset.mem_filter.mp hf).2⟩)⟩)
    (fun T hT ↦ by
      let T' : {S : Finset ({u : V // u ∉ α} × V) // G.IsInArborescence none S} :=
        ⟨T, (Finset.mem_filter.mp hT).2⟩
      let ψ := e1 T'
      have hT_eq : T = Finset.univ.image ψ.1 := by
        have hsym := congrArg Subtype.val (e1.symm_apply_apply T')
        rw [G.inArborescenceEquivAcyclicChoice_symm_coe none ψ] at hsym
        exact hsym.symm
      have hinj : Set.InjOn ψ.1
          (Finset.univ : Finset {x : Option {v : V // v ∉ α} // x ≠ none}) :=
        fun x₁ _ x₂ _ heq ↦
          Subtype.ext ((ψ.2.1 x₁).symm.trans ((congrArg G.src heq).trans (ψ.2.1 x₂)))
      conv_lhs => rw [hT_eq, Finset.prod_image hinj]
      rw [inForestWeight_def]
      refine (Fintype.prod_equiv (someEquivNeNone {v : V // v ∉ α}) _ _ fun u ↦ ?_).symm
      have hsrc : (ψ.1 (someEquivNeNone _ u)).1 = u :=
        Option.some.inj (ψ.2.1 (someEquivNeNone _ u))
      dsimp only [w, eTotal, Equiv.trans_apply, acyclicChoiceEquivInForest, Equiv.coe_fn_mk]
      exact congrArg (fun a : {v : V // v ∉ α} ↦ K a.1 (ψ.1 (someEquivNeNone _ u)).2) hsrc.symm)

/-- **Multi-Root Directed Matrix-Tree Theorem (edge-set forest form)**: over any commutative ring
`R`, the `(α | α)` principal minor of `outLapMatrix K` equals the sum of edge-weight products over
all `α`-rooted in-arborescence forests `F : RootedInForest V α`. -/
theorem det_submatrix_outLapMatrix_eq_sum_rootedInForest [Fintype V] [DecidableEq V] [CommRing R]
    (K : Matrix V V R) (α : Finset V) :
    ((outLapMatrix K).submatrix (Subtype.val : {v : V // v ∉ α} → V) Subtype.val).det =
      ∑ F : RootedInForest V α, ∏ e ∈ F.edges, K e.1 e.2 := by
  classical
  rw [det_submatrix_outLapMatrix_eq_sum_inForest K α]
  refine (Finset.sum_bij (fun F _ ↦ (rootedInForestEquivChoice α F).1)
    (fun F _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (rootedInForestEquivChoice α F).2⟩)
    (fun F₁ _ F₂ _ h ↦ (rootedInForestEquivChoice α).injective (Subtype.ext h))
    (fun f hf ↦ ⟨(rootedInForestEquivChoice α).symm ⟨f, (Finset.mem_filter.mp hf).2⟩,
      Finset.mem_univ _,
      congrArg Subtype.val ((rootedInForestEquivChoice α).apply_symm_apply _)⟩)
    (fun F _ ↦ ?_)).symm
  have heq : F.edges = Finset.univ.image
      (fun u : {v : V // v ∉ α} ↦ (u.1, (rootedInForestEquivChoice α F).1 u)) :=
    (congrArg (fun X : RootedInForest V α ↦ X.edges)
      ((rootedInForestEquivChoice α).symm_apply_apply F)).symm
  rw [heq, Finset.prod_image (fun u₁ _ u₂ _ h ↦ Subtype.ext (congrArg Prod.fst h)),
    inForestWeight_def]

/-- Predicate for an `α`-rooted *out-arborescence* forest `F ⊆ V × V` (each root in `α` has no
incoming edge, each non-root has a unique incoming edge, and every vertex is reachable from `α`). -/
@[expose] def IsOutArborescenceForest (α : Finset V) (F : Finset (V × V)) : Prop :=
  (∀ e ∈ F, e.2 ∉ α) ∧
  (∀ v, v ∉ α → ∃! e ∈ F, e.2 = v) ∧
  ∀ v : V, ∃ r ∈ α, Relation.ReflTransGen (fun x y ↦ (x, y) ∈ F) r v

/-- Classical decidability instance for `IsOutArborescenceForest α`. -/
noncomputable scoped instance instDecidablePredIsOutArborescenceForest (α : Finset V) :
    DecidablePred (IsOutArborescenceForest α) :=
  Classical.decPred _

/-- **Erratum Counterexample (Appendix A, Theorem A.1)**: on `Fin 2` with `α = {1}` and
asymmetric weight matrix `K = ![![0, 1], ![2, 0]]`, the `(α | α)` minor of `outLapMatrix K` is `1`
(matching `inForestWeight` and `RootedInForest` sums), whereas summing over `α`-rooted
*out-arborescence* forests (where `1` has no incoming edge and `1 → 0` has weight `2`) yields
`2 ≠ 1`. -/
theorem appendix_directed_matrix_tree_out_counterexample :
    let α : Finset (Fin 2) := {1}
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![2, 0]]
    ((outLapMatrix K).submatrix (Subtype.val : {v : Fin 2 // v ∉ α} → Fin 2) Subtype.val).det = 1 ∧
    (∑ f ∈ Finset.univ.filter (IsInArborescenceForest α), inForestWeight K α f) = 1 ∧
    (∑ F : RootedInForest (Fin 2) α, ∏ e ∈ F.edges, K e.1 e.2) = 1 ∧
    (∑ F ∈ Finset.univ.filter (IsOutArborescenceForest α), ∏ e ∈ F, K e.1 e.2) = 2 ∧
    (2 : ℝ) ≠ 1 := by
  classical
  intro α K
  have hdet : ((outLapMatrix K).submatrix (Subtype.val : {v : Fin 2 // v ∉ α} → Fin 2)
      Subtype.val).det = 1 := by
    have huniq : Unique {v : Fin 2 // v ∉ α} :=
      { default := ⟨0, by decide⟩
        uniq := fun x ↦ Subtype.ext (by
          rcases x with ⟨i, hi⟩
          fin_cases i
          · rfl
          · exact absurd (by simp [α]) hi) }
    rw [Matrix.det_unique]
    have h0 : (default : {v : Fin 2 // v ∉ α}).1 = 0 := by
      rcases (default : {v : Fin 2 // v ∉ α}) with ⟨i, hi⟩
      fin_cases i
      · rfl
      · exact absurd (by simp [α]) hi
    change outLapMatrix K (default : {v : Fin 2 // v ∉ α}).1
      (default : {v : Fin 2 // v ∉ α}).1 = 1
    rw [outLapMatrix_apply_same, h0, show Finset.univ.erase (0 : Fin 2) = {1} by decide,
      Finset.sum_singleton]; norm_num [K]
  have hout : (∑ F ∈ Finset.univ.filter (IsOutArborescenceForest α), ∏ e ∈ F, K e.1 e.2) = 2 := by
    have hfilt : Finset.univ.filter (IsOutArborescenceForest α) =
        {({(1, 0)} : Finset (Fin 2 × Fin 2))} := by
      ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2, h3⟩
        obtain ⟨e, ⟨heF, he2⟩, huniq⟩ := h2 0 (by decide)
        have hFeq : F = {e} := by
          ext a; refine ⟨fun ha ↦ ?_, fun ha ↦ (Finset.mem_singleton.mp ha) ▸ heF⟩
          have ha2 : a.2 = 0 := by
            rcases a with ⟨_, b⟩
            fin_cases b
            · rfl
            · exact absurd (by simp [α]) (h1 _ ha)
          rw [Finset.mem_singleton, huniq a ⟨ha, ha2⟩]
        have he1 : e.1 = 1 := by
          by_contra he0
          have he_eq : e = (0, 0) :=
            Prod.ext (by rcases e with ⟨a, _⟩; fin_cases a <;> simp_all) he2
          obtain ⟨r, hr, hreach⟩ := h3 0
          have hr1 : r = 1 := Finset.mem_singleton.mp hr
          subst hr1
          have hloop : ∀ x, Relation.ReflTransGen (fun u v ↦ (u, v) ∈ F) 1 x → x = 1 := by
            intro x hx; induction hx with
            | refl => rfl
            | @tail p q _ hpq ih =>
              subst ih; rw [hFeq, Finset.mem_singleton, he_eq] at hpq
              exact absurd (congrArg Prod.fst hpq) (by simp)
          exact absurd (hloop 0 hreach) (by decide)
        rw [hFeq]; exact congrArg singleton (Prod.ext he1 he2)
      · rintro rfl
        refine ⟨fun e he ↦ by rw [Finset.mem_singleton.mp he]; decide, ?_, ?_⟩
        · intro v hv; have hv0 : v = 0 := by fin_cases v <;> simp_all [α]
          subst hv0; exact ⟨(1, 0), ⟨Finset.mem_singleton_self _, rfl⟩,
            fun e ⟨he, _⟩ ↦ Finset.mem_singleton.mp he⟩
        · intro v; fin_cases v
          · exact ⟨1, Finset.mem_singleton_self _,
              Relation.ReflTransGen.single (Finset.mem_singleton_self _)⟩
          · exact ⟨1, Finset.mem_singleton_self _, Relation.ReflTransGen.refl⟩
    rw [hfilt, Finset.sum_singleton, Finset.prod_singleton]; simp [K]
  exact ⟨hdet, (det_submatrix_outLapMatrix_eq_sum_inForest K α).symm.trans hdet,
    (det_submatrix_outLapMatrix_eq_sum_rootedInForest K α).symm.trans hdet, hout, by norm_num⟩

/-! ### Canonical Directed Multigraph Bridges -/

/-- Complete directed graph on vertex type `V`, with edge set `V × V` and source/target given by
`Prod.fst` and `Prod.snd`. -/
@[expose] def completeDigraph (V : Type*) : DirectedMultigraph V (V × V) where
  src := Prod.fst
  tgt := Prod.snd

/-- Definitional formula for `completeDigraph`. -/
theorem completeDigraph_def (V : Type*) :
    completeDigraph V = ⟨Prod.fst, Prod.snd⟩ := rfl

@[simp, grind =]
theorem completeDigraph_src (V : Type*) (e : V × V) :
    (completeDigraph V).src e = e.1 := rfl

@[simp, grind =]
theorem completeDigraph_tgt (V : Type*) (e : V × V) :
    (completeDigraph V).tgt e = e.2 := rfl

/-- `outLapMatrix K` coincides with the outgoing Laplacian `(completeDigraph V).outLaplacianMatrix`
on the complete directed graph `completeDigraph V` with edge weights `(i, j) ↦ K i j`. -/
theorem outLapMatrix_eq_outLaplacianMatrix [Fintype V] [DecidableEq V] [CommRing R]
    (K : Matrix V V R) :
    outLapMatrix K = (completeDigraph V).outLaplacianMatrix (fun e ↦ K e.1 e.2) := by
  ext i j
  rw [DirectedMultigraph.outLaplacianMatrix_apply]
  have hout : (completeDigraph V).outEdges i = Finset.univ.filter (fun e : V × V ↦ e.1 = i) := rfl
  rw [hout]
  have hsum_all : (∑ e ∈ Finset.univ.filter (fun e : V × V ↦ e.1 = i), K e.1 e.2) =
      ∑ k : V, K i k :=
    Finset.sum_bij (fun e _ ↦ e.2) (fun _ _ ↦ Finset.mem_univ _)
      (fun e₁ he₁ e₂ he₂ heq ↦ Prod.ext
        ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm) heq)
      (fun k _ ↦ ⟨(i, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      (fun e he ↦ by rw [(Finset.mem_filter.mp he).2])
  have hsum_tgt : (∑ e ∈ (Finset.univ.filter (fun e : V × V ↦ e.1 = i)).filter
      (fun e ↦ (completeDigraph V).tgt e = j), K e.1 e.2) = K i j := by
    rw [Finset.sum_eq_single (i, j)]
    · intro e he hne; exfalso; apply hne
      rcases Finset.mem_filter.mp he with ⟨he1, ht⟩
      exact Prod.ext (Finset.mem_filter.mp he1).2 (by simpa using ht)
    · intro hnot; exfalso; apply hnot
      rw [Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, rfl⟩, rfl⟩
  rw [hsum_all, hsum_tgt]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, outLapMatrix_apply_same]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring
  · simp [hij]

/-- Collapsed directed multigraph associated with a root subset `α : Finset V`: roots in `α` are
identified to `none`, non-root vertices `{v : V // v ∉ α}` are `some u`, and directed edges
`{v : V // v ∉ α} × Option {v : V // v ∉ α}` leave `some e.1` and enter `e.2`. -/
@[expose] def collapsedForestDigraph (V : Type*) (α : Finset V) :
    DirectedMultigraph (Option {v : V // v ∉ α})
      ({v : V // v ∉ α} × Option {v : V // v ∉ α}) where
  src e := some e.1
  tgt e := e.2

/-- Definitional formula for `collapsedForestDigraph`. -/
theorem collapsedForestDigraph_def (V : Type*) (α : Finset V) :
    collapsedForestDigraph V α = ⟨fun e ↦ some e.1, fun e ↦ e.2⟩ := rfl

@[simp, grind =]
theorem collapsedForestDigraph_src (V : Type*) (α : Finset V)
    (e : {v : V // v ∉ α} × Option {v : V // v ∉ α}) :
    (collapsedForestDigraph V α).src e = some e.1 := rfl

@[simp, grind =]
theorem collapsedForestDigraph_tgt (V : Type*) (α : Finset V)
    (e : {v : V // v ∉ α} × Option {v : V // v ∉ α}) :
    (collapsedForestDigraph V α).tgt e = e.2 := rfl

/-- Edge weight function on `collapsedForestDigraph V α` induced by `K : Matrix V V R`: edges
`(u, some v)` carry weight `K u.1 v.1`, and edges `(u, none)` into the collapsed root carry total
weight `∑ r ∈ α, K u.1 r`. -/
@[expose] def collapsedEdgeWeight [CommRing R] (K : Matrix V V R) (α : Finset V)
    (e : {v : V // v ∉ α} × Option {v : V // v ∉ α}) : R :=
  match e.2 with
  | none => ∑ r ∈ α, K e.1.1 r
  | some v => K e.1.1 v.1

@[simp, grind =]
theorem collapsedEdgeWeight_none [CommRing R] (K : Matrix V V R) (α : Finset V)
    (u : {v : V // v ∉ α}) :
    collapsedEdgeWeight K α (u, none) = ∑ r ∈ α, K u.1 r := rfl

@[simp, grind =]
theorem collapsedEdgeWeight_some [CommRing R] (K : Matrix V V R) (α : Finset V)
    (u v : {v : V // v ∉ α}) :
    collapsedEdgeWeight K α (u, some v) = K u.1 v.1 := rfl

/-- The `(α | α)` principal submatrix of `outLapMatrix K` agrees (up to `someEquivNeNone`) with
the `(none | none)` principal submatrix of `(collapsedForestDigraph V α).outLaplacianMatrix`
weighted by `collapsedEdgeWeight K α`. -/
theorem outLapMatrix_submatrix_eq_collapsed_outLaplacianMatrix [Fintype V] [DecidableEq V]
    [CommRing R] (K : Matrix V V R) (α : Finset V) :
    ((collapsedForestDigraph V α).outLaplacianMatrix (collapsedEdgeWeight K α)).submatrix
      (fun x : {y : Option {v : V // v ∉ α} // y ≠ none} ↦ x.1)
      (fun x : {y : Option {v : V // v ∉ α} // y ≠ none} ↦ x.1) =
    ((outLapMatrix K).submatrix (Subtype.val : {v : V // v ∉ α} → V) Subtype.val).submatrix
      (someEquivNeNone {v : V // v ∉ α}).symm (someEquivNeNone {v : V // v ∉ α}).symm := by
  ext x y
  obtain ⟨ux, rfl⟩ : ∃ ux : {v : V // v ∉ α}, x = someEquivNeNone _ ux :=
    ⟨(someEquivNeNone _).symm x, ((someEquivNeNone _).apply_symm_apply x).symm⟩
  obtain ⟨vy, rfl⟩ : ∃ vy : {v : V // v ∉ α}, y = someEquivNeNone _ vy :=
    ⟨(someEquivNeNone _).symm y, ((someEquivNeNone _).apply_symm_apply y).symm⟩
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, someEquivNeNone_apply, someEquivNeNone_apply]
  change (collapsedForestDigraph V α).outLaplacianMatrix (collapsedEdgeWeight K α)
      (some ux) (some vy) = outLapMatrix K ux.1 vy.1
  rw [DirectedMultigraph.outLaplacianMatrix_apply]
  have hout : (collapsedForestDigraph V α).outEdges (some ux) =
      Finset.univ.filter (fun e : {v : V // v ∉ α} × Option {v : V // v ∉ α} ↦ e.1 = ux) := by
    ext e
    simp only [DirectedMultigraph.mem_outEdges, collapsedForestDigraph_src, Option.some.injEq,
      Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hout]
  have hsum_all : (∑ e ∈ Finset.univ.filter
      (fun e : {v : V // v ∉ α} × Option {v : V // v ∉ α} ↦ e.1 = ux),
      collapsedEdgeWeight K α e) = ∑ k : V, K ux.1 k := by
    have hopt : (∑ e ∈ Finset.univ.filter
        (fun e : {v : V // v ∉ α} × Option {v : V // v ∉ α} ↦ e.1 = ux),
        collapsedEdgeWeight K α e) =
        ∑ w : Option {v : V // v ∉ α}, collapsedEdgeWeight K α (ux, w) :=
      Finset.sum_bij (fun e _ ↦ e.2) (fun _ _ ↦ Finset.mem_univ _)
        (fun e₁ he₁ e₂ he₂ heq ↦ Prod.ext
          ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm) heq)
        (fun w _ ↦ ⟨(ux, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
        (fun e he ↦ congrArg (fun a ↦ collapsedEdgeWeight K α (a, e.2))
          (Finset.mem_filter.mp he).2)
    rw [hopt, Fintype.sum_option, collapsedEdgeWeight_none]
    have hnon : (∑ v : {v : V // v ∉ α}, collapsedEdgeWeight K α (ux, some v)) =
        ∑ k ∈ Finset.univ.filter (· ∉ α), K ux.1 k :=
      (Finset.sum_subtype (Finset.univ.filter (· ∉ α)) (fun _ ↦ by simp) (fun k ↦ K ux.1 k)).symm
    have hin : (∑ r ∈ α, K ux.1 r) = ∑ k ∈ Finset.univ.filter (· ∈ α), K ux.1 k := by simp
    rw [hnon, hin, Finset.sum_filter_add_sum_filter_not]
  have hsum_tgt : (∑ e ∈ (Finset.univ.filter
      (fun e : {v : V // v ∉ α} × Option {v : V // v ∉ α} ↦ e.1 = ux)).filter
      (fun e ↦ (collapsedForestDigraph V α).tgt e = some vy),
      collapsedEdgeWeight K α e) = K ux.1 vy.1 := by
    rw [Finset.sum_eq_single (ux, some vy)]
    · rfl
    · intro e he hne; exfalso; apply hne
      rcases Finset.mem_filter.mp he with ⟨he1, ht⟩
      exact Prod.ext (Finset.mem_filter.mp he1).2 (by simpa using ht)
    · intro hnot; exfalso; apply hnot
      rw [Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, rfl⟩, rfl⟩
  rw [hsum_all, hsum_tgt]
  by_cases hxy : ux = vy
  · subst hxy
    simp only [↓reduceIte, outLapMatrix_apply_same]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ux.1)]
    ring
  · have hs : (some ux : Option {v : V // v ∉ α}) ≠ some vy := fun h ↦ hxy (Option.some.inj h)
    have hv : ux.1 ≠ vy.1 := fun h ↦ hxy (Subtype.ext h)
    simp [hs, hv]

/-- Principal minor identity on `collapsedForestDigraph V α`: for every root subset `α`, the
`(α | α)` minor of `outLapMatrix K` equals `(collapsedForestDigraph V α).arborescenceWeightSum`
at `none` under `collapsedEdgeWeight K α`. -/
theorem det_submatrix_outLapMatrix_eq_collapsed_arborescenceWeightSum [Fintype V] [DecidableEq V]
    [CommRing R] (K : Matrix V V R) (α : Finset V) :
    ((outLapMatrix K).submatrix (Subtype.val : {v : V // v ∉ α} → V) Subtype.val).det =
      (collapsedForestDigraph V α).arborescenceWeightSum (collapsedEdgeWeight K α) none := by
  rw [← (collapsedForestDigraph V α).det_submatrix_outLaplacianMatrix_eq_arborescenceWeightSum
      (collapsedEdgeWeight K α) none,
    outLapMatrix_submatrix_eq_collapsed_outLaplacianMatrix K α,
    Matrix.det_submatrix_equiv_self (someEquivNeNone {v : V // v ∉ α}).symm]

private def collapseForestEdge [DecidableEq V] (α : Finset V) (e : V × V) (he : e.1 ∉ α) :
    {v : V // v ∉ α} × Option {v : V // v ∉ α} :=
  (⟨e.1, he⟩, if hv : e.2 ∈ α then none else some ⟨e.2, hv⟩)

/-- Canonical projection sending an `α`-rooted in-arborescence forest `F : RootedInForest V α` to
an in-arborescence rooted at `none` in `collapsedForestDigraph V α`. -/
def RootedInForest.toCollapsedArborescence [DecidableEq V] {α : Finset V}
    (F : RootedInForest V α) :
    {T : Finset ({v : V // v ∉ α} × Option {v : V // v ∉ α}) //
      (collapsedForestDigraph V α).IsInArborescence none T} := by
  classical
  refine ⟨F.edges.attach.image (fun e ↦ collapseForestEdge α e.1 (F.src_notMem e.1 e.2)), ?_⟩
  rw [(collapsedForestDigraph V α).isInArborescence_def]
  refine ⟨?_, ?_, ?_⟩
  · intro a ha; rcases Finset.mem_image.mp ha with ⟨e, -, rfl⟩; simp [collapseForestEdge]
  · rintro (_ | u) hx
    · exact absurd rfl hx
    · obtain ⟨e, ⟨heF, he1⟩, huniq⟩ := F.unique_out u.1 u.2
      refine ⟨collapseForestEdge α e (F.src_notMem e heF),
        ⟨Finset.mem_image.mpr ⟨⟨e, heF⟩, Finset.mem_attach _ _, rfl⟩,
          by simp [collapseForestEdge, he1]⟩, ?_⟩
      rintro a ⟨haT, ha_src⟩
      rcases Finset.mem_image.mp haT with ⟨e', -, rfl⟩
      have he'_eq : e'.1 = e :=
        huniq e'.1 ⟨e'.2, congrArg Subtype.val (Option.some.inj ha_src)⟩
      subst he'_eq; rfl
  · rintro (_ | u)
    · exact DirectedMultigraph.ReachesIn.refl _ _ _
    · obtain ⟨r, hr, hreach⟩ := F.reaches u.1
      have hlift : ∀ p q : V,
          Relation.ReflTransGen (fun a b ↦ (a, b) ∈ F.edges) p q →
          ∀ (hp : p ∉ α), q ∈ α →
          (collapsedForestDigraph V α).ReachesIn
            (F.edges.attach.image (fun e ↦ collapseForestEdge α e.1 (F.src_notMem e.1 e.2)))
            (some ⟨p, hp⟩) none := by
        intro p q hpq hp hq
        induction hpq using Relation.ReflTransGen.head_induction_on with
        | refl => exact absurd hq hp
        | @head p₁ y hstep _ ih =>
          have hmem : collapseForestEdge α (p₁, y) hp ∈
              F.edges.attach.image (fun e ↦ collapseForestEdge α e.1 (F.src_notMem e.1 e.2)) :=
            Finset.mem_image.mpr ⟨⟨(p₁, y), hstep⟩, Finset.mem_attach _ _, rfl⟩
          have h1 := DirectedMultigraph.ReachesIn.single (G := collapsedForestDigraph V α) hmem
          by_cases hy : y ∈ α
          · simpa [collapseForestEdge, hy] using h1
          · have h1' : (collapsedForestDigraph V α).ReachesIn
                (F.edges.attach.image (fun e ↦ collapseForestEdge α e.1 (F.src_notMem e.1 e.2)))
                (some ⟨p₁, hp⟩) (some ⟨y, hy⟩) := by
              simpa [collapseForestEdge, hy] using h1
            exact h1'.trans (ih hy)
      exact hlift u.1 r hreach u.2 hr

private def expandForestEdge (α : Finset V) (r₀ : V)
    (a : {v : V // v ∉ α} × Option {v : V // v ∉ α}) : V × V :=
  (a.1.1, Option.elim a.2 r₀ Subtype.val)

private lemma collapse_expandForestEdge [DecidableEq V] {α : Finset V} {r₀ : V} (hr₀ : α = {r₀})
    (a : {v : V // v ∉ α} × Option {v : V // v ∉ α}) :
    collapseForestEdge α (expandForestEdge α r₀ a) a.1.2 = a := by
  rcases a with ⟨u, w⟩
  cases w with
  | none =>
    have hr₀_mem : r₀ ∈ α := by simp [hr₀]
    simp [expandForestEdge, collapseForestEdge, hr₀_mem]
  | some v => simp [expandForestEdge, collapseForestEdge, v.2]

/-- When `α` is a singleton root set (`α.card = 1`), `RootedInForest V α` is canonically
equivalent to the subtype of in-arborescences rooted at `none` in `collapsedForestDigraph V α`. -/
noncomputable def rootedInForestEquivInArborescence [DecidableEq V]
    (α : Finset V) (hα : α.card = 1) :
    RootedInForest V α ≃
      {T : Finset ({v : V // v ∉ α} × Option {v : V // v ∉ α}) //
        (collapsedForestDigraph V α).IsInArborescence none T} := by
  classical
  let r₀ : V := Classical.choose (Finset.card_eq_one.mp hα)
  have hr₀ : α = {r₀} := Classical.choose_spec (Finset.card_eq_one.mp hα)
  refine
    { toFun := RootedInForest.toCollapsedArborescence
      invFun := fun T ↦ ⟨T.1.image (expandForestEdge α r₀), ?_, ?_, ?_⟩
      left_inv := fun F ↦ RootedInForest.ext ?_
      right_inv := fun T ↦ Subtype.ext ?_ }
  · intro e he; rcases Finset.mem_image.mp he with ⟨a, -, rfl⟩; exact a.1.2
  · intro u hu
    obtain ⟨a, ⟨haT, ha_src⟩, huniq⟩ :=
      ((collapsedForestDigraph V α).isInArborescence_def none T.1).mp T.2 |>.2.1
        (some ⟨u, hu⟩) (Option.some_ne_none _)
    refine ⟨expandForestEdge α r₀ a, ⟨Finset.mem_image.mpr ⟨a, haT, rfl⟩,
      congrArg Subtype.val (Option.some.inj ha_src)⟩, ?_⟩
    rintro e ⟨he_img, he1⟩
    rcases Finset.mem_image.mp he_img with ⟨a', ha'T, rfl⟩
    have ha'1 : a'.1 = ⟨u, hu⟩ := Subtype.ext he1
    have ha'_eq : a' = a := huniq a' ⟨ha'T, by simp [ha'1]⟩
    subst ha'_eq; rfl
  · intro u
    by_cases hu : u ∈ α
    · exact ⟨u, hu, Relation.ReflTransGen.refl⟩
    · have hreach :=
        ((collapsedForestDigraph V α).isInArborescence_def none T.1).mp T.2 |>.2.2 (some ⟨u, hu⟩)
      rw [(collapsedForestDigraph V α).reachesIn_def] at hreach
      have haux : ∀ y : Option {v : V // v ∉ α},
          Relation.ReflTransGen
            (fun p q ↦ ∃ a ∈ T.1, (collapsedForestDigraph V α).src a = p ∧
              (collapsedForestDigraph V α).tgt a = q)
            (some ⟨u, hu⟩) y →
          match y with
          | none =>
            Relation.ReflTransGen (fun p q ↦ (p, q) ∈ T.1.image (expandForestEdge α r₀)) u r₀
          | some v =>
            Relation.ReflTransGen (fun p q ↦ (p, q) ∈ T.1.image (expandForestEdge α r₀)) u v.1 := by
        intro y hy
        induction hy with
        | refl => exact Relation.ReflTransGen.refl
        | @tail b c _ hstep ih =>
          rcases hstep with ⟨a, haT, ha_src, ha_tgt⟩
          cases b with
          | none => simp at ha_src
          | some vb =>
            have hvb : a.1 = vb := Option.some.inj ha_src
            cases c with
            | none =>
              have ha2 : a.2 = none := ha_tgt
              exact ih.tail
                (Finset.mem_image.mpr ⟨a, haT, by simp [expandForestEdge, hvb, ha2]⟩)
            | some vc =>
              have ha2 : a.2 = some vc := ha_tgt
              exact ih.tail
                (Finset.mem_image.mpr ⟨a, haT, by simp [expandForestEdge, hvb, ha2]⟩)
      exact ⟨r₀, by simp [hr₀], haux none hreach⟩
  · ext e; rw [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp ha with ⟨⟨e', he'⟩, -, rfl⟩
      dsimp only [expandForestEdge, collapseForestEdge]
      split_ifs with hv
      · have he'2 : e'.2 = r₀ := by simpa [hr₀] using hv
        exact (Prod.ext rfl he'2 : e' = (e'.1, r₀)) ▸ he'
      · exact he'
    · intro heF
      refine ⟨collapseForestEdge α e (F.src_notMem e heF),
        Finset.mem_image.mpr ⟨⟨e, heF⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
      dsimp only [expandForestEdge, collapseForestEdge]
      split_ifs with hv
      · have he2 : e.2 = r₀ := by simpa [hr₀] using hv
        exact Prod.ext rfl he2.symm
      · rfl
  · ext a
    change a ∈ (T.1.image (expandForestEdge α r₀)).attach.image
      (fun e ↦ collapseForestEdge α e.1 _) ↔ a ∈ T.1
    rw [Finset.mem_image]
    constructor
    · rintro ⟨⟨e, he⟩, -, rfl⟩
      rcases Finset.mem_image.mp he with ⟨a', ha'T, rfl⟩
      rwa [collapse_expandForestEdge hr₀ a']
    · intro haT
      exact ⟨⟨expandForestEdge α r₀ a, Finset.mem_image.mpr ⟨a, haT, rfl⟩⟩,
        Finset.mem_attach _ _, collapse_expandForestEdge hr₀ a⟩

/-- Edge-product preservation under `rootedInForestEquivInArborescence`: for any singleton root set
`α` (`α.card = 1`), the `collapsedEdgeWeight K α` product over `(rootedInForestEquivInArborescence
α hα F).1` equals the `K`-weight product `∏ e ∈ F.edges, K e.1 e.2`. -/
theorem prod_rootedInForestEquivInArborescence [DecidableEq V] [CommRing R]
    (K : Matrix V V R) (α : Finset V) (hα : α.card = 1) (F : RootedInForest V α) :
    ∏ e ∈ (rootedInForestEquivInArborescence α hα F).1,
        collapsedEdgeWeight K α e =
      ∏ e ∈ F.edges, K e.1 e.2 := by
  classical
  have hF_eq : F.edges = ((rootedInForestEquivInArborescence α hα).symm
      (rootedInForestEquivInArborescence α hα F)).edges :=
    congrArg RootedInForest.edges ((rootedInForestEquivInArborescence α hα).symm_apply_apply F).symm
  let r₀ : V := Classical.choose (Finset.card_eq_one.mp hα)
  have hr₀ : α = {r₀} := Classical.choose_spec (Finset.card_eq_one.mp hα)
  have hF_img : F.edges =
      (rootedInForestEquivInArborescence α hα F).1.image (expandForestEdge α r₀) := by
    rw [hF_eq]; rfl
  rw [hF_img, Finset.prod_image]
  · refine Finset.prod_congr rfl fun a _ ↦ ?_
    rcases a with ⟨u, w⟩
    cases w with
    | none => simp [expandForestEdge, collapsedEdgeWeight_none, hr₀]
    | some v => simp [expandForestEdge, collapsedEdgeWeight_some]
  · intro a₁ _ a₂ _ heq
    have hsub : (⟨expandForestEdge α r₀ a₁, a₁.1.2⟩ : {p : V × V // p.1 ∉ α}) =
        ⟨expandForestEdge α r₀ a₂, a₂.1.2⟩ := Subtype.ext heq
    exact (collapse_expandForestEdge hr₀ a₁).symm.trans
      ((congrArg (fun p : {p : V × V // p.1 ∉ α} ↦ collapseForestEdge α p.1 p.2) hsub).trans
        (collapse_expandForestEdge hr₀ a₂))

end DirectedMatrixTree

end Papers.arxiv_2312_14855
