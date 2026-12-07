module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ljubisa Stankovic, Milos Dakovic, Ali
   Bagheri Bardi, Milos Brajovic, Isidora Stankovic, "Fourier Analysis of Signals on Directed
   Acyclic Graphs (DAG) Using Graph Zero-Padding", arXiv:2311.01073 (v3),
   https://arxiv.org/abs/2311.01073. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_01073.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Quotient
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# General DAG Zero-Padding, Source-Peeling Connectivity, and CRT Polynomial GFT

Formalization of Section 6 (excluding worked numerical examples and errata counterexamples) of
*Fourier Analysis of Signals on Directed Acyclic Graphs (DAG) Using Graph Zero-Padding*.

## Main declarations

- `Papers.arxiv_2311_01073.sourcePeelingLayers`,
  `Papers.arxiv_2311_01073.sourcePeelingOrder`,
  `Papers.arxiv_2311_01073.connectDAGBySourcePeeling`: repaired iterative source-peeling
  connectivity algorithm terminating in at most `Fintype.card V` steps and producing a connected
  acyclic digraph with a unique Hamiltonian path.
- `Papers.arxiv_2311_01073.card_generalZeroPad_vertices`,
  `Papers.arxiv_2311_01073.card_generalConnectedZeroPad_vertices`,
  `Papers.arxiv_2311_01073.generalZeroPadOrderEquiv`,
  `Papers.arxiv_2311_01073.det_generalZeroPadDigraph_adjMatrix`: vertex counts
  `N + (K + 1) * M` and `N + K * M`, explicit Hamiltonian-cycle reindexing, determinant
  `(-1) ^ (N + (K + 1) * M - 1)` (`±1`), invertibility, and non-zero eigenvalues.
- `Papers.arxiv_2311_01073.generalZeroPad_pow_mulVec_inl`,
  `Papers.arxiv_2311_01073.graphSystemOutput_generalZeroPad_inl`,
  `Papers.arxiv_2311_01073.igft_spectralFilter_generalZeroPad`: exact shift and filter output
  preservation up to order `M`, GFT/IGFT spectral recovery, and nilpotency-index order-independence.
- `Papers.arxiv_2311_01073.weightedSinkToSourceMatrix`,
  `Papers.arxiv_2311_01073.det_weightedSinkToSourceMatrix`: weighted DAG extension with unit
  determinant and preserved zero-padded filter outputs.
- `Papers.arxiv_2311_01073.boundaryPolynomial`,
  `Papers.arxiv_2311_01073.boundaryQuotientAlgEquiv`,
  `Papers.arxiv_2311_01073.polyEvalEquiv`: CRT quotient isomorphism
  `K[X] / p(X) ≃ₐ[K] (Fin N → K)` and degree-`< N` Vandermonde polynomial transform.

## Source correspondence

- `GraphZeroPadding_V12_DSP_Arxiv.tex`: Section 6
  (`\label{alg-dag-connecting}`, Section 6.1).
-/

public section

namespace Papers.arxiv_2311_01073

open Matrix Finset

section SourcePeelingAlgorithm

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Sources of the induced subdigraph of `D` on `S : Finset V`. -/
def inducedSources (D : Digraph V) [DecidableRel D.Adj] (S : Finset V) : Finset V :=
  S.filter fun v ↦ ∀ u ∈ S, ¬ D.Adj u v

lemma inducedSources_def (D : Digraph V) [DecidableRel D.Adj] (S : Finset V) :
    inducedSources D S = S.filter fun v ↦ ∀ u ∈ S, ¬ D.Adj u v := by
  rfl

@[simp]
theorem mem_inducedSources_iff (D : Digraph V) [DecidableRel D.Adj] (S : Finset V) (v : V) :
    v ∈ inducedSources D S ↔ v ∈ S ∧ ∀ u ∈ S, ¬ D.Adj u v := by
  simp [inducedSources_def]

private lemma inducedSources_nonempty {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsAcyclic)
    {S : Finset V} (hS : S.Nonempty) : (inducedSources D S).Nonempty := by
  have : Nonempty S := hS.to_subtype
  obtain ⟨⟨v, hv⟩, hsrc⟩ := (hD.induce (S : Set V)).exists_isSource
  exact ⟨v, (mem_inducedSources_iff D S v).2 ⟨hv, fun u hu huv ↦
    hsrc.not_adj ⟨u, hu⟩ (Digraph.induce_adj.2 huv)⟩⟩

private lemma sdiff_inducedSources_ssubset {D : Digraph V} [DecidableRel D.Adj] {S : Finset V}
    (hne : (inducedSources D S).Nonempty) : S \ inducedSources D S ⊂ S := by
  obtain ⟨x, hx⟩ := hne
  exact ⟨Finset.sdiff_subset,
    fun hsub ↦ (Finset.mem_sdiff.1 (hsub (Finset.filter_subset _ S hx))).2 hx⟩

/-- Repaired iterative source-peeling loop of Algorithm 1: while `S` has sources in `D.induce S`,
emits their sorted layer and removes all sources of that layer from `S`. -/
def sourcePeelingLayers (D : Digraph V) [DecidableRel D.Adj] (S : Finset V) : List (List V) :=
  let srcs := inducedSources D S
  if _h : srcs.Nonempty then
    srcs.sort (· ≤ ·) :: sourcePeelingLayers D (S \ srcs)
  else []
termination_by S.card
decreasing_by
  exact Finset.card_lt_card (sdiff_inducedSources_ssubset _h)

private lemma sourcePeelingLayers_of_nonempty (D : Digraph V) [DecidableRel D.Adj] {S : Finset V}
    (hne : (inducedSources D S).Nonempty) :
    sourcePeelingLayers D S =
      (inducedSources D S).sort (· ≤ ·) :: sourcePeelingLayers D (S \ inducedSources D S) := by
  conv_lhs => rw [sourcePeelingLayers]
  split_ifs
  rfl

/-- Concatenation of all peeled source layers, yielding a total vertex ordering for `D`. -/
def sourcePeelingOrder (D : Digraph V) [DecidableRel D.Adj] : List V :=
  (sourcePeelingLayers D Finset.univ).flatten

lemma sourcePeelingOrder_def (D : Digraph V) [DecidableRel D.Adj] :
    sourcePeelingOrder D = (sourcePeelingLayers D Finset.univ).flatten := by
  rfl

/-- Edges along `sourcePeelingOrder D` that are not already present in `D`. -/
def sourcePeelingAddedEdges (D : Digraph V) [DecidableRel D.Adj] : List (V × V) :=
  ((sourcePeelingOrder D).zip (sourcePeelingOrder D).tail).filter
    fun e ↦ !decide (D.Adj e.1 e.2)

lemma sourcePeelingAddedEdges_def (D : Digraph V) [DecidableRel D.Adj] :
    sourcePeelingAddedEdges D =
      ((sourcePeelingOrder D).zip (sourcePeelingOrder D).tail).filter
        fun e ↦ !decide (D.Adj e.1 e.2) := by
  rfl

/-- Repaired output digraph of Algorithm 1: keeps `D` together with the consecutive edges along
`sourcePeelingOrder D` (equivalently `D` plus `sourcePeelingAddedEdges D`). -/
def connectDAGBySourcePeeling (D : Digraph V) [DecidableRel D.Adj] : Digraph V where
  Adj u v := D.Adj u v ∨ (u, v) ∈ (sourcePeelingOrder D).zip (sourcePeelingOrder D).tail

@[simp]
theorem connectDAGBySourcePeeling_adj (D : Digraph V) [DecidableRel D.Adj] (u v : V) :
    (connectDAGBySourcePeeling D).Adj u v ↔
      D.Adj u v ∨ (u, v) ∈ (sourcePeelingOrder D).zip (sourcePeelingOrder D).tail := by
  rfl

/-- `sourcePeelingLayers` terminates in at most `S.card` iterations on any DAG. -/
theorem sourcePeelingLayers_length_le {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsAcyclic)
    (S : Finset V) : (sourcePeelingLayers D S).length ≤ S.card := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hS : S.Nonempty
    · have hne := inducedSources_nonempty hD hS
      rw [sourcePeelingLayers_of_nonempty D hne, List.length_cons]
      have hih := ih _ (sdiff_inducedSources_ssubset hne)
      have hcard := Finset.card_sdiff_add_card_eq_card
        (show inducedSources D S ⊆ S by rw [inducedSources_def]; exact Finset.filter_subset _ S)
      have hpos : 0 < (inducedSources D S).card := hne.card_pos
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.1 hS, sourcePeelingLayers]
      simp [inducedSources_def]

/-- The source-peeling loop on all vertices executes at most `Fintype.card V` times. -/
theorem sourcePeelingLayers_univ_length_le {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsAcyclic) : (sourcePeelingLayers D Finset.univ).length ≤ Fintype.card V := by
  simpa using sourcePeelingLayers_length_le hD Finset.univ

private lemma flatten_sourcePeelingLayers_nodup_and_mem {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsAcyclic) (S : Finset V) :
    (sourcePeelingLayers D S).flatten.Nodup ∧
      ∀ v : V, v ∈ (sourcePeelingLayers D S).flatten ↔ v ∈ S := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hS : S.Nonempty
    · have hne := inducedSources_nonempty hD hS
      obtain ⟨hrest_nodup, hrest_mem⟩ := ih _ (sdiff_inducedSources_ssubset hne)
      rw [sourcePeelingLayers_of_nonempty D hne, List.flatten_cons]
      refine ⟨List.nodup_append.2 ⟨Finset.sort_nodup _ _, hrest_nodup, ?_⟩, fun v ↦ ?_⟩
      · intro a ha b hb hab; subst hab
        exact (Finset.mem_sdiff.1 ((hrest_mem a).1 hb)).2 ((Finset.mem_sort _).1 ha)
      · rw [List.mem_append, Finset.mem_sort, hrest_mem, Finset.mem_sdiff]
        exact ⟨fun h ↦ h.elim (fun hs ↦ Finset.filter_subset _ S hs) (fun hs ↦ hs.1),
          fun hv ↦ by by_cases h1 : v ∈ inducedSources D S <;> simp [hv, h1]⟩
    · rw [Finset.not_nonempty_iff_eq_empty.1 hS, sourcePeelingLayers]
      simp [inducedSources_def]

/-- `sourcePeelingOrder D` has no duplicates. -/
theorem sourcePeelingOrder_nodup {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsAcyclic) :
    (sourcePeelingOrder D).Nodup :=
  (flatten_sourcePeelingLayers_nodup_and_mem hD Finset.univ).1

/-- Every vertex appears in `sourcePeelingOrder D`. -/
theorem mem_sourcePeelingOrder {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsAcyclic) (v : V) :
    v ∈ sourcePeelingOrder D :=
  ((flatten_sourcePeelingLayers_nodup_and_mem hD Finset.univ).2 v).2 (Finset.mem_univ v)

/-- `sourcePeelingOrder D` has length `Fintype.card V`. -/
theorem sourcePeelingOrder_length {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsAcyclic) :
    (sourcePeelingOrder D).length = Fintype.card V := by
  have hset : (sourcePeelingOrder D).toFinset = Finset.univ := by
    ext v; simp [mem_sourcePeelingOrder hD v]
  rw [← List.toFinset_card_of_nodup (sourcePeelingOrder_nodup hD), hset, Finset.card_univ]

private lemma idxOf_lt_idxOf_flatten_of_adj {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsAcyclic) (S : Finset V) {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : D.Adj u v) :
    (sourcePeelingLayers D S).flatten.idxOf u < (sourcePeelingLayers D S).flatten.idxOf v := by
  induction S using Finset.strongInduction with
  | H S ih =>
    have hne := inducedSources_nonempty hD ⟨u, hu⟩
    have hv_not_src : v ∉ inducedSources D S :=
      fun hvs ↦ (mem_inducedSources_iff D S v).1 hvs |>.2 u hu huv
    have hv_not_sort : v ∉ (inducedSources D S).sort (· ≤ ·) := by rwa [Finset.mem_sort]
    rw [sourcePeelingLayers_of_nonempty D hne, List.flatten_cons]
    set A := (inducedSources D S).sort (· ≤ ·)
    rw [List.idxOf_append_of_notMem hv_not_sort]
    by_cases hu_src : u ∈ inducedSources D S
    · have hu_sort : u ∈ A := (Finset.mem_sort _).2 hu_src
      rw [List.idxOf_append_of_mem hu_sort]
      have hlt := List.idxOf_lt_length_of_mem hu_sort
      omega
    · have hu_not_sort : u ∉ A := by rwa [Finset.mem_sort]
      rw [List.idxOf_append_of_notMem hu_not_sort]
      have hih := ih _ (sdiff_inducedSources_ssubset hne)
        (Finset.mem_sdiff.2 ⟨hu, hu_src⟩) (Finset.mem_sdiff.2 ⟨hv, hv_not_src⟩)
      omega

/-- Equivalence `V ≃ Fin (Fintype.card V)` indexing vertices in `sourcePeelingOrder D`. -/
noncomputable def sourcePeelingEquiv (D : Digraph V) [DecidableRel D.Adj] (hD : D.IsAcyclic) :
    V ≃ Fin (Fintype.card V) :=
  (Equiv.ofBijective
    (fun i : Fin (Fintype.card V) ↦
      (sourcePeelingOrder D)[i.1]'(by rw [sourcePeelingOrder_length hD]; exact i.2))
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun _ _ hij ↦ Fin.ext ((List.Nodup.getElem_inj_iff (sourcePeelingOrder_nodup hD)).1 hij),
        by simp⟩)).symm

@[simp]
theorem sourcePeelingEquiv_symm_apply (D : Digraph V) [DecidableRel D.Adj] (hD : D.IsAcyclic)
    (i : Fin (Fintype.card V)) :
    (sourcePeelingEquiv D hD).symm i =
      (sourcePeelingOrder D)[i.1]'(by rw [sourcePeelingOrder_length hD]; exact i.2) := by
  rfl

private lemma sourcePeelingEquiv_val_eq_idxOf (D : Digraph V) [DecidableRel D.Adj]
    (hD : D.IsAcyclic) (v : V) :
    ((sourcePeelingEquiv D hD v) : ℕ) = (sourcePeelingOrder D).idxOf v := by
  set i := sourcePeelingEquiv D hD v
  have hv : (sourcePeelingEquiv D hD).symm i = v := (sourcePeelingEquiv D hD).symm_apply_apply v
  rw [sourcePeelingEquiv_symm_apply] at hv
  have hidx := (sourcePeelingOrder_nodup hD).idxOf_getElem i.1
    (by rw [sourcePeelingOrder_length hD]; exact i.2)
  rw [hv] at hidx
  exact hidx.symm

/-- Every edge of `D` goes strictly forward under `sourcePeelingEquiv D hD`. -/
theorem sourcePeelingEquiv_lt_of_adj {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsAcyclic)
    {u v : V} (huv : D.Adj u v) :
    sourcePeelingEquiv D hD u < sourcePeelingEquiv D hD v := by
  rw [Fin.lt_def, sourcePeelingEquiv_val_eq_idxOf, sourcePeelingEquiv_val_eq_idxOf,
    sourcePeelingOrder_def]
  exact idxOf_lt_idxOf_flatten_of_adj hD Finset.univ (Finset.mem_univ u) (Finset.mem_univ v) huv

private lemma mem_zip_tail_iff {α : Type*} (l : List α) (u v : α) :
    (u, v) ∈ l.zip l.tail ↔ ∃ (i : ℕ) (hi : i + 1 < l.length), l[i] = u ∧ l[i + 1] = v := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b s =>
      rw [List.tail_cons] at ih
      rw [List.tail_cons, List.zip_cons_cons, List.mem_cons, ih]
      refine ⟨?_, ?_⟩
      · rintro (h | ⟨i, hi, h1, h2⟩)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact ⟨0, by simp, rfl, rfl⟩
        · exact ⟨i + 1, Nat.succ_lt_succ hi, h1, h2⟩
      · rintro ⟨i, hi, h1, h2⟩
        cases i with
        | zero => exact Or.inl (Prod.ext h1.symm h2.symm)
        | succ k => exact Or.inr ⟨k, Nat.lt_of_succ_lt_succ hi, h1, h2⟩

private lemma nodup_zip_tail {α : Type*} {l : List α} (hl : l.Nodup) : (l.zip l.tail).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b s =>
      rw [List.nodup_cons] at hl
      rw [List.tail_cons, List.zip_cons_cons, List.nodup_cons]
      exact ⟨fun hm ↦ hl.1 (List.of_mem_zip hm).1, ih hl.2⟩

/-- `D` is a subdigraph of `connectDAGBySourcePeeling D`. -/
theorem le_connectDAGBySourcePeeling (D : Digraph V) [DecidableRel D.Adj] :
    D ≤ connectDAGBySourcePeeling D := fun _ _ huv ↦ Or.inl huv

/-- Every edge of `connectDAGBySourcePeeling D` respects `sourcePeelingEquiv D hD`. -/
theorem connectDAGBySourcePeeling_lt_of_adj {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsAcyclic) {u v : V} (huv : (connectDAGBySourcePeeling D).Adj u v) :
    sourcePeelingEquiv D hD u < sourcePeelingEquiv D hD v := by
  rw [connectDAGBySourcePeeling_adj] at huv
  rcases huv with huv | huv
  · exact sourcePeelingEquiv_lt_of_adj hD huv
  · obtain ⟨i, hi, rfl, rfl⟩ := (mem_zip_tail_iff _ _ _).1 huv
    rw [Fin.lt_def, sourcePeelingEquiv_val_eq_idxOf, sourcePeelingEquiv_val_eq_idxOf,
      (sourcePeelingOrder_nodup hD).idxOf_getElem i (Nat.lt_of_succ_lt hi),
      (sourcePeelingOrder_nodup hD).idxOf_getElem (i + 1) hi]
    omega

/-- `connectDAGBySourcePeeling D` preserves acyclicity. -/
theorem isAcyclic_connectDAGBySourcePeeling {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsAcyclic) : (connectDAGBySourcePeeling D).IsAcyclic :=
  Digraph.isAcyclic_iff_exists_equiv_fin.2
    ⟨sourcePeelingEquiv D hD, fun _ _ huv ↦ connectDAGBySourcePeeling_lt_of_adj hD huv⟩

/-- `sourcePeelingEquiv D hD` realizes a Hamiltonian path in `connectDAGBySourcePeeling D`. -/
theorem connectDAGBySourcePeeling_hamiltonian {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsAcyclic) (i : ℕ) (hi : i + 1 < Fintype.card V) :
    (connectDAGBySourcePeeling D).Adj
      ((sourcePeelingEquiv D hD).symm ⟨i, Nat.lt_of_succ_lt hi⟩)
      ((sourcePeelingEquiv D hD).symm ⟨i + 1, hi⟩) := by
  rw [connectDAGBySourcePeeling_adj]
  refine Or.inr ((mem_zip_tail_iff _ _ _).2
    ⟨i, by rw [sourcePeelingOrder_length hD]; exact hi, ?_, ?_⟩) <;>
    simp [sourcePeelingEquiv_symm_apply]

private lemma reflTransGen_connectDAG_of_le {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsAcyclic) {a b : ℕ} (hab : a ≤ b) (hb : b < Fintype.card V) :
    Relation.ReflTransGen (connectDAGBySourcePeeling D).Adj
      ((sourcePeelingEquiv D hD).symm ⟨a, lt_of_le_of_lt hab hb⟩)
      ((sourcePeelingEquiv D hD).symm ⟨b, hb⟩) := by
  induction b with
  | zero => obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab; exact Relation.ReflTransGen.refl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact Relation.ReflTransGen.refl
    · exact (ih (Nat.lt_succ_iff.1 hlt) (Nat.lt_of_succ_lt hb)).tail
        (connectDAGBySourcePeeling_hamiltonian hD k hb)

/-- `connectDAGBySourcePeeling D` is a unilaterally connected DAG (`IsConnectedDAG`). -/
theorem isConnectedDAG_connectDAGBySourcePeeling {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsAcyclic) : IsConnectedDAG (connectDAGBySourcePeeling D) := by
  rw [isConnectedDAG_iff]
  refine ⟨isAcyclic_connectDAGBySourcePeeling hD, fun u v ↦ ?_⟩
  set i := sourcePeelingEquiv D hD u
  set j := sourcePeelingEquiv D hD v
  rcases le_total i.1 j.1 with hij | hji
  · exact Or.inl (by simpa [i, j] using reflTransGen_connectDAG_of_le hD hij j.2)
  · exact Or.inr (by simpa [i, j] using reflTransGen_connectDAG_of_le hD hji i.2)

/-- `sourcePeelingEquiv D hD` is the unique Hamiltonian path of `connectDAGBySourcePeeling D`. -/
theorem connectDAGBySourcePeeling_hamiltonian_unique {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsAcyclic) :
    ∃! σ : V ≃ Fin (Fintype.card V), ∀ (i : ℕ) (hi : i + 1 < Fintype.card V),
      (connectDAGBySourcePeeling D).Adj
        (σ.symm ⟨i, Nat.lt_of_succ_lt hi⟩) (σ.symm ⟨i + 1, hi⟩) := by
  refine ⟨sourcePeelingEquiv D hD, connectDAGBySourcePeeling_hamiltonian hD, fun τ hτ ↦ ?_⟩
  set σ₀ := sourcePeelingEquiv D hD
  have hstep : ∀ (i : ℕ) (hi : i + 1 < Fintype.card V),
      (σ₀ (τ.symm ⟨i, Nat.lt_of_succ_lt hi⟩)).1 < (σ₀ (τ.symm ⟨i + 1, hi⟩)).1 :=
    fun i hi ↦ Fin.lt_def.1 (connectDAGBySourcePeeling_lt_of_adj hD (hτ i hi))
  have hle : ∀ (i : ℕ) (hi : i < Fintype.card V), i ≤ (σ₀ (τ.symm ⟨i, hi⟩)).1 := by
    intro i; induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih => intro hk; have := ih (Nat.lt_of_succ_lt hk); have := hstep k hk; omega
  have hge : ∀ (d i : ℕ) (hi : i < Fintype.card V),
      Fintype.card V - 1 - i = d → (σ₀ (τ.symm ⟨i, hi⟩)).1 ≤ i := by
    intro d; induction d with
    | zero => intro i hi hd; have := (σ₀ (τ.symm ⟨i, hi⟩)).2; omega
    | succ d ih =>
      intro i hi hd
      have hs : i + 1 < Fintype.card V := by omega
      have := ih (i + 1) hs (by omega); have := hstep i hs; omega
  have hsymm : ∀ i : Fin (Fintype.card V), σ₀ (τ.symm i) = i := by
    intro i; apply Fin.ext
    have h1 := hle i.1 i.2
    have h2 := hge (Fintype.card V - 1 - i.1) i.1 i.2 rfl
    change i.1 ≤ (σ₀ (τ.symm ⟨i.1, i.2⟩)).1 at h1
    change (σ₀ (τ.symm ⟨i.1, i.2⟩)).1 ≤ i.1 at h2
    rw [Fin.eta] at h1 h2; omega
  exact Equiv.ext fun v ↦ (hsymm (τ v)).symm.trans (by simp)

/-- The added edges in `sourcePeelingAddedEdges D` are pairwise distinct. -/
theorem sourcePeelingAddedEdges_nodup {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsAcyclic) :
    (sourcePeelingAddedEdges D).Nodup := by
  rw [sourcePeelingAddedEdges_def]
  exact (nodup_zip_tail (sourcePeelingOrder_nodup hD)).filter _

/-- At most `Fintype.card V - 1` edges are added by Algorithm 1. -/
theorem sourcePeelingAddedEdges_length_le {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsAcyclic) : (sourcePeelingAddedEdges D).length ≤ Fintype.card V - 1 := by
  rw [sourcePeelingAddedEdges_def]
  calc (((sourcePeelingOrder D).zip (sourcePeelingOrder D).tail).filter _).length
      ≤ ((sourcePeelingOrder D).zip (sourcePeelingOrder D).tail).length :=
        List.length_filter_le _ _
    _ = min (sourcePeelingOrder D).length (sourcePeelingOrder D).tail.length := List.length_zip
    _ ≤ (sourcePeelingOrder D).tail.length := min_le_right _ _
    _ = (sourcePeelingOrder D).length - 1 := List.length_tail
    _ = Fintype.card V - 1 := by rw [sourcePeelingOrder_length hD]

/-- Every edge in `sourcePeelingAddedEdges D` is absent from `D` and is a consecutive super-diagonal
edge in `sourcePeelingEquiv D hD`. -/
theorem sourcePeelingAddedEdges_spec {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsAcyclic)
    {e : V × V} (he : e ∈ sourcePeelingAddedEdges D) :
    ¬ D.Adj e.1 e.2 ∧ ∃ (i : ℕ) (hi : i + 1 < Fintype.card V),
      e = ((sourcePeelingEquiv D hD).symm ⟨i, Nat.lt_of_succ_lt hi⟩,
        (sourcePeelingEquiv D hD).symm ⟨i + 1, hi⟩) := by
  rw [sourcePeelingAddedEdges_def, List.mem_filter] at he
  obtain ⟨i, hi, h1, h2⟩ := (mem_zip_tail_iff _ _ _).1 he.1
  refine ⟨by simpa using he.2, i, by rwa [← sourcePeelingOrder_length hD], ?_⟩
  ext <;> simp [sourcePeelingEquiv_symm_apply, h1, h2]

/-- `connectDAGBySourcePeeling D` consists strictly of `D` plus `sourcePeelingAddedEdges D`. -/
theorem connectDAGBySourcePeeling_adj_iff_mem_addedEdges {D : Digraph V} [DecidableRel D.Adj]
    (u v : V) :
    (connectDAGBySourcePeeling D).Adj u v ↔ D.Adj u v ∨ (u, v) ∈ sourcePeelingAddedEdges D := by
  rw [connectDAGBySourcePeeling_adj, sourcePeelingAddedEdges_def, List.mem_filter]
  by_cases huv : D.Adj u v <;> simp [huv]

end SourcePeelingAlgorithm

section GeneralZeroPaddingDeterminant

/-- Vertex count `N + (K + 1) * M` of a general zero-padded DAG with `K` padded connecting paths
and a padded return path of `M` added vertices each. -/
theorem card_generalZeroPad_vertices (N K M : ℕ) :
    Fintype.card (Fin N ⊕ (Fin (K + 1) × Fin M)) = N + (K + 1) * M := by
  simp [Fintype.card_sum, Fintype.card_prod]

/-- Vertex count `N + K * M` of a zero-padded connected DAG before adding the return path. -/
theorem card_generalConnectedZeroPad_vertices (N K M : ℕ) :
    Fintype.card (Fin N ⊕ (Fin K × Fin M)) = N + K * M := by
  simp [Fintype.card_sum, Fintype.card_prod]

private lemma det_upperTriangular_with_corner {R : Type*} [CommRing R] {P : ℕ}
    (T : Matrix (Fin (P + 1)) (Fin (P + 1)) R)
    (hupper : ∀ i j : Fin (P + 1), i.1 < P → j.1 ≤ i.1 → T i j = 0)
    (hlast : ∀ j : Fin (P + 1), 0 < j.1 → T (Fin.last P) j = 0) :
    T.det = (-1 : R) ^ P * T (Fin.last P) 0 * ∏ i : Fin P, T (Fin.castSucc i) (Fin.succ i) := by
  rw [Matrix.det_succ_row T (Fin.last P)]
  have hsum :
      (∑ j : Fin (P + 1), (-1 : R) ^ ((Fin.last P : ℕ) + (j : ℕ)) * T (Fin.last P) j *
          (T.submatrix (Fin.last P).succAbove j.succAbove).det) =
        (-1 : R) ^ P * T (Fin.last P) 0 *
          (T.submatrix (Fin.last P).succAbove (0 : Fin (P + 1)).succAbove).det := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj; simp [hlast j (Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.2 hj))]
    · simp
  rw [hsum]
  set S : Matrix (Fin P) (Fin P) R :=
    T.submatrix (Fin.last P).succAbove (0 : Fin (P + 1)).succAbove
  have hcast : ∀ i : Fin P, (Fin.last P).succAbove i = Fin.castSucc i := by
    intro i; simp [Fin.succAbove]
  have htri : S.BlockTriangular id := fun i j hij ↦ by
    change T ((Fin.last P).succAbove i) ((0 : Fin (P + 1)).succAbove j) = 0
    rw [hcast i, Fin.succAbove_zero_apply]
    exact hupper i.castSucc j.succ i.2 hij
  have hS : S.det = ∏ i : Fin P, T (Fin.castSucc i) (Fin.succ i) := by
    rw [htri.det_eq_prod_diag Function.injective_id]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change T ((Fin.last P).succAbove i) ((0 : Fin (P + 1)).succAbove i) = _
    rw [hcast i, Fin.succAbove_zero_apply]
  rw [hS]

private lemma mul_add_lt_mul_add_of_lt {m a b c d : ℕ} (hb : b < m) (h : a < c) :
    m * a + b < m * c + d := by
  have h1 : m * a + b < m * a + m := Nat.add_lt_add_left hb (m * a)
  have h2 : m * a + m = m * (a + 1) := (Nat.mul_succ m a).symm
  have h3 : m * (a + 1) ≤ m * c := Nat.mul_le_mul_left m h
  omega

private lemma mul_add_eq_mul_add_iff {m a b c d : ℕ} (hb : b < m) (hd : d < m)
    (h : m * a + b = m * c + d) : a = c ∧ b = d := by
  rcases lt_trichotomy a c with hlt | rfl | hgt
  · exact absurd h (Nat.ne_of_lt (mul_add_lt_mul_add_of_lt hb hlt))
  · exact ⟨rfl, by omega⟩
  · exact absurd h.symm (Nat.ne_of_lt (mul_add_lt_mul_add_of_lt hd hgt))

/-- Key weight `(M + 1) * basePos x + subPos x` ordering original vertices and inserted padding
paths into the Hamiltonian cycle order on `Fin N ⊕ (Fin (K + 1) × Fin M)`. -/
def generalZeroPadWeight (N K M : ℕ) (addedEdges : Fin K → Fin N × Fin N) :
    Fin N ⊕ (Fin (K + 1) × Fin M) → ℕ
  | Sum.inl i => (M + 1) * i.1
  | Sum.inr (r, j) =>
      (M + 1) * (if hr : r.1 < K then (addedEdges ⟨r.1, hr⟩).1.1 else N - 1) + (j.1 + 1)

private def gzpBase (N K : ℕ) (addedEdges : Fin K → Fin N × Fin N) {M : ℕ} :
    Fin N ⊕ (Fin (K + 1) × Fin M) → ℕ
  | Sum.inl i => i.1
  | Sum.inr (r, _) => if hr : r.1 < K then (addedEdges ⟨r.1, hr⟩).1.1 else N - 1

private def gzpSub {N K M : ℕ} : Fin N ⊕ (Fin (K + 1) × Fin M) → ℕ
  | Sum.inl _ => 0
  | Sum.inr (_, j) => j.1 + 1

private lemma gzpWeight_eq (N K M : ℕ) (addedEdges : Fin K → Fin N × Fin N)
    (x : Fin N ⊕ (Fin (K + 1) × Fin M)) :
    generalZeroPadWeight N K M addedEdges x = (M + 1) * gzpBase N K addedEdges x + gzpSub x := by
  rcases x with i | ⟨r, j⟩ <;> rfl

private lemma gzpSub_lt {N K M : ℕ} (x : Fin N ⊕ (Fin (K + 1) × Fin M)) : gzpSub x < M + 1 := by
  rcases x with _ | ⟨_, j⟩
  · exact Nat.succ_pos M
  · exact Nat.succ_lt_succ j.2

private lemma generalZeroPadWeight_injective {N K M : ℕ} (addedEdges : Fin K → Fin N × Fin N)
    (hpos : ∀ r : Fin K, (addedEdges r).1.1 + 1 < N)
    (hsd : ∀ r : Fin K, (addedEdges r).2.1 = (addedEdges r).1.1 + 1)
    (hInj : Function.Injective addedEdges) :
    Function.Injective (generalZeroPadWeight N K M addedEdges) := by
  intro x y hxy
  rw [gzpWeight_eq, gzpWeight_eq] at hxy
  obtain ⟨hbase, hsub⟩ := mul_add_eq_mul_add_iff (gzpSub_lt x) (gzpSub_lt y) hxy
  rcases x with i₁ | ⟨r₁, j₁⟩ <;> rcases y with i₂ | ⟨r₂, j₂⟩
  · exact congrArg Sum.inl (Fin.ext hbase)
  · simp [gzpSub] at hsub
  · simp [gzpSub] at hsub
  · have hj : j₁ = j₂ := Fin.ext (by simpa [gzpSub] using hsub)
    subst hj; congr 1; refine Prod.ext ?_ rfl
    by_cases hr₁ : r₁.1 < K <;> by_cases hr₂ : r₂.1 < K
    · simp only [gzpBase, hr₁, hr₂, dite_true] at hbase
      have h1 : (addedEdges ⟨r₁.1, hr₁⟩).1 = (addedEdges ⟨r₂.1, hr₂⟩).1 := Fin.ext hbase
      have h2 : (addedEdges ⟨r₁.1, hr₁⟩).2 = (addedEdges ⟨r₂.1, hr₂⟩).2 :=
        Fin.ext (by rw [hsd, hsd, hbase])
      exact Fin.ext (Fin.mk.inj (hInj (Prod.ext h1 h2)))
    · simp only [gzpBase, hr₁, hr₂, dite_true, dite_false] at hbase
      have := hpos ⟨r₁.1, hr₁⟩; omega
    · simp only [gzpBase, hr₁, hr₂, dite_true, dite_false] at hbase
      have := hpos ⟨r₂.1, hr₂⟩; omega
    · have hr₁_eq : r₁.1 = K := Nat.eq_of_le_of_lt_succ (Nat.not_lt.1 hr₁) r₁.2
      have hr₂_eq : r₂.1 = K := Nat.eq_of_le_of_lt_succ (Nat.not_lt.1 hr₂) r₂.2
      exact Fin.ext (hr₁_eq.trans hr₂_eq.symm)

/-- Explicit Hamiltonian-cycle numbering of `Fin N ⊕ (Fin (K + 1) × Fin M)` placing each
`M`-vertex padding path `(r, 0) → ⋯ → (r, M - 1)` directly between `u` and `v` for
`addedEdges r = (u, v)`, and the return path after `N - 1`. -/
noncomputable def generalZeroPadOrderEquiv {N K M : ℕ} (addedEdges : Fin K → Fin N × Fin N)
    (hpos : ∀ r : Fin K, (addedEdges r).1.1 + 1 < N)
    (hsd : ∀ r : Fin K, (addedEdges r).2.1 = (addedEdges r).1.1 + 1)
    (hInj : Function.Injective addedEdges) :
    (Fin N ⊕ (Fin (K + 1) × Fin M)) ≃ Fin (N + (K + 1) * M) :=
  let w := generalZeroPadWeight N K M addedEdges
  let hw := generalZeroPadWeight_injective addedEdges hpos hsd hInj
  let S : Finset ℕ := Finset.univ.image w
  let hcard : S.card = N + (K + 1) * M := by
    rw [Finset.card_image_of_injective _ hw, Finset.card_univ, card_generalZeroPad_vertices]
  (Equiv.ofInjective w hw).trans
    ((Equiv.subtypeEquivRight (fun y ↦ by simp [S])).trans
      (S.orderIsoOfFin hcard).symm.toEquiv)

private lemma gzpEquiv_lt_iff {N K M : ℕ} (addedEdges : Fin K → Fin N × Fin N)
    (hpos : ∀ r : Fin K, (addedEdges r).1.1 + 1 < N)
    (hsd : ∀ r : Fin K, (addedEdges r).2.1 = (addedEdges r).1.1 + 1)
    (hInj : Function.Injective addedEdges) (x y : Fin N ⊕ (Fin (K + 1) × Fin M)) :
    generalZeroPadOrderEquiv addedEdges hpos hsd hInj x <
        generalZeroPadOrderEquiv addedEdges hpos hsd hInj y ↔
      generalZeroPadWeight N K M addedEdges x < generalZeroPadWeight N K M addedEdges y := by
  dsimp [generalZeroPadOrderEquiv]
  rw [OrderIso.lt_iff_lt]; rfl

private lemma gzpEquiv_val_zero {N K M : ℕ} (hN : 0 < N) (addedEdges : Fin K → Fin N × Fin N)
    (hpos : ∀ r : Fin K, (addedEdges r).1.1 + 1 < N)
    (hsd : ∀ r : Fin K, (addedEdges r).2.1 = (addedEdges r).1.1 + 1)
    (hInj : Function.Injective addedEdges) :
    ((generalZeroPadOrderEquiv (M := M) addedEdges hpos hsd hInj (Sum.inl ⟨0, hN⟩) :
        Fin (N + (K + 1) * M)) : ℕ) = 0 := by
  set e := generalZeroPadOrderEquiv (M := M) addedEdges hpos hsd hInj
  have hmin : ∀ y, e (Sum.inl ⟨0, hN⟩) ≤ e y := fun y ↦ by
    rw [← not_lt, gzpEquiv_lt_iff]; simp [generalZeroPadWeight]
  have h0 := hmin (e.symm ⟨0, Nat.add_pos_left hN _⟩)
  rw [e.apply_symm_apply] at h0
  exact Nat.eq_zero_of_le_zero h0

private lemma gzpEquiv_val_last {N K M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (addedEdges : Fin K → Fin N × Fin N) (hpos : ∀ r : Fin K, (addedEdges r).1.1 + 1 < N)
    (hsd : ∀ r : Fin K, (addedEdges r).2.1 = (addedEdges r).1.1 + 1)
    (hInj : Function.Injective addedEdges) :
    ((generalZeroPadOrderEquiv addedEdges hpos hsd hInj
        (Sum.inr (Fin.last K, ⟨M - 1, Nat.sub_lt hM one_pos⟩)) :
        Fin (N + (K + 1) * M)) : ℕ) = N + (K + 1) * M - 1 := by
  set e := generalZeroPadOrderEquiv addedEdges hpos hsd hInj
  set lastV : Fin N ⊕ (Fin (K + 1) × Fin M) :=
    Sum.inr (Fin.last K, ⟨M - 1, Nat.sub_lt hM one_pos⟩)
  have hmax : ∀ y, e y ≤ e lastV := fun y ↦ by
    rw [← not_lt, gzpEquiv_lt_iff]; refine not_lt.2 ?_
    rw [gzpWeight_eq, gzpWeight_eq]
    have hb : gzpBase N K addedEdges y ≤ N - 1 := by
      rcases y with i | ⟨r, j⟩
      · exact Nat.le_pred_of_lt i.2
      · by_cases hr : r.1 < K
        · simp only [gzpBase, hr, dite_true]
          exact Nat.le_pred_of_lt (Nat.lt_of_succ_lt (hpos ⟨r.1, hr⟩))
        · simp [gzpBase, hr]
    have hs : gzpSub y ≤ M := Nat.le_of_lt_succ (gzpSub_lt y)
    have hlb : gzpBase N K addedEdges lastV = N - 1 := by simp [lastV, gzpBase]
    have hls : gzpSub lastV = M := by simp only [lastV, gzpSub]; omega
    rw [hlb, hls]
    exact Nat.add_le_add (Nat.mul_le_mul_left (M + 1) hb) hs
  have h1 := hmax (e.symm ⟨N + (K + 1) * M - 1, Nat.sub_lt (Nat.add_pos_left hN _) one_pos⟩)
  rw [e.apply_symm_apply] at h1
  have h2 : (e lastV).1 < N + (K + 1) * M := (e lastV).2
  change N + (K + 1) * M - 1 ≤ (e lastV).1 at h1
  omega

private lemma generalZeroPad_succ_spec {N K M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (D : Digraph (Fin N)) (addedEdges : Fin K → Fin N × Fin N)
    (hpos : ∀ r : Fin K, (addedEdges r).1.1 + 1 < N)
    (hsd : ∀ r : Fin K, (addedEdges r).2.1 = (addedEdges r).1.1 + 1)
    (hInj : Function.Injective addedEdges)
    (hCov : ∀ (i : ℕ) (hi : i + 1 < N), D.Adj ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ ∨
      ∃ r : Fin K, addedEdges r = (⟨i, Nat.lt_of_succ_lt hi⟩, ⟨i + 1, hi⟩))
    (p : Fin (N + (K + 1) * M)) (hp : p.1 + 1 < N + (K + 1) * M) :
    (generalZeroPadDigraph D K addedEdges M).Adj
      ((generalZeroPadOrderEquiv addedEdges hpos hsd hInj).symm p)
      ((generalZeroPadOrderEquiv addedEdges hpos hsd hInj).symm ⟨p.1 + 1, hp⟩) := by
  classical
  set e := generalZeroPadOrderEquiv addedEdges hpos hsd hInj
  set x := e.symm p; set y := e.symm ⟨p.1 + 1, hp⟩
  have hw := generalZeroPadWeight_injective (M := M) addedEdges hpos hsd hInj
  have huniq : ∀ y',
      generalZeroPadWeight N K M addedEdges x < generalZeroPadWeight N K M addedEdges y' →
      (∀ z, generalZeroPadWeight N K M addedEdges x < generalZeroPadWeight N K M addedEdges z →
        generalZeroPadWeight N K M addedEdges y' ≤ generalZeroPadWeight N K M addedEdges z) →
      y = y' := by
    intro y' hy'_gt hy'_min
    have hxy : e x < e y := by simp [x, y, Fin.lt_def]
    have hy' : e x < e y' := (gzpEquiv_lt_iff addedEdges hpos hsd hInj x y').2 hy'_gt
    have hle : (⟨p.1 + 1, hp⟩ : Fin (N + (K + 1) * M)) ≤ e y' := by
      change p.1 + 1 ≤ (e y').1
      have : (e x).1 < (e y').1 := hy'; simp only [x, e.apply_symm_apply] at this; exact this
    have h1 :
        generalZeroPadWeight N K M addedEdges y ≤ generalZeroPadWeight N K M addedEdges y' := by
      rw [← not_lt, ← gzpEquiv_lt_iff addedEdges hpos hsd hInj]
      exact not_lt.2 (by change e y ≤ e y'; dsimp [y]; rwa [e.apply_symm_apply])
    exact hw (le_antisymm h1 (hy'_min y ((gzpEquiv_lt_iff _ _ _ _ _ _).1 hxy)))
  have hplus1 : ∀ y', generalZeroPadWeight N K M addedEdges y' =
      generalZeroPadWeight N K M addedEdges x + 1 → y = y' :=
    fun y' hy' ↦ huniq y' (by omega) fun z hz ↦ by omega
  rcases hx_cases : x with u | ⟨r, i⟩
  · by_cases hex : ∃ r : Fin K, (addedEdges r).1 = u
    · obtain ⟨r, hr⟩ := hex
      have hy := hplus1 (Sum.inr (r.castSucc, ⟨0, hM⟩))
        (by simp [hx_cases, generalZeroPadWeight, hr])
      rw [hy, generalZeroPadDigraph_adj_inl_inr]; exact ⟨rfl, Or.inl ⟨r.isLt, by simpa using hr⟩⟩
    · by_cases hu : u.1 + 1 < N
      · set y' : Fin N ⊕ (Fin (K + 1) × Fin M) := Sum.inl ⟨u.1 + 1, hu⟩
        have hgt : generalZeroPadWeight N K M addedEdges x <
            generalZeroPadWeight N K M addedEdges y' := by
          simp only [hx_cases, y', generalZeroPadWeight]
          exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self u.1) (Nat.succ_pos M)
        have hy : y = y' := by
          refine huniq y' hgt fun z hz ↦ ?_
          rw [gzpWeight_eq, gzpWeight_eq] at hz ⊢
          rcases z with w | ⟨r, j⟩
          · simp only [hx_cases, gzpBase, gzpSub, add_zero] at hz
            have hlt : u.1 < w.1 := Nat.lt_of_mul_lt_mul_left hz
            exact Nat.mul_le_mul_left (M + 1) hlt
          · have hbase_ge : u.1 + 1 ≤ gzpBase N K addedEdges (Sum.inr (r, j)) := by
              by_contra hlt; push Not at hlt
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hlt) with hs | heq
              · have := mul_add_lt_mul_add_of_lt (d := 0)
                  (gzpSub_lt (N := N) (Sum.inr (r, j))) hs
                rw [hx_cases] at hz
                change (M + 1) * u.1 + 0 < _ at hz
                omega
              · by_cases hr : r.1 < K
                · simp only [gzpBase, hr, dite_true] at heq; exact hex ⟨⟨r.1, hr⟩, Fin.ext heq⟩
                · simp only [gzpBase, hr, dite_false] at heq; omega
            simp only [y', gzpBase, gzpSub, add_zero]
            exact le_add_of_le_of_nonneg (Nat.mul_le_mul_left (M + 1) hbase_ge) (Nat.zero_le _)
        rw [hy, generalZeroPadDigraph_adj_inl_inl]
        rcases hCov u.1 hu with hD_adj | ⟨r, hr⟩
        · exact Or.inl (by simpa [Fin.eta] using hD_adj)
        · exact False.elim (hex ⟨r, by simp [hr]⟩)
      · have hy := hplus1 (Sum.inr (Fin.last K, ⟨0, hM⟩)) (by
          simp only [hx_cases, generalZeroPadWeight, Fin.val_last, lt_self_iff_false, dite_false]
          have : u.1 = N - 1 := by omega
          rw [this])
        rw [hy, generalZeroPadDigraph_adj_inl_inr]; exact ⟨rfl, Or.inr ⟨rfl, by omega⟩⟩
  · by_cases hi : i.1 + 1 < M
    · have hy := hplus1 (Sum.inr (r, ⟨i.1 + 1, hi⟩))
        (by simp [hx_cases, generalZeroPadWeight]; omega)
      rw [hy, generalZeroPadDigraph_adj_inr_inr]; exact ⟨rfl, rfl⟩
    · by_cases hr : r.1 < K
      · have hy := hplus1 (Sum.inl (addedEdges ⟨r.1, hr⟩).2) (by
          simp only [hx_cases, generalZeroPadWeight, hr, dite_true, hsd ⟨r.1, hr⟩]
          rw [mul_add, mul_one]; omega)
        rw [hy, generalZeroPadDigraph_adj_inr_inl]; exact ⟨by omega, Or.inl ⟨hr, rfl⟩⟩
      · have hrK : r = Fin.last K := by
          have := r.2; exact Fin.ext (by simp only [Fin.val_last]; omega)
        have hi0 : i = ⟨M - 1, Nat.sub_lt hM one_pos⟩ :=
          Fin.ext (by dsimp; have := i.2; omega)
        have hlast := gzpEquiv_val_last hN hM addedEdges hpos hsd hInj
        have hx_val : (e x).1 = p.1 := by simp [x]
        rw [hx_cases, hrK, hi0] at hx_val
        change (e (Sum.inr (Fin.last K, ⟨M - 1, Nat.sub_lt hM one_pos⟩))).1 =
          N + (K + 1) * M - 1 at hlast
        omega

private lemma generalZeroPad_adj_lt_or_last {N K M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {D : Digraph (Fin N)} (hD : ∀ i j : Fin N, D.Adj i j → i < j)
    {addedEdges : Fin K → Fin N × Fin N} (hpos : ∀ r : Fin K, (addedEdges r).1.1 + 1 < N)
    (hsd : ∀ r : Fin K, (addedEdges r).2.1 = (addedEdges r).1.1 + 1)
    (hInj : Function.Injective addedEdges) {x y : Fin N ⊕ (Fin (K + 1) × Fin M)}
    (hadj : (generalZeroPadDigraph D K addedEdges M).Adj x y) :
    generalZeroPadOrderEquiv addedEdges hpos hsd hInj x <
        generalZeroPadOrderEquiv addedEdges hpos hsd hInj y ∨
      ((generalZeroPadOrderEquiv addedEdges hpos hsd hInj x).1 = N + (K + 1) * M - 1 ∧
        (generalZeroPadOrderEquiv addedEdges hpos hsd hInj y).1 = 0) := by
  rcases x with u | ⟨r₁, i⟩ <;> rcases y with v | ⟨r₂, j⟩
  · rw [generalZeroPadDigraph_adj_inl_inl] at hadj
    rcases hadj with huv | ⟨h0, _⟩
    · refine Or.inl ((gzpEquiv_lt_iff _ _ _ _ _ _).2 ?_)
      simpa [generalZeroPadWeight] using Nat.mul_lt_mul_of_pos_left (hD u v huv) (Nat.succ_pos M)
    · exact False.elim (Nat.ne_of_gt hM h0)
  · rw [generalZeroPadDigraph_adj_inl_inr] at hadj
    refine Or.inl ((gzpEquiv_lt_iff _ _ _ _ _ _).2 ?_)
    rcases hadj with ⟨hj, ⟨hr, hu⟩ | ⟨rfl, hu⟩⟩
    · simp only [generalZeroPadWeight, hr, dite_true, hu, hj]; omega
    · simp only [generalZeroPadWeight, Fin.val_last, lt_self_iff_false, dite_false, hj]
      have := u.2; have : u.1 = N - 1 := by omega
      rw [this]; omega
  · rw [generalZeroPadDigraph_adj_inr_inl] at hadj
    rcases hadj with ⟨hi, ⟨hr, hv⟩ | ⟨rfl, hv⟩⟩
    · refine Or.inl ((gzpEquiv_lt_iff _ _ _ _ _ _).2 ?_)
      simp only [generalZeroPadWeight, hr, dite_true, ← hv, hsd ⟨r₁.1, hr⟩]
      rw [mul_add, mul_one]; omega
    · refine Or.inr ⟨?_, ?_⟩
      · have hi' : i = ⟨M - 1, Nat.sub_lt hM one_pos⟩ :=
          Fin.ext (by dsimp; have := i.2; omega)
        rw [hi']; exact gzpEquiv_val_last hN hM addedEdges hpos hsd hInj
      · rw [show v = ⟨0, hN⟩ from Fin.ext hv]
        exact gzpEquiv_val_zero hN addedEdges hpos hsd hInj
  · rw [generalZeroPadDigraph_adj_inr_inr] at hadj
    rcases hadj with ⟨rfl, hij⟩
    exact Or.inl ((gzpEquiv_lt_iff _ _ _ _ _ _).2 (by simp [generalZeroPadWeight]; omega))

/-- Determinant of the adjacency matrix of `generalZeroPadDigraph D K addedEdges M` equals
`(-1) ^ (N + (K + 1) * M - 1)`. -/
theorem det_generalZeroPadDigraph_adjMatrix {N K M : ℕ} (hN : 0 < N)
    {D : Digraph (Fin N)} (hD : ∀ i j : Fin N, D.Adj i j → i < j)
    {addedEdges : Fin K → Fin N × Fin N}
    (hAdded : ∀ r : Fin K, ∃ (i : ℕ) (hi : i + 1 < N),
      addedEdges r = (⟨i, Nat.lt_of_succ_lt hi⟩, ⟨i + 1, hi⟩) ∧
        ¬ D.Adj ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩)
    (hInj : Function.Injective addedEdges)
    (hCov : ∀ (i : ℕ) (hi : i + 1 < N), D.Adj ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ ∨
      ∃ r : Fin K, addedEdges r = (⟨i, Nat.lt_of_succ_lt hi⟩, ⟨i + 1, hi⟩))
    (R : Type*) [CommRing R] :
    ((generalZeroPadDigraph D K addedEdges M).adjMatrix R).det =
      (-1 : R) ^ (N + (K + 1) * M - 1) := by
  have hpos : ∀ r : Fin K, (addedEdges r).1.1 + 1 < N := fun r ↦ by
    obtain ⟨i, hi, hr, _⟩ := hAdded r; rw [hr]; exact hi
  have hsd : ∀ r : Fin K, (addedEdges r).2.1 = (addedEdges r).1.1 + 1 := fun r ↦ by
    obtain ⟨i, hi, hr, _⟩ := hAdded r; rw [hr]
  by_cases hM : 0 < M
  · set P := N + (K + 1) * M - 1
    have hP : N + (K + 1) * M = P + 1 := by have := Nat.add_pos_left hN ((K + 1) * M); omega
    set e₀ := generalZeroPadOrderEquiv (M := M) addedEdges hpos hsd hInj
    set e : (Fin N ⊕ (Fin (K + 1) × Fin M)) ≃ Fin (P + 1) := e₀.trans (finCongr hP)
    set T := ((generalZeroPadDigraph D K addedEdges M).adjMatrix R).reindex e e
    have he_val : ∀ k : Fin (P + 1), (e₀ (e.symm k)).1 = k.1 := fun k ↦ by
      dsimp [e]; rw [e₀.apply_symm_apply]; rfl
    have hT : T.det = (-1 : R) ^ P * T (Fin.last P) 0 *
        ∏ i : Fin P, T (Fin.castSucc i) (Fin.succ i) := by
      refine det_upperTriangular_with_corner T ?_ ?_
      · intro i j hi hji
        refine Digraph.adjMatrix_apply_of_not_adj fun hadj ↦ ?_
        rcases generalZeroPad_adj_lt_or_last hN hM hD hpos hsd hInj hadj with h1 | ⟨h1, _⟩
        · have h1' : (e₀ (e.symm i)).1 < (e₀ (e.symm j)).1 := h1
          rw [he_val i, he_val j] at h1'; omega
        · have hsi := he_val i; change (e₀ (e.symm i)).1 = N + (K + 1) * M - 1 at h1; omega
      · intro j hj
        refine Digraph.adjMatrix_apply_of_not_adj fun hadj ↦ ?_
        rcases generalZeroPad_adj_lt_or_last hN hM hD hpos hsd hInj hadj with h1 | ⟨_, h2⟩
        · have h1' : (e₀ (e.symm (Fin.last P))).1 < (e₀ (e.symm j)).1 := h1
          rw [he_val (Fin.last P), he_val j, Fin.val_last] at h1'; have := j.2; omega
        · have hsj := he_val j; change (e₀ (e.symm j)).1 = 0 at h2; omega
    have hlast0 : T (Fin.last P) 0 = 1 := by
      refine Digraph.adjMatrix_apply_of_adj ?_
      have hL : e.symm (Fin.last P) = Sum.inr (Fin.last K, ⟨M - 1, Nat.sub_lt hM one_pos⟩) := by
        apply e.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
        change P = (e₀ (Sum.inr (Fin.last K, ⟨M - 1, Nat.sub_lt hM one_pos⟩))).1
        rw [gzpEquiv_val_last hN hM addedEdges hpos hsd hInj]
      have h0 : e.symm 0 = Sum.inl ⟨0, hN⟩ := by
        apply e.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
        change 0 = (e₀ (Sum.inl ⟨0, hN⟩)).1
        rw [gzpEquiv_val_zero hN addedEdges hpos hsd hInj]
      change (generalZeroPadDigraph D K addedEdges M).Adj (e.symm (Fin.last P)) (e.symm 0)
      rw [hL, h0, generalZeroPadDigraph_adj_inr_inl]
      exact ⟨by dsimp; omega, Or.inr ⟨rfl, rfl⟩⟩
    have hsup : ∀ i : Fin P, T (Fin.castSucc i) (Fin.succ i) = 1 := fun i ↦ by
      refine Digraph.adjMatrix_apply_of_adj ?_
      have hp : i.1 + 1 < N + (K + 1) * M := by rw [hP]; exact Nat.succ_lt_succ i.2
      have hs := generalZeroPad_succ_spec hN hM D addedEdges hpos hsd hInj hCov
        ⟨i.1, Nat.lt_trans i.2 (by omega)⟩ hp
      have hcast1 : e.symm i.castSucc = e₀.symm ⟨i.1, Nat.lt_trans i.2 (by omega)⟩ :=
        congrArg e₀.symm (Fin.ext rfl)
      have hcast2 : e.symm i.succ = e₀.symm ⟨i.1 + 1, hp⟩ := congrArg e₀.symm (Fin.ext rfl)
      change (generalZeroPadDigraph D K addedEdges M).Adj (e.symm i.castSucc) (e.symm i.succ)
      rwa [hcast1, hcast2]
    calc ((generalZeroPadDigraph D K addedEdges M).adjMatrix R).det
        = T.det := (Matrix.det_reindex_self e _).symm
      _ = (-1 : R) ^ P := by rw [hT, hlast0, Finset.prod_eq_one (fun i _ ↦ hsup i)]; simp
  · obtain rfl : M = 0 := Nat.eq_zero_of_not_pos hM
    simp only [mul_zero, add_zero]
    set P := N - 1; have hP : N = P + 1 := by omega
    have : IsEmpty (Fin (K + 1) × Fin 0) := inferInstance
    set e : (Fin N ⊕ (Fin (K + 1) × Fin 0)) ≃ Fin (P + 1) :=
      (Equiv.sumEmpty (Fin N) _).trans (finCongr hP)
    set T := ((generalZeroPadDigraph D K addedEdges 0).adjMatrix R).reindex e e
    have he_symm : ∀ k : Fin (P + 1), e.symm k = Sum.inl ⟨k.1, by omega⟩ := fun k ↦ by
      dsimp [e]; rfl
    have hT : T.det = (-1 : R) ^ P * T (Fin.last P) 0 *
        ∏ i : Fin P, T (Fin.castSucc i) (Fin.succ i) := by
      refine det_upperTriangular_with_corner T ?_ ?_
      · intro i j hi hji
        refine Digraph.adjMatrix_apply_of_not_adj fun hadj ↦ ?_
        change (generalZeroPadDigraph D K addedEdges 0).Adj (e.symm i) (e.symm j) at hadj
        rw [he_symm i, he_symm j, generalZeroPadDigraph_adj_inl_inl] at hadj
        rcases hadj with huv | ⟨_, ⟨r, hr⟩ | ⟨hN1, _⟩⟩
        · have := hD _ _ huv; change i.1 < j.1 at this; omega
        · have h1 := hsd r; rw [hr] at h1; change j.1 = i.1 + 1 at h1; omega
        · change i.1 + 1 = N at hN1; omega
      · intro j hj
        refine Digraph.adjMatrix_apply_of_not_adj fun hadj ↦ ?_
        change (generalZeroPadDigraph D K addedEdges 0).Adj
          (e.symm (Fin.last P)) (e.symm j) at hadj
        rw [he_symm (Fin.last P), he_symm j, generalZeroPadDigraph_adj_inl_inl] at hadj
        rcases hadj with huv | ⟨_, ⟨r, hr⟩ | ⟨_, hj0⟩⟩
        · have := hD _ _ huv; change P < j.1 at this; have := j.2; omega
        · have h1 := hpos r; rw [hr] at h1; change P + 1 < N at h1; omega
        · change j.1 = 0 at hj0; omega
    have hlast0 : T (Fin.last P) 0 = 1 := by
      refine Digraph.adjMatrix_apply_of_adj ?_
      rw [he_symm (Fin.last P), he_symm 0, generalZeroPadDigraph_adj_inl_inl]
      exact Or.inr ⟨rfl, Or.inr ⟨by simp; omega, rfl⟩⟩
    have hsup : ∀ i : Fin P, T (Fin.castSucc i) (Fin.succ i) = 1 := fun i ↦ by
      refine Digraph.adjMatrix_apply_of_adj ?_
      rw [he_symm i.castSucc, he_symm i.succ, generalZeroPadDigraph_adj_inl_inl]
      exact (hCov i.1 (by omega)).elim Or.inl fun ⟨r, hr⟩ ↦ Or.inr ⟨rfl, Or.inl ⟨r, hr⟩⟩
    calc ((generalZeroPadDigraph D K addedEdges 0).adjMatrix R).det
        = T.det := (Matrix.det_reindex_self e _).symm
      _ = (-1 : R) ^ P := by rw [hT, hlast0, Finset.prod_eq_one (fun i _ ↦ hsup i)]; simp

/-- Determinant of the general zero-padded adjacency matrix is either `1` or `-1`. -/
theorem det_generalZeroPadDigraph_adjMatrix_eq_one_or_neg_one {N K M : ℕ} (hN : 0 < N)
    {D : Digraph (Fin N)} (hD : ∀ i j : Fin N, D.Adj i j → i < j)
    {addedEdges : Fin K → Fin N × Fin N}
    (hAdded : ∀ r : Fin K, ∃ (i : ℕ) (hi : i + 1 < N),
      addedEdges r = (⟨i, Nat.lt_of_succ_lt hi⟩, ⟨i + 1, hi⟩) ∧
        ¬ D.Adj ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩)
    (hInj : Function.Injective addedEdges)
    (hCov : ∀ (i : ℕ) (hi : i + 1 < N), D.Adj ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ ∨
      ∃ r : Fin K, addedEdges r = (⟨i, Nat.lt_of_succ_lt hi⟩, ⟨i + 1, hi⟩))
    (R : Type*) [CommRing R] :
    ((generalZeroPadDigraph D K addedEdges M).adjMatrix R).det = 1 ∨
      ((generalZeroPadDigraph D K addedEdges M).adjMatrix R).det = -1 := by
  rw [det_generalZeroPadDigraph_adjMatrix hN hD hAdded hInj hCov R]
  exact neg_one_pow_eq_or R (N + (K + 1) * M - 1)

/-- The adjacency matrix of `generalZeroPadDigraph D K addedEdges M` has unit determinant. -/
theorem isUnit_det_generalZeroPadDigraph_adjMatrix {N K M : ℕ} (hN : 0 < N)
    {D : Digraph (Fin N)} (hD : ∀ i j : Fin N, D.Adj i j → i < j)
    {addedEdges : Fin K → Fin N × Fin N}
    (hAdded : ∀ r : Fin K, ∃ (i : ℕ) (hi : i + 1 < N),
      addedEdges r = (⟨i, Nat.lt_of_succ_lt hi⟩, ⟨i + 1, hi⟩) ∧
        ¬ D.Adj ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩)
    (hInj : Function.Injective addedEdges)
    (hCov : ∀ (i : ℕ) (hi : i + 1 < N), D.Adj ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ ∨
      ∃ r : Fin K, addedEdges r = (⟨i, Nat.lt_of_succ_lt hi⟩, ⟨i + 1, hi⟩))
    (R : Type*) [CommRing R] :
    IsUnit ((generalZeroPadDigraph D K addedEdges M).adjMatrix R).det := by
  rw [det_generalZeroPadDigraph_adjMatrix hN hD hAdded hInj hCov R]
  exact (isUnit_one.neg).pow _

/-- Over any field, `0` is not an eigenvalue of `generalZeroPadDigraph D K addedEdges M`. -/
theorem not_hasEigenvalue_zero_generalZeroPadDigraph {N K M : ℕ} (hN : 0 < N)
    {D : Digraph (Fin N)} (hD : ∀ i j : Fin N, D.Adj i j → i < j)
    {addedEdges : Fin K → Fin N × Fin N}
    (hAdded : ∀ r : Fin K, ∃ (i : ℕ) (hi : i + 1 < N),
      addedEdges r = (⟨i, Nat.lt_of_succ_lt hi⟩, ⟨i + 1, hi⟩) ∧
        ¬ D.Adj ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩)
    (hInj : Function.Injective addedEdges)
    (hCov : ∀ (i : ℕ) (hi : i + 1 < N), D.Adj ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ ∨
      ∃ r : Fin K, addedEdges r = (⟨i, Nat.lt_of_succ_lt hi⟩, ⟨i + 1, hi⟩))
    (F : Type*) [Field F] :
    ¬ Module.End.HasEigenvalue ((generalZeroPadDigraph D K addedEdges M).adjMatrix F).mulVecLin
      0 := by
  intro heig
  obtain ⟨v, hv_eig, hv_ne⟩ := heig.exists_hasEigenvector
  have hmul : (generalZeroPadDigraph D K addedEdges M).adjMatrix F *ᵥ v = 0 := by
    simpa [Matrix.mulVecLin_apply] using Module.End.mem_eigenspace_iff.1 hv_eig
  exact hv_ne (Matrix.eq_zero_of_mulVec_eq_zero
    (isUnit_det_generalZeroPadDigraph_adjMatrix hN hD hAdded hInj hCov F).ne_zero hmul)

end GeneralZeroPaddingDeterminant

section FilterOutputPreservation

/-- Zero-padded signal `Sum.elim x 0` on `Fin N ⊕ (Fin (K + 1) × Fin M)`. -/
def generalZeroPadSignal {N K M : ℕ} {R : Type*} [Zero R] (x : Fin N → R) :
    Fin N ⊕ (Fin (K + 1) × Fin M) → R := Sum.elim x 0

lemma generalZeroPadSignal_def {N K M : ℕ} {R : Type*} [Zero R] (x : Fin N → R) :
    generalZeroPadSignal (K := K) (M := M) x = Sum.elim x 0 := by
  rfl

@[simp]
theorem generalZeroPadSignal_inl {N K M : ℕ} {R : Type*} [Zero R] (x : Fin N → R) (u : Fin N) :
    generalZeroPadSignal (K := K) (M := M) x (Sum.inl u) = x u := by
  rfl

@[simp]
theorem generalZeroPadSignal_inr {N K M : ℕ} {R : Type*} [Zero R] (x : Fin N → R)
    (p : Fin (K + 1) × Fin M) :
    generalZeroPadSignal (K := K) (M := M) x (Sum.inr p) = 0 := by
  rfl

private lemma zeroPadBlock_pow_mulVec_invariant {N K M : ℕ} {R : Type*} [Semiring R]
    (W : Matrix (Fin N) (Fin N) R)
    (A_ext : Matrix (Fin N ⊕ (Fin (K + 1) × Fin M)) (Fin N ⊕ (Fin (K + 1) × Fin M)) R)
    (h_inl : 0 < M → ∀ u v, A_ext (Sum.inl u) (Sum.inl v) = W u v)
    (h_entry : ∀ u r (j : Fin M), j.1 ≠ 0 → A_ext (Sum.inl u) (Sum.inr (r, j)) = 0)
    (h_exit : ∀ r (i : Fin M) v, i.1 + 1 ≠ M → A_ext (Sum.inr (r, i)) (Sum.inl v) = 0)
    (h_step : ∀ r₁ (i : Fin M) r₂ (j : Fin M),
      j.1 ≠ i.1 + 1 → A_ext (Sum.inr (r₁, i)) (Sum.inr (r₂, j)) = 0)
    (x : Fin N → R) :
    ∀ m : ℕ, m ≤ M →
      (∀ u : Fin N, ((A_ext ^ m) *ᵥ generalZeroPadSignal x) (Sum.inl u) = ((W ^ m) *ᵥ x) u) ∧
        (∀ r (j : Fin M), j.1 + m < M →
          ((A_ext ^ m) *ᵥ generalZeroPadSignal x) (Sum.inr (r, j)) = 0) := by
  intro m; induction m with
  | zero => intro _; exact ⟨fun u ↦ by simp, fun r j _ ↦ by simp⟩
  | succ k ih =>
    intro hkM
    have hM : 0 < M := Nat.lt_of_lt_of_le (Nat.succ_pos k) hkM
    obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hkM)
    refine ⟨fun u ↦ ?_, fun r j hjm ↦ ?_⟩
    · rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ', ← Matrix.mulVec_mulVec]
      change (∑ y, A_ext (Sum.inl u) y * ((A_ext ^ k) *ᵥ generalZeroPadSignal x) y) =
        ∑ v, W u v * ((W ^ k) *ᵥ x) v
      rw [Fintype.sum_sum_type]
      have h1 : (∑ v, A_ext (Sum.inl u) (Sum.inl v) *
          ((A_ext ^ k) *ᵥ generalZeroPadSignal x) (Sum.inl v)) =
          ∑ v, W u v * ((W ^ k) *ᵥ x) v :=
        Finset.sum_congr rfl fun v _ ↦ by rw [h_inl hM u v, ih1 v]
      have h2 : (∑ p : Fin (K + 1) × Fin M, A_ext (Sum.inl u) (Sum.inr p) *
          ((A_ext ^ k) *ᵥ generalZeroPadSignal x) (Sum.inr p)) = 0 :=
        Finset.sum_eq_zero fun ⟨r, j⟩ _ ↦ by
          by_cases hj0 : j.1 = 0
          · rw [ih2 r j (by omega), mul_zero]
          · rw [h_entry u r j hj0, zero_mul]
      rw [h1, h2, add_zero]
    · rw [pow_succ', ← Matrix.mulVec_mulVec]
      change (∑ y, A_ext (Sum.inr (r, j)) y * ((A_ext ^ k) *ᵥ generalZeroPadSignal x) y) = 0
      rw [Fintype.sum_sum_type]
      have h1 : (∑ v, A_ext (Sum.inr (r, j)) (Sum.inl v) *
          ((A_ext ^ k) *ᵥ generalZeroPadSignal x) (Sum.inl v)) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by rw [h_exit r j v (by omega), zero_mul]
      have h2 : (∑ p : Fin (K + 1) × Fin M, A_ext (Sum.inr (r, j)) (Sum.inr p) *
          ((A_ext ^ k) *ᵥ generalZeroPadSignal x) (Sum.inr p)) = 0 :=
        Finset.sum_eq_zero fun ⟨r', s⟩ _ ↦ by
          by_cases hs : s.1 = j.1 + 1
          · rw [ih2 r' s (by omega), mul_zero]
          · rw [h_step r j r' s hs, zero_mul]
      rw [h1, h2, add_zero]

/-- For every `m ≤ M`, `((generalZeroPadDigraph D K addedEdges M).adjMatrix R ^ m) *ᵥ
generalZeroPadSignal x` matches `(D.adjMatrix R ^ m) *ᵥ x` on all original vertices. -/
theorem generalZeroPad_pow_mulVec_inl {N K M : ℕ} {R : Type*} [Semiring R]
    (D : Digraph (Fin N)) (addedEdges : Fin K → Fin N × Fin N) (x : Fin N → R)
    {m : ℕ} (hm : m ≤ M) (u : Fin N) :
    (((generalZeroPadDigraph D K addedEdges M).adjMatrix R ^ m) *ᵥ
        generalZeroPadSignal x) (Sum.inl u) = ((D.adjMatrix R ^ m) *ᵥ x) u := by
  refine (zeroPadBlock_pow_mulVec_invariant (D.adjMatrix R)
    ((generalZeroPadDigraph D K addedEdges M).adjMatrix R) ?_ ?_ ?_ ?_ x m hm).1 u
  · intro hM u v
    by_cases huv : D.Adj u v
    · rw [Digraph.adjMatrix_apply_of_adj huv, Digraph.adjMatrix_apply_of_adj]
      exact (generalZeroPadDigraph_adj_inl_inl _ _ _ _ _ _).2 (Or.inl huv)
    · rw [Digraph.adjMatrix_apply_of_not_adj huv, Digraph.adjMatrix_apply_of_not_adj]
      rw [generalZeroPadDigraph_adj_inl_inl]
      rintro (h | ⟨h0, _⟩)
      · exact huv h
      · exact Nat.ne_of_gt hM h0
  · intro u r j hj; exact Digraph.adjMatrix_apply_of_not_adj
      (by rw [generalZeroPadDigraph_adj_inl_inr]; exact fun h ↦ hj h.1)
  · intro r i v hi; exact Digraph.adjMatrix_apply_of_not_adj
      (by rw [generalZeroPadDigraph_adj_inr_inl]; exact fun h ↦ hi h.1)
  · intro r₁ i r₂ j hij; exact Digraph.adjMatrix_apply_of_not_adj
      (by rw [generalZeroPadDigraph_adj_inr_inr]; exact fun h ↦ hij h.2.symm)

/-- Polynomial graph filters of order `S ≤ M` on `generalZeroPadDigraph D K addedEdges M` agree
with `D` on all original vertices. -/
theorem graphSystemOutput_generalZeroPad_inl {N K M S : ℕ} {R : Type*} [Semiring R]
    (D : Digraph (Fin N)) (addedEdges : Fin K → Fin N × Fin N)
    (h : Fin (S + 1) → R) (x : Fin N → R) (hSM : S ≤ M) (u : Fin N) :
    graphSystemOutput ((generalZeroPadDigraph D K addedEdges M).adjMatrix R) S h
        (generalZeroPadSignal x) (Sum.inl u) =
      graphSystemOutput (D.adjMatrix R) S h x u := by
  simp only [graphSystemOutput_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [generalZeroPad_pow_mulVec_inl D addedEdges x (Nat.le_trans (Nat.le_of_lt_succ s.2) hSM) u]

/-- Spectral GFT/IGFT filtering on a diagonalizable general zero-padded DAG recovers
`graphSystemOutput (D.adjMatrix R) S h x` on original vertices for `S ≤ M`. -/
theorem igft_spectralFilter_generalZeroPad {N K M S : ℕ} {R : Type*} [CommRing R]
    (D : Digraph (Fin N)) (addedEdges : Fin K → Fin N × Fin N)
    (V_eig : (Matrix (Fin N ⊕ (Fin (K + 1) × Fin M)) (Fin N ⊕ (Fin (K + 1) × Fin M)) R)ˣ)
    (lam : Fin N ⊕ (Fin (K + 1) × Fin M) → R)
    (hdiag : (↑V_eig⁻¹ : Matrix _ _ R) *
        (generalZeroPadDigraph D K addedEdges M).adjMatrix R * (V_eig : Matrix _ _ R) =
      Matrix.diagonal lam)
    (h : Fin (S + 1) → R) (x : Fin N → R) (hSM : S ≤ M) (u : Fin N) :
    igft V_eig (spectralFilter lam S h (gft V_eig (generalZeroPadSignal x))) (Sum.inl u) =
      graphSystemOutput (D.adjMatrix R) S h x u := by
  set A := (generalZeroPadDigraph D K addedEdges M).adjMatrix R
  have hA : A = (V_eig : Matrix _ _ R) * Matrix.diagonal lam * (↑V_eig⁻¹ : Matrix _ _ R) := by
    calc A = (V_eig : Matrix _ _ R) *
          ((↑V_eig⁻¹ : Matrix _ _ R) * A * (V_eig : Matrix _ _ R)) * (↑V_eig⁻¹ : Matrix _ _ R) := by
          simp [Matrix.mul_assoc]
      _ = _ := by rw [hdiag]
  have hpow : ∀ s : ℕ, A ^ s =
      (V_eig : Matrix _ _ R) * Matrix.diagonal (fun k ↦ lam k ^ s) * (↑V_eig⁻¹ : Matrix _ _ R) := by
    intro s; rw [hA]; induction s with
    | zero => simp
    | succ k ih =>
      calc ((V_eig : Matrix _ _ R) * Matrix.diagonal lam * (↑V_eig⁻¹ : Matrix _ _ R)) ^ (k + 1)
          = (V_eig : Matrix _ _ R) * (Matrix.diagonal (fun m ↦ lam m ^ k) *
              (((↑V_eig⁻¹ : Matrix _ _ R) * (V_eig : Matrix _ _ R)) *
                (Matrix.diagonal lam * (↑V_eig⁻¹ : Matrix _ _ R)))) := by
            rw [pow_succ, ih]; simp only [Matrix.mul_assoc]
        _ = (V_eig : Matrix _ _ R) * ((Matrix.diagonal (fun m ↦ lam m ^ k) *
              Matrix.diagonal lam) * (↑V_eig⁻¹ : Matrix _ _ R)) := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul, Matrix.mul_assoc]
        _ = _ := by rw [Matrix.diagonal_mul_diagonal]; simp [pow_succ, Matrix.mul_assoc]
  have heq : igft V_eig (spectralFilter lam S h (gft V_eig (generalZeroPadSignal x))) =
      graphSystemOutput A S h (generalZeroPadSignal x) := by
    rw [igft_def, spectralFilter_def, gft_def, graphSystemOutput_def]
    have hdiag_sum :
        Matrix.diagonal (fun k ↦ ∑ s : Fin (S + 1), h s * lam k ^ (s : ℕ)) =
          ∑ s : Fin (S + 1), h s • Matrix.diagonal (fun k ↦ lam k ^ (s : ℕ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij, Matrix.sum_apply]
    rw [hdiag_sum, Matrix.sum_mulVec]
    simp only [Matrix.mulVec_sum, Matrix.smul_mulVec, Matrix.mulVec_smul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hpow s.1, Matrix.mul_assoc]
  rw [heq]; exact graphSystemOutput_generalZeroPad_inl D addedEdges h x hSM u

/-- Any strictly upper-triangular digraph adjacency matrix on `Fin N` satisfies `A ^ N = 0`. -/
theorem adjMatrix_pow_card_eq_zero_of_lt {N : ℕ} {R : Type*} [Semiring R]
    (D : Digraph (Fin N)) (hD : ∀ i j : Fin N, D.Adj i j → i < j) :
    (D.adjMatrix R) ^ N = 0 := by
  have hshift : ∀ m : ℕ, ∀ i j : Fin N, ((D.adjMatrix R) ^ m) i j ≠ 0 → i.1 + m ≤ j.1 := by
    intro m; induction m with
    | zero =>
      intro i j hij
      obtain rfl : i = j := by_contra fun hne ↦ hij (by simp [Matrix.one_apply_ne hne])
      simp
    | succ k ih =>
      intro i j hij; rw [pow_succ, Matrix.mul_apply] at hij
      obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
      have hadj : D.Adj t j := by_contra fun hnot ↦
        right_ne_zero_of_mul ht (Digraph.adjMatrix_apply_of_not_adj hnot)
      have := ih i t (left_ne_zero_of_mul ht); have := hD t j hadj; omega
  ext i j; by_contra hne; have := hshift N i j hne; have := j.2; omega

/-- Nilpotency-index order-independence: if `(D.adjMatrix R) ^ P = 0` and `P - 1 ≤ M`, any
filter of order `S` agrees on original vertices with its truncation to order `min S (P - 1) ≤ M`
on `generalZeroPadDigraph D K addedEdges M`. -/
theorem graphSystemOutput_generalZeroPad_of_pow_eq_zero {N K M P S : ℕ} {R : Type*} [Semiring R]
    (D : Digraph (Fin N)) (addedEdges : Fin K → Fin N × Fin N)
    (hP : (D.adjMatrix R) ^ P = 0) (hPM : P - 1 ≤ M)
    (h : Fin (S + 1) → R) (x : Fin N → R) (u : Fin N) :
    graphSystemOutput ((generalZeroPadDigraph D K addedEdges M).adjMatrix R) (min S (P - 1))
        (fun s ↦ h ⟨s.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ s.2) (min_le_left _ _))⟩)
        (generalZeroPadSignal x) (Sum.inl u) =
      graphSystemOutput (D.adjMatrix R) S h x u := by
  by_cases hP0 : P = 0
  · subst hP0
    have h10 : (1 : Matrix (Fin N) (Fin N) R) = 0 := by simpa using hP
    have hzero_r : ∀ a : R, a = 0 := fun a ↦ by
      have h00 : (1 : Matrix (Fin N) (Fin N) R) u u = 0 := congrFun (congrFun h10 u) u
      simp only [Matrix.one_apply_eq] at h00
      rw [← mul_one a, h00, mul_zero]
    simp only [graphSystemOutput_apply]
    rw [Finset.sum_eq_zero (fun s _ ↦ hzero_r _), Finset.sum_eq_zero (fun s _ ↦ hzero_r _)]
  · rw [graphSystemOutput_generalZeroPad_inl D addedEdges _ x (le_trans (min_le_right _ _) hPM) u]
    simp only [graphSystemOutput_apply]
    set S' := min S (P - 1)
    have hzero : ∀ s : Fin (S + 1), ¬ s.1 ≤ S' → h s * ((D.adjMatrix R) ^ s.1 *ᵥ x) u = 0 := by
      intro s hnot
      have hsP : P ≤ s.1 := by have := s.2; omega
      have hpow : (D.adjMatrix R) ^ s.1 = 0 := by
        rw [← Nat.add_sub_of_le hsP, pow_add, hP, zero_mul]
      simp [hpow]
    have hfilt : (∑ s : Fin (S + 1), h s * ((D.adjMatrix R) ^ s.1 *ᵥ x) u) =
        ∑ s ∈ (Finset.univ : Finset (Fin (S + 1))).filter (fun s ↦ s.1 ≤ S'),
          h s * ((D.adjMatrix R) ^ s.1 *ᵥ x) u :=
      (Finset.sum_filter_of_ne (fun s _ hne ↦ by_contra fun hnot ↦ hne (hzero s hnot))).symm
    rw [hfilt]
    refine Finset.sum_bij
      (fun (s : Fin (S' + 1)) _ ↦
        (⟨s.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ s.2) (min_le_left _ _))⟩ :
          Fin (S + 1)))
      (fun s _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.le_of_lt_succ s.2⟩)
      (fun s₁ s₂ _ _ heq' ↦ Fin.ext (Fin.mk.inj heq'))
      (fun s hs ↦ ⟨⟨s.1, Nat.lt_succ_of_le (Finset.mem_filter.1 hs).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)

end FilterOutputPreservation

section WeightedDAGExtension

/-- Weighted adjacency matrix adding a return edge of weight `w` at `(N - 1, 0)`. -/
def weightedSinkToSourceMatrix {N : ℕ} {R : Type*} (W : Matrix (Fin N) (Fin N) R) (w : R) :
    Matrix (Fin N) (Fin N) R :=
  Matrix.of fun (i j : Fin N) ↦ if i.1 + 1 = N ∧ j.1 = 0 then w else W i j

lemma weightedSinkToSourceMatrix_def {N : ℕ} {R : Type*} (W : Matrix (Fin N) (Fin N) R) (w : R) :
    weightedSinkToSourceMatrix W w =
      Matrix.of fun (i j : Fin N) ↦ if i.1 + 1 = N ∧ j.1 = 0 then w else W i j := by
  rfl

@[simp]
theorem weightedSinkToSourceMatrix_apply {N : ℕ} {R : Type*} (W : Matrix (Fin N) (Fin N) R)
    (w : R) (i j : Fin N) :
    weightedSinkToSourceMatrix W w i j = if i.1 + 1 = N ∧ j.1 = 0 then w else W i j := by
  rfl

/-- Determinant of a strictly upper-triangular weighted matrix with added return weight `w` at
`(N - 1, 0)` equals `(-1) ^ (N - 1) * w * ∏ i, W i (i + 1)`. -/
theorem det_weightedSinkToSourceMatrix {N : ℕ} {R : Type*} [CommRing R] (hN : 0 < N)
    (W : Matrix (Fin N) (Fin N) R) (hW : ∀ i j : Fin N, j ≤ i → W i j = 0) (w : R) :
    (weightedSinkToSourceMatrix W w).det = (-1 : R) ^ (N - 1) * w *
      ∏ i : Fin (N - 1), W ⟨i.1, Nat.lt_of_lt_pred i.2⟩ ⟨i.1 + 1, by omega⟩ := by
  set P := N - 1; have hP : N = P + 1 := by omega
  set e : Fin N ≃ Fin (P + 1) := finCongr hP
  set T := (weightedSinkToSourceMatrix W w).reindex e e
  have hT : T.det = (-1 : R) ^ P * T (Fin.last P) 0 *
      ∏ i : Fin P, T (Fin.castSucc i) (Fin.succ i) := by
    refine det_upperTriangular_with_corner T ?_ ?_
    · intro i j hi hji
      change weightedSinkToSourceMatrix W w (e.symm i) (e.symm j) = 0
      rw [weightedSinkToSourceMatrix_apply,
        ite_eq_right_iff.2 (fun h ↦ by change i.1 + 1 = N ∧ _ at h; omega)]
      exact hW (e.symm i) (e.symm j) hji
    · intro j hj
      change weightedSinkToSourceMatrix W w (e.symm (Fin.last P)) (e.symm j) = 0
      rw [weightedSinkToSourceMatrix_apply,
        ite_eq_right_iff.2 (fun h ↦ by change _ ∧ j.1 = 0 at h; omega)]
      refine hW (e.symm (Fin.last P)) (e.symm j) (by change j.1 ≤ P; have := j.2; omega)
  have hlast0 : T (Fin.last P) 0 = w := by
    change weightedSinkToSourceMatrix W w (e.symm (Fin.last P)) (e.symm 0) = w
    rw [weightedSinkToSourceMatrix_apply,
      ite_eq_left_iff.2 (fun h ↦ False.elim (h ⟨by change P + 1 = N; omega, rfl⟩))]
  have hprod : (∏ i : Fin P, T (Fin.castSucc i) (Fin.succ i)) =
      ∏ i : Fin (N - 1), W ⟨i.1, Nat.lt_of_lt_pred i.2⟩ ⟨i.1 + 1, by omega⟩ :=
    Finset.prod_congr rfl fun i _ ↦ by
      change weightedSinkToSourceMatrix W w (e.symm i.castSucc) (e.symm i.succ) = _
      rw [weightedSinkToSourceMatrix_apply,
        ite_eq_right_iff.2 (fun h ↦ by change i.1 + 1 = N ∧ _ at h; omega)]
      rfl
  calc (weightedSinkToSourceMatrix W w).det = T.det := (Matrix.det_reindex_self e _).symm
    _ = _ := by rw [hT, hlast0, hprod]

/-- Unit return weight `w` and unit super-diagonal weights make `weightedSinkToSourceMatrix W w`
invertible (`IsUnit det`). -/
theorem isUnit_det_weightedSinkToSourceMatrix {N : ℕ} {R : Type*} [CommRing R] (hN : 0 < N)
    (W : Matrix (Fin N) (Fin N) R) (hW : ∀ i j : Fin N, j ≤ i → W i j = 0)
    (hsuper : ∀ (i : ℕ) (hi : i + 1 < N), IsUnit (W ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩))
    {w : R} (hw : IsUnit w) : IsUnit (weightedSinkToSourceMatrix W w).det := by
  rw [det_weightedSinkToSourceMatrix hN W hW w]
  exact ((isUnit_one.neg.pow _).mul hw).mul
    (Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one
      fun i _ ↦ hsuper i.1 (by omega))

/-- Weighted zero-padded extension of `W : Matrix (Fin N) (Fin N) R` with edge weights
`pathW : Fin (K + 1) → Fin (M + 1) → R` along the `K + 1` padded paths of `M` added vertices. -/
def weightedGeneralZeroPadMatrix {N : ℕ} {R : Type*} [Zero R] (W : Matrix (Fin N) (Fin N) R)
    (K : ℕ) (addedEdges : Fin K → Fin N × Fin N) (M : ℕ)
    (pathW : Fin (K + 1) → Fin (M + 1) → R) :
    Matrix (Fin N ⊕ (Fin (K + 1) × Fin M)) (Fin N ⊕ (Fin (K + 1) × Fin M)) R :=
  Matrix.of fun x y ↦ match x, y with
    | Sum.inl u, Sum.inl v => W u v
    | Sum.inl u, Sum.inr (r, j) =>
        if j.1 = 0 ∧ ((∃ (hr : r.1 < K), (addedEdges ⟨r.1, hr⟩).1 = u) ∨
            (r = Fin.last K ∧ u.1 + 1 = N)) then pathW r 0 else 0
    | Sum.inr (r, i), Sum.inl v =>
        if i.1 + 1 = M ∧ ((∃ (hr : r.1 < K), (addedEdges ⟨r.1, hr⟩).2 = v) ∨
            (r = Fin.last K ∧ v.1 = 0)) then pathW r (Fin.last M) else 0
    | Sum.inr (r₁, i), Sum.inr (r₂, j) =>
        if h : r₁ = r₂ ∧ i.1 + 1 = j.1 then pathW r₁ ⟨i.1 + 1, by omega⟩ else 0

lemma weightedGeneralZeroPadMatrix_def {N : ℕ} {R : Type*} [Zero R] (W : Matrix (Fin N) (Fin N) R)
    (K : ℕ) (addedEdges : Fin K → Fin N × Fin N) (M : ℕ)
    (pathW : Fin (K + 1) → Fin (M + 1) → R) :
    weightedGeneralZeroPadMatrix W K addedEdges M pathW =
      Matrix.of fun x y ↦ match x, y with
        | Sum.inl u, Sum.inl v => W u v
        | Sum.inl u, Sum.inr (r, j) =>
            if j.1 = 0 ∧ ((∃ (hr : r.1 < K), (addedEdges ⟨r.1, hr⟩).1 = u) ∨
                (r = Fin.last K ∧ u.1 + 1 = N)) then pathW r 0 else 0
        | Sum.inr (r, i), Sum.inl v =>
            if i.1 + 1 = M ∧ ((∃ (hr : r.1 < K), (addedEdges ⟨r.1, hr⟩).2 = v) ∨
                (r = Fin.last K ∧ v.1 = 0)) then pathW r (Fin.last M) else 0
        | Sum.inr (r₁, i), Sum.inr (r₂, j) =>
            if h : r₁ = r₂ ∧ i.1 + 1 = j.1 then pathW r₁ ⟨i.1 + 1, by omega⟩ else 0 := by
  rfl

/-- Zero-padded weighted paths of arbitrary weights preserve `graphSystemOutput W S h x` on
original vertices for all `S ≤ M`. -/
theorem graphSystemOutput_weightedGeneralZeroPad_inl {N K M S : ℕ} {R : Type*} [Semiring R]
    (W : Matrix (Fin N) (Fin N) R) (addedEdges : Fin K → Fin N × Fin N)
    (pathW : Fin (K + 1) → Fin (M + 1) → R) (h : Fin (S + 1) → R) (x : Fin N → R)
    (hSM : S ≤ M) (u : Fin N) :
    graphSystemOutput (weightedGeneralZeroPadMatrix W K addedEdges M pathW) S h
        (generalZeroPadSignal x) (Sum.inl u) = graphSystemOutput W S h x u := by
  classical
  simp only [graphSystemOutput_apply]
  refine Finset.sum_congr rfl fun s _ ↦ congrArg (h s * ·) ?_
  exact (zeroPadBlock_pow_mulVec_invariant W
    (weightedGeneralZeroPadMatrix W K addedEdges M pathW) (fun _ _ _ ↦ rfl)
    (fun u r j hj ↦ by simp [weightedGeneralZeroPadMatrix_def, hj])
    (fun r i v hi ↦ by simp [weightedGeneralZeroPadMatrix_def, hi])
    (fun r₁ i r₂ j hij ↦ by
      simp only [weightedGeneralZeroPadMatrix_def, Matrix.of_apply]
      exact dite_eq_right_iff.2 fun h ↦ False.elim (hij h.2.symm))
    x s.1 (Nat.le_trans (Nat.le_of_lt_succ s.2) hSM)).1 u

end WeightedDAGExtension

section PolynomialBoundaryCRT

open Polynomial

/-- Monic boundary polynomial `p(X) = ∏ i : Fin N, (X - C (lam i))` (Section 6.1). -/
noncomputable def boundaryPolynomial {K : Type*} [CommRing K] {N : ℕ} (lam : Fin N → K) : K[X] :=
  ∏ i : Fin N, (X - C (lam i))

lemma boundaryPolynomial_def {K : Type*} [CommRing K] {N : ℕ} (lam : Fin N → K) :
    boundaryPolynomial lam = ∏ i : Fin N, (X - C (lam i)) := by
  rfl

/-- `boundaryPolynomial lam` is monic. -/
theorem boundaryPolynomial_monic {K : Type*} [CommRing K] {N : ℕ} (lam : Fin N → K) :
    (boundaryPolynomial lam).Monic :=
  monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (lam i)

/-- `boundaryPolynomial lam` has degree `N`. -/
theorem boundaryPolynomial_natDegree {K : Type*} [CommRing K] [Nontrivial K] {N : ℕ}
    (lam : Fin N → K) : (boundaryPolynomial lam).natDegree = N := by
  rw [boundaryPolynomial_def, natDegree_prod_of_monic _ _ (fun i _ ↦ monic_X_sub_C (lam i))]
  simp

private lemma pairwise_isCoprime_boundary {K : Type*} [Field K] {N : ℕ} {lam : Fin N → K}
    (hlam : Function.Injective lam) :
    Pairwise (Function.onFun IsCoprime fun i : Fin N ↦ Ideal.span ({X - C (lam i)} : Set K[X])) :=
  fun _ _ hij ↦ (Ideal.isCoprime_span_singleton_iff _ _).2
    (isCoprime_X_sub_C_of_isUnit_sub (Ne.isUnit (sub_ne_zero.mpr (hlam.ne hij))))

private lemma iInf_boundary_ideals {K : Type*} [Field K] {N : ℕ} {lam : Fin N → K}
    (hlam : Function.Injective lam) :
    (⨅ i : Fin N, Ideal.span ({X - C (lam i)} : Set K[X])) =
      Ideal.span ({boundaryPolynomial lam} : Set K[X]) := by
  rw [Ideal.iInf_span_singleton, boundaryPolynomial_def]
  exact fun _ _ hij ↦ isCoprime_X_sub_C_of_isUnit_sub (Ne.isUnit (sub_ne_zero.mpr (hlam.ne hij)))

/-- Chinese Remainder Theorem ring isomorphism `(K[X] ⧸ Ideal.span {boundaryPolynomial lam}) ≃+*
(Fin N → K)` for pairwise distinct eigenvalues `lam`. -/
noncomputable def boundaryQuotientRingEquiv {K : Type*} [Field K] {N : ℕ}
    {lam : Fin N → K} (hlam : Function.Injective lam) :
    (K[X] ⧸ Ideal.span ({boundaryPolynomial lam} : Set K[X])) ≃+* (Fin N → K) :=
  (Ideal.quotEquivOfEq (iInf_boundary_ideals hlam).symm).trans
    ((Ideal.quotientInfRingEquivPiQuotient _ (pairwise_isCoprime_boundary hlam)).trans
      (RingEquiv.piCongrRight fun i ↦ (quotientSpanXSubCAlgEquiv (lam i)).toRingEquiv))

@[simp]
theorem boundaryQuotientRingEquiv_mk {K : Type*} [Field K] {N : ℕ}
    {lam : Fin N → K} (hlam : Function.Injective lam) (q : K[X]) (i : Fin N) :
    boundaryQuotientRingEquiv hlam (Ideal.Quotient.mk _ q) i = q.eval (lam i) := by
  change (quotientSpanXSubCAlgEquiv (lam i)).toRingEquiv
      ((Ideal.quotientInfRingEquivPiQuotient _ (pairwise_isCoprime_boundary hlam))
        (Ideal.Quotient.mk _ q) i) = q.eval (lam i)
  rw [Ideal.quotientInfRingEquivPiQuotient_mk_apply]
  exact quotientSpanXSubCAlgEquiv_mk (lam i) q

/-- Chinese Remainder Theorem `K`-algebra isomorphism
`(K[X] ⧸ Ideal.span {boundaryPolynomial lam}) ≃ₐ[K] (Fin N → K)`. -/
noncomputable def boundaryQuotientAlgEquiv {K : Type*} [Field K] {N : ℕ}
    {lam : Fin N → K} (hlam : Function.Injective lam) :
    (K[X] ⧸ Ideal.span ({boundaryPolynomial lam} : Set K[X])) ≃ₐ[K] (Fin N → K) :=
  AlgEquiv.ofRingEquiv (f := boundaryQuotientRingEquiv hlam) fun c ↦ by
    ext i; change boundaryQuotientRingEquiv hlam (Ideal.Quotient.mk _ (C c)) i = c
    rw [boundaryQuotientRingEquiv_mk, eval_C]

@[simp]
theorem boundaryQuotientAlgEquiv_mk {K : Type*} [Field K] {N : ℕ}
    {lam : Fin N → K} (hlam : Function.Injective lam) (q : K[X]) (i : Fin N) :
    boundaryQuotientAlgEquiv hlam (Ideal.Quotient.mk _ q) i = q.eval (lam i) :=
  boundaryQuotientRingEquiv_mk hlam q i

/-- Polynomial evaluation `K`-linear equivalence `Polynomial.degreeLT K N ≃ₗ[K] (Fin N → K)`. -/
noncomputable def polyEvalEquiv {K : Type*} [Field K] {N : ℕ}
    {lam : Fin N → K} (hlam : Function.Injective lam) :
    Polynomial.degreeLT K N ≃ₗ[K] (Fin N → K) :=
  let vlin : (Fin N → K) ≃ₗ[K] (Fin N → K) :=
    LinearEquiv.ofBijective (Matrix.vandermonde lam).mulVecLin (by
      have hdet : (Matrix.vandermonde lam).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.2 hlam
      refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨(Matrix.vandermonde lam)⁻¹ *ᵥ y, ?_⟩⟩
      · have hdiff : (Matrix.vandermonde lam) *ᵥ (x - y) = 0 := by
          rw [Matrix.mulVec_sub]; exact sub_eq_zero.2 hxy
        exact sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero hdet hdiff)
      · change (Matrix.vandermonde lam) *ᵥ ((Matrix.vandermonde lam)⁻¹ *ᵥ y) = y
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet.isUnit, Matrix.one_mulVec])
  (Polynomial.degreeLTEquiv K N).trans vlin

@[simp]
theorem polyEvalEquiv_apply {K : Type*} [Field K] {N : ℕ}
    {lam : Fin N → K} (hlam : Function.Injective lam) (q : Polynomial.degreeLT K N) (i : Fin N) :
    polyEvalEquiv hlam q i = q.1.eval (lam i) := by
  change ((Matrix.vandermonde lam) *ᵥ (Polynomial.degreeLTEquiv K N q)) i = q.1.eval (lam i)
  rw [Matrix.mulVec, dotProduct]
  have hsum : (∑ j : Fin N, Matrix.vandermonde lam i j * Polynomial.degreeLTEquiv K N q j) =
      ∑ j ∈ Finset.range N, q.1.coeff j * lam i ^ j := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.vandermonde_apply, mul_comm]; rfl
  rw [hsum]
  by_cases hq0 : q.1 = 0
  · simp [hq0]
  · have hdeg : q.1.natDegree < N := by
      have hd := (Polynomial.mem_degreeLT).1 q.2
      rw [Polynomial.degree_eq_natDegree hq0] at hd
      exact Nat.cast_lt.1 hd
    exact (Polynomial.eval_eq_sum_range' hdeg (lam i)).symm

/-- `polyEvalEquiv` agrees with the CRT quotient isomorphism `boundaryQuotientAlgEquiv` on
`Polynomial.degreeLT K N`. -/
theorem polyEvalEquiv_eq_boundaryQuotientAlgEquiv {K : Type*} [Field K] {N : ℕ}
    {lam : Fin N → K} (hlam : Function.Injective lam) (q : Polynomial.degreeLT K N) :
    polyEvalEquiv hlam q = boundaryQuotientAlgEquiv hlam (Ideal.Quotient.mk _ q.1) := by
  ext i; simp

end PolynomialBoundaryCRT

end Papers.arxiv_2311_01073
