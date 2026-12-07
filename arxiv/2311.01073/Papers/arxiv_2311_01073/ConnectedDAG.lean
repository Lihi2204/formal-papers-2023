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
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Nilpotent.Defs

import PaperLib.RingTheory.Nilpotent.UpperTriangular
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Connected DAGs and Connected DAG Zero-Padding

Formalization of Sections 3 and 5 of *Fourier Analysis of Signals on Directed Acyclic Graphs (DAG)
Using Graph Zero-Padding* (`GraphZeroPadding_V12_DSP_Arxiv.tex`, lines 163–198 and 302–385),
verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2311_01073

open Matrix Finset

section Section3DAGs

private lemma adjMatrix_submatrix_strictlyUpperTriangular_of_order {V R : Type*} [Fintype V]
    [Zero R] [One R] {D : Digraph V} {σ : V ≃ Fin (Fintype.card V)}
    (hσ : ∀ ⦃u v : V⦄, D.Adj u v → σ u < σ v) :
    ((D.adjMatrix R).submatrix σ.symm σ.symm).IsStrictlyUpperTriangular :=
  Matrix.isStrictlyUpperTriangular_iff_le.mpr fun _ _ hji ↦ Digraph.adjMatrix_apply_of_not_adj
    fun hadj ↦ not_lt.mpr hji (by simpa using hσ hadj)

/-- Every finite DAG admits a vertex numbering with strictly upper-triangular adjacency matrix. -/
theorem exists_equiv_fin_adjMatrix_strictlyUpperTriangular {V R : Type*} [Fintype V]
    [Zero R] [One R] {D : Digraph V} (hD : D.IsAcyclic) :
    ∃ σ : V ≃ Fin (Fintype.card V), ((D.adjMatrix R).submatrix σ.symm σ.symm).BlockTriangular id ∧
      ∀ i j : Fin (Fintype.card V), j ≤ i → ((D.adjMatrix R).submatrix σ.symm σ.symm) i j = 0 :=
  let ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hD
  have hs := adjMatrix_submatrix_strictlyUpperTriangular_of_order (R := R) hσ
  ⟨σ, hs.blockTriangular, Matrix.isStrictlyUpperTriangular_iff_le.mp hs⟩

/-- Reachability `Relation.ReflTransGen D.Adj` on a connected DAG is a linear partial order. -/
theorem IsConnectedDAG.isLinearOrder_reflTransGen {V : Type*} {D : Digraph V}
    (hD : IsConnectedDAG D) : IsLinearOrder V (Relation.ReflTransGen D.Adj) :=
  { toIsPartialOrder := (isConnectedDAG_iff.mp hD).1.isPartialOrder_reflTransGen
    total := (isConnectedDAG_iff.mp hD).2 }

/-- A nonempty finite connected DAG has a unique source vertex. -/
theorem IsConnectedDAG.existsUnique_isSource {V : Type*} [Finite V] [Nonempty V]
    {D : Digraph V} (hD : IsConnectedDAG D) : ∃! s : V, D.IsSource s :=
  let ⟨s, hs⟩ := (isConnectedDAG_iff.mp hD).1.exists_isSource
  ⟨s, hs, fun t ht ↦ ((isConnectedDAG_iff.mp hD).2 s t).elim
    (fun h ↦ (ht.eq_of_reflTransGen h).symm) hs.eq_of_reflTransGen⟩

/-- A nonempty finite connected DAG has a unique sink vertex. -/
theorem IsConnectedDAG.existsUnique_isSink {V : Type*} [Finite V] [Nonempty V]
    {D : Digraph V} (hD : IsConnectedDAG D) : ∃! t : V, D.IsSink t :=
  let ⟨t, ht⟩ := (isConnectedDAG_iff.mp hD).1.exists_isSink
  ⟨t, ht, fun s hs ↦ ((isConnectedDAG_iff.mp hD).2 s t).elim
    (fun h ↦ (hs.eq_of_reflTransGen h).symm) ht.eq_of_reflTransGen⟩

private lemma reflTransGen_of_step_succ {N : ℕ} {V : Type*} {D : Digraph V} (f : Fin N → V)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < N), D.Adj (f ⟨i, Nat.lt_of_succ_lt hi⟩) (f ⟨i + 1, hi⟩)) :
    ∀ (b : ℕ) (hb : b < N) (a : ℕ) (hab : a ≤ b),
      Relation.ReflTransGen D.Adj (f ⟨a, lt_of_le_of_lt hab hb⟩) (f ⟨b, hb⟩) := by
  intro b; induction b with
  | zero => intro hb a hab; obtain rfl := Nat.eq_zero_of_le_zero hab; exact .refl
  | succ b ih =>
    intro hb a hab
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact .refl
    · exact (ih (Nat.lt_of_succ_lt hb) a (Nat.lt_succ_iff.mp hlt)).tail (hstep b hb)

/-- In a canonical connected DAG on `Fin N`, `i ≤ j` implies reachability from `i` to `j`. -/
theorem IsCanonicalConnectedDAG.reflTransGen_of_le {N : ℕ} {D : Digraph (Fin N)}
    (hD : IsCanonicalConnectedDAG D) {i j : Fin N} (hij : i ≤ j) :
    Relation.ReflTransGen D.Adj i j :=
  reflTransGen_of_step_succ id (isCanonicalConnectedDAG_iff.mp hD).2 j.1 j.isLt i.1 hij

/-- Every canonical connected DAG on `Fin N` is a connected DAG. -/
theorem IsCanonicalConnectedDAG.isConnectedDAG {N : ℕ} {D : Digraph (Fin N)}
    (hD : IsCanonicalConnectedDAG D) : IsConnectedDAG D :=
  isConnectedDAG_iff.mpr ⟨(isCanonicalConnectedDAG_iff.mp hD).1,
    fun u v ↦ (le_total u v).imp hD.reflTransGen_of_le hD.reflTransGen_of_le⟩

/-- All edges of a canonical connected DAG align with `i < j`. -/
theorem IsCanonicalConnectedDAG.lt_of_adj {N : ℕ} {D : Digraph (Fin N)}
    (hD : IsCanonicalConnectedDAG D) {i j : Fin N} (hij : D.Adj i j) : i < j := by
  by_contra hnot; exact (isCanonicalConnectedDAG_iff.mp hD).1.not_transGen_self i
    (Relation.TransGen.head' hij (hD.reflTransGen_of_le (not_lt.mp hnot)))

/-- The adjacency matrix of a canonical connected DAG on `Fin N` is strictly upper triangular. -/
theorem IsCanonicalConnectedDAG.adjMatrix_strictlyUpperTriangular {N : ℕ} {R : Type*}
    [Zero R] [One R] {D : Digraph (Fin N)} (hD : IsCanonicalConnectedDAG D) :
    (D.adjMatrix R).BlockTriangular id ∧ ∀ i j : Fin N, j ≤ i → D.adjMatrix R i j = 0 :=
  have hz : ∀ i j : Fin N, j ≤ i → D.adjMatrix R i j = 0 := fun _ _ hji ↦
    Digraph.adjMatrix_apply_of_not_adj fun hadj ↦ not_lt.mpr hji (hD.lt_of_adj hadj)
  ⟨fun _ _ hji ↦ hz _ _ (le_of_lt hji), hz⟩

/-- In a nonempty canonical connected DAG on `Fin N`, vertex `0` is a source. -/
theorem IsCanonicalConnectedDAG.isSource_zero {N : ℕ} (hN : 0 < N) {D : Digraph (Fin N)}
    (hD : IsCanonicalConnectedDAG D) : D.IsSource ⟨0, hN⟩ :=
  Digraph.isSource_iff.mpr fun u hu ↦ Nat.not_lt_zero u.1 (hD.lt_of_adj hu)

/-- In a nonempty canonical connected DAG on `Fin N`, vertex `N - 1` is a sink. -/
theorem IsCanonicalConnectedDAG.isSink_last {N : ℕ} (hN : 0 < N) {D : Digraph (Fin N)}
    (hD : IsCanonicalConnectedDAG D) : D.IsSink ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ :=
  Digraph.isSink_iff.mpr fun w hw ↦ by have hlt : N - 1 < w.1 := hD.lt_of_adj hw; omega

/-- Every edge in a DAG with Hamiltonian numbering `σ` aligns with `σ`: `D.Adj u v → σ u < σ v`. -/
theorem IsConnectedDAG.lt_of_adj_of_hamiltonian {V : Type*} [Fintype V] {D : Digraph V}
    (hD : IsConnectedDAG D) {σ : V ≃ Fin (Fintype.card V)} (hham : ∀ (i : ℕ)
      (hi : i + 1 < Fintype.card V), D.Adj (σ.symm ⟨i, Nat.lt_of_succ_lt hi⟩)
      (σ.symm ⟨i + 1, hi⟩)) ⦃u v : V⦄ (huv : D.Adj u v) : σ u < σ v := by
  by_contra hnot
  have hvu : Relation.ReflTransGen D.Adj v u := by
    simpa only [Equiv.symm_apply_apply, Fin.eta] using
      reflTransGen_of_step_succ σ.symm hham (σ u).1 (σ u).isLt (σ v).1 (not_lt.mp hnot)
  exact (isConnectedDAG_iff.mp hD).1.not_transGen_self u (Relation.TransGen.head' huv hvu)

private lemma le_of_reflTransGen_of_order {V : Type*} {n : ℕ} {D : Digraph V} {σ : V ≃ Fin n}
    (hσ : ∀ ⦃u v : V⦄, D.Adj u v → σ u < σ v) {u v : V} (h : Relation.ReflTransGen D.Adj u v) :
    σ u ≤ σ v := by
  induction h with | refl => exact le_rfl | tail _ hxy ih => exact le_trans ih (le_of_lt (hσ hxy))

private lemma reflTransGen_iff_le_of_order {V : Type*} [Fintype V] {D : Digraph V}
    (hD : IsConnectedDAG D) {σ : V ≃ Fin (Fintype.card V)}
    (hσ : ∀ ⦃u v : V⦄, D.Adj u v → σ u < σ v) (u v : V) :
    Relation.ReflTransGen D.Adj u v ↔ σ u ≤ σ v := by
  refine ⟨le_of_reflTransGen_of_order hσ, fun hle ↦ ?_⟩
  rcases (isConnectedDAG_iff.mp hD).2 u v with huv | hvu
  · exact huv
  · rw [σ.injective (le_antisymm hle (le_of_reflTransGen_of_order hσ hvu))]

private lemma strictMono_equiv_fin_eq_refl {n : ℕ} (e : Fin n ≃ Fin n) (he : StrictMono e) :
    e = Equiv.refl (Fin n) := by
  have hle : ∀ f : Fin n ≃ Fin n, StrictMono f → ∀ k : Fin n, k ≤ f k := fun f hf ⟨m, hm⟩ ↦ by
    induction m using Nat.strong_induction_on with | _ m ih =>
      by_contra hnot; have hlt : (f ⟨m, hm⟩).1 < m := not_le.mp hnot
      exact lt_irrefl _ (lt_of_le_of_lt (ih _ hlt (lt_trans hlt hm)) (hf (Fin.mk_lt_mk.mpr hlt)))
  have hs : StrictMono e.symm := fun _ _ hab ↦ by
    by_contra h; exact absurd (he.monotone (not_lt.mp h)) (not_le.mpr (by simpa using hab))
  ext k; exact le_antisymm (by simpa using hle e.symm hs (e k)) (hle e he k)

/-- **Existence and uniqueness of the Hamiltonian numbering** for any finite connected DAG. -/
theorem IsConnectedDAG.existsUnique_hamiltonian_equiv {V : Type*} [Fintype V] {D : Digraph V}
    (hD : IsConnectedDAG D) : ∃! σ : V ≃ Fin (Fintype.card V), ∀ (i : ℕ)
      (hi : i + 1 < Fintype.card V), D.Adj (σ.symm ⟨i, Nat.lt_of_succ_lt hi⟩)
      (σ.symm ⟨i + 1, hi⟩) := by
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp (isConnectedDAG_iff.mp hD).1
  refine ⟨σ, fun i hi ↦ ?_, fun τ hτ ↦ ?_⟩
  · have huv : Relation.ReflTransGen D.Adj
        (σ.symm ⟨i, Nat.lt_of_succ_lt hi⟩) (σ.symm ⟨i + 1, hi⟩) :=
      (reflTransGen_iff_le_of_order hD hσ _ _).mpr (by simp)
    rcases Relation.ReflTransGen.cases_head huv with heq | ⟨w, huw, hwv⟩
    · exact absurd (congrArg (fun x ↦ (σ x).1) heq) (by simp)
    · have h1 : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin (Fintype.card V)) < σ w := by simpa using hσ huw
      have h2 : σ w ≤ ⟨i + 1, hi⟩ := by simpa using (reflTransGen_iff_le_of_order hD hσ w _).mp hwv
      have h1' : i < (σ w).1 := h1; have h2' : (σ w).1 ≤ i + 1 := h2
      have hw : w = σ.symm ⟨i + 1, hi⟩ := σ.injective (Fin.ext (by simp; omega)); rwa [hw] at huw
  · have hmono : StrictMono (τ.symm.trans σ) := fun a b hab ↦ by
      have hrt : Relation.ReflTransGen D.Adj (τ.symm a) (τ.symm b) := by
        simpa using reflTransGen_of_step_succ τ.symm hτ b.1 b.isLt a.1 (le_of_lt hab)
      exact lt_of_le_of_ne ((reflTransGen_iff_le_of_order hD hσ _ _).mp hrt)
        fun heq ↦ ne_of_lt hab (τ.symm.injective (σ.injective heq))
    exact Equiv.ext fun v ↦ by
      simpa using (congrFun (congrArg DFunLike.coe (strictMono_equiv_fin_eq_refl _ hmono))
        (τ v)).symm

/-- Any finite connected DAG pushes uniquely along `σ` to a canonical connected DAG with aligned
edges (`D.Adj u v → σ u < σ v`). -/
theorem IsConnectedDAG.existsUnique_canonical_equiv {V : Type*} [Fintype V] {D : Digraph V}
    (hD : IsConnectedDAG D) : ∃! σ : V ≃ Fin (Fintype.card V), IsCanonicalConnectedDAG
        (⟨fun i j ↦ D.Adj (σ.symm i) (σ.symm j)⟩ : Digraph (Fin (Fintype.card V))) ∧
      ∀ ⦃u v : V⦄, D.Adj u v → σ u < σ v := by
  obtain ⟨σ, hham, huniq⟩ := hD.existsUnique_hamiltonian_equiv
  let D' : Digraph (Fin (Fintype.card V)) := ⟨fun i j ↦ D.Adj (σ.symm i) (σ.symm j)⟩
  have hcan : IsCanonicalConnectedDAG D' := isCanonicalConnectedDAG_iff.mpr
    ⟨(Digraph.Iso.isAcyclic_iff (⟨σ.symm, fun {_ _} ↦ Iff.rfl⟩ : D'.Iso D)).mpr
      (isConnectedDAG_iff.mp hD).1, hham⟩
  exact ⟨σ, ⟨hcan, hD.lt_of_adj_of_hamiltonian hham⟩,
    fun τ ⟨hτ, _⟩ ↦ huniq τ (isCanonicalConnectedDAG_iff.mp hτ).2⟩

/-- **Non-isomorphism of distinct canonical connected DAGs** on `Fin N`. -/
theorem nonempty_iso_iff_eq_of_isCanonicalConnectedDAG {N : ℕ} {D₁ D₂ : Digraph (Fin N)}
    (h₁ : IsCanonicalConnectedDAG D₁) (h₂ : IsCanonicalConnectedDAG D₂) :
    Nonempty (D₁.Iso D₂) ↔ D₁ = D₂ := by
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun h ↦ h ▸ ⟨RelIso.refl D₁.Adj⟩⟩
  let e : Fin N ≃ Fin (Fintype.card (Fin N)) := finCongr (Fintype.card_fin N).symm
  obtain ⟨_, _, huniq⟩ := h₂.isConnectedDAG.existsUnique_hamiltonian_equiv
  have hid := (huniq (φ.toEquiv.symm.trans e) fun i hi ↦ by
      rw [Fintype.card_fin] at hi
      simpa [e] using φ.map_rel_iff.mpr ((isCanonicalConnectedDAG_iff.mp h₁).2 i hi)).trans
    (huniq e fun i hi ↦ by
      rw [Fintype.card_fin] at hi; simpa [e] using (isCanonicalConnectedDAG_iff.mp h₂).2 i hi).symm
  have hφ : ∀ i : Fin N, φ i = i := fun i ↦ by
    have h := congrFun (congrArg DFunLike.coe hid) (φ i); dsimp only [Equiv.trans_apply] at h
    rw [show φ.toEquiv.symm (φ i) = i from φ.symm_apply_apply i] at h; exact (e.injective h).symm
  ext i j; rw [← hφ i, ← hφ j, φ.map_rel_iff, hφ i, hφ j]

/-- Two digraphs have equal adjacency matrices over a ring with `1 ≠ 0` iff they are equal. -/
theorem adjMatrix_eq_iff_eq {V R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {D₁ D₂ : Digraph V} : D₁.adjMatrix R = D₂.adjMatrix R ↔ D₁ = D₂ := by
  classical
  refine ⟨fun hmat ↦ ?_, fun h ↦ h ▸ rfl⟩; ext i j
  have hij := congrFun (congrFun hmat i) j; simp only [Digraph.adjMatrix_apply] at hij
  by_cases h1 : D₁.Adj i j <;> by_cases h2 : D₂.Adj i j <;> simp_all [one_ne_zero, zero_ne_one]

/-- Two canonical connected DAGs on `Fin N` are isomorphic iff their adjacency matrices match. -/
theorem nonempty_iso_iff_adjMatrix_eq_of_isCanonicalConnectedDAG {N : ℕ} {R : Type*} [Zero R]
    [One R] [NeZero (1 : R)] {D₁ D₂ : Digraph (Fin N)} (h₁ : IsCanonicalConnectedDAG D₁)
    (h₂ : IsCanonicalConnectedDAG D₂) : Nonempty (D₁.Iso D₂) ↔ D₁.adjMatrix R = D₂.adjMatrix R :=
  by rw [nonempty_iso_iff_eq_of_isCanonicalConnectedDAG h₁ h₂, adjMatrix_eq_iff_eq]

/-- A digraph on `Fin N` is canonical connected iff edges satisfy `i < j` and `i → i + 1`. -/
theorem isCanonicalConnectedDAG_iff_forall_lt {N : ℕ} {D : Digraph (Fin N)} :
    IsCanonicalConnectedDAG D ↔ (∀ ⦃i j : Fin N⦄, D.Adj i j → i < j) ∧
      ∀ (i : ℕ) (hi : i + 1 < N), D.Adj ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ := by
  refine ⟨fun hD ↦ ⟨fun _ _ hij ↦ hD.lt_of_adj hij, (isCanonicalConnectedDAG_iff.mp hD).2⟩,
    fun ⟨hlt, hham⟩ ↦ isCanonicalConnectedDAG_iff.mpr ⟨Digraph.isAcyclic_iff.mpr fun v hv ↦ ?_,
      hham⟩⟩
  have htr : ∀ ⦃a b : Fin N⦄, Relation.TransGen D.Adj a b → a < b := fun a b hab ↦ by
    induction hab with | single h => exact hlt h | tail _ h ih => exact lt_trans ih (hlt h)
  exact lt_irrefl v (htr hv)

private lemma sum_fin_val (m : ℕ) : (∑ j : Fin m, j.1) = Nat.choose m 2 := by
  induction m with | zero => simp | succ m ih =>
    rw [Fin.sum_univ_castSucc]; simp [ih, Nat.choose_succ_succ, add_comm]

private lemma card_above_superdiag_pairs (N : ℕ) :
    Fintype.card {p : Fin N × Fin N // p.1.1 + 1 < p.2.1} = Nat.choose (N - 1) 2 := by
  let e : {p : Fin N × Fin N // p.1.1 + 1 < p.2.1} ≃ Σ j : Fin (N - 1), Fin j.1 :=
    { toFun := fun ⟨(i, j), hij⟩ ↦ ⟨⟨j.1 - 1, by
        have h1 : i.1 + 1 < j.1 := hij; have h2 := j.isLt; omega⟩,
        ⟨i.1, by change i.1 < j.1 - 1; change i.1 + 1 < j.1 at hij; omega⟩⟩
      invFun := fun ⟨j, i⟩ ↦ ⟨(⟨i.1, by have hi := i.isLt; have hj := j.isLt; omega⟩,
          ⟨j.1 + 1, by have hj := j.isLt; omega⟩), Nat.succ_lt_succ i.isLt⟩
      left_inv := fun ⟨(i, j), hij⟩ ↦ Subtype.ext (Prod.ext rfl (Fin.ext (by
        change j.1 - 1 + 1 = j.1; change i.1 + 1 < j.1 at hij; omega)))
      right_inv := fun ⟨j, i⟩ ↦ by ext <;> simp }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp_rw [Fintype.card_fin]; exact sum_fin_val (N - 1)

private noncomputable def canonicalConnectedDAGEquivFun (N : ℕ) :
    {D : Digraph (Fin N) // IsCanonicalConnectedDAG D} ≃
      ({p : Fin N × Fin N // p.1.1 + 1 < p.2.1} → Bool) := by
  classical
  refine ⟨fun D p ↦ decide (D.1.Adj p.1.1 p.1.2), fun f ↦ ⟨⟨fun i j ↦ i.1 + 1 = j.1 ∨
      ∃ (h : i.1 + 1 < j.1), f ⟨(i, j), h⟩ = true⟩, isCanonicalConnectedDAG_iff_forall_lt.mpr
      ⟨fun i j h ↦ Fin.mk_lt_mk.mpr (by rcases h with h | ⟨h, _⟩ <;> omega),
        fun _ _ ↦ Or.inl rfl⟩⟩, ?_, fun f ↦ by ext ⟨⟨i, j⟩, hij⟩; simp [Nat.ne_of_lt hij, hij]⟩
  intro ⟨D, hD⟩; ext i j; obtain ⟨hlt, hham⟩ := isCanonicalConnectedDAG_iff_forall_lt.mp hD
  dsimp only; refine ⟨?_, fun hadj ↦ ?_⟩
  · rintro (heq | ⟨_, hf⟩)
    · have hj : j = ⟨i.1 + 1, by omega⟩ := Fin.ext heq.symm; rw [hj]; exact hham i.1 (by omega)
    · simpa using hf
  · rcases lt_or_eq_of_le (Nat.succ_le_of_lt (hlt hadj)) with h | h
    · exact Or.inr ⟨h, by simp [hadj]⟩
    · exact Or.inl h

/-- Exact count of canonical connected DAGs on `Fin N`: $2^{\binom{N-1}{2}}$ for all `N`. -/
theorem card_canonicalConnectedDAG (N : ℕ) :
    Nat.card {D : Digraph (Fin N) // IsCanonicalConnectedDAG D} = 2 ^ Nat.choose (N - 1) 2 := by
  rw [Nat.card_congr (canonicalConnectedDAGEquivFun N), Nat.card_fun, Nat.card_eq_fintype_card,
    Fintype.card_bool, Nat.card_eq_fintype_card, card_above_superdiag_pairs]

/-- Formula Eq. (6) for `3 ≤ N`: $N_{\mathrm{ConDAG}} = 2^{N(N-3)/2 + 1}$. -/
theorem card_canonicalConnectedDAG_eq_formula {N : ℕ} (hN : 3 ≤ N) :
    Nat.card {D : Digraph (Fin N) // IsCanonicalConnectedDAG D} = 2 ^ (N * (N - 3) / 2 + 1) := by
  rw [card_canonicalConnectedDAG]; congr 1; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 3 = k by omega, Nat.choose_two_right,
    show k + 2 - 1 = k + 1 by omega]
  have h1 : (k + 3) * k + 2 = (k + 2) * (k + 1) := by ring
  omega

/-- Isomorphism equivalence relation on connected DAGs over `Fin N`. -/
def connectedDAGIsoSetoid (N : ℕ) : Setoid {D : Digraph (Fin N) // IsConnectedDAG D} where
  r D₁ D₂ := Nonempty (D₁.1.Iso D₂.1)
  iseqv := ⟨fun D ↦ ⟨RelIso.refl D.1.Adj⟩, fun ⟨φ⟩ ↦ ⟨φ.symm⟩, fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩⟩

private noncomputable def quotientConnectedDAGEquivCanonical (N : ℕ) :
    Quotient (connectedDAGIsoSetoid N) ≃ {D : Digraph (Fin N) // IsCanonicalConnectedDAG D} :=
  let toCan : {D : Digraph (Fin N) // IsConnectedDAG D} →
      {C : Digraph (Fin N) // IsCanonicalConnectedDAG C} := fun D ↦
    let e := (Classical.choose D.2.existsUnique_canonical_equiv).trans
      (finCongr (Fintype.card_fin N))
    ⟨⟨fun i j ↦ D.1.Adj (e.symm i) (e.symm j)⟩, isCanonicalConnectedDAG_iff.mpr
      ⟨(Digraph.Iso.isAcyclic_iff ⟨e.symm, fun {_ _} ↦ Iff.rfl⟩).mpr
        (isConnectedDAG_iff.mp D.2).1, fun i hi ↦ by
          have hs := (Classical.choose_spec D.2.existsUnique_canonical_equiv).1.1
          simpa [e] using (isCanonicalConnectedDAG_iff.mp hs).2 i (by rwa [Fintype.card_fin])⟩⟩
  let hiso : ∀ D : {D : Digraph (Fin N) // IsConnectedDAG D}, Nonempty ((toCan D).1.Iso D.1) :=
    fun D ↦ ⟨⟨((Classical.choose D.2.existsUnique_canonical_equiv).trans
      (finCongr (Fintype.card_fin N))).symm, fun {_ _} ↦ Iff.rfl⟩⟩
  { toFun := Quotient.lift toCan fun D₁ D₂ ⟨φ⟩ ↦ Subtype.ext <|
      (nonempty_iso_iff_eq_of_isCanonicalConnectedDAG (toCan D₁).2 (toCan D₂).2).mp
        (let ⟨a⟩ := hiso D₁; let ⟨b⟩ := hiso D₂; ⟨(a.trans φ).trans b.symm⟩)
    invFun := fun C ↦ Quotient.mk _ ⟨C.1, C.2.isConnectedDAG⟩
    left_inv := fun q ↦ Quotient.inductionOn q fun D ↦ Quotient.sound (hiso D)
    right_inv := fun C ↦ Subtype.ext <| (nonempty_iso_iff_eq_of_isCanonicalConnectedDAG
      (toCan ⟨C.1, C.2.isConnectedDAG⟩).2 C.2).mp (hiso ⟨C.1, C.2.isConnectedDAG⟩) }

/-- Exact number of isomorphism classes of connected DAGs on `Fin N` (`2^{\binom{N-1}{2}}`). -/
theorem card_quotient_connectedDAG_iso (N : ℕ) :
    Nat.card (Quotient (connectedDAGIsoSetoid N)) = 2 ^ Nat.choose (N - 1) 2 := by
  rw [Nat.card_congr (quotientConnectedDAGEquivCanonical N), card_canonicalConnectedDAG]

/-- Formula Eq. (6) for isomorphism classes of connected DAGs on `Fin N` (`3 ≤ N`). -/
theorem card_quotient_connectedDAG_iso_eq_formula {N : ℕ} (hN : 3 ≤ N) :
    Nat.card (Quotient (connectedDAGIsoSetoid N)) = 2 ^ (N * (N - 3) / 2 + 1) := by
  rw [Nat.card_congr (quotientConnectedDAGEquivCanonical N),
    card_canonicalConnectedDAG_eq_formula hN]

private lemma submatrix_equiv_pow {V W R : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] [Semiring R] (e : W ≃ V) (M : Matrix V V R) (k : ℕ) :
    (M ^ k).submatrix e e = (M.submatrix e e) ^ k := by
  induction k with
  | zero => ext i j; simp [Matrix.one_apply, e.injective.eq_iff]
  | succ k ih => rw [pow_succ, pow_succ, ← ih]; ext i j; simp only [Matrix.submatrix_apply,
      Matrix.mul_apply]; exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm

/-- The adjacency matrix `A` of any finite DAG on `V` satisfies `A ^ Fintype.card V = 0`. -/
theorem adjMatrix_pow_card_eq_zero_of_isAcyclic {V R : Type*} [Fintype V] [DecidableEq V]
    [Semiring R] {D : Digraph V} (hD : D.IsAcyclic) : (D.adjMatrix R) ^ Fintype.card V = 0 := by
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hD
  have hpow := (adjMatrix_submatrix_strictlyUpperTriangular_of_order (R := R) hσ).pow_card_eq_zero
  rw [Fintype.card_fin, ← submatrix_equiv_pow σ.symm (D.adjMatrix R)] at hpow
  ext u v; simpa using congrFun (congrFun hpow (σ u)) (σ v)

/-- The adjacency matrix of every finite DAG is nilpotent. -/
theorem isNilpotent_adjMatrix_of_isAcyclic {V R : Type*} [Fintype V] [DecidableEq V]
    [Semiring R] {D : Digraph V} (hD : D.IsAcyclic) : IsNilpotent (D.adjMatrix R) :=
  ⟨Fintype.card V, adjMatrix_pow_card_eq_zero_of_isAcyclic hD⟩

/-- Minimal nilpotency index `1 ≤ m ≤ Fintype.card V` with `A ^ m = 0` and `A ^ (m - 1) ≠ 0`. -/
theorem exists_nilpotencyIndex_adjMatrix_of_isAcyclic {V R : Type*} [Fintype V] [DecidableEq V]
    [Semiring R] [Nontrivial R] {D : Digraph V} (hD : D.IsAcyclic) (hV : 0 < Fintype.card V) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ Fintype.card V ∧ (D.adjMatrix R) ^ m = 0 ∧ (D.adjMatrix R) ^ (m - 1) ≠ 0 :=
  by
  have hnil := isNilpotent_adjMatrix_of_isAcyclic (R := R) hD
  have : Nonempty V := Fintype.card_pos_iff.mp hV
  have hm_pos : 0 < nilpotencyClass (D.adjMatrix R) := Nat.pos_of_ne_zero fun h0 ↦ by
    have hp := pow_nilpotencyClass hnil; rw [h0, pow_zero] at hp; exact one_ne_zero hp
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  have hspec := (nilpotencyClass_eq_succ_iff).mp hk
  have hle : nilpotencyClass (D.adjMatrix R) ≤ Fintype.card V :=
    Nat.sInf_le (adjMatrix_pow_card_eq_zero_of_isAcyclic (R := R) hD)
  rw [hk] at hle; exact ⟨k + 1, Nat.succ_pos k, hle, hspec.1, by simpa using hspec.2⟩

/-- Sharpness: the directed path DAG on `N` (`0 < N`) vertices has exact nilpotency index `N`. -/
theorem nilpotencyClass_pathDigraph_adjMatrix {R : Type*} [Semiring R] [Nontrivial R]
    {N : ℕ} (hN : 0 < N) : ((pathDigraph N).adjMatrix R) ^ N = 0 ∧
      ((pathDigraph N).adjMatrix R) ^ (N - 1) ≠ 0 ∧
        nilpotencyClass ((pathDigraph N).adjMatrix R) = N := by
  have hmat : (pathDigraph N).adjMatrix R = Matrix.jordanShift R N := by
    classical
    ext i j; rw [Digraph.adjMatrix_apply, Matrix.jordanShift_apply]; simp
  rw [hmat]; have hcls := Matrix.nilpotencyClass_jordanShift R hN
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hspec := (nilpotencyClass_eq_succ_iff).mp hcls; exact ⟨hspec.1, by simpa using hspec.2, hcls⟩

/-- The characteristic polynomial of the adjacency matrix of any finite DAG on `V` is `X ^ |V|`. -/
theorem charpoly_adjMatrix_of_isAcyclic {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    {D : Digraph V} (hD : D.IsAcyclic) : (D.adjMatrix R).charpoly = Polynomial.X ^ Fintype.card V :=
  by
  obtain ⟨σ, htri, hzero⟩ := exists_equiv_fin_adjMatrix_strictlyUpperTriangular (R := R) hD
  have hreidx : ((D.adjMatrix R).submatrix σ.symm σ.symm).charpoly = (D.adjMatrix R).charpoly := by
    simpa [Matrix.reindex_apply] using Matrix.charpoly_reindex σ (D.adjMatrix R)
  rw [← hreidx, Matrix.charpoly,
    Matrix.det_of_isUpperTriangular (Matrix.charmatrix_blockTriangular_iff.mpr htri)]
  have hdiag : ∀ i : Fin (Fintype.card V),
      ((D.adjMatrix R).submatrix σ.symm σ.symm).charmatrix i i = Polynomial.X := fun i ↦ by
    rw [Matrix.charmatrix_apply_eq, hzero i i le_rfl, map_zero, sub_zero]
  simp_rw [hdiag]; simp

/-- Every eigenvalue (`det (A - μ I) = 0` over an integral domain) of a finite DAG is zero. -/
theorem eq_zero_of_det_adjMatrix_sub_smul_eq_zero {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [IsDomain R] {D : Digraph V} (hD : D.IsAcyclic) (μ : R)
    (hdet : (D.adjMatrix R - μ • (1 : Matrix V V R)).det = 0) : μ = 0 := by
  have hpow : (D.adjMatrix R).charpoly.eval μ = 0 := by
    rw [Matrix.eval_charpoly, show Matrix.scalar V μ - D.adjMatrix R =
        -(D.adjMatrix R - μ • (1 : Matrix V V R)) by
        ext i j; by_cases h : i = j <;> simp [Matrix.scalar_apply, h],
      Matrix.det_neg, hdet, mul_zero]
  rw [charpoly_adjMatrix_of_isAcyclic hD, Polynomial.eval_pow, Polynomial.eval_X] at hpow
  exact eq_zero_of_pow_eq_zero hpow

/-- Every linear-operator eigenvalue of a finite DAG adjacency matrix over a field is `0`. -/
theorem eq_zero_of_hasEigenvalue_adjMatrix {V K : Type*} [Fintype V] [Field K]
    {D : Digraph V} (hD : D.IsAcyclic) (μ : K)
    (hμ : Module.End.HasEigenvalue (D.adjMatrix K).mulVecLin μ) : μ = 0 := by
  classical
  obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector
  have hmul : D.adjMatrix K *ᵥ v = μ • v := by simpa [Matrix.mulVecLin_apply] using hv_eig
  have hpow : ∀ k : ℕ, (D.adjMatrix K ^ k) *ᵥ v = μ ^ k • v := fun k ↦ by
    induction k with | zero => simp | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_smul, ih, smul_smul, pow_succ']
  have hzero := hpow (Fintype.card V)
  rw [adjMatrix_pow_card_eq_zero_of_isAcyclic hD, Matrix.zero_mulVec] at hzero
  exact eq_zero_of_pow_eq_zero <| by
    by_contra hne; exact hv_ne ((smul_eq_zero_iff_right hne).mp hzero.symm)

private lemma sum_fin_eq_of_le {R : Type*} [AddCommMonoid R] {a b : ℕ} (hab : a ≤ b)
    (g : Fin b → R) (hzero : ∀ i : Fin b, a ≤ i.1 → g i = 0) :
    (∑ i : Fin b, g i) = ∑ i : Fin a, g ⟨i.1, lt_of_lt_of_le i.isLt hab⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Fin.sum_univ_add, Finset.sum_eq_zero (fun (i : Fin k) _ ↦ hzero _ (by simp)), add_zero]; rfl

/-- Truncation Eq. (7): if `A ^ m = 0` (`1 ≤ m ≤ S' + 1`), filter order reduces to `m - 1`. -/
theorem graphSystemOutput_eq_trunc_of_pow_eq_zero {V R : Type*} [Fintype V] [DecidableEq V]
    [Semiring R] {A : Matrix V V R} {m : ℕ} (hm_pos : 1 ≤ m) (hm : A ^ m = 0) {S' : ℕ}
    (hle : m ≤ S' + 1) (h : Fin (S' + 1) → R) (x : V → R) :
    graphSystemOutput A S' h x = graphSystemOutput A (m - 1)
        (fun s ↦ h ⟨s.1, Nat.lt_of_lt_of_le s.isLt (by omega)⟩) x := by
  ext v; rw [graphSystemOutput_apply, graphSystemOutput_apply]
  exact sum_fin_eq_of_le (by omega) _ fun s hs ↦ by
    rw [pow_eq_zero_of_le (by omega : m ≤ s.1) hm, Matrix.zero_mulVec, Pi.zero_apply, mul_zero]

/-- Any polynomial filter of arbitrary order `S'` reduces to `m - 1` when `A ^ m = 0` (Eq. 7). -/
theorem graphSystemOutput_exists_order_lt_of_pow_eq_zero {V R : Type*} [Fintype V] [DecidableEq V]
    [Semiring R] {A : Matrix V V R} {m : ℕ} (hm_pos : 1 ≤ m) (hm : A ^ m = 0)
    (S' : ℕ) (h' : Fin (S' + 1) → R) : ∃ h : Fin ((m - 1) + 1) → R, ∀ x : V → R,
      graphSystemOutput A S' h' x = graphSystemOutput A (m - 1) h x := by
  refine ⟨fun s ↦ if hs : s.1 ≤ S' then h' ⟨s.1, Nat.lt_succ_of_le hs⟩ else 0, fun x ↦ ?_⟩
  ext v; rw [graphSystemOutput_apply, graphSystemOutput_apply]
  by_cases hle : m ≤ S' + 1
  · have htr := congrFun (graphSystemOutput_eq_trunc_of_pow_eq_zero hm_pos hm hle h' x) v
    rw [graphSystemOutput_apply, graphSystemOutput_apply] at htr; rw [htr]
    exact Finset.sum_congr rfl fun s _ ↦ by simp [show s.1 ≤ S' by have := s.isLt; omega]
  · symm; rw [sum_fin_eq_of_le (by omega : S' + 1 ≤ (m - 1) + 1) _ fun s hs ↦ by
        simp [show ¬ s.1 ≤ S' by omega]]
    exact Finset.sum_congr rfl fun s _ ↦ by simp [Nat.lt_succ_iff.mp s.isLt]

end Section3DAGs

section Section5ZeroPadding

private lemma det_cyclicCompanion_eq {R : Type*} [CommRing R] {n : ℕ}
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hlast0 : B (Fin.last n) 0 = 1)
    (hlast_ne : ∀ j : Fin (n + 1), j ≠ 0 → B (Fin.last n) j = 0)
    (hsub_tri : (B.submatrix Fin.castSucc Fin.succ).BlockTriangular id)
    (hsub_diag : ∀ i : Fin n, B i.castSucc i.succ = 1) : B.det = (-1 : R) ^ n := by
  rw [Matrix.det_succ_row B (Fin.last n), Finset.sum_eq_single (0 : Fin (n + 1))]
  · rw [Fin.succAbove_last, Fin.succAbove_zero, Matrix.det_of_isUpperTriangular hsub_tri]
    simp [hlast0, Finset.prod_eq_one fun i _ ↦ hsub_diag i]
  · intro j _ hj; simp [hlast_ne j hj]
  · intro hmem; exact absurd (Finset.mem_univ 0) hmem

/-- Exact determinant of $\mathbf{A}_{ZP}$: $\det(\mathbf{A}_{ZP}) = (-1)^{N + M - 1}$. -/
theorem det_connectedZeroPadBlocks {N M : ℕ} {R : Type*} [CommRing R]
    (hN : 0 < N) (hM : 0 < M) {A : Matrix (Fin N) (Fin N) R}
    (hstrict : ∀ i j : Fin N, j ≤ i → A i j = 0)
    (hsuper : ∀ (i : ℕ) (hi : i + 1 < N), A ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ = 1) :
    (connectedZeroPadBlocks A M).det = (-1 : R) ^ (N + M - 1) := by
  let n := N + M - 1; have hsum : N + M = n + 1 := by omega
  let e : Fin N ⊕ Fin M ≃ Fin (n + 1) := finSumFinEquiv.trans (finCongr hsum)
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.reindex e e (connectedZeroPadBlocks A M)
  rw [← Matrix.det_reindex_self e (connectedZeroPadBlocks A M)]
  have he_lt : ∀ k : Fin (n + 1), (hk : k.1 < N) → e.symm k = Sum.inl ⟨k.1, hk⟩ := fun k hk ↦
    e.injective (Fin.ext (by simp [e, finSumFinEquiv_apply_left]))
  have he_le : ∀ k : Fin (n + 1), (hk : N ≤ k.1) → e.symm k = Sum.inr ⟨k.1 - N, by omega⟩ :=
    fun k hk ↦ e.injective (Fin.ext (by simp [e, finSumFinEquiv_apply_right]; omega))
  have hlast : e.symm (Fin.last n) = Sum.inr ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩ := by
    convert he_le (Fin.last n) (by simp [n]; omega) using 2; ext; simp [n]; omega
  apply det_cyclicCompanion_eq B
  · simp [B, Matrix.reindex_apply, hlast, he_lt 0 hN]; omega
  · intro j hj; have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
    by_cases hjN : j.1 < N
    · simp [B, Matrix.reindex_apply, hlast, he_lt j hjN, hj0]
    · simp [B, Matrix.reindex_apply, hlast, he_le j (not_lt.mp hjN),
        show ¬ M - 1 + 1 = j.1 - N by omega]
  · intro i j hji; change j.1 < i.1 at hji
    simp only [B, Matrix.submatrix_apply, Matrix.reindex_apply]
    by_cases hiN : i.1 < N
    · rw [he_lt i.castSucc hiN, he_lt j.succ (by simp; omega), connectedZeroPadBlocks_inl_inl]
      exact hstrict _ _ (by change j.1 + 1 ≤ i.1; omega)
    · by_cases hjN : j.succ.1 < N
      · simp [he_le i.castSucc (by simp; omega), he_lt j.succ hjN]
      · simp [he_le i.castSucc (by simp; omega), he_le j.succ (not_lt.mp hjN),
          show ¬ i.1 - N + 1 = j.1 + 1 - N by omega]
  · intro i; simp only [B, Matrix.reindex_apply, Matrix.submatrix_apply]
    by_cases hiN1 : i.1 + 1 < N
    · rw [he_lt i.castSucc (by simp; omega), he_lt i.succ (by simp; omega),
        connectedZeroPadBlocks_inl_inl]; simpa using hsuper i.1 hiN1
    · by_cases hi_eq : i.1 + 1 = N
      · simp [he_lt i.castSucc (by simp; omega), he_le i.succ (by simp; omega), hi_eq]
      · simp [he_le i.castSucc (by simp; omega), he_le i.succ (by simp; omega),
          show i.1 - N + 1 = i.1 + 1 - N by omega]

/-- The determinant of $\mathbf{A}_{ZP}$ is either `1` or `-1`. -/
theorem det_connectedZeroPadBlocks_eq_one_or_neg_one {N M : ℕ} {R : Type*} [CommRing R]
    (hN : 0 < N) (hM : 0 < M) {A : Matrix (Fin N) (Fin N) R}
    (hstrict : ∀ i j : Fin N, j ≤ i → A i j = 0)
    (hsuper : ∀ (i : ℕ) (hi : i + 1 < N), A ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ = 1) :
    (connectedZeroPadBlocks A M).det = 1 ∨ (connectedZeroPadBlocks A M).det = -1 := by
  rw [det_connectedZeroPadBlocks hN hM hstrict hsuper]; exact neg_one_pow_eq_or R (N + M - 1)

/-- The determinant of $\mathbf{A}_{ZP}$ is a unit, so $\mathbf{A}_{ZP}$ is invertible. -/
theorem isUnit_connectedZeroPadBlocks {N M : ℕ} {R : Type*} [CommRing R]
    (hN : 0 < N) (hM : 0 < M) {A : Matrix (Fin N) (Fin N) R}
    (hstrict : ∀ i j : Fin N, j ≤ i → A i j = 0)
    (hsuper : ∀ (i : ℕ) (hi : i + 1 < N), A ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ = 1) :
    IsUnit (connectedZeroPadBlocks A M) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_connectedZeroPadBlocks hN hM hstrict hsuper]
  exact (isUnit_one.neg).pow _

/-- Over any field, `0` is not an eigenvalue of $\mathbf{A}_{ZP}$. -/
theorem not_hasEigenvalue_zero_connectedZeroPadBlocks {N M : ℕ} {K : Type*} [Field K]
    (hN : 0 < N) (hM : 0 < M) {A : Matrix (Fin N) (Fin N) K}
    (hstrict : ∀ i j : Fin N, j ≤ i → A i j = 0)
    (hsuper : ∀ (i : ℕ) (hi : i + 1 < N), A ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ = 1) :
    ¬ Module.End.HasEigenvalue (connectedZeroPadBlocks A M).mulVecLin 0 := by
  intro h0; obtain ⟨v, hv_eig, hv_ne⟩ := h0.exists_hasEigenvector
  have hmul : connectedZeroPadBlocks A M *ᵥ v = 0 := by simpa [Matrix.mulVecLin_apply] using hv_eig
  obtain ⟨u, hu⟩ := isUnit_connectedZeroPadBlocks hN hM hstrict hsuper
  exact hv_ne <| calc v = (↑u⁻¹ * (u : Matrix _ _ K)) *ᵥ v := by simp
    _ = (↑u⁻¹ : Matrix _ _ K) *ᵥ (connectedZeroPadBlocks A M *ᵥ v) := by
        rw [hu, Matrix.mulVec_mulVec]
    _ = 0 := by rw [hmul, Matrix.mulVec_zero]

/-- Specialization to canonical connected DAGs: $\det = (-1)^{N + M - 1} \in \{1, -1\}$. -/
theorem det_adjMatrix_zeroPadConnectedDigraph_of_isCanonical {N M : ℕ} {R : Type*} [CommRing R]
    (hN : 0 < N) (hM : 0 < M) {D : Digraph (Fin N)} (hD : IsCanonicalConnectedDAG D) :
    ((zeroPadConnectedDigraph D M).adjMatrix R).det = (-1 : R) ^ (N + M - 1) ∧
      (((zeroPadConnectedDigraph D M).adjMatrix R).det = 1 ∨
        ((zeroPadConnectedDigraph D M).adjMatrix R).det = -1) := by
  rw [adjMatrix_zeroPadConnectedDigraph]
  have hs := (hD.adjMatrix_strictlyUpperTriangular (R := R)).2
  have hp : ∀ (i : ℕ) (hi : i + 1 < N),
      D.adjMatrix R ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ = 1 :=
    fun i hi ↦ Digraph.adjMatrix_apply_of_adj ((isCanonicalConnectedDAG_iff.mp hD).2 i hi)
  exact ⟨det_connectedZeroPadBlocks hN hM hs hp,
    det_connectedZeroPadBlocks_eq_one_or_neg_one hN hM hs hp⟩

/-- The `M = 0` sink-to-source matrix `sinkToSourceMatrix A` (`0 < N`) has det `(-1) ^ (N - 1)`. -/
theorem det_sinkToSourceMatrix {N : ℕ} {R : Type*} [CommRing R] (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) R} (hstrict : ∀ i j : Fin N, j ≤ i → A i j = 0)
    (hsuper : ∀ (i : ℕ) (hi : i + 1 < N), A ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ = 1) :
    (sinkToSourceMatrix A).det = (-1 : R) ^ (N - 1) := by
  let n := N - 1; let e : Fin N ≃ Fin (n + 1) := finCongr (by omega : N = n + 1)
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.reindex e e (sinkToSourceMatrix A)
  rw [← Matrix.det_reindex_self e (sinkToSourceMatrix A)]
  apply det_cyclicCompanion_eq B
  · simp [B, Matrix.reindex_apply, Matrix.submatrix_apply, e]; omega
  · intro j hj; have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
    simp only [B, Matrix.reindex_apply, Matrix.submatrix_apply, sinkToSourceMatrix_apply]
    rw [ite_eq_right_iff.mpr (by simp [e, hj0])]
    exact hstrict _ _ (by
      change (e.symm j).1 ≤ (e.symm (Fin.last n)).1
      simp only [e, finCongr_symm_apply_coe, Fin.val_last]; have := j.isLt; omega)
  · intro i j hji
    simp only [B, Matrix.reindex_apply, Matrix.submatrix_apply, sinkToSourceMatrix_apply]
    rw [ite_eq_right_iff.mpr (by simp [e])]
    exact hstrict _ _ (by
      change (e.symm j.succ).1 ≤ (e.symm i.castSucc).1; change j.1 < i.1 at hji
      simp only [e, finCongr_symm_apply_coe, Fin.val_succ, Fin.val_castSucc]; omega)
  · intro i; simp only [B, Matrix.reindex_apply, Matrix.submatrix_apply, sinkToSourceMatrix_apply]
    rw [ite_eq_right_iff.mpr (by simp [e])]; have hi1 : i.1 + 1 < N := by omega
    have h1 : e.symm i.castSucc = ⟨i.1, Nat.lt_of_succ_lt hi1⟩ := by ext; simp [e]
    have h2 : e.symm i.succ = ⟨i.1 + 1, hi1⟩ := by ext; simp [e]
    rw [h1, h2]; exact hsuper i.1 hi1

/-- The `M = 0` sink-to-source matrix determinant is either `1` or `-1`. -/
theorem det_sinkToSourceMatrix_eq_one_or_neg_one {N : ℕ} {R : Type*} [CommRing R] (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) R} (hstrict : ∀ i j : Fin N, j ≤ i → A i j = 0)
    (hsuper : ∀ (i : ℕ) (hi : i + 1 < N), A ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ = 1) :
    (sinkToSourceMatrix A).det = 1 ∨ (sinkToSourceMatrix A).det = -1 := by
  rw [det_sinkToSourceMatrix hN hstrict hsuper]; exact neg_one_pow_eq_or R (N - 1)

private lemma connectedZeroPadBlocks_pow_mulVec_invariant {N M : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin N) (Fin N) R) (x : Fin N → R) : ∀ {m : ℕ}, m ≤ M →
      (∀ i : Fin N, ((connectedZeroPadBlocks A M ^ m) *ᵥ zeroPadSignal M x) (Sum.inl i) =
        ((A ^ m) *ᵥ x) i) ∧ (∀ r : Fin M, r.1 + m < M →
          ((connectedZeroPadBlocks A M ^ m) *ᵥ zeroPadSignal M x) (Sum.inr r) = 0) := by
  intro m hm; induction m with
  | zero => simp
  | succ m ih =>
    have ihm := ih (Nat.le_of_succ_le hm)
    have hstep : ∀ u, ((connectedZeroPadBlocks A M ^ (m + 1)) *ᵥ zeroPadSignal M x) u =
        (connectedZeroPadBlocks A M *ᵥ
          ((connectedZeroPadBlocks A M ^ m) *ᵥ zeroPadSignal M x)) u :=
      fun u ↦ by rw [pow_succ', Matrix.mulVec_mulVec]
    refine ⟨fun i ↦ ?_, fun r hr ↦ ?_⟩
    · rw [hstep (Sum.inl i), Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      simp only [connectedZeroPadBlocks_inl_inl, connectedZeroPadBlocks_inl_inr]
      have h2 : ∑ r : Fin M, (if i.1 + 1 = N ∧ r.1 = 0 then (1 : R) else 0) *
          ((connectedZeroPadBlocks A M ^ m) *ᵥ zeroPadSignal M x) (Sum.inr r) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by
          by_cases hc : i.1 + 1 = N ∧ r.1 = 0
          · simp [hc, ihm.2 r (by omega)]
          · simp [hc]
      rw [h2, add_zero]; simp_rw [ihm.1]
      change (A *ᵥ ((A ^ m) *ᵥ x)) i = _; rw [Matrix.mulVec_mulVec, ← pow_succ']
    · rw [hstep (Sum.inr r), Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      simp only [connectedZeroPadBlocks_inr_inl, connectedZeroPadBlocks_inr_inr]
      rw [Finset.sum_eq_zero fun j _ ↦ by simp [show ¬ (r.1 + 1 = M ∧ j.1 = 0) by omega],
        Finset.sum_eq_zero fun s _ ↦ by
          by_cases hrs : r.1 + 1 = s.1
          · simp [hrs, ihm.2 s (by omega)]
          · simp [hrs],
        add_zero]

/-- **Exact shift invariance on `Fin N`.** For `m ≤ M`, `((A_ZP ^ m) *ᵥ (x, 0))` matches
`A ^ m *ᵥ x` on `Fin N`. -/
theorem connectedZeroPadBlocks_pow_mulVec_inl {N M : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin N) (Fin N) R) (x : Fin N → R) {m : ℕ} (hm : m ≤ M) (i : Fin N) :
    ((connectedZeroPadBlocks A M ^ m) *ᵥ zeroPadSignal M x) (Sum.inl i) = ((A ^ m) *ᵥ x) i :=
  (connectedZeroPadBlocks_pow_mulVec_invariant A x hm).1 i

/-- **Shift trapping.** At step `m ≤ M`, padded vertices with `r.1 + m < M` stay zero. -/
theorem connectedZeroPadBlocks_pow_mulVec_inr_eq_zero {N M : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin N) (Fin N) R) (x : Fin N → R) {m : ℕ} (r : Fin M) (hr : r.1 + m < M) :
    ((connectedZeroPadBlocks A M ^ m) *ᵥ zeroPadSignal M x) (Sum.inr r) = 0 :=
  (connectedZeroPadBlocks_pow_mulVec_invariant A x (by omega : m ≤ M)).2 r hr

/-- Exact shift invariance for `(zeroPadConnectedDigraph D M).adjMatrix R` (`m ≤ M`). -/
theorem zeroPadConnectedDigraph_adjMatrix_pow_mulVec_inl {N M : ℕ} {R : Type*} [Semiring R]
    (D : Digraph (Fin N)) (x : Fin N → R) {m : ℕ} (hm : m ≤ M) (i : Fin N) :
    (((zeroPadConnectedDigraph D M).adjMatrix R ^ m) *ᵥ zeroPadSignal M x) (Sum.inl i) =
      (((D.adjMatrix R) ^ m) *ᵥ x) i := by
  rw [adjMatrix_zeroPadConnectedDigraph]; exact connectedZeroPadBlocks_pow_mulVec_inl _ x hm i

/-- **Exact filter output preservation on $\mathbf{A}_{ZP}$.** For `S ≤ M`, the filter output on
the zero-padded signal matches the original output on `Fin N`. -/
theorem graphSystemOutput_connectedZeroPadBlocks_inl {N M S : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin N) (Fin N) R) (h : Fin (S + 1) → R) (x : Fin N → R)
    (hS : S ≤ M) (i : Fin N) :
    graphSystemOutput (connectedZeroPadBlocks A M) S h (zeroPadSignal M x) (Sum.inl i) =
      graphSystemOutput A S h x i := by
  rw [graphSystemOutput_apply, graphSystemOutput_apply]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [connectedZeroPadBlocks_pow_mulVec_inl A x (Nat.le_trans (Nat.lt_succ_iff.mp s.isLt) hS) i]

/-- Exact filter output preservation for `zeroPadConnectedDigraph D M` (`S ≤ M`). -/
theorem graphSystemOutput_zeroPadConnectedDigraph_inl {N M S : ℕ} {R : Type*} [Semiring R]
    (D : Digraph (Fin N)) (h : Fin (S + 1) → R) (x : Fin N → R) (hS : S ≤ M) (i : Fin N) :
    graphSystemOutput ((zeroPadConnectedDigraph D M).adjMatrix R) S h
        (zeroPadSignal M x) (Sum.inl i) = graphSystemOutput (D.adjMatrix R) S h x i := by
  rw [adjMatrix_zeroPadConnectedDigraph]
  exact graphSystemOutput_connectedZeroPadBlocks_inl (D.adjMatrix R) h x hS i

/-- Equivalence of spectral filtering and polynomial shift filtering for diagonalizable `T`. -/
theorem igft_spectralFilter_eq_graphSystemOutput {W R : Type*} [Fintype W] [DecidableEq W]
    [CommRing R] (T : Matrix W W R) (V_eig : (Matrix W W R)ˣ) (lam : W → R)
    (hdiag : T = (V_eig : Matrix W W R) * Matrix.diagonal lam * (↑V_eig⁻¹ : Matrix W W R))
    (S : ℕ) (h : Fin (S + 1) → R) (z : W → R) :
    igft V_eig (spectralFilter lam S h (gft V_eig z)) = graphSystemOutput T S h z := by
  have hpow : ∀ s : ℕ, T ^ s = (V_eig : Matrix W W R) * Matrix.diagonal (fun k ↦ lam k ^ s) *
      (↑V_eig⁻¹ : Matrix W W R) := fun s ↦ by
    induction s with | zero => simp [Matrix.diagonal_one] | succ s ih =>
      rw [pow_succ, ih, hdiag]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (↑V_eig⁻¹ : Matrix W W R) (V_eig : Matrix W W R), Units.inv_mul,
        Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
      congr 2; ext k; simp [pow_succ]
  ext w; rw [igft_apply, graphSystemOutput_apply]
  have hspec : spectralFilter lam S h (gft V_eig z) = ∑ s : Fin (S + 1), h s •
      (Matrix.diagonal (fun k ↦ lam k ^ (s : ℕ)) *ᵥ ((↑V_eig⁻¹ : Matrix W W R) *ᵥ z)) := by
    ext k; rw [spectralFilter_apply, gft_apply, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hspec, Matrix.mulVec_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hpow (s : ℕ)]
  simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]

/-- **Spectral-domain output preservation.** For `S ≤ M`, IGFT of the spectral filter output on
$\mathbf{A}_{ZP}$ recovers the original DAG filter output on all `Fin N`. -/
theorem igft_spectralFilter_connectedZeroPad {N M S : ℕ} {R : Type*} [CommRing R]
    (D : Digraph (Fin N)) (V_eig : (Matrix (Fin N ⊕ Fin M) (Fin N ⊕ Fin M) R)ˣ)
    (lam : Fin N ⊕ Fin M → R)
    (hdiag : connectedZeroPadBlocks (D.adjMatrix R) M =
      (V_eig : Matrix (Fin N ⊕ Fin M) (Fin N ⊕ Fin M) R) *
        Matrix.diagonal lam * (↑V_eig⁻¹ : Matrix (Fin N ⊕ Fin M) (Fin N ⊕ Fin M) R))
    (h : Fin (S + 1) → R) (x : Fin N → R) (hS : S ≤ M) (i : Fin N) :
    igft V_eig (spectralFilter lam S h (gft V_eig (zeroPadSignal M x))) (Sum.inl i) =
      graphSystemOutput (D.adjMatrix R) S h x i := by
  rw [igft_spectralFilter_eq_graphSystemOutput _ V_eig lam hdiag,
    graphSystemOutput_connectedZeroPadBlocks_inl (D.adjMatrix R) h x hS i]

/-- **Order-independent output preservation for nilpotent DAGs** (`A ^ P = 0`, `P - 1 ≤ M`). -/
theorem graphSystemOutput_zeroPadConnectedDigraph_of_nilpotent {N M P : ℕ} {R : Type*}
    [Semiring R] (D : Digraph (Fin N)) (hP1 : 1 ≤ P) (hP : (D.adjMatrix R) ^ P = 0)
    (hPM : P - 1 ≤ M) (S' : ℕ) (h' : Fin (S' + 1) → R) :
    ∃ h : Fin ((P - 1) + 1) → R, ∀ (x : Fin N → R) (i : Fin N),
      graphSystemOutput ((zeroPadConnectedDigraph D M).adjMatrix R) (P - 1) h
          (zeroPadSignal M x) (Sum.inl i) = graphSystemOutput (D.adjMatrix R) S' h' x i := by
  obtain ⟨h, hh⟩ := graphSystemOutput_exists_order_lt_of_pow_eq_zero hP1 hP S' h'
  exact ⟨h, fun x i ↦ by rw [graphSystemOutput_zeroPadConnectedDigraph_inl D h x hPM i, ← hh x]⟩

/-- Unconditional DAG corollary: for `0 < N`, `N - 1 ≤ M`, and any finite DAG `D`, every filter
of arbitrary order `S'` has an order `N - 1` representation preserved on `Fin N`. -/
theorem graphSystemOutput_zeroPadConnectedDigraph_of_isAcyclic {N M : ℕ} {R : Type*} [Semiring R]
    (hN : 0 < N) (hNM : N - 1 ≤ M) {D : Digraph (Fin N)} (hD : D.IsAcyclic)
    (S' : ℕ) (h' : Fin (S' + 1) → R) :
    ∃ h : Fin ((N - 1) + 1) → R, ∀ (x : Fin N → R) (i : Fin N),
      graphSystemOutput ((zeroPadConnectedDigraph D M).adjMatrix R) (N - 1) h
          (zeroPadSignal M x) (Sum.inl i) = graphSystemOutput (D.adjMatrix R) S' h' x i :=
  graphSystemOutput_zeroPadConnectedDigraph_of_nilpotent D hN
    (by simpa [Fintype.card_fin] using adjMatrix_pow_card_eq_zero_of_isAcyclic (R := R) hD)
    hNM S' h'

end Section5ZeroPadding

end Papers.arxiv_2311_01073
