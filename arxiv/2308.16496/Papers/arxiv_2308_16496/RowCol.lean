module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewan Murphy, Aleks Kissinger, "Global
   Synthesis of CNOT Circuits with Holes", arXiv:2308.16496, https://arxiv.org/abs/2308.16496,
   DOI: https://doi.org/10.4204/EPTCS.384.5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_16496.ParityMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Topology-Constrained CNOT Synthesis (RowCol, Algorithm 1)

Formalizes Section 2.2 (`sec:rowcol`) and Algorithm 1 (`alg:rowcol`) of Ewan Murphy and
Aleks Kissinger, *Global Synthesis of CNOT Circuits with Holes* (`arXiv:2308.16496`,
DOI `10.4204/EPTCS.384.5`).

We first develop the block-support algebra `SupportedOn` for `ZMod 2` parity matrices and a
general single-qubit row/column elimination engine `rowColElim` operating along a BFS spanning
tree of any connected induced subgraph `G[S]` under an injective logical-to-temporal map
`t : Fin L → Fin T`. Specializing `t = id` yields Algorithm 1 (`rowCol`), while keeping `t`
general powers Algorithm 4 (`CombSynth`) in `CombSynth.lean`.

## Main definitions

* `Papers.arxiv_2308_16496.SupportedOn`: a `T × T` matrix over `ZMod 2` that agrees with the
  identity matrix outside a given active set `A : Finset (Fin T)`.
* `Papers.arxiv_2308_16496.rowColElim`: single-step topology-constrained elimination of column
  `e` and row `t q` along a BFS tree of `G[S]` rooted at `q`.
* `Papers.arxiv_2308_16496.rowCol`: Algorithm 1 (`alg:rowcol`), synthesizing a CNOT circuit
  respecting a connected topology `G` by iteratively eliminating non-cutting vertices.

## Main results

* `Papers.arxiv_2308_16496.exists_nonCutting_vertex`: every finite connected induced subgraph
  with at least two vertices has a non-cutting vertex (`¬ IsCutVertex`) whose deletion remains
  connected.
* `Papers.arxiv_2308_16496.rowColElim_spec`: correctness and topology compliance of a single
  RowCol elimination iteration on an arbitrary rectangular active slice `t '' S`.
* `Papers.arxiv_2308_16496.rowCol_respectsTopology`,
  `Papers.arxiv_2308_16496.rowCol_parityMatrix`,
  `Papers.arxiv_2308_16496.rowCol_matrix`: end-to-end soundness of Algorithm 1 (`alg:rowcol`),
  preserving the exact quantum unitary on `Cslib.Quantum.Qubits n` while obeying all edges of `G`.
-/

public section

namespace Papers.arxiv_2308_16496

open Matrix Finset

/-! ### Block-support algebra on `ZMod 2` matrices -/

/-- A `T × T` matrix `M` over `ZMod 2` is supported on `A : Finset (Fin T)` if every entry
outside `A × A` agrees with the identity matrix. -/
def SupportedOn {T : ℕ} (A : Finset (Fin T)) (M : Matrix (Fin T) (Fin T) (ZMod 2)) : Prop :=
  ∀ i j, (i ∉ A ∨ j ∉ A) → M i j = if i = j then 1 else 0

namespace SupportedOn

theorem apply {T : ℕ} {A : Finset (Fin T)} {M : Matrix (Fin T) (Fin T) (ZMod 2)}
    (hM : SupportedOn A M) {i j : Fin T} (hij : i ∉ A ∨ j ∉ A) :
    M i j = if i = j then 1 else 0 := hM i j hij

theorem one {T : ℕ} (A : Finset (Fin T)) : SupportedOn A (1 : Matrix (Fin T) (Fin T) (ZMod 2)) := by
  intro i j _
  simp [Matrix.one_apply]

theorem mono {T : ℕ} {A B : Finset (Fin T)} {M : Matrix (Fin T) (Fin T) (ZMod 2)}
    (hAB : A ⊆ B) (hM : SupportedOn A M) : SupportedOn B M := by
  intro i j hij
  exact hM i j (hij.imp (fun hi h => hi (hAB h)) (fun hj h => hj (hAB h)))

theorem rowOp_mem {T : ℕ} {A : Finset (Fin T)} {c t : Fin T} (hc : c ∈ A) (ht : t ∈ A) :
    SupportedOn A (rowOp c t) := by
  intro i j hij
  have h1 := rowOp_mul_apply c t (1 : Matrix (Fin T) (Fin T) (ZMod 2)) i j
  rw [mul_one] at h1
  rw [h1]
  by_cases hit : i = t
  · subst hit
    have hj : j ∉ A := hij.resolve_left (not_not.mpr ht)
    have h1j : i ≠ j := fun h => hj (h ▸ ht)
    have hcj : c ≠ j := fun h => hj (h ▸ hc)
    simp [h1j, hcj]
  · simp [hit, Matrix.one_apply]

theorem mul {T : ℕ} {A : Finset (Fin T)} {M N : Matrix (Fin T) (Fin T) (ZMod 2)}
    (hM : SupportedOn A M) (hN : SupportedOn A N) : SupportedOn A (M * N) := by
  intro i j hij
  rcases hij with hi | hj
  · rw [Matrix.mul_apply]
    have hrow : ∀ k, M i k * N k j = if i = k then N k j else 0 := by
      intro k
      rw [hM i k (Or.inl hi)]
      split_ifs <;> simp
    simp only [hrow, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact hN i j (Or.inl hi)
  · rw [Matrix.mul_apply]
    have hcol : ∀ k, M i k * N k j = if k = j then M i k else 0 := by
      intro k
      rw [hN k j (Or.inr hj)]
      split_ifs <;> simp
    simp only [hcol, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hM i j (Or.inr hj)

theorem inv {T : ℕ} {A : Finset (Fin T)} {M N : Matrix (Fin T) (Fin T) (ZMod 2)}
    (hM : SupportedOn A M) (hMN : M * N = 1) (hNM : N * M = 1) : SupportedOn A N := by
  intro i j hij
  rcases hij with hi | hj
  · have h1 := congrFun (congrFun hMN i) j
    rw [Matrix.mul_apply] at h1
    have hrow : ∀ k, M i k * N k j = if i = k then N k j else 0 := by
      intro k
      rw [hM i k (Or.inl hi)]
      split_ifs <;> simp
    simp only [hrow, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.one_apply] at h1
    exact h1
  · have h1 := congrFun (congrFun hNM i) j
    rw [Matrix.mul_apply] at h1
    have hcol : ∀ k, N i k * M k j = if k = j then N i k else 0 := by
      intro k
      rw [hM k j (Or.inr hj)]
      split_ifs <;> simp
    simp only [hcol, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.one_apply] at h1
    exact h1

theorem erase_of_unitRowCol {T : ℕ} {A : Finset (Fin T)} {M : Matrix (Fin T) (Fin T) (ZMod 2)}
    {e : Fin T} (hM : SupportedOn A M)
    (hrow : ∀ j, M e j = if e = j then 1 else 0)
    (hcol : ∀ i, M i e = if i = e then 1 else 0) : SupportedOn (A.erase e) M := by
  intro i j hij
  rcases hij with hi | hj
  · rw [Finset.mem_erase] at hi
    by_cases hie : i = e
    · subst hie; exact hrow j
    · exact hM i j (Or.inl fun h => hi ⟨hie, h⟩)
  · rw [Finset.mem_erase] at hj
    by_cases hje : j = e
    · subst hje; exact hcol i
    · exact hM i j (Or.inr fun h => hj ⟨hje, h⟩)

theorem parityMatrix_of_mem {T : ℕ} {A : Finset (Fin T)} {C : CnotCircuit T}
    (hC : ∀ g ∈ C, g.ctrl ∈ A ∧ g.target ∈ A) : SupportedOn A C.parityMatrix := by
  induction C with
  | nil => rw [CnotCircuit.parityMatrix_nil]; exact one A
  | cons g C ih =>
    rw [CnotCircuit.parityMatrix_cons, g.toRowOp_eq]
    have hg := hC g List.mem_cons_self
    exact mul (ih fun x hx => hC x (List.mem_cons_of_mem _ hx)) (rowOp_mem hg.1 hg.2)

theorem mul_apply_of_notMem {T : ℕ} {A : Finset (Fin T)}
    {M N : Matrix (Fin T) (Fin T) (ZMod 2)} (hM : SupportedOn A M) {i : Fin T} (hi : i ∉ A)
    (j : Fin T) : (M * N) i j = N i j := by
  rw [Matrix.mul_apply]
  have hrow : ∀ k, M i k * N k j = if i = k then N k j else 0 := by
    intro k
    rw [hM i k (Or.inl hi)]
    split_ifs <;> simp
  simp [hrow]

theorem mul_apply_col_of_notMem {T : ℕ} {A : Finset (Fin T)}
    {M N : Matrix (Fin T) (Fin T) (ZMod 2)} (hM : SupportedOn A M) {j : Fin T}
    (hNcol : ∀ k ∈ A, N k j = 0) (i : Fin T) (hi : i ∈ A) : (M * N) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k ∈ A
  · simp [hNcol k hk]
  · have hik : i ≠ k := fun h => hk (h ▸ hi)
    simp [hM i k (Or.inr hk), hik]

theorem mul_eq_one_of_card_le_one {T : ℕ} {A : Finset (Fin T)}
    {M : Matrix (Fin T) (Fin T) (ZMod 2)} (hM : SupportedOn A M) (hu : IsUnit M)
    (hcard : A.card ≤ 1) : M = 1 := by
  ext i j
  by_cases hi : i ∈ A
  · by_cases hj : j ∈ A
    · have hij : i = j := Finset.card_le_one.mp hcard i hi j hj
      subst hij
      simp only [Matrix.one_apply_eq]
      obtain ⟨U, rfl⟩ := hu
      have h1 := congrFun (congrFun U.val_inv i) i
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
      have hsum : ∑ k, U.val i k * U.inv k i = U.val i i * U.inv i i :=
        Finset.sum_eq_single i (fun k _ hki => by
          have hkA : k ∉ A := fun hk => hki (Finset.card_le_one.mp hcard k hk i hi)
          rw [hM i k (Or.inr hkA), ite_eq_right (Ne.symm hki), zero_mul])
          (fun h => absurd (Finset.mem_univ i) h)
      rw [hsum] at h1
      by_contra hne
      have h0 : U.val i i = 0 := by
        by_contra h0
        exact hne (zmod2_eq_one_of_ne_zero h0)
      rw [h0, zero_mul] at h1
      exact absurd h1 (by decide)
    · rw [hM i j (Or.inr hj), Matrix.one_apply]
  · rw [hM i j (Or.inl hi), Matrix.one_apply]

end SupportedOn

/-! ### Non-cutting vertices and BFS parent structure on connected subgraphs -/

/-- Removing a vertex from a finite connected induced subgraph `G[S]` with `1 < S.card`:
there exists `v ∈ S` that is not a cut vertex of `G[S]` (in the sense of
`TauCeti`'s `SimpleGraph.IsCutVertex`) and whose deletion `G[S.erase v]` stays connected. -/
theorem exists_nonCutting_vertex {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (hconn : (G.induce (S : Set V)).Connected) (hcard : 1 < S.card) :
    ∃ (v : V) (hv : v ∈ S), ¬ (G.induce (S : Set V)).IsCutVertex ⟨v, hv⟩ ∧
      (G.induce ((S.erase v : Finset V) : Set V)).Connected := by
  have : Finite (S : Set V) := Set.Finite.to_subtype S.finite_toSet
  have : Nontrivial (S : Set V) := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
    exact ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hab (congrArg Subtype.val h)⟩⟩
  obtain ⟨v, hvconn⟩ := hconn.exists_connected_induce_compl_singleton_of_finite_nontrivial
  refine ⟨v.1, v.2, ?_, ?_⟩
  · rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
    rintro ⟨u, w, huv, hwv, -, hwalk⟩
    have hreach : ((G.induce (S : Set V)).induce ({v}ᶜ : Set (S : Set V))).Reachable
        ⟨u, huv⟩ ⟨w, hwv⟩ := hvconn ⟨u, huv⟩ ⟨w, hwv⟩
    obtain ⟨p⟩ := hreach
    have hmem : v ∈ (p.map (SimpleGraph.Embedding.induce ({v}ᶜ : Set (S : Set V))).toHom).support :=
      hwalk _
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hmem
    obtain ⟨x, -, hx⟩ := hmem
    exact x.2 (show x.1 = v from hx)
  · let e : ((G.induce (S : Set V)).induce ({v}ᶜ : Set (S : Set V))) ≃g
        (G.induce ((S.erase v.1 : Finset V) : Set V)) :=
      { toFun := fun x => ⟨x.1.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr
          ⟨fun h => x.2 (Subtype.ext h), x.1.2⟩)⟩
        invFun := fun y => ⟨⟨y.1, Finset.mem_of_mem_erase (Finset.mem_coe.mp y.2)⟩,
          fun h => (Finset.mem_erase.mp (Finset.mem_coe.mp y.2)).1 (congrArg Subtype.val h)⟩
        left_inv := fun x => by cases x; rfl
        right_inv := fun y => by cases y; rfl
        map_rel_iff' := by intro x y; rfl }
    exact hvconn.map e.toHom e.surjective

/-- Graph distance from `v` to root `q` inside the induced subgraph `G[S]`. -/
noncomputable def distIn {L : ℕ} (G : SimpleGraph (Fin L)) (S : Finset (Fin L))
    (q v : Fin L) : ℕ :=
  if h : q ∈ S ∧ v ∈ S then (G.induce (S : Set (Fin L))).dist ⟨v, h.2⟩ ⟨q, h.1⟩ else 0

private theorem distIn_self {L : ℕ} (G : SimpleGraph (Fin L)) (S : Finset (Fin L))
    (q : Fin L) : distIn G S q q = 0 := by
  unfold distIn
  split_ifs <;> simp

private theorem distIn_eq_zero_iff {L : ℕ} {G : SimpleGraph (Fin L)} {S : Finset (Fin L)}
    (hconn : (G.induce (S : Set (Fin L))).Connected) {q v : Fin L}
    (hq : q ∈ S) (hv : v ∈ S) : distIn G S q v = 0 ↔ v = q := by
  rw [distIn, dite_eq_left ⟨hq, hv⟩, hconn.dist_eq_zero_iff, Subtype.mk.injEq]

private theorem distIn_lt_card {L : ℕ} {G : SimpleGraph (Fin L)} {S : Finset (Fin L)}
    (hconn : (G.induce (S : Set (Fin L))).Connected) {q v : Fin L}
    (hq : q ∈ S) (hv : v ∈ S) : distIn G S q v < S.card := by
  rw [distIn, dite_eq_left ⟨hq, hv⟩]
  obtain ⟨p, hp, hlen⟩ := hconn.exists_path_of_dist ⟨v, hv⟩ ⟨q, hq⟩
  rw [← hlen]
  have hnodup : (p.support.map Subtype.val).Nodup := hp.support_nodup.map Subtype.val_injective
  have hsub : (p.support.map Subtype.val).toFinset ⊆ S := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact y.2
  have hle : p.support.length ≤ S.card := by
    calc p.support.length = (p.support.map Subtype.val).length := (List.length_map _).symm
      _ = (p.support.map Subtype.val).toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
      _ ≤ S.card := Finset.card_le_card hsub
  rw [SimpleGraph.Walk.length_support] at hle
  omega

private theorem exists_bfs_parent {L : ℕ} {G : SimpleGraph (Fin L)} {S : Finset (Fin L)}
    (hconn : (G.induce (S : Set (Fin L))).Connected) {q v : Fin L}
    (hq : q ∈ S) (hv : v ∈ S) (hne : v ≠ q) :
    ∃ u ∈ S, G.Adj u v ∧ distIn G S q u < distIn G S q v := by
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist ⟨v, hv⟩ ⟨q, hq⟩
  cases w with
  | nil => exact absurd rfl hne
  | @cons _ u _ hadj w' =>
    rcases u with ⟨u, hu⟩
    refine ⟨u, hu, hadj.symm, ?_⟩
    rw [distIn, dite_eq_left ⟨hq, hu⟩, distIn, dite_eq_left ⟨hq, hv⟩]
    have hle : (G.induce (S : Set (Fin L))).dist ⟨u, hu⟩ ⟨q, hq⟩ ≤ w'.length :=
      SimpleGraph.dist_le w'
    have hlen : (SimpleGraph.Walk.cons hadj w').length = w'.length + 1 := rfl
    omega

/-- BFS parent of `v ∈ S \ {q}` in the connected induced subgraph `G[S]` rooted at `q`. -/
private noncomputable def parentIn {L : ℕ} (G : SimpleGraph (Fin L)) (S : Finset (Fin L))
    (hconn : (G.induce (S : Set (Fin L))).Connected) {q : Fin L} (hq : q ∈ S)
    (v : Fin L) : Fin L :=
  if h : v ∈ S ∧ v ≠ q then (exists_bfs_parent hconn hq h.1 h.2).choose else q

private theorem parentIn_spec {L : ℕ} {G : SimpleGraph (Fin L)} {S : Finset (Fin L)}
    (hconn : (G.induce (S : Set (Fin L))).Connected) {q v : Fin L}
    (hq : q ∈ S) (hv : v ∈ S) (hne : v ≠ q) :
    parentIn G S hconn hq v ∈ S ∧
      G.Adj (parentIn G S hconn hq v) v ∧
      distIn G S q (parentIn G S hconn hq v) < distIn G S q v := by
  rw [parentIn, dite_eq_left ⟨hv, hne⟩]
  exact (exists_bfs_parent hconn hq hv hne).choose_spec

/-! ### Helper predicates for `G[S]`-edge operations along `t : Fin L → Fin T` -/

/-- Every CNOT gate in `ops` acts along an edge of `G[S]` mapped through `t : Fin L → Fin T`. -/
def EdgesInSlice {L T : ℕ} (G : SimpleGraph (Fin L)) (S : Finset (Fin L))
    (t : Fin L → Fin T) (ops : CnotCircuit T) : Prop :=
  ∀ g ∈ ops, ∃ u ∈ S, ∃ v ∈ S, G.Adj u v ∧ g.ctrl = t u ∧ g.target = t v

namespace EdgesInSlice

theorem mem {L T : ℕ} {G : SimpleGraph (Fin L)} {S : Finset (Fin L)} {t : Fin L → Fin T}
    {ops : CnotCircuit T} (h : EdgesInSlice G S t ops) {g : CnotGate T} (hg : g ∈ ops) :
    ∃ u ∈ S, ∃ v ∈ S, G.Adj u v ∧ g.ctrl = t u ∧ g.target = t v := h g hg

theorem reverse {L T : ℕ} {G : SimpleGraph (Fin L)} {S : Finset (Fin L)} {t : Fin L → Fin T}
    {ops : CnotCircuit T} (h : EdgesInSlice G S t ops) :
    EdgesInSlice G S t ops.reverse := fun g hg => h g (List.mem_reverse.mp hg)

theorem of_forall {L T : ℕ} {G : SimpleGraph (Fin L)} {S : Finset (Fin L)} {t : Fin L → Fin T}
    {ops : CnotCircuit T}
    (h : ∀ g ∈ ops, ∃ u ∈ S, ∃ v ∈ S, G.Adj u v ∧ g.ctrl = t u ∧ g.target = t v) :
    EdgesInSlice G S t ops := h

theorem nil {L T : ℕ} {G : SimpleGraph (Fin L)} {S : Finset (Fin L)} {t : Fin L → Fin T} :
    EdgesInSlice G S t [] := fun _ h => absurd h List.not_mem_nil

theorem cons {L T : ℕ} {G : SimpleGraph (Fin L)} {S : Finset (Fin L)} {t : Fin L → Fin T}
    {g : CnotGate T} {ops : CnotCircuit T}
    (hg : ∃ u ∈ S, ∃ v ∈ S, G.Adj u v ∧ g.ctrl = t u ∧ g.target = t v)
    (hops : EdgesInSlice G S t ops) : EdgesInSlice G S t (g :: ops) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hg
  · exact hops x hx

theorem append {L T : ℕ} {G : SimpleGraph (Fin L)} {S : Finset (Fin L)} {t : Fin L → Fin T}
    {ops₁ ops₂ : CnotCircuit T}
    (h₁ : EdgesInSlice G S t ops₁) (h₂ : EdgesInSlice G S t ops₂) :
    EdgesInSlice G S t (ops₁ ++ ops₂) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact h₁ x h
  · exact h₂ x h

theorem supportedOn {L T : ℕ} {G : SimpleGraph (Fin L)} {S : Finset (Fin L)}
    {t : Fin L → Fin T} {ops : CnotCircuit T} (h : EdgesInSlice G S t ops) :
    SupportedOn (S.image t) ops.parityMatrix := by
  refine SupportedOn.parityMatrix_of_mem fun g hg => ?_
  obtain ⟨u, hu, v, hv, -, hgc, hgt⟩ := h g hg
  exact ⟨hgc ▸ Finset.mem_image_of_mem t hu, hgt ▸ Finset.mem_image_of_mem t hv⟩

theorem respectsTopology_id {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {ops : CnotCircuit n} (h : EdgesInSlice G S id ops) : ops.RespectsTopology G := by
  rw [CnotCircuit.respectsTopology_iff]
  intro g hg
  obtain ⟨u, -, v, -, hadj, hgc, hgt⟩ := h g hg
  simpa [hgc, hgt] using hadj

end EdgesInSlice

/-! ### Phase 1: Column elimination on a BFS tree of `G[S]` -/

/-- Propagate a `1` in column `e` from `u ∈ S` up along BFS parent pointers to root `q ∈ S`. -/
private noncomputable def bringOneToRoot {L T : ℕ} (G : SimpleGraph (Fin L)) (S : Finset (Fin L))
    (hconn : (G.induce (S : Set (Fin L))).Connected) {q : Fin L} (hq : q ∈ S)
    (t : Fin L → Fin T) (ht : Function.Injective t) (e : Fin T) :
    ℕ → Fin L → Matrix (Fin T) (Fin T) (ZMod 2) → CnotCircuit T
  | 0, _, _ => []
  | d + 1, u, P =>
    if hu : u ∈ S ∧ u ≠ q then
      let p := parentIn G S hconn hq u
      if P (t p) e = 1 then
        bringOneToRoot G S hconn hq t ht e d p P
      else
        let hne : t u ≠ t p := fun h => (parentIn_spec hconn hq hu.1 hu.2).2.1.ne (ht h).symm
        let g : CnotGate T := ⟨t u, t p, hne⟩
        g :: bringOneToRoot G S hconn hq t ht e d p (g.toRowOp * P)
    else []

private theorem bringOneToRoot_spec {L T : ℕ} {G : SimpleGraph (Fin L)} {S : Finset (Fin L)}
    (hconn : (G.induce (S : Set (Fin L))).Connected) {q : Fin L} (hq : q ∈ S)
    {t : Fin L → Fin T} (ht : Function.Injective t) (e : Fin T) :
    ∀ (d : ℕ) (u : Fin L) (P : Matrix (Fin T) (Fin T) (ZMod 2)),
      u ∈ S → distIn G S q u ≤ d → P (t u) e = 1 →
      let ops := bringOneToRoot G S hconn hq t ht e d u P
      EdgesInSlice G S t ops ∧ (ops.parityMatrix * P) (t q) e = 1 := by
  intro d
  induction d with
  | zero =>
    intro u P hu hd hPu
    have huq : u = q := (distIn_eq_zero_iff hconn hq hu).mp (Nat.eq_zero_of_le_zero hd)
    subst huq
    dsimp only [bringOneToRoot]
    exact ⟨EdgesInSlice.nil, by simpa using hPu⟩
  | succ d ih =>
    intro u P hu hd hPu
    dsimp only [bringOneToRoot]
    by_cases huq : u = q
    · subst huq
      rw [dite_eq_right (fun h => h.2 rfl)]
      exact ⟨EdgesInSlice.nil, by simpa using hPu⟩
    · have hspec := parentIn_spec hconn hq hu huq
      set p := parentIn G S hconn hq u
      have hp_dist : distIn G S q p ≤ d := Nat.lt_succ_iff.mp (lt_of_lt_of_le hspec.2.2 hd)
      rw [dite_eq_left ⟨hu, huq⟩]
      split_ifs with hPp
      · exact ih p P hspec.1 hp_dist hPp
      · have hne : t u ≠ t p := fun h => hspec.2.1.ne (ht h).symm
        let g : CnotGate T := ⟨t u, t p, hne⟩
        have hPp0 : P (t p) e = 0 := by
          by_contra h0
          exact hPp (zmod2_eq_one_of_ne_zero h0)
        have hPp1 : (g.toRowOp * P) (t p) e = 1 := by
          rw [g.toRowOp_mul_apply_same, hPp0, hPu, zero_add]
        obtain ⟨hedges, hroot⟩ := ih p (g.toRowOp * P) hspec.1 hp_dist hPp1
        refine ⟨EdgesInSlice.cons ⟨u, hu, p, hspec.1, hspec.2.1.symm, rfl, rfl⟩ hedges, ?_⟩
        rw [CnotCircuit.parityMatrix_cons, mul_assoc]
        exact hroot

/-- Process one BFS layer (top-down fill): for each `v` in `vs`, if `P (t v) e = 0`, add
`R(t (parent v), t v)`. -/
private noncomputable def fillLayer {L T : ℕ} (G : SimpleGraph (Fin L)) (S : Finset (Fin L))
    (hconn : (G.induce (S : Set (Fin L))).Connected) {q : Fin L} (hq : q ∈ S)
    (t : Fin L → Fin T) (ht : Function.Injective t) (e : Fin T) :
    List (Fin L) → Matrix (Fin T) (Fin T) (ZMod 2) → CnotCircuit T
  | [], _ => []
  | v :: vs, P =>
    if hv : v ∈ S ∧ v ≠ q then
      if P (t v) e = 1 then
        fillLayer G S hconn hq t ht e vs P
      else
        let p := parentIn G S hconn hq v
        let hne : t p ≠ t v := fun h => (parentIn_spec hconn hq hv.1 hv.2).2.1.ne (ht h)
        let g : CnotGate T := ⟨t p, t v, hne⟩
        g :: fillLayer G S hconn hq t ht e vs (g.toRowOp * P)
    else fillLayer G S hconn hq t ht e vs P

private theorem fillLayer_spec {L T : ℕ} {G : SimpleGraph (Fin L)} {S : Finset (Fin L)}
    (hconn : (G.induce (S : Set (Fin L))).Connected) {q : Fin L} (hq : q ∈ S)
    {t : Fin L → Fin T} (ht : Function.Injective t) (e : Fin T) (d : ℕ) :
    ∀ (vs : List (Fin L)) (P : Matrix (Fin T) (Fin T) (ZMod 2)),
      (∀ v ∈ vs, v ∈ S ∧ v ≠ q ∧ distIn G S q v = d) →
      (∀ u ∈ S, distIn G S q u < d → P (t u) e = 1) →
      let ops := fillLayer G S hconn hq t ht e vs P
      EdgesInSlice G S t ops ∧
        (∀ u ∈ S, distIn G S q u < d → (ops.parityMatrix * P) (t u) e = 1) ∧
        (∀ v ∈ vs, (ops.parityMatrix * P) (t v) e = 1) ∧
        (∀ u ∈ S, u ∉ vs → (ops.parityMatrix * P) (t u) e = P (t u) e) := by
  intro vs
  induction vs with
  | nil =>
    intro P _ hprev
    dsimp only [fillLayer]
    exact ⟨EdgesInSlice.nil, fun u hu hd => by simpa using hprev u hu hd,
      fun _ h => absurd h List.not_mem_nil, fun _ _ _ => by simp⟩
  | cons v vs ih =>
    intro P hvs hprev
    obtain ⟨hvS, hvne, hvd⟩ := hvs v List.mem_cons_self
    have hvs' : ∀ w ∈ vs, w ∈ S ∧ w ≠ q ∧ distIn G S q w = d :=
      fun w hw => hvs w (List.mem_cons_of_mem _ hw)
    dsimp only [fillLayer]
    rw [dite_eq_left ⟨hvS, hvne⟩]
    split_ifs with hPv
    · obtain ⟨he, hp, hm, hu⟩ := ih P hvs' hprev
      refine ⟨he, hp, fun w hw => ?_, fun u huS hunot => ?_⟩
      · rcases List.mem_cons.mp hw with hwv | hw
        · subst hwv
          by_cases hww : w ∈ vs
          · exact hm w hww
          · rw [hu w hvS hww]; exact hPv
        · exact hm w hw
      · exact hu u huS fun h => hunot (List.mem_cons_of_mem _ h)
    · have hspec := parentIn_spec hconn hq hvS hvne
      set p := parentIn G S hconn hq v
      have hne : t p ≠ t v := fun h => hspec.2.1.ne (ht h)
      let g : CnotGate T := ⟨t p, t v, hne⟩
      have hPv0 : P (t v) e = 0 := by
        by_contra h0; exact hPv (zmod2_eq_one_of_ne_zero h0)
      have hPp1 : P (t p) e = 1 := hprev p hspec.1 (hvd ▸ hspec.2.2)
      have hPv1 : (g.toRowOp * P) (t v) e = 1 := by
        rw [g.toRowOp_mul_apply_same, hPv0, hPp1, zero_add]
      have hprev' : ∀ u ∈ S, distIn G S q u < d → (g.toRowOp * P) (t u) e = 1 := by
        intro u hu hd
        have huv : t u ≠ t v := fun h => by
          have := ht h; subst this; omega
        rw [g.toRowOp_mul_apply_of_ne _ huv]
        exact hprev u hu hd
      obtain ⟨he, hp, hm, hu⟩ := ih (g.toRowOp * P) hvs' hprev'
      refine ⟨EdgesInSlice.cons ⟨p, hspec.1, v, hvS, hspec.2.1, rfl, rfl⟩ he,
        fun u huS hd => by rw [CnotCircuit.parityMatrix_cons, mul_assoc]; exact hp u huS hd,
        fun w hw => ?_, fun u huS hunot => ?_⟩
      · rw [CnotCircuit.parityMatrix_cons, mul_assoc]
        rcases List.mem_cons.mp hw with hwv | hw
        · subst hwv
          by_cases hww : w ∈ vs
          · exact hm w hww
          · rw [hu w hvS hww]; exact hPv1
        · exact hm w hw
      · rw [CnotCircuit.parityMatrix_cons, mul_assoc]
        have huv : u ≠ v := fun h => hunot (h ▸ List.mem_cons_self)
        have huvs : u ∉ vs := fun h => hunot (List.mem_cons_of_mem _ h)
        rw [hu u huS huvs, g.toRowOp_mul_apply_of_ne _ (fun h => huv (ht h))]

/-- All vertices of `S` at exact BFS distance `d` from `q`. -/
private noncomputable def layerVerts {L : ℕ} (G : SimpleGraph (Fin L)) (S : Finset (Fin L))
    (q : Fin L) (d : ℕ) : List (Fin L) :=
  (S.filter (fun v => distIn G S q v = d)).toList

private theorem mem_layerVerts_iff {L : ℕ} {G : SimpleGraph (Fin L)} {S : Finset (Fin L)}
    {q v : Fin L} {d : ℕ} : v ∈ layerVerts G S q d ↔ v ∈ S ∧ distIn G S q v = d := by
  simp [layerVerts]

private theorem nodup_layerVerts {L : ℕ} (G : SimpleGraph (Fin L)) (S : Finset (Fin L))
    (q : Fin L) (d : ℕ) : (layerVerts G S q d).Nodup :=
  Finset.nodup_toList _

/-- Top-down fill across BFS layers `1, ..., D`: makes `P (t v) e = 1` for all `v ∈ S`. -/
private noncomputable def fillUpTo {L T : ℕ} (G : SimpleGraph (Fin L)) (S : Finset (Fin L))
    (hconn : (G.induce (S : Set (Fin L))).Connected) {q : Fin L} (hq : q ∈ S)
    (t : Fin L → Fin T) (ht : Function.Injective t) (e : Fin T) :
    ℕ → Matrix (Fin T) (Fin T) (ZMod 2) → CnotCircuit T
  | 0, _ => []
  | d + 1, P =>
    let ops₁ := fillUpTo G S hconn hq t ht e d P
    let P₁ := ops₁.parityMatrix * P
    let ops₂ := fillLayer G S hconn hq t ht e (layerVerts G S q (d + 1)) P₁
    ops₁ ++ ops₂

private theorem fillUpTo_spec {L T : ℕ} {G : SimpleGraph (Fin L)} {S : Finset (Fin L)}
    (hconn : (G.induce (S : Set (Fin L))).Connected) {q : Fin L} (hq : q ∈ S)
    {t : Fin L → Fin T} (ht : Function.Injective t) (e : Fin T) :
    ∀ (D : ℕ) (P : Matrix (Fin T) (Fin T) (ZMod 2)),
      P (t q) e = 1 →
      let ops := fillUpTo G S hconn hq t ht e D P
      EdgesInSlice G S t ops ∧
        (∀ u ∈ S, distIn G S q u ≤ D → (ops.parityMatrix * P) (t u) e = 1) := by
  intro D
  induction D with
  | zero =>
    intro P hPq
    dsimp only [fillUpTo]
    refine ⟨EdgesInSlice.nil, fun u hu hd => ?_⟩
    have huq : u = q := (distIn_eq_zero_iff hconn hq hu).mp (Nat.eq_zero_of_le_zero hd)
    subst huq
    simpa using hPq
  | succ d ih =>
    intro P hPq
    dsimp only [fillUpTo]
    obtain ⟨he₁, h₁⟩ := ih P hPq
    set ops₁ := fillUpTo G S hconn hq t ht e d P
    set P₁ := ops₁.parityMatrix * P
    have hvs : ∀ v ∈ layerVerts G S q (d + 1), v ∈ S ∧ v ≠ q ∧ distIn G S q v = d + 1 := by
      intro v hv
      obtain ⟨hvS, hvd⟩ := mem_layerVerts_iff.mp hv
      refine ⟨hvS, ?_, hvd⟩
      rintro rfl
      rw [distIn_self] at hvd
      omega
    have hprev : ∀ u ∈ S, distIn G S q u < d + 1 → P₁ (t u) e = 1 :=
      fun u hu hd => h₁ u hu (Nat.lt_succ_iff.mp hd)
    obtain ⟨he₂, hp₂, hm₂, -⟩ := fillLayer_spec hconn hq ht e (d + 1)
      (layerVerts G S q (d + 1)) P₁ hvs hprev
    refine ⟨EdgesInSlice.append he₁ he₂, fun u hu hd => ?_⟩
    rw [CnotCircuit.parityMatrix_append, mul_assoc]
    rcases Nat.lt_or_eq_of_le hd with hlt | heq
    · exact hp₂ u hu hlt
    · exact hm₂ u (mem_layerVerts_iff.mpr ⟨hu, heq⟩)

/-- Bottom-up clear on a single BFS layer: apply `R(t (parent v), t v)` for every `v` in `vs`. -/
private noncomputable def clearLayer {L T : ℕ} (G : SimpleGraph (Fin L)) (S : Finset (Fin L))
    (hconn : (G.induce (S : Set (Fin L))).Connected) {q : Fin L} (hq : q ∈ S)
    (t : Fin L → Fin T) (ht : Function.Injective t) : List (Fin L) → CnotCircuit T
  | [] => []
  | v :: vs =>
    if hv : v ∈ S ∧ v ≠ q then
      let p := parentIn G S hconn hq v
      let hne : t p ≠ t v := fun h => (parentIn_spec hconn hq hv.1 hv.2).2.1.ne (ht h)
      ⟨t p, t v, hne⟩ :: clearLayer G S hconn hq t ht vs
    else clearLayer G S hconn hq t ht vs

private theorem clearLayer_spec {L T : ℕ} {G : SimpleGraph (Fin L)} {S : Finset (Fin L)}
    (hconn : (G.induce (S : Set (Fin L))).Connected) {q : Fin L} (hq : q ∈ S)
    {t : Fin L → Fin T} (ht : Function.Injective t) (e : Fin T) (d : ℕ) :
    ∀ (vs : List (Fin L)) (P : Matrix (Fin T) (Fin T) (ZMod 2)),
      vs.Nodup →
      (∀ v ∈ vs, v ∈ S ∧ v ≠ q ∧ distIn G S q v = d) →
      (∀ u ∈ S, distIn G S q u < d → P (t u) e = 1) →
      (∀ v ∈ vs, P (t v) e = 1) →
      let ops := clearLayer G S hconn hq t ht vs
      EdgesInSlice G S t ops ∧
        (∀ v ∈ vs, (ops.parityMatrix * P) (t v) e = 0) ∧
        (∀ u ∈ S, u ∉ vs → (ops.parityMatrix * P) (t u) e = P (t u) e) := by
  intro vs
  induction vs with
  | nil =>
    intro P _ _ _ _
    dsimp only [clearLayer]
    exact ⟨EdgesInSlice.nil, fun _ h => absurd h List.not_mem_nil, fun _ _ _ => by simp⟩
  | cons v vs ih =>
    intro P hnd hvs hprev hones
    obtain ⟨hvnot, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨hvS, hvne, hvd⟩ := hvs v List.mem_cons_self
    have hvs' : ∀ w ∈ vs, w ∈ S ∧ w ≠ q ∧ distIn G S q w = d :=
      fun w hw => hvs w (List.mem_cons_of_mem _ hw)
    have hspec := parentIn_spec hconn hq hvS hvne
    set p := parentIn G S hconn hq v
    have hne : t p ≠ t v := fun h => hspec.2.1.ne (ht h)
    let g : CnotGate T := ⟨t p, t v, hne⟩
    have hPp1 : P (t p) e = 1 := hprev p hspec.1 (hvd ▸ hspec.2.2)
    have hPv1 : P (t v) e = 1 := hones v List.mem_cons_self
    have hPv0 : (g.toRowOp * P) (t v) e = 0 := by
      rw [g.toRowOp_mul_apply_same, hPv1, hPp1]
      decide
    have hprev' : ∀ u ∈ S, distIn G S q u < d → (g.toRowOp * P) (t u) e = 1 := by
      intro u hu hd
      have huv : t u ≠ t v := fun h => by
        have := ht h; subst this; omega
      rw [g.toRowOp_mul_apply_of_ne _ huv]
      exact hprev u hu hd
    have hones' : ∀ w ∈ vs, (g.toRowOp * P) (t w) e = 1 := by
      intro w hw
      have hwv : t w ≠ t v := fun h => hvnot (ht h ▸ hw)
      rw [g.toRowOp_mul_apply_of_ne _ hwv]
      exact hones w (List.mem_cons_of_mem _ hw)
    obtain ⟨he, hclr, hunt⟩ := ih (g.toRowOp * P) hnd' hvs' hprev' hones'
    dsimp only [clearLayer]
    rw [dite_eq_left ⟨hvS, hvne⟩]
    refine ⟨EdgesInSlice.cons ⟨p, hspec.1, v, hvS, hspec.2.1, rfl, rfl⟩ he,
      fun w hw => ?_, fun u hu hunot => ?_⟩
    · rw [CnotCircuit.parityMatrix_cons, mul_assoc]
      rcases List.mem_cons.mp hw with hwv | hw
      · subst hwv; rw [hunt w hvS hvnot]; exact hPv0
      · exact hclr w hw
    · rw [CnotCircuit.parityMatrix_cons, mul_assoc]
      have huv : u ≠ v := fun h => hunot (h ▸ List.mem_cons_self)
      have huvs : u ∉ vs := fun h => hunot (List.mem_cons_of_mem _ h)
      rw [hunt u hu huvs, g.toRowOp_mul_apply_of_ne _ (fun h => huv (ht h))]

/-- Bottom-up clear from BFS depth `D` down to `1`: clears every non-root `v ∈ S \ {q}` in col `e`.
-/
private noncomputable def clearDownFrom {L T : ℕ} (G : SimpleGraph (Fin L)) (S : Finset (Fin L))
    (hconn : (G.induce (S : Set (Fin L))).Connected) {q : Fin L} (hq : q ∈ S)
    (t : Fin L → Fin T) (ht : Function.Injective t) : ℕ → CnotCircuit T
  | 0 => []
  | d + 1 =>
    clearLayer G S hconn hq t ht (layerVerts G S q (d + 1)) ++
      clearDownFrom G S hconn hq t ht d

private theorem clearDownFrom_spec {L T : ℕ} {G : SimpleGraph (Fin L)} {S : Finset (Fin L)}
    (hconn : (G.induce (S : Set (Fin L))).Connected) {q : Fin L} (hq : q ∈ S)
    {t : Fin L → Fin T} (ht : Function.Injective t) (e : Fin T) :
    ∀ (D : ℕ) (P : Matrix (Fin T) (Fin T) (ZMod 2)),
      (∀ u ∈ S, distIn G S q u ≤ D → P (t u) e = 1) →
      (∀ u ∈ S, D < distIn G S q u → P (t u) e = 0) →
      let ops := clearDownFrom G S hconn hq t ht D
      EdgesInSlice G S t ops ∧
        (ops.parityMatrix * P) (t q) e = 1 ∧
        (∀ u ∈ S, u ≠ q → (ops.parityMatrix * P) (t u) e = 0) := by
  intro D
  induction D with
  | zero =>
    intro P hle hgt
    dsimp only [clearDownFrom]
    refine ⟨EdgesInSlice.nil, by simpa using hle q hq (by rw [distIn_self]), fun u hu hne => ?_⟩
    have hpos : 0 < distIn G S q u := Nat.pos_of_ne_zero fun h0 =>
      hne ((distIn_eq_zero_iff hconn hq hu).mp h0)
    simpa using hgt u hu hpos
  | succ d ih =>
    intro P hle hgt
    dsimp only [clearDownFrom]
    have hvs : ∀ v ∈ layerVerts G S q (d + 1), v ∈ S ∧ v ≠ q ∧ distIn G S q v = d + 1 := by
      intro v hv
      obtain ⟨hvS, hvd⟩ := mem_layerVerts_iff.mp hv
      refine ⟨hvS, ?_, hvd⟩
      rintro rfl; rw [distIn_self] at hvd; omega
    have hprev : ∀ u ∈ S, distIn G S q u < d + 1 → P (t u) e = 1 :=
      fun u hu hd => hle u hu (Nat.le_of_lt hd)
    have hones : ∀ v ∈ layerVerts G S q (d + 1), P (t v) e = 1 :=
      fun v hv => hle v (mem_layerVerts_iff.mp hv).1 (le_of_eq (mem_layerVerts_iff.mp hv).2)
    obtain ⟨he₁, hclr, hunt⟩ := clearLayer_spec hconn hq ht e (d + 1)
      (layerVerts G S q (d + 1)) P (nodup_layerVerts G S q (d + 1)) hvs hprev hones
    set ops₁ := clearLayer G S hconn hq t ht (layerVerts G S q (d + 1))
    set P₁ := ops₁.parityMatrix * P
    have hle₁ : ∀ u ∈ S, distIn G S q u ≤ d → P₁ (t u) e = 1 := by
      intro u hu hd
      have hnot : u ∉ layerVerts G S q (d + 1) := by
        rw [mem_layerVerts_iff]; omega
      rw [hunt u hu hnot]
      exact hle u hu (Nat.le_succ_of_le hd)
    have hgt₁ : ∀ u ∈ S, d < distIn G S q u → P₁ (t u) e = 0 := by
      intro u hu hd
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hd) with hgt' | heq
      · have hnot : u ∉ layerVerts G S q (d + 1) := by
          rw [mem_layerVerts_iff]; omega
        rw [hunt u hu hnot]
        exact hgt u hu hgt'
      · exact hclr u (mem_layerVerts_iff.mpr ⟨hu, heq.symm⟩)
    obtain ⟨he₂, hroot, hzero⟩ := ih P₁ hle₁ hgt₁
    refine ⟨EdgesInSlice.append he₁ he₂, ?_, fun u hu hne => ?_⟩
    · rw [CnotCircuit.parityMatrix_append, mul_assoc]; exact hroot
    · rw [CnotCircuit.parityMatrix_append, mul_assoc]; exact hzero u hu hne

/-- Complete topology-constrained column elimination on `G[S]` rooted at `q` for column `e`. -/
noncomputable def elimCol {L T : ℕ} (G : SimpleGraph (Fin L)) (S : Finset (Fin L))
    (hconn : (G.induce (S : Set (Fin L))).Connected) {q : Fin L} (hq : q ∈ S)
    (t : Fin L → Fin T) (ht : Function.Injective t) (e : Fin T)
    (P : Matrix (Fin T) (Fin T) (ZMod 2)) (hcol : ∃ u ∈ S, P (t u) e = 1) : CnotCircuit T :=
  let u := hcol.choose
  let ops₁ := bringOneToRoot G S hconn hq t ht e S.card u P
  let P₁ := ops₁.parityMatrix * P
  let ops₂ := fillUpTo G S hconn hq t ht e S.card P₁
  let ops₃ := clearDownFrom G S hconn hq t ht S.card
  ops₁ ++ ops₂ ++ ops₃

/-- Correctness of `elimCol`: reduces column `e` within `t '' S` to `1` at `t q` and `0` elsewhere
using only `G[S]`-edge operations. -/
theorem elimCol_spec {L T : ℕ} {G : SimpleGraph (Fin L)} {S : Finset (Fin L)}
    (hconn : (G.induce (S : Set (Fin L))).Connected) {q : Fin L} (hq : q ∈ S)
    {t : Fin L → Fin T} (ht : Function.Injective t) (e : Fin T)
    (P : Matrix (Fin T) (Fin T) (ZMod 2)) (hcol : ∃ u ∈ S, P (t u) e = 1) :
    let ops := elimCol G S hconn hq t ht e P hcol
    EdgesInSlice G S t ops ∧
      (ops.parityMatrix * P) (t q) e = 1 ∧
      (∀ u ∈ S, u ≠ q → (ops.parityMatrix * P) (t u) e = 0) := by
  dsimp only [elimCol]
  set u := hcol.choose
  have huS : u ∈ S := hcol.choose_spec.1
  have hPu : P (t u) e = 1 := hcol.choose_spec.2
  have hud : distIn G S q u ≤ S.card := Nat.le_of_lt (distIn_lt_card hconn hq huS)
  obtain ⟨he₁, hroot₁⟩ := bringOneToRoot_spec hconn hq ht e S.card u P huS hud hPu
  set ops₁ := bringOneToRoot G S hconn hq t ht e S.card u P
  set P₁ := ops₁.parityMatrix * P
  obtain ⟨he₂, hfill⟩ := fillUpTo_spec hconn hq ht e S.card P₁ hroot₁
  set ops₂ := fillUpTo G S hconn hq t ht e S.card P₁
  set P₂ := ops₂.parityMatrix * P₁
  have hgt : ∀ w ∈ S, S.card < distIn G S q w → P₂ (t w) e = 0 := by
    intro w hw hlt
    have := distIn_lt_card hconn hq hw
    omega
  obtain ⟨he₃, hroot₃, hzero₃⟩ := clearDownFrom_spec hconn hq ht e S.card P₂ hfill hgt
  refine ⟨EdgesInSlice.append (EdgesInSlice.append he₁ he₂) he₃, ?_, fun w hw hne => ?_⟩
  · simpa [P₂, P₁, mul_assoc] using hroot₃
  · simpa [P₂, P₁, mul_assoc] using hzero₃ w hw hne

/-! ### Phase 2: Row elimination on a BFS tree of `G[S]` preserving column `e` -/

/-- Process one BFS layer bottom-up for row elimination: clears every mark `m v` for `v ∈ vs`
into its BFS parent `parent v` using at most 2 edge CNOTs per vertex and never using `t q` as
control. -/
private noncomputable def elimRowLayer {L T : ℕ} (G : SimpleGraph (Fin L)) (S : Finset (Fin L))
    (hconn : (G.induce (S : Set (Fin L))).Connected) {q : Fin L} (hq : q ∈ S)
    (t : Fin L → Fin T) (ht : Function.Injective t) :
    List (Fin L) → (Fin L → ZMod 2) → CnotCircuit T × (Fin L → ZMod 2)
  | [], m => ([], m)
  | v :: vs, m =>
    if hv : v ∈ S ∧ v ≠ q then
      if m v = 0 then
        elimRowLayer G S hconn hq t ht vs m
      else
        let p := parentIn G S hconn hq v
        have hadj : G.Adj p v := (parentIn_spec hconn hq hv.1 hv.2).2.1
        let hvp : t v ≠ t p := fun h => hadj.ne (ht h).symm
        let hpv : t p ≠ t v := fun h => hadj.ne (ht h)
        if p = q then
          let g : CnotGate T := ⟨t v, t q, fun h => hv.2 (ht h)⟩
          let m' := Function.update m v 0
          let res := elimRowLayer G S hconn hq t ht vs m'
          (g :: res.1, res.2)
        else if m p = 1 then
          let g : CnotGate T := ⟨t v, t p, hvp⟩
          let m' := Function.update m v 0
          let res := elimRowLayer G S hconn hq t ht vs m'
          (g :: res.1, res.2)
        else
          let g₁ : CnotGate T := ⟨t p, t v, hpv⟩
          let g₂ : CnotGate T := ⟨t v, t p, hvp⟩
          let m' := Function.update (Function.update m v 0) p 1
          let res := elimRowLayer G S hconn hq t ht vs m'
          (g₁ :: g₂ :: res.1, res.2)
    else elimRowLayer G S hconn hq t ht vs m

private theorem elimRowLayer_spec {L T : ℕ} {G : SimpleGraph (Fin L)} {S : Finset (Fin L)}
    (hconn : (G.induce (S : Set (Fin L))).Connected) {q : Fin L} (hq : q ∈ S)
    {t : Fin L → Fin T} (ht : Function.Injective t) (e : Fin T) (d : ℕ) :
    ∀ (vs : List (Fin L)) (P : Matrix (Fin T) (Fin T) (ZMod 2)) (m : Fin L → ZMod 2),
      vs.Nodup →
      (∀ v ∈ vs, v ∈ S ∧ v ≠ q ∧ distIn G S q v = d) →
      m q = 0 →
      (∀ u ∈ S, d < distIn G S q u → m u = 0) →
      P (t q) e = 1 →
      (∀ u ∈ S, u ≠ q → P (t u) e = 0) →
      (∀ k : Fin T, P (t q) k + ∑ u ∈ S.erase q, m u * P (t u) k = if e = k then 1 else 0) →
      let res := elimRowLayer G S hconn hq t ht vs m
      let P' := res.1.parityMatrix * P
      EdgesInSlice G S t res.1 ∧
        res.2 q = 0 ∧
        (∀ u ∈ S, d < distIn G S q u → res.2 u = 0) ∧
        (∀ v ∈ vs, res.2 v = 0) ∧
        (∀ u ∈ S, distIn G S q u = d → u ∉ vs → res.2 u = m u) ∧
        P' (t q) e = 1 ∧
        (∀ u ∈ S, u ≠ q → P' (t u) e = 0) ∧
        (∀ k : Fin T, P' (t q) k + ∑ u ∈ S.erase q, res.2 u * P' (t u) k =
          if e = k then 1 else 0) := by
  intro vs
  induction vs with
  | nil =>
    intro P m _ _ hmq hgt hPq hPu hinv
    dsimp only [elimRowLayer]
    refine ⟨EdgesInSlice.nil, hmq, hgt, fun _ h => absurd h List.not_mem_nil,
      fun _ _ _ _ => rfl, by simpa using hPq, fun u hu hne => by simpa using hPu u hu hne,
      fun k => by simpa using hinv k⟩
  | cons v vs ih =>
    intro P m hnd hvs hmq hgt hPq hPu hinv
    obtain ⟨hvnot, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨hvS, hvne, hvd⟩ := hvs v List.mem_cons_self
    have hvs' : ∀ w ∈ vs, w ∈ S ∧ w ≠ q ∧ distIn G S q w = d :=
      fun w hw => hvs w (List.mem_cons_of_mem _ hw)
    dsimp only [elimRowLayer]
    rw [dite_eq_left ⟨hvS, hvne⟩]
    by_cases hmv0 : m v = 0
    · rw [ite_eq_left hmv0]
      obtain ⟨he, hq2, hgt2, hvs2, hkeep2, hPq2, hPu2, hinv2⟩ :=
        ih P m hnd' hvs' hmq hgt hPq hPu hinv
      refine ⟨he, hq2, hgt2, fun w hw => ?_, fun u hu hud hunot => ?_, hPq2, hPu2, hinv2⟩
      · rcases List.mem_cons.mp hw with hwv | hw
        · subst hwv; rw [hkeep2 w hvS hvd hvnot]; exact hmv0
        · exact hvs2 w hw
      · exact hkeep2 u hu hud fun h => hunot (List.mem_cons_of_mem _ h)
    · rw [ite_eq_right hmv0]
      have hmv1 : m v = 1 := zmod2_eq_one_of_ne_zero hmv0
      have hspec := parentIn_spec hconn hq hvS hvne
      set p := parentIn G S hconn hq v
      have hpd : distIn G S q p < d := hvd ▸ hspec.2.2
      have hv_er : v ∈ S.erase q := Finset.mem_erase.mpr ⟨hvne, hvS⟩
      by_cases hpq : p = q
      · rw [ite_eq_left hpq]
        -- Case 1: parent is `q`: apply `R(t v, t q)` and set `m' v = 0`
        let g : CnotGate T := ⟨t v, t q, fun h => hvne (ht h)⟩
        let P₁ := g.toRowOp * P
        let m' := Function.update m v 0
        have hm'q : m' q = 0 := by simp [m', hvne.symm, hmq]
        have hm'gt : ∀ u ∈ S, d < distIn G S q u → m' u = 0 := by
          intro u hu hd
          have huv : u ≠ v := fun h => by subst h; omega
          simp [m', huv, hgt u hu hd]
        have hP₁q : P₁ (t q) e = 1 := by
          rw [show P₁ = g.toRowOp * P from rfl, g.toRowOp_mul_apply_same,
            hPq, hPu v hvS hvne, add_zero]
        have hP₁u : ∀ u ∈ S, u ≠ q → P₁ (t u) e = 0 := by
          intro u hu hne
          rw [show P₁ = g.toRowOp * P from rfl,
            g.toRowOp_mul_apply_of_ne _ (fun h => hne (ht h))]
          exact hPu u hu hne
        have hinv₁ : ∀ k : Fin T,
            P₁ (t q) k + ∑ u ∈ S.erase q, m' u * P₁ (t u) k = if e = k then 1 else 0 := by
          intro k
          have hPqk : P₁ (t q) k = P (t q) k + P (t v) k :=
            g.toRowOp_mul_apply_same P k
          have hsum : ∑ u ∈ S.erase q, m' u * P₁ (t u) k =
              (∑ u ∈ S.erase q, m u * P (t u) k) + P (t v) k := by
            rw [← Finset.add_sum_erase _ _ hv_er, ← Finset.add_sum_erase _ _ hv_er]
            have hrest : ∑ u ∈ (S.erase q).erase v, m' u * P₁ (t u) k =
                ∑ u ∈ (S.erase q).erase v, m u * P (t u) k := by
              refine Finset.sum_congr rfl fun u hu => ?_
              have huv : u ≠ v := (Finset.mem_erase.mp hu).1
              have huq : u ≠ q := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
              rw [show m' u = m u by simp [m', huv],
                show P₁ (t u) k = P (t u) k from
                  g.toRowOp_mul_apply_of_ne P (fun h => huq (ht h)) k]
            rw [hrest, show m' v = 0 by simp [m'], hmv1, zero_mul, one_mul, zero_add]
            rw [add_comm (P (t v) k), add_assoc, zmod2_add_self, add_zero]
          rw [hPqk, hsum, ← hinv k]
          calc P (t q) k + P (t v) k + ((∑ u ∈ S.erase q, m u * P (t u) k) + P (t v) k)
              = P (t q) k + (∑ u ∈ S.erase q, m u * P (t u) k) + (P (t v) k + P (t v) k) := by
                ring
            _ = P (t q) k + ∑ u ∈ S.erase q, m u * P (t u) k := by rw [zmod2_add_self, add_zero]
        obtain ⟨he, hq2, hgt2, hvs2, hkeep2, hPq2, hPu2, hinv2⟩ :=
          ih P₁ m' hnd' hvs' hm'q hm'gt hP₁q hP₁u hinv₁
        refine ⟨EdgesInSlice.cons ⟨v, hvS, q, hq, hpq ▸ hspec.2.1.symm, rfl, rfl⟩ he,
          hq2, hgt2, fun w hw => ?_, fun u hu hud hunot => ?_, ?_, ?_, ?_⟩
        · rcases List.mem_cons.mp hw with hwv | hw
          · subst hwv; rw [hkeep2 w hvS hvd hvnot]; simp [m']
          · exact hvs2 w hw
        · have huv : u ≠ v := fun h => hunot (h ▸ List.mem_cons_self)
          have huvs : u ∉ vs := fun h => hunot (List.mem_cons_of_mem _ h)
          rw [hkeep2 u hu hud huvs]; simp [m', huv]
        · simpa [P₁, mul_assoc] using hPq2
        · intro u hu hne; simpa [P₁, mul_assoc] using hPu2 u hu hne
        · intro k; simpa [P₁, mul_assoc] using hinv2 k
      · rw [ite_eq_right hpq]
        by_cases hmp1 : m p = 1
        · rw [ite_eq_left hmp1]
          -- Case 2: `p ≠ q` and `m p = 1`: apply `R(t v, t p)` and set `m' v = 0`
          have hvp : t v ≠ t p := fun h => hspec.2.1.ne (ht h).symm
          let g : CnotGate T := ⟨t v, t p, hvp⟩
          let P₁ := g.toRowOp * P
          let m' := Function.update m v 0
          have hp_er : p ∈ S.erase q := Finset.mem_erase.mpr ⟨hpq, hspec.1⟩
          have hpv : p ≠ v := hspec.2.1.ne
          have hp_er2 : p ∈ (S.erase q).erase v := Finset.mem_erase.mpr ⟨hpv, hp_er⟩
          have hm'q : m' q = 0 := by simp [m', hvne.symm, hmq]
          have hm'gt : ∀ u ∈ S, d < distIn G S q u → m' u = 0 := by
            intro u hu hd
            have huv : u ≠ v := fun h => by subst h; omega
            simp [m', huv, hgt u hu hd]
          have hP₁q : P₁ (t q) e = 1 := by
            rw [show P₁ = g.toRowOp * P from rfl,
              g.toRowOp_mul_apply_of_ne _ (fun h => hpq (ht h).symm)]
            exact hPq
          have hP₁u : ∀ u ∈ S, u ≠ q → P₁ (t u) e = 0 := by
            intro u hu hne
            rw [show P₁ = g.toRowOp * P from rfl, g.toRowOp_mul_apply]
            split_ifs with hup
            · rw [hPu p hspec.1 hpq, hPu v hvS hvne, add_zero]
            · exact hPu u hu hne
          have hinv₁ : ∀ k : Fin T,
              P₁ (t q) k + ∑ u ∈ S.erase q, m' u * P₁ (t u) k = if e = k then 1 else 0 := by
            intro k
            have hPqk : P₁ (t q) k = P (t q) k :=
              g.toRowOp_mul_apply_of_ne P (fun h => hpq (ht h).symm) k
            have hsum : ∑ u ∈ S.erase q, m' u * P₁ (t u) k =
                ∑ u ∈ S.erase q, m u * P (t u) k := by
              rw [← Finset.add_sum_erase _ _ hv_er, ← Finset.add_sum_erase _ _ hv_er,
                ← Finset.add_sum_erase _ _ hp_er2, ← Finset.add_sum_erase _ _ hp_er2]
              have hrest : ∑ u ∈ ((S.erase q).erase v).erase p, m' u * P₁ (t u) k =
                  ∑ u ∈ ((S.erase q).erase v).erase p, m u * P (t u) k := by
                refine Finset.sum_congr rfl fun u hu => ?_
                have hup : u ≠ p := (Finset.mem_erase.mp hu).1
                have huv : u ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
                rw [show m' u = m u by simp [m', huv],
                  show P₁ (t u) k = P (t u) k from
                    g.toRowOp_mul_apply_of_ne P (fun h => hup (ht h)) k]
              rw [hrest, show m' v = 0 by simp [m'], show m' p = 1 by simp [m', hpv, hmp1],
                hmv1, hmp1,
                show P₁ (t p) k = P (t p) k + P (t v) k from g.toRowOp_mul_apply_same P k]
              ring
            rw [hPqk, hsum, hinv k]
          obtain ⟨he, hq2, hgt2, hvs2, hkeep2, hPq2, hPu2, hinv2⟩ :=
            ih P₁ m' hnd' hvs' hm'q hm'gt hP₁q hP₁u hinv₁
          refine ⟨EdgesInSlice.cons ⟨v, hvS, p, hspec.1, hspec.2.1.symm, rfl, rfl⟩ he,
            hq2, hgt2, fun w hw => ?_, fun u hu hud hunot => ?_, ?_, ?_, ?_⟩
          · rcases List.mem_cons.mp hw with hwv | hw
            · subst hwv; rw [hkeep2 w hvS hvd hvnot]; simp [m']
            · exact hvs2 w hw
          · have huv : u ≠ v := fun h => hunot (h ▸ List.mem_cons_self)
            have huvs : u ∉ vs := fun h => hunot (List.mem_cons_of_mem _ h)
            rw [hkeep2 u hu hud huvs]; simp [m', huv]
          · simpa [P₁, mul_assoc] using hPq2
          · intro u hu hne; simpa [P₁, mul_assoc] using hPu2 u hu hne
          · intro k; simpa [P₁, mul_assoc] using hinv2 k
        · rw [ite_eq_right hmp1]
          -- Case 3: `p ≠ q` and `m p = 0`: apply `R(t p, t v)` then `R(t v, t p)`, swap marks
          have hvp : t v ≠ t p := fun h => hspec.2.1.ne (ht h).symm
          have hpv : t p ≠ t v := hvp.symm
          let g₁ : CnotGate T := ⟨t p, t v, hpv⟩
          let g₂ : CnotGate T := ⟨t v, t p, hvp⟩
          let P₁ := g₂.toRowOp * (g₁.toRowOp * P)
          let m' := Function.update (Function.update m v 0) p 1
          have hp_er : p ∈ S.erase q := Finset.mem_erase.mpr ⟨hpq, hspec.1⟩
          have hpv_ne : p ≠ v := hspec.2.1.ne
          have hp_er2 : p ∈ (S.erase q).erase v := Finset.mem_erase.mpr ⟨hpv_ne, hp_er⟩
          have hmp0 : m p = 0 := by
            by_contra h0; exact hmp1 (zmod2_eq_one_of_ne_zero h0)
          have hP₁_p : ∀ k, P₁ (t p) k = P (t v) k := by
            intro k
            rw [show P₁ = g₂.toRowOp * (g₁.toRowOp * P) from rfl,
              g₂.toRowOp_mul_apply_same, g₁.toRowOp_mul_apply_same,
              g₁.toRowOp_mul_apply_of_ne _ hpv]
            calc P (t p) k + (P (t v) k + P (t p) k)
                = (P (t p) k + P (t p) k) + P (t v) k := by ring
              _ = P (t v) k := by rw [zmod2_add_self, zero_add]
          have hP₁_other : ∀ {u : Fin L}, u ≠ p → u ≠ v → ∀ k, P₁ (t u) k = P (t u) k := by
            intro u hup huv k
            rw [show P₁ = g₂.toRowOp * (g₁.toRowOp * P) from rfl,
              g₂.toRowOp_mul_apply_of_ne _ (fun h => hup (ht h)),
              g₁.toRowOp_mul_apply_of_ne _ (fun h => huv (ht h))]
          have hm'q : m' q = 0 := by simp [m', Ne.symm hpq, hvne.symm, hmq]
          have hm'gt : ∀ u ∈ S, d < distIn G S q u → m' u = 0 := by
            intro u hu hd
            have hup : u ≠ p := fun h => by subst h; omega
            have huv : u ≠ v := fun h => by subst h; omega
            simp [m', hup, huv, hgt u hu hd]
          have hP₁q : P₁ (t q) e = 1 := by
            rw [hP₁_other (Ne.symm hpq) hvne.symm]; exact hPq
          have hP₁u : ∀ u ∈ S, u ≠ q → P₁ (t u) e = 0 := by
            intro u hu hne
            by_cases hup : u = p
            · subst hup; rw [hP₁_p]; exact hPu v hvS hvne
            · by_cases huv : u = v
              · subst huv
                rw [show P₁ = g₂.toRowOp * (g₁.toRowOp * P) from rfl,
                  g₂.toRowOp_mul_apply_of_ne _ hvp, g₁.toRowOp_mul_apply_same,
                  hPu u hvS hvne, hPu p hspec.1 hpq, add_zero]
              · rw [hP₁_other hup huv]; exact hPu u hu hne
          have hinv₁ : ∀ k : Fin T,
              P₁ (t q) k + ∑ u ∈ S.erase q, m' u * P₁ (t u) k = if e = k then 1 else 0 := by
            intro k
            have hPqk : P₁ (t q) k = P (t q) k := hP₁_other (Ne.symm hpq) hvne.symm k
            have hsum : ∑ u ∈ S.erase q, m' u * P₁ (t u) k =
                ∑ u ∈ S.erase q, m u * P (t u) k := by
              rw [← Finset.add_sum_erase _ _ hv_er, ← Finset.add_sum_erase _ _ hv_er,
                ← Finset.add_sum_erase _ _ hp_er2, ← Finset.add_sum_erase _ _ hp_er2]
              have hrest : ∑ u ∈ ((S.erase q).erase v).erase p, m' u * P₁ (t u) k =
                  ∑ u ∈ ((S.erase q).erase v).erase p, m u * P (t u) k := by
                refine Finset.sum_congr rfl fun u hu => ?_
                have hup : u ≠ p := (Finset.mem_erase.mp hu).1
                have huv : u ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
                rw [show m' u = m u by simp [m', hup, huv], hP₁_other hup huv]
              rw [hrest, show m' v = 0 by simp [m', Ne.symm hpv_ne], show m' p = 1 by simp [m'],
                hmv1, hmp0, hP₁_p]
              ring
            rw [hPqk, hsum, hinv k]
          obtain ⟨he, hq2, hgt2, hvs2, hkeep2, hPq2, hPu2, hinv2⟩ :=
            ih P₁ m' hnd' hvs' hm'q hm'gt hP₁q hP₁u hinv₁
          refine ⟨EdgesInSlice.cons ⟨p, hspec.1, v, hvS, hspec.2.1, rfl, rfl⟩
              (EdgesInSlice.cons ⟨v, hvS, p, hspec.1, hspec.2.1.symm, rfl, rfl⟩ he),
            hq2, hgt2, fun w hw => ?_, fun u hu hud hunot => ?_, ?_, ?_, ?_⟩
          · rcases List.mem_cons.mp hw with hwv | hw
            · subst hwv; rw [hkeep2 w hvS hvd hvnot]; simp [m', Ne.symm hpv_ne]
            · exact hvs2 w hw
          · have huv : u ≠ v := fun h => hunot (h ▸ List.mem_cons_self)
            have huvs : u ∉ vs := fun h => hunot (List.mem_cons_of_mem _ h)
            have hup : u ≠ p := fun h => by subst h; omega
            rw [hkeep2 u hu hud huvs]; simp [m', hup, huv]
          · simpa [P₁, mul_assoc] using hPq2
          · intro u hu hne; simpa [P₁, mul_assoc] using hPu2 u hu hne
          · intro k; simpa [P₁, mul_assoc] using hinv2 k

/-- Bottom-up row elimination from BFS depth `D` down to `1`. -/
private noncomputable def elimRowDownFrom {L T : ℕ} (G : SimpleGraph (Fin L)) (S : Finset (Fin L))
    (hconn : (G.induce (S : Set (Fin L))).Connected) {q : Fin L} (hq : q ∈ S)
    (t : Fin L → Fin T) (ht : Function.Injective t) :
    ℕ → (Fin L → ZMod 2) → CnotCircuit T × (Fin L → ZMod 2)
  | 0, m => ([], m)
  | d + 1, m =>
    let res₁ := elimRowLayer G S hconn hq t ht (layerVerts G S q (d + 1)) m
    let res₂ := elimRowDownFrom G S hconn hq t ht d res₁.2
    (res₁.1 ++ res₂.1, res₂.2)

private theorem elimRowDownFrom_spec {L T : ℕ} {G : SimpleGraph (Fin L)} {S : Finset (Fin L)}
    (hconn : (G.induce (S : Set (Fin L))).Connected) {q : Fin L} (hq : q ∈ S)
    {t : Fin L → Fin T} (ht : Function.Injective t) (e : Fin T) :
    ∀ (D : ℕ) (P : Matrix (Fin T) (Fin T) (ZMod 2)) (m : Fin L → ZMod 2),
      m q = 0 →
      (∀ u ∈ S, D < distIn G S q u → m u = 0) →
      P (t q) e = 1 →
      (∀ u ∈ S, u ≠ q → P (t u) e = 0) →
      (∀ k : Fin T, P (t q) k + ∑ u ∈ S.erase q, m u * P (t u) k = if e = k then 1 else 0) →
      let res := elimRowDownFrom G S hconn hq t ht D m
      let P' := res.1.parityMatrix * P
      EdgesInSlice G S t res.1 ∧
        P' (t q) e = 1 ∧
        (∀ u ∈ S, u ≠ q → P' (t u) e = 0) ∧
        (∀ k : Fin T, P' (t q) k = if e = k then 1 else 0) := by
  intro D
  induction D with
  | zero =>
    intro P m _ hgt hPq hPu hinv
    dsimp only [elimRowDownFrom]
    refine ⟨EdgesInSlice.nil, by simpa using hPq, fun u hu hne => by simpa using hPu u hu hne,
      fun k => ?_⟩
    have hzero : ∑ u ∈ S.erase q, m u * P (t u) k = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      obtain ⟨hne, huS⟩ := Finset.mem_erase.mp hu
      have hpos : 0 < distIn G S q u := Nat.pos_of_ne_zero fun h0 =>
        hne ((distIn_eq_zero_iff hconn hq huS).mp h0)
      rw [hgt u huS hpos, zero_mul]
    simpa [hzero] using hinv k
  | succ d ih =>
    intro P m hmq hgt hPq hPu hinv
    dsimp only [elimRowDownFrom]
    have hvs : ∀ v ∈ layerVerts G S q (d + 1), v ∈ S ∧ v ≠ q ∧ distIn G S q v = d + 1 := by
      intro v hv
      obtain ⟨hvS, hvd⟩ := mem_layerVerts_iff.mp hv
      refine ⟨hvS, ?_, hvd⟩
      rintro rfl; rw [distIn_self] at hvd; omega
    obtain ⟨he₁, hq₁, hgt₁, hvs₁, -, hPq₁, hPu₁, hinv₁⟩ :=
      elimRowLayer_spec hconn hq ht e (d + 1) (layerVerts G S q (d + 1)) P m
        (nodup_layerVerts G S q (d + 1)) hvs hmq hgt hPq hPu hinv
    set res₁ := elimRowLayer G S hconn hq t ht (layerVerts G S q (d + 1)) m
    have hgt' : ∀ u ∈ S, d < distIn G S q u → res₁.2 u = 0 := by
      intro u hu hd
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hd) with hlt | heq
      · exact hgt₁ u hu hlt
      · exact hvs₁ u (mem_layerVerts_iff.mpr ⟨hu, heq.symm⟩)
    obtain ⟨he₂, hPq₂, hPu₂, hrow₂⟩ :=
      ih (res₁.1.parityMatrix * P) res₁.2 hq₁ hgt' hPq₁ hPu₁ hinv₁
    refine ⟨EdgesInSlice.append he₁ he₂, ?_, fun u hu hne => ?_, fun k => ?_⟩
    · simpa [mul_assoc] using hPq₂
    · simpa [mul_assoc] using hPu₂ u hu hne
    · simpa [mul_assoc] using hrow₂ k

/-! ### Unified single-qubit RowCol elimination step (`rowColElim`) -/

/-- A linear combination of rows in `t '' S` yielding the unit row vector `e_e^T` is preserved
under left-multiplication by any invertible matrix supported on `t '' S`. -/
private theorem exists_row_comb_after_supported {L T : ℕ} {S : Finset (Fin L)}
    {t : Fin L → Fin T} (ht : Function.Injective t) {e : Fin T}
    {P C : Matrix (Fin T) (Fin T) (ZMod 2)}
    (hC : SupportedOn (S.image t) C) (hCu : IsUnit C)
    (hspan : ∃ c : Fin L → ZMod 2, ∀ k : Fin T,
      ∑ u ∈ S, c u * P (t u) k = if e = k then 1 else 0) :
    ∃ c' : Fin L → ZMod 2, ∀ k : Fin T,
      ∑ u ∈ S, c' u * (C * P) (t u) k = if e = k then 1 else 0 := by
  obtain ⟨c, hc⟩ := hspan
  obtain ⟨U, rfl⟩ := hCu
  have hCinv_supp : SupportedOn (S.image t) U.inv := SupportedOn.inv hC U.val_inv U.inv_val
  refine ⟨fun w => ∑ u ∈ S, c u * U.inv (t u) (t w), fun k => ?_⟩
  have hmul : ∀ u ∈ S, ∑ w ∈ S, U.inv (t u) (t w) * (U.val * P) (t w) k = P (t u) k := by
    intro u hu
    have h1 : (U.inv * (U.val * P)) (t u) k = P (t u) k := by
      rw [← mul_assoc, U.inv_val, one_mul]
    rw [← h1, Matrix.mul_apply]
    have hzero : ∀ r, r ∉ S.image t → U.inv (t u) r * (U.val * P) r k = 0 := by
      intro r hr
      have hne : t u ≠ r := fun h => hr (h ▸ Finset.mem_image_of_mem t hu)
      rw [hCinv_supp (t u) r (Or.inr hr), ite_eq_right hne, zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ (S.image t)) (fun r _ hr => hzero r hr)]
    rw [Finset.sum_image (fun a _ b _ h => ht h)]
  calc ∑ w ∈ S, (∑ u ∈ S, c u * U.inv (t u) (t w)) * (U.val * P) (t w) k
      = ∑ w ∈ S, ∑ u ∈ S, c u * (U.inv (t u) (t w) * (U.val * P) (t w) k) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => mul_assoc _ _ _
    _ = ∑ u ∈ S, c u * ∑ w ∈ S, U.inv (t u) (t w) * (U.val * P) (t w) k := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ u ∈ S, c u * P (t u) k := by
        refine Finset.sum_congr rfl fun u hu => by rw [hmul u hu]
    _ = if e = k then 1 else 0 := hc k

/-- **Unified single-qubit RowCol elimination iteration** (Algorithm 1 Step 4 & Algorithm 4 Step 5):
given a connected induced subgraph `G[S]`, an injective map `t : Fin L → Fin T`, a target logical
qubit `q ∈ S` with column `e`, and a matrix `P` whose column `e` has a `1` in `t '' S` and whose
rows in `t '' S` span `e_e^T`, returns a sequence of `G[S]`-edge row operations reducing both
column `e` (within `t '' S`) and row `t q` to unit vectors. -/
noncomputable def rowColElim {L T : ℕ} (G : SimpleGraph (Fin L)) (S : Finset (Fin L))
    (hconn : (G.induce (S : Set (Fin L))).Connected) {q : Fin L} (hq : q ∈ S)
    (t : Fin L → Fin T) (ht : Function.Injective t) (e : Fin T)
    (P : Matrix (Fin T) (Fin T) (ZMod 2))
    (hcol : ∃ u ∈ S, P (t u) e = 1)
    (hspan : ∃ c : Fin L → ZMod 2, ∀ k : Fin T,
      ∑ u ∈ S, c u * P (t u) k = if e = k then 1 else 0) : CnotCircuit T :=
  let opsCol := elimCol G S hconn hq t ht e P hcol
  let hspan' := exists_row_comb_after_supported ht
    (elimCol_spec hconn hq ht e P hcol).1.supportedOn opsCol.isUnit_parityMatrix hspan
  let c' := hspan'.choose
  let m := Function.update c' q 0
  let opsRow := (elimRowDownFrom G S hconn hq t ht S.card m).1
  opsCol ++ opsRow

/-- Specification of `rowColElim`: every emitted gate lies along an edge of `G[S]` under `t`,
and multiplying `P` on the left reduces row `t q` to `e_e^T` and column `e` (within `t '' S`) to
`e_{t q}` (leaving rows outside `t '' S` completely untouched). -/
theorem rowColElim_spec {L T : ℕ} {G : SimpleGraph (Fin L)} {S : Finset (Fin L)}
    (hconn : (G.induce (S : Set (Fin L))).Connected) {q : Fin L} (hq : q ∈ S)
    {t : Fin L → Fin T} (ht : Function.Injective t) (e : Fin T)
    (P : Matrix (Fin T) (Fin T) (ZMod 2))
    (hcol : ∃ u ∈ S, P (t u) e = 1)
    (hspan : ∃ c : Fin L → ZMod 2, ∀ k : Fin T,
      ∑ u ∈ S, c u * P (t u) k = if e = k then 1 else 0) :
    let ops := rowColElim G S hconn hq t ht e P hcol hspan
    let P' := ops.parityMatrix * P
    EdgesInSlice G S t ops ∧
      (∀ k : Fin T, P' (t q) k = if e = k then 1 else 0) ∧
      (∀ u ∈ S, u ≠ q → P' (t u) e = 0) ∧
      (∀ r : Fin T, r ∉ S.image t → ∀ k : Fin T, P' r k = P r k) := by
  dsimp only [rowColElim]
  set opsCol := elimCol G S hconn hq t ht e P hcol
  obtain ⟨heCol, hPq₁, hPu₁⟩ := elimCol_spec hconn hq ht e P hcol
  set P₁ := opsCol.parityMatrix * P
  have hspan' := exists_row_comb_after_supported ht heCol.supportedOn
    opsCol.isUnit_parityMatrix hspan
  set c' := hspan'.choose
  have hc' : ∀ k : Fin T, ∑ u ∈ S, c' u * P₁ (t u) k = if e = k then 1 else 0 :=
    hspan'.choose_spec
  have hcq : c' q = 1 := by
    have hke := hc' e
    rw [ite_eq_left rfl, ← Finset.add_sum_erase _ _ hq] at hke
    have hrest : ∑ u ∈ S.erase q, c' u * P₁ (t u) e = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      obtain ⟨hne, huS⟩ := Finset.mem_erase.mp hu
      rw [hPu₁ u huS hne, mul_zero]
    rw [hrest, add_zero, hPq₁, mul_one] at hke
    exact hke
  set m := Function.update c' q 0
  have hmq : m q = 0 := by simp [m]
  have hmgt : ∀ u ∈ S, S.card < distIn G S q u → m u = 0 := by
    intro u hu hlt; have := distIn_lt_card hconn hq hu; omega
  have hinv₁ : ∀ k : Fin T,
      P₁ (t q) k + ∑ u ∈ S.erase q, m u * P₁ (t u) k = if e = k then 1 else 0 := by
    intro k
    rw [← hc' k, ← Finset.add_sum_erase _ _ hq, hcq, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun u hu => ?_
    have hne : u ≠ q := (Finset.mem_erase.mp hu).1
    simp [m, hne]
  obtain ⟨heRow, -, hPu₂, hrow₂⟩ :=
    elimRowDownFrom_spec hconn hq ht e S.card P₁ m hmq hmgt hPq₁ hPu₁ hinv₁
  have hall : EdgesInSlice G S t (opsCol ++ (elimRowDownFrom G S hconn hq t ht S.card m).1) :=
    EdgesInSlice.append heCol heRow
  refine ⟨hall, fun k => ?_, fun u hu hne => ?_, fun r hr k => ?_⟩
  · simpa [P₁, mul_assoc] using hrow₂ k
  · simpa [P₁, mul_assoc] using hPu₂ u hu hne
  · exact SupportedOn.mul_apply_of_notMem hall.supportedOn hr k

/-! ### Algorithm 1: RowCol (`alg:rowcol`) -/

private theorem exists_col_one_of_isUnit_supportedOn {n : ℕ} {S : Finset (Fin n)} {q : Fin n}
    (hq : q ∈ S) {P : Matrix (Fin n) (Fin n) (ZMod 2)} (hPu : IsUnit P)
    (hPsupp : SupportedOn S P) : ∃ u ∈ S, P u q = 1 := by
  by_contra hnone
  push Not at hnone
  have hcol0 : ∀ i : Fin n, P i q = 0 := by
    intro i
    by_cases hi : i ∈ S
    · by_contra hne
      exact hnone i hi (zmod2_eq_one_of_ne_zero hne)
    · rw [hPsupp i q (Or.inl hi), ite_eq_right (fun (h : i = q) => hi (h ▸ hq))]
  obtain ⟨U, rfl⟩ := hPu
  have h1 := congrFun (congrFun U.inv_val q) q
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  have h0 : ∑ k, U.inv q k * U.val k q = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [hcol0 k, mul_zero]
  rw [h0] at h1
  exact absurd h1 (by decide)

private theorem exists_row_span_of_isUnit_supportedOn {n : ℕ} {S : Finset (Fin n)} {q : Fin n}
    (hq : q ∈ S) {P : Matrix (Fin n) (Fin n) (ZMod 2)} (hPu : IsUnit P)
    (hPsupp : SupportedOn S P) :
    ∃ c : Fin n → ZMod 2, ∀ j : Fin n, ∑ u ∈ S, c u * P u j = if q = j then 1 else 0 := by
  obtain ⟨U, rfl⟩ := hPu
  have hPinv : SupportedOn S U.inv := SupportedOn.inv hPsupp U.val_inv U.inv_val
  refine ⟨fun u => U.inv q u, fun j => ?_⟩
  have h1 := congrFun (congrFun U.inv_val q) j
  rw [Matrix.mul_apply, Matrix.one_apply] at h1
  rw [← h1]
  refine Finset.sum_subset (Finset.subset_univ S) fun u _ hu => ?_
  dsimp only
  have hqu : q ≠ u := fun h => hu (h ▸ hq)
  rw [hPinv q u (Or.inr hu), ite_eq_right hqu, zero_mul]

/-- Recursive RowCol reduction of an invertible matrix `P` supported on `S` along a connected
induced subgraph `G[S]`. Returns the sequence of row operations reducing `P` to `1`. -/
private noncomputable def rowColReduce {n : ℕ} (G : SimpleGraph (Fin n)) :
    (k : ℕ) → (S : Finset (Fin n)) → S.card = k →
      (G.induce (S : Set (Fin n))).Connected →
      (P : Matrix (Fin n) (Fin n) (ZMod 2)) →
      IsUnit P → SupportedOn S P → CnotCircuit n
  | 0, _, _, _, _, _, _ => []
  | 1, _, _, _, _, _, _ => []
  | k + 2, S, hcard, hconn, P, hPu, hPsupp =>
    let hex := exists_nonCutting_vertex G S hconn (by omega)
    let q := hex.choose
    have hq : q ∈ S := hex.choose_spec.choose
    have hconn' : (G.induce ((S.erase q : Finset (Fin n)) : Set (Fin n))).Connected :=
      hex.choose_spec.choose_spec.2
    have hcol : ∃ u ∈ S, P u q = 1 := exists_col_one_of_isUnit_supportedOn hq hPu hPsupp
    have hspan : ∃ c : Fin n → ZMod 2, ∀ j : Fin n,
        ∑ u ∈ S, c u * P u j = if q = j then 1 else 0 :=
      exists_row_span_of_isUnit_supportedOn hq hPu hPsupp
    let opsStep := rowColElim G S hconn hq id Function.injective_id q P hcol hspan
    let P' := opsStep.parityMatrix * P
    have hspec := rowColElim_spec hconn hq Function.injective_id q P hcol hspan
    have hP'u : IsUnit P' := opsStep.isUnit_parityMatrix.mul hPu
    have hP'supp : SupportedOn (S.erase q) P' := by
      have hSimg : S.image id = S := by simp
      have hsuppS : SupportedOn S P' := SupportedOn.mul (hSimg ▸ hspec.1.supportedOn) hPsupp
      refine SupportedOn.erase_of_unitRowCol hsuppS hspec.2.1 fun i => ?_
      by_cases hi : i ∈ S
      · by_cases hiq : i = q
        · subst hiq; simpa using hspec.2.1 q
        · rw [ite_eq_right hiq]
          exact hspec.2.2.1 i hi hiq
      · rw [hsuppS i q (Or.inl hi)]
    have hcard' : (S.erase q).card = k + 1 := by
      rw [Finset.card_erase_of_mem hq, hcard]; omega
    opsStep ++ rowColReduce G (k + 1) (S.erase q) hcard' hconn' P' hP'u hP'supp

private theorem rowColReduce_spec {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ (k : ℕ) (S : Finset (Fin n)) (hcard : S.card = k)
      (hconn : (G.induce (S : Set (Fin n))).Connected)
      (P : Matrix (Fin n) (Fin n) (ZMod 2)) (hPu : IsUnit P) (hPsupp : SupportedOn S P),
      let ops := rowColReduce G k S hcard hconn P hPu hPsupp
      ops.RespectsTopology G ∧ ops.parityMatrix * P = 1 := by
  intro k
  induction k with
  | zero =>
    intro S hcard _ P hPu hPsupp
    dsimp only [rowColReduce]
    exact ⟨CnotCircuit.RespectsTopology.nil, by
      rw [CnotCircuit.parityMatrix_nil, one_mul]
      exact SupportedOn.mul_eq_one_of_card_le_one hPsupp hPu (by omega)⟩
  | succ k ih =>
    cases k with
    | zero =>
      intro S hcard _ P hPu hPsupp
      dsimp only [rowColReduce]
      exact ⟨CnotCircuit.RespectsTopology.nil, by
        rw [CnotCircuit.parityMatrix_nil, one_mul]
        exact SupportedOn.mul_eq_one_of_card_le_one hPsupp hPu (by omega)⟩
    | succ k =>
      intro S hcard hconn P hPu hPsupp
      dsimp only [rowColReduce]
      set hex := exists_nonCutting_vertex G S hconn (by omega)
      set q := hex.choose
      have hq : q ∈ S := hex.choose_spec.choose
      have hcol := exists_col_one_of_isUnit_supportedOn hq hPu hPsupp
      have hspan := exists_row_span_of_isUnit_supportedOn hq hPu hPsupp
      set opsStep := rowColElim G S hconn hq id Function.injective_id q P hcol hspan
      have hspec := rowColElim_spec hconn hq Function.injective_id q P hcol hspan
      obtain ⟨htop₂, hmul₂⟩ := ih (S.erase q) _ hex.choose_spec.choose_spec.2
        (opsStep.parityMatrix * P) (opsStep.isUnit_parityMatrix.mul hPu) _
      refine ⟨CnotCircuit.RespectsTopology.append hspec.1.respectsTopology_id htop₂, ?_⟩
      rw [CnotCircuit.parityMatrix_append, mul_assoc]
      exact hmul₂

/-- **Algorithm 1 (`alg:rowcol`, RowCol)** for an arbitrary invertible parity matrix `P ∈ GL_n(𝔽₂)`
on a connected topology `G`: returns a CNOT circuit respecting `G` whose parity matrix is `P`. -/
noncomputable def rowColMatrix {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (P : Matrix (Fin n) (Fin n) (ZMod 2)) (hPu : IsUnit P) : CnotCircuit n :=
  have hconn : (G.induce ((Finset.univ : Finset (Fin n)) : Set (Fin n))).Connected := by
    let e : G ≃g G.induce ((Finset.univ : Finset (Fin n)) : Set (Fin n)) :=
      { toFun := fun v => ⟨v, Finset.mem_coe.mpr (Finset.mem_univ v)⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun x => by cases x; rfl
        map_rel_iff' := by intro _ _; rfl }
    exact hG.map e.toHom e.surjective
  have hsupp : SupportedOn (Finset.univ : Finset (Fin n)) P := fun _ _ h => by simp at h
  (rowColReduce G n Finset.univ (by simp) hconn P hPu hsupp).reverse

/-- **Algorithm 1 (`alg:rowcol`, RowCol)**: given a CNOT circuit `C` and a connected qubit
topology `G`, synthesizes a CNOT circuit `C'` respecting `G` with the same parity matrix and
quantum unitary as `C`. -/
noncomputable def rowCol {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (C : CnotCircuit n) : CnotCircuit n :=
  rowColMatrix G hG C.parityMatrix C.isUnit_parityMatrix

/-- `rowColMatrix` returns a CNOT circuit respecting the topology `G`. -/
theorem rowColMatrix_respectsTopology {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (P : Matrix (Fin n) (Fin n) (ZMod 2)) (hPu : IsUnit P) :
    (rowColMatrix G hG P hPu).RespectsTopology G := by
  unfold rowColMatrix
  exact (rowColReduce_spec G n Finset.univ _ _ P hPu _).1.reverse

/-- `rowColMatrix` synthesizes the exact target parity matrix `P`. -/
theorem rowColMatrix_parityMatrix {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (P : Matrix (Fin n) (Fin n) (ZMod 2)) (hPu : IsUnit P) :
    (rowColMatrix G hG P hPu).parityMatrix = P := by
  unfold rowColMatrix
  exact CnotCircuit.parityMatrix_reverse_of_mul_eq_one _
    (rowColReduce_spec G n Finset.univ _ _ P hPu _).2

/-- **Topology soundness of Algorithm 1 (`alg:rowcol`)**: every CNOT gate emitted by `rowCol`
acts along an edge of `G`. -/
theorem rowCol_respectsTopology {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (C : CnotCircuit n) : (rowCol G hG C).RespectsTopology G :=
  rowColMatrix_respectsTopology G hG C.parityMatrix C.isUnit_parityMatrix

/-- **Parity-matrix soundness of Algorithm 1 (`alg:rowcol`)**: `rowCol G hG C` has the same
parity matrix as `C`. -/
theorem rowCol_parityMatrix {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (C : CnotCircuit n) : (rowCol G hG C).parityMatrix = C.parityMatrix :=
  rowColMatrix_parityMatrix G hG C.parityMatrix C.isUnit_parityMatrix

/-- **Quantum unitary soundness of Algorithm 1 (`alg:rowcol`)**: `rowCol G hG C` realizes the
exact same unitary operator on `Cslib.Quantum.Qubits n` as `C`. -/
theorem rowCol_matrix {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (C : CnotCircuit n) :
    (rowCol G hG C).toQuantumCircuit.matrix = C.toQuantumCircuit.matrix :=
  (CnotCircuit.matrix_eq_iff_parityMatrix_eq _ _).mpr (rowCol_parityMatrix G hG C)

end Papers.arxiv_2308_16496
