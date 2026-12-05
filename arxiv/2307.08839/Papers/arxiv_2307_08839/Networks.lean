module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Cotardo, Gretchen L. Matthews,
   Alberto Ravagnani, Julia Shapiro, "Multishot Adversarial Network Decoding", arXiv:2307.08839
   (v1), https://arxiv.org/abs/2307.08839. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.Directed
public import PaperLib.InformationTheory.ChannelCapacity.Adversarial
public import PaperLib.InformationTheory.Coding.AdversarialNetwork
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Data.Fintype.Pi

/-!
# Simple Two-Level Networks, Adversaries, and Paper Network Families

This module defines the simple two-level networks (`([x_1, ..., x_j], [y_1, ..., y_j])`) from
Section 2 of *Multishot Adversarial Network Decoding* (`arXiv:2307.08839v1`), along with:

* `twoLevelGraph`, `twoLevelNetwork`, `twoLevelGraph_isAcyclic`: finite acyclic directed multigraphs
  with source `.source`, intermediate vertices `.mid k`, and single terminal `.terminal`.
* `firstLevelAdv`: restricted adversary corrupting up to `t` first-level edges `.first k m`.
* `mkTwoLevelCode`, `extractTwoLevelMap`, `mem_twoLevelTransferChannel_iff`: correspondence
  between network codes on `twoLevelNetwork x y` and families of intermediate node maps, and exact
  characterization of the transfer channel `out(S) → in(T)`.
* `diamondNet`, `diamondAdv`, `mirroredNet`, `mirroredAdv`, `familyC`, `familyCAdv`, `familyD`,
  `familyDAdv`: the Diamond Network `D = ([1, 2], [1, 1])`, Mirrored Diamond Network
  `S = ([2, 2], [1, 1])`, and families `C_t = ([t, t + 1], [t, t])`, `D_t = ([2t, 2t], [1, 1])`.
-/

public section

open InformationTheory

namespace Papers.arxiv_2307_08839

section TwoLevelNetworks

/-- Vertex set of a simple two-level network with `j` intermediate nodes `V_0, ..., V_{j-1}`. -/
inductive TwoLevelVertex (j : ℕ) : Type
  | source : TwoLevelVertex j
  | mid : Fin j → TwoLevelVertex j
  | terminal : TwoLevelVertex j
  deriving DecidableEq

/-- `Fintype` instance on `TwoLevelVertex j` via `Unit ⊕ Fin j ⊕ Unit`. -/
instance instFintypeTwoLevelVertex (j : ℕ) : Fintype (TwoLevelVertex j) :=
  Fintype.ofEquiv (Unit ⊕ Fin j ⊕ Unit)
    { toFun := fun
        | .inl () => .source
        | .inr (.inl k) => .mid k
        | .inr (.inr ()) => .terminal
      invFun := fun
        | .source => .inl ()
        | .mid k => .inr (.inl k)
        | .terminal => .inr (.inr ())
      left_inv := fun x ↦ by rcases x with _ | k | _ <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

/-- Edge set of a simple two-level network `([x_0, ..., x_{j-1}], [y_0, ..., y_{j-1}])`. -/
inductive TwoLevelEdge {j : ℕ} (x y : Fin j → ℕ) : Type
  | first : (k : Fin j) → Fin (x k) → TwoLevelEdge x y
  | second : (k : Fin j) → Fin (y k) → TwoLevelEdge x y
  deriving DecidableEq

/-- `Fintype` instance on `TwoLevelEdge x y` via
`((k : Fin j) × Fin (x k)) ⊕ ((k : Fin j) × Fin (y k))`. -/
instance instFintypeTwoLevelEdge {j : ℕ} (x y : Fin j → ℕ) : Fintype (TwoLevelEdge x y) :=
  Fintype.ofEquiv (((k : Fin j) × Fin (x k)) ⊕ ((k : Fin j) × Fin (y k)))
    { toFun := fun
        | .inl ⟨k, m⟩ => .first k m
        | .inr ⟨k, m⟩ => .second k m
      invFun := fun
        | .first k m => .inl ⟨k, m⟩
        | .second k m => .inr ⟨k, m⟩
      left_inv := fun e ↦ by rcases e with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
      right_inv := fun e ↦ by cases e <;> rfl }

/-- Predicate selecting first-level edges `.first k m` of a two-level network. -/
abbrev isFirstLevelEdge {j : ℕ} {x y : Fin j → ℕ} : TwoLevelEdge x y → Bool
  | .first _ _ => true
  | .second _ _ => false

theorem isFirstLevelEdge_first {j : ℕ} {x y : Fin j → ℕ} (k : Fin j) (m : Fin (x k)) :
    isFirstLevelEdge (y := y) (.first k m) = true := by
  rfl

theorem isFirstLevelEdge_second {j : ℕ} {x y : Fin j → ℕ} (k : Fin j) (m : Fin (y k)) :
    isFirstLevelEdge (x := x) (.second k m) = false := by
  rfl

/-- Underlying directed multigraph of a simple two-level network
`([x_1, ..., x_j], [y_1, ..., y_j])`. -/
abbrev twoLevelGraph {j : ℕ} (x y : Fin j → ℕ) :
    DirectedMultigraph (TwoLevelVertex j) (TwoLevelEdge x y) where
  src
    | .first _ _ => .source
    | .second k _ => .mid k
  tgt
    | .first k _ => .mid k
    | .second _ _ => .terminal

private def twoLevelHeight {j : ℕ} : TwoLevelVertex j → ℕ
  | .source => 0
  | .mid _ => 1
  | .terminal => 2

private lemma twoLevelEdge_height_lt {j : ℕ} {x y : Fin j → ℕ} (e : TwoLevelEdge x y) :
    twoLevelHeight ((twoLevelGraph x y).src e) < twoLevelHeight ((twoLevelGraph x y).tgt e) := by
  cases e <;> simp [twoLevelHeight]

private lemma twoLevel_transGen_height_lt {j : ℕ} {x y : Fin j → ℕ}
    {u v : TwoLevelVertex j}
    (h : Relation.TransGen (fun a b ↦ ∃ e : TwoLevelEdge x y,
      (twoLevelGraph x y).src e = a ∧ (twoLevelGraph x y).tgt e = b) u v) :
    twoLevelHeight u < twoLevelHeight v := by
  induction h with
  | single he =>
    rcases he with ⟨e, rfl, rfl⟩
    exact twoLevelEdge_height_lt e
  | tail _ he ih =>
    rcases he with ⟨e, rfl, rfl⟩
    exact ih.trans (twoLevelEdge_height_lt e)

/-- Every simple two-level network graph is acyclic. -/
theorem twoLevelGraph_isAcyclic {j : ℕ} (x y : Fin j → ℕ) :
    (twoLevelGraph x y).IsAcyclic := by
  rw [DirectedMultigraph.isAcyclic_iff]
  exact fun _ h ↦ lt_irrefl _ (twoLevel_transGen_height_lt h)

/-- The simple two-level network `([x_1, ..., x_j], [y_1, ..., y_j])` with source `.source` and
single terminal `{.terminal}`. -/
abbrev twoLevelNetwork {j : ℕ} (x y : Fin j → ℕ) :
    AdversarialNetwork (TwoLevelVertex j) (TwoLevelEdge x y) where
  graph := twoLevelGraph x y
  source := .source
  terminals := {.terminal}

/-- Restricted adversary on `twoLevelNetwork x y` able to corrupt up to `t` first-level
edges. -/
abbrev firstLevelAdv {j : ℕ} (x y : Fin j → ℕ) (t : ℕ) :
    RestrictedAdversary (TwoLevelEdge x y) where
  vulnerable := Finset.univ.filter fun e ↦ isFirstLevelEdge e = true
  budget := t

theorem mem_firstLevelAdv_vulnerable {j : ℕ} (x y : Fin j → ℕ) (t : ℕ)
    (e : TwoLevelEdge x y) :
    e ∈ (firstLevelAdv x y t).vulnerable ↔ ∃ k m, e = .first k m := by
  cases e <;> simp [isFirstLevelEdge]

/-- Vector of symbols entering the first-level edges of `twoLevelNetwork x y`. -/
abbrev TwoLevelIn {j : ℕ} (x : Fin j → ℕ) (A : Type*) : Type _ :=
  ∀ k : Fin j, Fin (x k) → A

/-- Vector of symbols exiting the second-level edges of `twoLevelNetwork x y`. -/
abbrev TwoLevelOut {j : ℕ} (y : Fin j → ℕ) (A : Type*) : Type _ :=
  ∀ k : Fin j, Fin (y k) → A

/-- Equivalence between source-outgoing edge functions and `TwoLevelIn x A`. -/
def twoLevelInEquiv {j : ℕ} (x y : Fin j → ℕ) (A : Type*) :
    ((twoLevelNetwork x y).graph.outEdges (twoLevelNetwork x y).source → A) ≃ TwoLevelIn x A where
  toFun u k m := u ⟨.first k m,
    ((twoLevelGraph x y).mem_outEdges .source (.first k m)).mpr rfl⟩
  invFun v e := match e.1, e.2 with
    | .first k m, _ => v k m
    | .second _ _, he => by
      exfalso
      have : (twoLevelGraph x y).src (.second _ _) = .source :=
        ((twoLevelGraph x y).mem_outEdges .source _).mp he
      simp at this
  left_inv u := by
    ext ⟨e, he⟩
    cases e with
    | first k m => rfl
    | second k m =>
      have : (twoLevelGraph x y).src (.second k m) = .source :=
        ((twoLevelGraph x y).mem_outEdges .source _).mp he
      simp at this
  right_inv v := by
    ext k m
    rfl

@[simp]
theorem twoLevelInEquiv_apply {j : ℕ} (x y : Fin j → ℕ) (A : Type*)
    (u : (twoLevelNetwork x y).graph.outEdges (twoLevelNetwork x y).source → A)
    (k : Fin j) (m : Fin (x k)) :
    twoLevelInEquiv x y A u k m =
      u ⟨.first k m, ((twoLevelGraph x y).mem_outEdges .source (.first k m)).mpr rfl⟩ := by
  rfl

@[simp]
theorem twoLevelInEquiv_symm_apply {j : ℕ} (x y : Fin j → ℕ) (A : Type*)
    (v : TwoLevelIn x A) (k : Fin j) (m : Fin (x k))
    {h : TwoLevelEdge.first k m ∈
      (twoLevelNetwork x y).graph.outEdges (twoLevelNetwork x y).source} :
    (twoLevelInEquiv x y A).symm v ⟨.first k m, h⟩ = v k m := by
  rfl

/-- Equivalence between terminal-incoming edge functions and `TwoLevelOut y A`. -/
def twoLevelOutEquiv {j : ℕ} (x y : Fin j → ℕ) (A : Type*) :
    ((twoLevelNetwork x y).graph.inEdges .terminal → A) ≃ TwoLevelOut y A where
  toFun u k m := u ⟨.second k m,
    ((twoLevelGraph x y).mem_inEdges .terminal (.second k m)).mpr rfl⟩
  invFun v e := match e.1, e.2 with
    | .second k m, _ => v k m
    | .first _ _, he => by
      exfalso
      have : (twoLevelGraph x y).tgt (.first _ _) = .terminal :=
        ((twoLevelGraph x y).mem_inEdges .terminal _).mp he
      simp at this
  left_inv u := by
    ext ⟨e, he⟩
    cases e with
    | first k m =>
      have : (twoLevelGraph x y).tgt (.first k m) = .terminal :=
        ((twoLevelGraph x y).mem_inEdges .terminal _).mp he
      simp at this
    | second k m => rfl
  right_inv v := by
    ext k m
    rfl

@[simp]
theorem twoLevelOutEquiv_apply {j : ℕ} (x y : Fin j → ℕ) (A : Type*)
    (u : (twoLevelNetwork x y).graph.inEdges .terminal → A)
    (k : Fin j) (m : Fin (y k)) :
    twoLevelOutEquiv x y A u k m =
      u ⟨.second k m, ((twoLevelGraph x y).mem_inEdges .terminal (.second k m)).mpr rfl⟩ := by
  rfl

@[simp]
theorem twoLevelOutEquiv_symm_apply {j : ℕ} (x y : Fin j → ℕ) (A : Type*)
    (v : TwoLevelOut y A) (k : Fin j) (m : Fin (y k))
    {h : TwoLevelEdge.second k m ∈ (twoLevelNetwork x y).graph.inEdges .terminal} :
    (twoLevelOutEquiv x y A).symm v ⟨.second k m, h⟩ = v k m := by
  rfl

/-- Equivalence identifying incoming edges at intermediate node `.mid k` with `Fin (x k)`. -/
def twoLevelMidInEquiv {j : ℕ} (x y : Fin j → ℕ) (k : Fin j) :
    (twoLevelGraph x y).inEdges (.mid k) ≃ Fin (x k) where
  toFun e := match e.1, e.2 with
    | .first k' m, he => ⟨m.1, by
        have h : TwoLevelVertex.mid k' = TwoLevelVertex.mid k :=
          ((twoLevelGraph x y).mem_inEdges (.mid k) (.first k' m)).mp he
        cases h
        exact m.2⟩
    | .second k' m, he => by
        exfalso
        have h : TwoLevelVertex.terminal = TwoLevelVertex.mid k :=
          ((twoLevelGraph x y).mem_inEdges (.mid k) (.second k' m)).mp he
        cases h
  invFun m := ⟨.first k m, ((twoLevelGraph x y).mem_inEdges (.mid k) (.first k m)).mpr rfl⟩
  left_inv e := by
    rcases e with ⟨e, he⟩
    cases e with
    | first k' m =>
      have h : TwoLevelVertex.mid k' = TwoLevelVertex.mid k :=
        ((twoLevelGraph x y).mem_inEdges (.mid k) (.first k' m)).mp he
      cases h
      rfl
    | second k' m =>
      have h : TwoLevelVertex.terminal = TwoLevelVertex.mid k :=
        ((twoLevelGraph x y).mem_inEdges (.mid k) (.second k' m)).mp he
      cases h
  right_inv m := by
    ext
    rfl

@[simp]
theorem twoLevelMidInEquiv_apply {j : ℕ} (x y : Fin j → ℕ) (k : Fin j) (m : Fin (x k))
    {h : TwoLevelEdge.first k m ∈ (twoLevelGraph x y).inEdges (.mid k)} :
    twoLevelMidInEquiv x y k ⟨.first k m, h⟩ = m := by
  ext
  rfl

@[simp]
theorem twoLevelMidInEquiv_symm_apply {j : ℕ} (x y : Fin j → ℕ) (k : Fin j) (m : Fin (x k)) :
    ((twoLevelMidInEquiv x y k).symm m : TwoLevelEdge x y) = .first k m := by
  rfl

/-- Equivalence identifying outgoing edges at intermediate node `.mid k` with `Fin (y k)`. -/
def twoLevelMidOutEquiv {j : ℕ} (x y : Fin j → ℕ) (k : Fin j) :
    (twoLevelGraph x y).outEdges (.mid k) ≃ Fin (y k) where
  toFun e := match e.1, e.2 with
    | .second k' m, he => ⟨m.1, by
        have h : TwoLevelVertex.mid k' = TwoLevelVertex.mid k :=
          ((twoLevelGraph x y).mem_outEdges (.mid k) (.second k' m)).mp he
        cases h
        exact m.2⟩
    | .first k' m, he => by
        exfalso
        have h : TwoLevelVertex.source = TwoLevelVertex.mid k :=
          ((twoLevelGraph x y).mem_outEdges (.mid k) (.first k' m)).mp he
        cases h
  invFun m := ⟨.second k m, ((twoLevelGraph x y).mem_outEdges (.mid k) (.second k m)).mpr rfl⟩
  left_inv e := by
    rcases e with ⟨e, he⟩
    cases e with
    | first k' m =>
      have h : TwoLevelVertex.source = TwoLevelVertex.mid k :=
        ((twoLevelGraph x y).mem_outEdges (.mid k) (.first k' m)).mp he
      cases h
    | second k' m =>
      have h : TwoLevelVertex.mid k' = TwoLevelVertex.mid k :=
        ((twoLevelGraph x y).mem_outEdges (.mid k) (.second k' m)).mp he
      cases h
      rfl
  right_inv m := by
    ext
    rfl

@[simp]
theorem twoLevelMidOutEquiv_apply {j : ℕ} (x y : Fin j → ℕ) (k : Fin j) (m : Fin (y k))
    {h : TwoLevelEdge.second k m ∈ (twoLevelGraph x y).outEdges (.mid k)} :
    twoLevelMidOutEquiv x y k ⟨.second k m, h⟩ = m := by
  ext
  rfl

@[simp]
theorem twoLevelMidOutEquiv_symm_apply {j : ℕ} (x y : Fin j → ℕ) (k : Fin j) (m : Fin (y k)) :
    ((twoLevelMidOutEquiv x y k).symm m : TwoLevelEdge x y) = .second k m := by
  rfl

/-- Construct a network code on `twoLevelNetwork x y` from node maps `f k`. -/
def mkTwoLevelCode {j : ℕ} (x y : Fin j → ℕ) {A : Type*}
    (f : ∀ k : Fin j, (Fin (x k) → A) → (Fin (y k) → A)) :
    (twoLevelNetwork x y).NetworkCode A :=
  fun v hvS hvT uIn eOut ↦
    match v, hvS, hvT with
    | .source, h, _ => False.elim (h rfl)
    | .terminal, _, h => False.elim (h (Finset.mem_singleton_self _))
    | .mid k, _, _ =>
      f k (fun m ↦ uIn ((twoLevelMidInEquiv x y k).symm m)) (twoLevelMidOutEquiv x y k eOut)

/-- Extract the local map at intermediate node `.mid k` from a network code on
`twoLevelNetwork x y`. -/
def extractTwoLevelMap {j : ℕ} (x y : Fin j → ℕ) {A : Type*}
    (F : (twoLevelNetwork x y).NetworkCode A) (k : Fin j)
    (u : Fin (x k) → A) (m : Fin (y k)) : A :=
  F (.mid k) (by simp) (by simp)
    (fun e' ↦ u (twoLevelMidInEquiv x y k e')) ((twoLevelMidOutEquiv x y k).symm m)

@[simp]
theorem extractTwoLevelMap_mkTwoLevelCode {j : ℕ} (x y : Fin j → ℕ) {A : Type*}
    (f : ∀ k : Fin j, (Fin (x k) → A) → (Fin (y k) → A)) (k : Fin j) :
    extractTwoLevelMap x y (mkTwoLevelCode x y f) k = f k := by
  ext u m
  simp [extractTwoLevelMap, mkTwoLevelCode]

/-- Characterization of the transfer channel `out(S) → in(T)` on `twoLevelNetwork x y` under
`firstLevelAdv x y t`: output vectors `yOut` correspond exactly to intermediate-node evaluations of
vectors `u' : TwoLevelIn x A` differing from the clean input in at most `t` edges. -/
theorem mem_twoLevelTransferChannel_iff {j : ℕ} (x y : Fin j → ℕ) (t : ℕ) (A : Type*)
    [Nonempty A] (F : (twoLevelNetwork x y).NetworkCode A)
    (uIn : (twoLevelNetwork x y).graph.outEdges (twoLevelNetwork x y).source → A)
    (yOut : (twoLevelNetwork x y).graph.inEdges .terminal → A) :
    yOut ∈ (twoLevelNetwork x y).transferChannel (firstLevelAdv x y t) A
        (twoLevelGraph_isAcyclic x y) F
        ((twoLevelNetwork x y).graph.outEdges (twoLevelNetwork x y).source)
        ((twoLevelNetwork x y).graph.inEdges .terminal) uIn ↔
      ∃ u' : TwoLevelIn x A,
        {p : (k : Fin j) × Fin (x k) |
          u' p.1 p.2 ≠ twoLevelInEquiv x y A uIn p.1 p.2}.ncard ≤ t ∧
        ∀ k : Fin j,
          twoLevelOutEquiv x y A yOut k = extractTwoLevelMap x y F k (u' k) := by
  classical
  let N := twoLevelNetwork x y
  let hacyc := twoLevelGraph_isAcyclic x y
  rw [AdversarialNetwork.mem_transferChannel_iff]
  constructor
  · rintro ⟨err, hadm, rfl⟩
    rw [RestrictedAdversary.isAdmissible_iff] at hadm
    let u' : TwoLevelIn x A := fun k m ↦
      N.evalEdgeOut A hacyc F (N.graph.outEdges N.source) uIn err (.first k m)
    refine ⟨u', ?_, ?_⟩
    · refine (Set.ncard_le_ncard_of_injOn
          (fun p : (k : Fin j) × Fin (x k) ↦ (TwoLevelEdge.first p.1 p.2 : TwoLevelEdge x y))
          ?_ ?_ (Set.toFinite _)).trans hadm.2
      · rintro ⟨k, m⟩ hp
        cases herr : err (.first k m) with
        | none =>
          exfalso
          apply hp
          dsimp [u']
          rw [N.evalEdgeOut_none A hacyc F _ uIn err herr]
          have hmem : TwoLevelEdge.first k m ∈ N.graph.outEdges N.source :=
            ((twoLevelGraph x y).mem_outEdges .source (.first k m)).mpr rfl
          rw [N.evalEdgeIn_mem A hacyc F _ uIn err hmem]
          rfl
        | some a => simp [herr]
      · rintro ⟨k₁, m₁⟩ _ ⟨k₂, m₂⟩ _ hp
        cases hp
        rfl
    · intro k
      ext m
      have herr2 : err (.second k m) = none := by
        by_contra hne
        have hmem := hadm.1 (.second k m) (Option.isSome_iff_ne_none.mpr hne)
        simp at hmem
      have hnotmem : TwoLevelEdge.second k m ∉ N.graph.outEdges N.source := by
        intro hmem
        have : (twoLevelGraph x y).src (.second k m) = .source :=
          ((twoLevelGraph x y).mem_outEdges .source _).mp hmem
        simp at this
      have hsrc : N.graph.src (.second k m) ≠ N.source := by simp [N]
      have hterm : N.graph.src (.second k m) ∉ N.terminals := by simp [N]
      simp only [twoLevelOutEquiv, Equiv.coe_fn_mk]
      rw [N.evalEdgeOut_none A hacyc F _ uIn err herr2,
        N.evalEdgeIn_intermediate A hacyc F _ uIn err hnotmem hsrc hterm]
      dsimp [extractTwoLevelMap]
      have hfun : (fun e' : N.graph.inEdges (.mid k) ↦
          N.evalEdgeOut A hacyc F (N.graph.outEdges N.source) uIn err e'.1) =
          (fun e' : N.graph.inEdges (.mid k) ↦ u' k (twoLevelMidInEquiv x y k e')) := by
        ext ⟨e', he'⟩
        cases e' with
        | first k' m' =>
          have hk' : TwoLevelVertex.mid k' = TwoLevelVertex.mid k :=
            ((twoLevelGraph x y).mem_inEdges (.mid k) (.first k' m')).mp he'
          cases hk'
          rfl
        | second k' m' =>
          have h := ((twoLevelGraph x y).mem_inEdges (.mid k) (.second k' m')).mp he'
          simp at h
      rw [hfun]
      rfl
  · rintro ⟨u', hcard, hout⟩
    let err : TwoLevelEdge x y → Option A := fun
      | .first k m =>
        if u' k m = twoLevelInEquiv x y A uIn k m then none else some (u' k m)
      | .second _ _ => none
    have hadm : (firstLevelAdv x y t).IsAdmissible err := by
      rw [RestrictedAdversary.isAdmissible_iff]
      refine ⟨?_, ?_⟩
      · intro e he
        cases e with
        | first k m => simp
        | second k m => simp [err] at he
      · have hsub : {e : TwoLevelEdge x y | (err e).isSome} ⊆
            (fun p : (k : Fin j) × Fin (x k) ↦ TwoLevelEdge.first p.1 p.2) ''
              {p : (k : Fin j) × Fin (x k) |
                u' p.1 p.2 ≠ twoLevelInEquiv x y A uIn p.1 p.2} := by
          intro e he
          cases e with
          | first k m =>
            refine ⟨⟨k, m⟩, ?_, rfl⟩
            intro heq
            simp [err, heq] at he
          | second _ _ => simp [err] at he
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          ((Set.ncard_image_le (Set.toFinite _)).trans hcard)
    refine ⟨err, hadm, ?_⟩
    ext ⟨e, he⟩
    cases e with
    | first k m =>
      have h := ((twoLevelGraph x y).mem_inEdges .terminal (.first k m)).mp he
      simp at h
    | second k m =>
      have herr2 : err (.second k m) = none := rfl
      have hnotmem : TwoLevelEdge.second k m ∉ N.graph.outEdges N.source := by
        intro hmem
        have : (twoLevelGraph x y).src (.second k m) = .source :=
          ((twoLevelGraph x y).mem_outEdges .source _).mp hmem
        simp at this
      have hsrc : N.graph.src (.second k m) ≠ N.source := by simp [N]
      have hterm : N.graph.src (.second k m) ∉ N.terminals := by simp [N]
      rw [N.evalEdgeOut_none A hacyc F _ uIn err (e := .second k m) herr2,
        N.evalEdgeIn_intermediate A hacyc F _ uIn err hnotmem hsrc hterm]
      have hout_km : yOut ⟨.second k m, he⟩ = extractTwoLevelMap x y F k (u' k) m :=
        congrFun (hout k) m
      rw [hout_km]
      dsimp [extractTwoLevelMap]
      have hfun : (fun e' : N.graph.inEdges (.mid k) ↦
          N.evalEdgeOut A hacyc F (N.graph.outEdges N.source) uIn err e'.1) =
          (fun e' : N.graph.inEdges (.mid k) ↦ u' k (twoLevelMidInEquiv x y k e')) := by
        ext ⟨e', he'⟩
        cases e' with
        | first k' m' =>
          have hk' : TwoLevelVertex.mid k' = TwoLevelVertex.mid k :=
            ((twoLevelGraph x y).mem_inEdges (.mid k) (.first k' m')).mp he'
          cases hk'
          have hmem' : TwoLevelEdge.first k m' ∈ N.graph.outEdges N.source :=
            ((twoLevelGraph x y).mem_outEdges .source (.first k m')).mpr rfl
          by_cases heq : u' k m' = twoLevelInEquiv x y A uIn k m'
          · have herr0 : err (.first k m') = none := by simp [err, heq]
            rw [N.evalEdgeOut_none A hacyc F _ uIn err (e := .first k m') herr0,
              N.evalEdgeIn_mem A hacyc F _ uIn err hmem']
            exact heq.symm
          · have herr1 : err (.first k m') = some (u' k m') := by simp [err, heq]
            rw [N.evalEdgeOut_some A hacyc F _ uIn err (e := .first k m') herr1]
            rfl
        | second k' m' =>
          have h := ((twoLevelGraph x y).mem_inEdges (.mid k) (.second k' m')).mp he'
          simp at h
      rw [hfun]
      rfl

/-- Characterization of `IsUnambiguousCode` on a simple two-level network (single terminal). -/
theorem isUnambiguousCode_twoLevel_iff {j : ℕ} (x y : Fin j → ℕ) (t : ℕ) (A : Type*)
    [Nonempty A] (F : (twoLevelNetwork x y).NetworkCode A)
    (C : Set ((twoLevelNetwork x y).graph.outEdges (twoLevelNetwork x y).source → A)) :
    (twoLevelNetwork x y).IsUnambiguousCode (firstLevelAdv x y t) A
        (twoLevelGraph_isAcyclic x y) F C ↔
      ((twoLevelNetwork x y).transferChannel (firstLevelAdv x y t) A
        (twoLevelGraph_isAcyclic x y) F
        ((twoLevelNetwork x y).graph.outEdges (twoLevelNetwork x y).source)
        ((twoLevelNetwork x y).graph.inEdges .terminal)).IsUnambiguous C := by
  simp

end TwoLevelNetworks

section NetworkFamilies

/-- Reducible two-branch edge-count vector `![a, b]` on `Fin 2 → ℕ`. -/
abbrev twoBranch (a b : ℕ) : Fin 2 → ℕ
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

theorem twoBranch_eq_vecCons (a b : ℕ) : twoBranch a b = ![a, b] := by
  ext k
  fin_cases k <;> rfl

/-- The **Diamond Network** `D = ([1, 2], [1, 1])`. -/
abbrev diamondNet :
    AdversarialNetwork (TwoLevelVertex 2) (TwoLevelEdge (twoBranch 1 2) (twoBranch 1 1)) :=
  twoLevelNetwork (twoBranch 1 2) (twoBranch 1 1)

/-- The adversary `A_D` for the Diamond Network corrupting up to `1` edge in `{e_1, e_2, e_3}`. -/
abbrev diamondAdv : RestrictedAdversary (TwoLevelEdge (twoBranch 1 2) (twoBranch 1 1)) :=
  firstLevelAdv (twoBranch 1 2) (twoBranch 1 1) 1

/-- The **Mirrored Diamond Network** `S = ([2, 2], [1, 1])`. -/
abbrev mirroredNet :
    AdversarialNetwork (TwoLevelVertex 2) (TwoLevelEdge (twoBranch 2 2) (twoBranch 1 1)) :=
  twoLevelNetwork (twoBranch 2 2) (twoBranch 1 1)

/-- The adversary `A_S` for the Mirrored Diamond Network corrupting up to `1` first-level edge. -/
abbrev mirroredAdv : RestrictedAdversary (TwoLevelEdge (twoBranch 2 2) (twoBranch 1 1)) :=
  firstLevelAdv (twoBranch 2 2) (twoBranch 1 1) 1

/-- Family `C_t = ([t, t + 1], [t, t])` generalizing the Diamond Network (`C_1 = D`). -/
abbrev familyC (t : ℕ) :
    AdversarialNetwork (TwoLevelVertex 2) (TwoLevelEdge (twoBranch t (t + 1)) (twoBranch t t)) :=
  twoLevelNetwork (twoBranch t (t + 1)) (twoBranch t t)

/-- Restricted adversary `A_{C_t}` corrupting up to `t` first-level edges of `C_t`. -/
abbrev familyCAdv (t : ℕ) :
    RestrictedAdversary (TwoLevelEdge (twoBranch t (t + 1)) (twoBranch t t)) :=
  firstLevelAdv (twoBranch t (t + 1)) (twoBranch t t) t

/-- Family `D_t = ([2t, 2t], [1, 1])` generalizing the Mirrored Diamond Network (`D_1 = S`). -/
abbrev familyD (t : ℕ) :
    AdversarialNetwork (TwoLevelVertex 2)
      (TwoLevelEdge (twoBranch (2 * t) (2 * t)) (twoBranch 1 1)) :=
  twoLevelNetwork (twoBranch (2 * t) (2 * t)) (twoBranch 1 1)

/-- Restricted adversary `A_{D_t}` corrupting up to `t` first-level edges of `D_t`. -/
abbrev familyDAdv (t : ℕ) :
    RestrictedAdversary (TwoLevelEdge (twoBranch (2 * t) (2 * t)) (twoBranch 1 1)) :=
  firstLevelAdv (twoBranch (2 * t) (2 * t)) (twoBranch 1 1) t

end NetworkFamilies

end Papers.arxiv_2307_08839
