module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rikio Ichishima, Francesc A.
   Muntaner-Batle, "Non-isomorphic graphs with common degree sequences", arXiv:2303.07630,
   https://arxiv.org/abs/2303.07630v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DegreeSequence
public import PaperLib.Combinatorics.SimpleGraph.UnlabeledAsymptotics
public import Papers.arxiv_2303_07630.BasicIso

/-!
# Degree Sequences, Unlabeled Realization Counts, and Inductive Graph Extensions

This module defines degree-sequence realization for simple graphs (`RealizesDegSeq`), lifts it to
unlabeled isomorphism classes (`UnlabeledRealizesDegSeq`, `realizesCount`,
`connectedRealizesCount`), bridges to `SimpleGraph.IsGraphical`, and proves the one-step
inductive bijection between realizations of `s` and realizations of `stepDegSeq s` via
`addIsolatedAndUniversal`.

## Main declarations

* `Papers.arxiv_2303_07630.RealizesDegSeq`
* `Papers.arxiv_2303_07630.isGraphical_iff_exists_realizesDegSeq`
* `Papers.arxiv_2303_07630.UnlabeledRealizesDegSeq`
* `Papers.arxiv_2303_07630.realizesCount`
* `Papers.arxiv_2303_07630.connectedRealizesCount`
* `Papers.arxiv_2303_07630.stepDegSeq`
* `Papers.arxiv_2303_07630.connected_of_unlabeledRealizesDegSeq_stepDegSeq`
* `Papers.arxiv_2303_07630.realizesCount_stepDegSeq`
* `Papers.arxiv_2303_07630.connectedRealizesCount_stepDegSeq`

## Source correspondence

`main.tex` (`arXiv:2303.07630`):
* Introduction (`main.tex:93-97`): `RealizesDegSeq`, `UnlabeledRealizesDegSeq`, `realizesCount`.
* Proof step (`main.tex:218-244`): `stepDegSeq`, `realizesDegSeq_addIsolatedAndUniversal`,
  `connected_of_unlabeledRealizesDegSeq_stepDegSeq`, `realizesCount_stepDegSeq`,
  `connectedRealizesCount_stepDegSeq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_07630

open SimpleGraph

section DegreeSequenceRealization

/-- A simple graph `G : SimpleGraph V` *realizes* the degree sequence `s : List ℕ` if the vertices
of `G` can be labeled by `Fin s.length` so that the `i`-th vertex has degree `s[i]`. -/
def RealizesDegSeq {V : Type*} (G : SimpleGraph V) (s : List ℕ) : Prop :=
  ∃ e : Fin s.length ≃ V, ∀ i : Fin s.length, (G.neighborSet (e i)).ncard = s[i]

/-- Definitional unfolding lemma for `RealizesDegSeq`. -/
theorem realizesDegSeq_def {V : Type*} (G : SimpleGraph V) (s : List ℕ) :
    RealizesDegSeq G s =
      (∃ e : Fin s.length ≃ V, ∀ i : Fin s.length, (G.neighborSet (e i)).ncard = s[i]) := by
  rfl

/-- Logical characterization of `RealizesDegSeq`. -/
theorem realizesDegSeq_iff {V : Type*} (G : SimpleGraph V) (s : List ℕ) :
    RealizesDegSeq G s ↔
      ∃ e : Fin s.length ≃ V, ∀ i : Fin s.length, (G.neighborSet (e i)).ncard = s[i] :=
  Iff.rfl

/-- On a finite vertex type with decidable adjacency, `RealizesDegSeq G s` holds if and only if
some labeling `e : Fin s.length ≃ V` satisfies `G.degree (e i) = s[i]` for all `i`. -/
theorem realizesDegSeq_iff_exists_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : List ℕ) :
    RealizesDegSeq G s ↔
      ∃ e : Fin s.length ≃ V, ∀ i : Fin s.length, G.degree (e i) = s[i] := by
  simp only [realizesDegSeq_iff, G.ncard_neighborSet]

/-- Any finite graph realizing `s` has order `s.length`. -/
theorem RealizesDegSeq.card_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {s : List ℕ}
    (h : RealizesDegSeq G s) : Fintype.card V = s.length := by
  rcases h with ⟨e, _⟩
  exact (Fintype.card_congr e).symm.trans (Fintype.card_fin s.length)

/-- If `G` realizes `s`, then `G` is finite and every entry of `s` is strictly less than
`s.length`. -/
theorem RealizesDegSeq.lt_length {V : Type*} [Finite V] {G : SimpleGraph V} {s : List ℕ}
    (h : RealizesDegSeq G s) (i : Fin s.length) : s[i] < s.length := by
  classical
  cases nonempty_fintype V
  have hcard : Fintype.card V = s.length := h.card_eq
  rcases h with ⟨e, he⟩
  have hlt : G.degree (e i) < Fintype.card V := G.degree_lt_card_verts (e i)
  rw [← G.ncard_neighborSet (e i), he i, hcard] at hlt
  exact hlt

/-- Every `s`-realizing graph on `Fin s.length` certifies `SimpleGraph.IsGraphical`. -/
theorem RealizesDegSeq.isGraphical {s : List ℕ} {G : SimpleGraph (Fin s.length)}
    (h : RealizesDegSeq G s) : SimpleGraph.IsGraphical (fun i : Fin s.length ↦ s[i]) := by
  rcases h with ⟨e, he⟩
  refine ⟨G.comap e, fun i ↦ ?_⟩
  have hset : (G.comap e).neighborSet i = e.symm '' G.neighborSet (e i) := by
    ext j
    simp only [mem_neighborSet, comap_adj, Set.mem_image]
    exact ⟨fun hij ↦ ⟨e j, hij, e.symm_apply_apply j⟩,
      fun ⟨w, hvw, hwj⟩ ↦ by simpa [← hwj] using hvw⟩
  rw [hset, Set.ncard_image_of_injective _ e.symm.injective, he i]

/-- A list `s : List ℕ` is graphical in the sense of `SimpleGraph.IsGraphical` if and only if
some simple graph on `Fin s.length` realizes `s`. -/
theorem isGraphical_iff_exists_realizesDegSeq (s : List ℕ) :
    SimpleGraph.IsGraphical (fun i : Fin s.length ↦ s[i]) ↔
      ∃ G : SimpleGraph (Fin s.length), RealizesDegSeq G s := by
  constructor
  · rintro ⟨G, hG⟩
    exact ⟨G, Equiv.refl _, hG⟩
  · rintro ⟨G, hG⟩
    exact hG.isGraphical

/-- Transporting `RealizesDegSeq` along a graph isomorphism `G ≃g H`. -/
theorem realizesDegSeq_iso_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (s : List ℕ) : RealizesDegSeq G s ↔ RealizesDegSeq H s := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e.trans φ.toEquiv, fun i ↦ ?_⟩
    have hset : H.neighborSet ((e.trans φ.toEquiv) i) = φ '' G.neighborSet (e i) := by
      simpa [Equiv.trans_apply] using (φ.image_neighborSet (v := e i)).symm
    rw [hset, Set.ncard_image_of_injective _ φ.injective, he i]
  · rintro ⟨e, he⟩
    refine ⟨e.trans φ.symm.toEquiv, fun i ↦ ?_⟩
    have hset : G.neighborSet ((e.trans φ.symm.toEquiv) i) = φ.symm '' H.neighborSet (e i) := by
      simpa [Equiv.trans_apply] using (φ.symm.image_neighborSet (v := e i)).symm
    rw [hset, Set.ncard_image_of_injective _ φ.symm.injective, he i]

/-- Predicate on `UnlabeledGraph s.length` asserting that an isomorphism class realizes `s`. -/
def UnlabeledRealizesDegSeq (s : List ℕ) : UnlabeledGraph s.length → Prop :=
  Quotient.lift (fun G : SimpleGraph (Fin s.length) ↦ RealizesDegSeq G s)
    fun G₁ G₂ h ↦ by
      obtain ⟨e⟩ := (isoSetoid_iff G₁ G₂).mp h
      exact propext (realizesDegSeq_iso_iff e s)

/-- Definitional unfolding lemma for `UnlabeledRealizesDegSeq`. -/
theorem unlabeledRealizesDegSeq_def (s : List ℕ) :
    UnlabeledRealizesDegSeq s =
      Quotient.lift (fun G : SimpleGraph (Fin s.length) ↦ RealizesDegSeq G s)
        fun G₁ G₂ h ↦ by
          obtain ⟨e⟩ := (isoSetoid_iff G₁ G₂).mp h
          exact propext (realizesDegSeq_iso_iff e s) := by
  rfl

/-- An unlabeled graph class `[G]` realizes `s` if and only if `G` realizes `s`. -/
@[simp]
theorem unlabeledRealizesDegSeq_mk (s : List ℕ) (G : SimpleGraph (Fin s.length)) :
    UnlabeledRealizesDegSeq s (Quotient.mk (isoSetoid (Fin s.length)) G) ↔ RealizesDegSeq G s := by
  rw [unlabeledRealizesDegSeq_def]
  rfl

/-- Number of non-isomorphic simple graphs on `s.length` vertices realizing `s`. -/
noncomputable def realizesCount (s : List ℕ) : ℕ :=
  Nat.card {C : UnlabeledGraph s.length // UnlabeledRealizesDegSeq s C}

/-- Definitional unfolding lemma for `realizesCount`. -/
theorem realizesCount_def (s : List ℕ) :
    realizesCount s = Nat.card {C : UnlabeledGraph s.length // UnlabeledRealizesDegSeq s C} := by
  rfl

/-- Number of connected non-isomorphic simple graphs on `s.length` vertices realizing `s`. -/
noncomputable def connectedRealizesCount (s : List ℕ) : ℕ :=
  Nat.card {C : UnlabeledGraph s.length //
    UnlabeledRealizesDegSeq s C ∧ liftUnlabeled (fun G ↦ G.Connected) C}

/-- Definitional unfolding lemma for `connectedRealizesCount`. -/
theorem connectedRealizesCount_def (s : List ℕ) :
    connectedRealizesCount s =
      Nat.card {C : UnlabeledGraph s.length //
        UnlabeledRealizesDegSeq s C ∧ liftUnlabeled (fun G ↦ G.Connected) C} := by
  rfl

end DegreeSequenceRealization

section DegreeArithmetic

private def consEquiv {V : Type*} {m : ℕ} (e : Fin m ≃ V) : Fin (m + 1) ≃ V ⊕ Unit where
  toFun := Fin.cases (.inr ()) (fun j ↦ .inl (e j))
  invFun := Sum.elim (fun v ↦ (e.symm v).succ) (fun _ ↦ 0)
  left_inv i := by
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  right_inv x := by
    cases x with
    | inl v => simp
    | inr u => simp

private def snocEquiv {V : Type*} {m : ℕ} (e : Fin m ≃ V) : Fin (m + 1) ≃ V ⊕ Unit where
  toFun i := if h : i.1 < m then .inl (e ⟨i.1, h⟩) else .inr ()
  invFun := Sum.elim (fun v ↦ ⟨(e.symm v).1, Nat.lt_succ_of_lt (e.symm v).isLt⟩)
    (fun _ ↦ ⟨m, Nat.lt_succ_self m⟩)
  left_inv i := by
    by_cases h : i.1 < m
    · simp [h]
    · have hi : i.1 = m := by have := i.isLt; omega
      simp [Fin.ext_iff, hi]
  right_inv x := by
    cases x with
    | inl v => simp
    | inr u => simp

private lemma ncard_neighborSet_sum_bot_inl {V : Type*} (G : SimpleGraph V) (v : V) :
    ((G ⊕g (⊥ : SimpleGraph Unit)).neighborSet (.inl v)).ncard = (G.neighborSet v).ncard := by
  rw [neighborSet_sum_inl, Set.ncard_image_of_injective _ Sum.inl_injective]

private lemma ncard_neighborSet_sum_bot_inr {V : Type*} (G : SimpleGraph V) :
    ((G ⊕g (⊥ : SimpleGraph Unit)).neighborSet (.inr ())).ncard = 0 := by
  have hset : (G ⊕g (⊥ : SimpleGraph Unit)).neighborSet (.inr ()) = ∅ := by
    ext (u | t)
    · simp only [mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ not_adj_sum_inl_inr u () h.symm
    · simp
  rw [hset, Set.ncard_empty]

private lemma ncard_neighborSet_join_bot_inl {V : Type*} [Finite V] (G : SimpleGraph V) (v : V) :
    ((G.join (⊥ : SimpleGraph Unit)).neighborSet (.inl v)).ncard =
      (G.neighborSet v).ncard + 1 := by
  have hset : (G.join (⊥ : SimpleGraph Unit)).neighborSet (.inl v) =
      insert (.inr ()) (Sum.inl '' G.neighborSet v) := by
    ext (u | t)
    · simp [mem_neighborSet]
    · simp [mem_neighborSet]
  have hnot : (.inr () : V ⊕ Unit) ∉ Sum.inl '' G.neighborSet v := by
    rintro ⟨u, _, hu⟩
    cases hu
  rw [hset, Set.ncard_insert_of_notMem hnot ((G.neighborSet v).toFinite.image _),
    Set.ncard_image_of_injective _ Sum.inl_injective]

private lemma ncard_neighborSet_join_bot_inr {V : Type*} (G : SimpleGraph V) :
    ((G.join (⊥ : SimpleGraph Unit)).neighborSet (.inr ())).ncard = Nat.card V := by
  have hset : (G.join (⊥ : SimpleGraph Unit)).neighborSet (.inr ()) =
      Sum.inl '' (Set.univ : Set V) := by
    ext (u | t)
    · simp [mem_neighborSet]
    · simp [mem_neighborSet]
  rw [hset, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ]

private lemma realizesDegSeq_sum_bot {V : Type*} {G : SimpleGraph V} {s : List ℕ}
    (h : RealizesDegSeq G s) :
    RealizesDegSeq (G ⊕g (⊥ : SimpleGraph Unit)) (0 :: s) := by
  rcases h with ⟨e, he⟩
  refine ⟨consEquiv e, fun i ↦ ?_⟩
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · change ((G ⊕g (⊥ : SimpleGraph Unit)).neighborSet (.inr ())).ncard = (0 :: s)[0]
    rw [ncard_neighborSet_sum_bot_inr G]
    rfl
  · change ((G ⊕g (⊥ : SimpleGraph Unit)).neighborSet (.inl (e j))).ncard = (0 :: s)[j.succ]
    rw [ncard_neighborSet_sum_bot_inl G (e j), he j]
    rfl

private lemma realizesDegSeq_join_bot {V : Type*} [Finite V] {G : SimpleGraph V} {s : List ℕ}
    (h : RealizesDegSeq G s) :
    RealizesDegSeq (G.join (⊥ : SimpleGraph Unit)) (s.map (· + 1) ++ [s.length]) := by
  cases nonempty_fintype V
  have hcard : Fintype.card V = s.length := h.card_eq
  rcases h with ⟨e, he⟩
  have hlen : (s.map (· + 1) ++ [s.length]).length = s.length + 1 := by simp
  refine ⟨(finCongr hlen).trans (snocEquiv e), fun i ↦ ?_⟩
  by_cases hi : i.1 < s.length
  · have hcast : (finCongr hlen i).1 < s.length := hi
    change ((G.join (⊥ : SimpleGraph Unit)).neighborSet
      (snocEquiv e (finCongr hlen i))).ncard = _
    simp only [snocEquiv, Equiv.coe_fn_mk, hcast, ↓reduceDIte]
    have hidx : (⟨(finCongr hlen i).1, hcast⟩ : Fin s.length) = ⟨i.1, hi⟩ := by
      ext; rfl
    rw [hidx, ncard_neighborSet_join_bot_inl G, he ⟨i.1, hi⟩]
    dsimp only [Fin.getElem_fin]
    rw [List.getElem_append_left (by simp [hi]), List.getElem_map]
  · have hieq : i.1 = s.length := by
      have hi' : i.1 < s.length + 1 := by simpa [hlen] using i.isLt
      omega
    have hcast : ¬ (finCongr hlen i).1 < s.length := by simp [hieq]
    change ((G.join (⊥ : SimpleGraph Unit)).neighborSet
      (snocEquiv e (finCongr hlen i))).ncard = _
    simp only [snocEquiv, Equiv.coe_fn_mk, hcast, ↓reduceDIte]
    rw [ncard_neighborSet_join_bot_inr G, Nat.card_eq_fintype_card, hcard]
    dsimp only [Fin.getElem_fin]
    rw [List.getElem_append_right (by simp [hieq])]
    simp [hieq]

/-- One-step degree-sequence operator mapping `s = [a₁, ..., aₙ]` to
`[1, a₁ + 1, ..., aₙ + 1, n + 1]`. -/
def stepDegSeq (s : List ℕ) : List ℕ :=
  1 :: s.map (· + 1) ++ [s.length + 1]

/-- Definitional unfolding lemma for `stepDegSeq`. -/
theorem stepDegSeq_def (s : List ℕ) :
    stepDegSeq s = 1 :: s.map (· + 1) ++ [s.length + 1] := by
  rfl

/-- Length of `stepDegSeq s`. -/
@[simp]
theorem length_stepDegSeq (s : List ℕ) : (stepDegSeq s).length = s.length + 2 := by
  simp [stepDegSeq_def]

/-- If `G` realizes `s`, then `addIsolatedAndUniversal G` realizes `stepDegSeq s`. -/
theorem realizesDegSeq_addIsolatedAndUniversal {V : Type*} {G : SimpleGraph V} {s : List ℕ}
    (h : RealizesDegSeq G s) :
    RealizesDegSeq (addIsolatedAndUniversal G) (stepDegSeq s) := by
  rcases h with ⟨e, he⟩
  have : Finite V := Finite.of_equiv (Fin s.length) e
  have hsum : RealizesDegSeq (G ⊕g (⊥ : SimpleGraph Unit)) (0 :: s) :=
    realizesDegSeq_sum_bot ⟨e, he⟩
  have hjoin := realizesDegSeq_join_bot hsum
  simpa [addIsolatedAndUniversal_def, stepDegSeq_def] using hjoin

end DegreeArithmetic

section StepDecomposition

private lemma ncard_neighborSet_induce_compl_of_isUniversal {V : Type*} [Finite V]
    {G : SimpleGraph V} {u : V} (hu : G.IsUniversal u) {x : V} (hx : x ∈ ({u}ᶜ : Set V)) :
    (G.neighborSet x).ncard = ((G.induce ({u}ᶜ : Set V)).neighborSet ⟨x, hx⟩).ncard + 1 := by
  have hxu : x ≠ u := Set.mem_compl_singleton_iff.mp hx
  have hadj : G.Adj x u := (hu hxu.symm).symm
  have hset : G.neighborSet x =
      insert u (Subtype.val '' (G.induce ({u}ᶜ : Set V)).neighborSet ⟨x, hx⟩) := by
    ext y
    simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_image, Subtype.exists,
      comap_adj, Function.Embedding.coe_subtype, exists_and_right, exists_eq_right]
    constructor
    · intro hxy
      by_cases hy : y = u
      · exact Or.inl hy
      · exact Or.inr ⟨hy, hxy⟩
    · rintro (rfl | ⟨_, hxy⟩)
      · exact hadj
      · exact hxy
  have hu_not : u ∉ Subtype.val '' (G.induce ({u}ᶜ : Set V)).neighborSet ⟨x, hx⟩ := by
    rintro ⟨⟨y, hy⟩, _, hyu⟩
    exact hy (Set.mem_singleton_iff.mpr hyu)
  rw [hset, Set.ncard_insert_of_notMem hu_not
    (((G.induce ({u}ᶜ : Set V)).neighborSet ⟨x, hx⟩).toFinite.image _),
    Set.ncard_image_of_injective _ Subtype.val_injective]

private lemma ncard_neighborSet_induce_compl_of_isIsolated {V : Type*}
    {G : SimpleGraph V} {u : V} (hu : G.IsIsolated u) {x : V} (hx : x ∈ ({u}ᶜ : Set V)) :
    (G.neighborSet x).ncard = ((G.induce ({u}ᶜ : Set V)).neighborSet ⟨x, hx⟩).ncard := by
  have hset : G.neighborSet x =
      Subtype.val '' (G.induce ({u}ᶜ : Set V)).neighborSet ⟨x, hx⟩ := by
    ext y
    simp only [mem_neighborSet, Set.mem_image, Subtype.exists, comap_adj,
      Function.Embedding.coe_subtype, exists_and_right, exists_eq_right]
    constructor
    · intro hxy
      refine ⟨fun hy ↦ ?_, hxy⟩
      subst hy
      exact hu x hxy.symm
    · rintro ⟨_, hxy⟩
      exact hxy
  rw [hset, Set.ncard_image_of_injective _ Subtype.val_injective]

private lemma isUniversal_of_realizesDegSeq_stepDegSeq {V : Type*} [Finite V]
    {H : SimpleGraph V} {s : List ℕ} (hH : RealizesDegSeq H (stepDegSeq s)) :
    ∃ u : V, H.IsUniversal u := by
  classical
  cases nonempty_fintype V
  have hcard : Fintype.card V = s.length + 2 := by
    simpa [length_stepDegSeq] using hH.card_eq
  rcases hH with ⟨e, he⟩
  let idx : Fin (stepDegSeq s).length := ⟨s.length + 1, by simp⟩
  have hdeg : H.degree (e idx) = s.length + 1 := by
    rw [← H.ncard_neighborSet (e idx), he idx]
    simp [idx, stepDegSeq_def]
  refine ⟨e idx, (H.degree_eq_card_sub_one (e idx)).mp ?_⟩
  rw [hcard, hdeg]
  omega

/-- Every graph realizing `stepDegSeq s` is connected. -/
theorem connected_of_realizesDegSeq_stepDegSeq {V : Type*} [Finite V] {H : SimpleGraph V}
    {s : List ℕ} (hH : RealizesDegSeq H (stepDegSeq s)) : H.Connected := by
  obtain ⟨u, hu⟩ := isUniversal_of_realizesDegSeq_stepDegSeq hH
  exact Connected.of_isUniversal hu

/-- Every unlabeled graph class realizing `stepDegSeq s` is connected. -/
theorem connected_of_unlabeledRealizesDegSeq_stepDegSeq {s : List ℕ}
    {C : UnlabeledGraph (stepDegSeq s).length} (hC : UnlabeledRealizesDegSeq (stepDegSeq s) C) :
    liftUnlabeled (fun G ↦ G.Connected) C := by
  induction C using Quotient.inductionOn with
  | _ G =>
    rw [unlabeledRealizesDegSeq_mk] at hC
    rw [liftUnlabeled_mk (fun φ ↦ φ.connected_iff)]
    exact connected_of_realizesDegSeq_stepDegSeq hC

private lemma exists_decompose_of_realizesDegSeq_stepDegSeq {s : List ℕ}
    {H : SimpleGraph (Fin (stepDegSeq s).length)} (hH : RealizesDegSeq H (stepDegSeq s)) :
    ∃ G : SimpleGraph (Fin s.length),
      RealizesDegSeq G s ∧ Nonempty (H ≃g addIsolatedAndUniversal G) := by
  classical
  have hcard : Fintype.card (Fin (stepDegSeq s).length) = s.length + 2 := by simp
  rcases hH with ⟨e, he⟩
  let idxU : Fin (stepDegSeq s).length := ⟨s.length + 1, by simp⟩
  let u := e idxU
  have hu_univ : H.IsUniversal u := by
    have hdeg : H.degree u = s.length + 1 := by
      rw [← H.ncard_neighborSet u, he idxU]
      simp [idxU, stepDegSeq_def]
    exact (H.degree_eq_card_sub_one u).mp (by rw [hcard, hdeg]; omega)
  let H' : SimpleGraph ({u}ᶜ : Set (Fin (stepDegSeq s).length)) := H.induce ({u}ᶜ : Set _)
  have hlen0 : (0 :: s).length = s.length + 1 := rfl
  let toComplU : Fin (0 :: s).length → ({u}ᶜ : Set (Fin (stepDegSeq s).length)) :=
    fun j ↦ ⟨e ⟨j.1, by have := j.isLt; simp only [hlen0] at this; simp; omega⟩,
      fun hj ↦ by
        have hidx : (⟨j.1, by have := j.isLt; simp only [hlen0] at this; simp; omega⟩ :
            Fin (stepDegSeq s).length) = idxU := e.injective hj
        have hlt : j.1 < s.length + 1 := by simpa [hlen0] using j.isLt
        have hval := congrArg Fin.val hidx
        dsimp [idxU] at hval
        omega⟩
  have htoComplU_inj : Function.Injective toComplU := fun j₁ j₂ h ↦ by
    have h' := congrArg Fin.val (e.injective (congrArg Subtype.val h))
    exact Fin.ext h'
  have : Fintype ({u}ᶜ : Set (Fin (stepDegSeq s).length)) := Fintype.ofFinite _
  have hcardU : Fintype.card ({u}ᶜ : Set (Fin (stepDegSeq s).length)) = (0 :: s).length := by
    have h1 := Fintype.card_compl_set ({u} : Set (Fin (stepDegSeq s).length))
    have hsing : Fintype.card ({u} : Set (Fin (stepDegSeq s).length)) = 1 :=
      Fintype.card_unique
    omega
  let eU : Fin (0 :: s).length ≃ ({u}ᶜ : Set (Fin (stepDegSeq s).length)) :=
    Equiv.ofBijective toComplU ((Fintype.bijective_iff_injective_and_card toComplU).mpr
      ⟨htoComplU_inj, by rw [Fintype.card_fin, hcardU]⟩)
  have hH'_deg : ∀ j : Fin (0 :: s).length, (H'.neighborSet (eU j)).ncard = (0 :: s)[j] := by
    intro j
    have hj_lt : j.1 < s.length + 1 := by simpa [hlen0] using j.isLt
    let jFull : Fin (stepDegSeq s).length := ⟨j.1, by simp; omega⟩
    have hnc := ncard_neighborSet_induce_compl_of_isUniversal hu_univ (eU j).2
    change (H.neighborSet (e jFull)).ncard = (H'.neighborSet (eU j)).ncard + 1 at hnc
    rw [he jFull] at hnc
    have hval : (stepDegSeq s)[jFull] = (0 :: s)[j] + 1 := by
      rcases j with ⟨_ | k, hk⟩
      · simp [jFull, stepDegSeq_def]
      · have hk_lt : k < s.length := by simpa [hlen0] using hk
        have hget : (stepDegSeq s)[jFull] = s[k] + 1 := by
          simp only [jFull, stepDegSeq_def]
          dsimp only [Fin.getElem_fin]
          rw [List.getElem_append_left (by simp [hk_lt]), List.getElem_cons_succ,
            List.getElem_map]
        simpa using hget
    omega
  let v := eU 0
  have hv_iso : H'.IsIsolated v := by
    have hdeg0 : H'.degree v = 0 := by
      rw [← H'.ncard_neighborSet v, hH'_deg 0]
      rfl
    exact (H'.degree_eq_zero v).mp hdeg0
  let H'' : SimpleGraph ({v}ᶜ : Set ({u}ᶜ : Set (Fin (stepDegSeq s).length))) :=
    H'.induce ({v}ᶜ : Set _)
  let toComplV : Fin s.length → ({v}ᶜ : Set ({u}ᶜ : Set (Fin (stepDegSeq s).length))) :=
    fun j ↦ ⟨eU j.succ, fun hj ↦ by
      have h0 : j.succ = (0 : Fin (0 :: s).length) := eU.injective hj
      exact Fin.succ_ne_zero j h0⟩
  have htoComplV_inj : Function.Injective toComplV := fun j₁ j₂ h ↦ by
    exact Fin.succ_injective _ (eU.injective (congrArg Subtype.val h))
  have : Fintype ({v}ᶜ : Set ({u}ᶜ : Set (Fin (stepDegSeq s).length))) := Fintype.ofFinite _
  have hcardV : Fintype.card ({v}ᶜ : Set ({u}ᶜ : Set (Fin (stepDegSeq s).length))) = s.length := by
    have h1 := Fintype.card_compl_set ({v} : Set ({u}ᶜ : Set (Fin (stepDegSeq s).length)))
    have hsing : Fintype.card ({v} : Set ({u}ᶜ : Set (Fin (stepDegSeq s).length))) = 1 :=
      Fintype.card_unique
    omega
  let eV : Fin s.length ≃ ({v}ᶜ : Set ({u}ᶜ : Set (Fin (stepDegSeq s).length))) :=
    Equiv.ofBijective toComplV ((Fintype.bijective_iff_injective_and_card toComplV).mpr
      ⟨htoComplV_inj, by rw [Fintype.card_fin, hcardV]⟩)
  let G : SimpleGraph (Fin s.length) := H''.comap eV
  have hG_real : RealizesDegSeq G s := by
    refine ⟨Equiv.refl _, fun j ↦ ?_⟩
    have hmap : G.neighborSet j = eV.symm '' H''.neighborSet (eV j) := by
      ext k
      simp only [G, mem_neighborSet, comap_adj, Set.mem_image]
      exact ⟨fun hjk ↦ ⟨eV k, hjk, eV.symm_apply_apply k⟩,
        fun ⟨w, hw, hwk⟩ ↦ by simpa [← hwk] using hw⟩
    dsimp only [Equiv.refl_apply]
    rw [hmap, Set.ncard_image_of_injective _ eV.symm.injective]
    change (H''.neighborSet (toComplV j)).ncard = s[j]
    rw [← ncard_neighborSet_induce_compl_of_isIsolated hv_iso (toComplV j).2, hH'_deg j.succ]
    rfl
  have hiso_H' : H' ≃g G ⊕g (⊥ : SimpleGraph Unit) :=
    (isoInduceComplSumBot hv_iso).trans (Iso.sumCongr (Iso.comap eV H'').symm Iso.refl)
  have hiso_H : H ≃g addIsolatedAndUniversal G := by
    rw [addIsolatedAndUniversal_def]
    exact (isoInduceComplJoinBot hu_univ).trans (Iso.joinCongr hiso_H' Iso.refl)
  exact ⟨G, hG_real, ⟨hiso_H⟩⟩

private noncomputable def stepCastEquiv (s : List ℕ) :
    (Fin s.length ⊕ Unit) ⊕ Unit ≃ Fin (stepDegSeq s).length :=
  ((Equiv.sumCongr (Fintype.equivFin (Fin s.length ⊕ Unit)) (Equiv.refl Unit))).trans
    ((Fintype.equivFin (Fin (Fintype.card (Fin s.length ⊕ Unit)) ⊕ Unit)).trans
      (finCongr (by simp [Fintype.card_sum])))

private noncomputable def liftStepGraph {s : List ℕ} (G : SimpleGraph (Fin s.length)) :
    SimpleGraph (Fin (stepDegSeq s).length) :=
  (addIsolatedAndUniversal G).comap (stepCastEquiv s).symm

private lemma liftStepGraph_iso {s : List ℕ} (G : SimpleGraph (Fin s.length)) :
    Nonempty (liftStepGraph G ≃g addIsolatedAndUniversal G) :=
  ⟨Iso.comap (stepCastEquiv s).symm (addIsolatedAndUniversal G)⟩

/-- Explicit bijection between isomorphism classes of graphs realizing `s` and isomorphism
classes of graphs realizing `stepDegSeq s`. -/
noncomputable def unlabeledRealizesStepEquiv (s : List ℕ) :
    {C : UnlabeledGraph s.length // UnlabeledRealizesDegSeq s C} ≃
      {C' : UnlabeledGraph (stepDegSeq s).length // UnlabeledRealizesDegSeq (stepDegSeq s) C'} :=
  { toFun := fun C ↦
      ⟨Quotient.mk (isoSetoid (Fin (stepDegSeq s).length)) (liftStepGraph C.1.out), by
        rw [unlabeledRealizesDegSeq_mk]
        obtain ⟨φ⟩ := liftStepGraph_iso C.1.out
        rw [realizesDegSeq_iso_iff φ]
        apply realizesDegSeq_addIsolatedAndUniversal
        rw [← unlabeledRealizesDegSeq_mk s C.1.out, Quotient.out_eq]
        exact C.2⟩
    invFun := fun C' ↦
      let hC' : RealizesDegSeq C'.1.out (stepDegSeq s) := by
        rw [← unlabeledRealizesDegSeq_mk (stepDegSeq s) C'.1.out, Quotient.out_eq]
        exact C'.2
      ⟨Quotient.mk (isoSetoid (Fin s.length))
          (exists_decompose_of_realizesDegSeq_stepDegSeq hC').choose, by
        rw [unlabeledRealizesDegSeq_mk]
        exact (exists_decompose_of_realizesDegSeq_stepDegSeq hC').choose_spec.1⟩
    left_inv := fun C ↦ Subtype.ext <| by
      dsimp only
      let C' : {C' : UnlabeledGraph (stepDegSeq s).length //
          UnlabeledRealizesDegSeq (stepDegSeq s) C'} :=
        ⟨Quotient.mk (isoSetoid (Fin (stepDegSeq s).length)) (liftStepGraph C.1.out), by
          rw [unlabeledRealizesDegSeq_mk]
          obtain ⟨φ⟩ := liftStepGraph_iso C.1.out
          rw [realizesDegSeq_iso_iff φ]
          apply realizesDegSeq_addIsolatedAndUniversal
          rw [← unlabeledRealizesDegSeq_mk s C.1.out, Quotient.out_eq]
          exact C.2⟩
      have hC' : RealizesDegSeq C'.1.out (stepDegSeq s) := by
        rw [← unlabeledRealizesDegSeq_mk (stepDegSeq s) C'.1.out, Quotient.out_eq]
        exact C'.2
      let G := (exists_decompose_of_realizesDegSeq_stepDegSeq hC').choose
      obtain ⟨φ₁⟩ := (exists_decompose_of_realizesDegSeq_stepDegSeq hC').choose_spec.2
      obtain ⟨φ₂⟩ := (isoSetoid_iff C'.1.out (liftStepGraph C.1.out)).mp
        (Quotient.exact (Quotient.out_eq C'.1))
      obtain ⟨φ₃⟩ := liftStepGraph_iso C.1.out
      have hadd : Nonempty (addIsolatedAndUniversal G ≃g addIsolatedAndUniversal C.1.out) :=
        ⟨φ₁.symm.trans (φ₂.trans φ₃)⟩
      have hiso : Nonempty (G ≃g C.1.out) := (iso_addIsolatedAndUniversal_iff G C.1.out).mp hadd
      exact (Quotient.sound ((isoSetoid_iff G C.1.out).mpr hiso)).trans (Quotient.out_eq C.1)
    right_inv := fun C' ↦ Subtype.ext <| by
      dsimp only
      have hC' : RealizesDegSeq C'.1.out (stepDegSeq s) := by
        rw [← unlabeledRealizesDegSeq_mk (stepDegSeq s) C'.1.out, Quotient.out_eq]
        exact C'.2
      let G := (exists_decompose_of_realizesDegSeq_stepDegSeq hC').choose
      let C : UnlabeledGraph s.length := Quotient.mk (isoSetoid (Fin s.length)) G
      obtain ⟨φ₀⟩ := (isoSetoid_iff C.out G).mp (Quotient.exact (Quotient.out_eq C))
      obtain ⟨φ₁⟩ := (exists_decompose_of_realizesDegSeq_stepDegSeq hC').choose_spec.2
      obtain ⟨φ₃⟩ := liftStepGraph_iso C.out
      have hadd : Nonempty (addIsolatedAndUniversal C.out ≃g addIsolatedAndUniversal G) :=
        (iso_addIsolatedAndUniversal_iff C.out G).mpr ⟨φ₀⟩
      obtain ⟨φ₄⟩ := hadd
      have hiso : Nonempty (liftStepGraph C.out ≃g C'.1.out) :=
        ⟨φ₃.trans (φ₄.trans φ₁.symm)⟩
      exact (Quotient.sound ((isoSetoid_iff _ _).mpr hiso)).trans (Quotient.out_eq C'.1) }

/-- The number of non-isomorphic realizations of `stepDegSeq s` equals `realizesCount s`. -/
theorem realizesCount_stepDegSeq (s : List ℕ) :
    realizesCount (stepDegSeq s) = realizesCount s := by
  rw [realizesCount_def, realizesCount_def]
  exact Nat.card_congr (unlabeledRealizesStepEquiv s).symm

/-- The number of connected non-isomorphic realizations of `stepDegSeq s` equals
`realizesCount s`. -/
theorem connectedRealizesCount_stepDegSeq (s : List ℕ) :
    connectedRealizesCount (stepDegSeq s) = realizesCount s := by
  rw [connectedRealizesCount_def, ← realizesCount_stepDegSeq s, realizesCount_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun C ↦ ?_)
  exact ⟨And.left, fun hC ↦ ⟨hC, connected_of_unlabeledRealizesDegSeq_stepDegSeq hC⟩⟩

end StepDecomposition

end Papers.arxiv_2303_07630
