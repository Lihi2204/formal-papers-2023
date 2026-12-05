module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alitzel López Sánchez, Manuel Lafond,
   "Predicting Horizontal Gene Transfers with Perfect Transfer Networks", arXiv:2312.02962 (v1),
   https://arxiv.org/abs/2312.02962. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02962.Recognition
public import PaperLib.Combinatorics.Digraph.InTree
public import Mathlib.Tactic.Linarith

/-!
# Pre-Labeled Tree Completion and Greedy Transfer Addition

Formalization of first-appearance nodes, the subdivision-transfer operation `G ▲ (u, v)`,
Algorithm 2 (`TransferAdditionGreedy`), and its correctness, time-consistency, base-tree
preservation, and complexity analysis from Section *Algorithmic Problems — The tree-completion
problem* of Alitzel López Sánchez and Manuel Lafond, *Predicting Horizontal Gene Transfers with
Perfect Transfer Networks* (`arXiv:2312.02962v1`).

## Main declarations

- `Papers.arxiv_2312_02962.IsFirstAppearance`, `Papers.arxiv_2312_02962.firstAppearanceFinset`,
  `Papers.arxiv_2312_02962.firstAppearance_pairwise_incomparable`: first-appearance nodes of a
  character under a no-loss labeling.
- `Papers.arxiv_2312_02962.transferCount`: number of transfer edges `|E_T|` of a tree-based
  network.
- `Papers.arxiv_2312_02962.subdivideSupport`, `Papers.arxiv_2312_02962.subdivideTransferGraph`,
  `Papers.arxiv_2312_02962.subdivideNetwork`: single subdivision-and-transfer operation
  `G ▲ (w, a)` on `V ⊕ Bool`.

## Source correspondence

- `preprint_ptn.tex` (`arXiv:2312.02962v1`, Section *Algorithmic
  Problems — The tree-completion problem*):
  - Transfer operation `G ▲ (u, v)`: `subdivideSupport`, `subdivideTransferGraph`,
    `subdivideNetwork`.
  - First-appearance nodes (Definition, line 597): `IsFirstAppearance`, `firstAppearanceFinset`,
    `firstAppearance_pairwise_incomparable`.

## Formalization notes

In `arXiv:2312.02962v1`, Algorithm 2 (`\label{alg:greedy}`, lines 627–641), the reuse guard checks
whether `a'_i` has any descendant `w` with `(w, a'_{i+1}) ∈ E_T`. If `w` lies in a different child
subtree of `a'_i` from `a_i`, adding `c` to `l(w)` can violate the no-loss property along the
support edge out of `w` (verified with a 4-leaf counterexample in
`Papers/arxiv_2312_02962/Counterexamples.lean`). Restricting reuse to vertices `w` along the
`a_i`-branch of `a'_i` restores all invariants unconditionally.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2312_02962

section FirstAppearanceAndCounts

variable {V C : Type*}

/-- Definition (line 597): in a support tree `T` equipped with a no-loss labeling `l`, a vertex
`v` is a first-appearance node for `c` if `v` has a parent `u` in `T` with `c ∉ l(u)` and every
descendant of `v` in `T` (including `v` itself) belongs to `V_c(l)`. -/
def IsFirstAppearance (T : Digraph V) (l : CharLabeling V C) (c : C) (v : V) : Prop :=
  (∃ u : V, T.Adj u v ∧ c ∉ l u) ∧
  ∀ w : V, ReflTransGen T.Adj v w → c ∈ l w

/-- Definitional unfolding of `IsFirstAppearance`. -/
lemma isFirstAppearance_def (T : Digraph V) (l : CharLabeling V C) (c : C) (v : V) :
    IsFirstAppearance T l c v =
      ((∃ u : V, T.Adj u v ∧ c ∉ l u) ∧ ∀ w : V, ReflTransGen T.Adj v w → c ∈ l w) := rfl

/-- A first-appearance node for `c` possesses `c` itself. -/
theorem IsFirstAppearance.mem_self {T : Digraph V} {l : CharLabeling V C} {c : C} {v : V}
    (hv : IsFirstAppearance T l c v) : c ∈ l v :=
  hv.2 v ReflTransGen.refl

/-- Distinct first-appearance nodes of the same character `c` are pairwise incomparable in a
rooted forest `T` (line 603). -/
theorem firstAppearance_pairwise_incomparable {T : Digraph V} (hT : T.IsRootedForest)
    {l : CharLabeling V C} {c : C} {v₁ v₂ : V}
    (hv₁ : IsFirstAppearance T l c v₁) (hv₂ : IsFirstAppearance T l c v₂) (hne : v₁ ≠ v₂) :
    ¬ ReflTransGen T.Adj v₁ v₂ ∧ ¬ ReflTransGen T.Adj v₂ v₁ := by
  have hnot_reach : ∀ {a b : V}, IsFirstAppearance T l c a → IsFirstAppearance T l c b →
      a ≠ b → ¬ ReflTransGen T.Adj a b := by
    intro a b ha hb hab hreach
    rcases reflTransGen_iff_eq_or_transGen.mp hreach with rfl | htr
    · exact hab rfl
    · obtain ⟨u, hau, hub⟩ := TransGen.tail'_iff.mp htr
      obtain ⟨p, hpb, hcp⟩ := hb.1
      have hpu : p = u := hT.eq_of_adj_right hpb hub
      exact hcp (hpu ▸ ha.2 u hau)
  exact ⟨hnot_reach hv₁ hv₂ hne, hnot_reach hv₂ hv₁ hne.symm⟩

/-- Finite set `A_c` of first-appearance nodes of character `c` in `T` under `l`. -/
noncomputable def firstAppearanceFinset [Fintype V] (T : Digraph V) (l : CharLabeling V C)
    (c : C) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ IsFirstAppearance T l c v

/-- Membership characterization for `firstAppearanceFinset`. -/
@[simp, grind =]
theorem mem_firstAppearanceFinset_iff [Fintype V] {T : Digraph V} {l : CharLabeling V C}
    {c : C} {v : V} :
    v ∈ firstAppearanceFinset T l c ↔ IsFirstAppearance T l c v := by
  classical simp [firstAppearanceFinset]

/-- Number of transfer edges `|E_T|` of a finite tree-based network `G`. -/
noncomputable def transferCount [Fintype V] (G : TreeBasedNetwork V) : ℕ :=
  G.transfer.arcCount

/-- Definitional unfolding of `transferCount`. -/
lemma transferCount_def [Fintype V] (G : TreeBasedNetwork V) :
    transferCount G = G.transfer.arcCount := rfl

end FirstAppearanceAndCounts

section SubdivisionTransferOperation

variable {V : Type*}

/-- Support digraph obtained from `support` by subdividing `(w', w)` with `.inr false` and
`(a', a)` with `.inr true` (for distinct incoming support arcs `(w', w)` and `(a', a)`). -/
def subdivideSupport (support : Digraph V) (w' w a' a : V) : Digraph (V ⊕ Bool) where
  Adj p q :=
    match p, q with
    | .inl x, .inl y => support.Adj x y ∧ ¬ (x = w' ∧ y = w) ∧ ¬ (x = a' ∧ y = a)
    | .inl x, .inr false => x = w'
    | .inr false, .inl y => y = w
    | .inl x, .inr true => x = a'
    | .inr true, .inl y => y = a
    | _, _ => False

/-- Transfer digraph obtained from `transfer` by inserting the single new transfer edge
`(.inr false, .inr true)` between the two subdivision vertices. -/
def subdivideTransferGraph (transfer : Digraph V) : Digraph (V ⊕ Bool) where
  Adj p q :=
    match p, q with
    | .inl x, .inl y => transfer.Adj x y
    | .inr false, .inr true => True
    | _, _ => False

/-- Definitional unfolding of `subdivideSupport`. -/
lemma subdivideSupport_def (support : Digraph V) (w' w a' a : V) :
    subdivideSupport support w' w a' a =
      ⟨fun p q ↦ match p, q with
        | .inl x, .inl y => support.Adj x y ∧ ¬ (x = w' ∧ y = w) ∧ ¬ (x = a' ∧ y = a)
        | .inl x, .inr false => x = w'
        | .inr false, .inl y => y = w
        | .inl x, .inr true => x = a'
        | .inr true, .inl y => y = a
        | _, _ => False⟩ := rfl

/-- Definitional unfolding of `subdivideTransferGraph`. -/
lemma subdivideTransferGraph_def (transfer : Digraph V) :
    subdivideTransferGraph transfer =
      ⟨fun p q ↦ match p, q with
        | .inl x, .inl y => transfer.Adj x y
        | .inr false, .inr true => True
        | _, _ => False⟩ := rfl

/-- Combined digraph `subdivideSupport ⊔ subdivideTransferGraph`. -/
abbrev subdivideCombined (support transfer : Digraph V) (w' w a' a : V) : Digraph (V ⊕ Bool) :=
  subdivideSupport support w' w a' a ⊔ subdivideTransferGraph transfer

/-- Every original support arc `(x, y)` induces a directed path from `.inl x` to `.inl y` in
`subdivideSupport`. -/
theorem reflTransGen_subdivideSupport_of_adj {support : Digraph V} {w' w a' a x y : V}
    (hxy : support.Adj x y) :
    ReflTransGen (subdivideSupport support w' w a' a).Adj (.inl x) (.inl y) := by
  by_cases h1 : x = w' ∧ y = w
  · rcases h1 with ⟨rfl, rfl⟩
    exact ReflTransGen.head
      (show (subdivideSupport support x y a' a).Adj (.inl x) (.inr false) from rfl)
      (ReflTransGen.single
        (show (subdivideSupport support x y a' a).Adj (.inr false) (.inl y) from rfl))
  · by_cases h2 : x = a' ∧ y = a
    · rcases h2 with ⟨rfl, rfl⟩
      exact ReflTransGen.head
        (show (subdivideSupport support w' w x y).Adj (.inl x) (.inr true) from rfl)
        (ReflTransGen.single
          (show (subdivideSupport support w' w x y).Adj (.inr true) (.inl y) from rfl))
    · exact ReflTransGen.single ⟨hxy, h1, h2⟩

/-- Reachability in `support` lifts to reachability in `subdivideSupport` on original vertices. -/
theorem reflTransGen_subdivideSupport_inl {support : Digraph V} {w' w a' a x y : V}
    (hxy : ReflTransGen support.Adj x y) :
    ReflTransGen (subdivideSupport support w' w a' a).Adj (.inl x) (.inl y) := by
  induction hxy with
  | refl => exact ReflTransGen.refl
  | @tail _ _ _ hab ih => exact ih.trans (reflTransGen_subdivideSupport_of_adj hab)

/-- Reachability between original vertices in `subdivideSupport` projects back to `support`. -/
theorem reflTransGen_support_of_subdivideSupport_inl {support : Digraph V} {w' w a' a : V}
    (hw' : support.Adj w' w) (ha' : support.Adj a' a) {x y : V}
    (hxy : ReflTransGen (subdivideSupport support w' w a' a).Adj (.inl x) (.inl y)) :
    ReflTransGen support.Adj x y := by
  let proj : V ⊕ Bool → V
    | .inl z => z
    | .inr false => w'
    | .inr true => a'
  have hstep : ∀ p q : V ⊕ Bool,
      (subdivideSupport support w' w a' a).Adj p q →
      ReflTransGen support.Adj (proj p) (proj q) := by
    intro p q hpq
    cases p with
    | inl u =>
      cases q with
      | inl v => exact ReflTransGen.single hpq.1
      | inr b =>
        cases b <;> dsimp [subdivideSupport] at hpq <;> subst hpq <;> exact ReflTransGen.refl
    | inr b =>
      cases b with
      | false =>
        cases q with
        | inl v => dsimp [subdivideSupport] at hpq; subst hpq; exact ReflTransGen.single hw'
        | inr _ => exact hpq.elim
      | true =>
        cases q with
        | inl v => dsimp [subdivideSupport] at hpq; subst hpq; exact ReflTransGen.single ha'
        | inr _ => exact hpq.elim
  have hgen : ∀ p q : V ⊕ Bool,
      ReflTransGen (subdivideSupport support w' w a' a).Adj p q →
      ReflTransGen support.Adj (proj p) (proj q) := by
    intro p q hpq
    induction hpq with
    | refl => exact ReflTransGen.refl
    | @tail _ _ _ hab ih => exact ih.trans (hstep _ _ hab)
  exact hgen (.inl x) (.inl y) hxy

/-- Adding a single subdivision-and-transfer operation `G ▲ (w, a)` increases `arcCount` of
`transfer` by `1`. -/
theorem arcCount_subdivideTransferGraph [Fintype V] (transfer : Digraph V) :
    (subdivideTransferGraph transfer).arcCount = transfer.arcCount + 1 := by
  classical
  rw [Digraph.arcCount_def, Digraph.arcCount_def]
  have heq : (subdivideTransferGraph transfer).arcSet =
      insert (Sum.inr false, Sum.inr true)
        (Prod.map Sum.inl Sum.inl '' transfer.arcSet) := by
    ext ⟨p, q⟩
    cases p with
    | inl x =>
      cases q with
      | inl y => simp [subdivideTransferGraph, Digraph.arcSet_def]
      | inr b => simp [subdivideTransferGraph, Digraph.arcSet_def]
    | inr a =>
      cases q with
      | inl y => simp [subdivideTransferGraph, Digraph.arcSet_def]
      | inr b =>
        cases a <;> cases b <;> simp [subdivideTransferGraph, Digraph.arcSet_def]
  rw [heq, Set.ncard_insert_of_notMem, Set.ncard_image_of_injective]
  · exact Function.Injective.prodMap Sum.inl_injective Sum.inl_injective
  · simp

/-- Time-consistency is preserved by `G ▲ (w, a)` when `τ(w') > τ(a) ≥ τ(w)`, `τ(a') > τ(a)`, and
`τ(ŵ) = τ(â) = (min (τ w') (τ a') + τ a) / 2`. -/
theorem timeConsistent_subdivide_step [Fintype V] (G : TreeBasedNetwork V) (τ : V → ℝ)
    (hτ : IsTimeConsistentMap G τ) {w' w a' a : V}
    (hw'_gt : τ a < τ w') (hw_le : τ w ≤ τ a) (ha'_gt : τ a < τ a') :
    let tMid : ℝ := (min (τ w') (τ a') + τ a) / 2
    let τ' : V ⊕ Bool → ℝ := fun
      | .inl x => τ x
      | .inr _ => tMid
    (∀ ⦃p q : V ⊕ Bool⦄, (subdivideSupport G.support w' w a' a).Adj p q → τ' q < τ' p) ∧
    (∀ ⦃p q : V ⊕ Bool⦄, (subdivideTransferGraph G.transfer).Adj p q → τ' p = τ' q) := by
  intro tMid τ'
  have ht_lt_w' : tMid < τ w' := by
    have hmin : min (τ w') (τ a') ≤ τ w' := min_le_left _ _
    dsimp [tMid]; linarith
  have ht_lt_a' : tMid < τ a' := by
    have hmin : min (τ w') (τ a') ≤ τ a' := min_le_right _ _
    dsimp [tMid]; linarith
  have ha_lt_t : τ a < tMid := by
    have hmin : τ a < min (τ w') (τ a') := lt_min hw'_gt ha'_gt
    dsimp [tMid]; linarith
  have hw_lt_t : τ w < tMid := lt_of_le_of_lt hw_le ha_lt_t
  refine ⟨?_, ?_⟩
  · intro p q hpq
    cases p with
    | inl x =>
      cases q with
      | inl y => exact hτ.1 hpq.1
      | inr b =>
        cases b <;> dsimp [subdivideSupport] at hpq <;> subst hpq
        · exact ht_lt_w'
        · exact ht_lt_a'
    | inr b =>
      cases b with
      | false =>
        cases q with
        | inl y => dsimp [subdivideSupport] at hpq; subst hpq; exact hw_lt_t
        | inr _ => exact hpq.elim
      | true =>
        cases q with
        | inl y => dsimp [subdivideSupport] at hpq; subst hpq; exact ha_lt_t
        | inr _ => exact hpq.elim
  · intro p q hpq
    cases p with
    | inl x =>
      cases q with
      | inl y => exact hτ.2 hpq
      | inr _ => exact hpq.elim
    | inr b =>
      cases b with
      | false =>
        cases q with
        | inl _ => exact hpq.elim
        | inr c =>
          cases c
          · exact hpq.elim
          · rfl
      | true =>
        cases q with
        | inl _ => exact hpq.elim
        | inr _ => exact hpq.elim

section SubdivisionNetworkConstructor

variable [Fintype V]

lemma disjoint_subdivideSupport_subdivideTransfer (G : TreeBasedNetwork V)
    (w' w a' a : V) :
    Disjoint (subdivideSupport G.support w' w a' a) (subdivideTransferGraph G.transfer) := by
  rw [disjoint_iff]
  ext p q
  cases p with
  | inl x =>
    cases q with
    | inl y =>
      simp only [Digraph.inf_adj, subdivideSupport, subdivideTransferGraph, Digraph.bot_adj,
        iff_false]
      exact fun ⟨h1, h2⟩ ↦ G.not_transfer_of_support h1.1 h2
    | inr _ => simp [subdivideSupport, subdivideTransferGraph]
  | inr b =>
    cases b <;> cases q <;> simp [subdivideSupport, subdivideTransferGraph]

lemma subdivideCombined_isAcyclic (G : TreeBasedNetwork V) (τ : V → ℝ)
    (hτ : IsTimeConsistentMap G τ) {w' w a' a : V}
    (hw'_gt : τ a < τ w') (hw_le : τ w ≤ τ a) (ha'_gt : τ a < τ a') :
    (subdivideCombined G.support G.transfer w' w a' a).IsAcyclic := by
  obtain ⟨hsupp_lt, htrans_eq⟩ :=
    timeConsistent_subdivide_step G τ hτ hw'_gt hw_le ha'_gt
  let tMid : ℝ := (min (τ w') (τ a') + τ a) / 2
  let τ' : V ⊕ Bool → ℝ := fun
    | .inl x => τ x
    | .inr _ => tMid
  have hle : ∀ ⦃p q : V ⊕ Bool⦄,
      (subdivideCombined G.support G.transfer w' w a' a).Adj p q → τ' q ≤ τ' p := by
    intro p q hpq
    rcases hpq with hs | ht
    · exact le_of_lt (hsupp_lt hs)
    · exact ge_of_eq (htrans_eq ht)
  have hpath_le : ∀ ⦃p q : V ⊕ Bool⦄,
      ReflTransGen (subdivideCombined G.support G.transfer w' w a' a).Adj p q → τ' q ≤ τ' p := by
    intro p q hpq
    induction hpq with
    | refl => exact le_rfl
    | @tail _ _ _ hab ih => exact (hle hab).trans ih
  intro p hp
  have hdecomp : ∀ ⦃u v : V ⊕ Bool⦄,
      TransGen (subdivideCombined G.support G.transfer w' w a' a).Adj u v →
      (∃ x y : V ⊕ Bool, (subdivideSupport G.support w' w a' a).Adj x y ∧
        ReflTransGen (subdivideCombined G.support G.transfer w' w a' a).Adj u x ∧
        ReflTransGen (subdivideCombined G.support G.transfer w' w a' a).Adj y v) ∨
      TransGen (subdivideTransferGraph G.transfer).Adj u v := by
    intro u v huv
    induction huv with
    | single hab =>
      rcases hab with hs | ht
      · exact .inl ⟨_, _, hs, ReflTransGen.refl, ReflTransGen.refl⟩
      · exact .inr (TransGen.single ht)
    | @tail b c hub hbc ih =>
      rcases ih with ⟨x, y, hs, hux, hyb⟩ | htr
      · exact .inl ⟨x, y, hs, hux, hyb.tail hbc⟩
      · rcases hbc with hs | ht
        · have htr_comb : ∀ ⦃x y : V ⊕ Bool⦄,
              TransGen (subdivideTransferGraph G.transfer).Adj x y →
              ReflTransGen (subdivideCombined G.support G.transfer w' w a' a).Adj x y := by
            intro x y hxy
            induction hxy with
            | single h => exact ReflTransGen.single (Or.inr h)
            | @tail d e _ hde ih => exact ih.tail (Or.inr hde)
          exact .inl ⟨b, c, hs, htr_comb htr, ReflTransGen.refl⟩
        · exact .inr (htr.tail ht)
  rcases hdecomp hp with ⟨x, y, hs, hpx, hyp⟩ | htr
  · have h1 : τ' y < τ' x := hsupp_lt hs
    have h2 : τ' x ≤ τ' y := (hpath_le hpx).trans (hpath_le hyp)
    linarith
  · have htr_inl : ∀ ⦃u v : V ⊕ Bool⦄,
        TransGen (subdivideTransferGraph G.transfer).Adj u v →
        (∃ x y : V, u = .inl x ∧ v = .inl y ∧ TransGen G.transfer.Adj x y) ∨
        (u = .inr false ∧ v = .inr true) := by
      intro u v huv
      induction huv with
      | single hab =>
        rename_i v'
        rcases u with x | b1 <;> rcases v' with y | b2 <;>
          simp only [subdivideTransferGraph] at hab
        · exact .inl ⟨x, y, rfl, rfl, TransGen.single hab⟩
        · cases b1 <;> cases b2 <;> cases hab
          exact .inr ⟨rfl, rfl⟩
      | @tail b c _ hbc ih =>
        rcases ih with ⟨x, y, rfl, rfl, hxy⟩ | ⟨rfl, rfl⟩
        · rcases c with z | b2 <;> simp only [subdivideTransferGraph] at hbc
          exact .inl ⟨x, z, rfl, rfl, hxy.tail hbc⟩
        · rcases c with z | b2 <;> simp only [subdivideTransferGraph] at hbc
    have hxx_dig : ∀ ⦃x y : V⦄, TransGen G.transfer.Adj x y → TransGen G.digraph.Adj x y := by
      intro x y hxy
      induction hxy with
      | single h => exact TransGen.single (G.transfer_le_digraph h)
      | @tail d e _ hde ih => exact ih.tail (G.transfer_le_digraph hde)
    rcases htr_inl htr with ⟨x, y, hEq, hEq2, hxx⟩ | ⟨h1, h2⟩
    · cases hEq; cases hEq2
      exact G.isBinaryNetwork_digraph.isAcyclic x (hxx_dig hxx)
    · rw [h1] at h2; cases h2

lemma subdivideSupport_inDegree_inl (G : TreeBasedNetwork V) {w' w a' a : V}
    (hw'w : G.support.Adj w' w) (ha'a : G.support.Adj a' a)
    (hne_edge : ¬ (w' = a' ∧ w = a)) (x : V) :
    (subdivideSupport G.support w' w a' a).inDegree (.inl x) = G.support.inDegree x := by
  have hwa : w ≠ a := by
    rintro rfl
    exact hne_edge ⟨G.isRootedTree_support.isRootedForest.eq_of_adj_right hw'w ha'a, rfl⟩
  by_cases hxw : x = w
  · subst hxw
    have hset : (subdivideSupport G.support w' x a' a).inNeighborSet (.inl x) =
        insert (.inr false) (Sum.inl '' (G.support.inNeighborSet x \ {w'})) := by
      ext p
      cases p with
      | inl u =>
        simp only [Digraph.inNeighborSet_def, Set.mem_ofPred_eq, subdivideSupport,
          Set.mem_insert_iff, reduceCtorEq, Set.mem_image, Set.mem_sdiff,
          Set.mem_singleton_iff, Sum.inl.injEq, exists_eq_right, false_or]
        constructor
        · rintro ⟨hux, h1, _⟩; exact ⟨hux, fun h ↦ h1 ⟨h, trivial⟩⟩
        · rintro ⟨hux, huw'⟩; exact ⟨hux, fun h ↦ huw' h.1, fun h ↦ hwa h.2⟩
      | inr b =>
        cases b <;> simp [Digraph.inNeighborSet_def, subdivideSupport, hwa]
    rw [Digraph.inDegree_def, hset, Set.ncard_insert_of_notMem (by simp),
      Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_sdiff_singleton_of_mem hw'w, ← Digraph.inDegree_def]
    have hpos : 0 < G.support.inDegree x := Digraph.inDegree_pos_iff.mpr ⟨w', hw'w⟩
    omega
  · by_cases hxa : x = a
    · subst hxa
      have hset : (subdivideSupport G.support w' w a' x).inNeighborSet (.inl x) =
          insert (.inr true) (Sum.inl '' (G.support.inNeighborSet x \ {a'})) := by
        ext p
        cases p with
        | inl u =>
          simp only [Digraph.inNeighborSet_def, Set.mem_ofPred_eq, subdivideSupport,
            Set.mem_insert_iff, reduceCtorEq, Set.mem_image, Set.mem_sdiff,
            Set.mem_singleton_iff, Sum.inl.injEq, exists_eq_right, false_or]
          constructor
          · rintro ⟨hux, _, h2⟩; exact ⟨hux, fun h ↦ h2 ⟨h, trivial⟩⟩
          · rintro ⟨hux, hua'⟩; exact ⟨hux, fun h ↦ hxw h.2, fun h ↦ hua' h.1⟩
        | inr b =>
          cases b <;> simp [Digraph.inNeighborSet_def, subdivideSupport, hxw]
      rw [Digraph.inDegree_def, hset, Set.ncard_insert_of_notMem (by simp),
        Set.ncard_image_of_injective _ Sum.inl_injective,
        Set.ncard_sdiff_singleton_of_mem ha'a, ← Digraph.inDegree_def]
      have hpos : 0 < G.support.inDegree x := Digraph.inDegree_pos_iff.mpr ⟨a', ha'a⟩
      omega
    · have hset : (subdivideSupport G.support w' w a' a).inNeighborSet (.inl x) =
          Sum.inl '' (G.support.inNeighborSet x) := by
        ext p
        cases p with
        | inl u =>
          simp only [Digraph.inNeighborSet_def, Set.mem_ofPred_eq, subdivideSupport, Set.mem_image,
            Sum.inl.injEq, exists_eq_right]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun h1 ↦ hxw h1.2, fun h2 ↦ hxa h2.2⟩⟩
        | inr b =>
          cases b <;> simp [Digraph.inNeighborSet_def, subdivideSupport, hxw, hxa]
      rw [Digraph.inDegree_def, hset, Set.ncard_image_of_injective _ Sum.inl_injective,
        Digraph.inDegree_def]

lemma subdivideCombined_inDegree_inl (G : TreeBasedNetwork V) {w' w a' a : V}
    (hw'w : G.support.Adj w' w) (ha'a : G.support.Adj a' a)
    (hne_edge : ¬ (w' = a' ∧ w = a)) (x : V) :
    (subdivideCombined G.support G.transfer w' w a' a).inDegree (.inl x) =
      G.digraph.inDegree x := by
  have hwa : w ≠ a := by
    rintro rfl
    exact hne_edge ⟨G.isRootedTree_support.isRootedForest.eq_of_adj_right hw'w ha'a, rfl⟩
  by_cases hxw : x = w
  · subst hxw
    have hset : (subdivideCombined G.support G.transfer w' x a' a).inNeighborSet (.inl x) =
        insert (.inr false) (Sum.inl '' (G.digraph.inNeighborSet x \ {w'})) := by
      ext p
      cases p with
      | inl u =>
        simp only [Digraph.inNeighborSet_def, Set.mem_ofPred_eq, Digraph.sup_adj, subdivideSupport,
          subdivideTransferGraph, Set.mem_insert_iff, reduceCtorEq, Set.mem_image, Set.mem_sdiff,
          Set.mem_singleton_iff, Sum.inl.injEq, exists_eq_right, false_or]
        constructor
        · rintro (⟨hux, h1, _⟩ | htr)
          · exact ⟨Or.inl hux, fun h ↦ h1 ⟨h, trivial⟩⟩
          · refine ⟨Or.inr htr, ?_⟩
            rintro rfl
            exact G.not_transfer_of_support hw'w htr
        · rintro ⟨hux | htr, huw'⟩
          · exact Or.inl ⟨hux, fun h ↦ huw' h.1, fun h ↦ hwa h.2⟩
          · exact Or.inr htr
      | inr b =>
        cases b <;> simp [Digraph.inNeighborSet_def, subdivideSupport, subdivideTransferGraph, hwa]
    have hmem_w' : w' ∈ G.digraph.inNeighborSet x := Or.inl hw'w
    rw [Digraph.inDegree_def, hset, Set.ncard_insert_of_notMem (by simp),
      Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_sdiff_singleton_of_mem hmem_w', ← Digraph.inDegree_def]
    have hpos : 0 < G.digraph.inDegree x := Digraph.inDegree_pos_iff.mpr ⟨w', hmem_w'⟩
    omega
  · by_cases hxa : x = a
    · subst hxa
      have hset : (subdivideCombined G.support G.transfer w' w a' x).inNeighborSet (.inl x) =
          insert (.inr true) (Sum.inl '' (G.digraph.inNeighborSet x \ {a'})) := by
        ext p
        cases p with
        | inl u =>
          simp only [Digraph.inNeighborSet_def, Set.mem_ofPred_eq, Digraph.sup_adj,
            subdivideSupport, subdivideTransferGraph, Set.mem_insert_iff, reduceCtorEq,
            Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff, Sum.inl.injEq, exists_eq_right,
            false_or]
          constructor
          · rintro (⟨hux, _, h2⟩ | htr)
            · exact ⟨Or.inl hux, fun h ↦ h2 ⟨h, trivial⟩⟩
            · refine ⟨Or.inr htr, ?_⟩
              rintro rfl
              exact G.not_transfer_of_support ha'a htr
          · rintro ⟨hux | htr, hua'⟩
            · exact Or.inl ⟨hux, fun h ↦ hxw h.2, fun h ↦ hua' h.1⟩
            · exact Or.inr htr
        | inr b =>
          cases b <;>
            simp [Digraph.inNeighborSet_def, subdivideSupport, subdivideTransferGraph, hxw]
      have hmem_a' : a' ∈ G.digraph.inNeighborSet x := Or.inl ha'a
      rw [Digraph.inDegree_def, hset, Set.ncard_insert_of_notMem (by simp),
        Set.ncard_image_of_injective _ Sum.inl_injective,
        Set.ncard_sdiff_singleton_of_mem hmem_a', ← Digraph.inDegree_def]
      have hpos : 0 < G.digraph.inDegree x := Digraph.inDegree_pos_iff.mpr ⟨a', hmem_a'⟩
      omega
    · have hset : (subdivideCombined G.support G.transfer w' w a' a).inNeighborSet (.inl x) =
          Sum.inl '' (G.digraph.inNeighborSet x) := by
        ext p
        cases p with
        | inl u =>
          simp only [Digraph.inNeighborSet_def, Set.mem_ofPred_eq, Digraph.sup_adj,
            subdivideSupport, subdivideTransferGraph, Set.mem_image, Sum.inl.injEq,
            exists_eq_right]
          constructor
          · rintro (h | htr)
            · exact Or.inl h.1
            · exact Or.inr htr
          · rintro (h | htr)
            · exact Or.inl ⟨h, fun h1 ↦ hxw h1.2, fun h2 ↦ hxa h2.2⟩
            · exact Or.inr htr
        | inr b =>
          cases b <;> simp [Digraph.inNeighborSet_def, subdivideSupport, subdivideTransferGraph,
            hxw, hxa]
      rw [Digraph.inDegree_def, hset, Set.ncard_image_of_injective _ Sum.inl_injective,
        Digraph.inDegree_def]

lemma subdivideSupport_outDegree_inl (G : TreeBasedNetwork V) {w' w a' a : V}
    (hw'w : G.support.Adj w' w) (ha'a : G.support.Adj a' a)
    (hne_edge : ¬ (w' = a' ∧ w = a)) (x : V) :
    (subdivideSupport G.support w' w a' a).outDegree (.inl x) = G.support.outDegree x := by
  classical
  let f : V → V ⊕ Bool := fun y ↦
    if x = w' ∧ y = w then .inr false else if x = a' ∧ y = a then .inr true else .inl y
  let g : V ⊕ Bool → V := fun
    | .inl y => y
    | .inr false => w
    | .inr true => a
  have hleft : Function.LeftInverse g f := by
    intro y
    dsimp [f, g]
    split_ifs with h1 h2
    · exact h1.2.symm
    · exact h2.2.symm
    · rfl
  have hbij : Set.BijOn f (G.support.outNeighborSet x)
      ((subdivideSupport G.support w' w a' a).outNeighborSet (.inl x)) := by
    refine ⟨?_, fun _ _ _ _ h ↦ hleft.injective h, ?_⟩
    · intro y hy
      simp only [Digraph.outNeighborSet_def, Set.mem_ofPred_eq, subdivideSupport, f] at hy ⊢
      split_ifs with h1 h2
      · exact h1.1
      · exact h2.1
      · exact ⟨hy, h1, h2⟩
    · intro p hp
      cases p with
      | inl y =>
        simp only [Digraph.outNeighborSet_def, Set.mem_ofPred_eq, subdivideSupport] at hp
        refine ⟨y, hp.1, ?_⟩
        dsimp [f]; simp [hp.2.1, hp.2.2]
      | inr b =>
        cases b with
        | false =>
          simp only [Digraph.outNeighborSet_def, Set.mem_ofPred_eq, subdivideSupport] at hp
          subst hp
          refine ⟨w, hw'w, ?_⟩
          simp [f]
        | true =>
          simp only [Digraph.outNeighborSet_def, Set.mem_ofPred_eq, subdivideSupport] at hp
          subst hp
          refine ⟨a, ha'a, ?_⟩
          have hnot : ¬ (x = w' ∧ a = w) := fun h ↦ hne_edge ⟨h.1.symm, h.2.symm⟩
          dsimp [f]; simp [hnot]
  rw [Digraph.outDegree_def, Digraph.outDegree_def, ← hbij.image_eq,
    Set.ncard_image_of_injective _ hleft.injective]

lemma subdivideCombined_outDegree_inl (G : TreeBasedNetwork V) {w' w a' a : V}
    (hw'w : G.support.Adj w' w) (ha'a : G.support.Adj a' a)
    (hne_edge : ¬ (w' = a' ∧ w = a)) (x : V) :
    (subdivideCombined G.support G.transfer w' w a' a).outDegree (.inl x) =
      G.digraph.outDegree x := by
  classical
  let f : V → V ⊕ Bool := fun y ↦
    if x = w' ∧ y = w then .inr false else if x = a' ∧ y = a then .inr true else .inl y
  let g : V ⊕ Bool → V := fun
    | .inl y => y
    | .inr false => w
    | .inr true => a
  have hleft : Function.LeftInverse g f := by
    intro y
    dsimp [f, g]
    split_ifs with h1 h2
    · exact h1.2.symm
    · exact h2.2.symm
    · rfl
  have hbij : Set.BijOn f (G.digraph.outNeighborSet x)
      ((subdivideCombined G.support G.transfer w' w a' a).outNeighborSet (.inl x)) := by
    refine ⟨?_, fun _ _ _ _ h ↦ hleft.injective h, ?_⟩
    · intro y hy
      simp only [Digraph.outNeighborSet_def, Set.mem_ofPred_eq, Digraph.sup_adj, subdivideSupport,
        subdivideTransferGraph, f] at hy ⊢
      split_ifs with h1 h2
      · exact Or.inl h1.1
      · exact Or.inl h2.1
      · rcases hy with hs | htr
        · exact Or.inl ⟨hs, h1, h2⟩
        · exact Or.inr htr
    · intro p hp
      cases p with
      | inl y =>
        simp only [Digraph.outNeighborSet_def, Set.mem_ofPred_eq, Digraph.sup_adj, subdivideSupport,
          subdivideTransferGraph] at hp
        rcases hp with hs | htr
        · refine ⟨y, Or.inl hs.1, ?_⟩
          dsimp [f]; simp [hs.2.1, hs.2.2]
        · refine ⟨y, Or.inr htr, ?_⟩
          have h1 : ¬ (x = w' ∧ y = w) := fun h ↦
            G.not_transfer_of_support (h.1 ▸ h.2 ▸ hw'w) htr
          have h2 : ¬ (x = a' ∧ y = a) := fun h ↦
            G.not_transfer_of_support (h.1 ▸ h.2 ▸ ha'a) htr
          dsimp [f]; simp [h1, h2]
      | inr b =>
        cases b with
        | false =>
          simp only [Digraph.outNeighborSet_def, Set.mem_ofPred_eq, Digraph.sup_adj,
            subdivideSupport, subdivideTransferGraph] at hp
          rcases hp with rfl | htr
          · refine ⟨w, Or.inl hw'w, ?_⟩
            simp [f]
          · exact htr.elim
        | true =>
          simp only [Digraph.outNeighborSet_def, Set.mem_ofPred_eq, Digraph.sup_adj,
            subdivideSupport, subdivideTransferGraph] at hp
          rcases hp with rfl | htr
          · refine ⟨a, Or.inl ha'a, ?_⟩
            have hnot : ¬ (x = w' ∧ a = w) := fun h ↦ hne_edge ⟨h.1.symm, h.2.symm⟩
            dsimp [f]; simp [hnot]
          · exact htr.elim
  rw [Digraph.outDegree_def, Digraph.outDegree_def, ← hbij.image_eq,
    Set.ncard_image_of_injective _ hleft.injective]

lemma subdivide_inr_degrees (G : TreeBasedNetwork V) (w' w a' a : V) :
    (subdivideSupport G.support w' w a' a).inDegree (.inr false) = 1 ∧
    (subdivideSupport G.support w' w a' a).outDegree (.inr false) = 1 ∧
    (subdivideSupport G.support w' w a' a).inDegree (.inr true) = 1 ∧
    (subdivideSupport G.support w' w a' a).outDegree (.inr true) = 1 ∧
    (subdivideCombined G.support G.transfer w' w a' a).inDegree (.inr false) = 1 ∧
    (subdivideCombined G.support G.transfer w' w a' a).outDegree (.inr false) = 2 ∧
    (subdivideCombined G.support G.transfer w' w a' a).inDegree (.inr true) = 2 ∧
    (subdivideCombined G.support G.transfer w' w a' a).outDegree (.inr true) = 1 := by
  have hs_in_f :
      (subdivideSupport G.support w' w a' a).inNeighborSet (.inr false) = {.inl w'} := by
    ext p; cases p with
    | inl _ => simp [Digraph.inNeighborSet_def, subdivideSupport]
    | inr b => cases b <;> simp [Digraph.inNeighborSet_def, subdivideSupport]
  have hs_out_f :
      (subdivideSupport G.support w' w a' a).outNeighborSet (.inr false) = {.inl w} := by
    ext p; cases p with
    | inl _ => simp [Digraph.outNeighborSet_def, subdivideSupport]
    | inr b => cases b <;> simp [Digraph.outNeighborSet_def, subdivideSupport]
  have hs_in_t :
      (subdivideSupport G.support w' w a' a).inNeighborSet (.inr true) = {.inl a'} := by
    ext p; cases p with
    | inl _ => simp [Digraph.inNeighborSet_def, subdivideSupport]
    | inr b => cases b <;> simp [Digraph.inNeighborSet_def, subdivideSupport]
  have hs_out_t :
      (subdivideSupport G.support w' w a' a).outNeighborSet (.inr true) = {.inl a} := by
    ext p; cases p with
    | inl _ => simp [Digraph.outNeighborSet_def, subdivideSupport]
    | inr b => cases b <;> simp [Digraph.outNeighborSet_def, subdivideSupport]
  have hc_in_f :
      (subdivideCombined G.support G.transfer w' w a' a).inNeighborSet (.inr false) =
        {.inl w'} := by
    ext p; cases p with
    | inl _ => simp [Digraph.inNeighborSet_def, subdivideSupport, subdivideTransferGraph]
    | inr b =>
      cases b <;> simp [Digraph.inNeighborSet_def, subdivideSupport, subdivideTransferGraph]
  have hc_out_f :
      (subdivideCombined G.support G.transfer w' w a' a).outNeighborSet (.inr false) =
        {.inl w, .inr true} := by
    ext p; cases p with
    | inl _ => simp [Digraph.outNeighborSet_def, subdivideSupport, subdivideTransferGraph]
    | inr b =>
      cases b <;> simp [Digraph.outNeighborSet_def, subdivideSupport, subdivideTransferGraph]
  have hc_in_t :
      (subdivideCombined G.support G.transfer w' w a' a).inNeighborSet (.inr true) =
        {.inl a', .inr false} := by
    ext p; cases p with
    | inl _ => simp [Digraph.inNeighborSet_def, subdivideSupport, subdivideTransferGraph]
    | inr b =>
      cases b <;> simp [Digraph.inNeighborSet_def, subdivideSupport, subdivideTransferGraph]
  have hc_out_t :
      (subdivideCombined G.support G.transfer w' w a' a).outNeighborSet (.inr true) =
        {.inl a} := by
    ext p; cases p with
    | inl _ => simp [Digraph.outNeighborSet_def, subdivideSupport, subdivideTransferGraph]
    | inr b =>
      cases b <;> simp [Digraph.outNeighborSet_def, subdivideSupport, subdivideTransferGraph]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Digraph.inDegree_def, hs_in_f, Set.ncard_singleton]
  · rw [Digraph.outDegree_def, hs_out_f, Set.ncard_singleton]
  · rw [Digraph.inDegree_def, hs_in_t, Set.ncard_singleton]
  · rw [Digraph.outDegree_def, hs_out_t, Set.ncard_singleton]
  · rw [Digraph.inDegree_def, hc_in_f, Set.ncard_singleton]
  · rw [Digraph.outDegree_def, hc_out_f, Set.ncard_pair (by simp)]
  · rw [Digraph.inDegree_def, hc_in_t, Set.ncard_pair (by simp)]
  · rw [Digraph.outDegree_def, hc_out_t, Set.ncard_singleton]

/-- Tree-based network `G ▲ (w, a)` obtained from a time-consistent tree-based network `G` by
subdividing distinct incoming support edges `(w', w)` and `(a', a)` and adding the transfer
edge `(.inr false, .inr true)`. -/
def subdivideNetwork (G : TreeBasedNetwork V) (τ : V → ℝ) (hτ : IsTimeConsistentMap G τ)
    {w' w a' a : V} (hw'w : G.support.Adj w' w) (ha'a : G.support.Adj a' a)
    (hne_edge : ¬ (w' = a' ∧ w = a))
    (hw'_gt : τ a < τ w') (hw_le : τ w ≤ τ a) (ha'_gt : τ a < τ a') :
    TreeBasedNetwork (V ⊕ Bool) where
  support := subdivideSupport G.support w' w a' a
  transfer := subdivideTransferGraph G.transfer
  disjoint_edges := disjoint_subdivideSupport_subdivideTransfer G w' w a' a
  isBinaryNetwork_digraph := by
    have hacyc : (subdivideCombined G.support G.transfer w' w a' a).IsAcyclic :=
      subdivideCombined_isAcyclic G τ hτ hw'_gt hw_le ha'_gt
    have hcard_ne1 : Fintype.card (V ⊕ Bool) ≠ 1 := by
      simp only [Fintype.card_sum, Fintype.card_bool]
      omega
    have hcardV_ne1 : Fintype.card V ≠ 1 := by
      intro h1
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq h1)
      exact G.isRootedTree_support.isAcyclic.isLoopless w' (Subsingleton.elim w w' ▸ hw'w)
    obtain ⟨hsif, hsof, hsit, hsot, hcif, hcof, hcit, hcot⟩ :=
      subdivide_inr_degrees G w' w a' a
    refine ⟨hacyc, Or.inr ⟨?_, ?_⟩⟩
    · refine ⟨.inl (networkRoot G.isBinaryNetwork_digraph), ?_, ?_⟩
      · dsimp only
        rw [subdivideCombined_inDegree_inl G hw'w ha'a hne_edge,
          subdivideCombined_outDegree_inl G hw'w ha'a hne_edge]
        rcases networkRoot_spec G.isBinaryNetwork_digraph with ⟨h1, _⟩ | ⟨_, h0, h2⟩
        · exact (hcardV_ne1 h1).elim
        · exact ⟨h0, h2⟩
      · intro p hp
        cases p with
        | inl x =>
          rw [subdivideCombined_inDegree_inl G hw'w ha'a hne_edge] at hp
          rw [eq_networkRoot_of_inDegree_eq_zero G.isBinaryNetwork_digraph hp.1]
        | inr b =>
          cases b <;> simp only [hcif, hcit] at hp <;> omega
    · intro p
      cases p with
      | inl x =>
        rw [subdivideCombined_inDegree_inl G hw'w ha'a hne_edge,
          subdivideCombined_outDegree_inl G hw'w ha'a hne_edge]
        rcases G.isBinaryNetwork_digraph.2 with h1 | ⟨_, hdeg⟩
        · exact (hcardV_ne1 h1).elim
        · exact hdeg x
      | inr b =>
        cases b
        · exact Or.inr (Or.inr (Or.inl ⟨hcif, hcof⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hcit, hcot⟩)))
  no_subdivision_digraph := by
    rw [hasNoSubdivisionNodes_iff]
    obtain ⟨hsif, hsof, hsit, hsot, hcif, hcof, hcit, hcot⟩ := subdivide_inr_degrees G w' w a' a
    intro p
    cases p with
    | inl x =>
      rw [subdivideCombined_inDegree_inl G hw'w ha'a hne_edge,
        subdivideCombined_outDegree_inl G hw'w ha'a hne_edge]
      exact hasNoSubdivisionNodes_iff.mp G.no_subdivision_digraph x
    | inr b =>
      cases b <;> simp only [hcif, hcof, hcit, hcot] <;> omega
  isRootedTree_support := by
    classical
    set r := networkRoot G.isBinaryNetwork_digraph
    have hwa : w ≠ a := by
      rintro rfl
      exact hne_edge ⟨G.isRootedTree_support.isRootedForest.eq_of_adj_right hw'w ha'a, rfl⟩
    let ancCard : V → ℕ := fun x ↦
      (Finset.univ.filter fun u ↦ ReflTransGen G.support.Adj u x).card
    have hanc_lt : ∀ {u x : V}, G.support.Adj u x → ancCard u < ancCard x := by
      intro u x hux
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, ?_⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact hz.tail hux
      · intro heq
        have hx_mem : x ∈ Finset.univ.filter fun z ↦ ReflTransGen G.support.Adj z x :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ReflTransGen.refl⟩
        rw [← heq] at hx_mem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx_mem
        exact G.isRootedTree_support.isAcyclic u (TransGen.head' hux hx_mem)
    let parent : V ⊕ Bool → V ⊕ Bool := fun p ↦
      match p with
      | .inl x =>
        if x = w then .inr false
        else if x = a then .inr true
        else if h : ∃ u : V, G.support.Adj u x then .inl h.choose
        else .inl x
      | .inr false => .inl w'
      | .inr true => .inl a'
    let rank : V ⊕ Bool → ℕ := fun p ↦
      match p with
      | .inl x => 2 * ancCard x
      | .inr false => 2 * ancCard w' + 1
      | .inr true => 2 * ancCard a' + 1
    have hadj : ∀ p q : V ⊕ Bool,
        (subdivideSupport G.support w' w a' a).reverse.Adj p q ↔ p ≠ .inl r ∧ parent p = q := by
      intro p q
      cases p with
      | inl x =>
        by_cases hxw : x = w
        · subst hxw
          have hxr : x ≠ r := by
            rintro rfl
            exact G.networkRoot_isSource_support w' hw'w
          simp only [Digraph.reverse_adj, subdivideSupport, parent, ↓reduceIte, ne_eq,
            Sum.inl.injEq, hxr, not_false_eq_true, true_and]
          cases q with
          | inl y =>
            simp only [reduceCtorEq, iff_false]
            rintro ⟨hy, h1, _⟩
            exact h1 ⟨G.isRootedTree_support.isRootedForest.eq_of_adj_right hy hw'w, trivial⟩
          | inr b => cases b <;> simp [eq_comm, hwa.symm]
        · by_cases hxa : x = a
          · subst hxa
            have hxr : x ≠ r := by
              rintro rfl
              exact G.networkRoot_isSource_support a' ha'a
            simp only [Digraph.reverse_adj, subdivideSupport, parent, hxw, ↓reduceIte, ne_eq,
              Sum.inl.injEq, hxr, not_false_eq_true, true_and]
            cases q with
            | inl y =>
              simp only [reduceCtorEq, iff_false]
              rintro ⟨hy, _, h2⟩
              exact h2 ⟨G.isRootedTree_support.isRootedForest.eq_of_adj_right hy ha'a, trivial⟩
            | inr b => cases b <;> simp [eq_comm, hwa]
          · simp only [Digraph.reverse_adj, subdivideSupport, parent, hxw, hxa, ↓reduceIte, ne_eq,
              Sum.inl.injEq]
            by_cases hex : ∃ u : V, G.support.Adj u x
            · simp only [hex, ↓reduceDIte]
              have hxr : x ≠ r := by
                rintro rfl
                obtain ⟨u, hu⟩ := hex
                exact G.networkRoot_isSource_support u hu
              simp only [hxr, not_false_eq_true, true_and]
              cases q with
              | inl y =>
                simp only [Sum.inl.injEq]
                constructor
                · intro h
                  exact G.isRootedTree_support.isRootedForest.eq_of_adj_right hex.choose_spec h.1
                · rintro rfl
                  exact ⟨hex.choose_spec, fun h ↦ hxw h.2, fun h ↦ hxa h.2⟩
              | inr b => cases b <;> simp [hxw, hxa]
            · simp only [hex, ↓reduceDIte]
              have hxr : x = r := by
                have hreach : ReflTransGen G.support.Adj r x :=
                  G.reflTransGen_support_networkRoot x
                rcases reflTransGen_iff_eq_or_transGen.mp hreach with heq | htr
                · exact heq
                · obtain ⟨u, _, hux⟩ := TransGen.tail'_iff.mp htr
                  exact (hex ⟨u, hux⟩).elim
              subst hxr
              simp only [not_true_eq_false, false_and, iff_false]
              cases q with
              | inl y => exact fun h ↦ G.networkRoot_isSource_support y h.1
              | inr b => cases b <;> simp [hxw, hxa]
      | inr b =>
        cases b
        · simp only [Digraph.reverse_adj, subdivideSupport, parent, ne_eq, reduceCtorEq,
            not_false_eq_true, true_and]
          cases q with
          | inl y => simp [eq_comm]
          | inr c => cases c <;> simp
        · simp only [Digraph.reverse_adj, subdivideSupport, parent, ne_eq, reduceCtorEq,
            not_false_eq_true, true_and]
          cases q with
          | inl y => simp [eq_comm]
          | inr c => cases c <;> simp
    have hrank : ∀ p : V ⊕ Bool, p ≠ .inl r → rank (parent p) < rank p := by
      intro p hp
      cases p with
      | inl x =>
        by_cases hxw : x = w
        · subst hxw
          simp only [parent, ↓reduceIte, rank]
          have hlt := hanc_lt hw'w
          omega
        · by_cases hxa : x = a
          · subst hxa
            simp only [parent, hxw, ↓reduceIte, rank]
            have hlt := hanc_lt ha'a
            omega
          · simp only [parent, hxw, hxa, ↓reduceIte]
            have hex : ∃ u : V, G.support.Adj u x := by
              have hreach : ReflTransGen G.support.Adj r x :=
                G.reflTransGen_support_networkRoot x
              rcases reflTransGen_iff_eq_or_transGen.mp hreach with heq | htr
              · exact (hp (congrArg Sum.inl heq)).elim
              · obtain ⟨u, _, hux⟩ := TransGen.tail'_iff.mp htr
                exact ⟨u, hux⟩
            simp only [hex, ↓reduceDIte, rank]
            have hlt := hanc_lt hex.choose_spec
            omega
      | inr b =>
        cases b <;> simp [parent, rank]
    exact Digraph.isRootedTree_reverse_of_parentMap
      (subdivideSupport G.support w' w a' a).reverse (.inl r) parent rank hadj hrank
  leaves_eq := by
    have hcard_ne1 : Fintype.card (V ⊕ Bool) ≠ 1 := by
      simp only [Fintype.card_sum, Fintype.card_bool]
      omega
    have hcardV_ne1 : Fintype.card V ≠ 1 := by
      intro h1
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq h1)
      exact G.isRootedTree_support.isAcyclic.isLoopless w' (Subsingleton.elim w w' ▸ hw'w)
    obtain ⟨hsif, hsof, hsit, hsot, hcif, hcof, hcit, hcot⟩ := subdivide_inr_degrees G w' w a' a
    ext p
    rw [mem_networkLeaves_iff_of_card_ne_one hcard_ne1,
      mem_networkLeaves_iff_of_card_ne_one hcard_ne1]
    cases p with
    | inl x =>
      rw [subdivideSupport_inDegree_inl G hw'w ha'a hne_edge,
        subdivideSupport_outDegree_inl G hw'w ha'a hne_edge,
        subdivideCombined_inDegree_inl G hw'w ha'a hne_edge,
        subdivideCombined_outDegree_inl G hw'w ha'a hne_edge]
      have hle := Set.ext_iff.mp G.leaves_eq x
      rwa [mem_networkLeaves_iff_of_card_ne_one hcardV_ne1,
        mem_networkLeaves_iff_of_card_ne_one hcardV_ne1] at hle
    | inr b =>
      cases b <;> simp only [hsof, hsot, hcof, hcot] <;> omega

/-- Support tree of `subdivideNetwork`. -/
@[simp]
theorem subdivideNetwork_support (G : TreeBasedNetwork V) (τ : V → ℝ) (hτ : IsTimeConsistentMap G τ)
    {w' w a' a : V} (hw'w : G.support.Adj w' w) (ha'a : G.support.Adj a' a)
    (hne_edge : ¬ (w' = a' ∧ w = a))
    (hw'_gt : τ a < τ w') (hw_le : τ w ≤ τ a) (ha'_gt : τ a < τ a') :
    (subdivideNetwork G τ hτ hw'w ha'a hne_edge hw'_gt hw_le ha'_gt).support =
      subdivideSupport G.support w' w a' a := rfl

/-- Transfer graph of `subdivideNetwork`. -/
@[simp]
theorem subdivideNetwork_transfer (G : TreeBasedNetwork V) (τ : V → ℝ)
    (hτ : IsTimeConsistentMap G τ)
    {w' w a' a : V} (hw'w : G.support.Adj w' w) (ha'a : G.support.Adj a' a)
    (hne_edge : ¬ (w' = a' ∧ w = a))
    (hw'_gt : τ a < τ w') (hw_le : τ w ≤ τ a) (ha'_gt : τ a < τ a') :
    (subdivideNetwork G τ hτ hw'w ha'a hne_edge hw'_gt hw_le ha'_gt).transfer =
      subdivideTransferGraph G.transfer := rfl

end SubdivisionNetworkConstructor

end SubdivisionTransferOperation

end Papers.arxiv_2312_02962
