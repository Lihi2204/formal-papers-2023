module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Ingels, "Revisiting Tree
   Isomorphism: An Algorithmic Bric-à-Brac", arXiv:2309.14441, https://arxiv.org/abs/2309.14441.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14441.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unlabeled Rooted-Tree Counts (`a_n`, `b_n`, `t_k`) and Lemma 1 (`lemma:bound`)

This module formalizes the combinatorial tree-counting backbone and Lemma 1 from Appendix A of
Florian Ingels, *"Revisiting Tree Isomorphism: An Algorithmic Bric-à-Brac"* (`arXiv:2309.14441`):

- **Ordered (plane) trees and Dyck/Euler-tour encoding**: `PlaneTree`, injective `PlaneTree.encode`
  into `{false, true}^{2(n-1)}`, proving `a_n ≤ 4 ^ (n - 1)` and `b_m < 4 ^ m` unconditionally.
- **Unlabeled rooted-tree counts (`main.tex:719-736`)**: `unlabeledTreeCount` (`a_n`, OEIS A000081),
  `cumulTreeCount` (`b_n`, OEIS A087803), and `minNodesForWidth` (`t_k`, `main.tex:721`), with
  explicit Table 1 base values `a_1 = a_2 = 1`, `b_1 = 1, b_2 = 2`, `t_1 = 2, t_2 = 4`.
- **Lemma 1 (`lemma:bound`, `main.tex:741-743`)**:
  - `lemma_bound_counterexample_singleNode`: refutes the unguarded literal claim `#T ≥ t_{W(T)}` on
    the 1-node tree (`#T = 1`, `W(T) = 1`, `t_1 = 2`).
  - `lemma_bound_of_two_le_card`: sharp repair `#T ≥ t_{W(T)}` for all finite rooted trees with
    `2 ≤ #T` (and `lemma_bound_add_one`: `#T + 1 ≥ t_{W(T)}` universally).
  - `exists_tree_width_eq_and_card_eq_minNodes`: tightness construction (`glueTrees`,
    `main.tex:645-649`, Figure 4) realizing `W(T) = k` and `#T = t_k` for every `k ≥ 1`.

## Main definitions

- `Papers.arxiv_2309_14441.PlaneTree`, `Papers.arxiv_2309_14441.unlabeledTreeCount`,
  `Papers.arxiv_2309_14441.cumulTreeCount`, `Papers.arxiv_2309_14441.minNodesForWidth`,
  `Papers.arxiv_2309_14441.glueTrees`.

## Main results

- `Papers.arxiv_2309_14441.unlabeledTreeCount_le_four_pow`: `a_n ≤ 4 ^ (n - 1)` for `n ≥ 1`.
- `Papers.arxiv_2309_14441.cumulTreeCount_lt_four_pow`: `b_m < 4 ^ m` for all `m`.
- `Papers.arxiv_2309_14441.lemma_bound_counterexample_singleNode`: 1-node disproof of literal
  Lemma 1.
- `Papers.arxiv_2309_14441.lemma_bound_of_two_le_card`: sharp repair `#T ≥ t_{W(T)}` (`#T ≥ 2`).
- `Papers.arxiv_2309_14441.exists_tree_width_eq_and_card_eq_minNodes`: tightness for all `k ≥ 1`.
-/

public section

namespace Papers.arxiv_2309_14441

open SimpleGraph

/-! ### 1. Ordered (Plane) Trees, Euler-Tour Encoding, and `a_n ≤ 4 ^ (n - 1)` -/

section PlaneTreeBound

/-- Finite ordered (plane) rooted trees, used to bound unlabeled rooted-tree counts `a_n` via
injective Euler-tour Dyck encoding into `{false, true}^{2(n-1)}`. -/
inductive PlaneTree : Type
  | node : List PlaneTree → PlaneTree

/-- Number of nodes of a `PlaneTree`. -/
def PlaneTree.size : PlaneTree → ℕ
  | .node [] => 1
  | .node (c :: cs) => c.size + (PlaneTree.node cs).size

private theorem PlaneTree.size_node (cs : List PlaneTree) :
    (PlaneTree.node cs).size = 1 + (cs.map PlaneTree.size).sum := by
  induction cs with
  | nil => simp [PlaneTree.size]
  | cons c rest ih =>
    simp only [PlaneTree.size, List.map_cons, List.sum_cons, ih]
    omega

/-- Every `PlaneTree` has at least `1` node. -/
theorem PlaneTree.one_le_size (t : PlaneTree) : 1 ≤ t.size := by
  cases t with
  | node cs => rw [PlaneTree.size_node]; omega

/-- Euler-tour balanced parenthesis encoding of a `PlaneTree`: `true` on entering a child edge,
`false` on leaving it. -/
def PlaneTree.encode : PlaneTree → List Bool
  | .node [] => []
  | .node (c :: cs) => (true :: c.encode ++ [false]) ++ (PlaneTree.node cs).encode

private theorem PlaneTree.length_encode (t : PlaneTree) :
    t.encode.length = 2 * (t.size - 1) := by
  match t with
  | .node [] => simp [PlaneTree.encode, PlaneTree.size]
  | .node (c :: cs) =>
    have ih1 := PlaneTree.length_encode c
    have ih2 := PlaneTree.length_encode (.node cs)
    have h1 := c.one_le_size
    have h2 := (PlaneTree.node cs).one_le_size
    simp only [PlaneTree.encode, PlaneTree.size, List.length_append, List.length_cons,
      List.length_nil] at ih1 ih2 ⊢
    omega
termination_by t

private theorem PlaneTree.encode_prefix_inj (t₁ t₂ : PlaneTree) (r₁ r₂ : List Bool)
    (h : (true :: t₁.encode ++ [false]) ++ r₁ = (true :: t₂.encode ++ [false]) ++ r₂) :
    t₁ = t₂ ∧ r₁ = r₂ := by
  cases t₁ with
  | node cs₁ =>
    cases t₂ with
    | node cs₂ =>
      simp only [List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
      have haux : ∀ (l₁ l₂ : List PlaneTree) (s₁ s₂ : List Bool),
          (∀ c ∈ l₁, ∀ t' r₁' r₂',
            (true :: c.encode ++ [false]) ++ r₁' = (true :: t'.encode ++ [false]) ++ r₂' →
            c = t' ∧ r₁' = r₂') →
          (PlaneTree.node l₁).encode ++ (false :: s₁) =
            (PlaneTree.node l₂).encode ++ (false :: s₂) →
          l₁ = l₂ ∧ s₁ = s₂ := by
        intro l₁
        induction l₁ with
        | nil =>
          intro l₂ s₁ s₂ _ heq
          cases l₂ with
          | nil =>
            simp only [PlaneTree.encode, List.nil_append, List.cons.injEq, true_and] at heq
            exact ⟨rfl, heq⟩
          | cons c₂ rest₂ =>
            simp [PlaneTree.encode] at heq
        | cons c₁ rest₁ ih =>
          intro l₂ s₁ s₂ hrec heq
          cases l₂ with
          | nil => simp [PlaneTree.encode] at heq
          | cons c₂ rest₂ =>
            simp only [PlaneTree.encode, List.append_assoc] at heq
            have hstep := hrec c₁ (List.mem_cons_self ..) c₂
              ((PlaneTree.node rest₁).encode ++ false :: s₁)
              ((PlaneTree.node rest₂).encode ++ false :: s₂)
              (by simpa [List.append_assoc] using heq)
            have hrest := ih rest₂ s₁ s₂
              (fun c hc ↦ hrec c (List.mem_cons_of_mem c₁ hc)) hstep.2
            exact ⟨by rw [hstep.1, hrest.1], hrest.2⟩
      have hrec : ∀ c ∈ cs₁, ∀ t' r₁' r₂',
          (true :: c.encode ++ [false]) ++ r₁' = (true :: t'.encode ++ [false]) ++ r₂' →
          c = t' ∧ r₁' = r₂' := fun c hc t' r₁' r₂' heq ↦
        have : sizeOf c < sizeOf (PlaneTree.node cs₁) := by
          have := List.sizeOf_lt_of_mem hc
          simp only [PlaneTree.node.sizeOf_spec]
          omega
        PlaneTree.encode_prefix_inj c t' r₁' r₂' heq
      have ⟨hcs, hr⟩ := haux cs₁ cs₂ r₁ r₂ hrec h
      exact ⟨congrArg PlaneTree.node hcs, hr⟩
termination_by sizeOf t₁

/-- `PlaneTree.encode` is injective on all `PlaneTree`s. -/
theorem PlaneTree.encode_injective : Function.Injective PlaneTree.encode := by
  intro t₁ t₂ h
  have h' : (true :: t₁.encode ++ [false]) ++ [] = (true :: t₂.encode ++ [false]) ++ [] := by
    simp [h]
  exact (PlaneTree.encode_prefix_inj t₁ t₂ [] [] h').1

/-- Convert a finite rooted tree `(T, o)` on `Fin n` to a `PlaneTree` by ordering children along
`Fin n`'s linear order, recursively on subtrees. -/
private noncomputable def finTreeToPlaneAux :
    ∀ (m : ℕ) (n : ℕ) (T : SimpleGraph (Fin n)) (_ : T.IsTree) (_ : Fin n),
      n ≤ m → PlaneTree
  | 0, _, _, _, _, _ => .node []
  | m + 1, n, T, hT, o, hnm => by
    classical
    let cs : List (Fin n) := (childrenFinset hT o o).toList
    exact .node (cs.attach.map fun ⟨u, hu⟩ ↦
      let hne : u ≠ o := ((mem_childrenFinset_iff hT o o u).mp (Finset.mem_toList.mp hu)).ne_root
      let e := Fintype.equivFin (hT.sector o u)
      let T' := (hT.sectorGraph o u).comap e.symm
      let hT' : T'.IsTree := (Iso.comap e.symm _).isTree_iff.mpr (hT.isTree_sectorGraph o u)
      let o' : Fin (Fintype.card (hT.sector o u)) := e (hT.sectorRoot o u)
      have hlt : Fintype.card (hT.sector o u) < n := by
        simpa [Fintype.card_fin] using hT.sectorGraph_card_lt hne
      finTreeToPlaneAux m (Fintype.card (hT.sector o u)) T' hT' o' (by omega))

private theorem finTreeToPlaneAux_spec :
    ∀ (m : ℕ) (n : ℕ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) (o : Fin n) (hnm : n ≤ m),
      (finTreeToPlaneAux m n T hT o hnm).size = n ∧
      ∀ (m₂ n₂ : ℕ) (T₂ : SimpleGraph (Fin n₂)) (hT₂ : T₂.IsTree) (o₂ : Fin n₂) (hnm₂ : n₂ ≤ m₂),
        finTreeToPlaneAux m n T hT o hnm = finTreeToPlaneAux m₂ n₂ T₂ hT₂ o₂ hnm₂ →
          IsRootedTreeIso hT o hT₂ o₂ := by
  intro m
  induction m with
  | zero =>
    intro n T hT o hnm
    have hpos : 0 < n := Nat.zero_lt_of_lt o.isLt
    omega
  | succ m ih =>
    intro n T hT o hnm
    classical
    let cs : List (Fin n) := (childrenFinset hT o o).toList
    have hdef : finTreeToPlaneAux (m + 1) n T hT o hnm =
        .node (cs.attach.map fun ⟨u, hu⟩ ↦
          let hne : u ≠ o :=
            ((mem_childrenFinset_iff hT o o u).mp (Finset.mem_toList.mp hu)).ne_root
          let e := Fintype.equivFin (hT.sector o u)
          let T' := (hT.sectorGraph o u).comap e.symm
          let hT' : T'.IsTree := (Iso.comap e.symm _).isTree_iff.mpr (hT.isTree_sectorGraph o u)
          let o' : Fin (Fintype.card (hT.sector o u)) := e (hT.sectorRoot o u)
          have hlt : Fintype.card (hT.sector o u) < n := by
            simpa [Fintype.card_fin] using hT.sectorGraph_card_lt hne
          finTreeToPlaneAux m (Fintype.card (hT.sector o u)) T' hT' o' (by omega)) := rfl
    have hchild_size : ∀ (u : Fin n) (hu : u ∈ cs),
        let hne : u ≠ o :=
          ((mem_childrenFinset_iff hT o o u).mp (Finset.mem_toList.mp hu)).ne_root
        let e := Fintype.equivFin (hT.sector o u)
        let T' := (hT.sectorGraph o u).comap e.symm
        let hT' : T'.IsTree := (Iso.comap e.symm _).isTree_iff.mpr (hT.isTree_sectorGraph o u)
        let o' : Fin (Fintype.card (hT.sector o u)) := e (hT.sectorRoot o u)
        have hlt : Fintype.card (hT.sector o u) < n := by
          simpa [Fintype.card_fin] using hT.sectorGraph_card_lt hne
        (finTreeToPlaneAux m (Fintype.card (hT.sector o u)) T' hT' o' (by omega)).size =
          Fintype.card (hT.sector o u) := by
      intro u hu
      exact (ih _ _ _ _ _).1
    constructor
    · rw [hdef, PlaneTree.size_node, List.map_map]
      have hmap_eq : (cs.attach.map (PlaneTree.size ∘ fun x : {u // u ∈ cs} ↦
          let hne : x.1 ≠ o :=
            ((mem_childrenFinset_iff hT o o x.1).mp (Finset.mem_toList.mp x.2)).ne_root
          let e := Fintype.equivFin (hT.sector o x.1)
          let T' := (hT.sectorGraph o x.1).comap e.symm
          let hT' : T'.IsTree :=
            (Iso.comap e.symm _).isTree_iff.mpr (hT.isTree_sectorGraph o x.1)
          let o' : Fin (Fintype.card (hT.sector o x.1)) := e (hT.sectorRoot o x.1)
          have hlt : Fintype.card (hT.sector o x.1) < n := by
            simpa [Fintype.card_fin] using hT.sectorGraph_card_lt hne
          finTreeToPlaneAux m (Fintype.card (hT.sector o x.1)) T' hT' o' (by omega))) =
          cs.map (fun u ↦ Fintype.card (hT.sector o u)) := by
        rw [← List.attach_map_val (l := cs)]
        exact List.map_congr_left fun ⟨u, hu⟩ _ ↦ hchild_size u hu
      rw [hmap_eq]
      have hsum_eq : (cs.map (fun u ↦ Fintype.card (hT.sector o u))).sum =
          ∑ u ∈ childrenFinset hT o o, Fintype.card (hT.sector o u) := by
        change (Multiset.map (fun u ↦ Fintype.card (hT.sector o u)) (cs : Multiset (Fin n))).sum = _
        rw [show (cs : Multiset (Fin n)) = (childrenFinset hT o o).val from Finset.coe_toList _]
        rfl
      rw [hsum_eq]
      have hcard_sigma := Fintype.card_congr (hT.sigmaChildrenSectorEquiv o o)
      rw [Fintype.card_sigma] at hcard_sigma
      have hsum_coe : ∑ u ∈ childrenFinset hT o o, Fintype.card (hT.sector o u) =
          ∑ c : hT.children o o, Fintype.card (hT.sector o c.1) := by
        refine Finset.sum_bij (fun u hu ↦ ⟨u, (hT.mem_children_iff).mpr
          ((mem_childrenFinset_iff ..).mp hu)⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun c _ ↦ ⟨c.1, (mem_childrenFinset_iff ..).mpr ((hT.mem_children_iff).mp c.2), rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hsum_coe, hcard_sigma]
      have hcard_ne : Fintype.card {v : Fin n // v ∈ hT.sector o o ∧ v ≠ o} = n - 1 := by
        have hsec : ∀ v : Fin n, (v ∈ hT.sector o o ∧ v ≠ o) ↔ v ≠ o := fun v ↦ by
          simp
        have h1 : Fintype.card {v : Fin n // v ∈ hT.sector o o ∧ v ≠ o} =
            Fintype.card {v : Fin n // v ≠ o} :=
          Fintype.card_congr (Equiv.subtypeEquivRight hsec)
        rw [h1, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      have hpos : 0 < n := Nat.zero_lt_of_lt o.isLt
      omega
    · intro m₂ n₂ T₂ hT₂ o₂ hnm₂ heq
      cases m₂ with
      | zero =>
        have : 0 < n₂ := Nat.zero_lt_of_lt o₂.isLt
        omega
      | succ m₂ =>
        rw [isRootedTreeIso_iff_children_multiset, childSubtreeClasses_eq_map,
          childSubtreeClasses_eq_map]
        let cs₂ : List (Fin n₂) := (childrenFinset hT₂ o₂ o₂).toList
        have hlist_eq :
            (cs.attach.map fun ⟨u, hu⟩ ↦
              let hne : u ≠ o :=
                ((mem_childrenFinset_iff hT o o u).mp (Finset.mem_toList.mp hu)).ne_root
              let e := Fintype.equivFin (hT.sector o u)
              let T' := (hT.sectorGraph o u).comap e.symm
              let hT' : T'.IsTree :=
                (Iso.comap e.symm _).isTree_iff.mpr (hT.isTree_sectorGraph o u)
              let o' : Fin (Fintype.card (hT.sector o u)) := e (hT.sectorRoot o u)
              have hlt : Fintype.card (hT.sector o u) < n := by
                simpa [Fintype.card_fin] using hT.sectorGraph_card_lt hne
              finTreeToPlaneAux m (Fintype.card (hT.sector o u)) T' hT' o' (by omega)) =
            (cs₂.attach.map fun ⟨v, hv⟩ ↦
              let hne : v ≠ o₂ :=
                ((mem_childrenFinset_iff hT₂ o₂ o₂ v).mp (Finset.mem_toList.mp hv)).ne_root
              let e := Fintype.equivFin (hT₂.sector o₂ v)
              let T' := (hT₂.sectorGraph o₂ v).comap e.symm
              let hT' : T'.IsTree :=
                (Iso.comap e.symm _).isTree_iff.mpr (hT₂.isTree_sectorGraph o₂ v)
              let o' : Fin (Fintype.card (hT₂.sector o₂ v)) := e (hT₂.sectorRoot o₂ v)
              have hlt : Fintype.card (hT₂.sector o₂ v) < n₂ := by
                simpa [Fintype.card_fin] using hT₂.sectorGraph_card_lt hne
              finTreeToPlaneAux m₂ (Fintype.card (hT₂.sector o₂ v)) T' hT' o' (by omega)) :=
          PlaneTree.node.inj heq
        have hlen : cs.length = cs₂.length := by
          have := congrArg List.length hlist_eq
          simpa using this
        have hget : ∀ (i : ℕ) (hi₁ : i < cs.length) (hi₂ : i < cs₂.length),
            subtreeClass hT o cs[i] = subtreeClass hT₂ o₂ cs₂[i] := by
          intro i hi₁ hi₂
          have hgi := congrArg (fun l ↦ l[i]?) hlist_eq
          simp only [List.getElem?_map, List.getElem?_attach,
            List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] at hgi
          have hpt := Option.some.inj (by simpa using hgi)
          have hiso_fin := (ih _ _ _ _ _).2 _ _ _ _ _ _ hpt
          -- Bridge back from `comap e.symm` on `Fin (card sector)` to `sectorGraph`:
          let u := cs[i]
          let v := cs₂[i]
          let e₁ := Fintype.equivFin (hT.sector o u)
          let e₂ := Fintype.equivFin (hT₂.sector o₂ v)
          have iso₁ : TreeRootedIso
              ((Iso.comap e₁.symm _).isTree_iff.mpr (hT.isTree_sectorGraph o u))
              (e₁ (hT.sectorRoot o u)) (hT.isTree_sectorGraph o u) (hT.sectorRoot o u) :=
            ⟨Iso.comap e₁.symm _, e₁.symm_apply_apply _⟩
          have iso₂ : TreeRootedIso
              ((Iso.comap e₂.symm _).isTree_iff.mpr (hT₂.isTree_sectorGraph o₂ v))
              (e₂ (hT₂.sectorRoot o₂ v)) (hT₂.isTree_sectorGraph o₂ v) (hT₂.sectorRoot o₂ v) :=
            ⟨Iso.comap e₂.symm _, e₂.symm_apply_apply _⟩
          rw [subtreeClass_eq_sector, subtreeClass_eq_sector, toFinTreeClass_eq_iff,
            isRootedTreeIso_iff_nonempty]
          rw [isRootedTreeIso_iff_nonempty] at hiso_fin
          exact hiso_fin.elim fun e ↦ ⟨(iso₁.symm.trans e).trans iso₂⟩
        have hmap_list : cs.map (subtreeClass hT o) = cs₂.map (subtreeClass hT₂ o₂) := by
          refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
          simp only [List.getElem_map]
          exact hget i (by simpa using hi₁) (by simpa using hi₂)
        have h1 : (childrenFinset hT o o).val.map (subtreeClass hT o) =
            (cs.map (subtreeClass hT o) : Multiset FinTreeClass) := by
          rw [← Finset.coe_toList (childrenFinset hT o o)]; rfl
        have h2 : (childrenFinset hT₂ o₂ o₂).val.map (subtreeClass hT₂ o₂) =
            (cs₂.map (subtreeClass hT₂ o₂) : Multiset FinTreeClass) := by
          rw [← Finset.coe_toList (childrenFinset hT₂ o₂ o₂)]; rfl
        rw [h1, h2, hmap_list]

private noncomputable def finTreeClassSizeEncode (n : ℕ) :
    {c : FinTreeClass // c.size = n} → (Fin (2 * (n - 1)) → Bool) := fun ⟨c, hc⟩ ↦
  let hrep := c.exists_rep
  let n' := hrep.choose
  let T := hrep.choose_spec.choose
  let hT := hrep.choose_spec.choose_spec.choose
  let o := hrep.choose_spec.choose_spec.choose_spec.choose
  have heq : toFinTreeClass hT o = c := hrep.choose_spec.choose_spec.choose_spec.choose_spec
  have hn' : n' = n := by
    have := congrArg FinTreeClass.size heq
    simpa [FinTreeClass.size_toFinTreeClass, Nat.card_eq_fintype_card, hc] using this
  let pt := finTreeToPlaneAux n' n' T hT o le_rfl
  have hlen : pt.encode.length = 2 * (n - 1) := by
    rw [PlaneTree.length_encode, (finTreeToPlaneAux_spec n' n' T hT o le_rfl).1, hn']
  fun i ↦ pt.encode[i.1]'(by omega)

private theorem finTreeClassSizeEncode_injective (n : ℕ) :
    Function.Injective (finTreeClassSizeEncode n) := by
  intro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hfeq
  apply Subtype.ext
  dsimp only
  set hrep₁ := c₁.exists_rep
  set n₁ := hrep₁.choose
  set T₁ := hrep₁.choose_spec.choose
  set hT₁ := hrep₁.choose_spec.choose_spec.choose
  set o₁ := hrep₁.choose_spec.choose_spec.choose_spec.choose
  have heq₁ : toFinTreeClass hT₁ o₁ = c₁ :=
    hrep₁.choose_spec.choose_spec.choose_spec.choose_spec
  have hn₁ : n₁ = n := by
    have := congrArg FinTreeClass.size heq₁
    simpa [FinTreeClass.size_toFinTreeClass, Nat.card_eq_fintype_card, hc₁] using this
  set hrep₂ := c₂.exists_rep
  set n₂ := hrep₂.choose
  set T₂ := hrep₂.choose_spec.choose
  set hT₂ := hrep₂.choose_spec.choose_spec.choose
  set o₂ := hrep₂.choose_spec.choose_spec.choose_spec.choose
  have heq₂ : toFinTreeClass hT₂ o₂ = c₂ :=
    hrep₂.choose_spec.choose_spec.choose_spec.choose_spec
  have hn₂ : n₂ = n := by
    have := congrArg FinTreeClass.size heq₂
    simpa [FinTreeClass.size_toFinTreeClass, Nat.card_eq_fintype_card, hc₂] using this
  set pt₁ := finTreeToPlaneAux n₁ n₁ T₁ hT₁ o₁ le_rfl
  set pt₂ := finTreeToPlaneAux n₂ n₂ T₂ hT₂ o₂ le_rfl
  have hlen₁ : pt₁.encode.length = 2 * (n - 1) := by
    rw [PlaneTree.length_encode, (finTreeToPlaneAux_spec n₁ n₁ T₁ hT₁ o₁ le_rfl).1, hn₁]
  have hlen₂ : pt₂.encode.length = 2 * (n - 1) := by
    rw [PlaneTree.length_encode, (finTreeToPlaneAux_spec n₂ n₂ T₂ hT₂ o₂ le_rfl).1, hn₂]
  have henc : pt₁.encode = pt₂.encode := by
    refine List.ext_getElem (hlen₁.trans hlen₂.symm) fun i hi₁ hi₂ ↦ ?_
    exact congrFun hfeq ⟨i, by omega⟩
  have hpt : pt₁ = pt₂ := PlaneTree.encode_injective henc
  have hiso := (finTreeToPlaneAux_spec n₁ n₁ T₁ hT₁ o₁ le_rfl).2 n₂ n₂ T₂ hT₂ o₂ le_rfl hpt
  rw [← heq₁, ← heq₂, toFinTreeClass_eq_iff]
  exact hiso

/-- For each `n : ℕ`, the subtype `{c : FinTreeClass // c.size = n}` of unlabeled rooted trees
of size `n` is finite, with cardinality at most `4 ^ (n - 1)` for `n ≥ 1`. -/
theorem finite_finTreeClass_size (n : ℕ) : Finite {c : FinTreeClass // c.size = n} :=
  Finite.of_injective (finTreeClassSizeEncode n) (finTreeClassSizeEncode_injective n)

/-- Number `a_n` of non-isomorphic unlabeled rooted trees of size `n` (OEIS A000081,
`main.tex:720`). -/
noncomputable def unlabeledTreeCount (n : ℕ) : ℕ :=
  Nat.card {c : FinTreeClass // c.size = n}

/-- Elementary exponential upper bound `a_n ≤ 4 ^ (n - 1)` for every `n : ℕ`, proved directly
from the injective Euler-tour Dyck encoding into `{false, true}^{2(n-1)}`. -/
theorem unlabeledTreeCount_le_four_pow (n : ℕ) :
    unlabeledTreeCount n ≤ 4 ^ (n - 1) := by
  have hle := Nat.card_le_card_of_injective (finTreeClassSizeEncode n)
    (finTreeClassSizeEncode_injective n)
  rw [unlabeledTreeCount]
  calc Nat.card {c : FinTreeClass // c.size = n}
      ≤ Nat.card (Fin (2 * (n - 1)) → Bool) := hle
    _ = 2 ^ (2 * (n - 1)) := by simp [Nat.card_eq_fintype_card]
    _ = 4 ^ (n - 1) := by rw [pow_mul]; norm_num

/-- `a_0 = 0` (every rooted tree has at least one vertex). -/
@[simp]
theorem unlabeledTreeCount_zero : unlabeledTreeCount 0 = 0 := by
  have hemp : IsEmpty {c : FinTreeClass // c.size = 0} :=
    ⟨fun ⟨c, hc⟩ ↦ by have := c.size_pos; omega⟩
  simp [unlabeledTreeCount]

/-- For every `n ≥ 1`, there is at least one rooted tree of size `n` (the `(n - 1)`-leaf star),
so `1 ≤ a_n`. -/
theorem one_le_unlabeledTreeCount {n : ℕ} (hn : 1 ≤ n) : 1 ≤ unlabeledTreeCount n := by
  have : Finite {c : FinTreeClass // c.size = n} := finite_finTreeClass_size n
  have hne : Nonempty {c : FinTreeClass // c.size = n} :=
    ⟨⟨toFinTreeClass (isTree_starRootedGraph (n - 1)) none, by
      rw [FinTreeClass.size_toFinTreeClass_fintype]; simp; omega⟩⟩
  exact Nat.card_pos

/-- `a_1 = 1` (unique 1-node tree, Table 1, `main.tex:729`). -/
@[simp]
theorem unlabeledTreeCount_one : unlabeledTreeCount 1 = 1 := by
  have hle := unlabeledTreeCount_le_four_pow 1
  have hge := one_le_unlabeledTreeCount (n := 1) le_rfl
  norm_num at hle
  omega

/-- `a_2 = 1` (unique 2-node tree, Table 1, `main.tex:729`). -/
@[simp]
theorem unlabeledTreeCount_two : unlabeledTreeCount 2 = 1 := by
  have hfin : Finite {c : FinTreeClass // c.size = 2} := finite_finTreeClass_size 2
  have hsub : Subsingleton {c : FinTreeClass // c.size = 2} := by
    refine ⟨fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦ Subtype.ext ?_⟩
    obtain ⟨n₁, T₁, hT₁, o₁, rfl⟩ := c₁.exists_rep
    obtain ⟨n₂, T₂, hT₂, o₂, rfl⟩ := c₂.exists_rep
    have hn₁ : n₁ = 2 := by
      simpa [FinTreeClass.size_toFinTreeClass, Nat.card_eq_fintype_card] using hc₁
    have hn₂ : n₂ = 2 := by
      simpa [FinTreeClass.size_toFinTreeClass, Nat.card_eq_fintype_card] using hc₂
    subst hn₁ hn₂
    rw [toFinTreeClass_eq_iff, isRootedTreeIso_iff_nonempty]
    have hadj_fin2 : ∀ {G : SimpleGraph (Fin 2)}, G.IsTree → ∀ u v : Fin 2, G.Adj u v ↔ u ≠ v := by
      intro G hG u v
      constructor
      · exact G.ne_of_adj
      · intro hne
        obtain ⟨p, hp, _⟩ := hG.existsUnique_path u v
        have hpl : p.length = 1 := by
          have hle2 : p.support.length ≤ 2 := by
            simpa using hp.support_nodup.length_le_card
          have hlen_sup : p.support.length = p.length + 1 := Walk.length_support p
          have hpos : 0 < p.length := by
            cases p with
            | nil => exact absurd rfl hne
            | cons _ _ => exact Nat.succ_pos _
          omega
        cases p with
        | nil => simp at hpl
        | cons hadj tl =>
          cases tl with
          | nil => exact hadj
          | cons _ _ => simp at hpl
    have hadj₁ := hadj_fin2 hT₁
    have hadj₂ := hadj_fin2 hT₂
    let φ : Fin 2 ≃ Fin 2 := if o₁ = o₂ then Equiv.refl _ else Equiv.swap 0 1
    have hφroot : φ o₁ = o₂ := by
      dsimp only [φ]
      split_ifs with h
      · exact h
      · fin_cases o₁ <;> fin_cases o₂ <;> simp_all
    refine ⟨⟨⟨φ, fun {a b} ↦ ?_⟩, hφroot⟩⟩
    rw [hadj₁, hadj₂, φ.injective.ne_iff]
  have hge := one_le_unlabeledTreeCount (n := 2) (by omega)
  have hle : unlabeledTreeCount 2 ≤ 1 := by
    let _ : Fintype {c : FinTreeClass // c.size = 2} := Fintype.ofFinite _
    rw [unlabeledTreeCount, Nat.card_eq_fintype_card]
    exact Fintype.card_le_one_iff_subsingleton.mpr hsub
  omega

/-- Cumulative count `b_n = ∑_{i=1}^n a_i` of non-isomorphic rooted trees of size at most `n`
(OEIS A087803, `main.tex:720`). -/
noncomputable def cumulTreeCount (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 n, unlabeledTreeCount i

/-- Semantic API lemma: `cumulTreeCount n = ∑ i ∈ Finset.Icc 1 n, unlabeledTreeCount i`. -/
theorem cumulTreeCount_eq_sum (n : ℕ) :
    cumulTreeCount n = ∑ i ∈ Finset.Icc 1 n, unlabeledTreeCount i := by rfl

/-- `b_0 = 0`. -/
@[simp]
theorem cumulTreeCount_zero : cumulTreeCount 0 = 0 := by
  simp [cumulTreeCount]

/-- Recurrence `b_{n+1} = b_n + a_{n+1}`. -/
theorem cumulTreeCount_succ (n : ℕ) :
    cumulTreeCount (n + 1) = cumulTreeCount n + unlabeledTreeCount (n + 1) := by
  unfold cumulTreeCount
  rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
  rw [Finset.sum_insert (by simp)]
  ring

/-- `b_n` is strictly increasing: `b_n < b_{n+1}` for all `n`. -/
theorem cumulTreeCount_strictMono : StrictMono cumulTreeCount :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [cumulTreeCount_succ]
    have := one_le_unlabeledTreeCount (n := n + 1) (by omega)
    omega

/-- `b_1 = 1` and `b_2 = 2` (Table 1, `main.tex:730`). -/
@[simp]
theorem cumulTreeCount_one : cumulTreeCount 1 = 1 := by
  rw [cumulTreeCount_succ, cumulTreeCount_zero, unlabeledTreeCount_one]

/-- `b_2 = 2` (Table 1, `main.tex:730`). -/
@[simp]
theorem cumulTreeCount_two : cumulTreeCount 2 = 2 := by
  rw [cumulTreeCount_succ, cumulTreeCount_one, unlabeledTreeCount_two]

/-- Elementary exponential upper bound `b_m < 4 ^ m` for every `m : ℕ`. -/
theorem cumulTreeCount_lt_four_pow (m : ℕ) : cumulTreeCount m < 4 ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [cumulTreeCount_succ]
    have ha := unlabeledTreeCount_le_four_pow (k + 1)
    simp only [Nat.add_sub_cancel] at ha
    have hpow : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
    omega

/-- `b_m` is at least `m` (since `a_i ≥ 1` for all `i ≥ 1`). -/
theorem le_cumulTreeCount (m : ℕ) : m ≤ cumulTreeCount m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [cumulTreeCount_succ]
    have := one_le_unlabeledTreeCount (n := k + 1) (by omega)
    omega

/-- Unique index `n` satisfying `b_n < k ≤ b_{n+1}` for `k ≥ 1` (`main.tex:720`). -/
theorem existsUnique_cumulTreeCount_bracket {k : ℕ} (hk : 1 ≤ k) :
    ∃! n : ℕ, cumulTreeCount n < k ∧ k ≤ cumulTreeCount (n + 1) := by
  have hex : ∃ m, k ≤ cumulTreeCount m := ⟨k, le_cumulTreeCount k⟩
  set m := Nat.find hex
  have hm_ge : k ≤ cumulTreeCount m := Nat.find_spec hex
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, cumulTreeCount_zero] at hm_ge
    omega
  refine ⟨m - 1, ⟨?_, ?_⟩, ?_⟩
  · have hlt : m - 1 < m := by omega
    exact lt_of_not_ge (Nat.find_min hex hlt)
  · rwa [Nat.sub_add_cancel hm_pos]
  · intro n ⟨hn1, hn2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : n + 1 ≤ m - 1 := by omega
      have := cumulTreeCount_strictMono.monotone hle
      have hmin : cumulTreeCount (m - 1) < k := lt_of_not_ge (Nat.find_min hex (by omega))
      omega
    · have hle : m ≤ n := by omega
      have := cumulTreeCount_strictMono.monotone hle
      omega

/-- Exact paper formula for `t_k` (`main.tex:721`): for `k ≥ 1`, letting `n` be the unique integer
with `b_n < k ≤ b_{n+1}`, `t_k = 1 + ∑_{i=1}^n i * a_i + (n + 1) * (k - b_n)`. -/
noncomputable def minNodesForWidth (k : ℕ) : ℕ :=
  if hk : 1 ≤ k then
    let n := (existsUnique_cumulTreeCount_bracket hk).choose
    1 + (∑ i ∈ Finset.Icc 1 n, i * unlabeledTreeCount i) + (n + 1) * (k - cumulTreeCount n)
  else 0

/-- Characterization of `minNodesForWidth k` whenever `b_n < k ≤ b_{n+1}`. -/
theorem minNodesForWidth_eq_of_bracket {k n : ℕ}
    (hlo : cumulTreeCount n < k) (hhi : k ≤ cumulTreeCount (n + 1)) :
    minNodesForWidth k =
      1 + (∑ i ∈ Finset.Icc 1 n, i * unlabeledTreeCount i) + (n + 1) * (k - cumulTreeCount n) := by
  have hk : 1 ≤ k := by omega
  unfold minNodesForWidth
  simp only [hk, ↓reduceDIte]
  have huniq := (existsUnique_cumulTreeCount_bracket hk).choose_spec.2 n ⟨hlo, hhi⟩
  rw [← huniq]

/-- `t_1 = 2` (Table 1, `main.tex:732`). -/
@[simp]
theorem minNodesForWidth_one : minNodesForWidth 1 = 2 := by
  rw [minNodesForWidth_eq_of_bracket (n := 0) (by simp) (by simp)]
  simp

/-- `t_2 = 4` (Table 1, `main.tex:732`). -/
@[simp]
theorem minNodesForWidth_two : minNodesForWidth 2 = 4 := by
  rw [minNodesForWidth_eq_of_bracket (n := 1) (by simp) (by simp)]
  simp

end PlaneTreeBound

/-! ### 2. Lemma 1 (`lemma:bound`, `main.tex:741-743`): Counterexample, Repair, and Tightness -/

section Lemma1

/-- **Counterexample to literal Lemma 1 (`lemma:bound`, `main.tex:741-743`)**:
For the 1-node tree `singleNodeTree`, `#T = 1` and `W(T) = 1`, whereas `t_1 = 2` (`main.tex:721`,
Table 1 `main.tex:732`), so `#T ≥ t_{W(T)}` fails at `#T = 1`. -/
theorem lemma_bound_counterexample_singleNode :
    Fintype.card (Option (Fin 0)) = 1 ∧
      treeWidth isTree_singleNodeTree none = 1 ∧
      minNodesForWidth (treeWidth isTree_singleNodeTree none) = 2 ∧
      ¬ (minNodesForWidth (treeWidth isTree_singleNodeTree none) ≤
        Fintype.card (Option (Fin 0))) := by
  have hw : treeWidth isTree_singleNodeTree none = 1 := treeWidth_starRootedGraph 0
  refine ⟨by simp, hw, by rw [hw, minNodesForWidth_one], ?_⟩
  rw [hw, minNodesForWidth_one]
  simp

/-- Greedy rearrangement inequality: for any finset `S` of `k ≥ 1` distinct `FinTreeClass`es,
`1 + ∑ c ∈ S, c.size ≥ t_k`. -/
private theorem minNodesForWidth_le_one_add_sum_size (S : Finset FinTreeClass)
    (hk : 1 ≤ S.card) :
    minNodesForWidth S.card ≤ 1 + ∑ c ∈ S, c.size := by
  classical
  obtain ⟨n, ⟨hlo, hhi⟩, _⟩ := existsUnique_cumulTreeCount_bracket hk
  rw [minNodesForWidth_eq_of_bracket hlo hhi]
  set M := max (n + 1) (S.sup FinTreeClass.size)
  let m : ℕ → ℕ := fun i ↦ (S.filter fun c ↦ c.size = i).card
  have hm_le_a : ∀ i : ℕ, m i ≤ unlabeledTreeCount i := by
    intro i
    have : Finite {c : FinTreeClass // c.size = i} := finite_finTreeClass_size i
    let f : {c // c ∈ S.filter fun c ↦ c.size = i} → {c : FinTreeClass // c.size = i} :=
      fun ⟨c, hc⟩ ↦ ⟨c, (Finset.mem_filter.mp hc).2⟩
    have hf : Function.Injective f := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
      Subtype.ext (congrArg (fun x : {c : FinTreeClass // c.size = i} ↦ x.1) h)
    have hcard := Nat.card_le_card_of_injective f hf
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hcard
    exact hcard
  have hsum_m : ∑ i ∈ Finset.Icc 1 M, m i = S.card := by
    have hpart : (Finset.Icc 1 M).biUnion (fun i ↦ S.filter fun c ↦ c.size = i) = S := by
      ext c
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hc, _⟩; exact hc
      · intro hc
        have hpos := c.size_pos
        have hle : c.size ≤ M := le_trans (Finset.le_sup hc) (le_max_right _ _)
        exact ⟨c.size, ⟨hpos, hle⟩, hc, rfl⟩
    have hdisj :
        Set.PairwiseDisjoint (↑(Finset.Icc 1 M)) (fun i ↦ S.filter fun c ↦ c.size = i) := by
      intro i₁ _ i₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro c hc₁ hc₂
      exact hne ((Finset.mem_filter.mp hc₁).2.symm.trans (Finset.mem_filter.mp hc₂).2)
    rw [← hpart, Finset.card_biUnion hdisj]
  have hsum_size : ∑ c ∈ S, c.size = ∑ i ∈ Finset.Icc 1 M, i * m i := by
    have hpart : (Finset.Icc 1 M).biUnion (fun i ↦ S.filter fun c ↦ c.size = i) = S := by
      ext c
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hc, _⟩; exact hc
      · intro hc
        exact ⟨c.size, ⟨c.size_pos, le_trans (Finset.le_sup hc) (le_max_right _ _)⟩, hc, rfl⟩
    have hdisj :
        Set.PairwiseDisjoint (↑(Finset.Icc 1 M)) (fun i ↦ S.filter fun c ↦ c.size = i) := by
      intro i₁ _ i₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro c hc₁ hc₂
      exact hne ((Finset.mem_filter.mp hc₁).2.symm.trans (Finset.mem_filter.mp hc₂).2)
    conv_lhs => rw [← hpart]
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc ∑ c ∈ S.filter fun c ↦ c.size = i, c.size
        = ∑ _c ∈ S.filter fun c ↦ c.size = i, i :=
          Finset.sum_congr rfl fun c hc ↦ (Finset.mem_filter.mp hc).2
      _ = i * m i := by simp [m, mul_comm]
  -- Split `Icc 1 M` into `Icc 1 n` and `Icc (n + 1) M`, working in `ℤ` for clean algebra!
  have hsplit : Finset.Icc 1 M = Finset.Icc 1 n ∪ Finset.Icc (n + 1) M := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj_split : Disjoint (Finset.Icc 1 n) (Finset.Icc (n + 1) M) := by
    rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hsum_m_split : (∑ i ∈ Finset.Icc 1 n, m i) + ∑ i ∈ Finset.Icc (n + 1) M, m i = S.card := by
    rw [← Finset.sum_union hdisj_split, ← hsplit, hsum_m]
  have hsum_sz_split :
      (∑ i ∈ Finset.Icc 1 n, i * m i) + ∑ i ∈ Finset.Icc (n + 1) M, i * m i =
        ∑ c ∈ S, c.size := by
    rw [← Finset.sum_union hdisj_split, ← hsplit, hsum_size]
  -- Now prove the rearrangement inequality in `ℤ`!
  suffices hZ :
      ((∑ i ∈ Finset.Icc 1 n, i * unlabeledTreeCount i : ℕ) : ℤ) +
        ((n + 1 : ℕ) : ℤ) * ((S.card - cumulTreeCount n : ℕ) : ℤ) ≤
      ((∑ c ∈ S, c.size : ℕ) : ℤ) by
    have hnat : (∑ i ∈ Finset.Icc 1 n, i * unlabeledTreeCount i) +
        (n + 1) * (S.card - cumulTreeCount n) ≤ ∑ c ∈ S, c.size := by exact_mod_cast hZ
    omega
  have h1_nonneg : (0 : ℤ) ≤ ∑ i ∈ Finset.Icc 1 n,
      (((n + 1 : ℤ) - (i : ℤ)) * ((unlabeledTreeCount i : ℤ) - (m i : ℤ))) := by
    refine Finset.sum_nonneg fun i hi ↦ ?_
    have hi_le : i ≤ n := (Finset.mem_Icc.mp hi).2
    have hma : (m i : ℤ) ≤ (unlabeledTreeCount i : ℤ) := Int.ofNat_le.mpr (hm_le_a i)
    exact mul_nonneg (by omega) (by omega)
  have h2_nonneg : (0 : ℤ) ≤ ∑ i ∈ Finset.Icc (n + 1) M,
      (((i : ℤ) - (n + 1 : ℤ)) * (m i : ℤ)) := by
    refine Finset.sum_nonneg fun i hi ↦ ?_
    have hi_ge : n + 1 ≤ i := (Finset.mem_Icc.mp hi).1
    exact mul_nonneg (by omega) (Int.natCast_nonneg _)
  have hid :
      ((∑ c ∈ S, c.size : ℕ) : ℤ) -
        (((∑ i ∈ Finset.Icc 1 n, i * unlabeledTreeCount i : ℕ) : ℤ) +
          ((n + 1 : ℕ) : ℤ) * ((S.card - cumulTreeCount n : ℕ) : ℤ)) =
      (∑ i ∈ Finset.Icc 1 n,
        (((n + 1 : ℤ) - (i : ℤ)) * ((unlabeledTreeCount i : ℤ) - (m i : ℤ)))) +
      (∑ i ∈ Finset.Icc (n + 1) M, (((i : ℤ) - (n + 1 : ℤ)) * (m i : ℤ))) := by
    have hsub : ((S.card - cumulTreeCount n : ℕ) : ℤ) =
        (S.card : ℤ) - (cumulTreeCount n : ℤ) := Int.ofNat_sub hlo.le
    have hcardZ : (S.card : ℤ) = (∑ i ∈ Finset.Icc 1 n, (m i : ℤ)) +
        ∑ i ∈ Finset.Icc (n + 1) M, (m i : ℤ) := by exact_mod_cast hsum_m_split.symm
    have hszZ : ((∑ c ∈ S, c.size : ℕ) : ℤ) =
        (∑ i ∈ Finset.Icc 1 n, (i : ℤ) * (m i : ℤ)) +
        ∑ i ∈ Finset.Icc (n + 1) M, (i : ℤ) * (m i : ℤ) := by exact_mod_cast hsum_sz_split.symm
    have hbZ : (cumulTreeCount n : ℤ) = ∑ i ∈ Finset.Icc 1 n, (unlabeledTreeCount i : ℤ) := by
      unfold cumulTreeCount; push_cast; rfl
    have hiaZ : ((∑ i ∈ Finset.Icc 1 n, i * unlabeledTreeCount i : ℕ) : ℤ) =
        ∑ i ∈ Finset.Icc 1 n, (i : ℤ) * (unlabeledTreeCount i : ℤ) := by push_cast; rfl
    rw [hsub, hcardZ, hszZ, hbZ, hiaZ]
    have hsum1 : ∑ i ∈ Finset.Icc 1 n,
          (((n + 1 : ℤ) - (i : ℤ)) * ((unlabeledTreeCount i : ℤ) - (m i : ℤ))) =
        ((n + 1 : ℤ) * ∑ i ∈ Finset.Icc 1 n, (unlabeledTreeCount i : ℤ)) -
        ((n + 1 : ℤ) * ∑ i ∈ Finset.Icc 1 n, (m i : ℤ)) -
        (∑ i ∈ Finset.Icc 1 n, (i : ℤ) * (unlabeledTreeCount i : ℤ)) +
        (∑ i ∈ Finset.Icc 1 n, (i : ℤ) * (m i : ℤ)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hsum2 : ∑ i ∈ Finset.Icc (n + 1) M, (((i : ℤ) - (n + 1 : ℤ)) * (m i : ℤ)) =
        (∑ i ∈ Finset.Icc (n + 1) M, (i : ℤ) * (m i : ℤ)) -
        ((n + 1 : ℤ) * ∑ i ∈ Finset.Icc (n + 1) M, (m i : ℤ)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsum1, hsum2]
    push_cast
    ring
  linarith

/-- **Sharp Repair of Lemma 1 (`lemma:bound`, `main.tex:741-743`)**:
For every finite rooted tree `(T, o)` with `2 ≤ #T`, `#T ≥ t_{W(T)}`. -/
theorem lemma_bound_of_two_le_card {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) (h2 : 2 ≤ Fintype.card V) :
    minNodesForWidth (treeWidth hT o) ≤ Fintype.card V := by
  classical
  rcases eq_or_lt_of_le (one_le_treeWidth hT o) with h1 | hgt
  · rw [← h1, minNodesForWidth_one]
    exact h2
  · obtain ⟨d, hd_le, hd_eq⟩ := exists_level_card_eq_treeWidth hT o
    have hd_lt : d < treeDepth hT o := by
      by_contra hge
      have hdeq : d = treeDepth hT o := by omega
      rw [hdeq] at hd_eq
      have hcard1 : (levelClasses hT o (treeDepth hT o)).card = 1 :=
        card_levelClasses_treeDepth hT o
      omega
    set S := levelClasses hT o d
    have hrep : ∀ c ∈ S, ∃ u ∈ levelSet hT o d, subtreeClass hT o u = c := fun c hc ↦
      (mem_levelClasses_iff hT o d c).mp hc
    let rep : FinTreeClass → V := fun c ↦
      if hc : c ∈ S then (hrep c hc).choose else o
    have hrep_lvl : ∀ c ∈ S, rep c ∈ levelSet hT o d := fun c hc ↦ by
      simp only [rep, hc, ↓reduceDIte]; exact (hrep c hc).choose_spec.1
    have hrep_cls : ∀ c ∈ S, subtreeClass hT o (rep c) = c := fun c hc ↦ by
      simp only [rep, hc, ↓reduceDIte]; exact (hrep c hc).choose_spec.2
    have hrep_inj : Set.InjOn rep (S : Set FinTreeClass) := by
      intro c₁ hc₁ c₂ hc₂ heq
      rw [← hrep_cls c₁ hc₁, ← hrep_cls c₂ hc₂, heq]
    let secFin : FinTreeClass → Finset V := fun c ↦
      Finset.univ.filter (fun v ↦ v ∈ hT.sector o (rep c))
    have hdisj : Set.PairwiseDisjoint (S : Set FinTreeClass) secFin := by
      intro c₁ hc₁ c₂ hc₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro v hv₁ hv₂
      have h1 : v ∈ hT.sector o (rep c₁) := (Finset.mem_filter.mp hv₁).2
      have h2' : v ∈ hT.sector o (rep c₂) := (Finset.mem_filter.mp hv₂).2
      have hlvl : nodeLevel hT o (rep c₁) = nodeLevel hT o (rep c₂) := by
        rw [(mem_levelSet_iff ..).mp (hrep_lvl c₁ hc₁),
          (mem_levelSet_iff ..).mp (hrep_lvl c₂ hc₂)]
      have hne_rep : rep c₁ ≠ rep c₂ := fun h ↦ hne (hrep_inj hc₁ hc₂ h)
      exact Set.disjoint_left.mp (disjoint_sector_of_same_level hT o hlvl hne_rep) h1 h2'
    have hroot_not : o ∉ S.biUnion secFin := by
      simp only [Finset.mem_biUnion, secFin, Finset.mem_filter, Finset.mem_univ, true_and,
        not_exists, not_and]
      intro c hc
      have hlt : nodeLevel hT o (rep c) < treeDepth hT o := by
        rw [(mem_levelSet_iff ..).mp (hrep_lvl c hc)]; exact hd_lt
      exact root_notMem_sector_of_nodeLevel_lt hT o hlt
    have hcard_union : 1 + ∑ c ∈ S, (secFin c).card ≤ Fintype.card V := by
      have hle := Finset.card_le_univ (insert o (S.biUnion secFin))
      rw [Finset.card_insert_of_notMem hroot_not, Finset.card_biUnion hdisj] at hle
      omega
    have hsec_card : ∀ c ∈ S, (secFin c).card = c.size := by
      intro c hc
      conv_rhs => rw [← hrep_cls c hc]
      rw [subtreeClass_eq_sector, FinTreeClass.size_toFinTreeClass, Nat.card_eq_fintype_card]
      exact (Fintype.card_subtype (fun v ↦ v ∈ hT.sector o (rep c))).symm
    have hsum_eq : ∑ c ∈ S, (secFin c).card = ∑ c ∈ S, c.size :=
      Finset.sum_congr rfl hsec_card
    have hgreed := minNodesForWidth_le_one_add_sum_size S (by omega)
    rw [hd_eq] at hgreed
    omega

/-- Universal bound valid for ALL finite rooted trees (including the 1-node tree):
`t_{W(T)} ≤ #T + 1`. -/
theorem lemma_bound_add_one {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) :
    minNodesForWidth (treeWidth hT o) ≤ Fintype.card V + 1 := by
  rcases lt_or_ge (Fintype.card V) 2 with hlt | hge
  · have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨o⟩
    have h1 : Fintype.card V = 1 := by omega
    have hw1 : treeWidth hT o = 1 :=
      le_antisymm ((treeWidth_le_card hT o).trans h1.le) (one_le_treeWidth hT o)
    rw [hw1, minNodesForWidth_one, h1]
  · exact (lemma_bound_of_two_le_card hT o hge).trans (Nat.le_succ _)

/-- Gluing a family of `k` finite rooted trees `(T_i, o_i)` under a common new root `none`
(`main.tex:645-649`). -/
def glueTrees {k : ℕ} (n : Fin k → ℕ) (T : ∀ i : Fin k, SimpleGraph (Fin (n i)))
    (o : ∀ i : Fin k, Fin (n i)) : SimpleGraph (Option (Σ i : Fin k, Fin (n i))) where
  Adj u v :=
    match u, v with
    | none, some ⟨i, x⟩ => x = o i
    | some ⟨i, x⟩, none => x = o i
    | some ⟨i, x⟩, some ⟨j, y⟩ => ∃ h : i = j, (T j).Adj (h ▸ x) y
    | none, none => False
  symm := ⟨fun u v h ↦ by
    cases u with
    | none => cases v with | none => exact h | some _ => exact h
    | some p =>
      cases v with
      | none => exact h
      | some q =>
        rcases p with ⟨i, x⟩; rcases q with ⟨j, y⟩
        rcases h with ⟨rfl, hadj⟩
        exact ⟨rfl, hadj.symm⟩⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | none => exact h
    | some p =>
      rcases p with ⟨i, x⟩
      rcases h with ⟨_, hadj⟩
      exact (T i).loopless.irrefl x hadj⟩

private def glueTreesHom {k : ℕ} (n : Fin k → ℕ)
    (T : ∀ i : Fin k, SimpleGraph (Fin (n i))) (o : ∀ i : Fin k, Fin (n i)) (i : Fin k) :
    T i →g glueTrees n T o where
  toFun y := some ⟨i, y⟩
  map_rel' hadj := ⟨rfl, hadj⟩

private theorem mem_support_map_glueTreesHom {k : ℕ} {n : Fin k → ℕ}
    {T : ∀ i : Fin k, SimpleGraph (Fin (n i))} {o : ∀ i : Fin k, Fin (n i)} {i : Fin k}
    {a b : Fin (n i)} (p : (T i).Walk a b) {w : Option (Σ j : Fin k, Fin (n j))}
    (hw : w ∈ (p.map (glueTreesHom n T o i)).support) :
    ∃ z : Fin (n i), w = some ⟨i, z⟩ := by
  induction p with
  | nil =>
    simp only [Walk.map_nil, Walk.support_nil, List.mem_singleton] at hw
    exact ⟨_, hw⟩
  | @cons u v _ _ rest ih =>
    simp only [Walk.map_cons, Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hrest
    · exact ⟨u, rfl⟩
    · exact ih hrest

private theorem isTree_glueTrees {k : ℕ} (n : Fin k → ℕ)
    (T : ∀ i : Fin k, SimpleGraph (Fin (n i))) (hT : ∀ i, (T i).IsTree)
    (o : ∀ i : Fin k, Fin (n i)) : (glueTrees n T o).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hconn : (glueTrees n T o).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have h0 : ∀ w, (glueTrees n T o).Reachable none w := by
      rintro (_ | ⟨i, x⟩)
      · exact Reachable.refl none
      · have h1 : (glueTrees n T o).Adj none (some ⟨i, o i⟩) := rfl
        have h2 : (glueTrees n T o).Reachable (some ⟨i, o i⟩) (some ⟨i, x⟩) := by
          obtain ⟨p⟩ := (hT i).connected (o i) x
          exact ⟨p.map (glueTreesHom n T o i)⟩
        exact h1.reachable.trans h2
    exact (h0 u).symm.trans (h0 v)
  refine ⟨hconn, ?_⟩
  -- Count edges: `k` root edges + `∑ i, (n i - 1)` internal edges = `∑ i, n i = #V - 1`.
  let mkV : ∀ i : Fin k, Fin (n i) → Option (Σ j : Fin k, Fin (n j)) :=
    fun i x ↦ some ⟨i, x⟩
  let eRoot : Fin k ↪ (glueTrees n T o).edgeSet :=
    ⟨fun i ↦ ⟨s(none, mkV i (o i)), rfl⟩, fun i j h ↦ by
      have hsym : s(none, mkV i (o i)) = s(none, mkV j (o j)) :=
        congrArg Subtype.val h
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact congrArg Sigma.fst (Option.some.inj h2)
      · simp [mkV] at h1⟩
  let eInt : (Σ i : Fin k, (T i).edgeSet) ↪ (glueTrees n T o).edgeSet :=
    ⟨fun ⟨i, ⟨e, he⟩⟩ ↦ ⟨e.map (mkV i), by
      induction e using Sym2.ind with
      | _ x y => exact ⟨rfl, he⟩⟩, fun ⟨i, ⟨e₁, _⟩⟩ ⟨j, ⟨e₂, _⟩⟩ h ↦ by
      have hval := congrArg Subtype.val h
      induction e₁ using Sym2.ind with
      | _ x₁ y₁ =>
        induction e₂ using Sym2.ind with
        | _ x₂ y₂ =>
          change s(mkV i x₁, mkV i y₁) = s(mkV j x₂, mkV j y₂) at hval
          rw [Sym2.eq_iff] at hval
          rcases hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have h1' := Option.some.inj h1
            have h2' := Option.some.inj h2
            obtain rfl : i = j := congrArg Sigma.fst h1'
            have hx : x₁ = x₂ := eq_of_heq (Sigma.mk.inj h1').2
            have hy : y₁ = y₂ := eq_of_heq (Sigma.mk.inj h2').2
            subst hx hy; rfl
          · have h1' := Option.some.inj h1
            have h2' := Option.some.inj h2
            obtain rfl : i = j := congrArg Sigma.fst h1'
            have hx : x₁ = y₂ := eq_of_heq (Sigma.mk.inj h1').2
            have hy : y₁ = x₂ := eq_of_heq (Sigma.mk.inj h2').2
            subst hx hy
            congr 1
            apply Subtype.ext
            exact Sym2.eq_swap⟩
  let eAll : (Fin k ⊕ Σ i : Fin k, (T i).edgeSet) ≃ (glueTrees n T o).edgeSet :=
    Equiv.ofBijective (Sum.elim eRoot eInt)
      ⟨by
        rintro (i | ⟨i, ⟨e₁, he₁⟩⟩) (j | ⟨j, ⟨e₂, he₂⟩⟩) h
        · exact congrArg Sum.inl (eRoot.injective h)
        · exfalso
          have hval := congrArg Subtype.val h
          induction e₂ using Sym2.ind with
          | _ x y =>
            change s(none, mkV i (o i)) = s(mkV j x, mkV j y) at hval
            rw [Sym2.eq_iff] at hval
            rcases hval with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [mkV] at h1
        · exfalso
          have hval := congrArg Subtype.val h
          induction e₁ using Sym2.ind with
          | _ x y =>
            change s(mkV i x, mkV i y) = s(none, mkV j (o j)) at hval
            rw [Sym2.eq_iff] at hval
            rcases hval with ⟨h1, _⟩ | ⟨_, h2⟩
            · simp [mkV] at h1
            · simp [mkV] at h2
        · exact congrArg Sum.inr (eInt.injective h),
      by
        rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ u v =>
          cases u with
          | none =>
            cases v with
            | none => exact False.elim he
            | some q =>
              rcases q with ⟨i, x⟩
              have hx : x = o i := he
              subst hx
              exact ⟨Sum.inl i, Subtype.ext rfl⟩
          | some p =>
            rcases p with ⟨i, x⟩
            cases v with
            | none =>
              have hx : x = o i := he
              subst hx
              exact ⟨Sum.inl i, Subtype.ext Sym2.eq_swap⟩
            | some q =>
              rcases q with ⟨j, y⟩
              rcases he with ⟨rfl, hadj⟩
              exact ⟨Sum.inr ⟨i, ⟨s(x, y), hadj⟩⟩, Subtype.ext rfl⟩⟩
  have hcardE : Nat.card (glueTrees n T o).edgeSet =
      k + ∑ i : Fin k, Nat.card (T i).edgeSet := by
    rw [← Nat.card_congr eAll, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_sigma]
    simp [Nat.card_eq_fintype_card]
  have hcardTi : ∀ i : Fin k, Nat.card (T i).edgeSet + 1 = n i := fun i ↦ by
    have := (SimpleGraph.isTree_iff_connected_and_card.mp (hT i)).2
    simpa [Nat.card_eq_fintype_card] using this
  have hsum_eq : (∑ i : Fin k, Nat.card (T i).edgeSet) + k = ∑ i : Fin k, n i := by
    calc (∑ i : Fin k, Nat.card (T i).edgeSet) + k
        = ∑ i : Fin k, (Nat.card (T i).edgeSet + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
      _ = ∑ i : Fin k, n i := Finset.sum_congr rfl fun i _ ↦ hcardTi i
  have hcardV : Nat.card (Option (Σ i : Fin k, Fin (n i))) = (∑ i : Fin k, n i) + 1 := by
    simp [Nat.card_eq_fintype_card, Fintype.card_sigma]
  omega

private theorem glueTrees_treeWidth_eq {k n : ℕ} (hk : 1 ≤ k)
    (S S_le : Finset FinTreeClass) (hS_card : S.card = k)
    (hS_le_card : S_le.card ≤ k) (hS_le_mem : ∀ c : FinTreeClass, c ∈ S_le ↔ c.size ≤ n)
    (hS_max : ∀ c ∈ S, c.size ≤ n + 1)
    (eS : Fin k ≃ S)
    (sz : Fin k → ℕ) (Ti : ∀ i : Fin k, SimpleGraph (Fin (sz i)))
    (hTi : ∀ i : Fin k, (Ti i).IsTree) (oi : ∀ i : Fin k, Fin (sz i))
    (hrep_eq : ∀ i : Fin k, toFinTreeClass (hTi i) (oi i) = (eS i).1) :
    treeWidth (isTree_glueTrees sz Ti hTi oi) none = k := by
  set V := Option (Σ i : Fin k, Fin (sz i))
  set G := glueTrees sz Ti oi
  have hG : G.IsTree := isTree_glueTrees sz Ti hTi oi
  have hD_pos : 1 ≤ treeDepth hG none := by
    have i0 : Fin k := ⟨0, hk⟩
    have hadj : G.Adj none (some ⟨i0, oi i0⟩) := rfl
    have hdist : nodeDepth G none (some ⟨i0, oi i0⟩) = 1 := by
      rw [nodeDepth_eq_vertexLength, vertexLength_def, dist_eq_one_iff_adj.mpr hadj]
    have := nodeDepth_le_treeDepth hG none (some ⟨i0, oi i0⟩)
    omega
  have hchild_none : ∀ w : V, hG.IsChild none none w ↔ ∃ i : Fin k, w = some ⟨i, oi i⟩ := by
    intro w
    rw [SimpleGraph.IsTree.isChild_def]
    simp only [SimpleGraph.IsTree.isAncestor_root, and_true]
    cases w with
    | none => simp [G, glueTrees]
    | some p =>
      rcases p with ⟨i, x⟩
      constructor
      · intro h; exact ⟨i, by rw [show x = oi i from h]⟩
      · rintro ⟨j, hj⟩
        have heq := Option.some.inj hj
        obtain rfl : i = j := congrArg Sigma.fst heq
        exact eq_of_heq (Sigma.mk.inj heq).2
  have hdepth_one : ∀ i : Fin k, nodeDepth G none (some ⟨i, oi i⟩) = 1 := fun i ↦ by
    have hc : hG.IsChild none none (some ⟨i, oi i⟩) := (hchild_none _).mpr ⟨i, rfl⟩
    rw [nodeDepth_of_isChild hG hc, nodeDepth_root]
  have hsector_i : ∀ i : Fin k,
      hG.sector none (some ⟨i, oi i⟩) = {w : V | ∃ x : Fin (sz i), w = some ⟨i, x⟩} := by
    intro i
    ext w
    rw [hG.mem_sector_iff]
    constructor
    · intro hanc
      cases w with
      | none =>
        have := (hG.isAncestor_root_iff).mp hanc
        exact absurd this (Option.some_ne_none _)
      | some q =>
        rcases q with ⟨j, y⟩
        by_cases hij : j = i
        · subst hij; exact ⟨y, rfl⟩
        · exfalso
          obtain ⟨p⟩ := (hTi j).connected (oi j) y
          let qwalk : G.Walk none (some ⟨j, y⟩) :=
            Walk.cons (show G.Adj none (some ⟨j, oi j⟩) from rfl)
              (p.map (glueTreesHom sz Ti oi j))
          have huniq := hG.uniquePath_eq_of_isPath qwalk.toPath.2
          have hmem : some ⟨i, oi i⟩ ∈ qwalk.support :=
            Walk.support_toPath_subset_support qwalk
              (huniq.symm ▸ (hG.isAncestor_def ..).mp hanc)
          rw [show qwalk.support = none :: (p.map (glueTreesHom sz Ti oi j)).support from rfl,
            List.mem_cons] at hmem
          rcases hmem with h1 | hrest
          · exact Option.some_ne_none _ h1
          · obtain ⟨z, hz⟩ := mem_support_map_glueTreesHom p hrest
            exact hij (congrArg Sigma.fst (Option.some.inj hz.symm))
    · rintro ⟨x, rfl⟩
      obtain ⟨p⟩ := (hTi i).connected (oi i) x
      let p' : G.Walk (some ⟨i, oi i⟩) (some ⟨i, x⟩) :=
        p.map (glueTreesHom sz Ti oi i)
      have hnot_none : none ∉ p'.toPath.1.support := by
        intro hmem
        have hm := Walk.support_toPath_subset_support p' hmem
        obtain ⟨z, hz⟩ := mem_support_map_glueTreesHom p hm
        exact Option.some_ne_none _ hz.symm
      have hcons_path :
          (Walk.cons (show G.Adj none (some ⟨i, oi i⟩) from rfl) p'.toPath.1).IsPath :=
        Walk.IsPath.cons p'.toPath.2 hnot_none
      have huniq := hG.uniquePath_eq_of_isPath hcons_path
      rw [hG.isAncestor_def, ← huniq]
      simp
  have hsub_i : ∀ i : Fin k, subtreeClass hG none (some ⟨i, oi i⟩) = (eS i).1 := by
    intro i
    rw [← hrep_eq i, subtreeClass_eq_sector, toFinTreeClass_eq_iff, isRootedTreeIso_iff_nonempty]
    have hmem_i : ∀ x : Fin (sz i),
        (some ⟨i, x⟩ : V) ∈ hG.sector none (some ⟨i, oi i⟩) := fun x ↦ by
      rw [hsector_i i]; exact ⟨x, rfl⟩
    have hmem_inv : ∀ w : hG.sector none (some ⟨i, oi i⟩),
        ∃ x : Fin (sz i), w.1 = some ⟨i, x⟩ := by
      rintro ⟨v, hv⟩
      rw [hsector_i i] at hv
      exact hv
    refine ⟨TreeRootedIso.symm ⟨⟨⟨fun x ↦ ⟨some ⟨i, x⟩, hmem_i x⟩,
      fun w ↦ (hmem_inv w).choose,
      fun x ↦ by
        have hs := (hmem_inv ⟨some ⟨i, x⟩, hmem_i x⟩).choose_spec
        exact eq_of_heq (Sigma.mk.inj (Option.some.inj hs.symm)).2,
      fun w ↦ by
        apply Subtype.ext
        exact (hmem_inv w).choose_spec.symm⟩, ?_⟩, ?_⟩⟩
    · intro a b
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨rfl, h⟩⟩
    · apply Subtype.ext; rfl
  have hge_k : k ≤ treeWidth hG none := by
    have hle := card_levelClasses_le_treeWidth hG none (d := treeDepth hG none - 1) (by omega)
    have hsub_eq : S ⊆ levelClasses hG none (treeDepth hG none - 1) := by
      intro c hc
      let i := eS.symm ⟨c, hc⟩
      rw [mem_levelClasses_iff]
      refine ⟨some ⟨i, oi i⟩, ?_, ?_⟩
      · rw [mem_levelSet_iff, nodeLevel_eq_sub, hdepth_one i]
      · rw [hsub_i i, eS.apply_symm_apply]
    have hcard_le := Finset.card_le_card hsub_eq
    rw [hS_card] at hcard_le
    omega
  have hle_k : treeWidth hG none ≤ k := by
    rw [treeWidth_le_iff]
    intro d hd_le
    by_cases hd_top : d = treeDepth hG none
    · rw [hd_top, card_levelClasses_treeDepth]
      exact hk
    · by_cases hd_one : d = treeDepth hG none - 1
      · have hsub_lvl : levelClasses hG none d ⊆ S := by
          intro c hc
          rw [mem_levelClasses_iff] at hc
          obtain ⟨w, hw, rfl⟩ := hc
          rw [mem_levelSet_iff, nodeLevel_eq_sub] at hw
          have hdep1 : nodeDepth G none w = 1 := by
            have := nodeDepth_le_treeDepth hG none w
            omega
          have hadj : G.Adj none w := by
            rw [nodeDepth_eq_vertexLength, vertexLength_def] at hdep1
            exact dist_eq_one_iff_adj.mp hdep1
          have hch : hG.IsChild none none w :=
            (hG.isChild_def none none w).mpr ⟨hadj, hG.isAncestor_root none w⟩
          obtain ⟨i, rfl⟩ := (hchild_none w).mp hch
          rw [hsub_i i]
          exact (eS i).2
        exact (Finset.card_le_card hsub_lvl).trans hS_card.le
      · have hsub_le : levelClasses hG none d ⊆ S_le := by
          intro c hc
          rw [mem_levelClasses_iff] at hc
          obtain ⟨w, hw, rfl⟩ := hc
          rw [mem_levelSet_iff, nodeLevel_eq_sub] at hw
          have hdep2 : 2 ≤ nodeDepth G none w := by
            have := nodeDepth_le_treeDepth hG none w
            omega
          cases w with
          | none => simp [nodeDepth_root] at hdep2
          | some p =>
            rcases p with ⟨i, x⟩
            have hx_ne : x ≠ oi i := by
              rintro rfl
              have := hdepth_one i
              omega
            have hw_mem : some ⟨i, x⟩ ∈ hG.sector none (some ⟨i, oi i⟩) :=
              (hsector_i i).symm ▸ ⟨x, rfl⟩
            have hsec_sub : hG.sector none (some ⟨i, x⟩) ⊆ hG.sector none (some ⟨i, oi i⟩) :=
              fun z hz ↦ hG.isAncestor_trans ((hG.mem_sector_iff).mp hw_mem) hz
            have hnot_oi : some ⟨i, oi i⟩ ∉ hG.sector none (some ⟨i, x⟩) := by
              intro hmem
              have heq := hG.isAncestor_antisymm ((hG.mem_sector_iff).mp hw_mem) hmem
              exact hx_ne (eq_of_heq (Sigma.mk.inj (Option.some.inj heq)).2).symm
            have hssub : hG.sector none (some ⟨i, x⟩) ⊂ hG.sector none (some ⟨i, oi i⟩) :=
              Set.ssubset_iff_subset_ne.mpr ⟨hsec_sub, fun heq ↦
                hnot_oi (heq ▸ hG.self_mem_sector none (some ⟨i, oi i⟩))⟩
            have hcard_lt : (subtreeClass hG none (some ⟨i, x⟩)).size <
                (subtreeClass hG none (some ⟨i, oi i⟩)).size := by
              rw [size_subtreeClass, size_subtreeClass]
              exact Set.ncard_lt_ncard hssub (Set.toFinite _)
            rw [hsub_i i] at hcard_lt
            have hi_le : (eS i).1.size ≤ n + 1 := hS_max (eS i).1 (eS i).2
            rw [hS_le_mem]
            omega
        exact (Finset.card_le_card hsub_le).trans hS_le_card
  exact le_antisymm hle_k hge_k

/-- **Tightness of Lemma 1 (`main.tex:645-649`, Figure 4)**:
For every `k ≥ 1`, there exists a finite rooted tree `(T, o)` with `W(T) = k` and `#T = t_k`. -/
theorem exists_tree_width_eq_and_card_eq_minNodes {k : ℕ} (hk : 1 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (T : SimpleGraph V) (hT : T.IsTree) (o : V),
      treeWidth hT o = k ∧ Fintype.card V = minNodesForWidth k := by
  classical
  obtain ⟨n, ⟨hlo, hhi⟩, _⟩ := existsUnique_cumulTreeCount_bracket hk
  -- Collect all `b_n` classes of size `≤ n` and `k - b_n` distinct classes of size `n + 1`.
  let S_le : Finset FinTreeClass :=
    (Finset.Icc 1 n).biUnion fun i ↦
      let _ : Fintype {c : FinTreeClass // c.size = i} :=
        @Fintype.ofFinite _ (finite_finTreeClass_size i)
      (Finset.univ : Finset {c : FinTreeClass // c.size = i}).image Subtype.val
  have hS_le_mem : ∀ c : FinTreeClass, c ∈ S_le ↔ c.size ≤ n := by
    intro c
    simp only [S_le, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_univ,
      true_and, Subtype.exists]
    constructor
    · rintro ⟨i, ⟨_, hin⟩, _, hci, rfl⟩; omega
    · intro hle
      exact ⟨c.size, ⟨c.size_pos, hle⟩, c, rfl, rfl⟩
  have hS_le_card : S_le.card = cumulTreeCount n := by
    unfold cumulTreeCount S_le
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      let _ : Fintype {c : FinTreeClass // c.size = i} :=
        @Fintype.ofFinite _ (finite_finTreeClass_size i)
      rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ,
        unlabeledTreeCount, Nat.card_eq_fintype_card]
    · intro i _ j _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro c hci hcj
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists] at hci hcj
      obtain ⟨_, h1, rfl⟩ := hci
      obtain ⟨_, h2, heq⟩ := hcj
      exact hne (by rw [← h1, ← heq, h2])
  let _ : Fintype {c : FinTreeClass // c.size = n + 1} :=
    @Fintype.ofFinite _ (finite_finTreeClass_size (n + 1))
  let S_top : Finset FinTreeClass :=
    (Finset.univ : Finset {c : FinTreeClass // c.size = n + 1}).image Subtype.val
  have hS_top_card : S_top.card = unlabeledTreeCount (n + 1) := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ,
      unlabeledTreeCount, Nat.card_eq_fintype_card]
  have hrem_le : k - cumulTreeCount n ≤ S_top.card := by
    rw [hS_top_card]
    have := cumulTreeCount_succ n
    omega
  obtain ⟨S_extra, hS_extra_sub, hS_extra_card⟩ := Finset.exists_subset_card_eq hrem_le
  have hdisj_S : Disjoint S_le S_extra := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    have h1 : c.size ≤ n := (hS_le_mem c).mp hc1
    have h2 : c ∈ S_top := hS_extra_sub hc2
    simp only [S_top, Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists] at h2
    obtain ⟨_, hsz, rfl⟩ := h2
    omega
  let S : Finset FinTreeClass := S_le ∪ S_extra
  have hS_card : S.card = k := by
    rw [Finset.card_union_of_disjoint hdisj_S, hS_le_card, hS_extra_card]
    omega
  have hS_sum : ∑ c ∈ S, c.size =
      (∑ i ∈ Finset.Icc 1 n, i * unlabeledTreeCount i) + (n + 1) * (k - cumulTreeCount n) := by
    rw [Finset.sum_union hdisj_S]
    have hsum1 : ∑ c ∈ S_le, c.size = ∑ i ∈ Finset.Icc 1 n, i * unlabeledTreeCount i := by
      unfold S_le
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        let _ : Fintype {c : FinTreeClass // c.size = i} :=
          @Fintype.ofFinite _ (finite_finTreeClass_size i)
        rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
        calc ∑ x : {c : FinTreeClass // c.size = i}, x.1.size
            = ∑ _x : {c : FinTreeClass // c.size = i}, i :=
              Finset.sum_congr rfl fun x _ ↦ x.2
          _ = i * unlabeledTreeCount i := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
                unlabeledTreeCount, Nat.card_eq_fintype_card]
      · intro i _ j _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro c hci hcj
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists] at hci hcj
        obtain ⟨_, h1, rfl⟩ := hci
        obtain ⟨_, h2, heq⟩ := hcj
        exact hne (by rw [← h1, ← heq, h2])
    have hsum2 : ∑ c ∈ S_extra, c.size = (n + 1) * (k - cumulTreeCount n) := by
      calc ∑ c ∈ S_extra, c.size
          = ∑ _c ∈ S_extra, (n + 1) := by
            refine Finset.sum_congr rfl fun c hc ↦ ?_
            have h2 := hS_extra_sub hc
            simp only [S_top, Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists] at h2
            obtain ⟨_, hsz, rfl⟩ := h2
            exact hsz
        _ = (n + 1) * (k - cumulTreeCount n) := by
            rw [Finset.sum_const, hS_extra_card, smul_eq_mul, mul_comm]
    rw [hsum1, hsum2]
  -- Index `S` by `eS : Fin k ≃ S`, pick a concrete tree representative for each `i : Fin k`, glue!
  let eS : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
  let sz : Fin k → ℕ := fun i ↦ (eS i).1.exists_rep.choose
  let Ti : ∀ i : Fin k, SimpleGraph (Fin (sz i)) := fun i ↦
    (eS i).1.exists_rep.choose_spec.choose
  let hTi : ∀ i : Fin k, (Ti i).IsTree := fun i ↦
    (eS i).1.exists_rep.choose_spec.choose_spec.choose
  let oi : ∀ i : Fin k, Fin (sz i) := fun i ↦
    (eS i).1.exists_rep.choose_spec.choose_spec.choose_spec.choose
  have hrep_eq : ∀ i : Fin k, toFinTreeClass (hTi i) (oi i) = (eS i).1 := fun i ↦
    (eS i).1.exists_rep.choose_spec.choose_spec.choose_spec.choose_spec
  have hsz_eq : ∀ i : Fin k, sz i = (eS i).1.size := fun i ↦ by
    have := congrArg FinTreeClass.size (hrep_eq i)
    simpa [FinTreeClass.size_toFinTreeClass, Nat.card_eq_fintype_card] using this
  have hS_max : ∀ c ∈ S, c.size ≤ n + 1 := by
    intro c hc
    rcases Finset.mem_union.mp hc with h1 | h2
    · exact ((hS_le_mem c).mp h1).trans (Nat.le_succ n)
    · have htop := hS_extra_sub h2
      simp only [S_top, Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists] at htop
      obtain ⟨_, hsz, heq⟩ := htop
      rw [← heq]
      omega
  refine ⟨Option (Σ i : Fin k, Fin (sz i)), inferInstance, glueTrees sz Ti oi,
    isTree_glueTrees sz Ti hTi oi, none, ?_, ?_⟩
  · exact glueTrees_treeWidth_eq hk S S_le hS_card (by rw [hS_le_card]; exact hlo.le)
      hS_le_mem hS_max eS sz Ti hTi oi hrep_eq
  · rw [minNodesForWidth_eq_of_bracket hlo hhi]
    have hcardV : Fintype.card (Option (Σ i : Fin k, Fin (sz i))) = 1 + ∑ i : Fin k, sz i := by
      simp [Fintype.card_sigma, add_comm]
    rw [hcardV]
    have hsum_sz : ∑ i : Fin k, sz i = ∑ c ∈ S, c.size := by
      calc ∑ i : Fin k, sz i = ∑ i : Fin k, (eS i).1.size :=
            Finset.sum_congr rfl fun i _ ↦ hsz_eq i
        _ = ∑ x : S, x.1.size := Equiv.sum_comp eS (fun x : S ↦ x.1.size)
        _ = ∑ c ∈ S, c.size := Finset.sum_coe_sort S FinTreeClass.size
    rw [hsum_sz, hS_sum]
    ring

end Lemma1

end Papers.arxiv_2309_14441
