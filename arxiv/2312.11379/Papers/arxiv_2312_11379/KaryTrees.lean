module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Geir Agnarsson, Elie Alhajjar, and
Aleyah Dawkins, "On locally finite ordered rooted trees and their rooted subtrees",
arXiv:2312.11379 (v1), https://arxiv.org/abs/2312.11379v1. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Algebra.Order.Ring.GeomSum
public import Papers.arxiv_2312_11379.SubtreeRecursion

/-!
# `k`-ary Ordered Rooted Trees and Infinite `k`-Caterpillar Trees

Graded-parent tree builder, infinite and perfect `k`-ary ordered rooted trees, subtree count
recursion $t_k(h + 1) = (t_k(h) + 1)^k$, and infinite `k`-caterpillar trees for Sections 2 and 3
of Agnarsson, Alhajjar, and Dawkins (`arXiv:2312.11379v1`).

## Main declarations

- `Papers.arxiv_2312_11379.gradedParentGraph`, `Papers.arxiv_2312_11379.infiniteKaryORTree`,
  `Papers.arxiv_2312_11379.perfectKaryORTree`, `Papers.arxiv_2312_11379.karySubtreeCount`
- `Papers.arxiv_2312_11379.infiniteKCaterpillarORTree`

## Source correspondence

Corresponds to `arxiv_ver1.tex` (`arXiv:2312.11379v1`):
- `\label{eqn:k-ary}`, `\label{exa:k-caterp}`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2312_11379

open SimpleGraph

/-! ### Graded-Parent Tree Builder -/

section GradedParentHelper
/-- Graph on `V` from a root `r`, grading `depth`, and parent map `par`. -/
def gradedParentGraph {V : Type*} (r : V) (depth : V → ℕ) (par : V → V)
    (hpar : ∀ v, v ≠ r → depth (par v) + 1 = depth v) : SimpleGraph V :=
  ⟨fun u v ↦ (v ≠ r ∧ u = par v) ∨ (u ≠ r ∧ v = par u), ⟨fun _ _ h ↦ h.symm⟩, ⟨fun v h ↦ by
    rcases h with ⟨hv, heq⟩ | ⟨hv, heq⟩ <;> { have := hpar v hv; rw [← heq] at this; omega }⟩⟩

private lemma gradedParent_walk_from_root {V : Type*} {r : V} {depth : V → ℕ} {par : V → V}
    (hr : depth r = 0) (hpar : ∀ v, v ≠ r → depth (par v) + 1 = depth v) :
    ∀ (n : ℕ) (v : V), depth v = n → ∃ p : (gradedParentGraph r depth par hpar).Walk r v,
      p.length = n ∧ p.support.map depth = List.range (n + 1)
  | 0, v, _ => by
    have hvr : v = r := by by_contra hne; have := hpar v hne; omega
    subst hvr; exact ⟨.nil, rfl, by simp [hr]⟩
  | n + 1, v, hv => by
    have hne : v ≠ r := by rintro rfl; omega
    obtain ⟨p, hplen, hpsupp⟩ :=
      gradedParent_walk_from_root hr hpar n (par v) (by have := hpar v hne; omega)
    have hadj : (gradedParentGraph r depth par hpar).Adj (par v) v := Or.inl ⟨hne, rfl⟩
    exact ⟨p.concat hadj, by rw [Walk.length_concat, hplen], by
      rw [Walk.support_concat, List.map_append, hpsupp, List.map_singleton, hv, ← List.range_succ]⟩

private lemma gradedParent_iter_depth_le {V : Type*} {r : V} {depth : V → ℕ} {par : V → V}
    (hpar_r : par r = r) (hpar : ∀ v, v ≠ r → depth (par v) + 1 = depth v) :
    ∀ (k : ℕ) (x : V), depth (par^[k] x) ≤ depth x
  | 0, _ => le_rfl
  | k + 1, x => by
    rw [Function.iterate_succ_apply]
    refine (gradedParent_iter_depth_le hpar_r hpar k (par x)).trans ?_
    by_cases hx : x = r; · rw [hx, hpar_r]
    · have := hpar x hx; omega

private lemma gradedParent_isBridge {V : Type*} {r : V} {depth : V → ℕ} {par : V → V}
    (hpar_r : par r = r) (hpar : ∀ v, v ≠ r → depth (par v) + 1 = depth v)
    {b : V} (hb : b ≠ r) : (gradedParentGraph r depth par hpar).IsBridge s(par b, b) := by
  let G := gradedParentGraph r depth par hpar; rw [isBridge_iff]; rintro ⟨p⟩
  let S : Set V := {x : V | ∃ k : ℕ, par^[k] x = b}
  have hclosed : ∀ {x y : V}, (G.deleteEdges {s(par b, b)}).Adj x y → y ∈ S → x ∈ S := by
    intro x y hdel ⟨k, hk⟩; rw [deleteEdges_adj, Set.mem_singleton_iff] at hdel
    rcases hdel with ⟨⟨_, rfl⟩ | ⟨_, rfl⟩, hne_edge⟩
    · rcases k with _ | k'
      · simp only [Function.iterate_zero, id_eq] at hk; subst hk; exact (hne_edge rfl).elim
      · exact ⟨k', by simpa only [Function.iterate_succ_apply] using hk⟩
    · exact ⟨k + 1, by rw [Function.iterate_succ_apply, hk]⟩
  have hwalk : ∀ {u v : V} (q : (G.deleteEdges {s(par b, b)}).Walk u v), v ∈ S → u ∈ S := by
    intro _ _ q hv; induction q with | nil => exact hv | cons h _ ih => exact hclosed h (ih hv)
  obtain ⟨k, hk⟩ := hwalk p ⟨0, rfl⟩
  have hle := gradedParent_iter_depth_le hpar_r hpar k (par b)
  have hlt := hpar b hb; rw [hk] at hle; omega

/-- Every `gradedParentGraph` is a tree. -/
theorem gradedParent_isTree {V : Type*} {r : V} {depth : V → ℕ} {par : V → V}
    (hr : depth r = 0) (hpar_r : par r = r) (hpar : ∀ v, v ≠ r → depth (par v) + 1 = depth v) :
    (gradedParentGraph r depth par hpar).IsTree := by
  have : Nonempty V := ⟨r⟩
  refine ⟨⟨fun u v ↦ ?_⟩, isAcyclic_iff_forall_adj_isBridge.mpr fun u v hadj ↦ ?_⟩
  · obtain ⟨pu, -, -⟩ := gradedParent_walk_from_root hr hpar (depth u) u rfl
    obtain ⟨pv, -, -⟩ := gradedParent_walk_from_root hr hpar (depth v) v rfl
    exact Reachable.trans (Reachable.symm ⟨pu⟩) ⟨pv⟩
  · exact hadj.elim (fun ⟨hv, h⟩ ↦ h ▸ gradedParent_isBridge hpar_r hpar hv)
      (fun ⟨hu, h⟩ ↦ h ▸ Sym2.eq_swap ▸ gradedParent_isBridge hpar_r hpar hu)

/-- In `gradedParentGraph`, distance from the root `r` equals `depth`. -/
theorem gradedParent_dist_eq {V : Type*} {r : V} {depth : V → ℕ} {par : V → V}
    (hr : depth r = 0) (hpar_r : par r = r) (hpar : ∀ v, v ≠ r → depth (par v) + 1 = depth v)
    (v : V) : (gradedParentGraph r depth par hpar).dist r v = depth v := by
  have hT := gradedParent_isTree hr hpar_r hpar
  obtain ⟨p, hlen, hsupp⟩ := gradedParent_walk_from_root hr hpar (depth v) v rfl
  have hp : p.IsPath := Walk.IsPath.mk' <| List.Nodup.of_map depth (hsupp ▸ List.nodup_range)
  rw [← hT.uniquePath_length_eq_dist, ← hT.uniquePath_eq_of_isPath hp, hlen]
end GradedParentHelper

/-! ### Infinite and Perfect `k`-ary Ordered Rooted Trees -/

section KaryTrees
private lemma word_dropLast_iff {α : Type*} {u v : List α} :
    (v ≠ [] ∧ u = v.dropLast) ↔ ∃ a : α, v = u ++ [a] :=
  ⟨fun ⟨hv, h⟩ ↦ ⟨v.getLast hv, by rw [h, List.dropLast_append_getLast hv]⟩,
    fun ⟨a, h⟩ ↦ ⟨h ▸ List.append_ne_nil_of_right_ne_nil u (List.cons_ne_nil a []), by simp [h]⟩⟩

private lemma word_dropLast_length {α : Type*} (v : List α) (hv : v ≠ []) :
    v.dropLast.length + 1 = v.length := by
  have := List.length_pos_iff.mpr hv; rw [List.length_dropLast]; omega

/-- Word-extension graph on `List (Fin k)` where adjacent words differ by one appended symbol. -/
def karyWordGraph (k : ℕ) : SimpleGraph (List (Fin k)) :=
  ⟨fun u v ↦ (∃ a : Fin k, v = u ++ [a]) ∨ (∃ a : Fin k, u = v ++ [a]), ⟨fun _ _ h ↦ h.symm⟩,
    ⟨fun _ h ↦ by
      rcases h with ⟨_, heq⟩ | ⟨_, heq⟩ <;> { have := congrArg List.length heq; simp at this }⟩⟩

private lemma karyWordGraph_eq_gradedParent (k : ℕ) :
    karyWordGraph k =
      gradedParentGraph ([] : List (Fin k)) List.length List.dropLast word_dropLast_length := by
  ext u v; simp only [karyWordGraph, gradedParentGraph, word_dropLast_iff]

/-- `karyWordGraph k` is a tree for every `k : ℕ`. -/
theorem isTree_karyWordGraph (k : ℕ) : (karyWordGraph k).IsTree :=
  karyWordGraph_eq_gradedParent k ▸
    gradedParent_isTree (depth := List.length) (par := List.dropLast) rfl rfl word_dropLast_length

@[simp] theorem dist_nil_karyWordGraph (k : ℕ) (w : List (Fin k)) :
    (karyWordGraph k).dist [] w = w.length :=
  karyWordGraph_eq_gradedParent k ▸ gradedParent_dist_eq (depth := List.length)
    (par := List.dropLast) rfl rfl word_dropLast_length w

/-- `karyWordGraph k` is locally finite for every `k : ℕ`. -/
noncomputable instance instLocallyFiniteKaryWordGraph (k : ℕ) :
    (karyWordGraph k).LocallyFinite := fun u ↦ by
  classical
  refine ((insert u.dropLast (Finset.univ.image fun a : Fin k ↦ u ++ [a])).finite_toSet.subset
    ?_).fintype
  intro v (hv : (karyWordGraph k).Adj u v)
  rw [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rcases hv with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact Set.mem_insert_of_mem _ ⟨a, rfl⟩
  · exact Set.mem_insert_iff.mpr (Or.inl (by simp))

/-- The infinite `k`-ary OR-tree on `List (Fin k)`, rooted at `[]`, ordered via `List.Lex`. -/
noncomputable def infiniteKaryORTree (k : ℕ) : ORTree (List (Fin k)) :=
  ⟨karyWordGraph k, [], isTree_karyWordGraph k, fun _ ↦ inferInstance⟩

/-- `(infiniteKaryORTree k).graph` is locally finite for every `k : ℕ`. -/
noncomputable instance instLocallyFiniteInfiniteKary (k : ℕ) :
    (infiniteKaryORTree k).graph.LocallyFinite := instLocallyFiniteKaryWordGraph k

@[simp] theorem infiniteKaryORTree_root (k : ℕ) : (infiniteKaryORTree k).root = [] := rfl
@[simp] theorem level_infiniteKaryORTree (k : ℕ) (w : List (Fin k)) :
    (infiniteKaryORTree k).level w = w.length :=
  (ORTree.level_eq_dist _ w).trans (dist_nil_karyWordGraph k w)

@[simp] theorem isChild_infiniteKaryORTree_iff (k : ℕ) {u v : List (Fin k)} :
    (infiniteKaryORTree k).IsChild u v ↔ ∃ a : Fin k, v = u ++ [a] := by
  rw [ORTree.isChild_iff_adj_and_level_eq, level_infiniteKaryORTree, level_infiniteKaryORTree]
  change (((∃ a : Fin k, v = u ++ [a]) ∨ ∃ a : Fin k, u = v ++ [a]) ∧ v.length = u.length + 1) ↔
    ∃ a : Fin k, v = u ++ [a]
  refine ⟨?_, fun ⟨a, h⟩ ↦ ⟨Or.inl ⟨a, h⟩, by simp [h]⟩⟩
  rintro ⟨h | ⟨a, rfl⟩, hlen⟩; · exact h
  · simp only [List.length_append, List.length_cons, List.length_nil, zero_add] at hlen; omega

@[simp] theorem isAncestor_infiniteKaryORTree_iff (k : ℕ) {u v : List (Fin k)} :
    (infiniteKaryORTree k).IsAncestor u v ↔ u <+: v := by
  induction v using List.reverseRecOn with
  | nil => rw [List.prefix_nil, ← infiniteKaryORTree_root k, ORTree.isAncestor_root_iff]
  | append_singleton w a ih =>
    have hchild : (infiniteKaryORTree k).IsChild w (w ++ [a]) :=
      (isChild_infiniteKaryORTree_iff k).mpr ⟨a, rfl⟩
    have hne : w ++ [a] ≠ (infiniteKaryORTree k).root :=
      List.append_ne_nil_of_right_ne_nil w (List.cons_ne_nil a [])
    rw [(infiniteKaryORTree k).isAncestor_iff_eq_or_isAncestor_parent hne, hchild.parent_eq, ih]
    refine ⟨fun h ↦ h.elim (fun heq ↦ heq ▸ List.prefix_refl _)
      (fun hpre ↦ hpre.trans (List.prefix_append w [a])), ?_⟩
    rintro ⟨t, htu⟩; rcases List.eq_nil_or_concat t with rfl | ⟨t', b, htb⟩
    · rw [List.append_nil] at htu; exact Or.inl htu
    · rw [htb, List.concat_eq_append, ← List.append_assoc] at htu
      exact Or.inr ⟨t', List.append_inj_left' htu rfl⟩

/-- Every vertex in `infiniteKaryORTree k` has exactly `k` children. -/
theorem natCard_children_infiniteKaryORTree (k : ℕ) (u : List (Fin k)) :
    Nat.card ((infiniteKaryORTree k).children u) = k := by
  let e : Fin k ≃ (infiniteKaryORTree k).children u :=
    ⟨fun a ↦ ⟨u ++ [a], (isChild_infiniteKaryORTree_iff k).mpr ⟨a, rfl⟩⟩,
      fun v ↦ v.1.getLast (by
        obtain ⟨a, ha⟩ := (isChild_infiniteKaryORTree_iff k).mp v.2
        rw [ha]; exact List.append_ne_nil_of_right_ne_nil u (List.cons_ne_nil a [])),
      fun _ ↦ by simp, fun v ↦ Subtype.ext <| by
        obtain ⟨a, ha⟩ := (isChild_infiniteKaryORTree_iff k).mp v.2; simp [ha]⟩
  rw [Nat.card_congr e.symm, Nat.card_fin]

/-- Self-similarity isomorphism between `infiniteKaryORTree k` and its sector subtree at `u`. -/
noncomputable def infiniteKarySectorIso (k : ℕ) (u : List (Fin k)) :
    ORTree.Iso (infiniteKaryORTree k) ((infiniteKaryORTree k).sectorTree u) :=
  ⟨⟨⟨fun w ↦ ⟨u ++ w, (ORTree.mem_closedDescendants_iff _).mpr
      ((isAncestor_infiniteKaryORTree_iff k).mpr ⟨w, rfl⟩)⟩,
    fun v ↦ v.1.drop u.length, fun _ ↦ List.drop_left' rfl, fun v ↦ Subtype.ext <| by
      obtain ⟨w, hw⟩ := (isAncestor_infiniteKaryORTree_iff k).mp v.2
      dsimp only; rw [← hw, List.drop_left' rfl]⟩, fun {w₁ w₂} ↦ by
      change ((∃ a : Fin k, u ++ w₂ = (u ++ w₁) ++ [a]) ∨
          ∃ a : Fin k, u ++ w₁ = (u ++ w₂) ++ [a]) ↔
        ((∃ a : Fin k, w₂ = w₁ ++ [a]) ∨ ∃ a : Fin k, w₁ = w₂ ++ [a])
      simp [List.append_assoc]⟩, Subtype.ext (List.append_nil u), fun x y ↦ by
      change u ++ x.1 ≤ u ++ y.1 ↔ x.1 ≤ y.1
      rw [← not_lt, ← not_lt, not_iff_not]
      change List.Lex (· < ·) (u ++ y.1) (u ++ x.1) ↔ List.Lex (· < ·) y.1 x.1
      induction u with | nil => rfl | cons _ _ ih => simp [List.lex_cons_iff, ih]⟩

/-- For `1 ≤ k`, `infiniteKaryORTree k` is an LFOR-`i`-tree. -/
theorem isLFORITree_infiniteKaryORTree {k : ℕ} (hk : 1 ≤ k) :
    (infiniteKaryORTree k).IsLFORITree := by
  let a₀ : Fin k := ⟨0, hk⟩
  have hiv : ∀ u : List (Fin k), (infiniteKaryORTree k).IsIVertex u := fun u ↦
    Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ u ++ List.replicate n a₀)
      (fun _ _ hmn ↦ by have hlen := congrArg List.length hmn; simpa using hlen)
      (fun n ↦ (isAncestor_infiniteKaryORTree_iff k).mpr ⟨List.replicate n a₀, rfl⟩)
  have hinf : Infinite (List (Fin k)) := Infinite.of_injective (fun n : ℕ ↦ List.replicate n a₀)
    (fun _ _ h ↦ by simpa using congrArg List.length h)
  exact ⟨(infiniteKaryORTree k).isLFORTree_iff_infinite_and_locallyFinite.mpr
    ⟨hinf, ⟨inferInstance⟩⟩, hiv⟩

/-- Perfect `k`-ary OR-tree $\tau_k(h)$ of height `h` on `{w : List (Fin k) // w.length ≤ h}`. -/
noncomputable def perfectKaryORTree (k h : ℕ) : ORTree {w : List (Fin k) // w.length ≤ h} :=
  ⟨(karyWordGraph k).induce {w : List (Fin k) | w.length ≤ h}, ⟨[], Nat.zero_le h⟩,
    isTree_induce_of_support_subset (isTree_karyWordGraph k) (Nat.zero_le h) fun v hv w hw ↦ by
      have hanc : (infiniteKaryORTree k).IsAncestor w v := hw
      have hle : w.length ≤ v.length := by
        simpa using (infiniteKaryORTree k).level_le_of_isAncestor hanc
      exact hle.trans hv, fun _ ↦ inferInstance⟩

/-- Canonical OR-tree isomorphism `(infiniteKaryORTree k).trunc h ≃ perfectKaryORTree k h`. -/
noncomputable def infiniteKaryTruncIso (k h : ℕ) :
    ORTree.Iso ((infiniteKaryORTree k).trunc h) (perfectKaryORTree k h) :=
  ⟨⟨⟨fun x ↦ ⟨x.1, by simpa using x.2⟩, fun y ↦ ⟨y.1, by simpa using y.2⟩,
    fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩, Iff.rfl⟩, Subtype.ext rfl, fun _ _ ↦ Iff.rfl⟩

@[simp] theorem level_perfectKaryORTree (k h : ℕ) (w : {w : List (Fin k) // w.length ≤ h}) :
    (perfectKaryORTree k h).level w = w.1.length := by
  rw [← (infiniteKaryTruncIso k h).symm.map_level w, ORTree.trunc_level]
  exact level_infiniteKaryORTree k w.1

private def funEquivListLength (k ℓ : ℕ) :
    (Fin ℓ → Fin k) ≃ {w : List (Fin k) // w.length = ℓ} :=
  ⟨fun f ↦ ⟨List.ofFn f, List.length_ofFn⟩, fun w i ↦ w.1.get (Fin.cast w.2.symm i),
    fun f ↦ funext fun i ↦ by simp,
    fun w ↦ Subtype.ext <| List.ext_getElem (by simp [w.2]) fun i _ _ ↦ by simp⟩

private def perfectKarySigmaEquiv (k h : ℕ) :
    {w : List (Fin k) // w.length ≤ h} ≃ Σ i : Fin (h + 1), {w : List (Fin k) // w.length = i.1} :=
  ⟨fun w ↦ ⟨⟨w.1.length, Nat.lt_succ_of_le w.2⟩, ⟨w.1, rfl⟩⟩,
    fun p ↦ ⟨p.2.1, p.2.2.le.trans (Nat.le_of_lt_succ p.1.2)⟩,
    fun _ ↦ rfl, fun ⟨⟨_, _⟩, ⟨_, rfl⟩⟩ ↦ rfl⟩

/-- Level `ℓ ≤ h` of `perfectKaryORTree k h` has exact cardinality `k ^ ℓ`. -/
theorem natCard_levelSet_perfectKaryORTree (k : ℕ) {ℓ h : ℕ} (hℓ : ℓ ≤ h) :
    Nat.card ((perfectKaryORTree k h).levelSet ℓ) = k ^ ℓ := by
  let e : {w : List (Fin k) // w.length = ℓ} ≃ (perfectKaryORTree k h).levelSet ℓ :=
    ⟨fun w ↦ ⟨⟨w.1, w.2.le.trans hℓ⟩, by simp [w.2]⟩,
      fun x ↦ ⟨x.1.1, by
        have hx := (perfectKaryORTree k h).mem_levelSet_iff.mp x.2
        rwa [level_perfectKaryORTree] at hx⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext (Subtype.ext rfl)⟩
  rw [Nat.card_congr ((funEquivListLength k ℓ).trans e).symm, Nat.card_fun, Nat.card_fin,
    Nat.card_fin]

/-- For `2 ≤ k`, `perfectKaryORTree k h` has `(k ^ (h + 1) - 1) / (k - 1)` vertices. -/
theorem natCard_perfectKaryORTree {k : ℕ} (hk : 2 ≤ k) (h : ℕ) :
    Nat.card {w : List (Fin k) // w.length ≤ h} = (k ^ (h + 1) - 1) / (k - 1) := by
  let _ : ∀ i : Fin (h + 1), Fintype {w : List (Fin k) // w.length = i.1} :=
    fun i ↦ Fintype.ofEquiv (Fin i.1 → Fin k) (funEquivListLength k i.1)
  let _ : Fintype {w : List (Fin k) // w.length ≤ h} :=
    Fintype.ofEquiv _ (perfectKarySigmaEquiv k h).symm
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (perfectKarySigmaEquiv k h), Fintype.card_sigma]
  have hfib : ∀ i : Fin (h + 1), Fintype.card {w : List (Fin k) // w.length = i.1} = k ^ i.1 :=
    fun i ↦ by rw [Fintype.card_congr (funEquivListLength k i.1).symm, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  simp_rw [hfib]; rw [Fin.sum_univ_eq_sum_range, Nat.geomSum_eq hk]

/-- Number $t_k(h) = s(\tau_k(h))$ of OR-subtrees of the perfect `k`-ary OR-tree of height `h`. -/
noncomputable def karySubtreeCount (k h : ℕ) : ℕ := (perfectKaryORTree k h).subtreeCount
theorem karySubtreeCount_def (k h : ℕ) :
    karySubtreeCount k h = (perfectKaryORTree k h).subtreeCount := rfl

@[simp] theorem trunc_infiniteKaryORTree_subtreeCount (k h : ℕ) :
    ((infiniteKaryORTree k).trunc h).subtreeCount = karySubtreeCount k h :=
  (infiniteKaryTruncIso k h).subtreeCount_eq

/-- Base case $t_k(0) = 1$ for every `k : ℕ`. -/
@[simp] theorem karySubtreeCount_zero (k : ℕ) : karySubtreeCount k 0 = 1 := by
  rw [← trunc_infiniteKaryORTree_subtreeCount, ORTree.trunc_zero_subtreeCount]

/-- Recursion $t_k(h + 1) = (t_k(h) + 1)^k$ for every `k h : ℕ`. -/
theorem karySubtreeCount_succ (k h : ℕ) :
    karySubtreeCount k (h + 1) = (karySubtreeCount k h + 1) ^ k := by
  classical
  let T := infiniteKaryORTree k
  have : T.graph.LocallyFinite := instLocallyFiniteInfiniteKary k
  rw [← trunc_infiniteKaryORTree_subtreeCount, T.trunc_succ_subtreeCount_eq_prod_childrenFinset h]
  have hterm : ∀ c ∈ T.isTree.childrenFinset T.root T.root,
      1 + ((T.sectorTree c).trunc h).subtreeCount = karySubtreeCount k h + 1 := fun c _ ↦ by
    rw [← ((infiniteKarySectorIso k c).truncIso h).subtreeCount_eq,
      trunc_infiniteKaryORTree_subtreeCount, Nat.add_comm]
  rw [Finset.prod_congr rfl hterm, Finset.prod_const]
  have hcard : (T.isTree.childrenFinset T.root T.root).card = k := by
    have h1 := natCard_children_infiniteKaryORTree k T.root
    rw [ORTree.children_def, ← T.isTree.coe_childrenFinset T.root T.root,
      Nat.card_coe_set_eq, Set.ncard_coe_finset] at h1; exact h1
  rw [hcard]
end KaryTrees

/-! ### Infinite `k`-Caterpillar Ordered Rooted Trees -/

section CaterpillarTrees
/-- Nominal depth on `Unit ⊕ (ℕ × Fin k)`: `0` at `Sum.inl ()` and `n + 1` at `Sum.inr (n, j)`. -/
def caterpillarDepth {k : ℕ} : Unit ⊕ (ℕ × Fin k) → ℕ | .inl () => 0 | .inr (n, _) => n + 1

@[simp] theorem caterpillarDepth_inl {k : ℕ} : caterpillarDepth (k := k) (.inl ()) = 0 := rfl
@[simp] theorem caterpillarDepth_inr {k : ℕ} (n : ℕ) (j : Fin k) :
    caterpillarDepth (k := k) (.inr (n, j)) = n + 1 := rfl

/-- Central spine vertex at level `ℓ` of the infinite `k`-caterpillar tree (`2 ≤ k`). -/
def caterpillarSpine (k : ℕ) (hk : 2 ≤ k) : ℕ → Unit ⊕ (ℕ × Fin k)
  | 0 => .inl () | n + 1 => .inr (n, ⟨0, by omega⟩)

@[simp] theorem caterpillarSpine_zero (k : ℕ) (hk : 2 ≤ k) :
    caterpillarSpine k hk 0 = .inl () := rfl
@[simp] theorem caterpillarSpine_succ (k : ℕ) (hk : 2 ≤ k) (n : ℕ) :
    caterpillarSpine k hk (n + 1) = .inr (n, ⟨0, by omega⟩) := rfl

/-- Parent map on `Unit ⊕ (ℕ × Fin k)` sending level `n + 1` to `caterpillarSpine k hk n`. -/
def caterpillarParent (k : ℕ) (hk : 2 ≤ k) : Unit ⊕ (ℕ × Fin k) → Unit ⊕ (ℕ × Fin k)
  | .inl () => .inl () | .inr (n, _) => caterpillarSpine k hk n

@[simp] theorem caterpillarParent_inl (k : ℕ) (hk : 2 ≤ k) :
    caterpillarParent k hk (.inl ()) = .inl () := rfl
@[simp] theorem caterpillarParent_inr (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (j : Fin k) :
    caterpillarParent k hk (.inr (n, j)) = caterpillarSpine k hk n := rfl

@[simp] theorem caterpillarDepth_spine (k : ℕ) (hk : 2 ≤ k) (ℓ : ℕ) :
    caterpillarDepth (caterpillarSpine k hk ℓ) = ℓ := by cases ℓ <;> rfl

/-- `caterpillarSpine k hk` is injective. -/
theorem caterpillarSpine_injective (k : ℕ) (hk : 2 ≤ k) :
    Function.Injective (caterpillarSpine k hk) := fun _ _ hmn ↦ by
  simpa using congrArg caterpillarDepth hmn

/-- Every non-root vertex in `Unit ⊕ (ℕ × Fin k)` has depth one greater than its parent. -/
theorem caterpillarParent_depth (k : ℕ) (hk : 2 ≤ k) (v : Unit ⊕ (ℕ × Fin k))
    (hv : v ≠ .inl ()) : caterpillarDepth (caterpillarParent k hk v) + 1 = caterpillarDepth v := by
  rcases v with ⟨⟩ | ⟨n, j⟩; · exact (hv rfl).elim
  · rw [caterpillarParent_inr, caterpillarDepth_spine, caterpillarDepth_inr]

/-- Infinite `k`-caterpillar OR-tree (`2 ≤ k`) on `Unit ⊕ (ℕ × Fin k)`, rooted at `Sum.inl ()`. -/
noncomputable def infiniteKCaterpillarORTree (k : ℕ) (hk : 2 ≤ k) :
    ORTree (Unit ⊕ (ℕ × Fin k)) :=
  ⟨gradedParentGraph (.inl ()) caterpillarDepth (caterpillarParent k hk)
    (caterpillarParent_depth k hk), .inl (),
    gradedParent_isTree (depth := caterpillarDepth) (par := caterpillarParent k hk)
      rfl rfl (caterpillarParent_depth k hk), fun _ ↦ LinearOrder.lift'
      (fun x : {u : Unit ⊕ (ℕ × Fin k) // _} ↦
        (toLex (Sum.map id toLex x.1) : Unit ⊕ₗ (ℕ ×ₗ Fin k)))
      (fun x y hxy ↦ Subtype.ext <| by
        have hsum : Sum.map id toLex x.1 = Sum.map id toLex y.1 := congrArg ofLex hxy
        rcases hx : x.1 with ⟨⟩ | p <;> rcases hy : y.1 with ⟨⟩ | q
        · rfl
        · rw [hx, hy] at hsum; nomatch hsum
        · rw [hx, hy] at hsum; nomatch hsum
        · rw [hx, hy, Sum.map_inr, Sum.map_inr, Sum.inr.injEq] at hsum
          exact congrArg Sum.inr (congrArg ofLex hsum))⟩

@[simp] theorem level_infiniteKCaterpillarORTree (k : ℕ) (hk : 2 ≤ k) (v : Unit ⊕ (ℕ × Fin k)) :
    (infiniteKCaterpillarORTree k hk).level v = caterpillarDepth v :=
  (ORTree.level_eq_dist _ v).trans
    (gradedParent_dist_eq (depth := caterpillarDepth) (par := caterpillarParent k hk)
      rfl rfl (caterpillarParent_depth k hk) v)

theorem level_caterpillarSpine (k : ℕ) (hk : 2 ≤ k) (ℓ : ℕ) :
    (infiniteKCaterpillarORTree k hk).level (caterpillarSpine k hk ℓ) = ℓ := by simp

@[simp] theorem isChild_infiniteKCaterpillarORTree_iff (k : ℕ) (hk : 2 ≤ k)
    {u v : Unit ⊕ (ℕ × Fin k)} :
    (infiniteKCaterpillarORTree k hk).IsChild u v ↔
      v ≠ .inl () ∧ u = caterpillarParent k hk v := by
  rw [ORTree.isChild_iff_adj_and_level_eq, level_infiniteKCaterpillarORTree,
    level_infiniteKCaterpillarORTree]
  have hadj : (infiniteKCaterpillarORTree k hk).graph.Adj u v ↔
      (v ≠ .inl () ∧ u = caterpillarParent k hk v) ∨
        (u ≠ .inl () ∧ v = caterpillarParent k hk u) := Iff.rfl
  rw [hadj]
  refine ⟨?_, fun ⟨hv, h⟩ ↦ ⟨Or.inl ⟨hv, h⟩, by rw [h, caterpillarParent_depth k hk v hv]⟩⟩
  rintro ⟨h | ⟨hu, rfl⟩, _⟩; · exact h
  · have := caterpillarParent_depth k hk u hu; omega

/-- Equivalence `{v // (infiniteKCaterpillarORTree k hk).level v ≤ h} ≃ Unit ⊕ (Fin h × Fin k)`. -/
def caterpillarTruncEquiv (k : ℕ) (hk : 2 ≤ k) (h : ℕ) :
    {v : Unit ⊕ (ℕ × Fin k) // (infiniteKCaterpillarORTree k hk).level v ≤ h} ≃
      Unit ⊕ (Fin h × Fin k) where
  toFun | ⟨.inl (), _⟩ => .inl ()
        | ⟨.inr (n, j), hn⟩ => .inr (⟨n, by simpa [caterpillarDepth] using hn⟩, j)
  invFun | .inl () => ⟨.inl (), by simp [caterpillarDepth]⟩
         | .inr (i, j) => ⟨.inr (i.1, j), by simp [caterpillarDepth, Nat.succ_le_of_lt i.2]⟩
  left_inv x := by rcases x with ⟨⟨⟩ | ⟨n, j⟩, _⟩ <;> rfl
  right_inv y := by rcases y with ⟨⟩ | ⟨i, j⟩ <;> rfl

/-- For `2 ≤ k`, `infiniteKCaterpillarORTree k hk` is an LFOR-tree. -/
theorem isLFORTree_infiniteKCaterpillarORTree (k : ℕ) (hk : 2 ≤ k) :
    (infiniteKCaterpillarORTree k hk).IsLFORTree :=
  ⟨Infinite.of_injective (caterpillarSpine k hk) (caterpillarSpine_injective k hk), fun h ↦ by
    have : Finite {v : Unit ⊕ (ℕ × Fin k) // (infiniteKCaterpillarORTree k hk).level v ≤ h} :=
      Finite.of_equiv _ (caterpillarTruncEquiv k hk h).symm
    exact Set.toFinite _⟩

/-- The height-`h` truncation of `infiniteKCaterpillarORTree k hk` has `h * k + 1` vertices. -/
theorem natCard_level_le_infiniteKCaterpillarORTree (k : ℕ) (hk : 2 ≤ k) (h : ℕ) :
    Nat.card {v : Unit ⊕ (ℕ × Fin k) // (infiniteKCaterpillarORTree k hk).level v ≤ h} =
      h * k + 1 := by
  rw [Nat.card_congr (caterpillarTruncEquiv k hk h), Nat.card_sum, Nat.card_unique, Nat.card_prod,
    Nat.card_fin, Nat.card_fin, Nat.add_comm]

/-- On every level `ℓ`, the spine vertex `caterpillarSpine k hk ℓ` has exactly `k` children. -/
theorem natCard_children_caterpillarSpine (k : ℕ) (hk : 2 ≤ k) (ℓ : ℕ) :
    Nat.card ((infiniteKCaterpillarORTree k hk).children (caterpillarSpine k hk ℓ)) = k := by
  let e : Fin k ≃ (infiniteKCaterpillarORTree k hk).children (caterpillarSpine k hk ℓ) :=
    ⟨fun j ↦ ⟨.inr (ℓ, j), (isChild_infiniteKCaterpillarORTree_iff k hk).mpr ⟨by simp, rfl⟩⟩,
      fun v ↦ match v.1 with | .inl () => ⟨0, by omega⟩ | .inr (_, j) => j,
      fun _ ↦ rfl, fun ⟨v, hv⟩ ↦ Subtype.ext <| by
        obtain ⟨hne, hpar⟩ := (isChild_infiniteKCaterpillarORTree_iff k hk).mp hv
        rcases v with ⟨⟩ | ⟨n, j⟩; · exact (hne rfl).elim
        · have hn : ℓ = n := caterpillarSpine_injective k hk hpar; subst hn; rfl⟩
  rw [Nat.card_congr e.symm, Nat.card_fin]

/-- Every vertex on level `ℓ` other than `caterpillarSpine k hk ℓ` is a leaf. -/
theorem mem_leaves_of_mem_levelSet_ne_caterpillarSpine (k : ℕ) (hk : 2 ≤ k) {ℓ : ℕ}
    {u : Unit ⊕ (ℕ × Fin k)} (hu : u ∈ (infiniteKCaterpillarORTree k hk).levelSet ℓ)
    (hne : u ≠ caterpillarSpine k hk ℓ) : u ∈ (infiniteKCaterpillarORTree k hk).leaves := by
  rw [ORTree.mem_leaves_iff, Set.eq_empty_iff_forall_notMem]; intro v hv
  obtain ⟨hv_ne, rfl⟩ := (isChild_infiniteKCaterpillarORTree_iff k hk).mp hv
  rcases v with ⟨⟩ | ⟨n, _⟩; · exact hv_ne rfl
  · simp only [ORTree.mem_levelSet_iff, caterpillarParent, level_caterpillarSpine] at hu
    subst hu; exact hne rfl

/-- On each level `ℓ`, `caterpillarSpine k hk ℓ` is the unique vertex with `k` children. -/
theorem existsUnique_levelSet_natCard_children_eq (k : ℕ) (hk : 2 ≤ k) (ℓ : ℕ) :
    ∃! u : Unit ⊕ (ℕ × Fin k), u ∈ (infiniteKCaterpillarORTree k hk).levelSet ℓ ∧
      Nat.card ((infiniteKCaterpillarORTree k hk).children u) = k := by
  refine ⟨caterpillarSpine k hk ℓ, ⟨by simp, natCard_children_caterpillarSpine k hk ℓ⟩, ?_⟩
  rintro u ⟨hu_lev, hu_card⟩; by_contra hne
  have hemp : (infiniteKCaterpillarORTree k hk).children u = ∅ :=
    mem_leaves_of_mem_levelSet_ne_caterpillarSpine k hk hu_lev hne
  rw [hemp] at hu_card; simp at hu_card; omega

/-- A vertex of `(infiniteKCaterpillarORTree k hk).trunc h` is non-leaf iff it equals
`caterpillarSpine k hk i` for some `i < h`. -/
theorem notMem_leaves_trunc_infiniteKCaterpillarORTree_iff (k : ℕ) (hk : 2 ≤ k) (h : ℕ)
    (x : {v : Unit ⊕ (ℕ × Fin k) // (infiniteKCaterpillarORTree k hk).level v ≤ h}) :
    x ∉ ((infiniteKCaterpillarORTree k hk).trunc h).leaves ↔
      ∃ i : Fin h, x.1 = caterpillarSpine k hk i.1 := by
  simp only [ORTree.mem_leaves_iff, Set.eq_empty_iff_forall_notMem, not_forall,
    Classical.not_not, ORTree.mem_children_iff]
  refine ⟨?_, fun ⟨i, hxi⟩ ↦ ⟨⟨.inr (i.1, ⟨0, by omega⟩), by
    simp [caterpillarDepth, Nat.succ_le_of_lt i.2]⟩,
    ((infiniteKCaterpillarORTree k hk).trunc_isChild_iff h).mpr
      ((isChild_infiniteKCaterpillarORTree_iff k hk).mpr
        ⟨by simp, by simpa [caterpillarParent] using hxi⟩)⟩⟩
  rintro ⟨y, hy⟩
  obtain ⟨hy_ne, hx_eq⟩ := (isChild_infiniteKCaterpillarORTree_iff k hk).mp
    (((infiniteKCaterpillarORTree k hk).trunc_isChild_iff h).mp hy)
  rcases hy_val : y.1 with ⟨⟩ | ⟨n, _⟩; · exact (hy_ne hy_val).elim
  · exact ⟨⟨n, by simpa [hy_val, caterpillarDepth] using y.2⟩,
      by simpa [hy_val, caterpillarParent] using hx_eq⟩

/-- The `h` central-path (non-leaf) vertices of `(infiniteKCaterpillarORTree k hk).trunc h`. -/
theorem natCard_compl_leaves_trunc_infiniteKCaterpillarORTree (k : ℕ) (hk : 2 ≤ k) (h : ℕ) :
    Nat.card ((((infiniteKCaterpillarORTree k hk).trunc h).leavesᶜ :
      Set {v : Unit ⊕ (ℕ × Fin k) // (infiniteKCaterpillarORTree k hk).level v ≤ h})) = h := by
  let T := infiniteKCaterpillarORTree k hk
  let X := {v : Unit ⊕ (ℕ × Fin k) // T.level v ≤ h}
  have hnonleaf := notMem_leaves_trunc_infiniteKCaterpillarORTree_iff k hk h
  let eCompl : Fin h ≃ ((T.trunc h).leavesᶜ : Set X) :=
    ⟨fun i ↦ ⟨⟨caterpillarSpine k hk i.1, by simp [T, Nat.le_of_lt i.2]⟩,
      (hnonleaf _).mpr ⟨i, rfl⟩⟩, fun z ↦ ((hnonleaf z.1).mp z.2).choose,
      fun i ↦ Fin.ext <| caterpillarSpine_injective k hk
        ((hnonleaf _).mp ((hnonleaf _).mpr ⟨i, rfl⟩)).choose_spec.symm,
      fun z ↦ Subtype.ext <| Subtype.ext ((hnonleaf z.1).mp z.2).choose_spec.symm⟩
  exact (Nat.card_congr eCompl.symm).trans (Nat.card_fin h)

/-- The height-`h` truncation of `infiniteKCaterpillarORTree k hk` has `h * (k - 1) + 1` leaves. -/
theorem trunc_infiniteKCaterpillarORTree_leafCount (k : ℕ) (hk : 2 ≤ k) (h : ℕ) :
    ((infiniteKCaterpillarORTree k hk).trunc h).leafCount = h * (k - 1) + 1 := by
  classical
  let T := infiniteKCaterpillarORTree k hk
  let X := {v : Unit ⊕ (ℕ × Fin k) // T.level v ≤ h}
  have : Finite X := Finite.of_equiv _ (caterpillarTruncEquiv k hk h).symm
  have hc : Nat.card ((T.trunc h).leavesᶜ : Set X) = h :=
    natCard_compl_leaves_trunc_infiniteKCaterpillarORTree k hk h
  have hpart : ((infiniteKCaterpillarORTree k hk).trunc h).leafCount + h = h * k + 1 := by
    calc (T.trunc h).leafCount + h
        = Nat.card (T.trunc h).leaves + Nat.card ((T.trunc h).leavesᶜ : Set X) := by
          rw [ORTree.leafCount_def, hc]
      _ = Nat.card X := (Nat.card_sum).symm.trans (Nat.card_congr (Equiv.Set.sumCompl _))
      _ = h * k + 1 := natCard_level_le_infiniteKCaterpillarORTree k hk h
  have hmul : h * k = h * (k - 1) + h := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [Nat.mul_add, Nat.mul_one]
  omega
end CaterpillarTrees

end Papers.arxiv_2312_11379
