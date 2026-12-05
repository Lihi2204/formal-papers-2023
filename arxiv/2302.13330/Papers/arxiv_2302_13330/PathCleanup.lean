module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Prałat, Harjas Singh, "Power of $k$
   Choices in the Semi-Random Graph Process", arXiv:2302.13330,
   https://arxiv.org/abs/2302.13330, DOI: https://doi.org/10.37236/11909. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13330.Properties

import PaperLib.Probability.Concentration.SequentialChernoff
import Mathlib.Data.List.OfFn

/-!
# Combinatorial Path Splicing, Prefix Reversals, and Window Chernoff Engine

Combinatorial path lists, endpoint extensions, disjoint 3-vertex block splicing, prefix-reversal
Hamiltonian cycle closing on `Graph (Fin n) ℕ`, and the finite-horizon stopped window Chernoff
propagation engine on `SemiRandomStrategy.historyPMF` under standard Lean axioms for *Power of $k$
Choices in the Semi-Random Graph Process* by Paweł Prałat and Harjas Singh (`arXiv:2302.13330`).

## Main declarations

* `IsPathList`, `isPathList_iff_exists_walk`, `hasPathOrderGe`,
  `hasPathOrderGe_iff_exists_isPathList`, `isMonotoneGraphProp_hasPathOrderGe`: duplicate-free path
  lists on `Graph (Fin n) ℕ`, equivalence with `Walk.IsPath`, and monotone path-order threshold
  property.
* `IsPathList.cons`, `IsPathList.concat`, `IsPathList.spliceBlocks`,
  `hamiltonianProp_of_prefixReversal`, `semiRandomGraphOfHist_fin_four_prefixReversal`: endpoint
  path extensions, disjoint 3-vertex block splicing, prefix-reversal Hamiltonian cycle closing, and
  explicit `Fin 4` benchmark.
* `maxPathLen`, `longestPathList`, `hasPathOrderGe_iff_le_maxPathLen`: maximum-length path API on
  `Graph (Fin n) ℕ`.
* `SemiRandomStrategy.appendAfter`, `prob_window_lt_le_exp`, `WindowRule`, `scheduleContinuation`,
  `prob_scheduleWindow_transition`: strategy concatenation, finite-horizon stopped window Chernoff
  bound, and schedule window combinators.

## Source correspondence

Source file: `main.tex`:
* Section 5.1 combinatorial path splicing and Pósa prefix-reversal closing
  (`\label{sec:ham_upperbound}`, lines 565--578): `hasPathOrderGe`, `IsPathList.spliceBlocks`,
  `hamiltonianProp_of_prefixReversal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_13330

open Filter Graph MeasureTheory ProbabilityTheory Set
open scoped ENNReal Graph NNReal Sym2 Topology

/-! ### Section 1: Combinatorial Path Lists, Block Splicing, and Prefix-Reversal Cycle Closing -/

section CombinatorialPaths

/-- A vertex list `L : List (Fin n)` represents a simple path in `G : Graph (Fin n) ℕ` when `L` is
nonempty, duplicate-free, and consecutive vertices are joined by an edge of `G`. -/
def IsPathList {n : ℕ} (G : Graph (Fin n) ℕ) (L : List (Fin n)) : Prop :=
  L ≠ [] ∧ L.Nodup ∧ L.IsChain fun x y ↦ ∃ e : ℕ, G.IsLink e x y

/-- Explicit unfolding characterization of `IsPathList`. -/
theorem isPathList_def {n : ℕ} (G : Graph (Fin n) ℕ) (L : List (Fin n)) :
    IsPathList G L ↔ L ≠ [] ∧ L.Nodup ∧ L.IsChain fun x y ↦ ∃ e : ℕ, G.IsLink e x y := (Iff.rfl)

@[simp] theorem isPathList_singleton {n : ℕ} (G : Graph (Fin n) ℕ) (v : Fin n) :
    IsPathList G [v] := ⟨List.cons_ne_nil v [], List.nodup_singleton v, List.isChain_singleton v⟩

/-- Nonemptiness of a valid `IsPathList`. -/
theorem IsPathList.ne_nil {n : ℕ} {G : Graph (Fin n) ℕ} {L : List (Fin n)} (hL : IsPathList G L) :
    L ≠ [] := hL.1

/-- Monotonicity of `IsPathList` along subgraph inclusions `G ≤ H`. -/
theorem IsPathList.mono {n : ℕ} {G H : Graph (Fin n) ℕ} (hGH : G ≤ H) {L : List (Fin n)}
    (hL : IsPathList G L) : IsPathList H L :=
  ⟨hL.1, hL.2.1, hL.2.2.imp fun _ _ ⟨e, he⟩ ↦ ⟨e, he.mono hGH⟩⟩

/-- Reversing a path list preserves `IsPathList`. -/
@[simp] theorem isPathList_reverse {n : ℕ} {G : Graph (Fin n) ℕ} {L : List (Fin n)} :
    IsPathList G L.reverse ↔ IsPathList G L :=
  ⟨fun ⟨hne, hnd, hch⟩ ↦ ⟨List.reverse_ne_nil_iff.mp hne, List.nodup_reverse.mp hnd,
    (List.isChain_reverse.mp hch).imp fun _ _ ⟨e, he⟩ ↦ ⟨e, he.symm⟩⟩,
   fun ⟨hne, hnd, hch⟩ ↦ ⟨List.reverse_ne_nil_iff.mpr hne, List.nodup_reverse.mpr hnd,
    List.isChain_reverse.mpr (hch.imp fun _ _ ⟨e, he⟩ ↦ ⟨e, he.symm⟩)⟩⟩

private lemma exists_walk_of_isPathList_cons {n : ℕ} {G : Graph (Fin n) ℕ} :
    ∀ (x : Fin n) (rest : List (Fin n)), IsPathList G (x :: rest) →
      ∃ b : Fin n, ∃ p : G.Walk x b,
        b = (x :: rest).getLast (List.cons_ne_nil x rest) ∧ p.IsPath ∧ p.support = x :: rest
  | x, [], _ => ⟨x, .nil, rfl,
      (Walk.isPath_def _).mpr (by rw [Walk.support_nil]; exact List.nodup_singleton x),
      Walk.support_nil⟩
  | x, y :: rest, ⟨_, hnd, hch⟩ => by
      obtain ⟨⟨e, hxy⟩, hch'⟩ := List.isChain_cons_cons.mp hch
      obtain ⟨b, p', hb, _, hsupp'⟩ := exists_walk_of_isPathList_cons y rest
        ⟨List.cons_ne_nil y rest, (List.nodup_cons.mp hnd).2, hch'⟩
      let p : G.Walk x b := .cons e hxy p'
      have hsupp : p.support = x :: y :: rest := by dsimp only [p]; rw [Walk.support_cons, hsupp']
      exact ⟨b, p, hb, (Walk.isPath_def p).mpr (hsupp ▸ hnd), hsupp⟩

private lemma exists_walk_of_isPathList_aux {n : ℕ} {G : Graph (Fin n) ℕ}
    (L : List (Fin n)) (hne : L ≠ []) (hL : IsPathList G L) :
    ∃ p : G.Walk (L.head hne) (L.getLast hne), p.IsPath ∧ p.support = L := by
  cases L with
  | nil => exact (hne rfl).elim
  | cons x rest =>
    obtain ⟨b, p, hb, hp, hsupp⟩ := exists_walk_of_isPathList_cons x rest hL
    exact ⟨p.copy rfl hb, (Walk.isPath_copy p rfl hb).mpr hp,
      (Walk.support_copy p rfl hb).trans hsupp⟩

private lemma isPathList_of_walk_isPath {n : ℕ} {G : Graph (Fin n) ℕ} {a b : Fin n}
    (p : G.Walk a b) (hp : p.IsPath) : IsPathList G p.support := by
  refine ⟨p.support_ne_nil, (Walk.isPath_def p).mp hp, ?_⟩
  induction p with
  | nil => rw [Walk.support_nil]; exact List.isChain_singleton _
  | @cons x y z e hxy p' ih =>
    have hch' := ih (((Walk.isPath_cons e hxy p').mp hp).1)
    cases p' with
    | nil =>
      rw [Walk.support_cons, Walk.support_nil]
      exact List.isChain_cons_cons.mpr ⟨⟨e, hxy⟩, List.isChain_singleton y⟩
    | cons _ _ _ =>
      rw [Walk.support_cons] at hch' ⊢; rw [Walk.support_cons]
      exact List.isChain_cons_cons.mpr ⟨⟨e, hxy⟩, hch'⟩

/-- Equivalence between `IsPathList G L` and the existence of a simple walk `p : G.Walk a b` with
`p.support = L`. -/
theorem isPathList_iff_exists_walk {n : ℕ} (G : Graph (Fin n) ℕ) (L : List (Fin n)) :
    IsPathList G L ↔ ∃ a b : Fin n, ∃ p : G.Walk a b, p.IsPath ∧ p.support = L :=
  ⟨fun hL ↦ let ⟨p, hp, hs⟩ := exists_walk_of_isPathList_aux L hL.1 hL; ⟨_, _, p, hp, hs⟩,
   fun ⟨_, _, p, hp, hs⟩ ↦ hs ▸ isPathList_of_walk_isPath p hp⟩

/-- Multigraph property asserting the existence of a simple path visiting at least `m` vertices. -/
def hasPathOrderGe (m : ℕ) ⦃n : ℕ⦄ (G : Graph (Fin n) ℕ) : Prop :=
  ∃ a b : Fin n, ∃ p : G.Walk a b, p.IsPath ∧ m ≤ p.support.length

/-- Explicit unfolding characterization of `hasPathOrderGe`. -/
theorem hasPathOrderGe_def (m : ℕ) {n : ℕ} (G : Graph (Fin n) ℕ) :
    hasPathOrderGe m G ↔ ∃ a b : Fin n, ∃ p : G.Walk a b, p.IsPath ∧ m ≤ p.support.length :=
  (Iff.rfl)

/-- Equivalence between `hasPathOrderGe m G` and a `Nodup` path list of length `≥ m`. -/
theorem hasPathOrderGe_iff_exists_isPathList (m : ℕ) {n : ℕ} (G : Graph (Fin n) ℕ) :
    hasPathOrderGe m G ↔ ∃ L : List (Fin n), IsPathList G L ∧ m ≤ L.length := by
  rw [hasPathOrderGe_def]
  refine ⟨fun ⟨_, _, p, hp, hlen⟩ ↦ ⟨p.support, isPathList_of_walk_isPath p hp, hlen⟩, ?_⟩
  rintro ⟨L, hL, hlen⟩; obtain ⟨a, b, p, hp, rfl⟩ := (isPathList_iff_exists_walk G L).mp hL
  exact ⟨a, b, p, hp, hlen⟩

/-- Monotonicity of `hasPathOrderGe m` along subgraph inclusions `G ≤ H`. -/
theorem hasPathOrderGe.mono {m n : ℕ} {G H : Graph (Fin n) ℕ} (hGH : G ≤ H)
    (hG : hasPathOrderGe m G) : hasPathOrderGe m H := by
  rw [hasPathOrderGe_iff_exists_isPathList] at hG ⊢
  exact let ⟨L, hL, hlen⟩ := hG; ⟨L, hL.mono hGH, hlen⟩

/-- `hasPathOrderGe m` is a monotone multigraph property. -/
theorem isMonotoneGraphProp_hasPathOrderGe (m : ℕ) : IsMonotoneGraphProp (hasPathOrderGe m) :=
  (isMonotoneGraphProp_def _).mpr fun _ _ _ _ hGH hG ↦ hG.mono hGH.le

/-- Decreasing the target path order weakens `hasPathOrderGe`. -/
theorem hasPathOrderGe_anti_order {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {n : ℕ} {G : Graph (Fin n) ℕ}
    (hG : hasPathOrderGe m₂ G) : hasPathOrderGe m₁ G :=
  let ⟨a, b, p, hp, hlen⟩ := hG; ⟨a, b, p, hp, hm.trans hlen⟩

/-- **1-Edge Left Endpoint Extension**: prepending `z ∉ L` linked in `H` to `L.head` extends `L`. -/
theorem IsPathList.cons {n : ℕ} {G H : Graph (Fin n) ℕ} {L : List (Fin n)} (hL : IsPathList G L)
    (hGH : G ≤ H) {z : Fin n} (hz : z ∉ L) {e : ℕ} (he : H.IsLink e z (L.head hL.ne_nil)) :
    IsPathList H (z :: L) := by
  have hLH := hL.mono hGH
  cases L with
  | nil => exact (hL.ne_nil rfl).elim
  | cons _ _ => exact ⟨List.cons_ne_nil z _, List.nodup_cons.mpr ⟨hz, hLH.2.1⟩,
      List.isChain_cons_cons.mpr ⟨⟨e, he⟩, hLH.2.2⟩⟩

/-- **1-Edge Right Endpoint Extension**: appending `z ∉ L` linked in `H` to `L.getLast` extends
`L`. -/
theorem IsPathList.concat {n : ℕ} {G H : Graph (Fin n) ℕ} {L : List (Fin n)} (hL : IsPathList G L)
    (hGH : G ≤ H) {z : Fin n} (hz : z ∉ L) {e : ℕ} (he : H.IsLink e (L.getLast hL.ne_nil) z) :
    IsPathList H (L ++ [z]) := by
  rw [← isPathList_reverse, List.reverse_append, List.reverse_singleton, List.singleton_append]
  have hrev : IsPathList G L.reverse := isPathList_reverse.mpr hL
  refine hrev.cons hGH (by simpa using hz) (e := e) ?_
  rw [List.head_reverse hrev.ne_nil]; exact he.symm

private lemma isChain_adjacent_iff {α : Type*} {R : α → α → Prop} {L : List α} :
    L.IsChain R ↔ ∀ (i : ℕ) (hi : i + 1 < L.length), R L[i] L[i + 1] := by
  induction L with
  | nil => simp
  | cons a rest ih => cases rest with
    | nil => simp
    | cons b tail =>
      rw [List.isChain_cons_cons, ih]
      exact ⟨fun ⟨hab, hrest⟩ i hi ↦ by cases i with
        | zero => exact hab | succ j => exact hrest j (by simpa using hi),
        fun hall ↦ ⟨hall 0 (by simp), fun i hi ↦ hall (i + 1) (by simpa using hi)⟩⟩

private lemma ofFn_snoc {α : Type*} {m : ℕ} (g : Fin (m + 1) → α) :
    List.ofFn g = List.ofFn (fun i : Fin m ↦ g i.castSucc) ++ [g (Fin.last m)] := by
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  simp only [List.length_ofFn] at hi₁
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi₁) with hlt | rfl
  · rw [List.getElem_ofFn, List.getElem_append_left (by simpa using hlt), List.getElem_ofFn]; rfl
  · rw [List.getElem_ofFn, List.getElem_append_right (by simp)]; simp [Fin.last]

/-- Single 3-vertex block `(L[3j], L[3j+1], L[3j+2])` after optional splicing of `z ∉ L`. -/
noncomputable def splicedBlock {n : ℕ} (H : Graph (Fin n) ℕ) (L : List (Fin n)) (j : ℕ)
    (hj : 3 * j + 2 < L.length) : Option (Fin n) → List (Fin n)
  | none => [L[3 * j], L[3 * j + 1], L[3 * j + 2]]
  | some z => by
      classical
      exact if ∃ e : ℕ, H.IsLink e L[3 * j] z then [L[3 * j], z, L[3 * j + 1], L[3 * j + 2]]
        else [L[3 * j], L[3 * j + 1], z, L[3 * j + 2]]

private lemma splicedBlock_ne_nil {n : ℕ} (H : Graph (Fin n) ℕ) (L : List (Fin n)) (j : ℕ)
    (hj : 3 * j + 2 < L.length) (oz : Option (Fin n)) : splicedBlock H L j hj oz ≠ [] := by
  cases oz with
  | none => simp [splicedBlock]
  | some _ => simp only [splicedBlock]; split_ifs <;> simp

private lemma head_splicedBlock {n : ℕ} (H : Graph (Fin n) ℕ) (L : List (Fin n)) (j : ℕ)
    (hj : 3 * j + 2 < L.length) (oz : Option (Fin n)) :
    (splicedBlock H L j hj oz).head (splicedBlock_ne_nil H L j hj oz) = L[3 * j] := by
  cases oz with | none => rfl | some _ => simp only [splicedBlock]; split_ifs <;> rfl

private lemma getLast_splicedBlock {n : ℕ} (H : Graph (Fin n) ℕ) (L : List (Fin n)) (j : ℕ)
    (hj : 3 * j + 2 < L.length) (oz : Option (Fin n)) :
    (splicedBlock H L j hj oz).getLast (splicedBlock_ne_nil H L j hj oz) = L[3 * j + 2] := by
  cases oz with | none => rfl | some _ => simp only [splicedBlock]; split_ifs <;> rfl

private lemma length_splicedBlock {n : ℕ} (H : Graph (Fin n) ℕ) (L : List (Fin n)) (j : ℕ)
    (hj : 3 * j + 2 < L.length) (oz : Option (Fin n)) :
    (splicedBlock H L j hj oz).length = 3 + if oz.isSome then 1 else 0 := by
  cases oz with
  | none => rfl
  | some _ => simp only [splicedBlock, Option.isSome_some, ↓reduceIte]; split_ifs <;> rfl

private lemma mem_splicedBlock_iff {n : ℕ} (H : Graph (Fin n) ℕ) (L : List (Fin n)) (j : ℕ)
    (hj : 3 * j + 2 < L.length) (oz : Option (Fin n)) (x : Fin n) :
    x ∈ splicedBlock H L j hj oz ↔
      (∃ r : Fin 3, x = L[3 * j + r.1]'(by omega)) ∨ oz = some x := by
  have h3 : (∃ r : Fin 3, x = L[3 * j + r.1]'(by omega)) ↔
      x = L[3 * j] ∨ x = L[3 * j + 1] ∨ x = L[3 * j + 2] :=
    ⟨fun ⟨r, hx⟩ ↦ by fin_cases r <;> simp_all,
      by rintro (rfl | rfl | rfl); exacts [⟨0, by simp⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩
  rw [h3]; cases oz with
  | none => simp [splicedBlock]
  | some z =>
    simp only [splicedBlock, Option.some.injEq]
    split_ifs <;> simp only [List.mem_cons, List.not_mem_nil, or_false] <;>
      exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> tauto,
        by rintro ((rfl | rfl | rfl) | rfl) <;> tauto⟩

private lemma isPathList_splicedBlock {n : ℕ} {G H : Graph (Fin n) ℕ} {L : List (Fin n)}
    (hL : IsPathList G L) (hGH : G ≤ H) (j : ℕ) (hj : 3 * j + 2 < L.length) (oz : Option (Fin n))
    (hout : ∀ z, oz = some z → z ∉ L)
    (hlink : ∀ z, oz = some z → (∃ e, H.IsLink e L[3 * j + 1] z) ∧
      ((∃ e, H.IsLink e L[3 * j] z) ∨ (∃ e, H.IsLink e L[3 * j + 2] z))) :
    IsPathList H (splicedBlock H L j hj oz) := by
  have hadj := isChain_adjacent_iff.mp (hL.mono hGH).2.2
  have h01 := hadj (3 * j) (by omega); have h12 := hadj (3 * j + 1) (by omega)
  have hne : ∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length), a ≠ b → L[a]'ha ≠ L[b]'hb :=
    fun _ _ _ _ hab h ↦ hab ((List.Nodup.getElem_inj_iff hL.2.1).mp h)
  have h01' := hne (3 * j) (3 * j + 1) (by omega) (by omega) (by omega)
  have h02' := hne (3 * j) (3 * j + 2) (by omega) (by omega) (by omega)
  have h12' := hne (3 * j + 1) (3 * j + 2) (by omega) (by omega) (by omega)
  cases oz with
  | none => exact ⟨by simp [splicedBlock], by simp [splicedBlock, h01', h02', h12'],
      by simp [splicedBlock, h01, h12]⟩
  | some z =>
    have hzL := hout z rfl
    have hz0 : z ≠ L[3 * j] := fun h ↦ hzL (h ▸ List.getElem_mem _)
    have hz1 : z ≠ L[3 * j + 1] := fun h ↦ hzL (h ▸ List.getElem_mem _)
    have hz2 : z ≠ L[3 * j + 2] := fun h ↦ hzL (h ▸ List.getElem_mem _)
    obtain ⟨⟨e_m, hm⟩, hside⟩ := hlink z rfl
    simp only [splicedBlock]; split_ifs with hleft
    · exact ⟨by simp, by simp [h01', h02', h12', hz0.symm, hz1, hz2],
        List.isChain_cons_cons.mpr ⟨hleft, List.isChain_cons_cons.mpr ⟨⟨e_m, hm.symm⟩,
          List.isChain_cons_cons.mpr ⟨h12, List.isChain_singleton _⟩⟩⟩⟩
    · obtain ⟨e_r, hr⟩ := hside.resolve_left hleft
      exact ⟨by simp, by simp [h01', h02', h12', hz0.symm, hz1.symm, hz2],
        List.isChain_cons_cons.mpr ⟨h01, List.isChain_cons_cons.mpr ⟨⟨e_m, hm⟩,
          List.isChain_cons_cons.mpr ⟨⟨e_r, hr.symm⟩, List.isChain_singleton _⟩⟩⟩⟩

/-- Full spliced path list obtained by partitioning `L` into `L.length / 3` consecutive 3-vertex
blocks, splicing outside vertices via `splice`, and appending `L.drop (3 * (L.length / 3))`. -/
noncomputable def spliceBlocksList {n : ℕ} (H : Graph (Fin n) ℕ) (L : List (Fin n))
    (splice : Fin (L.length / 3) → Option (Fin n)) : List (Fin n) :=
  (List.ofFn fun j : Fin (L.length / 3) ↦
    splicedBlock H L j.1 (by omega) (splice j)).flatten ++ L.drop (3 * (L.length / 3))

private lemma isChain_flatten_of_blocks {α : Type*} {R : α → α → Prop} {B : ℕ}
    (f : Fin B → List α) (hne : ∀ j : Fin B, f j ≠ []) (hch : ∀ j : Fin B, (f j).IsChain R)
    (hstep : ∀ (j : ℕ) (hj : j + 1 < B),
      R ((f ⟨j, by omega⟩).getLast (hne _)) ((f ⟨j + 1, hj⟩).head (hne _))) :
    (List.ofFn f).flatten.IsChain R := by
  induction B with
  | zero => simp
  | succ m ih => cases m with
    | zero =>
      rw [show List.ofFn f = [f ⟨0, Nat.zero_lt_one⟩] by simp, List.flatten_singleton]; exact hch _
    | succ k =>
      rw [ofFn_snoc f, List.flatten_append, List.flatten_singleton, List.isChain_append]
      refine ⟨ih (fun j ↦ f j.castSucc) (fun j ↦ hne j.castSucc) (fun j ↦ hch j.castSucc)
        (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)), hch _, fun x hx y hy ↦ ?_⟩
      rw [ofFn_snoc (fun j : Fin (k + 1) ↦ f j.castSucc), List.flatten_append,
        List.flatten_singleton, List.getLast?_append_of_ne_nil _ (hne _),
        List.getLast?_eq_some_getLast (hne _), Option.mem_def, Option.some.injEq] at hx
      rw [List.head?_eq_some_head (hne _), Option.mem_def, Option.some.injEq] at hy
      rw [← hx, ← hy]; exact hstep k (Nat.lt_succ_self (k + 1))

/-- **Disjoint 3-Vertex Block Splicing**: splicing pairwise distinct outside vertices `z ∉ L` into
a subset of the `L.length / 3` consecutive 3-vertex blocks `(L[3j], L[3j+1], L[3j+2])` (whenever
`H` links `z` to `L[3j+1]` and to `L[3j]` or `L[3j+2]`) produces a valid path list in `H` of length
`L.length + #{j | (splice j).isSome}`. -/
theorem IsPathList.spliceBlocks {n : ℕ} {G H : Graph (Fin n) ℕ} {L : List (Fin n)}
    (hL : IsPathList G L) (hGH : G ≤ H) (splice : Fin (L.length / 3) → Option (Fin n))
    (hout : ∀ (j : Fin (L.length / 3)) (z : Fin n), splice j = some z → z ∉ L)
    (hinj : ∀ (j₁ j₂ : Fin (L.length / 3)) (z : Fin n),
      splice j₁ = some z → splice j₂ = some z → j₁ = j₂)
    (hlink : ∀ (j : Fin (L.length / 3)) (z : Fin n), splice j = some z →
      (∃ e, H.IsLink e L[3 * j.1 + 1] z) ∧
        ((∃ e, H.IsLink e L[3 * j.1] z) ∨ (∃ e, H.IsLink e L[3 * j.1 + 2] z))) :
    IsPathList H (spliceBlocksList H L splice) ∧
      (spliceBlocksList H L splice).length =
        L.length + (Finset.univ.filter fun j : Fin (L.length / 3) ↦ (splice j).isSome).card := by
  classical
  let blk : Fin (L.length / 3) → List (Fin n) :=
    fun j ↦ splicedBlock H L j.1 (by omega) (splice j)
  have hadj := isChain_adjacent_iff.mp (hL.mono hGH).2.2
  have hblk : ∀ j, IsPathList H (blk j) :=
    fun j ↦ isPathList_splicedBlock hL hGH j.1 (by omega) (splice j) (hout j) (hlink j)
  have hflat_ch : (List.ofFn blk).flatten.IsChain fun x y ↦ ∃ e, H.IsLink e x y :=
    isChain_flatten_of_blocks blk (fun j ↦ (hblk j).1) (fun j ↦ (hblk j).2.2) fun j hj ↦ by
      rw [getLast_splicedBlock, head_splicedBlock]
      simpa [Nat.mul_add] using hadj (3 * j + 2) (by omega)
  have hdrop_ch : (L.drop (3 * (L.length / 3))).IsChain fun x y ↦ ∃ e, H.IsLink e x y := by
    rw [isChain_adjacent_iff]; intro i hi; rw [List.length_drop] at hi
    rw [List.getElem_drop, List.getElem_drop]
    simpa [Nat.add_assoc] using hadj (3 * (L.length / 3) + i) (by omega)
  have hflat_nd : (List.ofFn blk).flatten.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨fun l hl ↦ let ⟨j, hj⟩ := List.mem_ofFn.mp hl; hj ▸ (hblk j).2.1, ?_⟩
    rw [List.pairwise_iff_getElem]; intro i₁ i₂ hi₁ hi₂ hlt x hx₁ hx₂
    simp only [List.length_ofFn] at hi₁ hi₂
    simp only [List.getElem_ofFn, blk, mem_splicedBlock_iff] at hx₁ hx₂
    rcases hx₁ with ⟨r₁, rfl⟩ | hs₁ <;> rcases hx₂ with ⟨r₂, h₂⟩ | hs₂
    · have := r₁.2; have := r₂.2; have := (List.Nodup.getElem_inj_iff hL.2.1).mp h₂; omega
    · exact hout ⟨i₂, hi₂⟩ _ hs₂ (List.getElem_mem _)
    · exact hout ⟨i₁, hi₁⟩ x hs₁ (h₂ ▸ List.getElem_mem _)
    · exact (Nat.ne_of_lt hlt) (Fin.mk.inj (hinj ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ x hs₁ hs₂))
  have hdisj : (List.ofFn blk).flatten.Disjoint (L.drop (3 * (L.length / 3))) := by
    intro x hx₁ hx₂
    obtain ⟨_, hl, hxl⟩ := List.mem_flatten.mp hx₁; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx₂
    rw [List.length_drop] at hidx; rw [List.getElem_drop, mem_splicedBlock_iff] at hxl
    rcases hxl with ⟨r, h⟩ | hs
    · have := r.2; have := (List.Nodup.getElem_inj_iff hL.2.1).mp h; omega
    · exact hout j _ hs (List.getElem_mem _)
  have hlen : (spliceBlocksList H L splice).length =
      L.length + (Finset.univ.filter fun j : Fin (L.length / 3) ↦ (splice j).isSome).card := by
    rw [spliceBlocksList, List.length_append, List.length_flatten, List.length_drop]
    have hmap : (List.ofFn blk).map List.length =
        List.ofFn fun j : Fin (L.length / 3) ↦ 3 + if (splice j).isSome then 1 else 0 := by
      ext idx v; simp [blk, length_splicedBlock]
    change ((List.ofFn blk).map List.length).sum + (L.length - 3 * (L.length / 3)) = _
    rw [hmap, List.sum_ofFn]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, ← Finset.card_filter]; omega
  refine ⟨⟨fun hemp ↦ ?_, List.Nodup.append hflat_nd hL.2.1.drop hdisj, ?_⟩, hlen⟩
  · have h0 := congrArg List.length hemp; rw [hlen, List.length_nil] at h0
    exact hL.1 (List.eq_nil_of_length_eq_zero (by omega))
  · rw [spliceBlocksList]; change ((List.ofFn blk).flatten ++ L.drop (3 * (L.length / 3))).IsChain _
    rw [List.isChain_append]; refine ⟨hflat_ch, hdrop_ch, fun x hx y hy ↦ ?_⟩
    rcases Nat.eq_zero_or_pos (L.length / 3) with hB0 | hBpos
    · simp [List.eq_nil_of_length_eq_zero (by simp [hB0] : (List.ofFn blk).length = 0)] at hx
    · have hdrop_ne : L.drop (3 * (L.length / 3)) ≠ [] := fun hemp ↦ by simp [hemp] at hy
      have hdrop_pos : 3 * (L.length / 3) < L.length :=
        Nat.lt_of_not_ge fun hge ↦ hdrop_ne (List.drop_eq_nil_of_le hge)
      obtain ⟨k, hk⟩ : ∃ k, L.length / 3 = k + 1 := ⟨L.length / 3 - 1, by omega⟩
      have hx_eq : x = L[3 * (L.length / 3) - 1] := by
        let blk' : Fin (k + 1) → List (Fin n) := fun j ↦ blk ⟨j.1, by omega⟩
        have hlast_ne : blk' (Fin.last k) ≠ [] := (hblk ⟨k, by omega⟩).1
        have hof : List.ofFn blk = List.ofFn blk' :=
          List.ext_getElem (by simp [hk]) fun _ _ _ ↦ by rw [List.getElem_ofFn, List.getElem_ofFn]
        rw [hof, ofFn_snoc blk', List.flatten_append, List.flatten_singleton,
          List.getLast?_append_of_ne_nil _ hlast_ne, List.getLast?_eq_some_getLast hlast_ne,
          Option.mem_def, Option.some.injEq] at hx
        rw [← hx]; dsimp only [blk', Fin.last]; rw [getLast_splicedBlock]; simp only; congr 1; omega
      rw [List.head?_eq_some_head hdrop_ne, Option.mem_def, Option.some.injEq] at hy
      rw [hx_eq, ← hy, List.head_drop]
      have hidx : 3 * (L.length / 3) - 1 + 1 = 3 * (L.length / 3) := by omega
      simpa [hidx] using hadj (3 * (L.length / 3) - 1) (by omega)

/-- **Prefix-Reversal Hamiltonian Cycle Closing**: given a spanning path `L` (`L.length = n`,
`IsPathList G₀ L`) in `G₀ ≤s H` (`V(H) = Set.univ`), an index `1 ≤ j < n`, a chord `e₁` in `H`
joining `L[0]` and `L[j]`, and a distinct closing edge `e₂ ∉ E(G₀)` (`e₁ ≠ e₂`) joining `L[j - 1]`
and `L[n - 1]`, `H` satisfies `hamiltonianProp`. -/
theorem hamiltonianProp_of_prefixReversal {n : ℕ} {G₀ H : Graph (Fin n) ℕ} (hGH : G₀ ≤s H)
    (hVH : V(H) = Set.univ) {L : List (Fin n)} (hL : IsPathList G₀ L) (hlen : L.length = n)
    {j : ℕ} (hj_pos : 1 ≤ j) (hj_lt : j < n) {e₁ e₂ : ℕ} (he₁₂ : e₁ ≠ e₂) (he₂_not : e₂ ∉ E(G₀))
    (hlink₁ : H.IsLink e₁ (L[0]'(by omega)) (L[j]'(by omega)))
    (hlink₂ : H.IsLink e₂ (L[j - 1]'(by omega)) (L[n - 1]'(by omega))) :
    hamiltonianProp H := by
  have hadj := isChain_adjacent_iff.mp hL.2.2
  let pref := L.take j; let suff := L.drop j
  have hpref_ne : pref ≠ [] := by simp [pref, hL.1]; omega
  have hsuff_ne : suff ≠ [] := fun hemp ↦ by
    have hs : suff.length = L.length - j := List.length_drop
    rw [hemp, List.length_nil] at hs; omega
  have hpref_path : IsPathList G₀ pref := ⟨hpref_ne, hL.2.1.take, isChain_adjacent_iff.mpr
    fun i hi ↦ by
      rw [List.length_take] at hi; simp only [pref, List.getElem_take]; exact hadj i (by omega)⟩
  have hsuff_path : IsPathList G₀ suff := ⟨hsuff_ne, hL.2.1.drop, isChain_adjacent_iff.mpr
    fun i hi ↦ by
      rw [List.length_drop] at hi; simp only [suff, List.getElem_drop]
      simpa [Nat.add_assoc] using hadj (j + i) (by omega)⟩
  have hrev_ne : pref.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hpref_ne
  obtain ⟨p_pref₀, _, hsupp_pref₀⟩ :=
    exists_walk_of_isPathList_aux pref.reverse hrev_ne (isPathList_reverse.mpr hpref_path)
  obtain ⟨p_suff₀, _, hsupp_suff₀⟩ := exists_walk_of_isPathList_aux suff hsuff_ne hsuff_path
  have hhead_rev : pref.reverse.head hrev_ne = L[j - 1]'(by omega) := by
    rw [List.head_reverse hrev_ne, List.getLast_eq_getElem]
    simp [pref, Nat.min_eq_left (Nat.le_of_lt (by omega : j < L.length))]
  have hlast_rev : pref.reverse.getLast hrev_ne = L[0]'(by omega) := by
    rw [List.getLast_reverse hrev_ne, List.head_eq_getElem]; simp [pref]
  have hhead_suff : suff.head hsuff_ne = L[j]'(by omega) := by
    rw [List.head_eq_getElem]; simp [suff]
  have hlast_suff : suff.getLast hsuff_ne = L[n - 1]'(by omega) := by
    rw [List.getLast_eq_getElem]; simp only [suff, List.length_drop, List.getElem_drop]
    congr 1; omega
  let p_rot : H.Walk (L[j - 1]'(by omega)) (L[n - 1]'(by omega)) :=
    ((p_pref₀.mapLe hGH.le).copy hhead_rev hlast_rev).append
      (hlink₁.toWalk.append ((p_suff₀.mapLe hGH.le).copy hhead_suff hlast_suff))
  have hsupp_rot : p_rot.support = pref.reverse ++ suff := by
    simp only [p_rot, Walk.support_append, Walk.support_copy, Walk.support_mapLe_eq_support,
      hsupp_pref₀, hsupp_suff₀, IsLink.support_toWalk]
    have hcons : suff = (L[j]'(by omega)) :: suff.tail := by
      rw [← hhead_suff, List.cons_head_tail hsuff_ne]
    simp [← hcons]
  have hperm : p_rot.support.Perm L := by
    rw [hsupp_rot, ← List.take_append_drop j L]
    exact List.Perm.append_right suff (List.reverse_perm pref)
  have he₂_not_edges : e₂ ∉ p_rot.edges := by
    simp only [p_rot, Walk.edges_append, Walk.edges_copy, Walk.edges_mapLe_eq_edges,
      IsLink.edges_toWalk, List.mem_append, List.mem_singleton]
    rintro (h1 | rfl | h2)
    exacts [he₂_not (p_pref₀.edges_subset_edgeSet h1), he₁₂ rfl,
      he₂_not (p_suff₀.edges_subset_edgeSet h2)]
  rw [hamiltonianProp_def]
  refine ⟨L[n - 1]'(by omega), hVH ▸ Set.mem_univ _, .cons e₂ hlink₂.symm p_rot,
    (Walk.cons_isCycle_iff e₂ hlink₂.symm p_rot).mpr
      ⟨(Walk.isPath_def p_rot).mpr (hperm.nodup_iff.mpr hL.2.1), he₂_not_edges⟩, fun v _ ↦ ?_⟩
  have huniv : L.toFinset = Finset.univ := Finset.eq_univ_of_card L.toFinset
    (((List.toFinset_card_of_nodup hL.2.1).trans hlen).trans (Fintype.card_fin n).symm)
  rw [Walk.support_cons]
  exact List.mem_cons_of_mem _
    (hperm.mem_iff.mpr (List.mem_toFinset.mp (huniv ▸ Finset.mem_univ v)))

/-- Concrete non-vacuity and sharpness benchmark on `Fin 4`: starting from `0 - 1 - 2 - 3`, adding
chord `(0, 2)` at round `3` and closing edge `(1, 3)` at round `4` yields a Hamiltonian multigraph,
whereas stopping after round `3` is non-Hamiltonian. -/
theorem semiRandomGraphOfHist_fin_four_prefixReversal :
    let hist : Fin 5 → Fin 4 × Fin 4 := ![(0, 1), (1, 2), (2, 3), (0, 2), (1, 3)]
    let hist₄ : Fin 4 → Fin 4 × Fin 4 := hist ∘ Fin.castLE (by decide : 4 ≤ 5)
    hamiltonianProp (semiRandomGraphOfHist hist) ∧
      (semiRandomGraphOfHist hist).toSimpleGraph.IsHamiltonian ∧
      ¬hamiltonianProp (semiRandomGraphOfHist hist₄) := by
  dsimp only
  let hist : Fin 5 → Fin 4 × Fin 4 := ![(0, 1), (1, 2), (2, 3), (0, 2), (1, 3)]
  let hist₃ : Fin 3 → Fin 4 × Fin 4 := hist ∘ Fin.castLE (by decide : 3 ≤ 5)
  let hist₄ : Fin 4 → Fin 4 × Fin 4 := hist ∘ Fin.castLE (by decide : 4 ≤ 5)
  have hL : IsPathList (semiRandomGraphOfHist hist₃) [0, 1, 2, 3] :=
    ⟨by simp, by decide, by
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨⟨0, (isLink_semiRandomGraphOfHist hist₃).mpr ⟨by omega, by simp [hist₃, hist]⟩⟩,
        ⟨1, (isLink_semiRandomGraphOfHist hist₃).mpr ⟨by omega, by simp [hist₃, hist]⟩⟩,
        ⟨2, (isLink_semiRandomGraphOfHist hist₃).mpr ⟨by omega, by simp [hist₃, hist]⟩⟩⟩⟩
  have hham : hamiltonianProp (semiRandomGraphOfHist hist) :=
    hamiltonianProp_of_prefixReversal
      (semiRandomGraphOfHist_castLE_isSpanningSubgraph (by decide : 3 ≤ 5) hist)
      (vertexSet_semiRandomGraphOfHist hist) hL rfl (j := 2) (by omega) (by omega)
      (e₁ := 3) (e₂ := 4) (by omega) (by simp)
      ((isLink_semiRandomGraphOfHist hist).mpr ⟨by omega, by simp [hist]⟩)
      ((isLink_semiRandomGraphOfHist hist).mpr ⟨by omega, by simp [hist]⟩)
  refine ⟨hham, (hamiltonianProp_iff_toSimpleGraph_isHamiltonian (by omega)
    (vertexSet_semiRandomGraphOfHist hist)).mp hham, fun hham₄ ↦ ?_⟩
  have hdeg2 := (minDegreeProp_def 2 _).mp hham₄.minDegreeProp_two (3 : Fin 4) (by simp)
  change 2 ≤ (semiRandomGraphOfHist hist₄).degree (3 : Fin 4) at hdeg2
  rw [degree_semiRandomGraphOfHist] at hdeg2
  have hc1 : (Finset.univ.filter fun s : Fin 4 ↦ (hist₄ s).1 = (3 : Fin 4)).card = 0 := by decide
  have hc2 : (Finset.univ.filter fun s : Fin 4 ↦ (hist₄ s).2 = (3 : Fin 4)).card = 1 := by decide
  omega

/-- Maximum number of vertices visited by a simple path in `G : Graph (Fin n) ℕ`. -/
noncomputable def maxPathLen {n : ℕ} (G : Graph (Fin n) ℕ) : ℕ :=
  sSup {k : ℕ | ∃ L : List (Fin n), IsPathList G L ∧ L.length = k}

private lemma bddAbove_pathLengths {n : ℕ} (G : Graph (Fin n) ℕ) :
    BddAbove {k : ℕ | ∃ L : List (Fin n), IsPathList G L ∧ L.length = k} :=
  ⟨n, fun _ ⟨_, hL, hk⟩ ↦ hk ▸ hL.2.1.length_le_card.trans_eq (Fintype.card_fin n)⟩

private lemma maxPathLen_mem {n : ℕ} [NeZero n] (G : Graph (Fin n) ℕ) :
    maxPathLen G ∈ {k : ℕ | ∃ L : List (Fin n), IsPathList G L ∧ L.length = k} :=
  Nat.sSup_mem ⟨1, [0], isPathList_singleton G 0, rfl⟩ (bddAbove_pathLengths G)

/-- Canonical maximum-length path list in `G : Graph (Fin n) ℕ`. -/
noncomputable def longestPathList {n : ℕ} [NeZero n] (G : Graph (Fin n) ℕ) :
    List (Fin n) := Classical.choose (maxPathLen_mem G)

/-- `longestPathList G` is a valid path list in `G`. -/
theorem isPathList_longestPathList {n : ℕ} [NeZero n] (G : Graph (Fin n) ℕ) :
    IsPathList G (longestPathList G) := (Classical.choose_spec (maxPathLen_mem G)).1

/-- `(longestPathList G).length` equals `maxPathLen G`. -/
theorem length_longestPathList {n : ℕ} [NeZero n] (G : Graph (Fin n) ℕ) :
    (longestPathList G).length = maxPathLen G := (Classical.choose_spec (maxPathLen_mem G)).2

/-- Every path list in `G` has length at most `maxPathLen G`. -/
theorem le_maxPathLen_of_isPathList {n : ℕ} {G : Graph (Fin n) ℕ}
    {L : List (Fin n)} (hL : IsPathList G L) : L.length ≤ maxPathLen G :=
  le_csSup (bddAbove_pathLengths G) ⟨L, hL, rfl⟩

/-- `maxPathLen G ≤ n` for every `G : Graph (Fin n) ℕ`. -/
theorem maxPathLen_le {n : ℕ} [NeZero n] (G : Graph (Fin n) ℕ) : maxPathLen G ≤ n := by
  rw [← length_longestPathList]
  exact (isPathList_longestPathList G).2.1.length_le_card.trans_eq (Fintype.card_fin n)

/-- Monotonicity of `maxPathLen` along `G ≤ H`. -/
theorem maxPathLen_mono {n : ℕ} [NeZero n] {G H : Graph (Fin n) ℕ} (hGH : G ≤ H) :
    maxPathLen G ≤ maxPathLen H := by
  rw [← length_longestPathList G]
  exact le_maxPathLen_of_isPathList ((isPathList_longestPathList G).mono hGH)

/-- `hasPathOrderGe m G` holds iff `m ≤ maxPathLen G`. -/
theorem hasPathOrderGe_iff_le_maxPathLen {m n : ℕ} [NeZero n] (G : Graph (Fin n) ℕ) :
    hasPathOrderGe m G ↔ m ≤ maxPathLen G := by
  rw [hasPathOrderGe_iff_exists_isPathList]
  exact ⟨fun ⟨_, hL, hm⟩ ↦ hm.trans (le_maxPathLen_of_isPathList hL),
    fun hm ↦ ⟨longestPathList G, isPathList_longestPathList G,
      hm.trans_eq (length_longestPathList G).symm⟩⟩

end CombinatorialPaths

/-! ### Section 2: Stopped Window Chernoff Engine and Schedule Combinators -/

section WindowEngine

/-- Concatenate strategy `S₁` (for `t < t₁`) with continuation strategy `S₂` (for `t ≥ t₁`). -/
noncomputable def SemiRandomStrategy.appendAfter (t₁ : ℕ) {n k : ℕ}
    (S₁ S₂ : SemiRandomStrategy n k) : SemiRandomStrategy n k where
  choose t hist sq := if t < t₁ then S₁.choose t hist sq else S₂.choose t hist sq

@[simp] theorem SemiRandomStrategy.appendAfter_choose_lt {t₁ n k t : ℕ} (ht : t < t₁)
    (S₁ S₂ : SemiRandomStrategy n k) (hist : Fin t → Fin n × Fin n) (sq : Fin k → Fin n) :
    (S₁.appendAfter t₁ S₂).choose t hist sq = S₁.choose t hist sq := by
  simp [SemiRandomStrategy.appendAfter, ht]

@[simp] theorem SemiRandomStrategy.appendAfter_choose_ge {t₁ n k t : ℕ} (ht : t₁ ≤ t)
    (S₁ S₂ : SemiRandomStrategy n k) (hist : Fin t → Fin n × Fin n) (sq : Fin k → Fin n) :
    (S₁.appendAfter t₁ S₂).choose t hist sq = S₂.choose t hist sq := by
  simp [SemiRandomStrategy.appendAfter, Nat.not_lt.mpr ht]

private lemma historyPMF_eq_of_choose_eq {n k : ℕ} [NeZero n] {S₁ S₂ : SemiRandomStrategy n k} :
    ∀ {T : ℕ}, (∀ t < T, S₁.choose t = S₂.choose t) → S₁.historyPMF T = S₂.historyPMF T
  | 0, _ => by rw [SemiRandomStrategy.historyPMF_zero, SemiRandomStrategy.historyPMF_zero]
  | T + 1, h => by
      rw [SemiRandomStrategy.historyPMF_succ, SemiRandomStrategy.historyPMF_succ,
        historyPMF_eq_of_choose_eq fun t ht ↦ h t (Nat.lt_succ_of_lt ht), h T (Nat.lt_succ_self T)]

@[simp] theorem SemiRandomStrategy.historyPMF_appendAfter_self (t₁ : ℕ) {n k : ℕ} [NeZero n]
    (S₁ S₂ : SemiRandomStrategy n k) :
    (S₁.appendAfter t₁ S₂).historyPMF t₁ = S₁.historyPMF t₁ :=
  historyPMF_eq_of_choose_eq fun _ ht ↦ funext fun _ ↦ funext fun _ ↦
    SemiRandomStrategy.appendAfter_choose_lt ht S₁ S₂ _ _

/-- Preimage probability invariance under `Fin.castLE` on `historyPMF`. -/
theorem historyPMF_measureReal_preimage_castLE {n k t₁ t₂ : ℕ} [NeZero n] (hle : t₁ ≤ t₂)
    (S : SemiRandomStrategy n k) (E : Set (Fin t₁ → Fin n × Fin n)) :
    (S.historyPMF t₂).toMeasure.real {hist | hist ∘ Fin.castLE hle ∈ E} =
      (S.historyPMF t₁).toMeasure.real E := by
  rw [Measure.real_def, Measure.real_def, ← S.map_trajEdges_trajMeasure t₂,
    ← S.map_trajEdges_trajMeasure t₁,
    Measure.map_apply (measurable_trajEdges_prefix t₂) MeasurableSet.of_discrete,
    Measure.map_apply (measurable_trajEdges_prefix t₁) MeasurableSet.of_discrete]; rfl

private noncomputable def pmfExpect {α : Type*} [Fintype α] (p : PMF α) (F : α → ℝ) : ℝ :=
  ∑ a : α, (p a).toReal * F a

private lemma pmfExpect_pure {α : Type*} [Fintype α] (a₀ : α) (F : α → ℝ) :
    pmfExpect (PMF.pure a₀) F = F a₀ := by
  classical
  rw [pmfExpect, Fintype.sum_eq_single a₀]; · simp
  intro a ha; simp [PMF.pure_apply, ha]

private lemma pmfExpect_bind {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) (g : α → PMF β)
    (F : β → ℝ) : pmfExpect (p.bind g) F = ∑ a : α, (p a).toReal * pmfExpect (g a) F := by
  have hbind : ∀ b : β, ((p.bind g) b).toReal = ∑ a : α, (p a).toReal * (g a b).toReal := fun b ↦ by
    have hts : (∑' a : α, p a * g a b) = ∑ a : α, p a * g a b := tsum_fintype _
    rw [PMF.bind_apply, hts, ENNReal.toReal_sum fun _ _ ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
  simp_rw [pmfExpect, hbind, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp_rw [mul_assoc, ← Finset.mul_sum]

private lemma pmfExpect_le_const {α : Type*} [Fintype α] (p : PMF α) {F : α → ℝ} {C : ℝ}
    (hF : ∀ a, F a ≤ C) : pmfExpect p F ≤ C := by
  have hts : (∑' a : α, p a) = ∑ a : α, p a := tsum_fintype _
  have hsum1 : ∑ a : α, (p a).toReal = 1 := by
    rw [← ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top _ _, ← hts, p.tsum_coe, ENNReal.toReal_one]
  calc
    pmfExpect p F ≤ ∑ a : α, (p a).toReal * C :=
      Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hF a) ENNReal.toReal_nonneg
    _ = (∑ a : α, (p a).toReal) * C := (Finset.sum_mul _ _ C).symm
    _ = C := by rw [hsum1, one_mul]

private lemma measureReal_le_pmfExpect {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (p : PMF α) (E : Set α) {F : α → ℝ} (hF0 : ∀ a, 0 ≤ F a)
    (hFE : ∀ a ∈ E, 1 ≤ F a) : p.toMeasure.real E ≤ pmfExpect p F := by
  classical
  rw [Measure.real_def, PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum fun a _ ↦ by by_cases ha : a ∈ E <;> simp [ha, PMF.apply_ne_top], pmfExpect]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  by_cases ha : a ∈ E
  · simp only [Set.indicator_of_mem ha]
    simpa using mul_le_mul_of_nonneg_left (hFE a ha) ENNReal.toReal_nonneg
  · simp only [Set.indicator_of_notMem ha, ENNReal.toReal_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (hF0 a)

private lemma pmfExpect_historyPMF_succ_of_pure {n k : ℕ} [NeZero n] (S : SemiRandomStrategy n k)
    (t : ℕ) (ch : (Fin t → Fin n × Fin n) → (Fin k → Fin n) → Fin k × Fin n)
    (hch : ∀ hist sq, S.choose t hist sq = PMF.pure (ch hist sq))
    (F : (Fin (t + 1) → Fin n × Fin n) → ℝ) :
    pmfExpect (S.historyPMF (t + 1)) F = pmfExpect (S.historyPMF t) fun hist ↦
      ((n : ℝ) ^ k)⁻¹ * ∑ sq : Fin k → Fin n,
        F (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist (sq (ch hist sq).1, (ch hist sq).2)) := by
  rw [SemiRandomStrategy.historyPMF_succ, pmfExpect_bind]
  refine Finset.sum_congr rfl fun hist _ ↦ ?_; congr 1; rw [pmfExpect_bind]
  simp_rw [hch hist, PMF.pure_map, pmfExpect_pure, uniformSquaresPMF_apply,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, ← Finset.mul_sum]

/-- **Phase-Transition Stopped Window Chernoff Bound**: if over rounds `T₀, …, T₀ + R - 1` a
deterministic rule `ch` advances a monotone potential `Phi` by `≥ 1` on at least `p * n^k` square
tuples whenever `Start` holds and `Phi < M` (`M - 1 ≤ (p - ε) * R`), then the probability of
`Finish` at `T₀ + R` is at least `P(Start) - exp(-R * ε² / (2 * p))`. -/
theorem prob_window_lt_le_exp {n k : ℕ} [NeZero n] (S : SemiRandomStrategy n k) (T₀ R : ℕ)
    (ch : ∀ s : ℕ, s < R → (Fin (T₀ + s) → Fin n × Fin n) → (Fin k → Fin n) → Fin k × Fin n)
    (hch : ∀ (s : ℕ) (hs : s < R) (hist : Fin (T₀ + s) → Fin n × Fin n) (sq : Fin k → Fin n),
      S.choose (T₀ + s) hist sq = PMF.pure (ch s hs hist sq))
    (Start : (Fin T₀ → Fin n × Fin n) → Prop) (Finish : (Fin (T₀ + R) → Fin n × Fin n) → Prop)
    (Phi : ∀ s : ℕ, s ≤ R → (Fin (T₀ + s) → Fin n × Fin n) → ℕ)
    (M : ℕ) {p ε : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hε : 0 ≤ ε)
    (hM : 1 ≤ M → ((M - 1 : ℕ) : ℝ) ≤ (p - ε) * (R : ℝ))
    (hmono : ∀ (s : ℕ) (hs : s < R) (hist : Fin (T₀ + s) → Fin n × Fin n) (sq : Fin k → Fin n),
      Start (hist ∘ Fin.castLE (Nat.le_add_right T₀ s)) →
        Phi s hs.le hist ≤ Phi (s + 1) (Nat.succ_le_of_lt hs)
          (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist
            (sq (ch s hs hist sq).1, (ch s hs hist sq).2)))
    (hdrift : ∀ (s : ℕ) (hs : s < R) (hist : Fin (T₀ + s) → Fin n × Fin n),
      Start (hist ∘ Fin.castLE (Nat.le_add_right T₀ s)) → Phi s hs.le hist < M →
        p * ((n : ℝ) ^ k) ≤
          ((Finset.univ.filter fun sq : Fin k → Fin n ↦
            Phi s hs.le hist + 1 ≤ Phi (s + 1) (Nat.succ_le_of_lt hs)
              (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist
                (sq (ch s hs hist sq).1, (ch s hs hist sq).2))).card : ℝ))
    (hfin : ∀ hist : Fin (T₀ + R) → Fin n × Fin n,
      Start (hist ∘ Fin.castLE (Nat.le_add_right T₀ R)) → M ≤ Phi R le_rfl hist → Finish hist) :
    (S.historyPMF T₀).toMeasure.real {hist₀ | Start hist₀} -
        Real.exp (-(R : ℝ) * ε ^ 2 / (2 * p)) ≤
      (S.historyPMF (T₀ + R)).toMeasure.real {hist | Finish hist} := by
  classical
  let Bad : Set (Fin (T₀ + R) → Fin n × Fin n) :=
    {hist | Start (hist ∘ Fin.castLE (Nat.le_add_right T₀ R)) ∧ Phi R le_rfl hist < M}
  have hbad : (S.historyPMF (T₀ + R)).toMeasure.real Bad ≤
      Real.exp (-(R : ℝ) * ε ^ 2 / (2 * p)) := by
    rcases Nat.eq_zero_or_pos M with rfl | hMpos
    · have hemp : Bad = ∅ := by ext; simp [Bad]
      rw [hemp, measureReal_empty]; exact (Real.exp_pos _).le
    set u : ℝ := ε / p; have hu : 0 ≤ u := div_nonneg hε hp0.le
    let qF : ℝ := 1 - p + p * Real.exp (-u)
    have hqF_nn : 0 ≤ qF := by
      dsimp only [qF]; linarith [sub_nonneg.mpr hp1, mul_nonneg hp0.le (Real.exp_pos (-u)).le]
    let ψ : ∀ s : ℕ, s ≤ R → (Fin (T₀ + s) → Fin n × Fin n) → ℝ := fun s hs hist ↦
      if Start (hist ∘ Fin.castLE (Nat.le_add_right T₀ s)) ∧ Phi s hs hist < M then
        Real.exp (-u * (Phi s hs hist : ℝ)) else 0
    have hψ_nn : ∀ s hs hist, 0 ≤ ψ s hs hist := fun s hs hist ↦ by
      dsimp only [ψ]; split_ifs; exacts [(Real.exp_pos _).le, le_rfl]
    have hind : ∀ (s : ℕ) (hs : s ≤ R), pmfExpect (S.historyPMF (T₀ + s)) (ψ s hs) ≤ qF ^ s := by
      intro s; induction s with
      | zero =>
        intro hs; rw [pow_zero]; refine pmfExpect_le_const _ fun hist ↦ ?_
        dsimp only [ψ]; split_ifs
        · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu)
            (Nat.cast_nonneg _))
        · exact zero_le_one
      | succ s ih =>
        intro hs; have hs_lt : s < R := Nat.lt_of_succ_le hs
        change pmfExpect (S.historyPMF ((T₀ + s) + 1)) (ψ (s + 1) hs) ≤ qF ^ (s + 1)
        rw [pmfExpect_historyPMF_succ_of_pure S (T₀ + s) (ch s hs_lt) (hch s hs_lt)]
        have hstep : ∀ hist : Fin (T₀ + s) → Fin n × Fin n,
            ((n : ℝ) ^ k)⁻¹ * (∑ sq : Fin k → Fin n,
              ψ (s + 1) hs (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist
                (sq (ch s hs_lt hist sq).1, (ch s hs_lt hist sq).2))) ≤
              qF * ψ s hs_lt.le hist := fun hist ↦ by
          have hpref : ∀ uv : Fin n × Fin n,
              (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv) ∘
                Fin.castLE (Nat.le_add_right T₀ (s + 1)) =
                hist ∘ Fin.castLE (Nat.le_add_right T₀ s) := fun uv ↦ funext fun i ↦
            Fin.snoc_castSucc (α := fun _ ↦ Fin n × Fin n) uv hist
              (Fin.castLE (Nat.le_add_right T₀ s) i)
          by_cases hact :
              Start (hist ∘ Fin.castLE (Nat.le_add_right T₀ s)) ∧ Phi s hs_lt.le hist < M
          · have hψ_eq : ψ s hs_lt.le hist = Real.exp (-u * (Phi s hs_lt.le hist : ℝ)) := by
              dsimp only [ψ]; simp [hact]
            let Good : Finset (Fin k → Fin n) := Finset.univ.filter fun sq : Fin k → Fin n ↦
              Phi s hs_lt.le hist + 1 ≤ Phi (s + 1) hs (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist
                (sq (ch s hs_lt hist sq).1, (ch s hs_lt hist sq).2))
            have hterm : ∀ sq : Fin k → Fin n,
                ψ (s + 1) hs (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist
                  (sq (ch s hs_lt hist sq).1, (ch s hs_lt hist sq).2)) ≤
                  (if sq ∈ Good then Real.exp (-u) else 1) * ψ s hs_lt.le hist := fun sq ↦ by
              by_cases hsq : sq ∈ Good <;>
                (simp only [hsq, ↓reduceIte, one_mul, hψ_eq]; dsimp only [ψ]; rw [hpref]; split_ifs)
              · rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
                have h1 : ((Phi s hs_lt.le hist + 1 : ℕ) : ℝ) ≤ _ :=
                  Nat.cast_le.mpr (Finset.mem_filter.mp hsq).2
                push_cast at h1; nlinarith
              · exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
              · refine Real.exp_le_exp.mpr ?_
                have h0 : (Phi s hs_lt.le hist : ℝ) ≤ _ :=
                  Nat.cast_le.mpr (hmono s hs_lt hist sq hact.1)
                nlinarith
              · exact (Real.exp_pos _).le
            have hsum_le : (∑ sq : Fin k → Fin n,
                ψ (s + 1) hs (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist
                  (sq (ch s hs_lt hist sq).1, (ch s hs_lt hist sq).2))) ≤
                ((n : ℝ) ^ k - (Good.card : ℝ) * (1 - Real.exp (-u))) * ψ s hs_lt.le hist := by
              calc
                _ ≤ ∑ sq : Fin k → Fin n,
                    (if sq ∈ Good then Real.exp (-u) else 1) * ψ s hs_lt.le hist :=
                  Finset.sum_le_sum fun sq _ ↦ hterm sq
                _ = (∑ sq : Fin k → Fin n,
                    ((1 : ℝ) - if sq ∈ Good then 1 - Real.exp (-u) else 0)) *
                    ψ s hs_lt.le hist := by
                  rw [← Finset.sum_mul]; congr 1
                  exact Finset.sum_congr rfl fun sq _ ↦ by split_ifs <;> ring
                _ = ((n : ℝ) ^ k - (Good.card : ℝ) * (1 - Real.exp (-u))) * ψ s hs_lt.le hist := by
                  congr 1
                  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
                    Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_one,
                    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
                    Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
            have h1m : 0 ≤ 1 - Real.exp (-u) :=
              sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu))
            have hnk_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr (NeZero.pos n)) k
            have hcoef : (n : ℝ) ^ k - (Good.card : ℝ) * (1 - Real.exp (-u)) ≤
                (n : ℝ) ^ k * qF := by
              have hmul := mul_le_mul_of_nonneg_right (hdrift s hs_lt hist hact.1 hact.2) h1m
              dsimp only [qF]; nlinarith
            calc
              ((n : ℝ) ^ k)⁻¹ * ∑ sq : Fin k → Fin n, _
                ≤ ((n : ℝ) ^ k)⁻¹ * (((n : ℝ) ^ k * qF) * ψ s hs_lt.le hist) :=
                  mul_le_mul_of_nonneg_left (hsum_le.trans
                    (mul_le_mul_of_nonneg_right hcoef (hψ_nn s hs_lt.le hist)))
                    (inv_nonneg.mpr hnk_pos.le)
              _ = qF * ψ s hs_lt.le hist := by field_simp [hnk_pos.ne']
          · have hψ0 : ψ s hs_lt.le hist = 0 := by dsimp only [ψ]; simp [hact]
            have hall0 : ∀ sq : Fin k → Fin n,
                ψ (s + 1) hs (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist
                  (sq (ch s hs_lt hist sq).1, (ch s hs_lt hist sq).2)) = 0 := fun sq ↦ by
              dsimp only [ψ]; rw [hpref]
              have hnot : ¬ (Start (hist ∘ Fin.castLE (Nat.le_add_right T₀ s)) ∧
                  Phi (s + 1) hs (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist
                    (sq (ch s hs_lt hist sq).1, (ch s hs_lt hist sq).2)) < M) :=
                fun ⟨hst, hlt'⟩ ↦ hact ⟨hst, (hmono s hs_lt hist sq hst).trans_lt hlt'⟩
              simp [hnot]
            simp [hall0, hψ0]
        calc
          pmfExpect (S.historyPMF (T₀ + s)) _
            ≤ pmfExpect (S.historyPMF (T₀ + s)) (fun hist ↦ qF * ψ s hs_lt.le hist) :=
              Finset.sum_le_sum fun hist _ ↦
                mul_le_mul_of_nonneg_left (hstep hist) ENNReal.toReal_nonneg
          _ = qF * pmfExpect (S.historyPMF (T₀ + s)) (ψ s hs_lt.le) := by
              simp_rw [pmfExpect, ← mul_assoc, mul_comm _ qF, mul_assoc, ← Finset.mul_sum]
          _ ≤ qF ^ (s + 1) := by
              rw [pow_succ']; exact mul_le_mul_of_nonneg_left (ih hs_lt.le) hqF_nn
    let scale : ℝ := Real.exp (u * ((p - ε) * (R : ℝ)))
    have hmarkov : (S.historyPMF (T₀ + R)).toMeasure.real Bad ≤
        scale * pmfExpect (S.historyPMF (T₀ + R)) (ψ R le_rfl) := by
      have hle := measureReal_le_pmfExpect (S.historyPMF (T₀ + R)) Bad
        (F := fun hist ↦ scale * ψ R le_rfl hist)
        (fun hist ↦ mul_nonneg (Real.exp_pos _).le (hψ_nn R le_rfl hist)) fun hist hmem ↦ by
          have hmem' : Start (hist ∘ Fin.castLE (Nat.le_add_right T₀ R)) ∧
              Phi R le_rfl hist < M := hmem
          have hψ_val : ψ R le_rfl hist = Real.exp (-u * (Phi R le_rfl hist : ℝ)) := by
            dsimp only [ψ]; simp [hmem'.1, hmem'.2]
          rw [hψ_val]; dsimp only [scale]; rw [← Real.exp_add]
          have hlt_phi : Phi R le_rfl hist < M := hmem'.2
          have hphi_le : (Phi R le_rfl hist : ℝ) ≤ ((M - 1 : ℕ) : ℝ) :=
            Nat.cast_le.mpr (by omega)
          have hM_le := hM hMpos
          exact Real.one_le_exp (by nlinarith)
      refine hle.trans_eq ?_
      simp_rw [pmfExpect, ← mul_assoc, mul_comm _ scale, mul_assoc, ← Finset.mul_sum]
    calc
      (S.historyPMF (T₀ + R)).toMeasure.real Bad
        ≤ scale * qF ^ R :=
          hmarkov.trans (mul_le_mul_of_nonneg_left (hind R le_rfl) (Real.exp_pos _).le)
      _ = (Real.exp (u * (p - ε)) * qF) ^ R := by
          dsimp only [scale]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      _ ≤ Real.exp (-(ε ^ 2 / (2 * p))) ^ R :=
          pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le hqF_nn)
            (ProbabilityTheory.exp_mul_one_sub_add_mul_exp_neg_le hp0 hε) R
      _ = Real.exp (-(R : ℝ) * ε ^ 2 / (2 * p)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  let μ := (S.historyPMF (T₀ + R)).toMeasure
  let A : Set (Fin (T₀ + R) → Fin n × Fin n) :=
    {hist | Start (hist ∘ Fin.castLE (Nat.le_add_right T₀ R))}
  have hsub : A ⊆ {hist | Finish hist} ∪ Bad := fun hist hA ↦
    if hlt : Phi R le_rfl hist < M then Or.inr ⟨hA, hlt⟩
    else Or.inl (hfin hist hA (Nat.le_of_not_lt hlt))
  have hA_eq : μ.real A = (S.historyPMF T₀).toMeasure.real {hist₀ | Start hist₀} :=
    historyPMF_measureReal_preimage_castLE (Nat.le_add_right T₀ R) S {hist₀ | Start hist₀}
  have hunion : μ.real A ≤ μ.real {hist | Finish hist} + μ.real Bad :=
    (measureReal_mono hsub (measure_ne_top μ _)).trans
      (measureReal_union_le {hist | Finish hist} Bad)
  linarith

private lemma card_squares_first_mem {n k : ℕ} [NeZero n] [NeZero k] (U : Finset (Fin n)) :
    ((U.card : ℝ) / (n : ℝ)) * ((n : ℝ) ^ k) =
      ((Finset.univ.filter fun sq : Fin k → Fin n ↦ sq ⟨0, NeZero.pos k⟩ ∈ U).card : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel (NeZero.pos k)).symm⟩
  have hbij : (Finset.univ.filter fun sq : Fin (m + 1) → Fin n ↦ sq ⟨0, NeZero.pos _⟩ ∈ U).card =
      (U ×ˢ (Finset.univ : Finset (Fin m → Fin n))).card :=
    Finset.card_bij (fun sq _ ↦ (sq 0, fun j : Fin m ↦ sq j.succ))
      (fun sq hsq ↦ Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hsq).2, Finset.mem_univ _⟩)
      (fun _ _ _ _ heq ↦ funext fun i ↦
        Fin.cases (Prod.mk.inj heq).1 (fun j ↦ congrFun (Prod.mk.inj heq).2 j) i)
      (fun pair hp ↦ ⟨Fin.cons pair.1 pair.2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_product.mp hp).1⟩,
        by ext <;> simp⟩)
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, pow_succ', ← mul_assoc,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]

/-- Contiguous slice `hist[T₀ .. T₀ + s)` of a round history. -/
def histSlice {n t : ℕ} (hist : Fin t → Fin n × Fin n) (T₀ s : ℕ) (h : T₀ + s ≤ t) :
    List (Fin n × Fin n) := List.ofFn fun r : Fin s ↦ hist ⟨T₀ + r.1, by omega⟩

@[simp] theorem histSlice_zero {n t : ℕ} (hist : Fin t → Fin n × Fin n) (T₀ : ℕ)
    (h : T₀ + 0 ≤ t) : histSlice hist T₀ 0 h = [] := (rfl)

/-- Defining equation of `histSlice`. -/
theorem histSlice_def {n t : ℕ} (hist : Fin t → Fin n × Fin n) (T₀ s : ℕ) (h : T₀ + s ≤ t) :
    histSlice hist T₀ s h = List.ofFn fun r : Fin s ↦ hist ⟨T₀ + r.1, by omega⟩ := (rfl)

/-- Congruence for `histSlice` when start index and slice length are equal. -/
theorem histSlice_congr {n t : ℕ} (hist : Fin t → Fin n × Fin n) {T₁ T₂ s₁ s₂ : ℕ}
    (h₁ : T₁ + s₁ ≤ t) (h₂ : T₂ + s₂ ≤ t) (hT : T₁ = T₂) (hs : s₁ = s₂) :
    histSlice hist T₁ s₁ h₁ = histSlice hist T₂ s₂ h₂ := by
  subst hT; subst hs; rfl

theorem histSlice_castLE {n t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (hist : Fin t₂ → Fin n × Fin n)
    (T₀ s : ℕ) (h : T₀ + s ≤ t₁) :
    histSlice (hist ∘ Fin.castLE hle) T₀ s h = histSlice hist T₀ s (h.trans hle) := (rfl)

theorem histSlice_snoc {n T₀ s : ℕ} (hist : Fin (T₀ + s) → Fin n × Fin n)
    (uv : Fin n × Fin n) :
    histSlice (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist uv) T₀ (s + 1) le_rfl =
      histSlice hist T₀ s le_rfl ++ [uv] := by
  rw [histSlice, ofFn_snoc]; congr 1
  · congr 1; funext r
    exact Fin.snoc_castSucc (α := fun _ ↦ Fin n × Fin n) uv hist ⟨T₀ + r.1, by omega⟩
  · simp only [Fin.val_last]
    have hlast : (⟨T₀ + s, by omega⟩ : Fin (T₀ + (s + 1))) = Fin.last (T₀ + s) := Fin.ext rfl
    rw [hlast, Fin.snoc_last]

theorem exists_isLink_of_mem_histSlice {n t : ℕ} {hist : Fin t → Fin n × Fin n} {T₀ s : ℕ}
    {h : T₀ + s ≤ t} {uv : Fin n × Fin n} (hmem : uv ∈ histSlice hist T₀ s h) :
    ∃ e : ℕ, T₀ ≤ e ∧ e < T₀ + s ∧ (semiRandomGraphOfHist hist).IsLink e uv.1 uv.2 := by
  obtain ⟨r, heq⟩ := List.mem_ofFn.mp hmem
  exact ⟨T₀ + r.1, by omega, by omega,
    (isLink_semiRandomGraphOfHist hist).mpr ⟨by omega, by rw [heq]⟩⟩

/-- Deterministic 1-square window rule of duration `len` starting at round `T₀`. -/
structure WindowRule (n : ℕ) where
  /-- Number of rounds in the window. -/
  len : ℕ
  /-- Circle choice given window start `T₀`, current round `t ∈ [T₀, T₀ + len)`, history, and first
  offered square `u`. -/
  act : ∀ (T₀ t : ℕ), T₀ ≤ t → t < T₀ + len → (Fin t → Fin n × Fin n) → Fin n → Fin n

/-- Total round duration of a list of `WindowRule`s. -/
def totalWindowLen {n : ℕ} (ws : List (WindowRule n)) : ℕ := (ws.map WindowRule.len).sum

@[simp] theorem totalWindowLen_nil {n : ℕ} : totalWindowLen ([] : List (WindowRule n)) = 0 := (rfl)
@[simp] theorem totalWindowLen_cons {n : ℕ} (w : WindowRule n) (ws : List (WindowRule n)) :
    totalWindowLen (w :: ws) = w.len + totalWindowLen ws := by simp [totalWindowLen]
@[simp] theorem totalWindowLen_append {n : ℕ} (ws₁ ws₂ : List (WindowRule n)) :
    totalWindowLen (ws₁ ++ ws₂) = totalWindowLen ws₁ + totalWindowLen ws₂ := by
  simp [totalWindowLen]

/-- Execute a sequential list of `WindowRule`s starting at round `T₀`. -/
def runSchedule {n : ℕ} [NeZero n] :
    List (WindowRule n) → ℕ → ∀ t : ℕ, (Fin t → Fin n × Fin n) → Fin n → Fin n
  | [], _, _, _, _ => 0
  | w :: ws, T₀, t, hist, u =>
      if ht : t < T₀ then 0
      else if hlt : t < T₀ + w.len then w.act T₀ t (Nat.le_of_not_lt ht) hlt hist u
      else runSchedule ws (T₀ + w.len) t hist u

theorem runSchedule_window {n : ℕ} [NeZero n] (ws₁ ws₂ : List (WindowRule n))
    (w : WindowRule n) {t₁ t : ℕ} (hge : t₁ + totalWindowLen ws₁ ≤ t)
    (hlt : t < t₁ + totalWindowLen ws₁ + w.len) (hist : Fin t → Fin n × Fin n) (u : Fin n) :
    runSchedule (ws₁ ++ w :: ws₂) t₁ t hist u =
      w.act (t₁ + totalWindowLen ws₁) t hge hlt hist u := by
  induction ws₁ generalizing t₁ with
  | nil =>
    simp only [List.nil_append, totalWindowLen_nil, add_zero] at hge hlt ⊢
    simp [runSchedule, Nat.not_lt.mpr hge, hlt]
  | cons w₀ ws ih =>
    simp only [List.cons_append, totalWindowLen_cons] at hge hlt ⊢
    have h1 : ¬ t < t₁ := by omega
    have h2 : ¬ t < t₁ + w₀.len := by omega
    simp only [runSchedule, h1, h2, ↓reduceDIte]
    have heq : t₁ + w₀.len + totalWindowLen ws = t₁ + (w₀.len + totalWindowLen ws) := by omega
    simpa [heq] using ih (t₁ := t₁ + w₀.len) (by omega) (by omega)

/-- Lift a sequential `WindowRule` schedule starting at `t₁` onto any prior `k`-strategy `S₁`. -/
noncomputable def scheduleContinuation (t₁ : ℕ) {n k : ℕ} [NeZero n] [NeZero k]
    (ws : List (WindowRule n)) (S₁ : SemiRandomStrategy n k) : SemiRandomStrategy n k :=
  S₁.appendAfter t₁
    (SemiRandomStrategy.ofDet fun t hist (sq : Fin k → Fin n) ↦
      (⟨0, NeZero.pos k⟩, runSchedule ws t₁ t hist (sq ⟨0, NeZero.pos k⟩)))

/-- Window probability transition bound for any `WindowRule` inside `scheduleContinuation`. -/
theorem prob_scheduleWindow_transition {n k : ℕ} [NeZero n] [NeZero k] (t₁ : ℕ)
    (ws₁ ws₂ : List (WindowRule n)) (w : WindowRule n) (S₁ : SemiRandomStrategy n k)
    (Start : (Fin (t₁ + totalWindowLen ws₁) → Fin n × Fin n) → Prop)
    (Finish : (Fin (t₁ + totalWindowLen ws₁ + w.len) → Fin n × Fin n) → Prop)
    (Phi : ∀ s : ℕ, s ≤ w.len → (Fin (t₁ + totalWindowLen ws₁ + s) → Fin n × Fin n) → ℕ)
    (GoodU : ∀ s : ℕ, s < w.len → (Fin (t₁ + totalWindowLen ws₁ + s) → Fin n × Fin n) →
      Finset (Fin n))
    (M : ℕ) {p ε : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hε : 0 ≤ ε)
    (hM : 1 ≤ M → ((M - 1 : ℕ) : ℝ) ≤ (p - ε) * (w.len : ℝ))
    (hmono : ∀ (s : ℕ) (hs : s < w.len)
      (hist : Fin (t₁ + totalWindowLen ws₁ + s) → Fin n × Fin n) (u : Fin n),
      Start (hist ∘ Fin.castLE (Nat.le_add_right _ s)) →
        Phi s hs.le hist ≤ Phi (s + 1) (Nat.succ_le_of_lt hs)
          (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist
            (u, w.act (t₁ + totalWindowLen ws₁) (t₁ + totalWindowLen ws₁ + s)
              (Nat.le_add_right _ s) (by omega) hist u)))
    (hgood_inc : ∀ (s : ℕ) (hs : s < w.len)
      (hist : Fin (t₁ + totalWindowLen ws₁ + s) → Fin n × Fin n) (u : Fin n),
      Start (hist ∘ Fin.castLE (Nat.le_add_right _ s)) → Phi s hs.le hist < M →
        u ∈ GoodU s hs hist →
        Phi s hs.le hist + 1 ≤ Phi (s + 1) (Nat.succ_le_of_lt hs)
          (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist
            (u, w.act (t₁ + totalWindowLen ws₁) (t₁ + totalWindowLen ws₁ + s)
              (Nat.le_add_right _ s) (by omega) hist u)))
    (hgood_card : ∀ (s : ℕ) (hs : s < w.len)
      (hist : Fin (t₁ + totalWindowLen ws₁ + s) → Fin n × Fin n),
      Start (hist ∘ Fin.castLE (Nat.le_add_right _ s)) → Phi s hs.le hist < M →
        p * (n : ℝ) ≤ ((GoodU s hs hist).card : ℝ))
    (hfin : ∀ hist : Fin (t₁ + totalWindowLen ws₁ + w.len) → Fin n × Fin n,
      Start (hist ∘ Fin.castLE (Nat.le_add_right _ w.len)) → M ≤ Phi w.len le_rfl hist →
        Finish hist) :
    let S := scheduleContinuation t₁ (ws₁ ++ w :: ws₂) S₁
    (S.historyPMF (t₁ + totalWindowLen ws₁)).toMeasure.real {hist₀ | Start hist₀} -
        Real.exp (-(w.len : ℝ) * ε ^ 2 / (2 * p)) ≤
      (S.historyPMF (t₁ + totalWindowLen ws₁ + w.len)).toMeasure.real {hist | Finish hist} := by
  classical
  dsimp only
  let S := scheduleContinuation t₁ (ws₁ ++ w :: ws₂) S₁
  let T₀ := t₁ + totalWindowLen ws₁
  let ch : ∀ s : ℕ, s < w.len → (Fin (T₀ + s) → Fin n × Fin n) → (Fin k → Fin n) →
      Fin k × Fin n := fun s hs hist sq ↦
    (⟨0, NeZero.pos k⟩,
      w.act T₀ (T₀ + s) (Nat.le_add_right T₀ s) (by omega) hist (sq ⟨0, NeZero.pos k⟩))
  have hch : ∀ (s : ℕ) (hs : s < w.len) (hist : Fin (T₀ + s) → Fin n × Fin n)
      (sq : Fin k → Fin n), S.choose (T₀ + s) hist sq = PMF.pure (ch s hs hist sq) := by
    intro s hs hist sq; dsimp only [S, scheduleContinuation]
    rw [SemiRandomStrategy.appendAfter_choose_ge (by omega), SemiRandomStrategy.ofDet_choose]
    congr 2; exact runSchedule_window ws₁ ws₂ w (Nat.le_add_right T₀ s) (by omega) hist _
  refine prob_window_lt_le_exp S T₀ w.len ch hch Start Finish Phi M hp0 hp1 hε hM
    (fun s hs hist sq hst ↦ hmono s hs hist (sq ⟨0, NeZero.pos k⟩) hst)
    (fun s hs hist hst hlt ↦ ?_) hfin
  have hsub : (Finset.univ.filter fun sq : Fin k → Fin n ↦
      sq ⟨0, NeZero.pos k⟩ ∈ GoodU s hs hist) ⊆
      Finset.univ.filter fun sq : Fin k → Fin n ↦
        Phi s hs.le hist + 1 ≤ Phi (s + 1) (Nat.succ_le_of_lt hs)
          (Fin.snoc (α := fun _ ↦ Fin n × Fin n) hist
            (sq (ch s hs hist sq).1, (ch s hs hist sq).2)) := fun sq hsq ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hgood_inc s hs hist (sq ⟨0, NeZero.pos k⟩) hst hlt (Finset.mem_filter.mp hsq).2⟩
  have hcard_le : ((Finset.univ.filter fun sq : Fin k → Fin n ↦
      sq ⟨0, NeZero.pos k⟩ ∈ GoodU s hs hist).card : ℝ) ≤ _ :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  rw [← card_squares_first_mem (GoodU s hs hist)] at hcard_le
  have hp_le : p ≤ ((GoodU s hs hist).card : ℝ) / (n : ℝ) :=
    (le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos n))).mpr (hgood_card s hs hist hst hlt)
  exact (mul_le_mul_of_nonneg_right hp_le (pow_nonneg (Nat.cast_nonneg n) k)).trans hcard_le

end WindowEngine


end Papers.arxiv_2302_13330
