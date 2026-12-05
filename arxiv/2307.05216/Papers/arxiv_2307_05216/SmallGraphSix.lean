module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilien Gadouleau, David C. Kutner,
   "Words fixing the kernel network and maximum independent sets in graphs", arXiv:2307.05216
   (v1), https://arxiv.org/abs/2307.05216. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05216.SmallGraphCases

import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Small-Graph Reductions and `|V| ≤ 6` Permis Proof

This module provides reusable finite-graph kernel-evaluation, neighbor-front permutation, BFS
connectivity, twin, and simplicial-domination Boolean checkers for `Fin n`, establishes permis
existence for `(pathGraph 6)ᶜ` and `(cycleGraph 6)ᶜ`, and proves `HasPermis G` for every finite
simple graph `G` on at most `6` vertices.

## Main declarations

- `Papers.arxiv_2307_05216.exists_neighborFrontEquiv`
- `Papers.arxiv_2307_05216.reachStep`
- `Papers.arxiv_2307_05216.reachStep_iterate_eq_true_of_connected`
- `Papers.arxiv_2307_05216.isSimplicial_of_listPairAll`
- `Papers.arxiv_2307_05216.hasPermis_pathGraph_compl_six`
- `Papers.arxiv_2307_05216.hasPermis_cycleGraph_compl_six`
- `Papers.arxiv_2307_05216.hasPermis_fin_six`
- `Papers.arxiv_2307_05216.hasPermis_of_card_le_six`

## Source correspondence

- Section 4.1, Theorem 4(1): `|V| ≤ 6` permis verification and
  reusable structural checkers for `|V| = 7`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_05216

open SimpleGraph

/-! ### 1. Reusable `Fin n` Neighbor-Front Equivalence and Boolean Helpers -/

section ReusableFinHelpers

/-- Strict `Bool` let-binding evaluated by constructor match inside kernel `rfl`. -/
@[expose, inline] def slet {α : Type*} (b : Bool) (f : Bool → α) : α :=
  match b with | false => f false | true => f true

/-- Universal quantifier over `Bool` evaluated by strict conjunction inside kernel `rfl`. -/
@[expose, inline] def forallB (f : Bool → Bool) : Bool := f false && f true

lemma slet_eq {α : Type*} (b : Bool) (f : Bool → α) : slet b f = f b := by
  cases b <;> rfl

lemma forallB_eq_true {f : Bool → Bool} : forallB f = true ↔ ∀ b : Bool, f b = true := by
  simp only [forallB, Bool.and_eq_true, Bool.forall_bool]

lemma kernelNet_fin_eq {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (x : Fin n → Bool) (v : Fin n) :
    kernelNet G x v = !((List.finRange n).any fun j ↦ decide (G.Adj v j) && x j) := by
  rw [Bool.eq_iff_iff, kernelNet_eq_true_iff]
  simp only [Bool.not_eq_true', List.any_eq_false, List.mem_finRange, Bool.and_eq_true,
    decide_eq_true_eq, not_and, forall_true_left, Bool.not_eq_true]

lemma updateVertex_fin_ne {n : ℕ} {G : SimpleGraph (Fin n)} (v u : Fin n)
    (x : Fin n → Bool) (h : u ≠ v) :
    updateVertex (kernelNet G) v x u = x u :=
  updateVertex_of_ne (kernelNet G) x h

lemma decide_adj_comm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i j : Fin n) :
    decide (G.Adj i j) = decide (G.Adj j i) :=
  decide_eq_decide.mpr (G.adj_comm _ _)

lemma decide_compl_adj_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {i j : Fin n} (hij : i ≠ j) :
    decide (Gᶜ.Adj i j) = !decide (G.Adj i j) := by
  rw [Bool.eq_iff_iff]
  simp [compl_adj, hij]

/-- Reorder `Fin n` so that `0` maps to `v₀`, `1..d` map to the neighbors of `v₀`, and
`d + 1 .. n - 1` map to its remaining non-neighbors. -/
theorem exists_neighborFrontEquiv {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v₀ : Fin n) {d : ℕ} (hd : G.degree v₀ = d) (hdn : d + 1 ≤ n) :
    ∃ e : Fin n ≃ Fin n, e ⟨0, by omega⟩ = v₀ ∧
      ∀ j : Fin n, G.Adj v₀ (e j) ↔ (1 ≤ j.1 ∧ j.1 ≤ d) := by
  classical
  let N : Finset (Fin n) := G.neighborFinset v₀
  let R : Finset (Fin n) := (Finset.univ.erase v₀) \ N
  have hv₀_not_N : v₀ ∉ N := G.notMem_neighborFinset_self v₀
  have hN_sub : N ⊆ Finset.univ.erase v₀ := fun x hx ↦
    Finset.mem_erase.mpr ⟨((mem_neighborFinset G v₀ x).mp hx).ne', Finset.mem_univ _⟩
  have hN_card : Fintype.card N = d := by rw [Fintype.card_coe]; exact hd
  have hR_card : Fintype.card R = n - 1 - d := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset hN_sub,
      Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin]
    rw [show N.card = d from hd]
  let eN : N ≃ Fin d := Fintype.equivFinOfCardEq hN_card
  let eR : R ≃ Fin (n - 1 - d) := Fintype.equivFinOfCardEq hR_card
  let f : Fin n → Fin n := fun i ↦
    if h0 : i.1 = 0 then v₀
    else if hd1 : i.1 ≤ d then (eN.symm ⟨i.1 - 1, by omega⟩).1
    else (eR.symm ⟨i.1 - d - 1, by omega⟩).1
  have hfinj : Function.Injective f := by
    intro i j hij
    by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
    · exact Fin.ext (by omega)
    · have hf0 : f i = v₀ := by simp [f, hi0]
      rw [hf0] at hij
      by_cases hjd : j.1 ≤ d
      · have hmem : f j ∈ N := by
          simp only [f, hj0, ↓reduceDIte, hjd]
          exact (eN.symm ⟨j.1 - 1, by omega⟩).2
        rw [← hij] at hmem
        exact False.elim (hv₀_not_N hmem)
      · have hmem : f j ∈ R := by
          simp only [f, hj0, ↓reduceDIte, hjd]
          exact (eR.symm ⟨j.1 - d - 1, by omega⟩).2
        rw [← hij] at hmem
        exact False.elim ((Finset.mem_sdiff.mp hmem).1 |> Finset.notMem_erase v₀ _)
    · have hf0 : f j = v₀ := by simp [f, hj0]
      rw [hf0] at hij
      by_cases hid : i.1 ≤ d
      · have hmem : f i ∈ N := by
          simp only [f, hi0, ↓reduceDIte, hid]
          exact (eN.symm ⟨i.1 - 1, by omega⟩).2
        rw [hij] at hmem
        exact False.elim (hv₀_not_N hmem)
      · have hmem : f i ∈ R := by
          simp only [f, hi0, ↓reduceDIte, hid]
          exact (eR.symm ⟨i.1 - d - 1, by omega⟩).2
        rw [hij] at hmem
        exact False.elim ((Finset.mem_sdiff.mp hmem).1 |> Finset.notMem_erase v₀ _)
    · by_cases hid : i.1 ≤ d <;> by_cases hjd : j.1 ≤ d
      · have heq : (eN.symm ⟨i.1 - 1, by omega⟩).1 = (eN.symm ⟨j.1 - 1, by omega⟩).1 := by
          simpa [f, hi0, hj0, hid, hjd] using hij
        have hs := congrArg Fin.val (eN.symm.injective (Subtype.ext heq))
        dsimp only at hs
        exact Fin.ext (by omega)
      · have hmemN : f i ∈ N := by
          simp only [f, hi0, ↓reduceDIte, hid]
          exact (eN.symm ⟨i.1 - 1, by omega⟩).2
        have hmemR : f j ∈ R := by
          simp only [f, hj0, ↓reduceDIte, hjd]
          exact (eR.symm ⟨j.1 - d - 1, by omega⟩).2
        rw [hij] at hmemN
        exact False.elim ((Finset.mem_sdiff.mp hmemR).2 hmemN)
      · have hmemR : f i ∈ R := by
          simp only [f, hi0, ↓reduceDIte, hid]
          exact (eR.symm ⟨i.1 - d - 1, by omega⟩).2
        have hmemN : f j ∈ N := by
          simp only [f, hj0, ↓reduceDIte, hjd]
          exact (eN.symm ⟨j.1 - 1, by omega⟩).2
        rw [hij] at hmemR
        exact False.elim ((Finset.mem_sdiff.mp hmemR).2 hmemN)
      · have heq : (eR.symm ⟨i.1 - d - 1, by omega⟩).1 =
            (eR.symm ⟨j.1 - d - 1, by omega⟩).1 := by
          simpa [f, hi0, hj0, hid, hjd] using hij
        have hs := congrArg Fin.val (eR.symm.injective (Subtype.ext heq))
        dsimp only at hs
        exact Fin.ext (by omega)
  let e : Fin n ≃ Fin n :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)
  refine ⟨e, ?_, fun j ↦ ?_⟩
  · change f ⟨0, by omega⟩ = v₀
    simp [f]
  · change G.Adj v₀ (f j) ↔ 1 ≤ j.1 ∧ j.1 ≤ d
    dsimp only [f]
    split_ifs with hj0 hjd
    · exact iff_of_false (G.loopless.irrefl v₀) fun ⟨h1, _⟩ ↦ by omega
    · have hmem : (eN.symm ⟨j.1 - 1, by omega⟩).1 ∈ N := (eN.symm ⟨j.1 - 1, by omega⟩).2
      exact iff_of_true ((mem_neighborFinset G v₀ _).mp hmem) ⟨by omega, hjd⟩
    · have hmem : (eR.symm ⟨j.1 - d - 1, by omega⟩).1 ∈ R :=
        (eR.symm ⟨j.1 - d - 1, by omega⟩).2
      have hnotN : (eR.symm ⟨j.1 - d - 1, by omega⟩).1 ∉ N := (Finset.mem_sdiff.mp hmem).2
      exact iff_of_false (fun hadj ↦ hnotN ((mem_neighborFinset G v₀ _).mpr hadj))
        fun ⟨_, hle⟩ ↦ hjd hle

/-- One BFS expansion step over an adjacency predicate on `Fin n`. -/
@[expose] def reachStep (n : ℕ) (adj : Fin n → Fin n → Bool) (s : Fin n → Bool) :
    Fin n → Bool :=
  fun v ↦ s v || (List.finRange n).any fun u ↦ s u && adj u v

lemma reachStep_apply {n : ℕ} (adj : Fin n → Fin n → Bool) (s : Fin n → Bool) (v : Fin n) :
    reachStep n adj s v = (s v || (List.finRange n).any fun u ↦ s u && adj u v) := rfl

private lemma reachStep_iterate_of_walk {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∀ (k : ℕ) (s : Fin n → Bool) {u v : Fin n} (w : G.Walk u v),
      s u = true → w.length ≤ k →
      ((reachStep n (fun a b ↦ decide (G.Adj a b)))^[k] s) v = true
  | 0, s, u, v, w, hsu, hw => by
    cases w with
    | nil => exact hsu
    | cons _ _ => simp at hw
  | k + 1, s, u, v, w, hsu, hw => by
    rw [Function.iterate_succ_apply]
    cases w with
    | nil =>
      exact reachStep_iterate_of_walk G k _ .nil (by simp [reachStep_apply, hsu]) (Nat.zero_le k)
    | @cons _ z _ hadj w' =>
      have hz : reachStep n (fun a b ↦ decide (G.Adj a b)) s z = true := by
        rw [reachStep_apply, Bool.or_eq_true]
        right
        rw [List.any_eq_true]
        exact ⟨u, List.mem_finRange u, by simp [hsu, hadj]⟩
      exact reachStep_iterate_of_walk G k _ w' hz (by simpa using hw)

/-- In a connected graph on `Fin n` (`1 ≤ n`), `n - 1` BFS steps from `{0}` reach every vertex. -/
theorem reachStep_iterate_eq_true_of_connected {n : ℕ} (hn : 1 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected) (v : Fin n) :
    ((reachStep n (fun a b ↦ decide (G.Adj a b)))^[n - 1]
      (fun i : Fin n ↦ decide (i = ⟨0, hn⟩))) v = true := by
  obtain ⟨w⟩ := hconn ⟨0, hn⟩ v
  let p := w.toPath
  have hplen : p.1.length ≤ n - 1 := by
    have hsup : p.1.support.length = p.1.length + 1 := p.1.length_support
    have hcard : p.1.support.toFinset.card = p.1.support.length :=
      List.toFinset_card_of_nodup p.2.support_nodup
    have hle : p.1.support.toFinset.card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
    rw [Fintype.card_fin] at hle
    omega
  exact reachStep_iterate_of_walk G (n - 1) _ p.1 (by simp) hplen

private lemma count_true_map_eq_card_filter {α : Type*} [DecidableEq α] (p : α → Bool) :
    ∀ L : List α, L.Nodup → (L.map p).count true = (L.toFinset.filter fun x ↦ p x = true).card
  | [], _ => by simp
  | a :: l, hnd => by
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
    have ha_filt : a ∉ l.toFinset.filter (fun x ↦ p x = true) := fun h ↦
      ha (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)
    have ih := count_true_map_eq_card_filter p l hl
    rw [List.map_cons, List.count_cons, List.toFinset_cons]
    cases hpa : p a <;> simp [Finset.filter_insert, hpa, ha_filt, ih]

/-- Express the degree of `v : Fin n` as the `true`-count over `List.finRange n`. -/
lemma degree_eq_count_finRange {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) :
    G.degree v = ((List.finRange n).map fun j ↦ decide (G.Adj v j)).count true := by
  rw [count_true_map_eq_card_filter _ _ (List.nodup_finRange n), degree]
  congr 1
  ext j
  simp [mem_neighborFinset]

/-- If `G` has no twin pair and `ws` covers all vertices except `u, v`, then the Boolean twin
equality check over `ws` evaluates to `false`. -/
lemma all_beq_adj_eq_false_of_not_twin {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u v : Fin n}
    (hnot : ¬ ∀ w : Fin n, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w))
    (ws : List (Fin n)) (hcov : ∀ w : Fin n, w ≠ u → w ≠ v → w ∈ ws) :
    (ws.all fun w ↦ decide (G.Adj u w) == decide (G.Adj v w)) = false := by
  by_contra h
  have ht : (ws.all fun w ↦ decide (G.Adj u w) == decide (G.Adj v w)) = true :=
    Bool.eq_true_of_not_eq_false h
  apply hnot
  intro w hwu hwv
  have hbeq := List.all_eq_true.mp ht w (hcov w hwu hwv)
  rw [beq_iff_eq, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq] at hbeq
  exact hbeq

/-- Ordered-pair Boolean predicate over a list `L`. -/
@[expose] def listPairAll {α : Type*} (r : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => (xs.all fun y ↦ r x y) && listPairAll r xs

private lemma listPairAll_eq_true_iff {α : Type*} {r : α → α → Bool} :
    ∀ {L : List α} {x y : α}, listPairAll r L = true → x ∈ L → y ∈ L → x ≠ y →
      r x y = true ∨ r y x = true
  | [], _, _, _, hx, _, _ => False.elim (by simp at hx)
  | _ :: xs, x, y, h, hx, hy, hxy => by
    simp only [listPairAll, Bool.and_eq_true, List.all_eq_true] at h
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
    · exact False.elim (hxy rfl)
    · exact Or.inl (h.1 y hy')
    · exact Or.inr (h.1 x hx')
    · exact listPairAll_eq_true_iff h.2 hx' hy' hxy

/-- If `ws` covers `V \ {v}` and every ordered pair `{x, y}` in `ws` satisfies the simplicial
Boolean clause at `v`, then `v` is simplicial in `G`. -/
lemma isSimplicial_of_listPairAll {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (v : Fin n) (ws : List (Fin n)) (hcov : ∀ w : Fin n, w ≠ v → w ∈ ws)
    (hpair : listPairAll (fun x y ↦ !decide (G.Adj v x) || !decide (G.Adj v y) ||
      decide (G.Adj x y)) ws = true) :
    G.IsSimplicial v := by
  intro x hx y hy hxy
  rw [mem_neighborSet] at hx hy
  rcases listPairAll_eq_true_iff hpair (hcov x hx.ne') (hcov y hy.ne') hxy with h1 | h2
  · simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at h1
    rcases h1 with (hn | hn) | hadj
    · exact False.elim (hn hx)
    · exact False.elim (hn hy)
    · exact hadj
  · simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at h2
    rcases h2 with (hn | hn) | hadj
    · exact False.elim (hn hy)
    · exact False.elim (hn hx)
    · exact hadj.symm

/-- Strict `Bool` threshold check (`≥ 1` of `3`). -/
@[expose, inline] def atLeast1_3 (a b c : Bool) : Bool := a || b || c

/-- Strict `Bool` threshold check (`≥ 1` of `4`). -/
@[expose, inline] def atLeast1_4 (a b c d : Bool) : Bool := a || b || c || d

/-- Strict `Bool` threshold check (`≥ 2` of `3`). -/
@[expose, inline] def atLeast2_3 (a b c : Bool) : Bool := (a && (b || c)) || (b && c)

/-- Strict `Bool` threshold check (`≥ 2` of `4`). -/
@[expose, inline] def atLeast2_4 (a b c d : Bool) : Bool :=
  (a && atLeast1_3 b c d) || atLeast2_3 b c d

/-- Strict `Bool` threshold check (`≥ 2` of `5`). -/
@[expose, inline] def atLeast2_5 (a b c d e : Bool) : Bool :=
  (a && atLeast1_4 b c d e) || atLeast2_4 b c d e

/-- Strict `Bool` threshold check (`≥ 3` of `4`). -/
@[expose, inline] def atLeast3_4 (a b c d : Bool) : Bool :=
  (a && atLeast2_3 b c d) || (b && c && d)

/-- Strict `Bool` threshold check (`≥ 3` of `5`). -/
@[expose, inline] def atLeast3_5 (a b c d e : Bool) : Bool :=
  (a && atLeast2_4 b c d e) || atLeast3_4 b c d e

lemma atLeast1_3_eq_true_iff (a b c : Bool) :
    atLeast1_3 a b c = true ↔ 1 ≤ [a, b, c].count true := by
  cases a <;> cases b <;> cases c <;> decide

lemma atLeast1_4_eq_true_iff (a b c d : Bool) :
    atLeast1_4 a b c d = true ↔ 1 ≤ [a, b, c, d].count true := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

lemma atLeast2_3_eq_true_iff (a b c : Bool) :
    atLeast2_3 a b c = true ↔ 2 ≤ [a, b, c].count true := by
  cases a <;> cases b <;> cases c <;> decide

lemma atLeast2_4_eq_true_iff (a b c d : Bool) :
    atLeast2_4 a b c d = true ↔ 2 ≤ [a, b, c, d].count true := by
  cases a
  · simp [atLeast2_4, atLeast2_3_eq_true_iff]
  · have hct : [true, b, c, d].count true = [b, c, d].count true + 1 := by
      simp [List.count_cons]
    rw [hct]
    simp only [atLeast2_4, Bool.true_and, Bool.or_eq_true, atLeast1_3_eq_true_iff,
      atLeast2_3_eq_true_iff]
    omega

lemma atLeast2_5_eq_true_iff (a b c d e : Bool) :
    atLeast2_5 a b c d e = true ↔ 2 ≤ [a, b, c, d, e].count true := by
  cases a
  · simp [atLeast2_5, atLeast2_4_eq_true_iff]
  · have hct : [true, b, c, d, e].count true = [b, c, d, e].count true + 1 := by
      simp [List.count_cons]
    rw [hct]
    simp only [atLeast2_5, Bool.true_and, Bool.or_eq_true, atLeast1_4_eq_true_iff,
      atLeast2_4_eq_true_iff]
    omega

lemma atLeast3_4_eq_true_iff (a b c d : Bool) :
    atLeast3_4 a b c d = true ↔ 3 ≤ [a, b, c, d].count true := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

lemma atLeast3_5_eq_true_iff (a b c d e : Bool) :
    atLeast3_5 a b c d e = true ↔ 3 ≤ [a, b, c, d, e].count true := by
  cases a
  · simp [atLeast3_5, atLeast3_4_eq_true_iff]
  · have hct : [true, b, c, d, e].count true = [b, c, d, e].count true + 1 := by
      simp [List.count_cons]
    rw [hct]
    simp only [atLeast3_5, Bool.true_and, Bool.or_eq_true, atLeast2_4_eq_true_iff,
      atLeast3_4_eq_true_iff]
    omega

end ReusableFinHelpers

/-! ### 2. `6`-Vertex Kernel Checker and `(P₆)ᶜ`, `(C₆)ᶜ` Permises -/

section SixBoolChecker

@[inline] private def checkP6 (e01 e02 e03 e04 e05 e12 e13 e14 e15
    e23 e24 e25 e34 e35 e45 : Bool) : Bool :=
  forallB fun x1 ↦ forallB fun x2 ↦ forallB fun x3 ↦ forallB fun x4 ↦ forallB fun x5 ↦
  slet (!((e01 && x1) || (e02 && x2) || (e03 && x3) || (e04 && x4) || (e05 && x5))) fun y0 ↦
  slet (!((e01 && y0) || (e12 && x2) || (e13 && x3) || (e14 && x4) || (e15 && x5))) fun y1 ↦
  slet (!((e02 && y0) || (e12 && y1) || (e23 && x3) || (e24 && x4) || (e25 && x5))) fun y2 ↦
  slet (!((e03 && y0) || (e13 && y1) || (e23 && y2) || (e34 && x4) || (e35 && x5))) fun y3 ↦
  slet (!((e04 && y0) || (e14 && y1) || (e24 && y2) || (e34 && y3) || (e45 && x5))) fun y4 ↦
  slet (!((e05 && y0) || (e15 && y1) || (e25 && y2) || (e35 && y3) || (e45 && y4))) fun y5 ↦
  (y0 == !((e01 && y1) || (e02 && y2) || (e03 && y3) || (e04 && y4) || (e05 && y5))) &&
  (y1 == !((e01 && y0) || (e12 && y2) || (e13 && y3) || (e14 && y4) || (e15 && y5))) &&
  (y2 == !((e02 && y0) || (e12 && y1) || (e23 && y3) || (e24 && y4) || (e25 && y5))) &&
  (y3 == !((e03 && y0) || (e13 && y1) || (e23 && y2) || (e34 && y4) || (e35 && y5))) &&
  (y4 == !((e04 && y0) || (e14 && y1) || (e24 && y2) || (e34 && y3) || (e45 && y5)))

private lemma adj_symm_fin6 (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] :
    decide (G.Adj 1 0) = decide (G.Adj 0 1) ∧
    decide (G.Adj 2 0) = decide (G.Adj 0 2) ∧
    decide (G.Adj 2 1) = decide (G.Adj 1 2) ∧
    decide (G.Adj 3 0) = decide (G.Adj 0 3) ∧
    decide (G.Adj 3 1) = decide (G.Adj 1 3) ∧
    decide (G.Adj 3 2) = decide (G.Adj 2 3) ∧
    decide (G.Adj 4 0) = decide (G.Adj 0 4) ∧
    decide (G.Adj 4 1) = decide (G.Adj 1 4) ∧
    decide (G.Adj 4 2) = decide (G.Adj 2 4) ∧
    decide (G.Adj 4 3) = decide (G.Adj 3 4) ∧
    decide (G.Adj 5 0) = decide (G.Adj 0 5) ∧
    decide (G.Adj 5 1) = decide (G.Adj 1 5) ∧
    decide (G.Adj 5 2) = decide (G.Adj 2 5) ∧
    decide (G.Adj 5 3) = decide (G.Adj 3 5) ∧
    decide (G.Adj 5 4) = decide (G.Adj 4 5) :=
  ⟨decide_adj_comm G 1 0, decide_adj_comm G 2 0, decide_adj_comm G 2 1,
   decide_adj_comm G 3 0, decide_adj_comm G 3 1, decide_adj_comm G 3 2,
   decide_adj_comm G 4 0, decide_adj_comm G 4 1, decide_adj_comm G 4 2,
   decide_adj_comm G 4 3, decide_adj_comm G 5 0, decide_adj_comm G 5 1,
   decide_adj_comm G 5 2, decide_adj_comm G 5 3, decide_adj_comm G 5 4⟩

private lemma isPermis_of_checkP6 {G : SimpleGraph (Fin 6)} [DecidableRel G.Adj]
    (h : checkP6 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
      (decide (G.Adj 0 4)) (decide (G.Adj 0 5)) (decide (G.Adj 1 2)) (decide (G.Adj 1 3))
      (decide (G.Adj 1 4)) (decide (G.Adj 1 5)) (decide (G.Adj 2 3)) (decide (G.Adj 2 4))
      (decide (G.Adj 2 5)) (decide (G.Adj 3 4)) (decide (G.Adj 3 5)) (decide (G.Adj 4 5)) =
        true) :
    IsPermis G [0, 1, 2, 3, 4, 5] := by
  refine ⟨⟨by decide, fun v ↦ by fin_cases v <;> decide⟩, fun x ↦ ?_⟩
  rw [mem_fixedPoints_iff]
  simp only [checkP6, forallB_eq_true, slet_eq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h (x 1) (x 2) (x 3) (x 4) (x 5)
  have hk (z : Fin 6 → Bool) (v : Fin 6) :
      kernelNet G z v = !((List.finRange 6).any fun j ↦ decide (G.Adj v j) && z j) :=
    kernelNet_fin_eq z v
  obtain ⟨h10, h20, h21, h30, h31, h32, h40, h41, h42, h43, h50, h51, h52, h53, h54⟩ :=
    adj_symm_fin6 G
  let x₁ := updateVertex (kernelNet G) 0 x
  let x₂ := updateVertex (kernelNet G) 1 x₁
  let x₃ := updateVertex (kernelNet G) 2 x₂
  let x₄ := updateVertex (kernelNet G) 3 x₃
  let x₅ := updateVertex (kernelNet G) 4 x₄
  let x₆ := updateVertex (kernelNet G) 5 x₅
  have hx1_0 : x₁ 0 = !((decide (G.Adj 0 1) && x 1) || (decide (G.Adj 0 2) && x 2) ||
      (decide (G.Adj 0 3) && x 3) || (decide (G.Adj 0 4) && x 4) ||
      (decide (G.Adj 0 5) && x 5)) := by
    simp [x₁, updateVertex_self, hk, List.finRange_succ, Bool.or_assoc]
  have hx1_2 : x₁ 2 = x 2 := updateVertex_fin_ne 0 2 x (by decide)
  have hx1_3 : x₁ 3 = x 3 := updateVertex_fin_ne 0 3 x (by decide)
  have hx1_4 : x₁ 4 = x 4 := updateVertex_fin_ne 0 4 x (by decide)
  have hx1_5 : x₁ 5 = x 5 := updateVertex_fin_ne 0 5 x (by decide)
  have hx2_0 : x₂ 0 = x₁ 0 := updateVertex_fin_ne 1 0 x₁ (by decide)
  have hx2_1 : x₂ 1 = !((decide (G.Adj 0 1) && x₁ 0) || (decide (G.Adj 1 2) && x 2) ||
      (decide (G.Adj 1 3) && x 3) || (decide (G.Adj 1 4) && x 4) ||
      (decide (G.Adj 1 5) && x 5)) := by
    simp [x₂, updateVertex_self, hk, List.finRange_succ, hx1_2, hx1_3, hx1_4, hx1_5, h10,
      Bool.or_assoc]
  have hx2_3 : x₂ 3 = x 3 := (updateVertex_fin_ne 1 3 x₁ (by decide)).trans hx1_3
  have hx2_4 : x₂ 4 = x 4 := (updateVertex_fin_ne 1 4 x₁ (by decide)).trans hx1_4
  have hx2_5 : x₂ 5 = x 5 := (updateVertex_fin_ne 1 5 x₁ (by decide)).trans hx1_5
  have hx3_0 : x₃ 0 = x₁ 0 := (updateVertex_fin_ne 2 0 x₂ (by decide)).trans hx2_0
  have hx3_1 : x₃ 1 = x₂ 1 := updateVertex_fin_ne 2 1 x₂ (by decide)
  have hx3_2 : x₃ 2 = !((decide (G.Adj 0 2) && x₁ 0) || (decide (G.Adj 1 2) && x₂ 1) ||
      (decide (G.Adj 2 3) && x 3) || (decide (G.Adj 2 4) && x 4) ||
      (decide (G.Adj 2 5) && x 5)) := by
    simp [x₃, updateVertex_self, hk, List.finRange_succ, hx2_0, hx2_3, hx2_4, hx2_5, h20, h21,
      Bool.or_assoc]
  have hx3_4 : x₃ 4 = x 4 := (updateVertex_fin_ne 2 4 x₂ (by decide)).trans hx2_4
  have hx3_5 : x₃ 5 = x 5 := (updateVertex_fin_ne 2 5 x₂ (by decide)).trans hx2_5
  have hx4_0 : x₄ 0 = x₁ 0 := (updateVertex_fin_ne 3 0 x₃ (by decide)).trans hx3_0
  have hx4_1 : x₄ 1 = x₂ 1 := (updateVertex_fin_ne 3 1 x₃ (by decide)).trans hx3_1
  have hx4_2 : x₄ 2 = x₃ 2 := updateVertex_fin_ne 3 2 x₃ (by decide)
  have hx4_3 : x₄ 3 = !((decide (G.Adj 0 3) && x₁ 0) || (decide (G.Adj 1 3) && x₂ 1) ||
      (decide (G.Adj 2 3) && x₃ 2) || (decide (G.Adj 3 4) && x 4) ||
      (decide (G.Adj 3 5) && x 5)) := by
    simp [x₄, updateVertex_self, hk, List.finRange_succ, hx3_0, hx3_1, hx3_4, hx3_5,
      h30, h31, h32, Bool.or_assoc]
  have hx4_5 : x₄ 5 = x 5 := (updateVertex_fin_ne 3 5 x₃ (by decide)).trans hx3_5
  have hx5_0 : x₅ 0 = x₁ 0 := (updateVertex_fin_ne 4 0 x₄ (by decide)).trans hx4_0
  have hx5_1 : x₅ 1 = x₂ 1 := (updateVertex_fin_ne 4 1 x₄ (by decide)).trans hx4_1
  have hx5_2 : x₅ 2 = x₃ 2 := (updateVertex_fin_ne 4 2 x₄ (by decide)).trans hx4_2
  have hx5_3 : x₅ 3 = x₄ 3 := updateVertex_fin_ne 4 3 x₄ (by decide)
  have hx5_4 : x₅ 4 = !((decide (G.Adj 0 4) && x₁ 0) || (decide (G.Adj 1 4) && x₂ 1) ||
      (decide (G.Adj 2 4) && x₃ 2) || (decide (G.Adj 3 4) && x₄ 3) ||
      (decide (G.Adj 4 5) && x 5)) := by
    simp [x₅, updateVertex_self, hk, List.finRange_succ, hx4_0, hx4_1, hx4_2, hx4_5,
      h40, h41, h42, h43, Bool.or_assoc]
  have hx6_0 : x₆ 0 = x₁ 0 := (updateVertex_fin_ne 5 0 x₅ (by decide)).trans hx5_0
  have hx6_1 : x₆ 1 = x₂ 1 := (updateVertex_fin_ne 5 1 x₅ (by decide)).trans hx5_1
  have hx6_2 : x₆ 2 = x₃ 2 := (updateVertex_fin_ne 5 2 x₅ (by decide)).trans hx5_2
  have hx6_3 : x₆ 3 = x₄ 3 := (updateVertex_fin_ne 5 3 x₅ (by decide)).trans hx5_3
  have hx6_4 : x₆ 4 = x₅ 4 := updateVertex_fin_ne 5 4 x₅ (by decide)
  have hx6_5 : x₆ 5 = !((decide (G.Adj 0 5) && x₁ 0) || (decide (G.Adj 1 5) && x₂ 1) ||
      (decide (G.Adj 2 5) && x₃ 2) || (decide (G.Adj 3 5) && x₄ 3) ||
      (decide (G.Adj 4 5) && x₅ 4)) := by
    simp [x₆, updateVertex_self, hk, List.finRange_succ, hx5_0, hx5_1, hx5_2, hx5_3,
      h50, h51, h52, h53, h54, Bool.or_assoc]
  have hy : updateWord (kernelNet G) [0, 1, 2, 3, 4, 5] x = x₆ := rfl
  rw [hy]
  funext v
  fin_cases v
  · simpa [hk, List.finRange_succ, hx6_0, hx6_1, hx6_2, hx6_3, hx6_4, hx6_5,
      hx1_0, hx2_1, hx3_2, hx4_3, hx5_4, Bool.or_assoc] using h0.symm
  · simpa [hk, List.finRange_succ, hx6_0, hx6_1, hx6_2, hx6_3, hx6_4, hx6_5, h10,
      hx1_0, hx2_1, hx3_2, hx4_3, hx5_4, Bool.or_assoc] using h1.symm
  · simpa [hk, List.finRange_succ, hx6_0, hx6_1, hx6_2, hx6_3, hx6_4, hx6_5, h20, h21,
      hx1_0, hx2_1, hx3_2, hx4_3, hx5_4, Bool.or_assoc] using h2.symm
  · simpa [hk, List.finRange_succ, hx6_0, hx6_1, hx6_2, hx6_3, hx6_4, hx6_5, h30, h31, h32,
      hx1_0, hx2_1, hx3_2, hx4_3, hx5_4, Bool.or_assoc] using h3.symm
  · simpa [hk, List.finRange_succ, hx6_0, hx6_1, hx6_2, hx6_3, hx6_4, hx6_5, h40, h41, h42, h43,
      hx1_0, hx2_1, hx3_2, hx4_3, hx5_4, Bool.or_assoc] using h4.symm
  · simp [hk, List.finRange_succ, hx6_0, hx6_1, hx6_2, hx6_3, hx6_4, hx6_5,
      h50, h51, h52, h53, h54, Bool.or_assoc]

/-- The complement of the `6`-vertex path graph has a permis (`[0, 1, 2, 3, 4, 5]`). -/
theorem hasPermis_pathGraph_compl_six : HasPermis (SimpleGraph.pathGraph 6)ᶜ := by
  refine ⟨[0, 1, 2, 3, 4, 5], isPermis_of_checkP6 ?_⟩
  decide

/-- The complement of the `6`-vertex cycle graph has a permis (`[0, 1, 2, 3, 4, 5]`). -/
theorem hasPermis_cycleGraph_compl_six : HasPermis (SimpleGraph.cycleGraph 6)ᶜ := by
  refine ⟨[0, 1, 2, 3, 4, 5], isPermis_of_checkP6 ?_⟩
  decide

end SixBoolChecker

/-! ### 3. Exhaustive `n = 6, d = 2` Check and `|V| ≤ 6` Permis Proof -/

section SixVertices

@[inline] private def minDeg2_6 (e12 e13 e14 e15 e23 e24 e25 e34 e35 e45 : Bool) : Bool :=
  atLeast2_5 true e12 e13 e14 e15 &&
  atLeast2_5 true e12 e23 e24 e25 &&
  atLeast2_5 false e13 e23 e34 e35 &&
  atLeast2_5 false e14 e24 e34 e45 &&
  atLeast2_5 false e15 e25 e35 e45

@[inline] private def bfsStep6 (e01 e02 e03 e04 e05 e12 e13 e14 e15
    e23 e24 e25 e34 e35 e45 r0 r1 r2 r3 r4 r5 : Bool)
    (k : Bool → Bool → Bool → Bool → Bool → Bool → Bool) : Bool :=
  slet (r0 || (e01 && r1) || (e02 && r2) || (e03 && r3) || (e04 && r4) || (e05 && r5)) fun n0 ↦
  slet (r1 || (e01 && r0) || (e12 && r2) || (e13 && r3) || (e14 && r4) || (e15 && r5)) fun n1 ↦
  slet (r2 || (e02 && r0) || (e12 && r1) || (e23 && r3) || (e24 && r4) || (e25 && r5)) fun n2 ↦
  slet (r3 || (e03 && r0) || (e13 && r1) || (e23 && r2) || (e34 && r4) || (e35 && r5)) fun n3 ↦
  slet (r4 || (e04 && r0) || (e14 && r1) || (e24 && r2) || (e34 && r3) || (e45 && r5)) fun n4 ↦
  slet (r5 || (e05 && r0) || (e15 && r1) || (e25 && r2) || (e35 && r3) || (e45 && r4)) fun n5 ↦
  k n0 n1 n2 n3 n4 n5

@[inline] private def isConn6 (e01 e02 e03 e04 e05 e12 e13 e14 e15
    e23 e24 e25 e34 e35 e45 : Bool) : Bool :=
  bfsStep6 e01 e02 e03 e04 e05 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45
    true false false false false false fun r0 r1 r2 r3 r4 r5 ↦
  bfsStep6 e01 e02 e03 e04 e05 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45
    r0 r1 r2 r3 r4 r5 fun r0 r1 r2 r3 r4 r5 ↦
  bfsStep6 e01 e02 e03 e04 e05 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45
    r0 r1 r2 r3 r4 r5 fun r0 r1 r2 r3 r4 r5 ↦
  bfsStep6 e01 e02 e03 e04 e05 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45
    r0 r1 r2 r3 r4 r5 fun r0 r1 r2 r3 r4 r5 ↦
  bfsStep6 e01 e02 e03 e04 e05 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45
    r0 r1 r2 r3 r4 r5 fun r0 r1 r2 r3 r4 r5 ↦
  r0 && r1 && r2 && r3 && r4 && r5

@[inline] private def twin4 (a0 b0 a1 b1 a2 b2 a3 b3 : Bool) : Bool :=
  (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)

@[inline] private def hasTwin6Adj (e01 e02 e03 e04 e05 e12 e13 e14 e15
    e23 e24 e25 e34 e35 e45 : Bool) : Bool :=
  twin4 e02 e12 e03 e13 e04 e14 e05 e15 ||
  twin4 e01 e12 e03 e23 e04 e24 e05 e25 ||
  twin4 e01 e13 e02 e23 e04 e34 e05 e35 ||
  twin4 e01 e14 e02 e24 e03 e34 e05 e45 ||
  twin4 e01 e15 e02 e25 e03 e35 e04 e45 ||
  twin4 e01 e02 e13 e23 e14 e24 e15 e25 ||
  twin4 e01 e03 e12 e23 e14 e34 e15 e35 ||
  twin4 e01 e04 e12 e24 e13 e34 e15 e45 ||
  twin4 e01 e05 e12 e25 e13 e35 e14 e45 ||
  twin4 e02 e03 e12 e13 e24 e34 e25 e35 ||
  twin4 e02 e04 e12 e14 e23 e34 e25 e45 ||
  twin4 e02 e05 e12 e15 e23 e35 e24 e45 ||
  twin4 e03 e04 e13 e14 e23 e24 e35 e45 ||
  twin4 e03 e05 e13 e15 e23 e25 e34 e45 ||
  twin4 e04 e05 e14 e15 e24 e25 e34 e35

@[inline] private def isSimp5 (a0 a1 a2 a3 a4 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34 : Bool) :
    Bool :=
  (!a0 || !a1 || e01) && (!a0 || !a2 || e02) && (!a0 || !a3 || e03) &&
  (!a0 || !a4 || e04) && (!a1 || !a2 || e12) && (!a1 || !a3 || e13) &&
  (!a1 || !a4 || e14) && (!a2 || !a3 || e23) && (!a2 || !a4 || e24) &&
  (!a3 || !a4 || e34)

@[inline] private def hasSimpDom6Adj (e01 e02 e03 e04 e05 e12 e13 e14 e15
    e23 e24 e25 e34 e35 e45 : Bool) : Bool :=
  slet (isSimp5 e01 e02 e03 e04 e05 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45) fun s0 ↦
  slet (isSimp5 e01 e12 e13 e14 e15 e02 e03 e04 e05 e23 e24 e25 e34 e35 e45) fun s1 ↦
  slet (isSimp5 e02 e12 e23 e24 e25 e01 e03 e04 e05 e13 e14 e15 e34 e35 e45) fun s2 ↦
  slet (isSimp5 e03 e13 e23 e34 e35 e01 e02 e04 e05 e12 e14 e15 e24 e25 e45) fun s3 ↦
  slet (isSimp5 e04 e14 e24 e34 e45 e01 e02 e03 e05 e12 e13 e15 e23 e25 e35) fun s4 ↦
  slet (isSimp5 e05 e15 e25 e35 e45 e01 e02 e03 e04 e12 e13 e14 e23 e24 e34) fun s5 ↦
  (s0 || (e01 && s1) || (e02 && s2) || (e03 && s3) || (e04 && s4) || (e05 && s5)) &&
  (s1 || (e01 && s0) || (e12 && s2) || (e13 && s3) || (e14 && s4) || (e15 && s5)) &&
  (s2 || (e02 && s0) || (e12 && s1) || (e23 && s3) || (e24 && s4) || (e25 && s5)) &&
  (s3 || (e03 && s0) || (e13 && s1) || (e23 && s2) || (e34 && s4) || (e35 && s5)) &&
  (s4 || (e04 && s0) || (e14 && s1) || (e24 && s2) || (e34 && s3) || (e45 && s5)) &&
  (s5 || (e05 && s0) || (e15 && s1) || (e25 && s2) || (e35 && s3) || (e45 && s4))

private def checkN6D2 : Bool :=
  forallB fun e12 ↦ forallB fun e13 ↦ forallB fun e14 ↦ forallB fun e15 ↦
  forallB fun e23 ↦ forallB fun e24 ↦ forallB fun e25 ↦
  forallB fun e34 ↦ forallB fun e35 ↦ forallB fun e45 ↦
    !(minDeg2_6 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45) ||
    !(isConn6 true true false false false e12 e13 e14 e15 e23 e24 e25 e34 e35 e45) ||
    !(isConn6 false false true true true (!e12) (!e13) (!e14) (!e15)
        (!e23) (!e24) (!e25) (!e34) (!e35) (!e45)) ||
    hasTwin6Adj true true false false false e12 e13 e14 e15 e23 e24 e25 e34 e35 e45 ||
    hasSimpDom6Adj true true false false false e12 e13 e14 e15 e23 e24 e25 e34 e35 e45 ||
    checkP6 e12 true e13 e14 e15 true e23 e24 e25 false false false e34 e35 e45 ||
    checkP6 e14 e24 false e45 e34 e12 true e15 e13 true e25 e23 false false e35 ||
    checkP6 e12 true e15 e13 e14 true e25 e23 e24 false false false e35 e45 e34

private theorem thm_n6d2 : checkN6D2 = true := rfl

private lemma bfsStep6_eq (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (s : Fin 6 → Bool) (k : Bool → Bool → Bool → Bool → Bool → Bool → Bool) :
    bfsStep6 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
      (decide (G.Adj 0 4)) (decide (G.Adj 0 5)) (decide (G.Adj 1 2)) (decide (G.Adj 1 3))
      (decide (G.Adj 1 4)) (decide (G.Adj 1 5)) (decide (G.Adj 2 3)) (decide (G.Adj 2 4))
      (decide (G.Adj 2 5)) (decide (G.Adj 3 4)) (decide (G.Adj 3 5)) (decide (G.Adj 4 5))
      (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) k =
      let s' := reachStep 6 (fun a b ↦ decide (G.Adj a b)) s
      k (s' 0) (s' 1) (s' 2) (s' 3) (s' 4) (s' 5) := by
  have hfr6 : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
  obtain ⟨h10, h20, h21, h30, h31, h32, h40, h41, h42, h43, h50, h51, h52, h53, h54⟩ :=
    adj_symm_fin6 G
  have hdiag : ∀ v : Fin 6, decide (G.Adj v v) = false := fun v ↦ decide_eq_false G.irrefl
  simp only [bfsStep6, slet_eq, reachStep_apply, hfr6, List.any_cons, List.any_nil,
    Bool.or_false, hdiag, Bool.and_false, Bool.false_or,
    h10, h20, h21, h30, h31, h32, h40, h41, h42, h43, h50, h51, h52, h53, h54, Bool.or_assoc]
  simp only [Bool.and_comm]

private lemma isConn6_of_connected (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hconn : G.Connected) :
    isConn6 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
      (decide (G.Adj 0 4)) (decide (G.Adj 0 5)) (decide (G.Adj 1 2)) (decide (G.Adj 1 3))
      (decide (G.Adj 1 4)) (decide (G.Adj 1 5)) (decide (G.Adj 2 3)) (decide (G.Adj 2 4))
      (decide (G.Adj 2 5)) (decide (G.Adj 3 4)) (decide (G.Adj 3 5)) (decide (G.Adj 4 5)) =
        true := by
  let s0 : Fin 6 → Bool := fun i ↦ decide (i = 0)
  change isConn6 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
      (decide (G.Adj 0 4)) (decide (G.Adj 0 5)) (decide (G.Adj 1 2)) (decide (G.Adj 1 3))
      (decide (G.Adj 1 4)) (decide (G.Adj 1 5)) (decide (G.Adj 2 3)) (decide (G.Adj 2 4))
      (decide (G.Adj 2 5)) (decide (G.Adj 3 4)) (decide (G.Adj 3 5)) (decide (G.Adj 4 5)) =
        true
  have his : isConn6 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
      (decide (G.Adj 0 4)) (decide (G.Adj 0 5)) (decide (G.Adj 1 2)) (decide (G.Adj 1 3))
      (decide (G.Adj 1 4)) (decide (G.Adj 1 5)) (decide (G.Adj 2 3)) (decide (G.Adj 2 4))
      (decide (G.Adj 2 5)) (decide (G.Adj 3 4)) (decide (G.Adj 3 5)) (decide (G.Adj 4 5)) =
      bfsStep6 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
        (decide (G.Adj 0 4)) (decide (G.Adj 0 5)) (decide (G.Adj 1 2)) (decide (G.Adj 1 3))
        (decide (G.Adj 1 4)) (decide (G.Adj 1 5)) (decide (G.Adj 2 3)) (decide (G.Adj 2 4))
        (decide (G.Adj 2 5)) (decide (G.Adj 3 4)) (decide (G.Adj 3 5)) (decide (G.Adj 4 5))
        (s0 0) (s0 1) (s0 2) (s0 3) (s0 4) (s0 5) fun r0 r1 r2 r3 r4 r5 ↦
      bfsStep6 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
        (decide (G.Adj 0 4)) (decide (G.Adj 0 5)) (decide (G.Adj 1 2)) (decide (G.Adj 1 3))
        (decide (G.Adj 1 4)) (decide (G.Adj 1 5)) (decide (G.Adj 2 3)) (decide (G.Adj 2 4))
        (decide (G.Adj 2 5)) (decide (G.Adj 3 4)) (decide (G.Adj 3 5)) (decide (G.Adj 4 5))
        r0 r1 r2 r3 r4 r5 fun r0 r1 r2 r3 r4 r5 ↦
      bfsStep6 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
        (decide (G.Adj 0 4)) (decide (G.Adj 0 5)) (decide (G.Adj 1 2)) (decide (G.Adj 1 3))
        (decide (G.Adj 1 4)) (decide (G.Adj 1 5)) (decide (G.Adj 2 3)) (decide (G.Adj 2 4))
        (decide (G.Adj 2 5)) (decide (G.Adj 3 4)) (decide (G.Adj 3 5)) (decide (G.Adj 4 5))
        r0 r1 r2 r3 r4 r5 fun r0 r1 r2 r3 r4 r5 ↦
      bfsStep6 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
        (decide (G.Adj 0 4)) (decide (G.Adj 0 5)) (decide (G.Adj 1 2)) (decide (G.Adj 1 3))
        (decide (G.Adj 1 4)) (decide (G.Adj 1 5)) (decide (G.Adj 2 3)) (decide (G.Adj 2 4))
        (decide (G.Adj 2 5)) (decide (G.Adj 3 4)) (decide (G.Adj 3 5)) (decide (G.Adj 4 5))
        r0 r1 r2 r3 r4 r5 fun r0 r1 r2 r3 r4 r5 ↦
      bfsStep6 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
        (decide (G.Adj 0 4)) (decide (G.Adj 0 5)) (decide (G.Adj 1 2)) (decide (G.Adj 1 3))
        (decide (G.Adj 1 4)) (decide (G.Adj 1 5)) (decide (G.Adj 2 3)) (decide (G.Adj 2 4))
        (decide (G.Adj 2 5)) (decide (G.Adj 3 4)) (decide (G.Adj 3 5)) (decide (G.Adj 4 5))
        r0 r1 r2 r3 r4 r5 fun r0 r1 r2 r3 r4 r5 ↦
      r0 && r1 && r2 && r3 && r4 && r5 := rfl
  rw [his, bfsStep6_eq, bfsStep6_eq, bfsStep6_eq, bfsStep6_eq, bfsStep6_eq]
  have hreach (v : Fin 6) : ((reachStep 6 (fun a b ↦ decide (G.Adj a b)))^[5] s0) v = true :=
    reachStep_iterate_eq_true_of_connected (by decide) hconn v
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at hreach
  simp [hreach]

private lemma isConn6_compl_of_connected (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hconn : Gᶜ.Connected) :
    isConn6 (!decide (G.Adj 0 1)) (!decide (G.Adj 0 2)) (!decide (G.Adj 0 3))
      (!decide (G.Adj 0 4)) (!decide (G.Adj 0 5)) (!decide (G.Adj 1 2)) (!decide (G.Adj 1 3))
      (!decide (G.Adj 1 4)) (!decide (G.Adj 1 5)) (!decide (G.Adj 2 3)) (!decide (G.Adj 2 4))
      (!decide (G.Adj 2 5)) (!decide (G.Adj 3 4)) (!decide (G.Adj 3 5)) (!decide (G.Adj 4 5)) =
        true := by
  have hc := isConn6_of_connected Gᶜ hconn
  rwa [decide_compl_adj_fin G (by decide : (0 : Fin 6) ≠ 1),
    decide_compl_adj_fin G (by decide : (0 : Fin 6) ≠ 2),
    decide_compl_adj_fin G (by decide : (0 : Fin 6) ≠ 3),
    decide_compl_adj_fin G (by decide : (0 : Fin 6) ≠ 4),
    decide_compl_adj_fin G (by decide : (0 : Fin 6) ≠ 5),
    decide_compl_adj_fin G (by decide : (1 : Fin 6) ≠ 2),
    decide_compl_adj_fin G (by decide : (1 : Fin 6) ≠ 3),
    decide_compl_adj_fin G (by decide : (1 : Fin 6) ≠ 4),
    decide_compl_adj_fin G (by decide : (1 : Fin 6) ≠ 5),
    decide_compl_adj_fin G (by decide : (2 : Fin 6) ≠ 3),
    decide_compl_adj_fin G (by decide : (2 : Fin 6) ≠ 4),
    decide_compl_adj_fin G (by decide : (2 : Fin 6) ≠ 5),
    decide_compl_adj_fin G (by decide : (3 : Fin 6) ≠ 4),
    decide_compl_adj_fin G (by decide : (3 : Fin 6) ≠ 5),
    decide_compl_adj_fin G (by decide : (4 : Fin 6) ≠ 5)] at hc

private lemma minDeg2_6_of_forall (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin 6, 2 ≤ G.degree v)
    (h01 : decide (G.Adj 0 1) = true) (h02 : decide (G.Adj 0 2) = true)
    (h03 : decide (G.Adj 0 3) = false) (h04 : decide (G.Adj 0 4) = false)
    (h05 : decide (G.Adj 0 5) = false) :
    minDeg2_6 (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 1 4))
      (decide (G.Adj 1 5)) (decide (G.Adj 2 3)) (decide (G.Adj 2 4)) (decide (G.Adj 2 5))
      (decide (G.Adj 3 4)) (decide (G.Adj 3 5)) (decide (G.Adj 4 5)) = true := by
  have hfr6 : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
  obtain ⟨h10, h20, h21, h30, h31, h32, h40, h41, h42, h43, h50, h51, h52, h53, h54⟩ :=
    adj_symm_fin6 G
  have hd (v : Fin 6) : 2 ≤ ((List.finRange 6).map fun j ↦ decide (G.Adj v j)).count true := by
    rw [← degree_eq_count_finRange]
    exact hdeg v
  have hd1 : 2 ≤ [true, decide (G.Adj 1 2), decide (G.Adj 1 3),
      decide (G.Adj 1 4), decide (G.Adj 1 5)].count true := by
    simpa [hfr6, G.loopless, h10, h01, List.count_cons] using hd 1
  have hd2 : 2 ≤ [true, decide (G.Adj 1 2), decide (G.Adj 2 3),
      decide (G.Adj 2 4), decide (G.Adj 2 5)].count true := by
    simpa [hfr6, G.loopless, h20, h02, h21, List.count_cons] using hd 2
  have hd3 : 2 ≤ [false, decide (G.Adj 1 3), decide (G.Adj 2 3),
      decide (G.Adj 3 4), decide (G.Adj 3 5)].count true := by
    simpa [hfr6, G.loopless, h30, h03, h31, h32, List.count_cons] using hd 3
  have hd4 : 2 ≤ [false, decide (G.Adj 1 4), decide (G.Adj 2 4),
      decide (G.Adj 3 4), decide (G.Adj 4 5)].count true := by
    simpa [hfr6, G.loopless, h40, h04, h41, h42, h43, List.count_cons] using hd 4
  have hd5 : 2 ≤ [false, decide (G.Adj 1 5), decide (G.Adj 2 5),
      decide (G.Adj 3 5), decide (G.Adj 4 5)].count true := by
    simpa [hfr6, G.loopless, h50, h05, h51, h52, h53, h54, List.count_cons] using hd 5
  simp only [minDeg2_6, Bool.and_eq_true, atLeast2_5_eq_true_iff]
  exact ⟨⟨⟨⟨hd1, hd2⟩, hd3⟩, hd4⟩, hd5⟩

private lemma hasTwin6Adj_eq_false (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hnot : ∀ u v : Fin 6, u ≠ v → ¬ ∀ w : Fin 6, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w)) :
    hasTwin6Adj (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
      (decide (G.Adj 0 4)) (decide (G.Adj 0 5)) (decide (G.Adj 1 2)) (decide (G.Adj 1 3))
      (decide (G.Adj 1 4)) (decide (G.Adj 1 5)) (decide (G.Adj 2 3)) (decide (G.Adj 2 4))
      (decide (G.Adj 2 5)) (decide (G.Adj 3 4)) (decide (G.Adj 3 5)) (decide (G.Adj 4 5)) =
        false := by
  obtain ⟨h10, h20, h21, h30, h31, h32, h40, h41, h42, h43, h50, h51, h52, h53, h54⟩ :=
    adj_symm_fin6 G
  have nt (u v : Fin 6) (huv : u ≠ v) (ws : List (Fin 6))
      (hcov : ∀ w : Fin 6, w ≠ u → w ≠ v → w ∈ ws) :
      (ws.all fun w ↦ decide (G.Adj u w) == decide (G.Adj v w)) = false :=
    all_beq_adj_eq_false_of_not_twin (hnot u v huv) ws hcov
  have p01 := nt 0 1 (by decide) [2, 3, 4, 5] (by decide)
  have p02 := nt 0 2 (by decide) [1, 3, 4, 5] (by decide)
  have p03 := nt 0 3 (by decide) [1, 2, 4, 5] (by decide)
  have p04 := nt 0 4 (by decide) [1, 2, 3, 5] (by decide)
  have p05 := nt 0 5 (by decide) [1, 2, 3, 4] (by decide)
  have p12 := nt 1 2 (by decide) [0, 3, 4, 5] (by decide)
  have p13 := nt 1 3 (by decide) [0, 2, 4, 5] (by decide)
  have p14 := nt 1 4 (by decide) [0, 2, 3, 5] (by decide)
  have p15 := nt 1 5 (by decide) [0, 2, 3, 4] (by decide)
  have p23 := nt 2 3 (by decide) [0, 1, 4, 5] (by decide)
  have p24 := nt 2 4 (by decide) [0, 1, 3, 5] (by decide)
  have p25 := nt 2 5 (by decide) [0, 1, 3, 4] (by decide)
  have p34 := nt 3 4 (by decide) [0, 1, 2, 5] (by decide)
  have p35 := nt 3 5 (by decide) [0, 1, 2, 4] (by decide)
  have p45 := nt 4 5 (by decide) [0, 1, 2, 3] (by decide)
  simp only [List.all_cons, List.all_nil, Bool.and_true, h10, h20, h21, h30, h31, h32,
    h40, h41, h42, h43, h50, h51, h52, h53, h54]
      at p01 p02 p03 p04 p05 p12 p13 p14 p15 p23 p24 p25 p34 p35 p45
  simp [hasTwin6Adj, twin4, Bool.and_assoc,
    p01, p02, p03, p04, p05, p12, p13, p14, p15, p23, p24, p25, p34, p35, p45]

private lemma isSimp5_to_simp (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (v w0 w1 w2 w3 w4 : Fin 6)
    (hcov : ∀ w : Fin 6, w ≠ v → w ∈ [w0, w1, w2, w3, w4])
    (h : isSimp5 (decide (G.Adj v w0)) (decide (G.Adj v w1)) (decide (G.Adj v w2))
      (decide (G.Adj v w3)) (decide (G.Adj v w4)) (decide (G.Adj w0 w1))
      (decide (G.Adj w0 w2)) (decide (G.Adj w0 w3)) (decide (G.Adj w0 w4))
      (decide (G.Adj w1 w2)) (decide (G.Adj w1 w3)) (decide (G.Adj w1 w4))
      (decide (G.Adj w2 w3)) (decide (G.Adj w2 w4)) (decide (G.Adj w3 w4)) = true) :
    G.IsSimplicial v := by
  refine isSimplicial_of_listPairAll v [w0, w1, w2, w3, w4] hcov ?_
  simpa [listPairAll, isSimp5, Bool.and_assoc] using h

private lemma hasSimpDom6Adj_eq_false (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hnot : ¬ G.IsDominatingSet {v : Fin 6 | G.IsSimplicial v}) :
    hasSimpDom6Adj (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
      (decide (G.Adj 0 4)) (decide (G.Adj 0 5)) (decide (G.Adj 1 2)) (decide (G.Adj 1 3))
      (decide (G.Adj 1 4)) (decide (G.Adj 1 5)) (decide (G.Adj 2 3)) (decide (G.Adj 2 4))
      (decide (G.Adj 2 5)) (decide (G.Adj 3 4)) (decide (G.Adj 3 5)) (decide (G.Adj 4 5)) =
        false := by
  by_contra h
  have ht := Bool.eq_true_of_not_eq_false h
  obtain ⟨h10, h20, h21, h30, h31, h32, h40, h41, h42, h43, h50, h51, h52, h53, h54⟩ :=
    adj_symm_fin6 G
  simp only [hasSimpDom6Adj, slet_eq, Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨hd0, hd1⟩, hd2⟩, hd3⟩, hd4⟩, hd5⟩ := ht
  have hs0 : isSimp5 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
      (decide (G.Adj 0 4)) (decide (G.Adj 0 5)) (decide (G.Adj 1 2)) (decide (G.Adj 1 3))
      (decide (G.Adj 1 4)) (decide (G.Adj 1 5)) (decide (G.Adj 2 3)) (decide (G.Adj 2 4))
      (decide (G.Adj 2 5)) (decide (G.Adj 3 4)) (decide (G.Adj 3 5)) (decide (G.Adj 4 5)) = true →
      G.IsSimplicial 0 := isSimp5_to_simp G 0 1 2 3 4 5 (by decide)
  have hs1 : isSimp5 (decide (G.Adj 0 1)) (decide (G.Adj 1 2)) (decide (G.Adj 1 3))
      (decide (G.Adj 1 4)) (decide (G.Adj 1 5)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
      (decide (G.Adj 0 4)) (decide (G.Adj 0 5)) (decide (G.Adj 2 3)) (decide (G.Adj 2 4))
      (decide (G.Adj 2 5)) (decide (G.Adj 3 4)) (decide (G.Adj 3 5)) (decide (G.Adj 4 5)) = true →
      G.IsSimplicial 1 := fun hh ↦
    isSimp5_to_simp G 1 0 2 3 4 5 (by decide) (by simpa [h10] using hh)
  have hs2 : isSimp5 (decide (G.Adj 0 2)) (decide (G.Adj 1 2)) (decide (G.Adj 2 3))
      (decide (G.Adj 2 4)) (decide (G.Adj 2 5)) (decide (G.Adj 0 1)) (decide (G.Adj 0 3))
      (decide (G.Adj 0 4)) (decide (G.Adj 0 5)) (decide (G.Adj 1 3)) (decide (G.Adj 1 4))
      (decide (G.Adj 1 5)) (decide (G.Adj 3 4)) (decide (G.Adj 3 5)) (decide (G.Adj 4 5)) = true →
      G.IsSimplicial 2 := fun hh ↦
    isSimp5_to_simp G 2 0 1 3 4 5 (by decide) (by simpa [h20, h21] using hh)
  have hs3 : isSimp5 (decide (G.Adj 0 3)) (decide (G.Adj 1 3)) (decide (G.Adj 2 3))
      (decide (G.Adj 3 4)) (decide (G.Adj 3 5)) (decide (G.Adj 0 1)) (decide (G.Adj 0 2))
      (decide (G.Adj 0 4)) (decide (G.Adj 0 5)) (decide (G.Adj 1 2)) (decide (G.Adj 1 4))
      (decide (G.Adj 1 5)) (decide (G.Adj 2 4)) (decide (G.Adj 2 5)) (decide (G.Adj 4 5)) = true →
      G.IsSimplicial 3 := fun hh ↦
    isSimp5_to_simp G 3 0 1 2 4 5 (by decide) (by simpa [h30, h31, h32] using hh)
  have hs4 : isSimp5 (decide (G.Adj 0 4)) (decide (G.Adj 1 4)) (decide (G.Adj 2 4))
      (decide (G.Adj 3 4)) (decide (G.Adj 4 5)) (decide (G.Adj 0 1)) (decide (G.Adj 0 2))
      (decide (G.Adj 0 3)) (decide (G.Adj 0 5)) (decide (G.Adj 1 2)) (decide (G.Adj 1 3))
      (decide (G.Adj 1 5)) (decide (G.Adj 2 3)) (decide (G.Adj 2 5)) (decide (G.Adj 3 5)) = true →
      G.IsSimplicial 4 := fun hh ↦
    isSimp5_to_simp G 4 0 1 2 3 5 (by decide) (by simpa [h40, h41, h42, h43] using hh)
  have hs5 : isSimp5 (decide (G.Adj 0 5)) (decide (G.Adj 1 5)) (decide (G.Adj 2 5))
      (decide (G.Adj 3 5)) (decide (G.Adj 4 5)) (decide (G.Adj 0 1)) (decide (G.Adj 0 2))
      (decide (G.Adj 0 3)) (decide (G.Adj 0 4)) (decide (G.Adj 1 2)) (decide (G.Adj 1 3))
      (decide (G.Adj 1 4)) (decide (G.Adj 2 3)) (decide (G.Adj 2 4)) (decide (G.Adj 3 4)) = true →
      G.IsSimplicial 5 := fun hh ↦
    isSimp5_to_simp G 5 0 1 2 3 4 (by decide) (by simpa [h50, h51, h52, h53, h54] using hh)
  apply hnot
  intro u hu
  fin_cases u
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hd0
    rcases hd0 with ((((h0 | ⟨ha, h1⟩) | ⟨ha, h2⟩) | ⟨ha, h3⟩) | ⟨ha, h4⟩) | ⟨ha, h5⟩
    · exact False.elim (hu (hs0 h0))
    · exact ⟨1, hs1 h1, ha⟩
    · exact ⟨2, hs2 h2, ha⟩
    · exact ⟨3, hs3 h3, ha⟩
    · exact ⟨4, hs4 h4, ha⟩
    · exact ⟨5, hs5 h5, ha⟩
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hd1
    rcases hd1 with ((((h1 | ⟨ha, h0⟩) | ⟨ha, h2⟩) | ⟨ha, h3⟩) | ⟨ha, h4⟩) | ⟨ha, h5⟩
    · exact False.elim (hu (hs1 h1))
    · exact ⟨0, hs0 h0, ha.symm⟩
    · exact ⟨2, hs2 h2, ha⟩
    · exact ⟨3, hs3 h3, ha⟩
    · exact ⟨4, hs4 h4, ha⟩
    · exact ⟨5, hs5 h5, ha⟩
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hd2
    rcases hd2 with ((((h2 | ⟨ha, h0⟩) | ⟨ha, h1⟩) | ⟨ha, h3⟩) | ⟨ha, h4⟩) | ⟨ha, h5⟩
    · exact False.elim (hu (hs2 h2))
    · exact ⟨0, hs0 h0, ha.symm⟩
    · exact ⟨1, hs1 h1, ha.symm⟩
    · exact ⟨3, hs3 h3, ha⟩
    · exact ⟨4, hs4 h4, ha⟩
    · exact ⟨5, hs5 h5, ha⟩
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hd3
    rcases hd3 with ((((h3 | ⟨ha, h0⟩) | ⟨ha, h1⟩) | ⟨ha, h2⟩) | ⟨ha, h4⟩) | ⟨ha, h5⟩
    · exact False.elim (hu (hs3 h3))
    · exact ⟨0, hs0 h0, ha.symm⟩
    · exact ⟨1, hs1 h1, ha.symm⟩
    · exact ⟨2, hs2 h2, ha.symm⟩
    · exact ⟨4, hs4 h4, ha⟩
    · exact ⟨5, hs5 h5, ha⟩
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hd4
    rcases hd4 with ((((h4 | ⟨ha, h0⟩) | ⟨ha, h1⟩) | ⟨ha, h2⟩) | ⟨ha, h3⟩) | ⟨ha, h5⟩
    · exact False.elim (hu (hs4 h4))
    · exact ⟨0, hs0 h0, ha.symm⟩
    · exact ⟨1, hs1 h1, ha.symm⟩
    · exact ⟨2, hs2 h2, ha.symm⟩
    · exact ⟨3, hs3 h3, ha.symm⟩
    · exact ⟨5, hs5 h5, ha⟩
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hd5
    rcases hd5 with ((((h5 | ⟨ha, h0⟩) | ⟨ha, h1⟩) | ⟨ha, h2⟩) | ⟨ha, h3⟩) | ⟨ha, h4⟩
    · exact False.elim (hu (hs5 h5))
    · exact ⟨0, hs0 h0, ha.symm⟩
    · exact ⟨1, hs1 h1, ha.symm⟩
    · exact ⟨2, hs2 h2, ha.symm⟩
    · exact ⟨3, hs3 h3, ha.symm⟩
    · exact ⟨4, hs4 h4, ha.symm⟩

private lemma hasPermis_of_perm6 {G : SimpleGraph (Fin 6)} (p : Fin 6 ≃ Fin 6)
    (hp : IsPermis (G.comap p) [0, 1, 2, 3, 4, 5]) : HasPermis G :=
  ⟨[0, 1, 2, 3, 4, 5].map p, (Iso.isPermis_map_iff ⟨p, fun {_ _} ↦ Iff.rfl⟩ _).mpr hp⟩

private lemma hasPermis_fin_six_d2 (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (h01 : decide (G.Adj 0 1) = true) (h02 : decide (G.Adj 0 2) = true)
    (h03 : decide (G.Adj 0 3) = false) (h04 : decide (G.Adj 0 4) = false)
    (h05 : decide (G.Adj 0 5) = false) (hdeg : ∀ v : Fin 6, 2 ≤ G.degree v)
    (hconn : G.Connected) (hcconn : Gᶜ.Connected)
    (htwin : ∀ u v : Fin 6, u ≠ v → ¬ ∀ w : Fin 6, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w))
    (hsimp : ¬ G.IsDominatingSet {v : Fin 6 | G.IsSimplicial v}) :
    HasPermis G := by
  have hc := thm_n6d2
  simp only [checkN6D2, forallB_eq_true] at hc
  have hspec := hc (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 1 4))
    (decide (G.Adj 1 5)) (decide (G.Adj 2 3)) (decide (G.Adj 2 4)) (decide (G.Adj 2 5))
    (decide (G.Adj 3 4)) (decide (G.Adj 3 5)) (decide (G.Adj 4 5))
  have hm := minDeg2_6_of_forall G hdeg h01 h02 h03 h04 h05
  have hg := isConn6_of_connected G hconn
  have hgc := isConn6_compl_of_connected G hcconn
  have htw := hasTwin6Adj_eq_false G htwin
  have hsm := hasSimpDom6Adj_eq_false G hsimp
  rw [h01, h02, h03, h04, h05] at hg hgc htw hsm
  simp only [Bool.not_true, Bool.not_false] at hgc
  rw [hm, hg, hgc, htw, hsm] at hspec
  simp only [Bool.not_true, Bool.false_or] at hspec
  obtain ⟨h10, h20, h21, h30, h31, h32, h40, h41, h42, h43, h50, h51, h52, h53, h54⟩ :=
    adj_symm_fin6 G
  simp only [Bool.or_eq_true] at hspec
  rcases hspec with (h | h) | h
  · let p : Fin 6 ≃ Fin 6 := Equiv.ofBijective ![1, 2, 0, 3, 4, 5] (by decide)
    refine hasPermis_of_perm6 p (isPermis_of_checkP6 ?_)
    simpa [p, h01, h02, h03, h04, h05, h10, h20, h21, h30, h31, h32,
      h40, h41, h42, h43, h50, h51, h52, h53, h54] using h
  · let p : Fin 6 ≃ Fin 6 := Equiv.ofBijective ![4, 1, 2, 0, 5, 3] (by decide)
    refine hasPermis_of_perm6 p (isPermis_of_checkP6 ?_)
    simpa [p, h01, h02, h03, h04, h05, h10, h20, h21, h30, h31, h32,
      h40, h41, h42, h43, h50, h51, h52, h53, h54] using h
  · let p : Fin 6 ≃ Fin 6 := Equiv.ofBijective ![1, 2, 0, 5, 3, 4] (by decide)
    refine hasPermis_of_perm6 p (isPermis_of_checkP6 ?_)
    simpa [p, h01, h02, h03, h04, h05, h10, h20, h21, h30, h31, h32,
      h40, h41, h42, h43, h50, h51, h52, h53, h54] using h

lemma forall_hasPermis_of_eq {m n : ℕ} (h : m = n)
    (ih : ∀ H : SimpleGraph (Fin n), HasPermis H) :
    ∀ H : SimpleGraph (Fin m), HasPermis H := by
  subst h
  exact ih

lemma exists_hereditary_permis_of_eq {m n k : ℕ} (h : m = n)
    (ih : ∀ H : SimpleGraph (Fin n), ∃ w : List (Fin n), IsPermis H w ∧
      IsPermis (H.induce {i : Fin n | i.1 < k})
        (restrictWord {i : Fin n | i.1 < k} w)) :
    ∀ H : SimpleGraph (Fin m), ∃ w : List (Fin m), IsPermis H w ∧
      IsPermis (H.induce {i : Fin m | i.1 < k})
        (restrictWord {i : Fin m | i.1 < k} w) := by
  subst h
  exact ih

/-- Every simple graph on `Fin 6` has a permis. -/
theorem hasPermis_fin_six (G : SimpleGraph (Fin 6)) : HasPermis G := by
  classical
  have ih : ∀ m < 6, ∀ H : SimpleGraph (Fin m), HasPermis H := fun m hm H ↦
    hasPermis_of_card_le_five (by simp [Nat.card_eq_fintype_card]; omega) H
  by_cases hconn : G.Connected
  · by_cases hcconn : Gᶜ.Connected
    · by_cases htwin : ∃ u v : Fin 6, u ≠ v ∧
          ∀ w : Fin 6, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w)
      · obtain ⟨u, v, huv, htw⟩ := htwin
        exact hasPermis_of_exists_twin huv htw
          (forall_hasPermis_of_eq (by simp [Fintype.card_fin]) (ih 5 (by decide)))
      · by_cases hsimp : G.IsDominatingSet {v : Fin 6 | G.IsSimplicial v}
        · exact hasPermis_of_isDominatingSet_isSimplicial hsimp
        · by_cases hdeg3 : ∀ v : Fin 6, 3 ≤ G.degree v
          · have hcdeg : ∀ v : Fin 6, Gᶜ.degree v ≤ 2 := fun v ↦ by
              have hsum := G.degree_compl v
              have := hdeg3 v
              simp only [Fintype.card_fin] at hsum
              omega
            have hcc : Gᶜᶜ = G := compl_compl G
            rcases iso_pathGraph_or_cycleGraph_of_connected_degree_le_two
                (by decide : 3 ≤ Fintype.card (Fin 6)) hcconn hcdeg with hpath | hcyc
            · obtain ⟨e⟩ := hpath
              rw [← hcc]
              exact (Iso.hasPermis_iff (Iso.complGraph e)).mpr hasPermis_pathGraph_compl_six
            · obtain ⟨e⟩ := hcyc
              rw [← hcc]
              exact (Iso.hasPermis_iff (Iso.complGraph e)).mpr hasPermis_cycleGraph_compl_six
          · by_cases hdeg0 : ∃ v : Fin 6, G.degree v = 0
            · obtain ⟨v₀, hv₀_zero⟩ := hdeg0
              obtain ⟨v₁, hv₁⟩ :=
                Fintype.exists_ne_of_one_lt_card (by decide : 1 < Fintype.card (Fin 6)) v₀
              refine hasPermis_of_exists_disjoint_cut_ind (S := {v₀}) ⟨v₀, rfl⟩ ⟨v₁, hv₁⟩
                (fun u hu v _ hadj ↦ ?_) (by simpa [Fintype.card_fin] using ih)
              rw [show u = v₀ from hu] at hadj
              have hpos : 0 < G.degree v₀ :=
                Finset.card_pos.mpr ⟨v, (mem_neighborFinset G v₀ v).mpr hadj⟩
              omega
            · by_cases hdeg1 : ∃ v : Fin 6, G.degree v = 1
              · obtain ⟨u₀, hu₀⟩ := hdeg1
                exact hasPermis_of_exists_degree_one_hered hu₀
                  (forall_hasPermis_of_eq (by simp [Fintype.card_fin]) (ih 4 (by decide)))
                  (fun k hk3 hk_lt ↦ by
                    simp only [Fintype.card_fin] at hk_lt
                    obtain rfl : k = 3 := by omega
                    exact exists_hereditary_permis_of_eq (by simp [Fintype.card_fin])
                      exists_hereditary_permis_four)
              · push Not at hdeg3 hdeg0 hdeg1
                obtain ⟨v₀, hv₀⟩ := hdeg3
                have hdeg2 : ∀ v : Fin 6, 2 ≤ G.degree v := fun v ↦ by
                  have h0 := hdeg0 v
                  have h1 := hdeg1 v
                  omega
                have hv₀_eq : G.degree v₀ = 2 := by
                  have := hdeg2 v₀
                  omega
                obtain ⟨e, he0, he_adj⟩ :=
                  exists_neighborFrontEquiv G v₀ hv₀_eq (by decide)
                let H : SimpleGraph (Fin 6) := G.comap e
                let iso : H ≃g G := ⟨e, fun {_ _} ↦ Iff.rfl⟩
                refine (Iso.hasPermis_iff iso).mp ?_
                have h0j : ∀ j : Fin 6, H.Adj 0 j ↔ (1 ≤ j.1 ∧ j.1 ≤ 2) := fun j ↦ by
                  simpa [H, show e 0 = v₀ from he0] using he_adj j
                have himg : iso '' {v : Fin 6 | H.IsSimplicial v} =
                    {v : Fin 6 | G.IsSimplicial v} := by
                  ext w
                  constructor
                  · rintro ⟨x, hx, rfl⟩
                    exact (iso.isSimplicial_iff x).mpr hx
                  · intro hw
                    refine ⟨iso.symm w, (iso.isSimplicial_iff (iso.symm w)).mp
                      (by rw [iso.apply_symm_apply]; exact hw), iso.apply_symm_apply w⟩
                exact hasPermis_fin_six_d2 H
                  (decide_eq_true ((h0j 1).mpr (by decide)))
                  (decide_eq_true ((h0j 2).mpr (by decide)))
                  (decide_eq_false (by simp [h0j 3]))
                  (decide_eq_false (by simp [h0j 4]))
                  (decide_eq_false (by simp [h0j 5]))
                  (fun v ↦ by rw [← iso.degree_eq v]; exact hdeg2 (iso v))
                  (iso.connected_iff.mpr hconn)
                  ((Iso.complGraph iso).connected_iff.mpr hcconn)
                  (fun u v huv htw ↦ htwin ⟨iso u, iso v, iso.injective.ne huv,
                    fun w hwu hwv ↦ by
                      have h1 := htw (iso.symm w)
                        (fun h ↦ hwu (by rw [← iso.apply_symm_apply w, h]))
                        (fun h ↦ hwv (by rw [← iso.apply_symm_apply w, h]))
                      change G.Adj (e u) (e (iso.symm w)) ↔
                        G.Adj (e v) (e (iso.symm w)) at h1
                      rwa [show e (iso.symm w) = w from iso.apply_symm_apply w] at h1⟩)
                  (fun hdom ↦ hsimp (himg ▸ (iso.isDominatingSet_image_iff _).mpr hdom))
    · exact hasPermis_of_not_connected_compl (by decide) hcconn
        (by simpa [Fintype.card_fin] using ih)
  · exact hasPermis_of_not_connected (by decide) hconn (by simpa [Fintype.card_fin] using ih)

/-- Every finite graph on at most `6` vertices has a permis. -/
theorem hasPermis_of_card_le_six {V : Type*} [Finite V] (hcard : Nat.card V ≤ 6)
    (G : SimpleGraph V) :
    HasPermis G := by
  classical
  cases nonempty_fintype V
  have hfc : Fintype.card V ≤ 6 := by simpa [Nat.card_eq_fintype_card] using hcard
  by_cases h5 : Fintype.card V ≤ 5
  · exact hasPermis_of_card_le_five (by simpa [Nat.card_eq_fintype_card] using h5) G
  · have h6 : Fintype.card V = 6 := by omega
    let e : V ≃ Fin 6 := Fintype.equivFinOfCardEq h6
    let H : SimpleGraph (Fin 6) := G.comap e.symm
    exact (Iso.hasPermis_iff ⟨e, fun {_ _} ↦ by simp [H]⟩).mpr (hasPermis_fin_six H)

end SixVertices

end Papers.arxiv_2307_05216
