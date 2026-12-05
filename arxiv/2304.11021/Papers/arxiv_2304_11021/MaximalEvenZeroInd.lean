module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grahame Erskine, Terry Griggs, Robert
   Lewis, James Tuite, "Mutually avoiding Eulerian circuits", arXiv:2304.11021,
   https://arxiv.org/abs/2304.11021. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11021.MaximalEvenZero

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inductive Proof 2 and Avoidance Index `3` for $K_{4,\dots,4}$ (`thm:max0mod4`) in arXiv:2304.11021

This module formalizes the inductive splicing proof (`thm_max0mod4_proof2`), the exact avoidance
index Observation (`completeEquipartiteGraph_avoidanceIndex`), and the headline theorem
`thm_max0mod4` from Section 2 (`sec:maximal`) of G. Erskine, T. Griggs, R. Lewis, and J. Tuite,
*Mutually avoiding Eulerian circuits* (`arXiv:2304.11021`, lines 319–343).

## Main declarations

- `Papers.arxiv_2304_11021.completeEquipartite_step_family`
- `Papers.arxiv_2304_11021.thm_max0mod4_proof2`
- `Papers.arxiv_2304_11021.completeEquipartiteGraph_avoidanceIndex`
- `Papers.arxiv_2304_11021.thm_max0mod4`

## Source correspondence

`Eulerian.tex` (`arXiv:2304.11021`, Section 2, lines 319–343):
- `\label{thm:max0mod4}` (Proof 2 and Observation).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_11021

open SimpleGraph

section ThmMax0Mod4Proof2AndObs

private lemma forall₂_flatten_of_blocks {α : Type*} {R : α → α → Prop} :
    ∀ {bs₁ bs₂ : List (List α)}, List.Forall₂ (List.Forall₂ R) bs₁ bs₂ →
      List.Forall₂ R bs₁.flatten bs₂.flatten
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h1 h2 => by
    have hrest := forall₂_flatten_of_blocks h2
    induction h1 with
    | nil => exact hrest
    | cons hx _ ih => exact .cons hx ih

private lemma zip_cons_append_eq {α : Type*} (hd : α) (tl l : List α) :
    (hd :: (tl ++ l)).zip (tl ++ l) =
      (hd :: tl).zip tl ++ ((hd :: tl).getLast (by simp) :: l).zip l := by
  induction tl generalizing hd with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.zip_cons_cons, List.getLast_cons_cons]
    congr 1
    exact ih x

private lemma zip_flatten_cons_cons {α : Type*} (u₀ hd : α) (tl : List α)
    (bs : List (List α)) :
    (u₀ :: ((hd :: tl) :: bs).flatten).zip ((hd :: tl) :: bs).flatten =
      (u₀, hd) :: ((hd :: tl).zip tl ++
        ((hd :: tl).getLast (by simp) :: bs.flatten).zip bs.flatten) := by
  simp only [List.flatten_cons, List.cons_append, List.zip_cons_cons]
  congr 1
  exact zip_cons_append_eq hd tl bs.flatten

private lemma zip_flatten_mem_link {α : Type*} :
    ∀ (u₀ : α) (bs : List (List α)) (hne : ∀ b ∈ bs, b ≠ [])
      (j : ℕ) (hj : j < bs.length),
      let prev :=
        if _hj0 : j = 0 then u₀
        else bs[j - 1].getLast (hne _ (List.getElem_mem (by omega)))
      (prev, bs[j].head (hne _ (List.getElem_mem hj))) ∈ (u₀ :: bs.flatten).zip bs.flatten := by
  intro u₀ bs hne
  induction bs generalizing u₀ with
  | nil => intro j hj; simp at hj
  | cons b bs ih =>
    intro j hj
    rcases List.exists_cons_of_ne_nil (hne b (.head _)) with ⟨hd, tl, rfl⟩
    rw [zip_flatten_cons_cons]
    cases j with
    | zero =>
      simp only [↓reduceDIte, List.getElem_cons_zero, List.head_cons]
      exact .head _
    | succ j' =>
      apply List.mem_cons_of_mem
      apply List.mem_append_right
      have ih' := ih ((hd :: tl).getLast (by simp)) (fun x hx ↦ hne x (.tail _ hx)) j'
        (Nat.lt_of_succ_lt_succ hj)
      rcases j' with _ | j''
      · simpa using ih'
      · simpa [List.getElem_cons_succ] using ih'

private lemma zip_flatten_mem_internal {α : Type*} :
    ∀ (u₀ : α) (bs : List (List α)), (∀ b ∈ bs, b ≠ []) →
      ∀ (j : ℕ) (hj : j < bs.length), ∀ p ∈ (bs[j].zip bs[j].tail),
        p ∈ (u₀ :: bs.flatten).zip bs.flatten := by
  intro u₀ bs hne
  induction bs generalizing u₀ with
  | nil => intro j hj; simp at hj
  | cons b bs ih =>
    intro j hj p hp
    rcases List.exists_cons_of_ne_nil (hne b (.head _)) with ⟨hd, tl, rfl⟩
    rw [zip_flatten_cons_cons]
    apply List.mem_cons_of_mem
    cases j with
    | zero =>
      apply List.mem_append_left
      simpa using hp
    | succ j' =>
      apply List.mem_append_right
      exact ih ((hd :: tl).getLast (by simp)) (fun x hx ↦ hne x (.tail _ hx)) j'
        (Nat.lt_of_succ_lt_succ hj) p hp

private lemma zip_flatten_mem_adj {V : Type*} {G : SimpleGraph V} :
    ∀ (u₀ : V) (bs : List (List V)) (hne : ∀ b ∈ bs, b ≠ []),
      (∀ j (hj : j < bs.length),
        let prev :=
          if _hj0 : j = 0 then u₀
          else bs[j - 1].getLast (hne _ (List.getElem_mem (by omega)))
        G.Adj prev (bs[j].head (hne _ (List.getElem_mem hj)))) →
      (∀ j (hj : j < bs.length), ∀ p ∈ bs[j].zip bs[j].tail, G.Adj p.1 p.2) →
      ∀ p ∈ (u₀ :: bs.flatten).zip bs.flatten, G.Adj p.1 p.2 := by
  intro u₀ bs hne hlink hint p hmem
  induction bs generalizing u₀ with
  | nil => simp at hmem
  | cons b bs ih =>
    rcases List.exists_cons_of_ne_nil (hne b (.head _)) with ⟨hd, tl, rfl⟩
    rw [zip_flatten_cons_cons] at hmem
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · have hl := hlink 0 (by simp)
      simpa using hl
    · rcases List.mem_append.mp hmem' with hp | hp
      · exact hint 0 (by simp) _ hp
      · refine ih ((hd :: tl).getLast (by simp)) (fun x hx ↦ hne x (.tail _ hx)) ?_ ?_ hp
        · intro j hj
          have hl := hlink (j + 1) (by simp; omega)
          rcases j with _ | j'
          · simpa using hl
          · simpa [List.getElem_cons_succ] using hl
        · intro j hj
          exact hint (j + 1) (by simp; omega)

private lemma zip_flatten_all_adj {V : Type*} {G : SimpleGraph V}
    (u₀ : V) (bs : List (List V)) (hne : ∀ b ∈ bs, b ≠ [])
    (hlink : ∀ j (hj : j < bs.length),
      let prev :=
        if _hj0 : j = 0 then u₀
        else bs[j - 1].getLast (hne _ (List.getElem_mem (by omega)))
      G.Adj prev (bs[j].head (hne _ (List.getElem_mem hj))))
    (hint : ∀ j (hj : j < bs.length), ∀ p ∈ bs[j].zip bs[j].tail, G.Adj p.1 p.2)
    (i : ℕ) (hi : i < bs.flatten.length) :
    G.Adj ((u₀ :: bs.flatten)[i]'(by rw [List.length_cons]; omega)) (bs.flatten[i]'hi) := by
  have hi' : i < ((u₀ :: bs.flatten).zip bs.flatten).length := by
    rw [List.length_zip, List.length_cons]
    omega
  have hmem : ((u₀ :: bs.flatten)[i]'(by rw [List.length_cons]; omega), bs.flatten[i]'hi) ∈
      (u₀ :: bs.flatten).zip bs.flatten := by
    rw [← @List.getElem_zip _ _ (u₀ :: bs.flatten) bs.flatten i hi']
    exact List.getElem_mem _
  exact zip_flatten_mem_adj u₀ bs hne hlink hint _ hmem

/-- Inductive extension step for Proof 2 and the Observation in `thm:max0mod4`: given `r` mutually
avoiding Eulerian circuits at `(0, 0)` on `completeEquipartiteGraph k 4` (`k ≥ 2`), splice a
shifted copy of `K_{4,4}` between each part `p < k` and the new part `k` to obtain `r` mutually
avoiding Eulerian circuits on `completeEquipartiteGraph (k + 1) 4`. -/
theorem completeEquipartite_step_family {k r : ℕ} (hk : 2 ≤ k)
    (C : Fin r → (completeEquipartiteGraph k 4).Walk (⟨0, by omega⟩, 0) (⟨0, by omega⟩, 0))
    (hC : (completeEquipartiteGraph k 4).MutuallyAvoidingEulerian C) :
    ∃ C' : Fin r →
        (completeEquipartiteGraph (k + 1) 4).Walk (⟨0, by omega⟩, 0) (⟨0, by omega⟩, 0),
      (completeEquipartiteGraph (k + 1) 4).MutuallyAvoidingEulerian C' := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  let G := completeEquipartiteGraph k 4
  let G' := completeEquipartiteGraph (k + 1) 4
  let C₀ := C ⟨0, hr⟩
  let L : ℕ := 8 * k * (k - 1)
  have hL_len : ∀ m : Fin r, (C m).length = L := fun m ↦ by
    rw [(hC.1 m).length_eq_card_edgeFinset, completeEquipartiteGraph_edgeFinset_card]
  have hL_pos : 0 < L :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hidx_ex : ∀ p : Fin k,
      ∃ i : ℕ, 1 ≤ i ∧ i < L ∧ C₀.getVert i = (p, 0) := fun p ↦ by
    by_cases hp : p = ⟨0, by omega⟩
    · subst hp
      rw [← hL_len ⟨0, hr⟩]
      exact exists_interior_getVert_eq_self (hC.1 ⟨0, hr⟩)
        (by rw [completeEquipartiteGraph_isRegularOfDegree_four]; omega)
    · rw [← hL_len ⟨0, hr⟩]
      exact exists_interior_getVert_eq_of_ne (hC.1 ⟨0, hr⟩) (by simp [Prod.ext_iff, hp])
        (by rw [completeEquipartiteGraph_isRegularOfDegree_four]; omega)
  let idx : Fin k → ℕ := fun p ↦ Classical.choose (hidx_ex p)
  have hidx_spec : ∀ p : Fin k, 1 ≤ idx p ∧ idx p < L ∧ C₀.getVert (idx p) = (p, 0) :=
    fun p ↦ Classical.choose_spec (hidx_ex p)
  have hidx_inj : Function.Injective idx := fun p₁ p₂ h ↦ by
    have h1 := (hidx_spec p₁).2.2
    have h2 := (hidx_spec p₂).2.2
    rw [h] at h1
    exact congrArg Prod.fst (h1.symm.trans h2)
  let findPart : ℕ → Option (Fin k) := fun j ↦ (List.finRange k).find? (fun p ↦ j + 1 == idx p)
  have hfind_eq : ∀ (j : ℕ) (p : Fin k), findPart j = some p ↔ j + 1 = idx p := fun j p ↦ by
    constructor
    · intro h
      have := List.find?_some h
      simpa using this
    · intro h
      have hmem : p ∈ List.finRange k := List.mem_finRange p
      have hne : findPart j ≠ none := by
        intro hnone
        have := List.find?_eq_none.mp hnone p hmem
        simp [h] at this
      obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hne
      have hqeq := List.find?_some hq
      simp only [beq_iff_eq] at hqeq
      have : q = p := hidx_inj (hqeq.symm.trans h)
      rwa [← this]
  let shiftTail : Fin k → Fin 4 → List (Fin (k + 1) × Fin 4) := fun p y ↦
    k44C0Tail.map fun q ↦ if q.1 = 0 then (p.castSucc, q.2 + y) else (Fin.last k, q.2 + y)
  let mkBlock : Fin r → ℕ → List (Fin (k + 1) × Fin 4) := fun m j ↦
    let u := (C m).getVert (j + 1)
    let u' : Fin (k + 1) × Fin 4 := (u.1.castSucc, u.2)
    match findPart j with
    | none => [u']
    | some p => u' :: shiftTail p u.2
  let blocks : Fin r → List (List (Fin (k + 1) × Fin 4)) := fun m ↦
    (List.range L).map (mkBlock m)
  let vs : Fin r → List (Fin (k + 1) × Fin 4) := fun m ↦ (blocks m).flatten
  have hne_bs : ∀ (m : Fin r) (b : List (Fin (k + 1) × Fin 4)), b ∈ blocks m → b ≠ [] := by
    intro m b hb
    simp only [blocks, List.mem_map, List.mem_range] at hb
    rcases hb with ⟨j, _, rfl⟩
    dsimp only [mkBlock]
    cases findPart j <;> simp
  have hpart_at : ∀ (m : Fin r) (j : ℕ) (p : Fin k),
      findPart j = some p → ((C m).getVert (j + 1)).1 = p := by
    intro m j p hfp
    have hidx_j : j + 1 = idx p := (hfind_eq j p).mp hfp
    have hC0v : C₀.getVert (j + 1) = (p, 0) := hidx_j ▸ (hidx_spec p).2.2
    rcases eq_or_ne m ⟨0, hr⟩ with rfl | hm0
    · exact congrArg Prod.fst hC0v
    · have hav0 := (hC.2 hm0.symm).2 (j + 1) (by omega)
        (by rw [hL_len ⟨0, hr⟩]; have := (hidx_spec p).2.1; omega)
      have hnot_adj : ¬ G.Adj (C₀.getVert (j + 1)) ((C m).getVert (j + 1)) := hav0.2
      rw [hC0v, completeEquipartiteGraph_adj] at hnot_adj
      exact (not_not.mp hnot_adj).symm
  have hblock_last : ∀ (m : Fin r) (j : ℕ) (hj : j < L),
      ((blocks m)[j]'(by simp [blocks, hj])).getLast (hne_bs m _ (List.getElem_mem _)) =
        (((C m).getVert (j + 1)).1.castSucc, ((C m).getVert (j + 1)).2) := by
    intro m j hj
    have haux : ∀ (o : Option (Fin k)) (ho : findPart j = o)
        (hne : (match o with
          | none => [(((C m).getVert (j + 1)).1.castSucc, ((C m).getVert (j + 1)).2)]
          | some p => (((C m).getVert (j + 1)).1.castSucc, ((C m).getVert (j + 1)).2) ::
              shiftTail p ((C m).getVert (j + 1)).2) ≠ []),
        (match o with
          | none => [(((C m).getVert (j + 1)).1.castSucc, ((C m).getVert (j + 1)).2)]
          | some p => (((C m).getVert (j + 1)).1.castSucc, ((C m).getVert (j + 1)).2) ::
              shiftTail p ((C m).getVert (j + 1)).2).getLast hne =
          (((C m).getVert (j + 1)).1.castSucc, ((C m).getVert (j + 1)).2) := by
      rintro (_ | p) ho hne
      · simp
      · have hst : shiftTail p ((C m).getVert (j + 1)).2 ≠ [] := by
          simp [shiftTail, k44C0Tail_ne_nil]
        rw [List.getLast_cons hst]
        have hlast_shift : (shiftTail p ((C m).getVert (j + 1)).2).getLast hst =
            (p.castSucc, ((C m).getVert (j + 1)).2) := by
          dsimp only [shiftTail]
          rw [List.getLast_map, k44C0Tail_getLast]
          simp
        rw [hlast_shift, hpart_at m j p ho]
    simp only [blocks, List.getElem_map, List.getElem_range]
    exact haux (findPart j) rfl _
  have hblock_head : ∀ (m : Fin r) (j : ℕ) (hj : j < L),
      ((blocks m)[j]'(by simp [blocks, hj])).head (hne_bs m _ (List.getElem_mem _)) =
        (((C m).getVert (j + 1)).1.castSucc, ((C m).getVert (j + 1)).2) := by
    intro m j hj
    have haux : ∀ (o : Option (Fin k))
        (hne : (match o with
          | none => [(((C m).getVert (j + 1)).1.castSucc, ((C m).getVert (j + 1)).2)]
          | some p => (((C m).getVert (j + 1)).1.castSucc, ((C m).getVert (j + 1)).2) ::
              shiftTail p ((C m).getVert (j + 1)).2) ≠ []),
        (match o with
          | none => [(((C m).getVert (j + 1)).1.castSucc, ((C m).getVert (j + 1)).2)]
          | some p => (((C m).getVert (j + 1)).1.castSucc, ((C m).getVert (j + 1)).2) ::
              shiftTail p ((C m).getVert (j + 1)).2).head hne =
          (((C m).getVert (j + 1)).1.castSucc, ((C m).getVert (j + 1)).2) := by
      rintro (_ | p) hne <;> simp
    simp only [blocks, List.getElem_map, List.getElem_range]
    exact haux (findPart j) _
  have hadj_vs : ∀ m : Fin r, ∀ i (hi : i < (vs m).length),
      G'.Adj (((⟨0, by omega⟩, 0) :: vs m)[i]'(by simp; omega)) ((vs m)[i]'hi) := by
    intro m i hi
    refine zip_flatten_all_adj (⟨0, by omega⟩, 0) (blocks m) (hne_bs m) ?_ ?_ i hi
    · intro j hj
      have hjL : j < L := by simpa [blocks] using hj
      rw [hblock_head m j hjL]
      have hadj_C := (C m).adj_getVert_succ (i := j) (by rw [hL_len m]; exact hjL)
      rw [completeEquipartiteGraph_adj] at hadj_C
      by_cases hj0 : j = 0
      · subst hj0
        simp only [↓reduceDIte, Nat.zero_add, Walk.getVert_zero] at hadj_C ⊢
        simpa [G', completeEquipartiteGraph_adj, Fin.ext_iff] using hadj_C
      · simp only [hj0, ↓reduceDIte]
        rw [hblock_last m (j - 1) (by omega), show j - 1 + 1 = j by omega]
        simpa [G', completeEquipartiteGraph_adj, Fin.ext_iff] using hadj_C
    · intro j hj q hq
      have hjL : j < L := by simpa [blocks] using hj
      simp only [blocks, List.getElem_map, List.getElem_range] at hq
      dsimp only [mkBlock] at hq
      cases hfp : findPart j with
      | none => simp [hfp] at hq
      | some p =>
        rw [hfp] at hq
        let f : Fin 2 × Fin 4 → Fin (k + 1) × Fin 4 := fun w ↦
          if w.1 = 0 then (p.castSucc, w.2 + ((C m).getVert (j + 1)).2)
          else (Fin.last k, w.2 + ((C m).getVert (j + 1)).2)
        have hcons_eq : ((C m).getVert (j + 1)).1.castSucc = p.castSucc :=
          congrArg Fin.castSucc (hpart_at m j p hfp)
        rw [hcons_eq] at hq
        have hq' : q ∈ (((0, 0) :: k44C0Tail).map f).zip (k44C0Tail.map f) := by
          have hf0 : f (0, 0) = (p.castSucc, ((C m).getVert (j + 1)).2) := by simp [f]
          simpa [List.map_cons, hf0, shiftTail] using hq
        rw [List.zip_map, List.mem_map] at hq'
        rcases hq' with ⟨⟨w₁, w₂⟩, hw, rfl⟩
        obtain ⟨idx_w, hidx_w, hpair_w⟩ := List.mem_iff_getElem.mp hw
        have hidx_len : idx_w < k44C0Tail.length := by
          simp only [List.length_zip, List.length_cons] at hidx_w
          omega
        have h1ne := k44C0Tail_adj_chain idx_w hidx_len
        have hget : (((0, 0) :: k44C0Tail).zip k44C0Tail)[idx_w]'hidx_w =
            (((0, 0) :: k44C0Tail)[idx_w]'(by simp; omega), k44C0Tail[idx_w]'hidx_len) := by
          simp
        rw [hget] at hpair_w
        cases hpair_w
        have hf_ne :
            (f (((0, 0) :: k44C0Tail)[idx_w]'(by simp; omega))).1 ≠
              (f (k44C0Tail[idx_w]'hidx_len)).1 := by
          dsimp only [f]
          generalize h1a : (((0, 0) :: k44C0Tail)[idx_w]'(by simp; omega)).1 = x₁
          generalize h1b : (k44C0Tail[idx_w]'hidx_len).1 = x₂
          fin_cases x₁ <;> fin_cases x₂
          · exact absurd (h1a.trans h1b.symm) h1ne
          · simp [(Fin.castSucc_lt_last p).ne]
          · simp [(Fin.castSucc_lt_last p).ne.symm]
          · exact absurd (h1a.trans h1b.symm) h1ne
        simpa [G', completeEquipartiteGraph_adj] using hf_ne
  have hlast_vs : ∀ m : Fin r, (vs m).getLastD (⟨0, by omega⟩, 0) = (⟨0, by omega⟩, 0) := by
    intro m
    have hL1 : L - 1 < L := by omega
    have hgetLastD : ∀ (l : List (Fin (k + 1) × Fin 4)) (hl : l ≠ []) d,
        l.getLastD d = l.getLast hl := by
      intro l
      induction l with
      | nil => intro hl _; exact absurd rfl hl
      | cons x xs ih =>
        intro hl d
        cases xs with
        | nil => simp
        | cons y ys => simpa using ih (by simp) d
    have hlast_split : ∀ (l : List (List (Fin (k + 1) × Fin 4))) (hl : l ≠ [])
        (hne_l : ∀ b ∈ l, b ≠ []),
        l.flatten.getLastD (⟨0, by omega⟩, 0) =
          (l.getLast hl).getLast (hne_l _ (List.getLast_mem hl)) := by
      intro l hl hne_l
      induction l with
      | nil => exact absurd rfl hl
      | cons b bs ih =>
        cases bs with
        | nil =>
          simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.getLast_singleton]
          exact hgetLastD b (hne_l b (.head _)) _
        | cons b' bs' =>
          have hfl_ne : (b' :: bs').flatten ≠ [] := by
            intro hemp
            have h0 := List.flatten_eq_nil_iff.mp hemp
            exact hne_l b' (.tail _ (.head _)) (h0 _ (.head _))
          rw [List.flatten_cons]
          rw [hgetLastD (b ++ (b' :: bs').flatten)
              (List.append_ne_nil_of_right_ne_nil _ hfl_ne),
            List.getLast_append_of_right_ne_nil _ _ hfl_ne,
            ← hgetLastD (b' :: bs').flatten hfl_ne (⟨0, by omega⟩, 0)]
          exact ih (by simp) (fun x hx ↦ hne_l x (.tail _ hx))
    rw [hlast_split (blocks m) (by simp [blocks]; omega) (hne_bs m)]
    have hlast_bs : (blocks m).getLast (by simp [blocks]; omega) =
        (blocks m)[L - 1]'(by simp [blocks]; omega) := by
      rw [List.getLast_eq_getElem]
      simp [blocks]
    simp_rw [hlast_bs]
    rw [hblock_last m (L - 1) hL1, show L - 1 + 1 = L by omega, ← hL_len m, Walk.getVert_length]
    rfl
  let C' : Fin r → G'.Walk (⟨0, by omega⟩, 0) (⟨0, by omega⟩, 0) := fun m ↦
    (walkFromList (vs m) (⟨0, by omega⟩, 0) (hadj_vs m)).copy rfl (hlast_vs m)
  have hlen_vs : ∀ m : Fin r, (vs m).length = 8 * (k + 1) * k := by
    intro m
    have hsplit_len : ∀ (n : ℕ),
        ((List.range n).map (fun j ↦ (mkBlock m j).length)).sum =
          n + 16 * ((List.range n).filter (fun j ↦ (findPart j).isSome)).length := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, ih, List.filter_append, List.length_append]
        dsimp only [mkBlock]
        cases hfp : findPart n with
        | none => simp [hfp]; omega
        | some p => simp [hfp, shiftTail, k44C0Tail_length]; omega
    have hfilt_card : ((List.range L).filter (fun j ↦ (findPart j).isSome)).length = k := by
      let S := (Finset.range L).filter (fun j ↦ (findPart j).isSome)
      have hcard_eq : ((List.range L).filter (fun j ↦ (findPart j).isSome)).length = S.card := by
        clear hsplit_len
        rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
        congr 1; ext x; simp [S]
      rw [hcard_eq]
      have hbij : S.card = (Finset.univ : Finset (Fin k)).card := by
        refine Finset.card_bij (fun j hj ↦ Classical.choose (Option.isSome_iff_exists.mp
            (Finset.mem_filter.mp hj).2))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun j₁ hj₁ j₂ hj₂ hchoose ↦ ?_)
          (fun p _ ↦ ?_)
        · have h1 := (hfind_eq j₁ _).mp
            (Classical.choose_spec (Option.isSome_iff_exists.mp (Finset.mem_filter.mp hj₁).2))
          have h2 := (hfind_eq j₂ _).mp
            (Classical.choose_spec (Option.isSome_iff_exists.mp (Finset.mem_filter.mp hj₂).2))
          rw [hchoose] at h1
          omega
        · have hfp := (hfind_eq (idx p - 1) p).mpr (by have := (hidx_spec p).1; omega)
          refine ⟨idx p - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
          · have := (hidx_spec p).1; have := (hidx_spec p).2.1; omega
          · simp [hfp]
          · have his : (findPart (idx p - 1)).isSome = true := by simp [hfp]
            have hp_spec := Classical.choose_spec (Option.isSome_iff_exists.mp his)
            exact Option.some_injective _ (hp_spec.symm.trans hfp)
      simpa using hbij
    have hflat_len : (vs m).length = ((List.range L).map (fun j ↦ (mkBlock m j).length)).sum := by
      simp [vs, blocks, List.length_flatten]; rfl
    rw [hflat_len, hsplit_len L, hfilt_card]
    dsimp only [L]
    calc 8 * k * (k - 1) + 16 * k
        = 8 * k * (k - 1 + 2) := by ring
      _ = 8 * (k + 1) * k := by rw [show k - 1 + 2 = k + 1 by omega]; ring
  have hcastSucc_of_ne : ∀ {x : Fin (k + 1)}, x ≠ Fin.last k →
      ∃ p : Fin k, p.castSucc = x := fun {x} hx ↦
    ⟨⟨x.1, lt_of_le_of_ne (Nat.lt_succ_iff.mp x.2) (fun h ↦ hx (Fin.ext h))⟩, Fin.ext rfl⟩
  have hcross_mem : ∀ (m : Fin r) (p₁ : Fin k) (x z : Fin 4),
      s((p₁.castSucc, x), (Fin.last k, z)) ∈
        (((⟨0, by omega⟩, 0) :: vs m).zip (vs m)).map (fun p ↦ s(p.1, p.2)) := by
    intro m p₁ x z
    let j := idx p₁ - 1
    have hjL : j < L := by have := (hidx_spec p₁).1; have := (hidx_spec p₁).2.1; omega
    have hfp : findPart j = some p₁ := (hfind_eq j p₁).mpr (by have := (hidx_spec p₁).1; omega)
    let y := ((C m).getVert (j + 1)).2
    have hmem_k44 := k44C0Tail_mem_edges (x - y) (z - y)
    rw [List.mem_map] at hmem_k44
    rcases hmem_k44 with ⟨⟨q₁, q₂⟩, hq_zip, hq_sym⟩
    let f : Fin 2 × Fin 4 → Fin (k + 1) × Fin 4 := fun w ↦
      if w.1 = 0 then (p₁.castSucc, w.2 + y) else (Fin.last k, w.2 + y)
    have hf_zip : (f q₁, f q₂) ∈ ((blocks m)[j]'(by simp [blocks, hjL])).zip
        ((blocks m)[j]'(by simp [blocks, hjL])).tail := by
      simp only [blocks, List.getElem_map, List.getElem_range]
      dsimp only [mkBlock]
      rw [hfp]
      have hcons_eq : ((C m).getVert (j + 1)).1.castSucc = p₁.castSucc :=
        congrArg Fin.castSucc (hpart_at m j p₁ hfp)
      rw [hcons_eq]
      have hf0 : f (0, 0) = (p₁.castSucc, y) := by simp [f]
      have hzip_m : ((f q₁, f q₂) ∈
          (((0, 0) :: k44C0Tail).map f).zip (k44C0Tail.map f)) := by
        rw [List.zip_map]
        exact List.mem_map.mpr ⟨(q₁, q₂), hq_zip, rfl⟩
      simpa [List.map_cons, hf0, shiftTail, y] using hzip_m
    refine List.mem_map.mpr ⟨(f q₁, f q₂),
      zip_flatten_mem_internal _ (blocks m) (hne_bs m) j (by simp [blocks, hjL]) _ hf_zip, ?_⟩
    have hf_sym := congrArg (Sym2.map f) hq_sym
    simpa [f] using hf_sym
  have hlen_C' : ∀ m : Fin r, (C' m).length = 8 * (k + 1) * k := fun m ↦ by
    dsimp only [C']
    rw [Walk.length_copy, walkFromList_length, hlen_vs m]
  have hC'_eul : ∀ m : Fin r, (C' m).IsEulerian := fun m ↦ by
    have hcov : G'.edgeFinset ⊆ (C' m).edges.toFinset := by
      intro e he
      rw [List.mem_toFinset]
      have hedges_eq : (C' m).edges =
          (((⟨0, by omega⟩, 0) :: vs m).zip (vs m)).map (fun p ↦ s(p.1, p.2)) := by
        dsimp only [C']
        rw [Walk.edges_copy, walkFromList_edges]
      rw [hedges_eq]
      induction e using Sym2.ind with | _ v₁ v₂ =>
        rcases v₁ with ⟨x₁, y₁⟩
        rcases v₂ with ⟨x₂, y₂⟩
        have hadj_e := G'.mem_edgeSet.mp (mem_edgeFinset.mp he)
        rw [completeEquipartiteGraph_adj] at hadj_e
        by_cases hv1 : x₁ = Fin.last k <;> by_cases hv2 : x₂ = Fin.last k
        · exact absurd (hv1.trans hv2.symm) hadj_e
        · obtain ⟨p₂, hp₂⟩ := hcastSucc_of_ne hv2
          rw [← hp₂, hv1, Sym2.eq_swap]
          exact hcross_mem m p₂ y₂ y₁
        · obtain ⟨p₁, hp₁⟩ := hcastSucc_of_ne hv1
          rw [← hp₁, hv2]
          exact hcross_mem m p₁ y₁ y₂
        · obtain ⟨p₁, hp₁⟩ := hcastSucc_of_ne hv1
          obtain ⟨p₂, hp₂⟩ := hcastSucc_of_ne hv2
          have hp12 : p₁ ≠ p₂ := fun h ↦ hadj_e (by rw [← hp₁, ← hp₂, h])
          have heG : s((p₁, y₁), (p₂, y₂)) ∈ G.edgeSet := by
            simp [G, hp12]
          have hmem_Cm := (hC.1 m).mem_edges_iff.mpr heG
          obtain ⟨j, hj_len, hj_eq⟩ := List.mem_iff_getElem.mp hmem_Cm
          have hjL : j < L := by simpa [Walk.length_edges, hL_len m] using hj_len
          rw [Walk.getElem_edges] at hj_eq
          have hlink := zip_flatten_mem_link (⟨0, by omega⟩, 0) (blocks m) (hne_bs m) j
            (by simp [blocks, hjL])
          refine List.mem_map.mpr ⟨_, hlink, ?_⟩
          have hprev : (if hj0 : j = 0 then (⟨0, by omega⟩, (0 : Fin 4))
              else ((blocks m)[j - 1]'(by simp [blocks]; omega)).getLast
                (hne_bs m _ (List.getElem_mem _))) =
              (((C m).getVert j).1.castSucc, ((C m).getVert j).2) := by
            by_cases hj0 : j = 0
            · subst hj0; simp
            · simp only [hj0, ↓reduceDIte]
              rw [hblock_last m (j - 1) (by omega), show j - 1 + 1 = j by omega]
          rw [hprev, hblock_head m j hjL]
          have hmap_eq := congrArg (Sym2.map (fun u : Fin k × Fin 4 ↦ (u.1.castSucc, u.2)))
            hj_eq.symm
          simpa [hp₁, hp₂] using hmap_eq.symm
    have hcard_G' : G'.edgeFinset.card = 8 * (k + 1) * k := by
      simpa using completeEquipartiteGraph_edgeFinset_card (k + 1)
    have hnd : (C' m).edges.Nodup := by
      have hcard_le : (C' m).edges.length ≤ (C' m).edges.dedup.length := by
        rw [(C' m).length_edges, hlen_C' m, ← hcard_G']
        refine (Finset.card_le_card hcov).trans ?_
        rw [← List.toFinset_dedup, List.toFinset_card_of_nodup (List.nodup_dedup _)]
      have hdedup := (List.dedup_sublist (C' m).edges).eq_of_length
        (Nat.le_antisymm (List.dedup_sublist _).length_le hcard_le)
      rw [← hdedup]
      exact List.nodup_dedup _
    exact (⟨hnd⟩ : (C' m).IsTrail).isEulerian_of_forall_mem fun e he ↦
      List.mem_toFinset.mp (hcov (mem_edgeFinset.mpr he))
  have hav_C' : ∀ ⦃m₁ m₂ : Fin r⦄, m₁ ≠ m₂ → G'.AreAvoidingWalks (C' m₁) (C' m₂) := by
    intro m₁ m₂ hm
    have hlen_eq : (C' m₁).length = (C' m₂).length := by
      rw [hlen_C' m₁, hlen_C' m₂]
    refine ⟨hlen_eq, fun i hi1 hilt ↦ ?_⟩
    let R : Fin (k + 1) × Fin 4 → Fin (k + 1) × Fin 4 → Prop := fun a b ↦ a.1 = b.1 ∧ a.2 ≠ b.2
    have hblocks_R : List.Forall₂ (List.Forall₂ R)
        ((List.range (L - 1)).map (mkBlock m₁)) ((List.range (L - 1)).map (mkBlock m₂)) := by
      refine List.forall₂_iff_get.mpr ⟨by simp, fun j hj1 hj2 ↦ ?_⟩
      simp only [List.length_map, List.length_range] at hj1
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
      have hav12 := (hC.2 hm).2 (j + 1) (by omega) (by rw [hL_len m₁]; omega)
      have hsame_p : ((C m₁).getVert (j + 1)).1 = ((C m₂).getVert (j + 1)).1 ∧
          ((C m₁).getVert (j + 1)).2 ≠ ((C m₂).getVert (j + 1)).2 := by
        have hnot := hav12.2
        rw [completeEquipartiteGraph_adj] at hnot
        have hp_eq := not_not.mp hnot
        refine ⟨hp_eq, fun h2 ↦ hav12.1 (Prod.ext hp_eq h2)⟩
      dsimp only [mkBlock]
      cases hfp : findPart j with
      | none =>
        refine .cons ?_ .nil
        exact ⟨congrArg Fin.castSucc hsame_p.1, hsame_p.2⟩
      | some p =>
        refine .cons ⟨congrArg Fin.castSucc hsame_p.1, hsame_p.2⟩ ?_
        dsimp only [shiftTail]
        refine List.forall₂_iff_get.mpr ⟨by simp, fun t ht1 ht2 ↦ ?_⟩
        simp only [List.length_map] at ht1
        simp only [List.get_eq_getElem, List.getElem_map]
        split_ifs
        · refine ⟨rfl, fun heq ↦ hsame_p.2 (add_left_cancel heq)⟩
        · refine ⟨rfl, fun heq ↦ hsame_p.2 (add_left_cancel heq)⟩
    have hflat_R := forall₂_flatten_of_blocks hblocks_R
    have hlast_none : findPart (L - 1) = none := by
      by_contra hne
      obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hne
      have := (hfind_eq (L - 1) p).mp hp
      have := (hidx_spec p).2.1
      omega
    have hsplit_L : List.range L = List.range (L - 1) ++ [L - 1] := by
      rw [← Nat.sub_add_cancel hL_pos, List.range_succ]
      simp
    have hvs_eq : ∀ m, vs m = ((List.range (L - 1)).map (mkBlock m)).flatten ++
        [(⟨0, by omega⟩, 0)] := fun m ↦ by
      dsimp only [vs, blocks]
      rw [hsplit_L, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton]
      congr 1
      dsimp only [mkBlock]
      rw [hlast_none, show L - 1 + 1 = L by omega, ← hL_len m, Walk.getVert_length]
      rfl
    have hlen_prefix : ((List.range (L - 1)).map (mkBlock m₁)).flatten.length =
        8 * (k + 1) * k - 1 := by
      have := congrArg List.length (hvs_eq m₁)
      rw [hlen_vs m₁, List.length_append, List.length_singleton] at this
      omega
    have hilt_sub : i - 1 < ((List.range (L - 1)).map (mkBlock m₁)).flatten.length := by
      have hlen1 : (C' m₁).length = 8 * (k + 1) * k := hlen_C' m₁
      omega
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have hi'_sub : i' < ((List.range (L - 1)).map (mkBlock m₁)).flatten.length := by
      simpa using hilt_sub
    have hget_R := (List.forall₂_iff_get.mp hflat_R).2 i' hi'_sub
      (by rwa [← (List.forall₂_iff_get.mp hflat_R).1])
    simp only [List.get_eq_getElem] at hget_R
    have hget1 : (C' m₁).getVert (i' + 1) =
        ((List.range (L - 1)).map (mkBlock m₁)).flatten[i']'hi'_sub := by
      have hi_le : i' + 1 ≤ (vs m₁).length := by
        rw [hlen_C' m₁, ← hlen_vs m₁] at hilt
        exact hilt.le
      simp only [C', Walk.getVert_copy, walkFromList_getVert _ _ _ (i' + 1) hi_le,
        List.getElem_cons_succ, hvs_eq m₁]
      exact List.getElem_append_left hi'_sub
    have hget2 : (C' m₂).getVert (i' + 1) =
        ((List.range (L - 1)).map (mkBlock m₂)).flatten[i']'(by
          rwa [← (List.forall₂_iff_get.mp hflat_R).1]) := by
      have hi_le : i' + 1 ≤ (vs m₂).length := by
        rw [hlen_C' m₁, ← hlen_vs m₂] at hilt
        exact hilt.le
      simp only [C', Walk.getVert_copy, walkFromList_getVert _ _ _ (i' + 1) hi_le,
        List.getElem_cons_succ, hvs_eq m₂]
      exact List.getElem_append_left (by rwa [← (List.forall₂_iff_get.mp hflat_R).1])
    rw [hget1, hget2]
    refine ⟨fun h ↦ hget_R.2 (congrArg Prod.snd h), fun hadj ↦ ?_⟩
    rw [completeEquipartiteGraph_adj] at hadj
    exact hadj hget_R.1
  exact ⟨C', hC'_eul, hav_C'⟩

private theorem completeEquipartite_exists_mutuallyAvoidingThree {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : Fin 3 → (completeEquipartiteGraph k 4).Walk (⟨0, by omega⟩, 0) (⟨0, by omega⟩, 0),
      (completeEquipartiteGraph k 4).MutuallyAvoidingEulerian C := by
  induction k, hk using Nat.le_induction with
  | base => exact k44_mutuallyAvoidingThree
  | succ k hk ih =>
    obtain ⟨C, hC⟩ := ih
    exact completeEquipartite_step_family hk C hC

/-- **Theorem `thm:max0mod4`, Proof 2** (`arXiv:2304.11021`, lines 336–340): inductive proof of
doubly Eulerianity of `completeEquipartiteGraph k 4` (`k ≥ 2`) starting from $K_{4,4}$ and
splicing a size-4 part `Z` at each step. -/
theorem thm_max0mod4_proof2 {k : ℕ} (hk : 2 ≤ k) :
    (completeEquipartiteGraph k 4).IsDoublyEulerian := by
  obtain ⟨C, hC⟩ := completeEquipartite_exists_mutuallyAvoidingThree hk
  exact completeEquipartite_isDoublyEulerian_of_zero hk
    ⟨C 0, C 1, hC.1 0, hC.1 1, hC.2 (by decide : (0 : Fin 3) ≠ 1)⟩

/-- **Observation** (`arXiv:2304.11021`, lines 341–343): for all `k ≥ 2`, the complete multipartite
graph $K_{4,\dots,4}$ (`completeEquipartiteGraph k 4`) has avoidance index exactly `3`
(and in particular `avoidanceIndex (completeEquipartiteGraph 2 4) = 3`). -/
theorem completeEquipartiteGraph_avoidanceIndex {k : ℕ} (hk : 2 ≤ k) :
    (completeEquipartiteGraph k 4).avoidanceIndex = 3 := by
  let G := completeEquipartiteGraph k 4
  have hne : G.edgeFinset.Nonempty := by
    rw [← Finset.card_pos, completeEquipartiteGraph_edgeFinset_card]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have heulG : G.IsEulerianGraph := completeEquipartiteGraph_isEulerianGraph_four hk
  have h3_le : 3 ≤ G.avoidanceIndex := by
    rw [avoidanceIndex_eq_vertexAvoidanceIndex_of_iso (u := (⟨0, by omega⟩, 0)) ?_]
    · obtain ⟨C, hC⟩ := completeEquipartite_exists_mutuallyAvoidingThree hk
      exact hC.card_le_vertexAvoidanceIndex hne
    · intro u v
      let φ := completeEquipartite_iso_circulant (k := k) (by omega)
      let τ : circulantGraph (completeEquipartiteCirculantSet k) ≃g
          circulantGraph (completeEquipartiteCirculantSet k) :=
        ⟨Equiv.addRight (φ v - φ u), fun {a b} ↦ by simp [circulantGraph_adj]⟩
      refine ⟨(φ.trans τ).trans φ.symm, ?_⟩
      simp [τ, add_sub_cancel]
  have hle_3 : G.avoidanceIndex ≤ 3 := by
    refine (G.avoidanceIndex_le_vertexAvoidanceIndex (⟨0, by omega⟩, 0)).trans ?_
    by_contra hlt
    have h4 : 4 ≤ G.vertexAvoidanceIndex (⟨0, by omega⟩, 0) := by omega
    obtain ⟨C, hC⟩ := exists_mutuallyAvoidingEulerian_of_le heulG hne h4
    let L := 8 * k * (k - 1)
    have hL_len : ∀ m : Fin 4, (C m).length = L := fun m ↦ by
      rw [(hC.1 m).length_eq_card_edgeFinset, completeEquipartiteGraph_edgeFinset_card]
    let p₀ : Fin k := ⟨0, by omega⟩
    let S : Fin 4 → Finset ℕ := fun m ↦
      (Finset.Ico 1 L).filter fun i ↦ (C m).getVert i = (p₀, 1)
    let T : Finset ℕ := (Finset.Ico 1 L).filter fun i ↦ ((C 0).getVert i).1 = p₀
    have hS_card : ∀ m : Fin 4, (S m).card = 2 * (k - 1) := fun m ↦ by
      have h2 := two_mul_card_interior_getVert_eq_degree_of_ne (hC.1 m)
        (show (p₀, (1 : Fin 4)) ≠ (p₀, 0) by simp)
      rw [hL_len m, completeEquipartiteGraph_isRegularOfDegree_four] at h2
      dsimp only [S]
      omega
    have hS_sub : ∀ m : Fin 4, S m ⊆ T := fun m i hi ↦ by
      obtain ⟨hi_ico, hi_eq⟩ := Finset.mem_filter.mp hi
      refine Finset.mem_filter.mpr ⟨hi_ico, ?_⟩
      rcases eq_or_ne m 0 with rfl | hm0
      · rw [hi_eq]
      · obtain ⟨hi1, hilt⟩ := Finset.mem_Ico.mp hi_ico
        have hav := (hC.2 hm0).2 i hi1 (by rw [hL_len m]; exact hilt)
        have hnot := hav.2
        rw [hi_eq, completeEquipartiteGraph_adj] at hnot
        exact (not_not.mp hnot).symm
    have hS_disj : ∀ m₁ m₂ : Fin 4, m₁ ≠ m₂ → Disjoint (S m₁) (S m₂) := fun m₁ m₂ hm ↦
      Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
        obtain ⟨hi_ico, heq1⟩ := Finset.mem_filter.mp hi1
        obtain ⟨_, heq2⟩ := Finset.mem_filter.mp hi2
        obtain ⟨hi1, hilt⟩ := Finset.mem_Ico.mp hi_ico
        exact (hC.2 hm).2 i hi1 (by rw [hL_len m₁]; exact hilt) |>.1 (heq1.trans heq2.symm)
    have hsum_le : ∑ m : Fin 4, (S m).card ≤ T.card := by
      rw [← Finset.card_biUnion (fun m₁ _ m₂ _ hm ↦ hS_disj m₁ m₂ hm)]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr fun m _ ↦ hS_sub m)
    have hT_split : T =
        ((Finset.Ico 1 L).filter fun i ↦ (C 0).getVert i = (p₀, 0)) ∪
        ((Finset.Ico 1 L).filter fun i ↦ (C 0).getVert i = (p₀, 1)) ∪
        ((Finset.Ico 1 L).filter fun i ↦ (C 0).getVert i = (p₀, 2)) ∪
        ((Finset.Ico 1 L).filter fun i ↦ (C 0).getVert i = (p₀, 3)) := by
      ext i
      simp only [T, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hi, hp⟩
        rcases eq_or_ne ((C 0).getVert i).2 0 with hx | hx
        · exact .inl (.inl (.inl ⟨hi, Prod.ext hp hx⟩))
        rcases eq_or_ne ((C 0).getVert i).2 1 with hx1 | hx1
        · exact .inl (.inl (.inr ⟨hi, Prod.ext hp hx1⟩))
        rcases eq_or_ne ((C 0).getVert i).2 2 with hx2 | hx2
        · exact .inl (.inr ⟨hi, Prod.ext hp hx2⟩)
        · have hx3 : ((C 0).getVert i).2 = 3 := by omega
          exact .inr ⟨hi, Prod.ext hp hx3⟩
      · rintro (((⟨hi, h⟩ | ⟨hi, h⟩) | ⟨hi, h⟩) | ⟨hi, h⟩) <;>
          exact ⟨hi, congrArg Prod.fst h⟩
    have hT_card_le : T.card ≤ 8 * (k - 1) - 1 := by
      have hL_pos : 0 < L :=
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      have h0 := two_mul_card_interior_getVert_add_two_eq_degree (hC.1 0) (by
        rw [hL_len 0]; exact hL_pos)
      have h1 := two_mul_card_interior_getVert_eq_degree_of_ne (hC.1 0)
        (show (p₀, (1 : Fin 4)) ≠ (p₀, 0) by simp)
      have h2 := two_mul_card_interior_getVert_eq_degree_of_ne (hC.1 0)
        (show (p₀, (2 : Fin 4)) ≠ (p₀, 0) by simp)
      have h3 := two_mul_card_interior_getVert_eq_degree_of_ne (hC.1 0)
        (show (p₀, (3 : Fin 4)) ≠ (p₀, 0) by simp)
      rw [hL_len 0, completeEquipartiteGraph_isRegularOfDegree_four] at h0 h1 h2 h3
      change 2 * ((Finset.Ico 1 L).filter fun i ↦ (C 0).getVert i = (p₀, 0)).card + 2 =
        4 * (k - 1) at h0
      rw [hT_split]
      have hcu1 := Finset.card_union_le
        ((Finset.Ico 1 L).filter fun i ↦ (C 0).getVert i = (p₀, 0))
        ((Finset.Ico 1 L).filter fun i ↦ (C 0).getVert i = (p₀, 1))
      have hcu2 := Finset.card_union_le
        (((Finset.Ico 1 L).filter fun i ↦ (C 0).getVert i = (p₀, 0)) ∪
         ((Finset.Ico 1 L).filter fun i ↦ (C 0).getVert i = (p₀, 1)))
        ((Finset.Ico 1 L).filter fun i ↦ (C 0).getVert i = (p₀, 2))
      have hcu3 := Finset.card_union_le
        (((Finset.Ico 1 L).filter fun i ↦ (C 0).getVert i = (p₀, 0)) ∪
         ((Finset.Ico 1 L).filter fun i ↦ (C 0).getVert i = (p₀, 1)) ∪
         ((Finset.Ico 1 L).filter fun i ↦ (C 0).getVert i = (p₀, 2)))
        ((Finset.Ico 1 L).filter fun i ↦ (C 0).getVert i = (p₀, 3))
      omega
    have hsum_eq : ∑ m : Fin 4, (S m).card = 8 * (k - 1) := by
      simp_rw [hS_card]
      simp
      ring
    omega
  exact le_antisymm hle_3 h3_le

/-- **Theorem `thm:max0mod4`** (`arXiv:2304.11021`, Section 2): for every `n ≡ 0 [MOD 4]` with
`8 ≤ n`, there exists an `(n - 4)`-regular doubly Eulerian circulant graph of order `n`, and it
is edge-maximal among all doubly Eulerian graphs of order `n`. -/
theorem thm_max0mod4 (n : ℕ) (hn8 : 8 ≤ n) (hn4 : n % 4 = 0) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = n ∧ G.IsRegularOfDegree (n - 4) ∧ G.IsDoublyEulerian ∧
        (∃ s : Set (ZMod n), Nonempty (G ≃g circulantGraph s)) ∧
        ∀ {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
          Fintype.card W = n → H.IsDoublyEulerian → H.edgeFinset.card ≤ G.edgeFinset.card := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k := ⟨n / 4, by omega⟩
  have hk2 : 2 ≤ k := by omega
  have : NeZero (4 * k) := ⟨by omega⟩
  let Gc := circulantGraph (completeEquipartiteCirculantSet k)
  let _instGc : DecidableRel Gc.Adj := Classical.decRel Gc.Adj
  let φ := completeEquipartite_iso_circulant (k := k) (by omega)
  have hG_doub : (completeEquipartiteGraph k 4).IsDoublyEulerian := thm_max0mod4_proof1 hk2
  have hGc_doub : Gc.IsDoublyEulerian := φ.isDoublyEulerian_iff.mp hG_doub
  have hGc_reg : Gc.IsRegularOfDegree (4 * k - 4) := by
    intro v
    obtain ⟨u, rfl⟩ := φ.surjective v
    have hdeg_eq : Gc.degree (φ u) = (completeEquipartiteGraph k 4).degree u := by
      rw [← (completeEquipartiteGraph k 4).ncard_neighborSet, ← Gc.ncard_neighborSet,
        ← φ.image_neighborSet]
      exact Set.ncard_image_of_injective _ φ.injective
    rw [hdeg_eq, completeEquipartiteGraph_isRegularOfDegree_four]
    omega
  have hGc_card : Gc.edgeFinset.card = 8 * k * (k - 1) := by
    have hcard_eq : Gc.edgeFinset.card = (completeEquipartiteGraph k 4).edgeFinset.card := by
      refine Finset.card_bij (fun e _ ↦ Sym2.map φ.symm.toHom e) (fun e he ↦ ?_)
        (fun _ _ _ _ h ↦ Sym2.map.injective φ.symm.injective h) (fun e he ↦ ?_)
      · induction e using Sym2.ind with | _ x y =>
          simp only [mem_edgeFinset, mem_edgeSet] at he ⊢
          exact φ.symm.map_rel_iff.mpr he
      · refine ⟨Sym2.map φ.toHom e, ?_, ?_⟩
        · induction e using Sym2.ind with | _ x y =>
            simp only [mem_edgeFinset, mem_edgeSet] at he ⊢
            exact φ.map_rel_iff.mpr he
        · induction e using Sym2.ind with | _ x y => simp
    rw [hcard_eq, completeEquipartiteGraph_edgeFinset_card]
  refine ⟨ZMod (4 * k), inferInstance, inferInstance, Gc, inferInstance,
    ZMod.card _, hGc_reg, hGc_doub, ⟨completeEquipartiteCirculantSet k, ⟨Iso.refl⟩⟩, ?_⟩
  intro W _ _ H _ hcardW hH
  have hev : Even (Fintype.card W) := ⟨2 * k, by omega⟩
  have h4 : 4 ≤ Fintype.card W := by omega
  have hbound := two_mul_card_edgeFinset_le_of_isDoublyEulerian_of_even hH hev h4
  rw [hcardW] at hbound
  rw [hGc_card]
  have hsub : 4 * k - 4 = 4 * (k - 1) := by omega
  rw [hsub] at hbound
  nlinarith

end ThmMax0Mod4Proof2AndObs

end Papers.arxiv_2304_11021
