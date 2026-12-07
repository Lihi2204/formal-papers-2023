module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Greg Bodwin, Lily Wang, "Improved Shortest Path Restoration Lemmas for Multiple Edge
   Failures: Trade-offs Between Fault-tolerance and Subpaths", arXiv:2309.07964 (v2),
   https://arxiv.org/abs/2309.07964v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.WeightedGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Computable Bipartite Matching and Hall Certificates (`arXiv:2309.07964v2`, Section 6)

Computable algorithmic building blocks for the Hall-matching and fault-reduction subroutines in
Section 6 of the paper:
1. Canonical sorting of finite sets of undirected edges `Sym2 V` under `[LinearOrder V]`.
2. Computable augmenting-path bipartite matching `bipartiteMatchOrHall` returning either an
   `S`-saturating matching or a Hall-violating subset `A ⊆ S` with `|N(A)| < |A|`, together with
   explicit step-count accounting and a polynomial worst-case upper bound.

## Main declarations

- `Papers.arxiv_2309_07964.sym2Sort`: computable sorted list enumeration of a `Finset (Sym2 V)`.
- `Papers.arxiv_2309_07964.bipartiteMatchOrHall`: computable bipartite matching / Hall-witness
  solver returning an explicit saturating injection or a Hall-violating subset `A`.
- `Papers.arxiv_2309_07964.bipartiteMatchSteps` and
  `Papers.arxiv_2309_07964.bipartiteMatchSteps_le`: explicit step count and polynomial bound.

## Source correspondence

Corresponds to the primal-dual bipartite matching / Hall certificate subroutine cited in
`main.tex` (`arXiv:2309.07964v2`, Section 6, lines 746–761 and 827–839).

## Formalization Notes

None in this module.
-/

universe u

namespace Papers.arxiv_2309_07964

@[expose] public section

open SimpleGraph

section Sym2Sorting

/-- Canonical ordered-pair key for an undirected edge `Sym2 V` under `[LinearOrder V]`. -/
def sym2Key {V : Type*} [LinearOrder V] (e : Sym2 V) : V ×ₗ V :=
  toLex (Sym2.lift ⟨fun a b ↦ (min a b, max a b),
    fun a b ↦ Prod.ext (min_comm a b) (max_comm a b)⟩ e)

/-- Inverse of `sym2Key`, reconstructing an undirected edge from its canonical pair. -/
def sym2Unkey {V : Type*} (k : V ×ₗ V) : Sym2 V :=
  s((ofLex k).1, (ofLex k).2)

@[simp]
lemma sym2Unkey_sym2Key {V : Type*} [LinearOrder V] (e : Sym2 V) :
    sym2Unkey (sym2Key e) = e := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [sym2Key, sym2Unkey, ofLex_toLex, Sym2.lift_mk]
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy, max_eq_right hxy]
    · rw [min_eq_right hyx, max_eq_left hyx, Sym2.eq_swap]

lemma sym2Key_injective {V : Type*} [LinearOrder V] : Function.Injective (@sym2Key V _) :=
  fun _ _ h ↦ by simpa using congrArg sym2Unkey h

/-- Computable sorted list enumeration of a `Finset (Sym2 V)` given `[LinearOrder V]`. -/
def sym2Sort {V : Type*} [LinearOrder V] (S : Finset (Sym2 V)) : List (Sym2 V) :=
  ((S.image sym2Key).sort (· ≤ ·)).map sym2Unkey

lemma mem_sym2Sort {V : Type*} [LinearOrder V] {S : Finset (Sym2 V)} {e : Sym2 V} :
    e ∈ sym2Sort S ↔ e ∈ S := by
  simp only [sym2Sort, List.mem_map, Finset.mem_sort, Finset.mem_image]
  constructor
  · rintro ⟨k, ⟨e', he', rfl⟩, rfl⟩
    simpa using he'
  · intro he
    exact ⟨sym2Key e, ⟨e, he, rfl⟩, sym2Unkey_sym2Key e⟩

lemma nodup_sym2Sort {V : Type*} [LinearOrder V] (S : Finset (Sym2 V)) :
    (sym2Sort S).Nodup := by
  refine List.Nodup.map_on ?_ ((S.image sym2Key).sort_nodup (· ≤ ·))
  intro k₁ hk₁ k₂ hk₂ heq
  rw [Finset.mem_sort, Finset.mem_image] at hk₁ hk₂
  obtain ⟨e₁, _, rfl⟩ := hk₁
  obtain ⟨e₂, _, rfl⟩ := hk₂
  rw [sym2Unkey_sym2Key, sym2Unkey_sym2Key] at heq
  subst heq
  rfl

lemma length_sym2Sort {V : Type*} [LinearOrder V] (S : Finset (Sym2 V)) :
    (sym2Sort S).length = S.card := by
  rw [sym2Sort, List.length_map, Finset.length_sort,
    Finset.card_image_of_injective S sym2Key_injective]

lemma toFinset_sym2Sort {V : Type*} [LinearOrder V] (S : Finset (Sym2 V)) :
    (sym2Sort S).toFinset = S := by
  ext e
  rw [List.mem_toFinset, mem_sym2Sort]

end Sym2Sorting

section BipartiteMatchingAlg

/-- A list `M : List (α × β)` is a valid bipartite matching between `S` and `T` with adjacency
`adj` if all edges belong to `S × T`, satisfy `adj`, and have distinct left and right endpoints. -/
def IsBipartiteMatching {α β : Type*} (S : List α) (T : List β) (adj : α → β → Bool)
    (M : List (α × β)) : Prop :=
  (∀ p ∈ M, p.1 ∈ S ∧ p.2 ∈ T ∧ adj p.1 p.2 = true) ∧
    (M.map Prod.fst).Nodup ∧ (M.map Prod.snd).Nodup

lemma isBipartiteMatching_nil {α β : Type*} (S : List α) (T : List β) (adj : α → β → Bool) :
    IsBipartiteMatching S T adj [] :=
  ⟨fun _ h ↦ by simp at h, List.nodup_nil, List.nodup_nil⟩

section AugmentingPath

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Augment matching `M` backwards along an alternating trail `(prevA, viaB)` from `curA`. -/
def flipRev (M : List (α × β)) : α → β → List (α × β) → List (α × β)
  | curA, newB, [] => (curA, newB) :: M
  | curA, newB, (prevA, viaB) :: rest =>
    flipRev ((curA, newB) :: M.erase (curA, viaB)) prevA viaB rest

private def RevTrail (S : List α) (T : List β) (adj : α → β → Bool) (M : List (α × β))
    (a₀ : α) : α → List (α × β) → Prop
  | curA, [] => curA = a₀ ∧ curA ∈ S ∧ curA ∉ M.map Prod.fst
  | curA, (prevA, viaB) :: rest =>
    curA ∈ S ∧ prevA ∈ S ∧ viaB ∈ T ∧ (curA, viaB) ∈ M ∧ adj prevA viaB = true ∧
      prevA ≠ curA ∧ (∀ q ∈ rest, q.1 ≠ curA) ∧ RevTrail S T adj M a₀ prevA rest

private lemma mem_erase_of_ne {γ : Type*} [DecidableEq γ] {l : List γ} {x y : γ}
    (hx : x ∈ l) (hne : x ≠ y) : x ∈ l.erase y := by
  induction l with
  | nil => simp at hx
  | cons z zs ih =>
    rw [List.erase_cons]
    split_ifs with hzy
    · rw [beq_iff_eq] at hzy
      subst hzy
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact absurd rfl hne
      · exact hmem
    · rcases List.mem_cons.mp hx with rfl | hmem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hmem)

private lemma fst_not_mem_map_erase {M : List (α × β)} (hnd : (M.map Prod.fst).Nodup)
    {a : α} {b : β} (hmem : (a, b) ∈ M) : a ∉ (M.erase (a, b)).map Prod.fst := by
  induction M with
  | nil => simp at hmem
  | cons p ps ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.erase_cons]
    split_ifs with hp
    · rw [beq_iff_eq] at hp
      subst hp
      exact hnd.1
    · rcases List.mem_cons.mp hmem with rfl | hps
      · simp at hp
      · intro hcontr
        rw [List.map_cons, List.mem_cons] at hcontr
        rcases hcontr with hpa | hps'
        · exact hnd.1 (hpa ▸ List.mem_map.mpr ⟨(a, b), hps, rfl⟩)
        · exact ih hnd.2 hps hps'

private lemma snd_not_mem_map_erase {M : List (α × β)} (hnd : (M.map Prod.snd).Nodup)
    {a : α} {b : β} (hmem : (a, b) ∈ M) : b ∉ (M.erase (a, b)).map Prod.snd := by
  induction M with
  | nil => simp at hmem
  | cons p ps ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.erase_cons]
    split_ifs with hp
    · rw [beq_iff_eq] at hp
      subst hp
      exact hnd.1
    · rcases List.mem_cons.mp hmem with rfl | hps
      · simp at hp
      · intro hcontr
        rw [List.map_cons, List.mem_cons] at hcontr
        rcases hcontr with hpb | hps'
        · exact hnd.1 (hpb ▸ List.mem_map.mpr ⟨(a, b), hps, rfl⟩)
        · exact ih hnd.2 hps hps'

private lemma isBipartiteMatching_erase {S : List α} {T : List β} {adj : α → β → Bool}
    {M : List (α × β)} (hM : IsBipartiteMatching S T adj M) (p : α × β) :
    IsBipartiteMatching S T adj (M.erase p) :=
  ⟨fun q hq ↦ hM.1 q (List.mem_of_mem_erase hq),
    hM.2.1.sublist (List.Sublist.map Prod.fst List.erase_sublist),
    hM.2.2.sublist (List.Sublist.map Prod.snd List.erase_sublist)⟩

private lemma revTrail_replace {S : List α} {T : List β} {adj : α → β → Bool}
    {M : List (α × β)} {a₀ x z : α} {newB viaB : β} {rest : List (α × β)}
    (hx : x ≠ z) (hrest : ∀ q ∈ rest, q.1 ≠ z)
    (htr : RevTrail S T adj M a₀ x rest) :
    RevTrail S T adj ((z, newB) :: M.erase (z, viaB)) a₀ x rest := by
  induction rest generalizing x with
  | nil =>
    obtain ⟨rfl, hxS, hxM⟩ := htr
    refine ⟨rfl, hxS, ?_⟩
    intro hmem
    rw [List.map_cons, List.mem_cons] at hmem
    rcases hmem with hxz | hmem'
    · exact hx hxz
    · rw [List.mem_map] at hmem'
      obtain ⟨q, hq, rfl⟩ := hmem'
      exact hxM (List.mem_map.mpr ⟨q, List.mem_of_mem_erase hq, rfl⟩)
  | cons step tl ih =>
    obtain ⟨pA, vB⟩ := step
    obtain ⟨hxS, hpS, hvT, hxv, hadj, hpx, htl, htr'⟩ := htr
    have hpz : pA ≠ z := hrest (pA, vB) List.mem_cons_self
    have htlz : ∀ q ∈ tl, q.1 ≠ z := fun q hq ↦ hrest q (List.mem_cons_of_mem _ hq)
    have hne_pair : (x, vB) ≠ (z, viaB) := fun h ↦ hx (congrArg Prod.fst h)
    refine ⟨hxS, hpS, hvT, List.mem_cons_of_mem _ (mem_erase_of_ne hxv hne_pair), hadj, hpx, htl,
      ih hpz htlz htr'⟩

private lemma flipRev_spec {S : List α} {T : List β} {adj : α → β → Bool}
    (M : List (α × β)) (a₀ curA : α) (newB : β) (rp : List (α × β))
    (hM : IsBipartiteMatching S T adj M)
    (hcS : curA ∈ S) (hbT : newB ∈ T) (hadj : adj curA newB = true)
    (hbM : newB ∉ M.map Prod.snd) (htr : RevTrail S T adj M a₀ curA rp) :
    IsBipartiteMatching S T adj (flipRev M curA newB rp) ∧
      (flipRev M curA newB rp).length = M.length + 1 ∧
      (∀ x, x ∈ (flipRev M curA newB rp).map Prod.fst ↔ x = a₀ ∨ x ∈ M.map Prod.fst) := by
  induction rp generalizing M curA newB with
  | nil =>
    obtain ⟨rfl, _, hcM⟩ := htr
    refine ⟨⟨?_, List.nodup_cons.mpr ⟨hcM, hM.2.1⟩, List.nodup_cons.mpr ⟨hbM, hM.2.2⟩⟩,
      by simp [flipRev], fun x ↦ by simp [flipRev]⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hqM
    · exact ⟨hcS, hbT, hadj⟩
    · exact hM.1 q hqM
  | cons step rest ih =>
    obtain ⟨prevA, viaB⟩ := step
    obtain ⟨_, hpS, hvT, hcvM, hadj', hpc, hrest, htr'⟩ := htr
    let M1 := M.erase (curA, viaB)
    let M2 := (curA, newB) :: M1
    have hM1 : IsBipartiteMatching S T adj M1 := isBipartiteMatching_erase hM _
    have hc_not1 : curA ∉ M1.map Prod.fst := fst_not_mem_map_erase hM.2.1 hcvM
    have hb_not1 : newB ∉ M1.map Prod.snd := by
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨q, hq, rfl⟩ := hmem
      exact hbM (List.mem_map.mpr ⟨q, List.mem_of_mem_erase hq, rfl⟩)
    have hM2 : IsBipartiteMatching S T adj M2 := by
      refine ⟨fun q hq ↦ ?_, List.nodup_cons.mpr ⟨hc_not1, hM1.2.1⟩,
        List.nodup_cons.mpr ⟨hb_not1, hM1.2.2⟩⟩
      rcases List.mem_cons.mp hq with rfl | hq1
      · exact ⟨hcS, hbT, hadj⟩
      · exact hM1.1 q hq1
    have hv_not2 : viaB ∉ M2.map Prod.snd := by
      intro hmem
      rw [List.map_cons, List.mem_cons] at hmem
      rcases hmem with hvb | hv1
      · exact hbM (List.mem_map.mpr ⟨(curA, viaB), hcvM, hvb⟩)
      · exact snd_not_mem_map_erase hM.2.2 hcvM hv1
    have htr2 : RevTrail S T adj M2 a₀ prevA rest :=
      revTrail_replace hpc hrest htr'
    have ⟨hMf, hlen, hfst⟩ := ih M2 prevA viaB hM2 hpS hvT hadj' hv_not2 htr2
    refine ⟨hMf, ?_, fun x ↦ ?_⟩
    · rw [flipRev, hlen]
      have hpos : 0 < M.length := List.length_pos_of_mem hcvM
      simp only [M2, M1, List.length_cons, List.length_erase_of_mem hcvM]
      omega
    · rw [flipRev, hfst]
      constructor
      · rintro (hxa₀ | hmem)
        · exact Or.inl hxa₀
        · rw [List.map_cons, List.mem_cons] at hmem
          rcases hmem with hxc | hmem1
          · exact Or.inr (List.mem_map.mpr ⟨(curA, viaB), hcvM, hxc.symm⟩)
          · rw [List.mem_map] at hmem1
            obtain ⟨q, hq, rfl⟩ := hmem1
            exact Or.inr (List.mem_map.mpr ⟨q, List.mem_of_mem_erase hq, rfl⟩)
      · rintro (rfl | hmem)
        · exact Or.inl rfl
        · by_cases hxc : x = curA
          · exact Or.inr (hxc ▸ List.mem_cons_self)
          · rw [List.mem_map] at hmem
            obtain ⟨⟨x', y'⟩, hxyM, rfl⟩ := hmem
            dsimp only at hxc
            have hne : (x', y') ≠ (curA, viaB) := fun h ↦ hxc (congrArg Prod.fst h)
            exact Or.inr (List.mem_cons_of_mem _
              (List.mem_map.mpr ⟨(x', y'), mem_erase_of_ne hxyM hne, rfl⟩))

omit [DecidableEq α] [DecidableEq β] in
lemma eq_of_snd_eq {M : List (α × β)} (hsnd : (M.map Prod.snd).Nodup)
    {x₁ x₂ : α × β} (hx₁ : x₁ ∈ M) (hx₂ : x₂ ∈ M) (hs : x₁.2 = x₂.2) : x₁ = x₂ := by
  induction M with
  | nil => simp at hx₁
  | cons r rs ih =>
    rw [List.map_cons, List.nodup_cons] at hsnd
    rcases List.mem_cons.mp hx₁ with rfl | h1 <;>
      rcases List.mem_cons.mp hx₂ with rfl | h2
    · rfl
    · exact absurd (hs ▸ List.mem_map.mpr ⟨x₂, h2, rfl⟩) hsnd.1
    · exact absurd (hs.symm ▸ List.mem_map.mpr ⟨x₁, h1, rfl⟩) hsnd.1
    · exact ih hsnd.2 h1 h2

/-- Find an unmatched right vertex in `T` adjacent to `a`. -/
def findFreeInRow (T : List β) (adj : α → β → Bool) (M : List (α × β))
    (a : α) : Option β :=
  T.find? fun b ↦ adj a b && !(M.any fun p ↦ p.2 == b)

/-- Scan the BFS visited list for an unmatched right neighbor in `T`. -/
def findFreeNbr (T : List β) (adj : α → β → Bool) (M : List (α × β)) :
    List (α × List (α × β)) → Option (α × β × List (α × β))
  | [] => none
  | (a, rp) :: rest =>
    match findFreeInRow T adj M a with
    | some b => some (a, b, rp)
    | none => findFreeNbr T adj M rest

/-- Extend a BFS visited list across all matched edges incident to `(a, rp)`. -/
def expandRow (adj : α → β → Bool) (M : List (α × β))
    (a : α) (rp : List (α × β)) : List β → List (α × List (α × β)) → List (α × List (α × β))
  | [], acc => acc
  | b :: bs, acc =>
    let acc' :=
      if adj a b then
        match M.find? fun p ↦ p.2 == b with
        | some (a', _) =>
          if acc.any (fun q ↦ q.1 == a') then acc else (a', (a, b) :: rp) :: acc
        | none => acc
      else acc
    expandRow adj M a rp bs acc'

/-- Perform one full BFS expansion layer over `todo`. -/
def expandAll (T : List β) (adj : α → β → Bool) (M : List (α × β)) :
    List (α × List (α × β)) → List (α × List (α × β)) → List (α × List (α × β))
  | [], acc => acc
  | (a, rp) :: rest, acc =>
    expandAll T adj M rest (expandRow adj M a rp T acc)

/-- Bounded-fuel alternating BFS searching for an augmenting path or Hall witness. -/
def bfsAugAux (T : List β) (adj : α → β → Bool) (M : List (α × β)) :
    ℕ → List (α × List (α × β)) → Sum (List (α × β)) (List α)
  | 0, vis => Sum.inr (vis.map Prod.fst)
  | fuel + 1, vis =>
    match findFreeNbr T adj M vis with
    | some (a, b, rp) => Sum.inl (flipRev M a b rp)
    | none =>
      let vis' := expandAll T adj M vis vis
      if vis'.length ≤ vis.length then Sum.inr (vis.map Prod.fst)
      else bfsAugAux T adj M fuel vis'

private def VisInv (S : List α) (T : List β) (adj : α → β → Bool) (M : List (α × β))
    (a₀ : α) (vis : List (α × List (α × β))) : Prop :=
  (vis.map Prod.fst).Nodup ∧
  (a₀, []) ∈ vis ∧
  (∀ q ∈ vis, q.1 ∈ S ∧ RevTrail S T adj M a₀ q.1 q.2 ∧
    ∀ e ∈ q.2, e.1 ∈ vis.map Prod.fst)

omit [DecidableEq α] [DecidableEq β] in
private lemma visInv_singleton {S : List α} {T : List β} {adj : α → β → Bool}
    {M : List (α × β)} {a₀ : α} (haS : a₀ ∈ S) (haM : a₀ ∉ M.map Prod.fst) :
    VisInv S T adj M a₀ [(a₀, [])] := by
  refine ⟨List.nodup_singleton a₀, List.mem_cons_self, fun q hq ↦ ?_⟩
  rw [List.mem_singleton] at hq
  subst hq
  exact ⟨haS, ⟨rfl, haS, haM⟩, fun _ he ↦ by simp at he⟩

omit [DecidableEq α] in
private lemma findFreeInRow_some {T : List β} {adj : α → β → Bool} {M : List (α × β)}
    {a : α} {b : β} (h : findFreeInRow T adj M a = some b) :
    b ∈ T ∧ adj a b = true ∧ b ∉ M.map Prod.snd := by
  dsimp only [findFreeInRow] at h
  have hbT : b ∈ T := List.mem_of_find?_eq_some h
  have hpred : (adj a b && !(M.any fun p ↦ p.2 == b)) = true := by
    simpa using List.find?_some h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hpred
  refine ⟨hbT, hpred.1, fun hm ↦ ?_⟩
  rw [List.mem_map] at hm
  obtain ⟨p, hp, rfl⟩ := hm
  exact hpred.2 p hp rfl

omit [DecidableEq α] in
private lemma findFreeInRow_none {T : List β} {adj : α → β → Bool} {M : List (α × β)}
    {v : α} {b : β} (h : findFreeInRow T adj M v = none)
    (hbT : b ∈ T) (hadj : adj v b = true) : b ∈ M.map Prod.snd := by
  dsimp only [findFreeInRow] at h
  have hnot := List.find?_eq_none.mp h b hbT
  simp only [hadj, Bool.true_and, Bool.not_eq_true'] at hnot
  have hany : (M.any fun p ↦ p.2 == b) = true := by
    by_contra hfalse
    exact hnot (Bool.eq_false_iff.mpr hfalse)
  rw [List.any_eq_true] at hany
  obtain ⟨p, hpM, hpb⟩ := hany
  exact List.mem_map.mpr ⟨p, hpM, beq_iff_eq.mp hpb⟩

omit [DecidableEq α] in
private lemma findFreeNbr_some {T : List β} {adj : α → β → Bool} {M : List (α × β)}
    {vis : List (α × List (α × β))} {a : α} {b : β} {rp : List (α × β)}
    (h : findFreeNbr T adj M vis = some (a, b, rp)) :
    (a, rp) ∈ vis ∧ b ∈ T ∧ adj a b = true ∧ b ∉ M.map Prod.snd := by
  induction vis with
  | nil => simp [findFreeNbr] at h
  | cons q qs ih =>
    rcases q with ⟨a', rp'⟩
    dsimp only [findFreeNbr] at h
    cases hrow : findFreeInRow T adj M a' with
    | some b' =>
      rw [hrow] at h
      obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj h
      exact ⟨List.mem_cons_self, findFreeInRow_some hrow⟩
    | none =>
      rw [hrow] at h
      obtain ⟨h1, h2⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩

omit [DecidableEq α] in
private lemma findFreeNbr_none {T : List β} {adj : α → β → Bool} {M : List (α × β)}
    {vis : List (α × List (α × β))} (h : findFreeNbr T adj M vis = none)
    {a : α} {rp : List (α × β)} (ha : (a, rp) ∈ vis)
    {b : β} (hbT : b ∈ T) (hadj : adj a b = true) : b ∈ M.map Prod.snd := by
  induction vis with
  | nil => simp at ha
  | cons q qs ih =>
    rcases q with ⟨a', rp'⟩
    dsimp only [findFreeNbr] at h
    cases hrow : findFreeInRow T adj M a' with
    | some b' => rw [hrow] at h; simp at h
    | none =>
      rw [hrow] at h
      rcases List.mem_cons.mp ha with heq | hmem
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact findFreeInRow_none hrow hbT hadj
      · exact ih h hmem

omit [DecidableEq α] [DecidableEq β] in
private lemma revTrail_mono_vis {S : List α} {T : List β} {adj : α → β → Bool}
    {M : List (α × β)} {a₀ : α} {vis₁ vis₂ : List (α × List (α × β))}
    (hsub : ∀ x ∈ vis₁, x ∈ vis₂)
    (h : ∀ q ∈ vis₁, q.1 ∈ S ∧ RevTrail S T adj M a₀ q.1 q.2 ∧
      ∀ e ∈ q.2, e.1 ∈ vis₁.map Prod.fst) :
    ∀ q ∈ vis₁, q.1 ∈ S ∧ RevTrail S T adj M a₀ q.1 q.2 ∧
      ∀ e ∈ q.2, e.1 ∈ vis₂.map Prod.fst := by
  intro q hq
  obtain ⟨h1, h2, h3⟩ := h q hq
  refine ⟨h1, h2, fun e he ↦ ?_⟩
  rw [List.mem_map]
  obtain ⟨p, hp, hpe⟩ := List.mem_map.mp (h3 e he)
  exact ⟨p, hsub p hp, hpe⟩

private lemma expandRow_inv {S : List α} {T : List β} {adj : α → β → Bool}
    {M : List (α × β)} (hM : IsBipartiteMatching S T adj M) {a₀ a : α}
    (haS : a ∈ S) (rp : List (α × β)) (htr : RevTrail S T adj M a₀ a rp)
    (bs : List β) (hbs : ∀ b ∈ bs, b ∈ T)
    (acc : List (α × List (α × β)))
    (hacc_nd : (acc.map Prod.fst).Nodup)
    (hacc_mem : a ∈ acc.map Prod.fst)
    (hacc_rp : ∀ e ∈ rp, e.1 ∈ acc.map Prod.fst)
    (hacc_inv : ∀ q ∈ acc, q.1 ∈ S ∧ RevTrail S T adj M a₀ q.1 q.2 ∧
      ∀ e ∈ q.2, e.1 ∈ acc.map Prod.fst) :
    (∀ x ∈ acc, x ∈ expandRow adj M a rp bs acc) ∧
    ((expandRow adj M a rp bs acc).map Prod.fst).Nodup ∧
    (∀ q ∈ expandRow adj M a rp bs acc, q.1 ∈ S ∧ RevTrail S T adj M a₀ q.1 q.2 ∧
      ∀ e ∈ q.2, e.1 ∈ (expandRow adj M a rp bs acc).map Prod.fst) ∧
    (∀ b ∈ bs, adj a b = true → ∀ a', (a', b) ∈ M →
      a' ∈ (expandRow adj M a rp bs acc).map Prod.fst) := by
  induction bs generalizing acc with
  | nil =>
    exact ⟨fun _ hx ↦ hx, hacc_nd, hacc_inv, fun _ hb ↦ by simp at hb⟩
  | cons b bs ih =>
    have hbT : b ∈ T := hbs b List.mem_cons_self
    have hbs' : ∀ b' ∈ bs, b' ∈ T := fun b' hb' ↦ hbs b' (List.mem_cons_of_mem _ hb')
    dsimp only [expandRow]
    by_cases hadj : adj a b = true
    · simp only [hadj, ↓reduceIte]
      cases hfind : M.find? (fun p ↦ p.2 == b) with
      | none =>
        have ih_res := ih hbs' acc hacc_nd hacc_mem hacc_rp hacc_inv
        refine ⟨ih_res.1, ih_res.2.1, ih_res.2.2.1, fun b' hb' hadj' a' ha'M ↦ ?_⟩
        rcases List.mem_cons.mp hb' with rfl | hb_bs
        · exact absurd (List.find?_eq_none.mp hfind (a', b') ha'M) (by simp)
        · exact ih_res.2.2.2 b' hb_bs hadj' a' ha'M
      | some p =>
        rcases p with ⟨a₁, b₁⟩
        have hpM : (a₁, b₁) ∈ M := List.mem_of_find?_eq_some hfind
        have hb1_eq : b₁ = b := beq_iff_eq.mp (by simpa using List.find?_some hfind)
        subst hb1_eq
        have ha₁S : a₁ ∈ S := (hM.1 (a₁, b₁) hpM).1
        by_cases hany : acc.any (fun q ↦ q.1 == a₁) = true
        · simp only [hany, ↓reduceIte]
          have ha₁_acc : a₁ ∈ acc.map Prod.fst := by
            rw [List.any_eq_true] at hany
            obtain ⟨q, hq, hqa⟩ := hany
            rw [beq_iff_eq] at hqa
            exact hqa ▸ List.mem_map.mpr ⟨q, hq, rfl⟩
          have ih_res := ih hbs' acc hacc_nd hacc_mem hacc_rp hacc_inv
          refine ⟨ih_res.1, ih_res.2.1, ih_res.2.2.1, fun b' hb' hadj' a' ha'M ↦ ?_⟩
          rcases List.mem_cons.mp hb' with rfl | hb_bs
          · have heq_a' : a' = a₁ :=
              congrArg Prod.fst (eq_of_snd_eq hM.2.2 ha'M hpM rfl)
            rw [heq_a', List.mem_map]
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha₁_acc
            exact ⟨q, ih_res.1 q hq, rfl⟩
          · exact ih_res.2.2.2 b' hb_bs hadj' a' ha'M
        · have hany_f : acc.any (fun q ↦ q.1 == a₁) = false := Bool.eq_false_iff.mpr hany
          simp only [hany_f, Bool.false_eq_true, ↓reduceIte]
          have ha₁_not : a₁ ∉ acc.map Prod.fst := by
            intro hmem
            rw [List.mem_map] at hmem
            obtain ⟨q, hq, rfl⟩ := hmem
            have : acc.any (fun x ↦ x.1 == q.1) = true :=
              List.any_eq_true.mpr ⟨q, hq, beq_self_eq_true _⟩
            exact hany this
          have ha_ne : a ≠ a₁ := fun h ↦ ha₁_not (h ▸ hacc_mem)
          have hnot_rp : ∀ q ∈ rp, q.1 ≠ a₁ := fun q hq heq ↦
            ha₁_not (heq ▸ hacc_rp q hq)
          have hacc1_nd : (((a₁, (a, b₁) :: rp) :: acc).map Prod.fst).Nodup :=
            List.nodup_cons.mpr ⟨ha₁_not, hacc_nd⟩
          have hacc1_mem : a ∈ ((a₁, (a, b₁) :: rp) :: acc).map Prod.fst :=
            List.mem_cons_of_mem _ hacc_mem
          have hacc1_rp : ∀ e ∈ rp, e.1 ∈ ((a₁, (a, b₁) :: rp) :: acc).map Prod.fst :=
            fun e he ↦ List.mem_cons_of_mem _ (hacc_rp e he)
          have hacc1_inv : ∀ q ∈ (a₁, (a, b₁) :: rp) :: acc,
              q.1 ∈ S ∧ RevTrail S T adj M a₀ q.1 q.2 ∧
              ∀ e ∈ q.2, e.1 ∈ ((a₁, (a, b₁) :: rp) :: acc).map Prod.fst := by
            intro q hq
            rcases List.mem_cons.mp hq with rfl | hq_acc
            · refine ⟨ha₁S, ⟨ha₁S, haS, hbT, hpM, hadj, ha_ne, hnot_rp, htr⟩, fun e he ↦ ?_⟩
              rcases List.mem_cons.mp he with rfl | he'
              · exact List.mem_cons_of_mem _ hacc_mem
              · exact List.mem_cons_of_mem _ (hacc_rp e he')
            · obtain ⟨h1, h2, h3⟩ := hacc_inv q hq_acc
              exact ⟨h1, h2, fun e he ↦ List.mem_cons_of_mem _ (h3 e he)⟩
          have ih_res := ih hbs' ((a₁, (a, b₁) :: rp) :: acc)
            hacc1_nd hacc1_mem hacc1_rp hacc1_inv
          refine ⟨fun x hx ↦ ih_res.1 x (List.mem_cons_of_mem _ hx), ih_res.2.1, ih_res.2.2.1,
            fun b' hb' hadj' a' ha'M ↦ ?_⟩
          rcases List.mem_cons.mp hb' with rfl | hb_bs
          · have heq_a' : a' = a₁ :=
              congrArg Prod.fst (eq_of_snd_eq hM.2.2 ha'M hpM rfl)
            rw [heq_a', List.mem_map]
            exact ⟨(a₁, (a, b') :: rp), ih_res.1 _ List.mem_cons_self, rfl⟩
          · exact ih_res.2.2.2 b' hb_bs hadj' a' ha'M
    · have hadj_f : adj a b = false := Bool.eq_false_iff.mpr hadj
      simp only [hadj_f, Bool.false_eq_true, ↓reduceIte]
      have ih_res := ih hbs' acc hacc_nd hacc_mem hacc_rp hacc_inv
      refine ⟨ih_res.1, ih_res.2.1, ih_res.2.2.1, fun b' hb' hadj' a' ha'M ↦ ?_⟩
      rcases List.mem_cons.mp hb' with rfl | hb_bs
      · exact absurd hadj' hadj
      · exact ih_res.2.2.2 b' hb_bs hadj' a' ha'M

private lemma expandAll_inv {S : List α} {T : List β} {adj : α → β → Bool}
    {M : List (α × β)} (hM : IsBipartiteMatching S T adj M) {a₀ : α}
    (todo : List (α × List (α × β))) (acc : List (α × List (α × β)))
    (hsub : ∀ q ∈ todo, q ∈ acc)
    (hacc_nd : (acc.map Prod.fst).Nodup)
    (hacc_inv : ∀ q ∈ acc, q.1 ∈ S ∧ RevTrail S T adj M a₀ q.1 q.2 ∧
      ∀ e ∈ q.2, e.1 ∈ acc.map Prod.fst) :
    (∀ x ∈ acc, x ∈ expandAll T adj M todo acc) ∧
    ((expandAll T adj M todo acc).map Prod.fst).Nodup ∧
    (∀ q ∈ expandAll T adj M todo acc, q.1 ∈ S ∧ RevTrail S T adj M a₀ q.1 q.2 ∧
      ∀ e ∈ q.2, e.1 ∈ (expandAll T adj M todo acc).map Prod.fst) ∧
    (∀ q ∈ todo, ∀ b ∈ T, adj q.1 b = true → ∀ a', (a', b) ∈ M →
      a' ∈ (expandAll T adj M todo acc).map Prod.fst) := by
  induction todo generalizing acc with
  | nil =>
    exact ⟨fun _ hx ↦ hx, hacc_nd, hacc_inv, fun _ hq ↦ by simp at hq⟩
  | cons q qs ih =>
    rcases q with ⟨a, rp⟩
    dsimp only [expandAll]
    have hq_acc : (a, rp) ∈ acc := hsub (a, rp) List.mem_cons_self
    obtain ⟨haS, htr, hrp⟩ := hacc_inv (a, rp) hq_acc
    have ha_mem : a ∈ acc.map Prod.fst := List.mem_map.mpr ⟨(a, rp), hq_acc, rfl⟩
    have hrow := expandRow_inv hM haS rp htr T (fun _ hb ↦ hb) acc hacc_nd ha_mem hrp hacc_inv
    have hsub' : ∀ x ∈ qs, x ∈ expandRow adj M a rp T acc :=
      fun x hx ↦ hrow.1 x (hsub x (List.mem_cons_of_mem _ hx))
    have ih_res := ih (expandRow adj M a rp T acc) hsub' hrow.2.1 hrow.2.2.1
    refine ⟨fun x hx ↦ ih_res.1 x (hrow.1 x hx), ih_res.2.1, ih_res.2.2.1,
      fun p hp b hbT hadj a' ha'M ↦ ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp_qs
    · have ha'_row := hrow.2.2.2 b hbT hadj a' ha'M
      rw [List.mem_map] at ha'_row ⊢
      obtain ⟨r, hr, rfl⟩ := ha'_row
      exact ⟨r, ih_res.1 r hr, rfl⟩
    · exact ih_res.2.2.2 p hp_qs b hbT hadj a' ha'M

private lemma hall_of_expandAll_no_growth {S : List α} {T : List β} {adj : α → β → Bool}
    {M : List (α × β)} (hM : IsBipartiteMatching S T adj M) {a₀ : α}
    (ha₀M : a₀ ∉ M.map Prod.fst) (vis : List (α × List (α × β)))
    (hvis : VisInv S T adj M a₀ vis)
    (hfree : findFreeNbr T adj M vis = none)
    (hno : (expandAll T adj M vis vis).length ≤ vis.length) :
    (vis.map Prod.fst).toFinset ⊆ S.toFinset ∧
      ((vis.map Prod.fst).toFinset.biUnion fun a ↦ T.toFinset.filter (adj a · = true)).card <
        (vis.map Prod.fst).toFinset.card := by
  let A : Finset α := (vis.map Prod.fst).toFinset
  have hAS : A ⊆ S.toFinset := by
    intro x hx
    rw [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    exact List.mem_toFinset.mpr (hvis.2.2 q hq).1
  have ha₀A : a₀ ∈ A := List.mem_toFinset.mpr (List.mem_map.mpr ⟨(a₀, []), hvis.2.1, rfl⟩)
  let Msub : List (α × β) := M.filter (fun p ↦ decide (p.1 ∈ vis.map Prod.fst))
  let B : Finset β := (Msub.map Prod.snd).toFinset
  have hB_card : B.card < A.card := by
    have hMsub_fst_sub : (Msub.map Prod.fst).toFinset ⊆ A.erase a₀ := by
      intro x hx
      rw [List.mem_toFinset, List.mem_map] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      rw [List.mem_filter, decide_eq_true_eq] at hp
      refine Finset.mem_erase.mpr ⟨fun heq ↦ ha₀M ?_, List.mem_toFinset.mpr hp.2⟩
      rw [← heq]
      exact List.mem_map.mpr ⟨p, hp.1, rfl⟩
    have hMsub_nd : (Msub.map Prod.fst).Nodup :=
      hM.2.1.sublist (List.Sublist.map Prod.fst List.filter_sublist)
    have hcard_le : Msub.length ≤ (A.erase a₀).card := by
      have hc := Finset.card_le_card hMsub_fst_sub
      rw [List.toFinset_card_of_nodup hMsub_nd, List.length_map] at hc
      exact hc
    have hB_le : B.card ≤ Msub.length := by
      simpa [B, List.length_map] using List.toFinset_card_le (Msub.map Prod.snd)
    have herase : (A.erase a₀).card < A.card := Finset.card_erase_lt_of_mem ha₀A
    omega
  have hbi_sub : (A.biUnion fun a ↦ T.toFinset.filter (adj a · = true)) ⊆ B := by
    intro b hb
    rw [Finset.mem_biUnion] at hb
    obtain ⟨a, haA, hbT⟩ := hb
    rw [Finset.mem_filter, List.mem_toFinset] at hbT
    obtain ⟨hbT_list, hadj⟩ := hbT
    rw [List.mem_toFinset, List.mem_map] at haA
    obtain ⟨⟨a', rp⟩, hqp, ha_eq⟩ := haA
    dsimp only at ha_eq
    subst ha_eq
    have hbM : b ∈ M.map Prod.snd := findFreeNbr_none hfree hqp hbT_list hadj
    rw [List.mem_map] at hbM
    obtain ⟨⟨x, y⟩, hxyM, hxy_eq⟩ := hbM
    dsimp only at hxy_eq
    subst hxy_eq
    have hexp := expandAll_inv hM vis vis (fun _ h ↦ h) hvis.1 hvis.2.2
    have hx_exp : x ∈ (expandAll T adj M vis vis).map Prod.fst :=
      hexp.2.2.2 (a', rp) hqp y hbT_list hadj x hxyM
    have hsub_len : vis.length ≤ (expandAll T adj M vis vis).length := by
      have hnd1 : vis.Nodup := List.Nodup.of_map Prod.fst hvis.1
      have hc : vis.toFinset.card ≤ (expandAll T adj M vis vis).toFinset.card :=
        Finset.card_le_card (Finset.coe_subset.mp fun z hz ↦ by
          simp only [Finset.mem_coe, List.mem_toFinset] at hz ⊢
          exact hexp.1 z hz)
      rw [List.toFinset_card_of_nodup hnd1,
        List.toFinset_card_of_nodup (List.Nodup.of_map Prod.fst hexp.2.1)] at hc
      exact hc
    have hlen_eq : (expandAll T adj M vis vis).length = vis.length := le_antisymm hno hsub_len
    have hvis_eq : ∀ z, z ∈ expandAll T adj M vis vis → z ∈ vis := by
      intro z hz
      by_contra hnot
      have hnd1 : vis.Nodup := List.Nodup.of_map Prod.fst hvis.1
      have hnd2 : (expandAll T adj M vis vis).Nodup := List.Nodup.of_map Prod.fst hexp.2.1
      have hssub : vis.toFinset ⊂ (expandAll T adj M vis vis).toFinset :=
        Finset.ssubset_iff_subset_ne.mpr ⟨fun u hu ↦ by
          rw [List.mem_toFinset] at hu ⊢; exact hexp.1 u hu,
          fun heq ↦ hnot (by
            have : z ∈ vis.toFinset := heq ▸ (List.mem_toFinset.mpr hz)
            exact List.mem_toFinset.mp this)⟩
      have hlt := Finset.card_lt_card hssub
      rw [List.toFinset_card_of_nodup hnd1, List.toFinset_card_of_nodup hnd2] at hlt
      omega
    rw [List.mem_map] at hx_exp
    obtain ⟨r, hr_exp, rfl⟩ := hx_exp
    have hr_vis : r ∈ vis := hvis_eq r hr_exp
    have hx_vis : r.1 ∈ vis.map Prod.fst := List.mem_map.mpr ⟨r, hr_vis, rfl⟩
    refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨(r.1, y), ?_, rfl⟩)
    exact List.mem_filter.mpr ⟨hxyM, decide_eq_true hx_vis⟩
  exact ⟨hAS, lt_of_le_of_lt (Finset.card_le_card hbi_sub) hB_card⟩

private lemma bfsAugAux_spec {S : List α} {T : List β} {adj : α → β → Bool}
    {M : List (α × β)} (hM : IsBipartiteMatching S T adj M) {a₀ : α}
    (_ha₀S : a₀ ∈ S) (ha₀M : a₀ ∉ M.map Prod.fst)
    (fuel : ℕ) (vis : List (α × List (α × β)))
    (hvis : VisInv S T adj M a₀ vis) (hfuel : S.length + 1 ≤ fuel + vis.length) :
    (∃ M', bfsAugAux T adj M fuel vis = Sum.inl M' ∧
      IsBipartiteMatching S T adj M' ∧ M'.length = M.length + 1 ∧
      ∀ x, x ∈ M'.map Prod.fst ↔ x = a₀ ∨ x ∈ M.map Prod.fst) ∨
    (∃ A_list, bfsAugAux T adj M fuel vis = Sum.inr A_list ∧
      A_list.toFinset ⊆ S.toFinset ∧
      (A_list.toFinset.biUnion fun a ↦ T.toFinset.filter (adj a · = true)).card <
        A_list.toFinset.card) := by
  induction fuel generalizing vis with
  | zero =>
    exfalso
    have hsub : vis.map Prod.fst ⊆ S := fun x hx ↦ by
      rw [List.mem_map] at hx
      obtain ⟨q, hq, rfl⟩ := hx
      exact (hvis.2.2 q hq).1
    have hc : (vis.map Prod.fst).toFinset.card ≤ S.toFinset.card :=
      Finset.card_le_card fun x hx ↦ by
        rw [List.mem_toFinset] at hx ⊢
        exact hsub hx
    rw [List.toFinset_card_of_nodup hvis.1, List.length_map] at hc
    have hcS : S.toFinset.card ≤ S.length := List.toFinset_card_le S
    omega
  | succ fuel ih =>
    dsimp only [bfsAugAux]
    cases hfree : findFreeNbr T adj M vis with
    | some res =>
      rcases res with ⟨a, b, rp⟩
      obtain ⟨ha_vis, hbT, hadj, hbM⟩ := findFreeNbr_some hfree
      obtain ⟨haS, htr, _⟩ := hvis.2.2 (a, rp) ha_vis
      have hspec := flipRev_spec M a₀ a b rp hM haS hbT hadj hbM htr
      exact Or.inl ⟨flipRev M a b rp, rfl, hspec.1, hspec.2.1, hspec.2.2⟩
    | none =>
      dsimp only
      split_ifs with hno
      · exact Or.inr ⟨vis.map Prod.fst, rfl,
          hall_of_expandAll_no_growth hM ha₀M vis hvis hfree hno⟩
      · have hexp := expandAll_inv hM vis vis (fun _ h ↦ h) hvis.1 hvis.2.2
        have hvis' : VisInv S T adj M a₀ (expandAll T adj M vis vis) :=
          ⟨hexp.2.1, hexp.1 _ hvis.2.1, hexp.2.2.1⟩
        exact ih (expandAll T adj M vis vis) hvis' (by omega)

/-- Single augmenting-path BFS step from unmatched `a₀ ∈ S`. -/
def augmentStep (S : List α) (T : List β) (adj : α → β → Bool) (M : List (α × β))
    (a₀ : α) : Sum (List (α × β)) (List α) :=
  bfsAugAux T adj M (S.length + 1) [(a₀, [])]

/-- Computable bipartite matching solver iterating over `todo ⊆ S`: returns either an
`S`-saturating matching `M` or a Hall-violating subset `A ⊆ S` with `|N(A)| < |A|`. -/
def bipartiteMatchAux (S : List α) (T : List β) (adj : α → β → Bool) :
    List α → List (α × β) → Sum (List (α × β)) (List α)
  | [], M => Sum.inl M
  | a :: rest, M =>
    if M.any (fun p ↦ p.1 == a) then
      bipartiteMatchAux S T adj rest M
    else
      match augmentStep S T adj M a with
      | Sum.inl M' => bipartiteMatchAux S T adj rest M'
      | Sum.inr A => Sum.inr A

/-- Computable bipartite matching / Hall certificate solver for `S : List α`, `T : List β`, and
`adj : α → β → Bool`. -/
def bipartiteMatchList (S : List α) (T : List β) (adj : α → β → Bool) :
    Sum (List (α × β)) (List α) :=
  bipartiteMatchAux S T adj S []

private lemma bipartiteMatchAux_spec {S : List α} {T : List β} {adj : α → β → Bool}
    (todo : List α) (htodo : ∀ x ∈ todo, x ∈ S) (M : List (α × β))
    (hM : IsBipartiteMatching S T adj M) :
    (∃ M', bipartiteMatchAux S T adj todo M = Sum.inl M' ∧
      IsBipartiteMatching S T adj M' ∧
      (∀ x ∈ todo, x ∈ M'.map Prod.fst) ∧
      (∀ x ∈ M.map Prod.fst, x ∈ M'.map Prod.fst)) ∨
    (∃ A_list, bipartiteMatchAux S T adj todo M = Sum.inr A_list ∧
      A_list.toFinset ⊆ S.toFinset ∧
      (A_list.toFinset.biUnion fun a ↦ T.toFinset.filter (adj a · = true)).card <
        A_list.toFinset.card) := by
  induction todo generalizing M with
  | nil => exact Or.inl ⟨M, rfl, hM, fun _ h ↦ by simp at h, fun _ h ↦ h⟩
  | cons a rest ih =>
    have haS : a ∈ S := htodo a List.mem_cons_self
    have hrest : ∀ x ∈ rest, x ∈ S := fun x hx ↦ htodo x (List.mem_cons_of_mem _ hx)
    dsimp only [bipartiteMatchAux]
    by_cases hany : M.any (fun p ↦ p.1 == a) = true
    · simp only [hany, ↓reduceIte]
      have haM : a ∈ M.map Prod.fst := by
        rw [List.any_eq_true] at hany
        obtain ⟨p, hp, hpa⟩ := hany
        rw [beq_iff_eq] at hpa
        exact hpa ▸ List.mem_map.mpr ⟨p, hp, rfl⟩
      rcases ih hrest M hM with ⟨M', hres, hM', hcov, hkeep⟩ | ⟨A, hres, hAS, hcard⟩
      · refine Or.inl ⟨M', hres, hM', fun x hx ↦ ?_, hkeep⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hkeep x haM
        · exact hcov x hx'
      · exact Or.inr ⟨A, hres, hAS, hcard⟩
    · have hany_f : M.any (fun p ↦ p.1 == a) = false := Bool.eq_false_iff.mpr hany
      simp only [hany_f, Bool.false_eq_true, ↓reduceIte]
      have haM : a ∉ M.map Prod.fst := by
        intro hmem
        rw [List.mem_map] at hmem
        obtain ⟨p, hp, rfl⟩ := hmem
        exact hany (List.any_eq_true.mpr ⟨p, hp, beq_self_eq_true _⟩)
      have hstep := bfsAugAux_spec hM haS haM (S.length + 1) [(a, [])]
        (visInv_singleton haS haM) (by simp)
      rcases hstep with ⟨M1, haug, hM1, _, hkeep1⟩ | ⟨A, haug, hAS, hcard⟩
      · have hstep' : augmentStep S T adj M a = Sum.inl M1 := haug
        rw [hstep']
        rcases ih hrest M1 hM1 with ⟨M', hres, hM', hcov, hkeep2⟩ | ⟨A, hres, hAS', hcard'⟩
        · refine Or.inl ⟨M', hres, hM', fun x hx ↦ ?_, fun x hx ↦ ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx'
            · exact hkeep2 x ((hkeep1 x).mpr (Or.inl rfl))
            · exact hcov x hx'
          · exact hkeep2 x ((hkeep1 x).mpr (Or.inr hx))
        · exact Or.inr ⟨A, hres, hAS', hcard'⟩
      · have hstep' : augmentStep S T adj M a = Sum.inr A := haug
        rw [hstep']
        exact Or.inr ⟨A, rfl, hAS, hcard⟩

/-- Look up the matched partner in `T.toFinset` of an element `a ∈ S.toFinset`. -/
def lookupPartner (S : List α) (T : List β) (adj : α → β → Bool) (M : List (α × β))
    (hcov : ∀ x ∈ S, x ∈ M.map Prod.fst)
    (hmemM : ∀ p ∈ M, p.1 ∈ S ∧ p.2 ∈ T ∧ adj p.1 p.2 = true)
    (a : S.toFinset) : T.toFinset :=
  match hm : M.find? (fun p ↦ p.1 == a.1) with
  | some p => ⟨p.2, List.mem_toFinset.mpr (hmemM p (List.mem_of_find?_eq_some hm)).2.1⟩
  | none => False.elim (by
      have hmem := hcov a.1 (List.mem_toFinset.mp a.2)
      rw [List.mem_map] at hmem
      obtain ⟨p, hp, hpa⟩ := hmem
      exact List.find?_eq_none.mp hm p hp (beq_iff_eq.mpr hpa))

lemma lookupPartner_mem (S : List α) (T : List β) (adj : α → β → Bool)
    (M : List (α × β)) (hcov : ∀ x ∈ S, x ∈ M.map Prod.fst)
    (hmemM : ∀ p ∈ M, p.1 ∈ S ∧ p.2 ∈ T ∧ adj p.1 p.2 = true)
    (a : S.toFinset) :
    (a.1, (lookupPartner S T adj M hcov hmemM a).1) ∈ M := by
  dsimp only [lookupPartner]
  split
  · next p hm =>
    have ha : p.1 = a.1 := beq_iff_eq.mp (by simpa using List.find?_some hm)
    change (a.1, p.2) ∈ M
    rw [← ha]
    exact List.mem_of_find?_eq_some hm
  · next hm =>
    exfalso
    have hmem := hcov a.1 (List.mem_toFinset.mp a.2)
    rw [List.mem_map] at hmem
    obtain ⟨p, hp, hpa⟩ := hmem
    exact List.find?_eq_none.mp hm p hp (beq_iff_eq.mpr hpa)

/-- Computable bipartite matching / Hall certificate solver for `S : List α`, `T : List β`, and
`adj : α → β → Bool`, returning either an injective saturating map `S.toFinset → T.toFinset` or
a Hall-violating subset `A ⊆ S.toFinset` with `|N(A)| < |A|`. -/
def bipartiteMatchOrHall (S : List α) (T : List β) (adj : α → β → Bool) :
    Sum { f : S.toFinset → T.toFinset //
          Function.Injective f ∧ ∀ a : S.toFinset, adj a.1 (f a).1 = true }
        { A : Finset α // A ⊆ S.toFinset ∧
          (A.biUnion fun a ↦ T.toFinset.filter (adj a · = true)).card < A.card } :=
  match hres : bipartiteMatchList S T adj with
  | Sum.inl M =>
    if hnd : (M.map Prod.fst).Nodup ∧ (M.map Prod.snd).Nodup ∧
        (∀ x ∈ S, x ∈ M.map Prod.fst) ∧
        (∀ p ∈ M, p.1 ∈ S ∧ p.2 ∈ T ∧ adj p.1 p.2 = true) then
      Sum.inl ⟨lookupPartner S T adj M hnd.2.2.1 hnd.2.2.2,
        by
          intro a₁ a₂ heq
          have hm₁ := lookupPartner_mem S T adj M hnd.2.2.1 hnd.2.2.2 a₁
          have hm₂ := lookupPartner_mem S T adj M hnd.2.2.1 hnd.2.2.2 a₂
          have heqb : (lookupPartner S T adj M hnd.2.2.1 hnd.2.2.2 a₁).1 =
              (lookupPartner S T adj M hnd.2.2.1 hnd.2.2.2 a₂).1 := congrArg Subtype.val heq
          exact Subtype.ext (congrArg Prod.fst (eq_of_snd_eq hnd.2.1 hm₁ hm₂ heqb)),
        fun a ↦ (hnd.2.2.2 _ (lookupPartner_mem S T adj M hnd.2.2.1 hnd.2.2.2 a)).2.2⟩
    else
      False.elim (by
        rcases bipartiteMatchAux_spec S (fun _ h ↦ h) [] (isBipartiteMatching_nil S T adj) with
          ⟨M', hres', hM', hcov, _⟩ | ⟨A, hres', _⟩
        · change bipartiteMatchList S T adj = Sum.inl M' at hres'
          rw [hres] at hres'
          obtain ⟨rfl⟩ := Sum.inl.inj hres'
          exact hnd ⟨hM'.2.1, hM'.2.2, hcov, hM'.1⟩
        · change bipartiteMatchList S T adj = Sum.inr A at hres'
          rw [hres] at hres'
          simp at hres')
  | Sum.inr A_list =>
    if hhall : A_list.toFinset ⊆ S.toFinset ∧
        (A_list.toFinset.biUnion fun a ↦ T.toFinset.filter (adj a · = true)).card <
          A_list.toFinset.card then
      Sum.inr ⟨A_list.toFinset, hhall.1, hhall.2⟩
    else
      False.elim (by
        rcases bipartiteMatchAux_spec S (fun _ h ↦ h) [] (isBipartiteMatching_nil S T adj) with
          ⟨M', hres', _⟩ | ⟨A, hres', hAS, hcard⟩
        · change bipartiteMatchList S T adj = Sum.inl M' at hres'
          rw [hres] at hres'
          simp at hres'
        · change bipartiteMatchList S T adj = Sum.inr A at hres'
          rw [hres] at hres'
          obtain ⟨rfl⟩ := Sum.inr.inj hres'
          exact hhall ⟨hAS, hcard⟩)

/-- Upper bound on one row scan in `findFreeInRow`. -/
def findFreeInRowSteps (T : List β) (M : List (α × β)) : ℕ :=
  T.length * (M.length + 1) + 1

/-- Explicit operation count of `findFreeNbr T adj M vis`. -/
def findFreeNbrSteps (T : List β) (adj : α → β → Bool) (M : List (α × β)) :
    List (α × List (α × β)) → ℕ
  | [] => 1
  | (a, _) :: rest =>
    findFreeInRowSteps T M +
      match findFreeInRow T adj M a with
      | some _ => 1
      | none => findFreeNbrSteps T adj M rest

/-- Explicit operation count of `expandRow adj M a rp bs acc`. -/
def expandRowSteps (adj : α → β → Bool) (M : List (α × β)) (a : α) (rp : List (α × β)) :
    List β → List (α × List (α × β)) → ℕ
  | [], _ => 1
  | b :: bs, acc =>
    let acc' :=
      if adj a b then
        match M.find? fun p ↦ p.2 == b with
        | some (a', _) =>
          if acc.any (fun q ↦ q.1 == a') then acc else (a', (a, b) :: rp) :: acc
        | none => acc
      else acc
    (M.length + acc.length + 3) + expandRowSteps adj M a rp bs acc'

/-- Explicit operation count of `expandAll T adj M todo acc`. -/
def expandAllSteps (T : List β) (adj : α → β → Bool) (M : List (α × β)) :
    List (α × List (α × β)) → List (α × List (α × β)) → ℕ
  | [], _ => 1
  | (a, rp) :: rest, acc =>
    expandRowSteps adj M a rp T acc +
      expandAllSteps T adj M rest (expandRow adj M a rp T acc)

/-- Explicit operation count of `bfsAugAux T adj M fuel vis`. -/
def bfsAugAuxSteps (T : List β) (adj : α → β → Bool) (M : List (α × β)) :
    ℕ → List (α × List (α × β)) → ℕ
  | 0, _ => 1
  | fuel + 1, vis =>
    findFreeNbrSteps T adj M vis +
      match findFreeNbr T adj M vis with
      | some _ => 1
      | none =>
        let vis' := expandAll T adj M vis vis
        expandAllSteps T adj M vis vis +
          if vis'.length ≤ vis.length then 1 else bfsAugAuxSteps T adj M fuel vis'

/-- Explicit operation count of `bipartiteMatchAux S T adj todo M`. -/
def bipartiteMatchAuxSteps (S : List α) (T : List β) (adj : α → β → Bool) :
    List α → List (α × β) → ℕ
  | [], _ => 1
  | a :: rest, M =>
    (M.length + 1) +
      if M.any (fun p ↦ p.1 == a) then
        bipartiteMatchAuxSteps S T adj rest M
      else
        bfsAugAuxSteps T adj M (S.length + 1) [(a, [])] +
          match augmentStep S T adj M a with
          | Sum.inl M' => bipartiteMatchAuxSteps S T adj rest M'
          | Sum.inr _ => 1

/-- Total explicit operation count of `bipartiteMatchList S T adj`. -/
def bipartiteMatchSteps (S : List α) (T : List β) (adj : α → β → Bool) : ℕ :=
  bipartiteMatchAuxSteps S T adj S []

/-- Polynomial worst-case operation upper bound for `bipartiteMatchList` with naive list
membership (`O(|S| ^ 4 * |T| + |S| ^ 2)`). -/
def bipartiteMatchOpBound (nS nT : ℕ) : ℕ :=
  (nS + 1) * ((nS + 2) * (nS * (nT * (nS + 1) + 1) +
    nS * (nT * (nS + nS + 3) + 1) + 4) + nS + 3)

omit [DecidableEq α] [DecidableEq β] in
lemma bipartiteMatchOpBound_mono {nS₁ nS₂ nT₁ nT₂ : ℕ} (hS : nS₁ ≤ nS₂) (hT : nT₁ ≤ nT₂) :
    bipartiteMatchOpBound nS₁ nT₁ ≤ bipartiteMatchOpBound nS₂ nT₂ := by
  unfold bipartiteMatchOpBound
  have h1 : nT₁ * (nS₁ + 1) + 1 ≤ nT₂ * (nS₂ + 1) + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul hT (Nat.add_le_add_right hS 1)) 1
  have h2 : nS₁ * (nT₁ * (nS₁ + 1) + 1) ≤ nS₂ * (nT₂ * (nS₂ + 1) + 1) :=
    Nat.mul_le_mul hS h1
  have h3 : nT₁ * (nS₁ + nS₁ + 3) + 1 ≤ nT₂ * (nS₂ + nS₂ + 3) + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul hT (by omega)) 1
  have h4 : nS₁ * (nT₁ * (nS₁ + nS₁ + 3) + 1) ≤ nS₂ * (nT₂ * (nS₂ + nS₂ + 3) + 1) :=
    Nat.mul_le_mul hS h3
  have h5 : (nS₁ + 2) * (nS₁ * (nT₁ * (nS₁ + 1) + 1) + nS₁ * (nT₁ * (nS₁ + nS₁ + 3) + 1) + 4) ≤
      (nS₂ + 2) * (nS₂ * (nT₂ * (nS₂ + 1) + 1) + nS₂ * (nT₂ * (nS₂ + nS₂ + 3) + 1) + 4) :=
    Nat.mul_le_mul (Nat.add_le_add_right hS 2) (by omega)
  exact Nat.mul_le_mul (Nat.add_le_add_right hS 1) (by omega)

omit [DecidableEq α] [DecidableEq β] in
private lemma map_fst_length_le {γ : Type*} {l : List (α × γ)} {S : List α}
    (hnd : (l.map Prod.fst).Nodup) (hsub : ∀ q ∈ l, q.1 ∈ S) : l.length ≤ S.length := by
  classical
  have hc : (l.map Prod.fst).toFinset.card ≤ S.toFinset.card :=
    Finset.card_le_card fun x hx ↦ by
      rw [List.mem_toFinset] at hx ⊢
      rw [List.mem_map] at hx
      obtain ⟨q, hq, rfl⟩ := hx
      exact hsub q hq
  rw [List.toFinset_card_of_nodup hnd, List.length_map] at hc
  exact hc.trans (List.toFinset_card_le S)

omit [DecidableEq α] in
private lemma findFreeNbrSteps_le (T : List β) (adj : α → β → Bool) (M : List (α × β))
    (vis : List (α × List (α × β))) :
    findFreeNbrSteps T adj M vis ≤ vis.length * findFreeInRowSteps T M + 1 := by
  induction vis with
  | nil => simp [findFreeNbrSteps]
  | cons q rest ih =>
    rcases q with ⟨a, _⟩
    dsimp only [findFreeNbrSteps]
    cases hrow : findFreeInRow T adj M a with
    | some _ =>
      dsimp only
      have hpos : 1 ≤ (rest.length + 1) * findFreeInRowSteps T M :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      rw [List.length_cons, Nat.succ_mul]
      omega
    | none =>
      dsimp only
      rw [List.length_cons, Nat.succ_mul]
      omega

private lemma expandRowSteps_le {S : List α} {adj : α → β → Bool} {M : List (α × β)}
    (hM_fst : ∀ p ∈ M, p.1 ∈ S) (a : α) (rp : List (α × β))
    (bs : List β) (acc : List (α × List (α × β)))
    (hnd : (acc.map Prod.fst).Nodup) (hsub : ∀ q ∈ acc, q.1 ∈ S) :
    ((expandRow adj M a rp bs acc).map Prod.fst).Nodup ∧
      (∀ q ∈ expandRow adj M a rp bs acc, q.1 ∈ S) ∧
      expandRowSteps adj M a rp bs acc ≤ bs.length * (M.length + S.length + 3) + 1 := by
  induction bs generalizing acc with
  | nil => exact ⟨hnd, hsub, by simp [expandRowSteps]⟩
  | cons b bs ih =>
    have hacc_len : acc.length ≤ S.length := map_fst_length_le hnd hsub
    dsimp only [expandRow, expandRowSteps]
    by_cases hadj : adj a b = true
    · simp only [hadj, ↓reduceIte]
      cases hfind : M.find? (fun p ↦ p.2 == b) with
      | none =>
        dsimp only
        have hih := ih acc hnd hsub
        refine ⟨hih.1, hih.2.1, ?_⟩
        rw [List.length_cons, Nat.succ_mul]
        omega
      | some p =>
        dsimp only
        rcases p with ⟨a₁, b₁⟩
        have ha₁S : a₁ ∈ S := hM_fst (a₁, b₁) (List.mem_of_find?_eq_some hfind)
        by_cases hany : acc.any (fun q ↦ q.1 == a₁) = true
        · simp only [hany, ↓reduceIte]
          have hih := ih acc hnd hsub
          refine ⟨hih.1, hih.2.1, ?_⟩
          rw [List.length_cons, Nat.succ_mul]
          omega
        · have hany_f : acc.any (fun q ↦ q.1 == a₁) = false := Bool.eq_false_iff.mpr hany
          simp only [hany_f, Bool.false_eq_true, ↓reduceIte]
          have ha₁_not : a₁ ∉ acc.map Prod.fst := by
            intro hmem
            rw [List.mem_map] at hmem
            obtain ⟨q, hq, rfl⟩ := hmem
            exact hany (List.any_eq_true.mpr ⟨q, hq, beq_self_eq_true _⟩)
          have hnd' : (((a₁, (a, b) :: rp) :: acc).map Prod.fst).Nodup :=
            List.nodup_cons.mpr ⟨ha₁_not, hnd⟩
          have hsub' : ∀ q ∈ (a₁, (a, b) :: rp) :: acc, q.1 ∈ S := fun q hq ↦ by
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact ha₁S
            · exact hsub q hq'
          have hih := ih ((a₁, (a, b) :: rp) :: acc) hnd' hsub'
          refine ⟨hih.1, hih.2.1, ?_⟩
          rw [List.length_cons, Nat.succ_mul]
          omega
    · have hadj_f : adj a b = false := Bool.eq_false_iff.mpr hadj
      simp only [hadj_f, Bool.false_eq_true, ↓reduceIte]
      have hih := ih acc hnd hsub
      refine ⟨hih.1, hih.2.1, ?_⟩
      rw [List.length_cons, Nat.succ_mul]
      omega

private lemma expandAllSteps_le {S : List α} (T : List β) {adj : α → β → Bool}
    {M : List (α × β)} (hM_fst : ∀ p ∈ M, p.1 ∈ S)
    (todo acc : List (α × List (α × β)))
    (hnd : (acc.map Prod.fst).Nodup) (hsub : ∀ q ∈ acc, q.1 ∈ S) :
    ((expandAll T adj M todo acc).map Prod.fst).Nodup ∧
      (∀ q ∈ expandAll T adj M todo acc, q.1 ∈ S) ∧
      expandAllSteps T adj M todo acc ≤
        todo.length * (T.length * (M.length + S.length + 3) + 1) + 1 := by
  induction todo generalizing acc with
  | nil => exact ⟨hnd, hsub, by simp [expandAllSteps]⟩
  | cons q rest ih =>
    rcases q with ⟨a, rp⟩
    have hrow := expandRowSteps_le (adj := adj) hM_fst a rp T acc hnd hsub
    have hih := ih (expandRow adj M a rp T acc) hrow.1 hrow.2.1
    refine ⟨hih.1, hih.2.1, ?_⟩
    dsimp only [expandAll, expandAllSteps]
    rw [List.length_cons, Nat.succ_mul]
    omega

private lemma bfsAugAuxSteps_le {S : List α} (T : List β) (adj : α → β → Bool)
    {M : List (α × β)} (hM_fst : ∀ p ∈ M, p.1 ∈ S) (hM_len : M.length ≤ S.length) :
    ∀ (fuel : ℕ) (vis : List (α × List (α × β))),
      (vis.map Prod.fst).Nodup → (∀ q ∈ vis, q.1 ∈ S) →
      bfsAugAuxSteps T adj M fuel vis ≤
        (fuel + 1) * (S.length * (T.length * (S.length + 1) + 1) +
          S.length * (T.length * (S.length + S.length + 3) + 1) + 4) := by
  intro fuel
  induction fuel with
  | zero =>
    intro vis _ _
    dsimp only [bfsAugAuxSteps]
    rw [Nat.zero_add, Nat.one_mul]
    omega
  | succ fuel ih =>
    intro vis hnd hsub
    have hvis_len : vis.length ≤ S.length := map_fst_length_le hnd hsub
    have hnbr := findFreeNbrSteps_le T adj M vis
    have hrow_le : findFreeInRowSteps T M ≤ T.length * (S.length + 1) + 1 := by
      unfold findFreeInRowSteps
      exact Nat.add_le_add_right (Nat.mul_le_mul_left T.length (by omega)) 1
    have hnbr_le : findFreeNbrSteps T adj M vis ≤
        S.length * (T.length * (S.length + 1) + 1) + 1 :=
      hnbr.trans (Nat.add_le_add_right (Nat.mul_le_mul hvis_len hrow_le) 1)
    dsimp only [bfsAugAuxSteps]
    cases hfree : findFreeNbr T adj M vis with
    | some _ =>
      dsimp only
      rw [Nat.add_mul (fuel + 1) 1, Nat.one_mul]
      omega
    | none =>
      dsimp only
      have hexp := expandAllSteps_le T (adj := adj) hM_fst vis vis hnd hsub
      have hexp_le : expandAllSteps T adj M vis vis ≤
          S.length * (T.length * (S.length + S.length + 3) + 1) + 1 := by
        refine hexp.2.2.trans (Nat.add_le_add_right ?_ 1)
        exact Nat.mul_le_mul hvis_len
          (Nat.add_le_add_right (Nat.mul_le_mul_left T.length (by omega)) 1)
      have hih := ih (expandAll T adj M vis vis) hexp.1 hexp.2.1
      split_ifs
      · rw [Nat.add_mul (fuel + 1) 1, Nat.one_mul, ← Nat.add_assoc]
        omega
      · rw [Nat.add_mul (fuel + 1) 1, Nat.one_mul, ← Nat.add_assoc]
        omega

private lemma bipartiteMatchAuxSteps_le {S : List α} {T : List β} {adj : α → β → Bool}
    (todo : List α) (htodo : ∀ x ∈ todo, x ∈ S)
    (M : List (α × β)) (hM : IsBipartiteMatching S T adj M) :
    bipartiteMatchAuxSteps S T adj todo M ≤
      (todo.length + 1) * ((S.length + 2) * (S.length * (T.length * (S.length + 1) + 1) +
        S.length * (T.length * (S.length + S.length + 3) + 1) + 4) + S.length + 3) := by
  induction todo generalizing M with
  | nil =>
    dsimp only [bipartiteMatchAuxSteps]
    rw [List.length_nil, Nat.zero_add, Nat.one_mul]
    omega
  | cons a rest ih =>
    have haS : a ∈ S := htodo a List.mem_cons_self
    have hrest : ∀ x ∈ rest, x ∈ S := fun x hx ↦ htodo x (List.mem_cons_of_mem _ hx)
    have hM_fst : ∀ p ∈ M, p.1 ∈ S := fun p hp ↦ (hM.1 p hp).1
    have hM_len : M.length ≤ S.length := map_fst_length_le hM.2.1 hM_fst
    dsimp only [bipartiteMatchAuxSteps]
    by_cases hany : M.any (fun p ↦ p.1 == a) = true
    · simp only [hany, ↓reduceIte]
      have hih := ih hrest M hM
      rw [List.length_cons, Nat.add_mul (rest.length + 1) 1, Nat.one_mul]
      omega
    · have hany_f : M.any (fun p ↦ p.1 == a) = false := Bool.eq_false_iff.mpr hany
      simp only [hany_f, Bool.false_eq_true, ↓reduceIte]
      have haM : a ∉ M.map Prod.fst := by
        intro hmem
        rw [List.mem_map] at hmem
        obtain ⟨p, hp, rfl⟩ := hmem
        exact hany (List.any_eq_true.mpr ⟨p, hp, beq_self_eq_true _⟩)
      have hvis := visInv_singleton (T := T) (adj := adj) haS haM
      have hbfs_le := bfsAugAuxSteps_le T adj hM_fst hM_len (S.length + 1) [(a, [])]
        hvis.1 (fun q hq ↦ (hvis.2.2 q hq).1)
      rw [show S.length + 1 + 1 = S.length + 2 by omega] at hbfs_le
      have hspec := bfsAugAux_spec hM haS haM (S.length + 1) [(a, [])] hvis (by simp)
      rcases hspec with ⟨M1, haug, hM1, _, _⟩ | ⟨A, haug, _, _⟩
      · have haug' : augmentStep S T adj M a = Sum.inl M1 := haug
        rw [haug']
        dsimp only
        have hih := ih hrest M1 hM1
        rw [List.length_cons, Nat.add_mul (rest.length + 1) 1, Nat.one_mul]
        omega
      · have haug' : augmentStep S T adj M a = Sum.inr A := haug
        rw [haug']
        dsimp only
        rw [List.length_cons, Nat.add_mul (rest.length + 1) 1, Nat.one_mul]
        omega

/-- Worst-case polynomial operation bound on `bipartiteMatchSteps S T adj`. -/
theorem bipartiteMatchSteps_le (S : List α) (T : List β) (adj : α → β → Bool) :
    bipartiteMatchSteps S T adj ≤ bipartiteMatchOpBound S.length T.length :=
  bipartiteMatchAuxSteps_le S (fun _ h ↦ h) [] (isBipartiteMatching_nil S T adj)

end AugmentingPath

end BipartiteMatchingAlg

end

end Papers.arxiv_2309_07964


