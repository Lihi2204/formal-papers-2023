module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keya Prakash, "Checking History-Determinism
   is NP-hard for Parity Automata", arXiv:2310.13498, https://arxiv.org/abs/2310.13498. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13498.ParityGameProgress
import Mathlib.Tactic.Linarith

/-!
# Zielonka Completeness and Fixed-Point Characterization of Parity Games

Completes the Jurdziński–Lazić (2017) universal-tree progress-measure theorem for finite
vertex-priority parity games (`VParityGame`):

* `vParityGame_zielonka_progress`: by nested strong induction on `(maxPrio, |V|)`, partitions `V`
  into Eve's winning region `W_Eve` (certified by a uniform progress tree `PTree (Finset V)` of
  height `(maxPrio + 1) / 2`) and Adam's winning region `V \ W_Eve` (won by a uniform positional
  Adam strategy `τ`).
* `vLiftAll_iter_ne_none_iff_eveWinsFrom`: iterating `vLiftAll` from `minUTree h b` for
  `R = |V| * |UTree h b|` rounds yields a finite value at `v` iff Eve wins from `v`.

## Main results

* `Papers.arxiv_2310_13498.VParityGame.vParityGame_zielonka_progress`: Zielonka partition into
  Eve's progress-tree region and Adam's uniform positional winning region.
* `Papers.arxiv_2310_13498.VParityGame.vLiftAll_iter_ne_none_iff_eveWinsFrom`: exact
  fixed-point characterization of `EveWinsFrom` via `vLiftAll`.
-/

public section

open Filter

namespace Papers.arxiv_2310_13498

namespace VParityGame

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem pTree_leftOf_mono {α : Type*} {k₁ k₂ : ℕ} {T : PTree α} {u v : α}
    (hk : 1 ≤ k₁) (hle : k₁ ≤ k₂) (h : T.LeftOf k₁ u v) : T.LeftOf k₂ u v := by
  induction k₁ generalizing k₂ T with
  | zero => omega
  | succ k₁ ih =>
    cases k₂ with
    | zero => omega
    | succ k₂ =>
      cases T with
      | leaf _ => exact False.elim h
      | node cs =>
        rcases h with hsplit | ⟨c, hc, hsub⟩
        · exact Or.inl hsplit
        · cases k₁ with
          | zero => exact False.elim hsub
          | succ k₁' => exact Or.inr ⟨c, hc, ih (Nat.succ_pos _) (by omega) hsub⟩

private theorem pTree_node_prepend_leftOf {α : Type*} {pre cs : List (PTree α)} {k : ℕ} {u v : α}
    (h : (PTree.node cs).LeftOf k u v) : (PTree.node (pre ++ cs)).LeftOf k u v := by
  cases k with
  | zero => exact False.elim h
  | succ k =>
    rcases h with ⟨cs₁, c₁, cs₂, c₂, cs₃, rfl, hu, hv⟩ | ⟨c, hc, hsub⟩
    · exact Or.inl ⟨pre ++ cs₁, c₁, cs₂, c₂, cs₃, by simp [List.append_assoc], hu, hv⟩
    · exact Or.inr ⟨c, List.mem_append_right pre hc, hsub⟩

private theorem pTree_node_prepend_weakLeftOf {α : Type*} {pre cs : List (PTree α)} {k : ℕ}
    {u v : α} (h : (PTree.node cs).WeakLeftOf k u v) :
    (PTree.node (pre ++ cs)).WeakLeftOf k u v := by
  cases k with
  | zero =>
    simp only [PTree.weakLeftOf_zero_iff, PTree.leaves_node,
      List.flatMap_append, List.mem_append] at h ⊢
    exact ⟨Or.inr h.1, Or.inr h.2⟩
  | succ k =>
    rcases h with ⟨cs₁, c₁, cs₂, c₂, cs₃, rfl, hu, hv⟩ | ⟨c, hc, hsub⟩
    · exact Or.inl ⟨pre ++ cs₁, c₁, cs₂, c₂, cs₃, by simp [List.append_assoc], hu, hv⟩
    · exact Or.inr ⟨c, List.mem_append_right pre hc, hsub⟩

private theorem list_range_split_of_lt {n r₁ r₂ : ℕ} (hlt : r₁ < r₂) (h2 : r₂ < n) :
    ∃ rs₁ rs₂ rs₃, List.range n = rs₁ ++ r₁ :: (rs₂ ++ r₂ :: rs₃) := by
  refine ⟨List.range r₁, (List.range (r₂ - r₁ - 1)).map (· + (r₁ + 1)),
    (List.range (n - 1 - r₂)).map (· + (r₂ + 1)), ?_⟩
  refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
  rw [List.getElem_range]
  have hc : ∀ {a b : ℕ} {l : List ℕ} (ha : a < l.length) (hb : b < l.length),
      a = b → l[a]'ha = l[b]'hb := by rintro a _ _ ha hb rfl; rfl
  by_cases h1 : i < r₁
  · rw [List.getElem_append_left (by simp; omega), List.getElem_range]
  · rw [List.getElem_append_right (by simp; omega)]
    by_cases h2' : i = r₁
    · have hsub0 : i - (List.range r₁).length = 0 := by simp; omega
      rw [hc _ (by simp) hsub0, List.getElem_cons_zero, h2']
    · have hsub1 : i - (List.range r₁).length = (i - r₁ - 1) + 1 := by simp; omega
      rw [hc _ (by simp at hi2 ⊢; omega) hsub1, List.getElem_cons_succ]
      by_cases h3 : i < r₂
      · rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_range]; omega
      · rw [List.getElem_append_right (by simp; omega)]
        by_cases h4 : i = r₂
        · have hsub2 : i - r₁ - 1 - ((List.range (r₂ - r₁ - 1)).map (· + (r₁ + 1))).length = 0 := by
            simp; omega
          rw [hc _ (by simp) hsub2, List.getElem_cons_zero, h4]
        · have hsub2 : i - r₁ - 1 - ((List.range (r₂ - r₁ - 1)).map (· + (r₁ + 1))).length =
              (i - r₂ - 1) + 1 := by simp; omega
          rw [hc _ (by simp at hi2 ⊢; omega) hsub2, List.getElem_cons_succ, List.getElem_map,
            List.getElem_range]; omega

private def PTreeMapRel {α β : Type*} (f : α → β) (c : PTree α) (c' : PTree β) : Prop :=
  c'.leaves = c.leaves.map f ∧
    (∀ h, c.IsUniform h → c'.IsUniform h) ∧
    (∀ k u v, c.LeftOf k u v → c'.LeftOf k (f u) (f v)) ∧
    (∀ k u v, c.WeakLeftOf k u v → c'.WeakLeftOf k (f u) (f v))

private theorem forall₂_exists_left {α β : Type*} {R : α → β → Prop} {l : List α} {l' : List β}
    (hf : List.Forall₂ R l l') {a : α} (ha : a ∈ l) : ∃ b ∈ l', R a b := by
  induction hf with
  | nil => simp at ha
  | cons hr _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨b, hb, hrb⟩ := ih ha'
      exact ⟨b, List.mem_cons_of_mem _ hb, hrb⟩

private theorem forall₂_exists_right {α β : Type*} {R : α → β → Prop} {l : List α} {l' : List β}
    (hf : List.Forall₂ R l l') {b : β} (hb : b ∈ l') : ∃ a ∈ l, R a b := by
  induction hf with
  | nil => simp at hb
  | cons hr _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨a, ha, hra⟩ := ih hb'
      exact ⟨a, List.mem_cons_of_mem _ ha, hra⟩

private theorem forall₂_append_left {α β : Type*} {R : α → β → Prop} {l₁ l₂ : List α}
    {l' : List β} (hf : List.Forall₂ R (l₁ ++ l₂) l') :
    ∃ l₁' l₂', List.Forall₂ R l₁ l₁' ∧ List.Forall₂ R l₂ l₂' ∧ l' = l₁' ++ l₂' := by
  induction l₁ generalizing l' with
  | nil => exact ⟨[], l', List.Forall₂.nil, hf, rfl⟩
  | cons a as ih =>
    cases hf with
    | cons hr hrest =>
      obtain ⟨l₁', l₂', h1, h2, rfl⟩ := ih hrest
      exact ⟨_ :: l₁', l₂', List.Forall₂.cons hr h1, h2, rfl⟩

private theorem pTree_map_leaves_and_order {α β : Type*} (f : α → β) :
    ∀ T : PTree α, ∃ T' : PTree β, PTreeMapRel f T T' := by
  intro T
  match T with
  | .leaf a =>
    refine ⟨.leaf (f a), rfl, fun h hT ↦ by cases h <;> exact hT, fun k u v h ↦ ?_,
      fun k u v h ↦ ?_⟩
    · cases k <;> exact False.elim h
    · cases k with
      | zero =>
        simp only [PTree.weakLeftOf_zero_iff, PTree.leaves_leaf, List.mem_singleton] at h ⊢
        exact ⟨congrArg f h.1, congrArg f h.2⟩
      | succ _ => exact False.elim h
  | .node cs =>
    have hrec : ∀ c ∈ cs, ∃ c' : PTree β, PTreeMapRel f c c' :=
      fun c _ ↦ pTree_map_leaves_and_order f c
    have hlist : ∀ l : List (PTree α), (∀ c ∈ l, ∃ c' : PTree β, PTreeMapRel f c c') →
        ∃ l' : List (PTree β), List.Forall₂ (PTreeMapRel f) l l' := by
      intro l hl
      induction l with
      | nil => exact ⟨[], List.Forall₂.nil⟩
      | cons c rest ih =>
        obtain ⟨c', hc'⟩ := hl c List.mem_cons_self
        obtain ⟨rest', hrest'⟩ := ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
        exact ⟨c' :: rest', List.Forall₂.cons hc' hrest'⟩
    obtain ⟨cs', hfor⟩ := hlist cs hrec
    have hfm : cs'.flatMap PTree.leaves = (cs.flatMap PTree.leaves).map f := by
      clear hrec hlist
      induction hfor with
      | nil => rfl
      | cons hc _ ih => simp [List.flatMap_cons, List.map_append, hc.1, ih]
    have hsplit : ∀ {l l'} {cs₁ c₁ cs₂ c₂ cs₃},
        List.Forall₂ (PTreeMapRel f) l l' →
        l = cs₁ ++ c₁ :: (cs₂ ++ c₂ :: cs₃) →
        ∀ u ∈ c₁.leaves, ∀ v ∈ c₂.leaves,
        ∃ cs₁' c₁' cs₂' c₂' cs₃',
          l' = cs₁' ++ c₁' :: (cs₂' ++ c₂' :: cs₃') ∧ f u ∈ c₁'.leaves ∧ f v ∈ c₂'.leaves := by
      intro l l' cs₁ c₁ cs₂ c₂ cs₃ hf heq u hu v hv
      subst heq
      obtain ⟨cs₁', rest₁', _, h2, rfl⟩ := forall₂_append_left hf
      cases h2 with
      | cons hc₁ hrest₁ =>
        obtain ⟨cs₂', rest₂', _, h4, rfl⟩ := forall₂_append_left hrest₁
        cases h4 with
        | cons hc₂ _ =>
          exact ⟨cs₁', _, cs₂', _, _, rfl, hc₁.1 ▸ List.mem_map_of_mem hu,
            hc₂.1 ▸ List.mem_map_of_mem hv⟩
    refine ⟨.node cs', ?_, ?_, ?_, ?_⟩
    · simp only [PTree.leaves_node, hfm]
    · intro h hT
      cases h with
      | zero => exact False.elim hT
      | succ h =>
        refine ⟨fun hemp ↦ by subst hemp; cases hfor; exact hT.1 rfl, fun c' hc' ↦ ?_⟩
        obtain ⟨c, hc, hrel⟩ := forall₂_exists_right hfor hc'
        exact hrel.2.1 h (hT.2 c hc)
    · intro k u v h
      cases k with
      | zero => exact False.elim h
      | succ k =>
        rcases h with ⟨cs₁, c₁, cs₂, c₂, cs₃, heq, hu, hv⟩ | ⟨c, hc, hsub⟩
        · exact Or.inl (hsplit hfor heq u hu v hv)
        · obtain ⟨c', hc', hrel⟩ := forall₂_exists_left hfor hc
          exact Or.inr ⟨c', hc', hrel.2.2.1 k u v hsub⟩
    · intro k u v h
      cases k with
      | zero =>
        simp only [PTree.weakLeftOf_zero_iff, PTree.leaves_node, hfm] at h ⊢
        exact ⟨List.mem_map_of_mem h.1, List.mem_map_of_mem h.2⟩
      | succ k =>
        rcases h with ⟨cs₁, c₁, cs₂, c₂, cs₃, heq, hu, hv⟩ | ⟨c, hc, hsub⟩
        · exact Or.inl (hsplit hfor heq u hu v hv)
        · obtain ⟨c', hc', hrel⟩ := forall₂_exists_left hfor hc
          exact Or.inr ⟨c', hc', hrel.2.2.2 k u v hsub⟩

private noncomputable def attrLayerTrees (A : VertexArena V) (T : Finset V) (m : ℕ) :
    List ℕ → List (PTree (Finset V))
  | [] => []
  | r :: rs =>
    let layer : Finset V := (A.attr true T).filter fun v ↦ A.attrRank true T v = r
    if layer.Nonempty then PTree.singleLeaf m layer :: attrLayerTrees A T m rs
    else attrLayerTrees A T m rs

private theorem attrLayerTrees_spec (A : VertexArena V) (T : Finset V) (m : ℕ)
    (rs : List ℕ) (hnd : rs.Nodup) :
    (∀ c ∈ attrLayerTrees A T m rs, c.IsUniform m) ∧
    (∀ S ∈ (attrLayerTrees A T m rs).flatMap PTree.leaves,
      S.Nonempty ∧ ∃ r ∈ rs, S = (A.attr true T).filter fun v ↦ A.attrRank true T v = r) ∧
    ((attrLayerTrees A T m rs).flatMap PTree.leaves).Pairwise Disjoint ∧
    (∀ v ∈ A.attr true T, A.attrRank true T v ∈ rs →
      ((A.attr true T).filter fun x ↦ A.attrRank true T x = A.attrRank true T v) ∈
        (attrLayerTrees A T m rs).flatMap PTree.leaves) ∧
    (∀ r₁ r₂, (∃ rs₁ rs₂ rs₃, rs = rs₁ ++ r₁ :: (rs₂ ++ r₂ :: rs₃)) →
      ((A.attr true T).filter fun x ↦ A.attrRank true T x = r₁).Nonempty →
      ((A.attr true T).filter fun x ↦ A.attrRank true T x = r₂).Nonempty →
      ∃ cs₁ c₁ cs₂ c₂ cs₃,
        attrLayerTrees A T m rs = cs₁ ++ c₁ :: (cs₂ ++ c₂ :: cs₃) ∧
          ((A.attr true T).filter fun x ↦ A.attrRank true T x = r₁) ∈ c₁.leaves ∧
          ((A.attr true T).filter fun x ↦ A.attrRank true T x = r₂) ∈ c₂.leaves) := by
  induction rs with
  | nil =>
    refine ⟨by simp [attrLayerTrees], by simp [attrLayerTrees], by simp [attrLayerTrees],
      by simp, fun _ _ ⟨rs₁, _, _, heq⟩ ↦ by simp at heq⟩
  | cons r rest ih =>
    obtain ⟨hr_not, hnd_rest⟩ := List.nodup_cons.mp hnd
    obtain ⟨hu, hmem, hpw, hcov, hord⟩ := ih hnd_rest
    set L : Finset V := (A.attr true T).filter fun v ↦ A.attrRank true T v = r
    have hmem_L : ∀ r' ∈ rest, Disjoint L
        ((A.attr true T).filter fun v ↦ A.attrRank true T v = r') := by
      intro r' hr'
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have hrr' : r = r' := (Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2
      exact hr_not (hrr' ▸ hr')
    by_cases hLne : L.Nonempty
    · have hunf : attrLayerTrees A T m (r :: rest) =
          PTree.singleLeaf m L :: attrLayerTrees A T m rest := by
        simp [attrLayerTrees, L, hLne]
      rw [hunf]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact PTree.isUniform_singleLeaf m L
        · exact hu c hc'
      · intro S hS
        simp only [List.flatMap_cons, PTree.leaves_singleLeaf, List.singleton_append,
          List.mem_cons] at hS
        rcases hS with rfl | hS'
        · exact ⟨hLne, r, List.mem_cons_self, rfl⟩
        · obtain ⟨hne, r', hr', rfl⟩ := hmem S hS'
          exact ⟨hne, r', List.mem_cons_of_mem _ hr', rfl⟩
      · simp only [List.flatMap_cons, PTree.leaves_singleLeaf, List.singleton_append,
          List.pairwise_cons]
        exact ⟨fun S hS ↦ by obtain ⟨_, r', hr', rfl⟩ := hmem S hS; exact hmem_L r' hr', hpw⟩
      · intro v hv hvr
        simp only [List.flatMap_cons, PTree.leaves_singleLeaf, List.singleton_append,
          List.mem_cons]
        rcases List.mem_cons.mp hvr with heq | hvr'
        · left; simp [L, heq]
        · right; exact hcov v hv hvr'
      · intro r₁ r₂ ⟨rs₁, rs₂, rs₃, heq⟩ h1ne h2ne
        cases rs₁ with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          obtain ⟨v₂, hv₂⟩ := h2ne
          have hv₂A := (Finset.mem_filter.mp hv₂).1
          have hv₂r := (Finset.mem_filter.mp hv₂).2
          have hS2_mem : ((A.attr true T).filter fun x ↦ A.attrRank true T x = r₂) ∈
              (attrLayerTrees A T m (rs₂ ++ r₂ :: rs₃)).flatMap PTree.leaves := by
            have := hcov v₂ hv₂A (by rw [hv₂r]; simp)
            rwa [hv₂r] at this
          obtain ⟨c₂, hc₂, hS2_c2⟩ := List.mem_flatMap.mp hS2_mem
          obtain ⟨cs₂, cs₃, hdec⟩ := List.append_of_mem hc₂
          exact ⟨[], PTree.singleLeaf m L, cs₂, c₂, cs₃, by simp [hdec],
            by simp [PTree.leaves_singleLeaf, L], hS2_c2⟩
        | cons x xs =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨_, rfl⟩ := heq
          obtain ⟨cs₁, c₁, cs₂, c₂, cs₃, hdec, h1, h2⟩ :=
            hord r₁ r₂ ⟨xs, rs₂, rs₃, rfl⟩ h1ne h2ne
          exact ⟨PTree.singleLeaf m L :: cs₁, c₁, cs₂, c₂, cs₃, by simp [hdec], h1, h2⟩
    · have hunf : attrLayerTrees A T m (r :: rest) = attrLayerTrees A T m rest := by
        simp [attrLayerTrees, L, hLne]
      rw [hunf]
      refine ⟨hu, fun S hS ↦ ?_, hpw, fun v hv hvr ↦ ?_, fun r₁ r₂ ⟨rs₁, rs₂, rs₃, heq⟩ h1 h2 ↦ ?_⟩
      · obtain ⟨hne, r', hr', hEq⟩ := hmem S hS
        exact ⟨hne, r', List.mem_cons_of_mem _ hr', hEq⟩
      · rcases List.mem_cons.mp hvr with heq | hvr'
        · exfalso; exact hLne ⟨v, Finset.mem_filter.mpr ⟨hv, heq⟩⟩
        · exact hcov v hv hvr'
      · cases rs₁ with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          obtain ⟨rfl, _⟩ := heq
          exact absurd h1 hLne
        | cons x xs =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨_, rfl⟩ := heq
          exact hord r₁ r₂ ⟨xs, rs₂, rs₃, rfl⟩ h1 h2

private theorem lift_progressTree {G : VParityGame V} {U : Finset V}
    {hclosed : ∀ v ∈ U, ∃ u ∈ G.arena.edges v, u ∈ U} {d' h : ℕ}
    {hprio : ∀ v ∈ U, G.prio v ≤ d'} {W' : Finset { v : V // v ∈ U }}
    {T' : PTree (Finset { v : V // v ∈ U })}
    (hT' : (G.restrict U hclosed d' hprio).IsProgressTree h W' T') :
    ∃ T : PTree (Finset V),
      T.IsUniform h ∧
      (∀ S ∈ T.leaves, S.Nonempty ∧ S ⊆ U) ∧
      T.leaves.Pairwise Disjoint ∧
      (∀ v, (∃ hv : v ∈ U, ⟨v, hv⟩ ∈ W') ↔ ∃ S ∈ T.leaves, v ∈ S) ∧
      ∀ v (hv : v ∈ U), ⟨v, hv⟩ ∈ W' → ∀ Sv ∈ T.leaves, v ∈ Sv →
        (G.arena.isEve v = true →
          ∃ u ∈ G.arena.edges v, u ∈ U ∧ ∃ Su ∈ T.leaves, u ∈ Su ∧
            if G.prio v % 2 = 0 then T.WeakLeftOf (h - G.prio v / 2) Su Sv
            else T.LeftOf (h - G.prio v / 2) Su Sv) ∧
        (G.arena.isEve v = false →
          ∀ u ∈ G.arena.edges v, u ∈ U → ∃ Su ∈ T.leaves, u ∈ Su ∧
            if G.prio v % 2 = 0 then T.WeakLeftOf (h - G.prio v / 2) Su Sv
            else T.LeftOf (h - G.prio v / 2) Su Sv) := by
  let emb : { v : V // v ∈ U } ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let f : Finset { v : V // v ∈ U } → Finset V := Finset.map emb
  obtain ⟨T, hTl, hTu, hTlt, hTwk⟩ := pTree_map_leaves_and_order f T'
  obtain ⟨hU', hne', hpw', hcov', hstep'⟩ := hT'
  refine ⟨T, hTu h hU', ?_, ?_, ?_, ?_⟩
  · intro S hS
    rw [hTl, List.mem_map] at hS
    obtain ⟨S', hS', rfl⟩ := hS
    refine ⟨(hne' S' hS').map, fun x hx ↦ ?_⟩
    obtain ⟨⟨x', hxU⟩, _, rfl⟩ := Finset.mem_map.mp hx
    exact hxU
  · rw [hTl, List.pairwise_map]
    exact hpw'.imp fun {a b} hab ↦ (Finset.disjoint_map emb).mpr hab
  · intro v
    constructor
    · rintro ⟨hv, hvW⟩
      obtain ⟨S', hS', hvS'⟩ := (hcov' ⟨v, hv⟩).mp hvW
      exact ⟨f S', hTl ▸ List.mem_map_of_mem hS', Finset.mem_map.mpr ⟨⟨v, hv⟩, hvS', rfl⟩⟩
    · rintro ⟨S, hS, hvS⟩
      rw [hTl, List.mem_map] at hS
      obtain ⟨S', hS', rfl⟩ := hS
      obtain ⟨⟨v', hv'⟩, hv'S', hEq⟩ := Finset.mem_map.mp hvS
      dsimp only [emb] at hEq; subst hEq
      exact ⟨hv', (hcov' ⟨v', hv'⟩).mpr ⟨S', hS', hv'S'⟩⟩
  · intro v hv hvW Sv hSv hvSv
    rw [hTl, List.mem_map] at hSv
    obtain ⟨Sv', hSv', rfl⟩ := hSv
    have hvSv' : ⟨v, hv⟩ ∈ Sv' := by
      obtain ⟨⟨v', hv'⟩, h1, h2⟩ := Finset.mem_map.mp hvSv
      dsimp only [emb] at h2; subst h2; exact h1
    have hst := hstep' ⟨v, hv⟩ hvW Sv' hSv' hvSv'
    constructor
    · intro ho
      obtain ⟨⟨u, hu⟩, hue, Su', hSu', huSu', hord⟩ := hst.1 ho
      refine ⟨u, (G.arena.mem_restrict_edges U hclosed _ _).mp hue, hu, f Su',
        hTl ▸ List.mem_map_of_mem hSu', Finset.mem_map.mpr ⟨⟨u, hu⟩, huSu', rfl⟩, ?_⟩
      by_cases hev : G.prio v % 2 = 0
      · simp only [VParityGame.restrict_prio, hev, ↓reduceIte] at hord ⊢
        exact hTwk _ _ _ hord
      · simp only [VParityGame.restrict_prio, hev, ↓reduceIte] at hord ⊢
        exact hTlt _ _ _ hord
    · intro ho u hue huU
      have hue' : (⟨u, huU⟩ : { x : V // x ∈ U }) ∈
          (G.arena.restrict U hclosed).edges ⟨v, hv⟩ :=
        (G.arena.mem_restrict_edges U hclosed _ _).mpr hue
      obtain ⟨Su', hSu', huSu', hord⟩ := hst.2 ho ⟨u, huU⟩ hue'
      refine ⟨f Su', hTl ▸ List.mem_map_of_mem hSu',
        Finset.mem_map.mpr ⟨⟨u, huU⟩, huSu', rfl⟩, ?_⟩
      by_cases hev : G.prio v % 2 = 0
      · simp only [VParityGame.restrict_prio, hev, ↓reduceIte] at hord ⊢
        exact hTwk _ _ _ hord
      · simp only [VParityGame.restrict_prio, hev, ↓reduceIte] at hord ⊢
        exact hTlt _ _ _ hord

private theorem adam_region_closed {G : VParityGame V} {h : ℕ} {W_Eve : Finset V} {τ : V → V}
    (hτ_val : ∀ v, G.arena.isEve v = false → τ v ∈ G.arena.edges v)
    (hτ_win : ∀ v ∉ W_Eve, G.AdamWinsPosWith τ v)
    (hT_ex : W_Eve.Nonempty → ∃ T : PTree (Finset V), G.IsProgressTree h W_Eve T)
    {v : V} (hv : v ∉ W_Eve) :
    (G.arena.isEve v = true → ∀ u ∈ G.arena.edges v, u ∉ W_Eve) ∧
    (G.arena.isEve v = false → τ v ∉ W_Eve) := by
  have heve_of_mem : ∀ u ∈ W_Eve, G.EveWinsPosFrom u := fun u hu ↦ by
    obtain ⟨T, hT⟩ := hT_ex ⟨u, hu⟩
    exact isProgressTree_eveWinsPosFrom hT hu
  constructor
  · intro ho u hue huW
    obtain ⟨σ, hσv, hσw⟩ := heve_of_mem u huW
    have hwin_v : G.EveWinsFrom v := by
      refine ⟨fun hist x ↦ if hist = [] ∧ x = v then u else σ x, ?_, fun π hp hf ↦ ?_⟩
      · intro hist x hx
        dsimp only
        split_ifs with hcond
        · obtain ⟨_, rfl⟩ := hcond; exact hue
        · exact hσv x hx
      · have hπ1 : π 1 = u := by
          have := hf 0 (by rwa [hp.1])
          simpa [hp.1] using this
        have htail : G.arena.IsPlayFrom u (fun k ↦ π (1 + k)) :=
          ⟨hπ1, fun k ↦ by simpa [add_assoc] using hp.2 (1 + k)⟩
        have hfol : G.arena.FollowsPosEve σ (fun k ↦ π (1 + k)) := by
          intro k hok
          have := hf (1 + k) hok
          have hne_hist : (List.ofFn fun i : Fin (1 + k) ↦ π i.1) ≠ [] := by
            intro hemp; have := congrArg List.length hemp; simp at this
          simpa [hne_hist, add_assoc] using this
        exact (satisfiesParity_shift 1).mp (hσw (fun k ↦ π (1 + k)) htail hfol)
    exact not_eveWinsFrom_of_adamWinsPosWith (hτ_win v hv) hwin_v
  · intro ho hτW
    obtain ⟨σ, hσv, hσw⟩ := heve_of_mem (τ v) hτW
    let π_sub : ℕ → V := Nat.rec (τ v) fun _ x ↦ if G.arena.isEve x = true then σ x else τ x
    let π : ℕ → V := fun n ↦ match n with | 0 => v | k + 1 => π_sub k
    have hplay_sub : G.arena.IsPlayFrom (τ v) π_sub := by
      refine ⟨rfl, fun k ↦ ?_⟩
      change (if G.arena.isEve (π_sub k) = true then σ (π_sub k) else τ (π_sub k)) ∈ _
      split_ifs with hok
      · exact hσv _ hok
      · exact hτ_val _ (Bool.eq_false_iff.mpr hok)
    have hfol_sub : G.arena.FollowsPosEve σ π_sub := fun k hok ↦ by
      change (if G.arena.isEve (π_sub k) = true then σ (π_sub k) else τ (π_sub k)) = _
      rw [ite_eq_left hok]
    have hwin_sub : SatisfiesParity fun k ↦ G.prio (π_sub k) := hσw π_sub hplay_sub hfol_sub
    have hplay_π : G.arena.IsPlayFrom v π := by
      refine ⟨rfl, fun n ↦ ?_⟩
      cases n with
      | zero => exact hτ_val v ho
      | succ k => exact hplay_sub.2 k
    have hfolA_π : ∀ n, G.arena.isEve (π n) = false → π (n + 1) = τ (π n) := by
      intro n hon
      cases n with
      | zero => rfl
      | succ k =>
        change (if G.arena.isEve (π_sub k) = true then σ (π_sub k) else τ (π_sub k)) = _
        rw [ite_eq_right (by simp [π] at hon; simp [hon])]
    have hloss := (hτ_win v hv).2 π hplay_π hfolA_π
    have hshift : SatisfiesParity (fun j ↦ G.prio (π (1 + j))) := by
      simpa [π, Nat.add_comm] using hwin_sub
    exact hloss ((satisfiesParity_shift (p := fun n ↦ G.prio (π n)) 1).mp hshift)

/-- **Zielonka Completeness Theorem for Progress Trees:**
Every vertex-priority parity game `G` with priorities `≤ d` partitions `V` into `W_Eve` and
`V \ W_Eve` such that:
1. A single uniform positional strategy `τ : V → V` wins for Adam from every vertex outside `W_Eve`.
2. Whenever `W_Eve.Nonempty`, there exists a uniform progress tree `T : PTree (Finset V)` of height
   `(d + 1) / 2` certifying `W_Eve`. -/
theorem vParityGame_zielonka_progress :
    ∀ (d n : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (G : VParityGame V),
      G.maxPrio = d → Fintype.card V = n →
      ∃ (W_Eve : Finset V) (τ : V → V),
        (∀ v, G.arena.isEve v = false → τ v ∈ G.arena.edges v) ∧
        (∀ v ∉ W_Eve, G.AdamWinsPosWith τ v) ∧
        (W_Eve.Nonempty → ∃ T : PTree (Finset V), G.IsProgressTree ((d + 1) / 2) W_Eve T) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih_d =>
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih_n =>
      intro V _ _ G hd hn
      classical
      by_cases hV0 : n = 0
      · subst hV0
        exact ⟨∅, fun v ↦ (G.arena.nonempty_edges v).choose,
          fun v _ ↦ (G.arena.nonempty_edges v).choose_spec,
          fun v _ ↦ False.elim (by have := Fintype.card_pos_iff.mpr ⟨v⟩; omega),
          fun hne ↦ False.elim (Finset.not_nonempty_empty hne)⟩
      by_cases hd0 : d = 0
      · subst hd0
        refine ⟨Finset.univ, fun v ↦ (G.arena.nonempty_edges v).choose,
          fun v _ ↦ (G.arena.nonempty_edges v).choose_spec,
          fun v hv ↦ False.elim (hv (Finset.mem_univ v)), fun hne ↦ ?_⟩
        refine ⟨PTree.leaf Finset.univ, trivial, ?_, by simp, ?_, ?_⟩
        · intro S hS; simp only [PTree.leaves_leaf, List.mem_singleton] at hS; subst hS; exact hne
        · intro v; simp
        · intro v _ Sv hSv _
          simp only [PTree.leaves_leaf, List.mem_singleton] at hSv; subst hSv
          have hp0 : G.prio v = 0 := Nat.eq_zero_of_le_zero (hd ▸ G.prio_le v)
          constructor
          · intro _
            obtain ⟨u, hu⟩ := G.arena.nonempty_edges v
            exact ⟨u, hu, Finset.univ, by simp, Finset.mem_univ u,
              by simp [hp0, PTree.weakLeftOf_zero_iff]⟩
          · intro _ u _
            exact ⟨Finset.univ, by simp, Finset.mem_univ u,
              by simp [hp0, PTree.weakLeftOf_zero_iff]⟩
      let D : Finset V := Finset.univ.filter fun v ↦ G.prio v = d
      let h := (d + 1) / 2
      have hh_pos : 1 ≤ h := by omega
      let m := h - 1
      have hm1 : m + 1 = h := by omega
      by_cases hdev : d % 2 = 0
      · -- Case 1: Even top priority `d ≥ 2`, `h = (d + 1) / 2 = ((d - 1) + 1) / 2`.
        have hh_prev : ((d - 1) + 1) / 2 = h := by omega
        let A : Finset V := G.arena.attr true D
        let U : Finset V := Finset.univ \ A
        have hU_closed : ∀ v ∈ U, ∃ u ∈ G.arena.edges v, u ∈ U := by
          intro v hv
          obtain ⟨u, hu, huA⟩ := G.arena.exists_edge_compl_attr true D (Finset.mem_sdiff.mp hv).2
          exact ⟨u, hu, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huA⟩⟩
        have hU_prio : ∀ v ∈ U, G.prio v ≤ d - 1 := by
          intro v hv
          have hvA := (Finset.mem_sdiff.mp hv).2
          have hvD : v ∉ D := fun hD ↦ hvA (G.arena.subset_attr true D hD)
          have hle : G.prio v ≤ d := hd ▸ G.prio_le v
          have hne : G.prio v ≠ d := fun hEq ↦ hvD (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hEq⟩)
          omega
        let G' := G.restrict U hU_closed (d - 1) hU_prio
        obtain ⟨W'_E, τ', hτ'_val, hτ'_win, hT'_ex⟩ :=
          ih_d (d - 1) (by omega) (Fintype.card { v : V // v ∈ U }) G' rfl rfl
        let W'_A : Finset V := U.filter fun v ↦ ∃ hv : v ∈ U, ⟨v, hv⟩ ∉ W'_E
        by_cases hWA_empty : W'_A = ∅
        · -- Subcase 1a: `W'_A = ∅`, Eve wins all of `V`.
          have hall_U : ∀ v (hv : v ∈ U), ⟨v, hv⟩ ∈ W'_E := by
            intro v hv
            by_contra hnot
            have : v ∈ W'_A := Finset.mem_filter.mpr ⟨hv, ⟨hv, hnot⟩⟩
            rw [hWA_empty] at this; exact Finset.notMem_empty v this
          refine ⟨Finset.univ, fun v ↦ (G.arena.nonempty_edges v).choose,
            fun v _ ↦ (G.arena.nonempty_edges v).choose_spec,
            fun v hv ↦ False.elim (hv (Finset.mem_univ v)), fun _ ↦ ?_⟩
          let aLayers := attrLayerTrees G.arena D m (List.range (n + 1))
          have haSpec := attrLayerTrees_spec G.arena D m (List.range (n + 1)) List.nodup_range
          have hrank_lt : ∀ v ∈ A, G.arena.attrRank true D v < n + 1 := by
            intro v _
            have : G.arena.attrRank true D v ≤ Fintype.card V := Nat.find_min' _ (Or.inr rfl)
            omega
          have hU_sub : ∃ uChildren : List (PTree (Finset V)),
              (∀ c ∈ uChildren, c.IsUniform m) ∧
              (∀ S ∈ uChildren.flatMap PTree.leaves, S.Nonempty ∧ S ⊆ U) ∧
              (uChildren.flatMap PTree.leaves).Pairwise Disjoint ∧
              (∀ v, v ∈ U ↔ ∃ S ∈ uChildren.flatMap PTree.leaves, v ∈ S) ∧
              (∀ v ∈ U, ∀ Sv ∈ uChildren.flatMap PTree.leaves, v ∈ Sv →
                (G.arena.isEve v = true →
                  ∃ u ∈ G.arena.edges v, u ∈ U ∧ ∃ Su ∈ uChildren.flatMap PTree.leaves, u ∈ Su ∧
                    if G.prio v % 2 = 0 then
                      (PTree.node uChildren).WeakLeftOf (h - G.prio v / 2) Su Sv
                    else (PTree.node uChildren).LeftOf (h - G.prio v / 2) Su Sv) ∧
                (G.arena.isEve v = false →
                  ∀ u ∈ G.arena.edges v, u ∈ U → ∃ Su ∈ uChildren.flatMap PTree.leaves, u ∈ Su ∧
                    if G.prio v % 2 = 0 then
                      (PTree.node uChildren).WeakLeftOf (h - G.prio v / 2) Su Sv
                    else (PTree.node uChildren).LeftOf (h - G.prio v / 2) Su Sv)) := by
            by_cases hUne : U.Nonempty
            · obtain ⟨v0, hv0⟩ := hUne
              obtain ⟨T', hT'⟩ := hT'_ex ⟨⟨v0, hv0⟩, hall_U v0 hv0⟩
              rw [hh_prev] at hT'
              obtain ⟨T_U, hTU_u, hTU_sub, hTU_pw, hTU_cov, hTU_step⟩ := lift_progressTree hT'
              cases hTU_eq : T_U with
              | leaf _ => rw [hTU_eq, ← hm1] at hTU_u; exact False.elim hTU_u
              | node cs =>
                rw [hTU_eq] at hTU_u hTU_sub hTU_pw hTU_cov hTU_step
                rw [← hm1] at hTU_u
                refine ⟨cs, hTU_u.2, ?_, ?_, ?_, ?_⟩
                · simpa using hTU_sub
                · simpa using hTU_pw
                · intro v
                  have := hTU_cov v
                  simp only [PTree.leaves_node] at this
                  exact ⟨fun hv ↦ this.mp ⟨hv, hall_U v hv⟩, fun h' ↦ (this.mpr h').1⟩
                · intro v hv Sv hSv hvSv
                  have hst := hTU_step v hv (hall_U v hv) Sv (by simpa using hSv) hvSv
                  constructor
                  · intro ho
                    obtain ⟨u, hue, huU, Su, hSu, huSu, hord⟩ := hst.1 ho
                    exact ⟨u, hue, huU, Su, by simpa using hSu, huSu, hord⟩
                  · intro ho u hue huU
                    obtain ⟨Su, hSu, huSu, hord⟩ := hst.2 ho u hue huU
                    exact ⟨Su, by simpa using hSu, huSu, hord⟩
            · rw [Finset.not_nonempty_iff_eq_empty] at hUne
              exact ⟨[], by simp, by simp, by simp, by simp [hUne], fun v hv ↦ by simp [hUne] at hv⟩
          obtain ⟨uCh, huCh_u, huCh_sub, huCh_pw, huCh_cov, huCh_step⟩ := hU_sub
          let T : PTree (Finset V) := PTree.node (aLayers ++ uCh)
          have hT_leaves : T.leaves =
              aLayers.flatMap PTree.leaves ++ uCh.flatMap PTree.leaves := by
            simp [T, List.flatMap_append]
          have hT_ne : aLayers ++ uCh ≠ [] := by
            intro hemp
            have ⟨v0⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
            by_cases hv0A : v0 ∈ A
            · have hmem := haSpec.2.2.2.1 v0 hv0A (List.mem_range.mpr (hrank_lt v0 hv0A))
              have hnil : attrLayerTrees G.arena D m (List.range (n + 1)) = [] :=
                (List.append_eq_nil_iff.mp hemp).1
              rw [hnil] at hmem; simp at hmem
            · obtain ⟨S, hS, _⟩ := (huCh_cov v0).mp
                (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v0, hv0A⟩)
              rw [(List.append_eq_nil_iff.mp hemp).2] at hS; simp at hS
          refine ⟨T, ?_, ?_, ?_, ?_, ?_⟩
          · change T.IsUniform h
            rw [← hm1]
            exact ⟨hT_ne, fun c hc ↦ (List.mem_append.mp hc).elim (haSpec.1 c) (huCh_u c)⟩
          · intro S hS
            rw [hT_leaves, List.mem_append] at hS
            exact hS.elim (fun h1 ↦ (haSpec.2.1 S h1).1) (fun h2 ↦ (huCh_sub S h2).1)
          · rw [hT_leaves, List.pairwise_append]
            refine ⟨haSpec.2.2.1, huCh_pw, fun S₁ hS₁ S₂ hS₂ ↦ ?_⟩
            obtain ⟨_, r, _, rfl⟩ := haSpec.2.1 S₁ hS₁
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            exact (Finset.mem_sdiff.mp ((huCh_sub S₂ hS₂).2 hx2)).2 (Finset.mem_filter.mp hx1).1
          · intro v
            rw [hT_leaves]; simp only [Finset.mem_univ, List.mem_append, true_iff]
            by_cases hvA : v ∈ A
            · exact ⟨_, Or.inl (haSpec.2.2.2.1 v hvA (List.mem_range.mpr (hrank_lt v hvA))),
                Finset.mem_filter.mpr ⟨hvA, rfl⟩⟩
            · obtain ⟨S, hS, hvS⟩ := (huCh_cov v).mp (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvA⟩)
              exact ⟨S, Or.inr hS, hvS⟩
          · intro v _ Sv hSv hvSv
            have hT_aStep : ∀ {u r₁ r₂},
                u ∈ A → v ∈ A → r₁ = G.arena.attrRank true D u → r₂ = G.arena.attrRank true D v →
                r₁ < r₂ → v ∉ D →
                Sv = A.filter (fun x ↦ G.arena.attrRank true D x = r₂) →
                ∃ Su ∈ T.leaves, u ∈ Su ∧
                  if G.prio v % 2 = 0 then T.WeakLeftOf (h - G.prio v / 2) Su Sv
                  else T.LeftOf (h - G.prio v / 2) Su Sv := by
              intro u r₁ r₂ huA hvA hr₁ hr₂ hlt hvD hSv_eq
              let Su := A.filter fun x ↦ G.arena.attrRank true D x = r₁
              have hSu_mem : Su ∈ aLayers.flatMap PTree.leaves := by
                have := haSpec.2.2.2.1 u huA (List.mem_range.mpr (hrank_lt u huA))
                rwa [← hr₁] at this
              have huSu : u ∈ Su := Finset.mem_filter.mpr ⟨huA, hr₁.symm⟩
              have hv_lt_d : G.prio v < d := by
                have hle : G.prio v ≤ d := hd ▸ G.prio_le v
                have hne : G.prio v ≠ d := fun hEq ↦
                  hvD (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hEq⟩)
                omega
              obtain ⟨cs₁, c₁, cs₂, c₂, cs₃, hdec, hSu_c1, hSv_c2⟩ :=
                haSpec.2.2.2.2 r₁ r₂ (list_range_split_of_lt hlt (hr₂ ▸ hrank_lt v hvA))
                  ⟨u, huSu⟩ ⟨v, Finset.mem_filter.mpr ⟨hvA, hr₂.symm⟩⟩
              have hL1 : T.LeftOf 1 Su Sv := by
                rw [hSv_eq]
                exact Or.inl ⟨cs₁, c₁, cs₂, c₂, cs₃ ++ uCh, by
                  change attrLayerTrees G.arena D m (List.range (n + 1)) ++ uCh = _
                  rw [hdec]; simp [List.append_assoc], hSu_c1, hSv_c2⟩
              have hLk : T.LeftOf (h - G.prio v / 2) Su Sv :=
                pTree_leftOf_mono le_rfl (by omega) hL1
              refine ⟨Su, hT_leaves ▸ List.mem_append_left _ hSu_mem, huSu, ?_⟩
              split_ifs
              · exact PTree.weakLeftOf_of_leftOf hLk
              · exact hLk
            rw [hT_leaves, List.mem_append] at hSv
            rcases hSv with hSvA | hSvU
            · obtain ⟨_, r, _, rfl⟩ := haSpec.2.1 Sv hSvA
              have hvA : v ∈ A := (Finset.mem_filter.mp hvSv).1
              have hvr : G.arena.attrRank true D v = r := (Finset.mem_filter.mp hvSv).2
              by_cases hvD : v ∈ D
              · have hpd : G.prio v = d := (Finset.mem_filter.mp hvD).2
                have hk0 : (d + 1) / 2 - d / 2 = 0 := by omega
                have hSu_any : ∀ u : V, ∃ Su ∈ T.leaves, u ∈ Su := by
                  intro u
                  by_cases huA : u ∈ A
                  · exact ⟨A.filter fun x ↦ G.arena.attrRank true D x = G.arena.attrRank true D u,
                      hT_leaves ▸ List.mem_append_left _
                        (haSpec.2.2.2.1 u huA (List.mem_range.mpr (hrank_lt u huA))),
                      Finset.mem_filter.mpr ⟨huA, rfl⟩⟩
                  · obtain ⟨S, hS, huS⟩ := (huCh_cov u).mp
                      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huA⟩)
                    exact ⟨S, hT_leaves ▸ List.mem_append_right _ hS, huS⟩
                constructor
                · intro _
                  obtain ⟨u, hue⟩ := G.arena.nonempty_edges v
                  obtain ⟨Su, hSu, huSu⟩ := hSu_any u
                  refine ⟨u, hue, Su, hSu, huSu, ?_⟩
                  rw [hpd, ite_eq_left hdev, hk0]
                  exact ⟨hSu, hT_leaves ▸ List.mem_append_left _ hSvA⟩
                · intro _ u _
                  obtain ⟨Su, hSu, huSu⟩ := hSu_any u
                  refine ⟨Su, hSu, huSu, ?_⟩
                  rw [hpd, ite_eq_left hdev, hk0]
                  exact ⟨hSu, hT_leaves ▸ List.mem_append_left _ hSvA⟩
              · constructor
                · intro ho
                  obtain ⟨u, hue, huA, hlt⟩ := (G.arena.attrRank_step true D hvA hvD).1 ho
                  exact ⟨u, hue, hT_aStep huA hvA rfl hvr.symm (hvr ▸ hlt) hvD rfl⟩
                · intro ho u hue
                  obtain ⟨huA, hlt⟩ := (G.arena.attrRank_step true D hvA hvD).2 (by simp [ho]) u hue
                  exact hT_aStep huA hvA rfl hvr.symm (hvr ▸ hlt) hvD rfl
            · have hvU : v ∈ U := (huCh_sub Sv hSvU).2 hvSv
              have hst := huCh_step v hvU Sv hSvU hvSv
              have hv_lt_d : G.prio v < d := by have := hU_prio v hvU; omega
              constructor
              · intro ho
                obtain ⟨u, hue, _, Su, hSu, huSu, hord⟩ := hst.1 ho
                refine ⟨u, hue, Su, hT_leaves ▸ List.mem_append_right _ hSu, huSu, ?_⟩
                split_ifs at hord ⊢
                · exact pTree_node_prepend_weakLeftOf hord
                · exact pTree_node_prepend_leftOf hord
              · intro ho u hue
                by_cases huU : u ∈ U
                · obtain ⟨Su, hSu, huSu, hord⟩ := hst.2 ho u hue huU
                  refine ⟨Su, hT_leaves ▸ List.mem_append_right _ hSu, huSu, ?_⟩
                  split_ifs at hord ⊢
                  · exact pTree_node_prepend_weakLeftOf hord
                  · exact pTree_node_prepend_leftOf hord
                · have huA : u ∈ A := by
                    by_contra hnot; exact huU (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnot⟩)
                  let Su := A.filter fun x ↦ G.arena.attrRank true D x = G.arena.attrRank true D u
                  have hSu_mem : Su ∈ aLayers.flatMap PTree.leaves :=
                    haSpec.2.2.2.1 u huA (List.mem_range.mpr (hrank_lt u huA))
                  obtain ⟨ca, hca, hSa_c⟩ := List.mem_flatMap.mp hSu_mem
                  obtain ⟨cu, hcu, hSv_c⟩ := List.mem_flatMap.mp hSvU
                  obtain ⟨a1, a2, ha_eq⟩ := List.append_of_mem hca
                  obtain ⟨u1, u2, hu_eq⟩ := List.append_of_mem hcu
                  have hL1 : T.LeftOf 1 Su Sv := Or.inl ⟨a1, ca, a2 ++ u1, cu, u2, by
                    rw [ha_eq, hu_eq]; simp [List.append_assoc],
                    hSa_c, hSv_c⟩
                  have hLk := pTree_leftOf_mono le_rfl (by omega : 1 ≤ h - G.prio v / 2) hL1
                  refine ⟨Su, hT_leaves ▸ List.mem_append_left _ hSu_mem,
                    Finset.mem_filter.mpr ⟨huA, rfl⟩, ?_⟩
                  split_ifs
                  · exact PTree.weakLeftOf_of_leftOf hLk
                  · exact hLk
        · -- Subcase 1b: `W'_A.Nonempty`. Let `B = attr false W'_A`, recurse on `G'' = G \ B`.
          have hWA_ne : W'_A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hWA_empty
          let B : Finset V := G.arena.attr false W'_A
          have hB_ne : B.Nonempty := hWA_ne.mono (G.arena.subset_attr false W'_A)
          let U2 : Finset V := Finset.univ \ B
          have hU2_card : Fintype.card { v : V // v ∈ U2 } < n := by
            rw [Fintype.card_coe, Finset.card_sdiff, Finset.card_univ, Finset.inter_univ, hn]
            have hpos := hB_ne.card_pos
            have hle : B.card ≤ n := hn ▸ Finset.card_le_univ B
            omega
          have hU2_closed : ∀ v ∈ U2, ∃ u ∈ G.arena.edges v, u ∈ U2 := by
            intro v hv
            obtain ⟨u, hu, huB⟩ :=
              G.arena.exists_edge_compl_attr false W'_A (Finset.mem_sdiff.mp hv).2
            exact ⟨u, hu, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huB⟩⟩
          let G'' := G.restrict U2 hU2_closed d fun v _ ↦ hd ▸ G.prio_le v
          obtain ⟨W''_E, τ'', hτ''_val, hτ''_win, hT''_ex⟩ := ih_n _ hU2_card G'' rfl rfl
          let W_E : Finset V := U2.filter fun v ↦ ∃ hv : v ∈ U2, ⟨v, hv⟩ ∈ W''_E
          let τ : V → V := fun v ↦
            if h1 : v ∈ W'_A then (τ' ⟨v, (Finset.mem_filter.mp h1).1⟩).1
            else if v ∈ B then G.arena.attrStrat false W'_A v
            else if h2 : v ∈ U2 then (τ'' ⟨v, h2⟩).1
            else (G.arena.nonempty_edges v).choose
          have hτ_val : ∀ v, G.arena.isEve v = false → τ v ∈ G.arena.edges v := by
            intro v ho
            simp only [τ]
            split_ifs with h1 hB h2
            · exact (G.arena.mem_restrict_edges U hU_closed _ _).mp
                (hτ'_val ⟨v, (Finset.mem_filter.mp h1).1⟩ ho)
            · exact G.arena.attrStrat_mem_edges false W'_A v
            · exact (G.arena.mem_restrict_edges U2 hU2_closed _ _).mp (hτ''_val ⟨v, h2⟩ ho)
            · exact (G.arena.nonempty_edges v).choose_spec
          have hWA_trap : ∀ v ∈ W'_A,
              (G.arena.isEve v = true → ∀ u ∈ G.arena.edges v, u ∈ W'_A) ∧
              (G.arena.isEve v = false → τ v ∈ W'_A) := by
            intro v hv
            obtain ⟨hvU, _, hvNot⟩ := Finset.mem_filter.mp hv
            have hcl := adam_region_closed hτ'_val hτ'_win hT'_ex hvNot
            constructor
            · intro ho u hue
              have huA : u ∉ A := G.arena.edges_subset_compl_attr_of_owner true D
                (Finset.mem_sdiff.mp hvU).2 ho u hue
              have huU : u ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huA⟩
              have huNot := hcl.1 ho ⟨u, huU⟩ ((G.arena.mem_restrict_edges U hU_closed _ _).mpr hue)
              exact Finset.mem_filter.mpr ⟨huU, ⟨huU, huNot⟩⟩
            · intro ho
              simp only [τ, dite_eq_left hv]
              exact Finset.mem_filter.mpr ⟨(τ' ⟨v, hvU⟩).2, ⟨(τ' ⟨v, hvU⟩).2, hcl.2 ho⟩⟩
          have hwin_WA : ∀ v ∈ W'_A, G.AdamWinsPosWith τ v := by
            intro v hv
            refine ⟨hτ_val, fun π hplay hfol ↦ ?_⟩
            have hstay : ∀ k, π k ∈ W'_A := by
              intro k; induction k with
              | zero => rwa [hplay.1]
              | succ k ih =>
                by_cases ho : G.arena.isEve (π k) = true
                · exact (hWA_trap (π k) ih).1 ho (π (k + 1)) (hplay.2 k)
                · rw [hfol k (Bool.eq_false_iff.mpr ho)]
                  exact (hWA_trap (π k) ih).2 (Bool.eq_false_iff.mpr ho)
            let π' : ℕ → { x : V // x ∈ U } := fun k ↦ ⟨π k, (Finset.mem_filter.mp (hstay k)).1⟩
            have hp' : G'.arena.IsPlayFrom ⟨v, (Finset.mem_filter.mp hv).1⟩ π' :=
              ⟨Subtype.ext hplay.1, fun k ↦
                (G.arena.mem_restrict_edges U hU_closed _ _).mpr (hplay.2 k)⟩
            have hf' : ∀ k, G'.arena.isEve (π' k) = false → π' (k + 1) = τ' (π' k) := by
              intro k ho
              apply Subtype.ext
              have hstep := hfol k ho
              simp only [τ, dite_eq_left (hstay k)] at hstep
              exact hstep
            exact (hτ'_win ⟨v, (Finset.mem_filter.mp hv).1⟩
              (Finset.mem_filter.mp hv).2.choose_spec).2 π' hp' hf'
          have hwin_B : ∀ v ∈ B, G.AdamWinsPosWith τ v := by
            intro v hvB
            refine ⟨hτ_val, fun π hplay hfol ↦ ?_⟩
            have hfol_attr : ∀ k, π k ∈ B → π k ∉ W'_A → G.arena.isEve (π k) = false →
                π (k + 1) = G.arena.attrStrat false W'_A (π k) := by
              intro k hkB hkNot ho
              have hs := hfol k ho
              simp only [τ, dite_eq_right hkNot, ite_eq_left hkB] at hs
              exact hs
            obtain ⟨m', hm'W, _⟩ := G.arena.attrStrat_reaches false W'_A hplay.2 hfol_attr
              (show π 0 ∈ B by rwa [hplay.1])
            simp only [Nat.zero_add] at hm'W
            have htail : G.arena.IsPlayFrom (π m') (fun j ↦ π (m' + j)) :=
              ⟨rfl, fun j ↦ by simpa [add_assoc] using hplay.2 (m' + j)⟩
            have hfol_t : ∀ j, G.arena.isEve (π (m' + j)) = false →
                π (m' + (j + 1)) = τ (π (m' + j)) := fun j ho ↦ by
              simpa [add_assoc] using hfol (m' + j) ho
            exact fun hsat ↦ (hwin_WA (π m') hm'W).2 _ htail hfol_t
              ((satisfiesParity_shift m').mpr hsat)
          refine ⟨W_E, τ, hτ_val, ?_, ?_⟩
          · intro v hvNot
            by_cases hvB : v ∈ B
            · exact hwin_B v hvB
            · have hvU2 : v ∈ U2 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvB⟩
              have hvNot'' : ⟨v, hvU2⟩ ∉ W''_E := fun hmem ↦
                hvNot (Finset.mem_filter.mpr ⟨hvU2, ⟨hvU2, hmem⟩⟩)
              refine ⟨hτ_val, fun π hplay hfol ↦ ?_⟩
              by_cases hhit : ∃ k, π k ∈ B
              · obtain ⟨k, hkB⟩ := hhit
                have htail : G.arena.IsPlayFrom (π k) (fun j ↦ π (k + j)) :=
                  ⟨rfl, fun j ↦ by simpa [add_assoc] using hplay.2 (k + j)⟩
                have hfol_t : ∀ j, G.arena.isEve (π (k + j)) = false →
                    π (k + (j + 1)) = τ (π (k + j)) := fun j ho ↦ by
                  simpa [add_assoc] using hfol (k + j) ho
                exact fun hsat ↦ (hwin_B (π k) hkB).2 _ htail hfol_t
                  ((satisfiesParity_shift k).mpr hsat)
              · push Not at hhit
                let π'' : ℕ → { x : V // x ∈ U2 } :=
                  fun k ↦ ⟨π k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hhit k⟩⟩
                have hp'' : G''.arena.IsPlayFrom ⟨v, hvU2⟩ π'' :=
                  ⟨Subtype.ext hplay.1, fun k ↦
                    (G.arena.mem_restrict_edges U2 hU2_closed _ _).mpr (hplay.2 k)⟩
                have hf'' : ∀ k, G''.arena.isEve (π'' k) = false → π'' (k + 1) = τ'' (π'' k) := by
                  intro k ho
                  apply Subtype.ext
                  have hnotB : π k ∉ B := hhit k
                  have hnotWA : π k ∉ W'_A := fun h1 ↦ hnotB (G.arena.subset_attr false W'_A h1)
                  have hU2k : π k ∈ U2 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotB⟩
                  have hs := hfol k ho
                  simp only [τ, dite_eq_right hnotWA, ite_eq_right hnotB, dite_eq_left hU2k] at hs
                  exact hs
                exact (hτ''_win ⟨v, hvU2⟩ hvNot'').2 π'' hp'' hf''
          · intro hWE_ne
            obtain ⟨v0, hv0⟩ := hWE_ne
            obtain ⟨hv0U2, _, hv0W''⟩ := Finset.mem_filter.mp hv0
            obtain ⟨T'', hT''⟩ := hT''_ex ⟨⟨v0, hv0U2⟩, hv0W''⟩
            obtain ⟨T, hTu, hTsub, hTpw, hTcov, hTstep⟩ := lift_progressTree hT''
            refine ⟨T, hTu, fun S hS ↦ (hTsub S hS).1, hTpw, ?_, ?_⟩
            · intro v
              rw [← hTcov v]
              simp only [W_E, Finset.mem_filter, and_iff_right_iff_imp]
              rintro ⟨hvU2, _⟩; exact hvU2
            · intro v hvW Sv hSv hvSv
              obtain ⟨hvU2, _, hvW''⟩ := Finset.mem_filter.mp hvW
              have hst := hTstep v hvU2 hvW'' Sv hSv hvSv
              constructor
              · intro ho
                obtain ⟨u, hue, _, Su, hSu, huSu, hord⟩ := hst.1 ho
                exact ⟨u, hue, Su, hSu, huSu, hord⟩
              · intro ho u hue
                have huB : u ∉ B := G.arena.edges_subset_compl_attr_of_owner false W'_A
                  (Finset.mem_sdiff.mp hvU2).2 ho u hue
                exact hst.2 ho u hue (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huB⟩)
      · -- Case 2: Odd top priority `d = 2m + 1 ≥ 1`, `h = m + 1`, `((d - 1) + 1) / 2 = m`.
        have hh_prev : ((d - 1) + 1) / 2 = m := by omega
        let A : Finset V := G.arena.attr false D
        let U : Finset V := Finset.univ \ A
        have hU_closed : ∀ v ∈ U, ∃ u ∈ G.arena.edges v, u ∈ U := by
          intro v hv
          obtain ⟨u, hu, huA⟩ := G.arena.exists_edge_compl_attr false D (Finset.mem_sdiff.mp hv).2
          exact ⟨u, hu, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huA⟩⟩
        have hU_prio : ∀ v ∈ U, G.prio v ≤ d - 1 := by
          intro v hv
          have hvA := (Finset.mem_sdiff.mp hv).2
          have hvD : v ∉ D := fun hD ↦ hvA (G.arena.subset_attr false D hD)
          have hle : G.prio v ≤ d := hd ▸ G.prio_le v
          have hne : G.prio v ≠ d := fun hEq ↦ hvD (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hEq⟩)
          omega
        let G' := G.restrict U hU_closed (d - 1) hU_prio
        obtain ⟨W'_E, τ', hτ'_val, hτ'_win, hT'_ex⟩ :=
          ih_d (d - 1) (by omega) (Fintype.card { v : V // v ∈ U }) G' rfl rfl
        let W'_E_V : Finset V := U.filter fun v ↦ ∃ hv : v ∈ U, ⟨v, hv⟩ ∈ W'_E
        by_cases hWE_empty : W'_E_V = ∅
        · -- Subcase 2a: `W'_E = ∅`, Adam wins ALL of `V`.
          have hnone_U : ∀ v (hv : v ∈ U), ⟨v, hv⟩ ∉ W'_E := by
            intro v hv hmem
            have : v ∈ W'_E_V := Finset.mem_filter.mpr ⟨hv, ⟨hv, hmem⟩⟩
            rw [hWE_empty] at this; exact Finset.notMem_empty v this
          let τ : V → V := fun v ↦
            if hU : v ∈ U then (τ' ⟨v, hU⟩).1
            else if v ∈ D then (G.arena.nonempty_edges v).choose
            else G.arena.attrStrat false D v
          have hτ_val : ∀ v, G.arena.isEve v = false → τ v ∈ G.arena.edges v := by
            intro v ho
            simp only [τ]
            split_ifs with hU _
            · exact (G.arena.mem_restrict_edges U hU_closed _ _).mp (hτ'_val ⟨v, hU⟩ ho)
            · exact (G.arena.nonempty_edges v).choose_spec
            · exact G.arena.attrStrat_mem_edges false D v
          refine ⟨∅, τ, hτ_val, ?_, fun hne ↦ False.elim (Finset.not_nonempty_empty hne)⟩
          intro v _
          refine ⟨hτ_val, fun π hplay hfol hsat ↦ ?_⟩
          by_cases hinfD : ∃ᶠ k in atTop, π k ∈ D
          · obtain ⟨pmax, hp_ev, hpf, hpb⟩ := hsat
            have hfreq_d : ∃ᶠ k in atTop, G.prio (π k) = d :=
              hinfD.mono fun k hk ↦ (Finset.mem_filter.mp hk).2
            have hbdd_d : ∀ᶠ k in atTop, G.prio (π k) ≤ d :=
              Eventually.of_forall fun k ↦ hd ▸ G.prio_le (π k)
            have heq_d : pmax = d := eq_of_max_infOcc hpf hpb hfreq_d hbdd_d
            rw [heq_d] at hp_ev
            exact hdev (Nat.even_iff.mp hp_ev)
          · rw [Filter.not_frequently] at hinfD
            obtain ⟨N, hN⟩ := eventually_atTop.mp hinfD
            have hall_U : ∀ k ≥ N, π k ∈ U := by
              intro k hk
              by_contra hnotU
              have hkA : π k ∈ A := by
                by_contra hnotA; exact hnotU (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotA⟩)
              have hfol_attr : ∀ j, π j ∈ A → π j ∉ D → G.arena.isEve (π j) = false →
                  π (j + 1) = G.arena.attrStrat false D (π j) := by
                intro j hjA hjD ho
                have hjNotU : π j ∉ U := fun h1 ↦ (Finset.mem_sdiff.mp h1).2 hjA
                have hs := hfol j ho
                simp only [τ, dite_eq_right hjNotU, ite_eq_right hjD] at hs
                exact hs
              obtain ⟨m', hm'D, _⟩ := G.arena.attrStrat_reaches false D hplay.2 hfol_attr hkA
              exact hN (k + m') (by omega) hm'D
            let π' : ℕ → { x : V // x ∈ U } := fun j ↦ ⟨π (N + j), hall_U (N + j) (by omega)⟩
            have hp' : G'.arena.IsPlayFrom ⟨π N, hall_U N le_rfl⟩ π' :=
              ⟨rfl, fun j ↦ (G.arena.mem_restrict_edges U hU_closed _ _).mpr
                (by simpa [add_assoc] using hplay.2 (N + j))⟩
            have hf' : ∀ j, G'.arena.isEve (π' j) = false → π' (j + 1) = τ' (π' j) := by
              intro j ho
              apply Subtype.ext
              have hs := hfol (N + j) ho
              simp only [τ, dite_eq_left (hall_U (N + j) (by omega))] at hs
              simpa [π', add_assoc] using hs
            exact (hτ'_win ⟨π N, hall_U N le_rfl⟩ (hnone_U (π N) (hall_U N le_rfl))).2 π' hp' hf'
              ((satisfiesParity_shift N).mpr hsat)
        · -- Subcase 2b: `W'_E_V.Nonempty`. Let `B = attr true W'_E_V`, recurse on `G'' = G \ B`.
          have hWE_ne : W'_E_V.Nonempty := Finset.nonempty_iff_ne_empty.mpr hWE_empty
          let B : Finset V := G.arena.attr true W'_E_V
          have hB_ne : B.Nonempty := hWE_ne.mono (G.arena.subset_attr true W'_E_V)
          let U2 : Finset V := Finset.univ \ B
          have hU2_card : Fintype.card { v : V // v ∈ U2 } < n := by
            rw [Fintype.card_coe, Finset.card_sdiff, Finset.card_univ, Finset.inter_univ, hn]
            have hpos := hB_ne.card_pos
            have hle : B.card ≤ n := hn ▸ Finset.card_le_univ B
            omega
          have hU2_closed : ∀ v ∈ U2, ∃ u ∈ G.arena.edges v, u ∈ U2 := by
            intro v hv
            obtain ⟨u, hu, huB⟩ :=
              G.arena.exists_edge_compl_attr true W'_E_V (Finset.mem_sdiff.mp hv).2
            exact ⟨u, hu, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huB⟩⟩
          let G'' := G.restrict U2 hU2_closed d fun v _ ↦ hd ▸ G.prio_le v
          obtain ⟨W''_E, τ'', hτ''_val, hτ''_win, hT''_ex⟩ := ih_n _ hU2_card G'' rfl rfl
          let W''_E_V : Finset V := U2.filter fun v ↦ ∃ hv : v ∈ U2, ⟨v, hv⟩ ∈ W''_E
          let W_E : Finset V := B ∪ W''_E_V
          let τ : V → V := fun v ↦
            if hU2 : v ∈ U2 then (τ'' ⟨v, hU2⟩).1
            else (G.arena.nonempty_edges v).choose
          have hτ_val : ∀ v, G.arena.isEve v = false → τ v ∈ G.arena.edges v := by
            intro v ho
            simp only [τ]
            split_ifs with hU2
            · exact (G.arena.mem_restrict_edges U2 hU2_closed _ _).mp (hτ''_val ⟨v, hU2⟩ ho)
            · exact (G.arena.nonempty_edges v).choose_spec
          refine ⟨W_E, τ, hτ_val, ?_, ?_⟩
          · intro v hvNot
            have hvNotB : v ∉ B := fun hB ↦ hvNot (Finset.mem_union_left _ hB)
            have hvU2 : v ∈ U2 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvNotB⟩
            have hvNot'' : ⟨v, hvU2⟩ ∉ W''_E := fun hmem ↦
              hvNot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvU2, ⟨hvU2, hmem⟩⟩))
            refine ⟨hτ_val, fun π hplay hfol ↦ ?_⟩
            have hstay : ∀ k, π k ∈ U2 := by
              intro k; induction k with
              | zero => rwa [hplay.1]
              | succ k ih =>
                by_cases ho : G.arena.isEve (π k) = true
                · have hnotB := G.arena.edges_subset_compl_attr_of_owner true W'_E_V
                    (Finset.mem_sdiff.mp ih).2 ho (π (k + 1)) (hplay.2 k)
                  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotB⟩
                · rw [hfol k (Bool.eq_false_iff.mpr ho)]
                  simp only [τ, dite_eq_left ih]
                  exact (τ'' ⟨π k, ih⟩).2
            let π'' : ℕ → { x : V // x ∈ U2 } := fun k ↦ ⟨π k, hstay k⟩
            have hp'' : G''.arena.IsPlayFrom ⟨v, hvU2⟩ π'' :=
              ⟨Subtype.ext hplay.1, fun k ↦
                (G.arena.mem_restrict_edges U2 hU2_closed _ _).mpr (hplay.2 k)⟩
            have hf'' : ∀ k, G''.arena.isEve (π'' k) = false → π'' (k + 1) = τ'' (π'' k) := by
              intro k ho
              apply Subtype.ext
              have hs := hfol k ho
              simp only [τ, dite_eq_left (hstay k)] at hs
              exact hs
            exact (hτ''_win ⟨v, hvU2⟩ hvNot'').2 π'' hp'' hf''
          · intro _
            obtain ⟨v0, hv0⟩ := hWE_ne
            obtain ⟨hv0U, _, hv0W'⟩ := Finset.mem_filter.mp hv0
            obtain ⟨T', hT'⟩ := hT'_ex ⟨⟨v0, hv0U⟩, hv0W'⟩
            rw [hh_prev] at hT'
            obtain ⟨T_W', hTW'_u, hTW'_sub, hTW'_pw, hTW'_cov, hTW'_step⟩ := lift_progressTree hT'
            have hTW'_cov' : ∀ v, v ∈ W'_E_V ↔ ∃ S ∈ T_W'.leaves, v ∈ S := fun v ↦ by
              rw [← hTW'_cov v]; simp [W'_E_V]
            have hTW'_sub_WE : ∀ S ∈ T_W'.leaves, S ⊆ W'_E_V := fun S hS x hx ↦
              (hTW'_cov' x).mpr ⟨S, hS, hx⟩
            let rs_pos : List ℕ := (List.range n).map (· + 1)
            have hrs_nd : rs_pos.Nodup := List.nodup_range.map (fun _ _ h ↦ by omega)
            let bLayers := attrLayerTrees G.arena W'_E_V m rs_pos
            have hbSpec := attrLayerTrees_spec G.arena W'_E_V m rs_pos hrs_nd
            have hrank_le : ∀ v ∈ B, G.arena.attrRank true W'_E_V v ≤ n := fun v _ ↦ by
              have : G.arena.attrRank true W'_E_V v ≤ Fintype.card V := Nat.find_min' _ (Or.inr rfl)
              omega
            have hW2_sub : ∃ w2Ch : List (PTree (Finset V)),
                (∀ c ∈ w2Ch, c.IsUniform m) ∧
                (∀ S ∈ w2Ch.flatMap PTree.leaves, S.Nonempty ∧ S ⊆ W''_E_V) ∧
                (w2Ch.flatMap PTree.leaves).Pairwise Disjoint ∧
                (∀ v, v ∈ W''_E_V ↔ ∃ S ∈ w2Ch.flatMap PTree.leaves, v ∈ S) ∧
                (∀ v ∈ W''_E_V, ∀ Sv ∈ w2Ch.flatMap PTree.leaves, v ∈ Sv →
                  (G.arena.isEve v = true →
                    ∃ u ∈ G.arena.edges v, u ∈ U2 ∧ ∃ Su ∈ w2Ch.flatMap PTree.leaves, u ∈ Su ∧
                      if G.prio v % 2 = 0 then (PTree.node w2Ch).WeakLeftOf (h - G.prio v / 2) Su Sv
                      else (PTree.node w2Ch).LeftOf (h - G.prio v / 2) Su Sv) ∧
                  (G.arena.isEve v = false →
                    ∀ u ∈ G.arena.edges v, u ∈ U2 → ∃ Su ∈ w2Ch.flatMap PTree.leaves, u ∈ Su ∧
                      if G.prio v % 2 = 0 then (PTree.node w2Ch).WeakLeftOf (h - G.prio v / 2) Su Sv
                      else (PTree.node w2Ch).LeftOf (h - G.prio v / 2) Su Sv)) := by
              by_cases hW2ne : W''_E_V.Nonempty
              · obtain ⟨w0, hw0⟩ := hW2ne
                obtain ⟨hw0U2, _, hw0W''⟩ := Finset.mem_filter.mp hw0
                obtain ⟨T'', hT''⟩ := hT''_ex ⟨⟨w0, hw0U2⟩, hw0W''⟩
                obtain ⟨T2, hT2_u, hT2_sub, hT2_pw, hT2_cov, hT2_step⟩ := lift_progressTree hT''
                change T2.IsUniform h at hT2_u
                cases hT2_eq : T2 with
                | leaf _ => rw [hT2_eq, ← hm1] at hT2_u; exact False.elim hT2_u
                | node cs =>
                  rw [hT2_eq] at hT2_u hT2_sub hT2_pw hT2_cov hT2_step
                  rw [← hm1] at hT2_u
                  have hcov2 : ∀ v, v ∈ W''_E_V ↔ ∃ S ∈ cs.flatMap PTree.leaves, v ∈ S := fun v ↦ by
                    have := hT2_cov v
                    simp only [PTree.leaves_node] at this
                    rw [← this]; simp [W''_E_V]
                  refine ⟨cs, hT2_u.2, fun S hS ↦ ⟨(hT2_sub S (by simpa using hS)).1,
                    fun x hx ↦ (hcov2 x).mpr ⟨S, hS, hx⟩⟩,
                    by simpa using hT2_pw, hcov2, ?_⟩
                  intro v hv Sv hSv hvSv
                  obtain ⟨hvU2, _, hvW''⟩ := Finset.mem_filter.mp hv
                  have hst := hT2_step v hvU2 hvW'' Sv (by simpa using hSv) hvSv
                  constructor
                  · intro ho
                    obtain ⟨u, hue, huU2, Su, hSu, huSu, hord⟩ := hst.1 ho
                    exact ⟨u, hue, huU2, Su, by simpa using hSu, huSu, hord⟩
                  · intro ho u hue huU2
                    obtain ⟨Su, hSu, huSu, hord⟩ := hst.2 ho u hue huU2
                    exact ⟨Su, by simpa using hSu, huSu, hord⟩
              · rw [Finset.not_nonempty_iff_eq_empty] at hW2ne
                exact ⟨[], by simp, by simp, by simp, by simp [hW2ne],
                  fun v hv ↦ by simp [hW2ne] at hv⟩
            obtain ⟨w2Ch, hw2_u, hw2_sub, hw2_pw, hw2_cov, hw2_step⟩ := hW2_sub
            let T : PTree (Finset V) := PTree.node (T_W' :: (bLayers ++ w2Ch))
            have hT_leaves : T.leaves =
                T_W'.leaves ++ bLayers.flatMap PTree.leaves ++ w2Ch.flatMap PTree.leaves := by
              simp [T, List.flatMap_append, List.append_assoc]
            have hdisj_W'_b : ∀ S₁ ∈ T_W'.leaves, ∀ S₂ ∈ bLayers.flatMap PTree.leaves,
                Disjoint S₁ S₂ := by
              intro S₁ hS₁ S₂ hS₂
              obtain ⟨_, r, hr, rfl⟩ := hbSpec.2.1 S₂ hS₂
              simp only [rs_pos, List.mem_map, List.mem_range] at hr
              obtain ⟨r0, _, rfl⟩ := hr
              rw [Finset.disjoint_left]
              intro x hx1 hx2
              have hxW' : x ∈ W'_E_V := hTW'_sub_WE S₁ hS₁ hx1
              have h0 : G.arena.attrRank true W'_E_V x = 0 :=
                (G.arena.attrRank_eq_zero_iff true W'_E_V (Finset.mem_filter.mp hx2).1).mpr hxW'
              have hEq := (Finset.mem_filter.mp hx2).2
              omega
            have hdisj_B_W2 : ∀ S₁ S₂, S₁ ⊆ B → S₂ ∈ w2Ch.flatMap PTree.leaves →
                Disjoint S₁ S₂ := by
              intro S₁ S₂ h1 h2
              rw [Finset.disjoint_left]
              intro x hx1 hx2
              have hxU2 : x ∈ U2 := (Finset.mem_filter.mp ((hw2_sub S₂ h2).2 hx2)).1
              exact (Finset.mem_sdiff.mp hxU2).2 (h1 hx1)
            refine ⟨T, ?_, ?_, ?_, ?_, ?_⟩
            · change T.IsUniform h
              rw [← hm1]
              refine ⟨List.cons_ne_nil _ _, fun c hc ↦ ?_⟩
              rcases List.mem_cons.mp hc with rfl | hc'
              · exact hTW'_u
              · exact (List.mem_append.mp hc').elim (hbSpec.1 c) (hw2_u c)
            · intro S hS
              rw [hT_leaves, List.mem_append, List.mem_append] at hS
              rcases hS with (h1 | h2) | h3
              · exact (hTW'_sub S h1).1
              · exact (hbSpec.2.1 S h2).1
              · exact (hw2_sub S h3).1
            · rw [hT_leaves, List.pairwise_append, List.pairwise_append]
              refine ⟨⟨hTW'_pw, hbSpec.2.2.1, hdisj_W'_b⟩, hw2_pw, fun S₁ hS₁ S₂ hS₂ ↦ ?_⟩
              rcases List.mem_append.mp hS₁ with h1 | h2
              · exact hdisj_B_W2 S₁ S₂
                  ((hTW'_sub_WE S₁ h1).trans (G.arena.subset_attr true W'_E_V)) hS₂
              · obtain ⟨_, r, _, rfl⟩ := hbSpec.2.1 S₁ h2
                exact hdisj_B_W2 _ S₂ (Finset.filter_subset _ _) hS₂
            · intro v
              rw [hT_leaves]
              simp only [W_E, Finset.mem_union, List.mem_append]
              constructor
              · rintro (hvB | hvW2)
                · by_cases hvW' : v ∈ W'_E_V
                  · obtain ⟨S, hS, hvS⟩ := (hTW'_cov' v).mp hvW'
                    exact ⟨S, Or.inl (Or.inl hS), hvS⟩
                  · have hr_pos : 0 < G.arena.attrRank true W'_E_V v := Nat.pos_of_ne_zero fun h0 ↦
                      hvW' ((G.arena.attrRank_eq_zero_iff true W'_E_V hvB).mp h0)
                    have hr_mem : G.arena.attrRank true W'_E_V v ∈ rs_pos := by
                      simp only [rs_pos, List.mem_map, List.mem_range]
                      have := hrank_le v hvB
                      exact ⟨G.arena.attrRank true W'_E_V v - 1, by omega, by omega⟩
                    exact ⟨_, Or.inl (Or.inr (hbSpec.2.2.2.1 v hvB hr_mem)),
                      Finset.mem_filter.mpr ⟨hvB, rfl⟩⟩
                · obtain ⟨S, hS, hvS⟩ := (hw2_cov v).mp hvW2
                  exact ⟨S, Or.inr hS, hvS⟩
              · rintro ⟨S, (h1 | h2) | h3, hvS⟩
                · exact Or.inl (G.arena.subset_attr true W'_E_V (hTW'_sub_WE S h1 hvS))
                · obtain ⟨_, r, _, rfl⟩ := hbSpec.2.1 S h2
                  exact Or.inl (Finset.mem_filter.mp hvS).1
                · exact Or.inr ((hw2_sub S h3).2 hvS)
            · intro v _ Sv hSv hvSv
              have hk_pos_any : 1 ≤ h - G.prio v / 2 := by
                have := hd ▸ G.prio_le v; omega
              have hT_bStep : ∀ {u r₂}, u ∈ B → v ∈ B →
                  G.arena.attrRank true W'_E_V u < r₂ → r₂ = G.arena.attrRank true W'_E_V v →
                  Sv = B.filter (fun x ↦ G.arena.attrRank true W'_E_V x = r₂) →
                  ∃ Su ∈ T.leaves, u ∈ Su ∧
                    if G.prio v % 2 = 0 then T.WeakLeftOf (h - G.prio v / 2) Su Sv
                    else T.LeftOf (h - G.prio v / 2) Su Sv := by
                intro u r₂ huB hvB hlt hr₂ hSv_eq
                by_cases huW' : u ∈ W'_E_V
                · obtain ⟨Su, hSu, huSu⟩ := (hTW'_cov' u).mp huW'
                  have hr2_mem : r₂ ∈ rs_pos := by
                    simp only [rs_pos, List.mem_map, List.mem_range]
                    have := hrank_le v hvB
                    exact ⟨r₂ - 1, by omega, by omega⟩
                  have hSv_b : Sv ∈ bLayers.flatMap PTree.leaves := by
                    rw [hSv_eq, hr₂]
                    exact hbSpec.2.2.2.1 v hvB (hr₂ ▸ hr2_mem)
                  obtain ⟨c2, hc2, hSv_c2⟩ := List.mem_flatMap.mp hSv_b
                  obtain ⟨b1, b2, hb_eq⟩ := List.append_of_mem hc2
                  have hL1 : T.LeftOf 1 Su Sv := Or.inl ⟨[], T_W', b1, c2, b2 ++ w2Ch, by
                    rw [hb_eq]; simp [List.append_assoc], hSu, hSv_c2⟩
                  have hLk := pTree_leftOf_mono le_rfl hk_pos_any hL1
                  refine ⟨Su, hT_leaves ▸ List.mem_append_left _ (List.mem_append_left _ hSu),
                    huSu, ?_⟩
                  split_ifs
                  · exact PTree.weakLeftOf_of_leftOf hLk
                  · exact hLk
                · have hr1_pos : 0 < G.arena.attrRank true W'_E_V u := Nat.pos_of_ne_zero fun h0 ↦
                    huW' ((G.arena.attrRank_eq_zero_iff true W'_E_V huB).mp h0)
                  let r₁ := G.arena.attrRank true W'_E_V u
                  let Su := B.filter fun x ↦ G.arena.attrRank true W'_E_V x = r₁
                  have hr1_mem : r₁ ∈ rs_pos := by
                    simp only [rs_pos, List.mem_map, List.mem_range]
                    have := hrank_le u huB
                    exact ⟨r₁ - 1, by omega, by omega⟩
                  have hSu_b : Su ∈ bLayers.flatMap PTree.leaves := hbSpec.2.2.2.1 u huB hr1_mem
                  have hrs_split : ∃ rs₁ rs₂ rs₃, rs_pos = rs₁ ++ r₁ :: (rs₂ ++ r₂ :: rs₃) := by
                    have hr2_le : r₂ ≤ n := hr₂ ▸ hrank_le v hvB
                    obtain ⟨a1, a2, a3, haeq⟩ :=
                      list_range_split_of_lt (n := n) (r₁ := r₁ - 1) (r₂ := r₂ - 1)
                        (by omega) (by omega)
                    refine ⟨a1.map (· + 1), a2.map (· + 1), a3.map (· + 1), ?_⟩
                    have hmap_eq := congrArg (List.map (· + 1)) haeq
                    simp only [List.map_append, List.map_cons] at hmap_eq
                    have h1 : r₁ - 1 + 1 = r₁ := by omega
                    have h2 : r₂ - 1 + 1 = r₂ := by omega
                    rwa [h1, h2] at hmap_eq
                  obtain ⟨cs₁, c₁, cs₂, c₂, cs₃, hdec, hSu_c1, hSv_c2⟩ :=
                    hbSpec.2.2.2.2 r₁ r₂ hrs_split ⟨u, Finset.mem_filter.mpr ⟨huB, rfl⟩⟩
                      ⟨v, Finset.mem_filter.mpr ⟨hvB, hr₂.symm⟩⟩
                  have hL1 : T.LeftOf 1 Su Sv := by
                    rw [hSv_eq]
                    exact Or.inl ⟨T_W' :: cs₁, c₁, cs₂, c₂, cs₃ ++ w2Ch, by
                      change T_W' :: (attrLayerTrees G.arena W'_E_V m rs_pos ++ w2Ch) = _
                      rw [hdec]; simp [List.append_assoc], hSu_c1, hSv_c2⟩
                  have hLk := pTree_leftOf_mono le_rfl hk_pos_any hL1
                  refine ⟨Su, hT_leaves ▸ List.mem_append_left _ (List.mem_append_right _ hSu_b),
                    Finset.mem_filter.mpr ⟨huB, rfl⟩, ?_⟩
                  split_ifs
                  · exact PTree.weakLeftOf_of_leftOf hLk
                  · exact hLk
              rw [hT_leaves, List.mem_append, List.mem_append] at hSv
              rcases hSv with (hSvW' | hSvB) | hSvW2
              · have hvW' : v ∈ W'_E_V := hTW'_sub_WE Sv hSvW' hvSv
                obtain ⟨hvU, _, hvW'sub⟩ := Finset.mem_filter.mp hvW'
                have hst := hTW'_step v hvU hvW'sub Sv hSvW' hvSv
                have hprio_v : G.prio v ≤ d - 1 := hU_prio v hvU
                have hk_succ : h - G.prio v / 2 = (m - G.prio v / 2) + 1 := by omega
                constructor
                · intro ho
                  obtain ⟨u, hue, _, Su, hSu, huSu, hord⟩ := hst.1 ho
                  refine ⟨u, hue, Su,
                    hT_leaves ▸ List.mem_append_left _ (List.mem_append_left _ hSu), huSu, ?_⟩
                  rw [hk_succ]
                  split_ifs at hord ⊢
                  · exact Or.inr ⟨T_W', List.mem_cons_self, hord⟩
                  · exact Or.inr ⟨T_W', List.mem_cons_self, hord⟩
                · intro ho u hue
                  have huA : u ∉ A := G.arena.edges_subset_compl_attr_of_owner false D
                    (Finset.mem_sdiff.mp hvU).2 ho u hue
                  have huU : u ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huA⟩
                  obtain ⟨Su, hSu, huSu, hord⟩ := hst.2 ho u hue huU
                  refine ⟨Su, hT_leaves ▸ List.mem_append_left _ (List.mem_append_left _ hSu),
                    huSu, ?_⟩
                  rw [hk_succ]
                  split_ifs at hord ⊢
                  · exact Or.inr ⟨T_W', List.mem_cons_self, hord⟩
                  · exact Or.inr ⟨T_W', List.mem_cons_self, hord⟩
              · obtain ⟨_, r, hr, rfl⟩ := hbSpec.2.1 Sv hSvB
                have hvB : v ∈ B := (Finset.mem_filter.mp hvSv).1
                have hvr : G.arena.attrRank true W'_E_V v = r := (Finset.mem_filter.mp hvSv).2
                simp only [rs_pos, List.mem_map, List.mem_range] at hr
                obtain ⟨r0, _, rfl⟩ := hr
                have hvNotW' : v ∉ W'_E_V := fun hmem ↦ by
                  have := (G.arena.attrRank_eq_zero_iff true W'_E_V hvB).mpr hmem
                  omega
                constructor
                · intro ho
                  obtain ⟨u, hue, huB, hlt⟩ := (G.arena.attrRank_step true W'_E_V hvB hvNotW').1 ho
                  exact ⟨u, hue, hT_bStep huB hvB (hvr ▸ hlt) hvr.symm rfl⟩
                · intro ho u hue
                  obtain ⟨huB, hlt⟩ := (G.arena.attrRank_step true W'_E_V hvB hvNotW').2
                    (by simp [ho]) u hue
                  exact hT_bStep huB hvB (hvr ▸ hlt) hvr.symm rfl
              · have hvW2 : v ∈ W''_E_V := (hw2_sub Sv hSvW2).2 hvSv
                have hst := hw2_step v hvW2 Sv hSvW2 hvSv
                have hT_eq : T = PTree.node ((T_W' :: bLayers) ++ w2Ch) := rfl
                constructor
                · intro ho
                  obtain ⟨u, hue, _, Su, hSu, huSu, hord⟩ := hst.1 ho
                  refine ⟨u, hue, Su, hT_leaves ▸ List.mem_append_right _ hSu, huSu, ?_⟩
                  rw [hT_eq]
                  split_ifs at hord ⊢
                  · exact pTree_node_prepend_weakLeftOf hord
                  · exact pTree_node_prepend_leftOf hord
                · intro ho u hue
                  by_cases huU2 : u ∈ U2
                  · obtain ⟨Su, hSu, huSu, hord⟩ := hst.2 ho u hue huU2
                    refine ⟨Su, hT_leaves ▸ List.mem_append_right _ hSu, huSu, ?_⟩
                    rw [hT_eq]
                    split_ifs at hord ⊢
                    · exact pTree_node_prepend_weakLeftOf hord
                    · exact pTree_node_prepend_leftOf hord
                  · have huB : u ∈ B := by
                      by_contra hnot; exact huU2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnot⟩)
                    obtain ⟨cw, hcw, hSv_cw⟩ := List.mem_flatMap.mp hSvW2
                    obtain ⟨w1, w2, hw_eq⟩ := List.append_of_mem hcw
                    by_cases huW' : u ∈ W'_E_V
                    · obtain ⟨Su, hSu, huSu⟩ := (hTW'_cov' u).mp huW'
                      have hL1 : T.LeftOf 1 Su Sv := Or.inl ⟨[], T_W', bLayers ++ w1, cw, w2, by
                        rw [hw_eq]; simp [List.append_assoc], hSu, hSv_cw⟩
                      have hLk := pTree_leftOf_mono le_rfl hk_pos_any hL1
                      refine ⟨Su, hT_leaves ▸ List.mem_append_left _ (List.mem_append_left _ hSu),
                        huSu, ?_⟩
                      split_ifs
                      · exact PTree.weakLeftOf_of_leftOf hLk
                      · exact hLk
                    · have hr_pos : 0 < G.arena.attrRank true W'_E_V u :=
                        Nat.pos_of_ne_zero fun h0 ↦
                          huW' ((G.arena.attrRank_eq_zero_iff true W'_E_V huB).mp h0)
                      have hr_mem : G.arena.attrRank true W'_E_V u ∈ rs_pos := by
                        simp only [rs_pos, List.mem_map, List.mem_range]
                        have := hrank_le u huB
                        exact ⟨G.arena.attrRank true W'_E_V u - 1, by omega, by omega⟩
                      let Su := B.filter fun x ↦
                        G.arena.attrRank true W'_E_V x = G.arena.attrRank true W'_E_V u
                      have hSu_b : Su ∈ bLayers.flatMap PTree.leaves :=
                        hbSpec.2.2.2.1 u huB hr_mem
                      obtain ⟨cb, hcb, hSu_cb⟩ := List.mem_flatMap.mp hSu_b
                      obtain ⟨b1, b2, hb_eq⟩ := List.append_of_mem hcb
                      have hL1 : T.LeftOf 1 Su Sv := Or.inl ⟨T_W' :: b1, cb, b2 ++ w1, cw, w2, by
                        rw [hb_eq, hw_eq]; simp [List.append_assoc], hSu_cb, hSv_cw⟩
                      have hLk := pTree_leftOf_mono le_rfl hk_pos_any hL1
                      refine ⟨Su,
                        hT_leaves ▸ List.mem_append_left _ (List.mem_append_right _ hSu_b),
                        Finset.mem_filter.mpr ⟨huB, rfl⟩, ?_⟩
                      split_ifs
                      · exact PTree.weakLeftOf_of_leftOf hLk
                      · exact hLk

/-- **Exact Fixed-Point Characterization of Vertex-Priority Parity Games:**
Setting `h = (G.maxPrio + 1) / 2`, `b = Nat.log 2 (Fintype.card V)`, and
`R = Fintype.card V * (utList h b).length`, the `R`-th iterate of `vLiftAll` from `minUTree h b`
assigns a finite leaf to `v` if and only if Eve wins `G` from `v`. -/
theorem vLiftAll_iter_ne_none_iff_eveWinsFrom (G : VParityGame V) (v : V) :
    let h := (G.maxPrio + 1) / 2
    let b := Nat.log 2 (Fintype.card V)
    let R := Fintype.card V * (utList h b).length
    (G.vLiftAll h b)^[R] (fun _ ↦ some (minUTree h b)) v ≠ none ↔ G.EveWinsFrom v := by
  intro h b R
  obtain ⟨hval, _, hleast, hfix⟩ := G.vLiftAll_iter_converges h b
  let μR := (G.vLiftAll h b)^[R] (fun _ ↦ some (minUTree h b))
  constructor
  · intro hne
    have hpm : G.IsProgressMeasure h b μR := by
      refine ⟨hval R, fun w ↦ (G.utOptLe_vLiftAll_iff (hval R) (hval R) w).mp ?_⟩
      rw [hfix]; exact utOptLe_refl _
    exact eveWinsFrom_of_pos (isProgressMeasure_sound hpm hne)
  · intro heve
    obtain ⟨W_Eve, τ, _, hτ_win, hT_ex⟩ :=
      vParityGame_zielonka_progress G.maxPrio (Fintype.card V) G rfl rfl
    have hvW : v ∈ W_Eve := by
      by_contra hnot
      exact not_eveWinsFrom_of_adamWinsPosWith (hτ_win v hnot) heve
    obtain ⟨T, hT⟩ := hT_ex ⟨v, hvW⟩
    have hlt : T.numLeaves < 2 ^ (b + 1) := by
      have h1 := pTree_numLeaves_le_card hT.2.1 hT.2.2.1 hT.2.2.2.1
      have h2 : W_Eve.card ≤ Fintype.card V := Finset.card_le_univ W_Eve
      have h3 : Fintype.card V < 2 ^ (b + 1) :=
        Nat.lt_pow_succ_log_self (by decide) (Fintype.card V)
      omega
    obtain ⟨ν, hν_pm, hν_iff⟩ := progressMeasure_of_isProgressTree hT hlt
    have hle : utOptLe (μR v) (ν v) := hleast ν hν_pm R v
    intro hnone
    change μR v = none at hnone
    rw [hnone] at hle
    cases hνv : ν v with
    | none => exact (hν_iff v).mpr hvW hνv
    | some _ => rw [hνv] at hle; exact hle

end VParityGame

end Papers.arxiv_2310_13498
