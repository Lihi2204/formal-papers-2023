module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas Hahn, Michalis Xefteris, "The
   Covering Canadian Traveller Problem Revisited", arXiv:2304.14319,
   https://arxiv.org/abs/2304.14319. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14319.Defs
import Mathlib.Tactic.Linarith

/-!
# Algorithm 2 (`ShortCut`) for `k`-CCTP

This module formalizes Algorithm 2 (`ShortCut`) from Section 4 of Niklas Hahn and Michalis
Xefteris, *The Covering Canadian Traveller Problem Revisited* (`arXiv:2304.14319`), together with
shared walk-length helpers (`walkLength_concat`, `walkLength_copy`), its cost bound
(`walkLength_shortCutWalk_le`), coverage invariant (`mem_shortCutWalk_of_not_mem_unvisited`),
unvisited-set cardinality bound (`card_shortCutUnvisited_le`, holding even for `k ≥ n - 1` per the
Remark after Algorithm 3), and online causality lemmas.
-/

public section

namespace Papers.arxiv_2304_14319

open SimpleGraph

/-! ### Walk helpers -/

/-- Support of an appended walk written via `dropLast`. -/
theorem support_append_eq_dropLast_append {V : Type*} {G : SimpleGraph V}
    {a b c : V} (p : G.Walk a b) (q : G.Walk b c) :
    (p.append q).support = p.support.dropLast ++ q.support := by
  rw [Walk.support_append]
  have hne1 := Walk.support_ne_nil p
  have hne2 := Walk.support_ne_nil q
  have hlast : p.support.getLast hne1 = b := Walk.getLast_support p
  have hhead : q.support.head hne2 = b := Walk.head_support q
  conv_lhs => rw [← List.dropLast_append_getLast hne1, List.append_assoc, hlast]
  conv_rhs => rw [← List.cons_head_tail hne2, hhead]
  rfl

/-- Appending a single edge adds its weight to `walkLength`. -/
theorem walkLength_concat {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ℝ)
    {u v x : V} (p : G.Walk u v) (h : G.Adj v x) :
    walkLength w (p.concat h) = walkLength w p + w s(v, x) := by
  rw [Walk.concat_eq_append, walkLength_append, walkLength_toWalk]

/-- Copying a walk along endpoint equalities preserves `walkLength`. -/
theorem walkLength_copy {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ℝ)
    {u v u' v' : V} (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    walkLength w (p.copy hu hv) = walkLength w p := by
  simp [walkLength]

/-! ### Algorithm 2: `ShortCut` -/

/-- Forward pass of Algorithm 2 (`ShortCut`): starting from current vertex `cur` with accumulated
walk `w`, attempts to follow the remaining tour vertices `rest` in order, skipping any vertex
whose edge from `cur` is blocked and recording `(cur, skipped)` pairs. -/
noncomputable def shortCutScan {n : ℕ} (I : CCTPInstance (Fin n)) :
    (cur : Fin n) → I.unblockedGraph.Walk I.start cur → List (Fin n) →
    (Σ last : Fin n, I.unblockedGraph.Walk I.start last) × List (Fin n × Fin n)
  | cur, w, [] => (⟨cur, w⟩, [])
  | cur, w, v :: rest => by
    classical
    exact if h : I.unblockedGraph.Adj cur v then
      shortCutScan I v (w.concat h) rest
    else
      let res := shortCutScan I cur w rest
      (res.1, (cur, v) :: res.2)

theorem shortCutScan_nil {n : ℕ} (I : CCTPInstance (Fin n))
    (cur : Fin n) (w : I.unblockedGraph.Walk I.start cur) :
    shortCutScan I cur w [] = (⟨cur, w⟩, []) := by
  rfl

theorem shortCutScan_cons_of_adj {n : ℕ} (I : CCTPInstance (Fin n))
    (cur : Fin n) (w : I.unblockedGraph.Walk I.start cur) (v : Fin n) (rest : List (Fin n))
    (h : I.unblockedGraph.Adj cur v) :
    shortCutScan I cur w (v :: rest) = shortCutScan I v (w.concat h) rest := by
  conv_lhs => unfold shortCutScan
  exact dite_eq_left h

theorem shortCutScan_cons_of_not_adj {n : ℕ} (I : CCTPInstance (Fin n))
    (cur : Fin n) (w : I.unblockedGraph.Walk I.start cur) (v : Fin n) (rest : List (Fin n))
    (h : ¬ I.unblockedGraph.Adj cur v) :
    shortCutScan I cur w (v :: rest) =
      ((shortCutScan I cur w rest).1, (cur, v) :: (shortCutScan I cur w rest).2) := by
  conv_lhs => unfold shortCutScan
  exact dite_eq_right h

/-- The closed walk executed during `ShortCut` on tour `I.start :: tail`: follows the forward
shortcut walk and returns to `I.start` directly if unblocked, or by retracing the forward walk
backwards otherwise. -/
noncomputable def shortCutWalk {n : ℕ} (I : CCTPInstance (Fin n)) (tail : List (Fin n)) :
    I.unblockedGraph.Walk I.start I.start := by
  classical
  let res := (shortCutScan I I.start Walk.nil tail).1
  exact if h : I.unblockedGraph.Adj res.1 I.start then
    res.2.concat h
  else
    res.2.append res.2.reverse

theorem shortCutWalk_of_adj {n : ℕ} (I : CCTPInstance (Fin n)) (tail : List (Fin n))
    (h : I.unblockedGraph.Adj (shortCutScan I I.start Walk.nil tail).1.1 I.start) :
    shortCutWalk I tail = (shortCutScan I I.start Walk.nil tail).1.2.concat h := by
  unfold shortCutWalk
  exact dite_eq_left h

theorem shortCutWalk_of_not_adj {n : ℕ} (I : CCTPInstance (Fin n)) (tail : List (Fin n))
    (h : ¬ I.unblockedGraph.Adj (shortCutScan I I.start Walk.nil tail).1.1 I.start) :
    shortCutWalk I tail =
      (shortCutScan I I.start Walk.nil tail).1.2.append
        (shortCutScan I I.start Walk.nil tail).1.2.reverse := by
  unfold shortCutWalk
  exact dite_eq_right h

/-- The finset `U_s = U ∪ {s}` of vertices remaining unvisited after `ShortCut`, together with
the starting vertex `I.start`. -/
@[expose] noncomputable def shortCutUnvisited {n : ℕ} (I : CCTPInstance (Fin n))
    (tail : List (Fin n)) : Finset (Fin n) :=
  insert I.start ((shortCutScan I I.start Walk.nil tail).2.map Prod.snd).toFinset

theorem shortCutUnvisited_eq_insert {n : ℕ} (I : CCTPInstance (Fin n)) (tail : List (Fin n)) :
    shortCutUnvisited I tail =
      insert I.start ((shortCutScan I I.start Walk.nil tail).2.map Prod.snd).toFinset :=
  rfl

theorem start_mem_shortCutUnvisited {n : ℕ} (I : CCTPInstance (Fin n)) (tail : List (Fin n)) :
    I.start ∈ shortCutUnvisited I tail :=
  Finset.mem_insert_self _ _

private theorem shortCutScan_cost_bound {n : ℕ} (I : CCTPInstance (Fin n)) :
    ∀ (tail : List (Fin n)) (cur : Fin n) (w : I.unblockedGraph.Walk I.start cur),
      let res := (shortCutScan I cur w tail).1
      walkLength I.edgeWeight res.2 + I.metric.cost res.1 I.start ≤
        walkLength I.edgeWeight w +
          Cslib.Algorithms.Lean.TSP.walkCost I.metric.cost cur tail I.start
  | [], cur, w => by
    dsimp only
    rw [shortCutScan_nil]
    simp [Cslib.Algorithms.Lean.TSP.walkCost]
  | v :: rest, cur, w => by
    by_cases h : I.unblockedGraph.Adj cur v
    · dsimp only
      rw [shortCutScan_cons_of_adj I cur w v rest h]
      have ih := shortCutScan_cost_bound I rest v (w.concat h)
      dsimp only at ih
      rw [walkLength_concat, CCTPInstance.edgeWeight_mk] at ih
      simpa [Cslib.Algorithms.Lean.TSP.walkCost, add_assoc] using ih
    · dsimp only
      rw [shortCutScan_cons_of_not_adj I cur w v rest h]
      have ih := shortCutScan_cost_bound I rest cur w
      dsimp only at ih
      have hsub := walkCost_le_of_sublist I.metric (List.sublist_cons_self v rest) cur I.start
      linarith

/-- Cost bound for `ShortCut`: the closed shortcut walk costs at most twice the input TSP tour. -/
theorem walkLength_shortCutWalk_le {n : ℕ} (I : CCTPInstance (Fin n)) (tail : List (Fin n)) :
    walkLength I.edgeWeight (shortCutWalk I tail) ≤ 2 * tourCost I.metric (I.start :: tail) := by
  have hfwd := shortCutScan_cost_bound I tail I.start Walk.nil
  simp only [walkLength_nil, zero_add, ← tourCost_cons] at hfwd
  set res := (shortCutScan I I.start Walk.nil tail).1
  have hnonneg : 0 ≤ I.metric.cost res.1 I.start := I.metric.cost_nonneg _ _
  have htour : 0 ≤ tourCost I.metric (I.start :: tail) := tourCost_nonneg I.metric _
  by_cases h : I.unblockedGraph.Adj res.1 I.start
  · rw [shortCutWalk_of_adj I tail h, walkLength_concat, CCTPInstance.edgeWeight_mk]
    linarith
  · rw [shortCutWalk_of_not_adj I tail h, walkLength_append, walkLength_reverse]
    linarith

/-- Structural invariants of `shortCutScan` on a duplicate-free tour tail disjoint from `w`. -/
theorem shortCutScan_invariants {n : ℕ} (I : CCTPInstance (Fin n)) :
    ∀ (tail : List (Fin n)) (cur : Fin n) (w : I.unblockedGraph.Walk I.start cur),
      (∀ x ∈ w.support, x ∉ tail) → tail.Nodup →
      (∀ x ∈ w.support, x ∈ (shortCutScan I cur w tail).1.2.support) ∧
      (∀ x ∈ (shortCutScan I cur w tail).1.2.support, x ∈ w.support ∨ x ∈ tail) ∧
      (∀ x ∈ tail, x ∈ (shortCutScan I cur w tail).1.2.support ∨
        x ∈ (shortCutScan I cur w tail).2.map Prod.snd) ∧
      ((shortCutScan I cur w tail).2.map Prod.snd).Sublist tail ∧
      (∀ p ∈ (shortCutScan I cur w tail).2,
        p.1 ∈ (shortCutScan I cur w tail).1.2.support ∧
        p.2 ∉ (shortCutScan I cur w tail).1.2.support ∧
        I.blocked.Adj p.1 p.2)
  | [], cur, w, _, _ => by
    simp only [shortCutScan_nil, List.map_nil]
    exact ⟨fun x hx ↦ hx, fun x hx ↦ Or.inl hx, fun _ h ↦ absurd h (List.not_mem_nil),
      List.Sublist.slnil, fun _ h ↦ absurd h (List.not_mem_nil)⟩
  | v :: rest, cur, w, hdisj, hnd => by
    obtain ⟨hv_rest, hnd_rest⟩ := List.nodup_cons.mp hnd
    have hdisj_rest : ∀ x ∈ w.support, x ∉ rest :=
      fun x hx hxr ↦ hdisj x hx (List.mem_cons_of_mem v hxr)
    have hcur_mem : cur ∈ w.support := w.end_mem_support
    have hcur_ne_v : cur ≠ v := fun heq ↦ hdisj cur hcur_mem (heq ▸ List.mem_cons_self)
    by_cases h : I.unblockedGraph.Adj cur v
    · rw [shortCutScan_cons_of_adj I cur w v rest h]
      have hdisj' : ∀ x ∈ (w.concat h).support, x ∉ rest := by
        intro x hx
        rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hdisj_rest x hx
        · exact hv_rest
      obtain ⟨hsub, hmem, hcov, hsl, hblk⟩ :=
        shortCutScan_invariants I rest v (w.concat h) hdisj' hnd_rest
      refine ⟨?_, ?_, ?_, ?_, hblk⟩
      · intro x hx
        exact hsub x (by rw [Walk.support_concat, List.mem_append]; exact Or.inl hx)
      · intro x hx
        rcases hmem x hx with hx' | hx'
        · rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hx'
          rcases hx' with hx' | rfl
          · exact Or.inl hx'
          · exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem v hx')
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inl (hsub x (by
            rw [Walk.support_concat, List.mem_append, List.mem_singleton]
            exact Or.inr rfl))
        · exact hcov x hx'
      · exact hsl.trans (List.sublist_cons_self v rest)
    · rw [shortCutScan_cons_of_not_adj I cur w v rest h]
      obtain ⟨hsub, hmem, hcov, hsl, hblk⟩ :=
        shortCutScan_invariants I rest cur w hdisj_rest hnd_rest
      have hv_not_sup : v ∉ (shortCutScan I cur w rest).1.2.support := by
        intro hv_sup
        rcases hmem v hv_sup with hvw | hvrest
        · exact hdisj v hvw List.mem_cons_self
        · exact hv_rest hvrest
      have hblk_cv : I.blocked.Adj cur v := by
        rw [I.unblockedGraph_adj_iff] at h
        push Not at h
        exact h hcur_ne_v
      refine ⟨hsub, fun x hx ↦ (hmem x hx).imp_right (List.mem_cons_of_mem v), ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inr List.mem_cons_self
        · exact (hcov x hx').imp_right (List.mem_cons_of_mem v)
      · exact List.Sublist.cons_cons v hsl
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨hsub cur hcur_mem, hv_not_sup, hblk_cv⟩
        · exact hblk p hp'

/-- Every vertex not in `shortCutUnvisited I tail` is visited by `shortCutWalk I tail`. -/
theorem mem_shortCutWalk_of_not_mem_unvisited {n : ℕ} (I : CCTPInstance (Fin n))
    {tail : List (Fin n)} (hP : IsHamiltonianTour I.start (I.start :: tail))
    {v : Fin n} (hv : v ∉ shortCutUnvisited I tail) :
    v ∈ (shortCutWalk I tail).support := by
  obtain ⟨hnd, hcov, -⟩ := hP
  obtain ⟨hs_tail, hnd_tail⟩ := List.nodup_cons.mp hnd
  have hdisj : ∀ x ∈ (Walk.nil : I.unblockedGraph.Walk I.start I.start).support, x ∉ tail := by
    intro x hx
    simp only [Walk.support_nil, List.mem_singleton] at hx
    exact hx ▸ hs_tail
  obtain ⟨-, -, hcov_tail, -, -⟩ := shortCutScan_invariants I tail I.start Walk.nil hdisj hnd_tail
  have hvs : v ≠ I.start := fun h ↦ hv (h ▸ Finset.mem_insert_self _ _)
  have hv_tail : v ∈ tail := by
    rcases List.mem_cons.mp (hcov v) with rfl | hvt
    · exact absurd rfl hvs
    · exact hvt
  have hv_fwd : v ∈ (shortCutScan I I.start Walk.nil tail).1.2.support := by
    rcases hcov_tail v hv_tail with h1 | h2
    · exact h1
    · exfalso
      exact hv (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h2))
  by_cases h : I.unblockedGraph.Adj (shortCutScan I I.start Walk.nil tail).1.1 I.start
  · rw [shortCutWalk_of_adj I tail h, Walk.support_concat, List.mem_append]
    exact Or.inl hv_fwd
  · rw [shortCutWalk_of_not_adj I tail h, Walk.mem_support_append_iff]
    exact Or.inl hv_fwd

/-- Cardinality bound for `shortCutUnvisited`: `|U_s| ≤ |B| + 1`. Every skipped vertex in `U`
witnesses a distinct blocked edge incident to a visited vertex, so `|U| ≤ |B|` even when
`k ≥ n - 1` (Remark after Algorithm 3). -/
theorem card_shortCutUnvisited_le {n : ℕ} (I : CCTPInstance (Fin n))
    {tail : List (Fin n)} (hnd : (I.start :: tail).Nodup) :
    (shortCutUnvisited I tail).card ≤ I.blocked.edgeSet.ncard + 1 := by
  classical
  obtain ⟨hs_tail, hnd_tail⟩ := List.nodup_cons.mp hnd
  have hdisj : ∀ x ∈ (Walk.nil : I.unblockedGraph.Walk I.start I.start).support, x ∉ tail := by
    intro x hx
    simp only [Walk.support_nil, List.mem_singleton] at hx
    exact hx ▸ hs_tail
  obtain ⟨-, -, -, hsl, hblk⟩ := shortCutScan_invariants I tail I.start Walk.nil hdisj hnd_tail
  set skipped := (shortCutScan I I.start Walk.nil tail).2
  have hnd_snd : (skipped.map Prod.snd).Nodup := hsl.nodup hnd_tail
  have hnd_skip : skipped.Nodup := List.Nodup.of_map Prod.snd hnd_snd
  let f : Fin n × Fin n → Sym2 (Fin n) := fun p ↦ s(p.1, p.2)
  have hf_inj : Set.InjOn f (skipped.toFinset : Set (Fin n × Fin n)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hp₁' : p₁ ∈ skipped := List.mem_toFinset.mp hp₁
    have hp₂' : p₂ ∈ skipped := List.mem_toFinset.mp hp₂
    obtain ⟨ha₁, hb₁, -⟩ := hblk p₁ hp₁'
    obtain ⟨ha₂, hb₂, -⟩ := hblk p₂ hp₂'
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ ha₁) hb₂
  have hf_sub : skipped.toFinset.image f ⊆ I.blocked.edgeFinset := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    rw [SimpleGraph.mem_edgeFinset]
    exact (hblk p (List.mem_toFinset.mp hp)).2.2
  have hcard_img : skipped.length ≤ I.blocked.edgeSet.ncard := by
    calc skipped.length = skipped.toFinset.card := (List.toFinset_card_of_nodup hnd_skip).symm
      _ = (skipped.toFinset.image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ I.blocked.edgeFinset.card := Finset.card_le_card hf_sub
      _ = I.blocked.edgeSet.ncard := by rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  calc (shortCutUnvisited I tail).card
      ≤ ((skipped.map Prod.snd).toFinset).card + 1 := Finset.card_insert_le _ _
    _ = (skipped.map Prod.snd).length + 1 := by rw [List.toFinset_card_of_nodup hnd_snd]
    _ = skipped.length + 1 := by rw [List.length_map]
    _ ≤ I.blocked.edgeSet.ncard + 1 := Nat.add_le_add_right hcard_img 1

/-! ### Online causality lemmas for `ShortCut` -/

/-- Pure vertex-list formulation of the forward shortcut pass for proving online causality. -/
def shortCutFwdList {n : ℕ} (adj : Fin n → Fin n → Bool) (cur : Fin n) :
    List (Fin n) → List (Fin n)
  | [] => [cur]
  | v :: rest =>
    if adj cur v then cur :: shortCutFwdList adj v rest
    else shortCutFwdList adj cur rest

theorem shortCutFwdList_head {n : ℕ} (adj : Fin n → Fin n → Bool) (cur : Fin n)
    (tail : List (Fin n)) : (shortCutFwdList adj cur tail).head? = some cur := by
  induction tail generalizing cur with
  | nil => rfl
  | cons v rest ih =>
    dsimp only [shortCutFwdList]
    split_ifs
    · rfl
    · exact ih cur

theorem shortCutScan_support_eq {n : ℕ} (I : CCTPInstance (Fin n))
    [DecidableRel I.unblockedGraph.Adj] :
    ∀ (tail : List (Fin n)) (cur : Fin n) (w : I.unblockedGraph.Walk I.start cur),
      (shortCutScan I cur w tail).1.2.support =
        w.support.dropLast ++
          shortCutFwdList (fun a b ↦ decide (I.unblockedGraph.Adj a b)) cur tail
  | [], cur, w => by
    have hne : w.support ≠ [] := Walk.support_ne_nil w
    have hlast : w.support.getLast hne = cur := Walk.getLast_support w
    rw [shortCutScan_nil]
    dsimp only [shortCutFwdList]
    conv_lhs => rw [← List.dropLast_append_getLast hne, hlast]
  | v :: rest, cur, w => by
    dsimp only [shortCutFwdList]
    by_cases h : I.unblockedGraph.Adj cur v
    · rw [shortCutScan_cons_of_adj I cur w v rest h]
      simp only [h, decide_true, ↓reduceIte]
      rw [shortCutScan_support_eq I rest v (w.concat h)]
      have hne : w.support ≠ [] := Walk.support_ne_nil w
      have hlast : w.support.getLast hne = cur := Walk.getLast_support w
      have hwsup : w.support.dropLast ++ [cur] = w.support := by
        have := List.dropLast_append_getLast hne
        rwa [hlast] at this
      rw [Walk.support_concat, List.dropLast_append_of_ne_nil (by simp),
        List.dropLast_singleton, List.append_nil]
      conv_rhs => rw [← List.singleton_append (x := cur), ← List.append_assoc, hwsup]
    · rw [shortCutScan_cons_of_not_adj I cur w v rest h]
      simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact shortCutScan_support_eq I rest cur w

theorem shortCutFwdList_take_causal {n : ℕ} (adj₁ adj₂ : Fin n → Fin n → Bool) :
    ∀ (tail : List (Fin n)) (cur : Fin n) (t : ℕ),
      (∀ u ∈ (shortCutFwdList adj₁ cur tail).take (t + 1), ∀ v, adj₁ u v = adj₂ u v) →
      (shortCutFwdList adj₁ cur tail).take (t + 2) =
        (shortCutFwdList adj₂ cur tail).take (t + 2)
  | [], _, _, _ => rfl
  | v :: rest, cur, t, hagr => by
    have hcur_mem : cur ∈ (shortCutFwdList adj₁ cur (v :: rest)).take (t + 1) := by
      have hh := shortCutFwdList_head adj₁ cur (v :: rest)
      cases hL : shortCutFwdList adj₁ cur (v :: rest) with
      | nil => simp [hL] at hh
      | cons a L =>
        simp only [hL, List.head?_cons, Option.some.injEq] at hh
        subst hh
        simp
    have hcv : adj₁ cur v = adj₂ cur v := hagr cur hcur_mem v
    dsimp only [shortCutFwdList]
    rw [← hcv]
    cases h : adj₁ cur v
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact shortCutFwdList_take_causal adj₁ adj₂ rest cur t (by
        simpa [shortCutFwdList, h] using hagr)
    · simp only [↓reduceIte, List.take_succ_cons]
      congr 1
      cases t with
      | zero =>
        have h1 := shortCutFwdList_head adj₁ v rest
        have h2 := shortCutFwdList_head adj₂ v rest
        cases hL1 : shortCutFwdList adj₁ v rest with
        | nil => simp [hL1] at h1
        | cons a1 L1 =>
          cases hL2 : shortCutFwdList adj₂ v rest with
          | nil => simp [hL2] at h2
          | cons a2 L2 =>
            simp only [hL1, hL2, List.head?_cons, Option.some.injEq] at h1 h2
            simp [h1, h2]
      | succ t' =>
        apply shortCutFwdList_take_causal adj₁ adj₂ rest v t'
        intro u hu w
        apply hagr u _ w
        simp only [shortCutFwdList, h, ↓reduceIte, List.take_succ_cons]
        exact List.mem_cons_of_mem cur hu

theorem shortCutScan_eq_of_agrees {n : ℕ} {I₁ I₂ : CCTPInstance (Fin n)} :
    ∀ (tail : List (Fin n)) (cur : Fin n)
      (w₁ : I₁.unblockedGraph.Walk I₁.start cur) (w₂ : I₂.unblockedGraph.Walk I₂.start cur),
      w₁.support = w₂.support →
      (∀ u ∈ (shortCutScan I₁ cur w₁ tail).1.2.support, ∀ v,
        I₁.blocked.Adj u v ↔ I₂.blocked.Adj u v) →
      (shortCutScan I₁ cur w₁ tail).1.1 = (shortCutScan I₂ cur w₂ tail).1.1 ∧
      (shortCutScan I₁ cur w₁ tail).1.2.support = (shortCutScan I₂ cur w₂ tail).1.2.support ∧
      (shortCutScan I₁ cur w₁ tail).2 = (shortCutScan I₂ cur w₂ tail).2
  | [], _, w₁, w₂, hsup, _ => ⟨rfl, hsup, rfl⟩
  | v :: rest, cur, w₁, w₂, hsup, hagr => by
    have hcur_mem : cur ∈ (shortCutScan I₁ cur w₁ (v :: rest)).1.2.support := by
      classical
      rw [shortCutScan_support_eq, List.mem_append]
      right
      have hh := shortCutFwdList_head (fun a b ↦ decide (I₁.unblockedGraph.Adj a b)) cur (v :: rest)
      cases hL : shortCutFwdList (fun a b ↦ decide (I₁.unblockedGraph.Adj a b)) cur (v :: rest) with
      | nil => simp [hL] at hh
      | cons a L =>
        simp only [hL, List.head?_cons, Option.some.injEq] at hh
        exact hh ▸ List.mem_cons_self
    have hadj_iff : I₁.unblockedGraph.Adj cur v ↔ I₂.unblockedGraph.Adj cur v := by
      simp only [CCTPInstance.unblockedGraph_adj_iff, hagr cur hcur_mem v]
    by_cases h1 : I₁.unblockedGraph.Adj cur v
    · have h2 : I₂.unblockedGraph.Adj cur v := hadj_iff.mp h1
      rw [shortCutScan_cons_of_adj I₁ cur w₁ v rest h1,
        shortCutScan_cons_of_adj I₂ cur w₂ v rest h2]
      have hsup' : (w₁.concat h1).support = (w₂.concat h2).support := by
        simp [Walk.support_concat, hsup]
      exact shortCutScan_eq_of_agrees rest v (w₁.concat h1) (w₂.concat h2) hsup' (by
        rwa [← shortCutScan_cons_of_adj I₁ cur w₁ v rest h1])
    · have h2 : ¬ I₂.unblockedGraph.Adj cur v := mt hadj_iff.mpr h1
      rw [shortCutScan_cons_of_not_adj I₁ cur w₁ v rest h1,
        shortCutScan_cons_of_not_adj I₂ cur w₂ v rest h2]
      rw [shortCutScan_cons_of_not_adj I₁ cur w₁ v rest h1] at hagr
      obtain ⟨hl, hs', hsk⟩ := shortCutScan_eq_of_agrees rest cur w₁ w₂ hsup hagr
      exact ⟨hl, hs', congrArg ((cur, v) :: ·) hsk⟩

theorem shortCutWalk_support_dropLast {n : ℕ} (I : CCTPInstance (Fin n)) (tail : List (Fin n)) :
    let fwd := (shortCutScan I I.start Walk.nil tail).1
    (shortCutWalk I tail).support.dropLast = by
      classical
      exact if I.unblockedGraph.Adj fwd.1 I.start then fwd.2.support
        else fwd.2.support.dropLast ++ fwd.2.support.reverse.dropLast := by
  classical
  dsimp only
  set fwd := (shortCutScan I I.start Walk.nil tail).1
  by_cases h : I.unblockedGraph.Adj fwd.1 I.start
  · rw [ite_eq_left h, shortCutWalk_of_adj I tail h, Walk.support_concat,
      List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil]
  · rw [ite_eq_right h, shortCutWalk_of_not_adj I tail h, support_append_eq_dropLast_append,
      Walk.support_reverse, List.dropLast_append_of_ne_nil (by simp [Walk.support_ne_nil])]

end Papers.arxiv_2304_14319
