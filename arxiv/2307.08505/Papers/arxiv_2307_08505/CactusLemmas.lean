module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Kumar Gautam, Anjeneya Swami Kare, S.
   Durga Bhavani, "Approximation Algorithms for the Graph Burning on Cactus and Directed Trees",
   arXiv:2307.08505, https://arxiv.org/abs/2307.08505. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08505.CactusBlocks

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card

/-!
# Cactus Graph Section 3 Lemmas 1 and 2 (`arXiv:2307.08505`)

Formalizes Lemmas 1 and 2 from Section 3 of `arXiv:2307.08505`, together with compiling
counterexamples documenting the exact boundary hypotheses required:

* **Lemma 1** (`\label{lemma1}`, `main.tex:262-279`): `unmarkedBall_subset_of_separates`,
  and `not_lemma1_without_separation` when `v_k` does not separate `f` from `r`.
* **Lemma 2** (`\label{lemma2}`, `main.tex:292-299`): `exists_cycle_ge_three_mul_of_no_cutVertex`
  (sharp repair requiring `0.25 * b ≤ d(f, r)`), and `not_lemma2_small_dist` when
  `d(f, r) < 0.25 * b`.
-/

public section

namespace Papers.arxiv_2307_08505

open SimpleGraph

section SeparationAndLemma1

variable {V : Type*}

/-- **Lemma 1 (`\label{lemma1}`, `main.tex:262-279`)**:
Let `f ∉ M` be a farthest unmarked vertex from root `r`, and let `v_k` separate `f` from `r`
(for example, an articulation point on every path from `f` to `r`, or `v_k = r`) with
`0.25 * b ≤ d(f, v_k) ≤ R` (in integer form `b ≤ 4 * d(f, v_k)` and `7 * b ≤ 4 * R`, such as
`R = ⌈1.75 * b⌉ = (7 * b + 3) / 4`). Then every unmarked vertex `u ∉ M` with `d(f, u) ≤ 2 * b - 2`
satisfies `d(v_k, u) ≤ R`. -/
theorem unmarkedBall_subset_of_separates {G : SimpleGraph V} (hG : G.Connected)
    {M : Set V} {r f v_k : V} {b R : ℕ}
    (hfar : ∀ u ∉ M, G.dist r u ≤ G.dist r f)
    (hsep : Separates G v_k f r)
    (hlo : b ≤ 4 * G.dist f v_k) (hhi : G.dist f v_k ≤ R) (hR : 7 * b ≤ 4 * R)
    {u : V} (huM : u ∉ M) (hdu : G.dist f u ≤ 2 * b - 2) :
    G.dist v_k u ≤ R := by
  rcases separates_or_same_side hsep u with hside | hother
  · have hrf : G.dist r f = G.dist r v_k + G.dist v_k f :=
      dist_eq_add_of_separates hG hsep.symm
    have hru : G.dist r u = G.dist r v_k + G.dist v_k u :=
      dist_eq_add_of_separates hG hside.symm
    have hle : G.dist r u ≤ G.dist r f := hfar u huM
    have hsym : G.dist v_k f = G.dist f v_k := G.dist_comm
    omega
  · have hfu : G.dist f u = G.dist f v_k + G.dist v_k u :=
      dist_eq_add_of_separates hG hother
    omega

/-! ### Counterexample to literal Lemma 1 without separation (`## Formalization Notes`) -/

/-- Counterexample cactus graph for literal Lemma 1 without separation: `C_20` with pendant leaves
attached at `r = 0` and `v_k = 6` (vertex set `Fin 20 ⊕ Fin 2`). -/
private def lemma1CounterexampleGraph : SimpleGraph (Fin 20 ⊕ Fin 2) where
  Adj x y :=
    match x, y with
    | .inl i, .inl j => (cycleGraph 20).Adj i j
    | .inl i, .inr j => (i = 0 ∧ j = 0) ∨ (i = 6 ∧ j = 1)
    | .inr j, .inl i => (i = 0 ∧ j = 0) ∨ (i = 6 ∧ j = 1)
    | .inr _, .inr _ => False
  symm := ⟨by
    intro x y h
    cases x <;> cases y
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    intro x
    cases x with
    | inl i => exact (cycleGraph 20).loopless.irrefl i
    | inr i => exact id⟩

private instance : DecidableRel lemma1CounterexampleGraph.Adj := fun x y ↦ by
  cases x with
  | inl i =>
    cases y with
    | inl j => exact inferInstanceAs (Decidable ((cycleGraph 20).Adj i j))
    | inr j => exact inferInstanceAs (Decidable ((i = 0 ∧ j = 0) ∨ (i = 6 ∧ j = 1)))
  | inr i =>
    cases y with
    | inl j => exact inferInstanceAs (Decidable ((j = 0 ∧ i = 0) ∨ (j = 6 ∧ i = 1)))
    | inr j => exact isFalse id

private def c20Dist (i j : Fin 20) : ℕ :=
  min ((i - j).val) ((j - i).val)

private def l1Dist : Fin 20 ⊕ Fin 2 → Fin 20 ⊕ Fin 2 → ℕ
  | .inl i, .inl j => c20Dist i j
  | .inl i, .inr 0 => c20Dist i 0 + 1
  | .inr 0, .inl j => c20Dist 0 j + 1
  | .inl i, .inr 1 => c20Dist i 6 + 1
  | .inr 1, .inl j => c20Dist 6 j + 1
  | .inr 0, .inr 0 => 0
  | .inr 1, .inr 1 => 0
  | .inr 0, .inr 1 => 8
  | .inr 1, .inr 0 => 8

private lemma l1Dist_le_of_adj {x y : Fin 20 ⊕ Fin 2}
    (h : lemma1CounterexampleGraph.Adj x y) (z : Fin 20 ⊕ Fin 2) :
    l1Dist x z ≤ l1Dist y z + 1 := by
  revert x y z
  decide

private lemma l1Dist_le_walk_length {x y : Fin 20 ⊕ Fin 2}
    (p : lemma1CounterexampleGraph.Walk x y) : l1Dist x y ≤ p.length := by
  induction p with
  | nil =>
    rename_i u
    cases u with
    | inl i => simp [l1Dist, c20Dist]
    | inr i => fin_cases i <;> rfl
  | cons hadj p ih =>
    rename_i u v w
    rw [Walk.length_cons]
    have h1 := l1Dist_le_of_adj hadj w
    omega

private lemma l1_connected : lemma1CounterexampleGraph.Connected := by
  refine ⟨fun x y ↦ ?_⟩
  have toZero : ∀ u : Fin 20 ⊕ Fin 2, lemma1CounterexampleGraph.Reachable u (.inl 0) := by
    intro u
    cases u with
    | inl i =>
      obtain ⟨p⟩ := (preconnected_cycleGraph (n := 20)) i 0
      exact ⟨p.map ⟨Sum.inl, fun h ↦ h⟩⟩
    | inr j =>
      fin_cases j
      · exact Adj.reachable (by simp [lemma1CounterexampleGraph])
      · have h1 : lemma1CounterexampleGraph.Reachable (.inr 1) (.inl 6) :=
          Adj.reachable (by simp [lemma1CounterexampleGraph])
        obtain ⟨p⟩ := (preconnected_cycleGraph (n := 20)) 6 0
        exact h1.trans ⟨p.map ⟨Sum.inl, fun h ↦ h⟩⟩
  exact (toZero x).trans (toZero y).symm

private lemma l1_dist_le_c20 (i j : Fin 20) :
    lemma1CounterexampleGraph.dist (.inl i) (.inl j) ≤ c20Dist i j := by
  have h1 : (cycleGraph 20).dist i j = c20Dist i j := dist_cycleGraph_eq (by omega) i j
  rw [← h1]
  let f : cycleGraph 20 →g lemma1CounterexampleGraph := ⟨Sum.inl, fun h ↦ h⟩
  exact f.dist_le ((preconnected_cycleGraph (n := 20)) i j)

private lemma l1_dist_eq (x y : Fin 20 ⊕ Fin 2) :
    lemma1CounterexampleGraph.dist x y = l1Dist x y := by
  have h00 : lemma1CounterexampleGraph.Adj (.inl 0) (.inr 0) := Or.inl ⟨rfl, rfl⟩
  have h61 : lemma1CounterexampleGraph.Adj (.inl 6) (.inr 1) := Or.inr ⟨rfl, rfl⟩
  apply le_antisymm
  · cases x with
    | inl i =>
      cases y with
      | inl j => exact l1_dist_le_c20 i j
      | inr j =>
        fin_cases j
        · change lemma1CounterexampleGraph.dist (.inl i) (.inr 0) ≤ c20Dist i 0 + 1
          have h1 := l1_dist_le_c20 i 0
          have h2 : lemma1CounterexampleGraph.dist (.inl 0) (.inr 0) ≤ 1 :=
            SimpleGraph.dist_le (Walk.cons h00 Walk.nil)
          have h3 := l1_connected.dist_triangle (u := .inl i) (v := .inl 0) (w := .inr 0)
          omega
        · change lemma1CounterexampleGraph.dist (.inl i) (.inr 1) ≤ c20Dist i 6 + 1
          have h1 := l1_dist_le_c20 i 6
          have h2 : lemma1CounterexampleGraph.dist (.inl 6) (.inr 1) ≤ 1 :=
            SimpleGraph.dist_le (Walk.cons h61 Walk.nil)
          have h3 := l1_connected.dist_triangle (u := .inl i) (v := .inl 6) (w := .inr 1)
          omega
    | inr i =>
      cases y with
      | inl j =>
        rw [SimpleGraph.dist_comm]
        fin_cases i
        · change lemma1CounterexampleGraph.dist (.inl j) (.inr 0) ≤ c20Dist 0 j + 1
          have h1 := l1_dist_le_c20 j 0
          have h2 : lemma1CounterexampleGraph.dist (.inl 0) (.inr 0) ≤ 1 :=
            SimpleGraph.dist_le (Walk.cons h00 Walk.nil)
          have h3 := l1_connected.dist_triangle (u := .inl j) (v := .inl 0) (w := .inr 0)
          have hsym : c20Dist j 0 = c20Dist 0 j := min_comm _ _
          omega
        · change lemma1CounterexampleGraph.dist (.inl j) (.inr 1) ≤ c20Dist 6 j + 1
          have h1 := l1_dist_le_c20 j 6
          have h2 : lemma1CounterexampleGraph.dist (.inl 6) (.inr 1) ≤ 1 :=
            SimpleGraph.dist_le (Walk.cons h61 Walk.nil)
          have h3 := l1_connected.dist_triangle (u := .inl j) (v := .inl 6) (w := .inr 1)
          have hsym : c20Dist j 6 = c20Dist 6 j := min_comm _ _
          omega
      | inr j =>
        fin_cases i <;> fin_cases j
        · simp [l1Dist]
        · change lemma1CounterexampleGraph.dist (.inr 0) (.inr 1) ≤ 8
          have h1 : lemma1CounterexampleGraph.dist (.inr 0) (.inl 0) ≤ 1 :=
            SimpleGraph.dist_le (Walk.cons h00.symm Walk.nil)
          have h2 := l1_dist_le_c20 0 6
          have h3 : lemma1CounterexampleGraph.dist (.inl 6) (.inr 1) ≤ 1 :=
            SimpleGraph.dist_le (Walk.cons h61 Walk.nil)
          have h4 := l1_connected.dist_triangle (u := .inr 0) (v := .inl 0) (w := .inl 6)
          have h5 := l1_connected.dist_triangle (u := .inr 0) (v := .inl 6) (w := .inr 1)
          have hc : c20Dist 0 6 = 6 := by decide
          omega
        · change lemma1CounterexampleGraph.dist (.inr 1) (.inr 0) ≤ 8
          have h1 : lemma1CounterexampleGraph.dist (.inr 1) (.inl 6) ≤ 1 :=
            SimpleGraph.dist_le (Walk.cons h61.symm Walk.nil)
          have h2 := l1_dist_le_c20 6 0
          have h3 : lemma1CounterexampleGraph.dist (.inl 0) (.inr 0) ≤ 1 :=
            SimpleGraph.dist_le (Walk.cons h00 Walk.nil)
          have h4 := l1_connected.dist_triangle (u := .inr 1) (v := .inl 6) (w := .inl 0)
          have h5 := l1_connected.dist_triangle (u := .inr 1) (v := .inl 0) (w := .inr 0)
          have hc : c20Dist 6 0 = 6 := by decide
          omega
        · simp [l1Dist]
  · obtain ⟨p, hp⟩ := l1_connected.exists_walk_length_eq_dist x y
    rw [← hp]
    exact l1Dist_le_walk_length p

private lemma l1_walk_edges_getElem {u v : Fin 20 ⊕ Fin 2}
    (p : lemma1CounterexampleGraph.Walk u v) (k : ℕ) (hk : k < p.edges.length) :
    p.edges[k] = s(p.getVert k, p.getVert (k + 1)) := by
  have hlen : k < p.length := by simpa [Walk.length_edges] using hk
  simp only [Walk.edges_eq_zipWith_support, List.getElem_zipWith, List.getElem_tail,
    Walk.getVert_eq_support_getElem p (by omega : k ≤ p.length),
    Walk.getVert_eq_support_getElem p (by omega : k + 1 ≤ p.length)]

private lemma l1_not_mem_cycle_of_inr {u : Fin 20 ⊕ Fin 2} (c : lemma1CounterexampleGraph.Walk u u)
    (hc : c.IsCycle) (j : Fin 2) : .inr j ∉ c.support := by
  intro hmem
  let c' := c.rotate (.inr j) hmem
  have hc' : c'.IsCycle := hc.rotate hmem
  have hlen : 3 ≤ c'.length := hc'.three_le_length
  have h1 : lemma1CounterexampleGraph.Adj (.inr j) (c'.getVert 1) := by
    have := c'.adj_getVert_succ (i := 0) (by omega)
    simpa [Walk.getVert_zero] using this
  have h2 : lemma1CounterexampleGraph.Adj (c'.getVert (c'.length - 1)) (.inr j) := by
    have := c'.adj_getVert_succ (i := c'.length - 1) (by omega)
    have heq : c'.length - 1 + 1 = c'.length := by omega
    rw [heq, Walk.getVert_length] at this
    exact this
  have huniq : ∀ w, lemma1CounterexampleGraph.Adj (.inr j) w →
      w = .inl (if j = 0 then 0 else 6) := by
    intro w hw
    cases w with
    | inl k =>
      fin_cases j
      · rcases hw with ⟨rfl, _⟩ | ⟨_, h⟩
        · rfl
        · exact absurd h (by decide)
      · rcases hw with ⟨_, h⟩ | ⟨rfl, _⟩
        · exact absurd h (by decide)
        · rfl
    | inr k => exact False.elim hw
  have heq1 := huniq _ h1
  have heq2 := huniq _ h2.symm
  have hne : c'.getVert 1 ≠ c'.getVert (c'.length - 1) := by
    intro heq
    have hnodup : c'.support.tail.Nodup := hc'.support_nodup
    have hlt1 : 0 < c'.support.tail.length := by
      simp [Walk.length_support]; omega
    have hlt2 : c'.length - 2 < c'.support.tail.length := by
      simp [Walk.length_support]; omega
    have hget1 : c'.support.tail[0]'hlt1 = c'.getVert 1 := by
      rw [List.getElem_tail, ← Walk.getVert_eq_support_getElem c' (by omega)]
    have hget2 : c'.support.tail[c'.length - 2]'hlt2 = c'.getVert (c'.length - 1) := by
      rw [List.getElem_tail, ← Walk.getVert_eq_support_getElem c' (by omega)]
      have : c'.length - 2 + 1 = c'.length - 1 := by omega
      rw [this]
    have hinj := (List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨0, hlt1⟩) (a₂ := ⟨c'.length - 2, hlt2⟩)
      (show c'.support.tail[0]'hlt1 = c'.support.tail[c'.length - 2]'hlt2 by
        rw [hget1, hget2, heq])
    have : 0 = c'.length - 2 := congrArg Fin.val hinj
    omega
  exact hne (heq1.trans heq2.symm)

private lemma l1_isCactus : IsCactus lemma1CounterexampleGraph := by
  rw [isCactus_iff]
  intro u₁ u₂ c₁ c₂ hc₁ hc₂ hne
  exfalso
  apply hne
  have hall : ∀ {u} (c : lemma1CounterexampleGraph.Walk u u), c.IsCycle →
      {e : Sym2 (Fin 20 ⊕ Fin 2) | e ∈ c.edges} =
        {e | ∃ i : Fin 20, e = s(.inl i, .inl (i + 1))} := by
    intro u c hc
    have hno0 : .inr 0 ∉ c.support := l1_not_mem_cycle_of_inr c hc 0
    have hno1 : .inr 1 ∉ c.support := l1_not_mem_cycle_of_inr c hc 1
    have hsub : {e : Sym2 (Fin 20 ⊕ Fin 2) | e ∈ c.edges} ⊆
        {e | ∃ i : Fin 20, e = s(.inl i, .inl (i + 1))} := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : lemma1CounterexampleGraph.Adj a b := c.adj_of_mem_edges he
        have ha : a ∈ c.support := c.fst_mem_support_of_mem_edges he
        have hb : b ∈ c.support := c.snd_mem_support_of_mem_edges he
        cases a with
        | inr j => fin_cases j <;> exact absurd ha (by assumption)
        | inl i =>
          cases b with
          | inr j => fin_cases j <;> exact absurd hb (by assumption)
          | inl k =>
            change (cycleGraph 20).Adj i k at hadj
            rw [cycleGraph_adj'] at hadj
            rcases hadj with h | h
            · refine ⟨k, ?_⟩
              have hik : k + 1 = i := by
                ext; simp only [Fin.val_add, Fin.val_one]; simp only [Fin.val_sub] at h; omega
              rw [hik, Sym2.eq_swap]
            · refine ⟨i, ?_⟩
              have hki : i + 1 = k := by
                ext; simp only [Fin.val_add, Fin.val_one]; simp only [Fin.val_sub] at h; omega
              rw [hki]
    -- Every vertex of `Fin 20` has degree 2 in `C_20`, so a cycle inside `C_20` must use all 20
    -- edges.
    ext e
    constructor
    · exact fun he ↦ hsub he
    · intro he
      obtain ⟨i₀, rfl⟩ := he
      -- Any cycle in `C_20` visits all 20 vertices (hence all 20 edges) since every edge of a cycle
      -- forces both neighbors of its endpoints in `C_20` to be in the cycle.
      have hdeg2 : ∀ i : Fin 20, .inl i ∈ c.support →
          s(.inl i, .inl (i + 1)) ∈ c.edges ∧ s(.inl (i - 1), .inl i) ∈ c.edges := by
        intro i hi
        let cr := c.rotate (.inl i) hi
        have hcr : cr.IsCycle := hc.rotate hi
        have hlen : 3 ≤ cr.length := hcr.three_le_length
        have ha1 : lemma1CounterexampleGraph.Adj (.inl i) (cr.getVert 1) := by
          have := cr.adj_getVert_succ (i := 0) (by omega)
          simpa [Walk.getVert_zero] using this
        have ha2 : lemma1CounterexampleGraph.Adj (cr.getVert (cr.length - 1)) (.inl i) := by
          have := cr.adj_getVert_succ (i := cr.length - 1) (by omega)
          have h1 : cr.length - 1 + 1 = cr.length := by omega
          rw [h1, Walk.getVert_length] at this
          exact this
        have hm1 : cr.getVert 1 ∈ c.support := by
          have := cr.getVert_mem_support 1
          exact (c.mem_support_rotate_iff (.inl i) hi).mp this
        have hm2 : cr.getVert (cr.length - 1) ∈ c.support := by
          have := cr.getVert_mem_support (cr.length - 1)
          exact (c.mem_support_rotate_iff (.inl i) hi).mp this
        have hne12 : cr.getVert 1 ≠ cr.getVert (cr.length - 1) := by
          intro heq
          have hnodup : cr.support.tail.Nodup := hcr.support_nodup
          have hlt1 : 0 < cr.support.tail.length := by simp [Walk.length_support]; omega
          have hlt2 : cr.length - 2 < cr.support.tail.length := by
            simp [Walk.length_support]; omega
          have hget1 : cr.support.tail[0]'hlt1 = cr.getVert 1 := by
            rw [List.getElem_tail, ← Walk.getVert_eq_support_getElem cr (by omega)]
          have hget2 : cr.support.tail[cr.length - 2]'hlt2 = cr.getVert (cr.length - 1) := by
            rw [List.getElem_tail, ← Walk.getVert_eq_support_getElem cr (by omega)]
            have : cr.length - 2 + 1 = cr.length - 1 := by omega
            rw [this]
          have hinj := (List.nodup_iff_injective_getElem.mp hnodup)
            (a₁ := ⟨0, hlt1⟩) (a₂ := ⟨cr.length - 2, hlt2⟩)
            (show cr.support.tail[0]'hlt1 = cr.support.tail[cr.length - 2]'hlt2 by
              rw [hget1, hget2, heq])
          have : 0 = cr.length - 2 := congrArg Fin.val hinj
          omega
        have hnb : ∀ w, lemma1CounterexampleGraph.Adj (.inl i) w → w ∈ c.support →
            w = .inl (i + 1) ∨ w = .inl (i - 1) := by
          intro w hw hwm
          cases w with
          | inr j => fin_cases j <;> exact absurd hwm (by assumption)
          | inl k =>
            change (cycleGraph 20).Adj i k at hw
            rw [cycleGraph_adj'] at hw
            rcases hw with h | h
            · right; congr 1; ext; simp only [Fin.val_sub, Fin.val_one] at h ⊢; omega
            · left; congr 1; ext
              simp only [Fin.val_add, Fin.val_one]; simp only [Fin.val_sub] at h; omega
        have he1 : s(.inl i, cr.getVert 1) ∈ c.edges := by
          have : s(cr.getVert 0, cr.getVert 1) ∈ cr.edges := by
            have hlt : 0 < cr.edges.length := by simp [Walk.length_edges]; omega
            have hmem : cr.edges[0]'hlt ∈ cr.edges := List.getElem_mem hlt
            rwa [l1_walk_edges_getElem cr 0 hlt] at hmem
          rw [Walk.getVert_zero] at this
          exact (c.rotate_edges (.inl i) hi).mem_iff.mp this
        have he2 : s(cr.getVert (cr.length - 1), .inl i) ∈ c.edges := by
          have : s(cr.getVert (cr.length - 1), cr.getVert cr.length) ∈ cr.edges := by
            have hlt : cr.length - 1 < cr.edges.length := by simp [Walk.length_edges]; omega
            have hmem : cr.edges[cr.length - 1]'hlt ∈ cr.edges := List.getElem_mem hlt
            rw [l1_walk_edges_getElem cr (cr.length - 1) hlt] at hmem
            have : cr.length - 1 + 1 = cr.length := by omega
            rwa [this] at hmem
          rw [Walk.getVert_length] at this
          exact (c.rotate_edges (.inl i) hi).mem_iff.mp this
        rcases hnb _ ha1 hm1 with h1 | h1 <;> rcases hnb _ ha2.symm hm2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hne12
        · exact ⟨h1 ▸ he1, h2 ▸ he2⟩
        · rw [h1, Sym2.eq_swap] at he1
          rw [h2, Sym2.eq_swap] at he2
          exact ⟨he2, he1⟩
        · exact absurd (h1.trans h2.symm) hne12
      -- Starting from `u ∈ c.support`, walk forward around `Fin 20`.
      have hu_inl : ∃ j : Fin 20, u = .inl j := by
        cases u with
        | inl j => exact ⟨j, rfl⟩
        | inr j => fin_cases j <;> exact absurd c.start_mem_support (by assumption)
      obtain ⟨j₀, rfl⟩ := hu_inl
      have hreach : ∀ k : ℕ, .inl (j₀ + ⟨k % 20, Nat.mod_lt k (by omega)⟩) ∈ c.support := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hmem := (hdeg2 _ ih).1
          have h := c.snd_mem_support_of_mem_edges hmem
          have heq : j₀ + ⟨k % 20, Nat.mod_lt k (by omega)⟩ + 1 =
              j₀ + ⟨(k + 1) % 20, Nat.mod_lt (k + 1) (by omega)⟩ := by
            ext; simp only [Fin.val_add, Fin.val_one]; omega
          rwa [heq] at h
      have hi₀_mem : .inl i₀ ∈ c.support := by
        have h := hreach (i₀ - j₀).val
        have heq : j₀ + ⟨(i₀ - j₀).val % 20, Nat.mod_lt _ (by omega)⟩ = i₀ := by
          ext; simp only [Fin.val_add, Fin.val_sub]; omega
        rwa [heq] at h
      exact (hdeg2 i₀ hi₀_mem).1
  rw [hall c₁ hc₁, hall c₂ hc₂]

/-- **Counterexample to literal Lemma 1 without separation (`## Formalization Notes`)**:
There exists a finite connected cactus graph `G` with articulation points `r` and `v_k`, `b = 4`,
a farthest vertex `f` from `r` such that `v_k` lies on a shortest path from `f` to `r` with
`0.25 * b ≤ d(f, v_k) ≤ 1.75 * b`, and a vertex `u` with `d(f, u) ≤ 2 * b - 2` yet
`d(v_k, u) > 1.75 * b` (because `v_k` does not separate `f` from `r`). -/
theorem not_lemma1_without_separation :
    ∃ (G : SimpleGraph (Fin 20 ⊕ Fin 2)) (r f v_k u : Fin 20 ⊕ Fin 2),
      G.Connected ∧ IsCactus G ∧ G.IsCutVertex r ∧ G.IsCutVertex v_k ∧
      (∀ w, G.dist r w ≤ G.dist r f) ∧
      G.dist f v_k + G.dist v_k r = G.dist f r ∧
      1 ≤ G.dist f v_k ∧ G.dist f v_k ≤ 7 ∧
      G.dist f u ≤ 6 ∧ 7 < G.dist v_k u := by
  refine ⟨lemma1CounterexampleGraph, .inl 0, .inl 10, .inl 6, .inl 16,
    l1_connected, l1_isCactus, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isCutVertex_iff_exists_forall_walk_mem_support]
    refine ⟨.inr 0, .inl 1, by simp, by simp, l1_connected.preconnected _ _, fun p ↦ ?_⟩
    cases p with
    | cons hadj rest =>
      rename_i w
      have hw : w = .inl 0 := by
        cases w with
        | inl k =>
          rcases hadj with ⟨rfl, _⟩ | ⟨_, h⟩
          · rfl
          · exact absurd h (by decide)
        | inr k => exact False.elim hadj
      subst hw
      exact List.mem_cons_of_mem _ rest.start_mem_support
  · rw [isCutVertex_iff_exists_forall_walk_mem_support]
    refine ⟨.inr 1, .inl 0, by simp, by simp, l1_connected.preconnected _ _, fun p ↦ ?_⟩
    cases p with
    | cons hadj rest =>
      rename_i w
      have hw : w = .inl 6 := by
        cases w with
        | inl k =>
          rcases hadj with ⟨_, h⟩ | ⟨rfl, _⟩
          · exact absurd h (by decide)
          · rfl
        | inr k => exact False.elim hadj
      subst hw
      exact List.mem_cons_of_mem _ rest.start_mem_support
  · intro w
    rw [l1_dist_eq, l1_dist_eq]
    revert w
    decide
  · rw [l1_dist_eq, l1_dist_eq, l1_dist_eq]; decide
  · rw [l1_dist_eq]; decide
  · rw [l1_dist_eq]; decide
  · rw [l1_dist_eq]; decide
  · rw [l1_dist_eq]; decide

end SeparationAndLemma1

/-! ### Lemma 2 (sharp repair and counterexample for small `d(f, r)`) -/

section Lemma2

variable {V : Type*}

/-- **Lemma 2 (sharp repair, `main.tex:292-299`)**:
Let `G` be a finite connected cactus graph, `b ≥ 1`, `r` an articulation point (`G.IsCutVertex r`),
and `f` a vertex with `0.25 * b ≤ d(f, r)` (i.e. `b ≤ 4 * G.dist f r`). If there is no
articulation point `v` separating `f` from `r` with `0.25 * b ≤ d(f, v) ≤ 1.75 * b`
(`b ≤ 4 * G.dist f v ∧ 4 * G.dist f v ≤ 7 * b`), then `G` contains a simple cycle of length at
least `3 * b` (in fact strictly greater than `3 * b`). -/
theorem exists_cycle_ge_three_mul_of_no_cutVertex [Finite V] {G : SimpleGraph V}
    (hG_conn : G.Connected) (hG_cac : IsCactus G) {b : ℕ} (hb : 1 ≤ b)
    {r f : V} (hr : G.IsCutVertex r) (hfr_lo : b ≤ 4 * G.dist f r)
    (hno : ∀ v : V, G.IsCutVertex v → Separates G v f r →
      b ≤ 4 * G.dist f v → 4 * G.dist f v ≤ 7 * b → False) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ 3 * b ≤ c.length := by
  classical
  have hfr_hi : 7 * b < 4 * G.dist f r := by
    by_contra hle
    push Not at hle
    exact hno r hr (separates_self_right G f r) hfr_lo hle
  -- Walk along the unique path in `G.blockCutGraph` from a block containing `f` to `.inr ⟨r, hr⟩`.
  obtain ⟨Bf, hBf, hfBf⟩ := G.exists_isBlock_mem f
  have htree : G.blockCutGraph.IsTree := G.blockCutGraph_isTree_iff.mpr hG_conn
  let rc : G.CutVertex := ⟨r, hr⟩
  obtain ⟨p, hp_path⟩ := htree.existsUnique_path (.inl ⟨Bf, hBf⟩) (.inr rc) |>.exists
  -- Associate to each index `i ≤ p.length` a vertex `vert i` on the block-cut path:
  -- `f` at `i = 0`, `c.1` at cut-vertex steps `.inr c`, and the preceding vertex at block steps.
  -- More directly: look at the cut-vertex indices along `p`, which are all odd indices `2*k + 1`!
  have hodd_cut : ∀ i ≤ p.length,
      (Even i → ∃ B : G.BlockVertex, p.getVert i = .inl B) ∧
      (Odd i → ∃ c : G.CutVertex, p.getVert i = .inr c) := by
    intro i hi
    induction i with
    | zero =>
      refine ⟨fun _ ↦ ⟨⟨Bf, hBf⟩, by simp [Walk.getVert_zero]⟩, fun h ↦ by simp at h⟩
    | succ i ih =>
      have ⟨he, ho⟩ := ih (by omega)
      have hadj := p.adj_getVert_succ (i := i) (by omega)
      constructor
      · intro hev
        have hodd_i : Odd i := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev)
        obtain ⟨c, hc⟩ := ho hodd_i
        rw [hc] at hadj
        cases hnext : p.getVert (i + 1) with
        | inl B => exact ⟨B, rfl⟩
        | inr c' =>
          rw [hnext] at hadj
          exact absurd hadj (G.not_blockCutGraph_adj_cutVertex_cutVertex c c')
      · intro hodd
        have hev_i : Even i := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
        obtain ⟨B, hB⟩ := he hev_i
        rw [hB] at hadj
        cases hnext : p.getVert (i + 1) with
        | inl B' =>
          rw [hnext] at hadj
          exact absurd hadj (G.not_blockCutGraph_adj_block_block B B')
        | inr c => exact ⟨c, rfl⟩
  -- `p.length` must be odd because `p.getVert p.length = .inr rc`.
  have hplen_odd : Odd p.length := by
    rcases Nat.even_or_odd p.length with he | ho
    · obtain ⟨B, hB⟩ := (hodd_cut p.length le_rfl).1 he
      rw [Walk.getVert_length] at hB
      exact absurd hB (by simp)
    · exact ho
  obtain ⟨m, hm⟩ := hplen_odd
  -- Define `vseq : Fin (m + 2) → V`: `vseq 0 = f`, and for `k ≤ m`, `vseq (k + 1) = cutVertex at
  -- 2*k + 1`.
  have hcut_at : ∀ k : ℕ, k ≤ m → ∃ c : G.CutVertex, p.getVert (2 * k + 1) = .inr c :=
    fun k hk ↦ (hodd_cut (2 * k + 1) (by omega)).2 ⟨k, rfl⟩
  have hblk_at : ∀ k : ℕ, k ≤ m → ∃ B : G.BlockVertex, p.getVert (2 * k) = .inl B :=
    fun k hk ↦ (hodd_cut (2 * k) (by omega)).1 ⟨k, by omega⟩
  let vseq : (k : ℕ) → k ≤ m + 1 → V := fun k hk ↦
    if hk0 : k = 0 then f else ((hcut_at (k - 1) (by omega)).choose : V)
  -- Every `vseq k` for `1 ≤ k ≤ m + 1` is a cut-vertex separating `f` from `r`!
  have hvseq_cut : ∀ k (hk : k ≤ m + 1), 1 ≤ k → G.IsCutVertex (vseq k hk) := by
    intro k hk hk1
    have hk0 : k ≠ 0 := by omega
    simp only [vseq, hk0, ↓reduceDIte]
    exact (hcut_at (k - 1) (by omega)).choose.2
  have hvseq_sep : ∀ k (hk : k ≤ m + 1), Separates G (vseq k hk) f r := by
    intro k hk
    by_cases hk0 : k = 0
    · simp only [vseq, hk0, ↓reduceDIte]
      exact separates_self_left G f r
    · simp only [vseq, hk0, ↓reduceDIte]
      set c := (hcut_at (k - 1) (by omega)).choose
      have hc_eq : p.getVert (2 * (k - 1) + 1) = .inr c :=
        (hcut_at (k - 1) (by omega)).choose_spec
      by_cases hfc : f = c.1
      · exact hfc ▸ separates_self_left G c.1 r
      by_cases hrc : r = c.1
      · exact hrc ▸ separates_self_right G f c.1
      obtain ⟨Bm, hBm⟩ := hblk_at m le_rfl
      have hrm : r ∈ (Bm : Set V) := by
        have hadj := p.adj_getVert_succ (i := 2 * m) (by omega)
        have h1 : 2 * m + 1 = p.length := by omega
        rw [hBm, h1, Walk.getVert_length] at hadj
        exact (G.blockCutGraph_adj_block_cutVertex Bm rc).mp hadj
      rw [separates_iff, c.forall_mem_support_iff_blockCutGraph ⟨Bf, hBf⟩ Bm hfBf hrm hfc hrc]
      intro q
      have hlen_c : 2 * (k - 1) + 1 ≤ 2 * m := by
        by_contra hgt
        have hkm : k - 1 = m := by omega
        have : p.getVert (2 * (k - 1) + 1) = .inr rc := by
          have h1 : 2 * (k - 1) + 1 = p.length := by omega
          rw [h1, Walk.getVert_length]
        rw [hc_eq] at this
        exact hrc (congrArg Subtype.val (Sum.inr.inj this)).symm
      have hBm_mem : (.inl Bm : G.BlockCutVertex) ∈ p.support := by
        rw [← hBm]; exact p.getVert_mem_support (2 * m)
      have huniq := (htree.existsUnique_path (.inl ⟨Bf, hBf⟩) (.inl Bm)).unique
        q.bypass_isPath (hp_path.takeUntil hBm_mem)
      have hlen_tu : (p.takeUntil (.inl Bm) hBm_mem).length = 2 * m := by
        have h1 : p.getVert (p.takeUntil (.inl Bm) hBm_mem).length = .inl Bm := by
          have := Walk.getVert_takeUntil (p := p) hBm_mem
            (n := (p.takeUntil (.inl Bm) hBm_mem).length) le_rfl
          rw [Walk.getVert_length] at this
          exact this.symm
        have hle := Walk.length_takeUntil_le_length p hBm_mem
        have hget1 : p.support[(p.takeUntil (.inl Bm) hBm_mem).length]'(by
            rw [Walk.length_support]; omega) = .inl Bm := by
          rw [← Walk.getVert_eq_support_getElem p (by omega)]; exact h1
        have hget2 : p.support[2 * m]'(by rw [Walk.length_support]; omega) = .inl Bm := by
          rw [← Walk.getVert_eq_support_getElem p (by omega)]; exact hBm
        have hinj := (List.nodup_iff_injective_getElem.mp hp_path.support_nodup)
          (a₁ := ⟨(p.takeUntil (.inl Bm) hBm_mem).length, by rw [Walk.length_support]; omega⟩)
          (a₂ := ⟨2 * m, by rw [Walk.length_support]; omega⟩)
          (show p.support[(p.takeUntil (.inl Bm) hBm_mem).length]'(by
              rw [Walk.length_support]; omega) =
            p.support[2 * m]'(by rw [Walk.length_support]; omega) from hget1.trans hget2.symm)
        exact congrArg Fin.val hinj
      have hc_in_tu : (.inr c : G.BlockCutVertex) ∈ (p.takeUntil (.inl Bm) hBm_mem).support := by
        have hgv := Walk.getVert_takeUntil (p := p) hBm_mem
          (n := 2 * (k - 1) + 1) (by omega)
        rw [← hc_eq, ← hgv]
        exact Walk.getVert_mem_support _ _
      rw [← huniq] at hc_in_tu
      exact q.support_bypass_subset_support hc_in_tu
  -- Also `vseq (m + 1) = r`.
  have hvseq_end : vseq (m + 1) le_rfl = r := by
    simp only [vseq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
    have h1 := (hcut_at m le_rfl).choose_spec
    have h2 : p.getVert (2 * m + 1) = .inr rc := by
      rw [← hm, Walk.getVert_length]
    exact congrArg Subtype.val (Sum.inr.inj (h1.symm.trans h2))
  -- Consecutive vertices `vseq k` and `vseq (k + 1)` both lie in block `B_k` at `p.getVert (2 *
  -- k)`!
  have hvseq_same_block : ∀ k (hk : k ≤ m),
      let Bk := (hblk_at k hk).choose
      vseq k (by omega) ∈ (Bk : Set V) ∧ vseq (k + 1) (by omega) ∈ (Bk : Set V) := by
    intro k hk
    dsimp only
    set Bk := (hblk_at k hk).choose
    have hBk_eq : p.getVert (2 * k) = .inl Bk := (hblk_at k hk).choose_spec
    constructor
    · by_cases hk0 : k = 0
      · subst hk0
        simp only [vseq, ↓reduceDIte]
        have h0 : p.getVert 0 = .inl ⟨Bf, hBf⟩ := Walk.getVert_zero p
        have hEq : Bk = ⟨Bf, hBf⟩ := Sum.inl.inj (hBk_eq.symm.trans h0)
        simpa [hEq] using hfBf
      · simp only [vseq, hk0, ↓reduceDIte]
        have hadj := p.adj_getVert_succ (i := 2 * (k - 1) + 1) (by omega)
        have hidx : 2 * (k - 1) + 1 + 1 = 2 * k := by omega
        rw [hidx, (hcut_at (k - 1) (by omega)).choose_spec, hBk_eq] at hadj
        exact (G.blockCutGraph_adj_cutVertex_block _ _).mp hadj
    · simp only [vseq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel]
      have hadj := p.adj_getVert_succ (i := 2 * k) (by omega)
      rw [hBk_eq, (hcut_at k hk).choose_spec] at hadj
      exact (G.blockCutGraph_adj_block_cutVertex _ _).mp hadj
  -- Also `vseq k` separates `f` from `vseq (k + 1)`!
  have hvseq_sep_next : ∀ k (hk : k ≤ m),
      Separates G (vseq k (by omega)) f (vseq (k + 1) (by omega)) := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; simp only [vseq, ↓reduceDIte]; exact separates_self_left G f _
    · -- `vseq k` is a cut-vertex separating `f` from `vseq (k + 1)` because `vseq k` lies on `p`
      -- strictly between `0` and `2 * k + 1`!
      simp only [vseq, hk0, ↓reduceDIte]
      set ck := (hcut_at (k - 1) (by omega)).choose
      set Bk := (hblk_at k hk).choose
      have hck_eq : p.getVert (2 * (k - 1) + 1) = .inr ck :=
        (hcut_at (k - 1) (by omega)).choose_spec
      have hBk_eq : p.getVert (2 * k) = .inl Bk := (hblk_at k hk).choose_spec
      have hnext_in : vseq (k + 1) (by omega) ∈ (Bk : Set V) := (hvseq_same_block k hk).2
      by_cases hfck : f = ck.1
      · exact hfck ▸ separates_self_left G ck.1 _
      by_cases hnext_ck : vseq (k + 1) (by omega) = ck.1
      · exact hnext_ck ▸ separates_self_right G f ck.1
      change Separates G ck.1 f (vseq (k + 1) (by omega))
      rw [separates_iff,
        ck.forall_mem_support_iff_blockCutGraph ⟨Bf, hBf⟩ Bk hfBf hnext_in hfck hnext_ck]
      intro q
      have hBk_mem : (.inl Bk : G.BlockCutVertex) ∈ p.support := by
        rw [← hBk_eq]; exact p.getVert_mem_support (2 * k)
      have huniq := (htree.existsUnique_path (.inl ⟨Bf, hBf⟩) (.inl Bk)).unique
        q.bypass_isPath (hp_path.takeUntil hBk_mem)
      have hlen_tu : (p.takeUntil (.inl Bk) hBk_mem).length = 2 * k := by
        have h1 : p.getVert (p.takeUntil (.inl Bk) hBk_mem).length = .inl Bk := by
          have := Walk.getVert_takeUntil (p := p) hBk_mem
            (n := (p.takeUntil (.inl Bk) hBk_mem).length) le_rfl
          rw [Walk.getVert_length] at this
          exact this.symm
        have hle := Walk.length_takeUntil_le_length p hBk_mem
        have hget1 : p.support[(p.takeUntil (.inl Bk) hBk_mem).length]'(by
            rw [Walk.length_support]; omega) = .inl Bk := by
          rw [← Walk.getVert_eq_support_getElem p (by omega)]; exact h1
        have hget2 : p.support[2 * k]'(by rw [Walk.length_support]; omega) = .inl Bk := by
          rw [← Walk.getVert_eq_support_getElem p (by omega)]; exact hBk_eq
        exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hp_path.support_nodup)
          (a₁ := ⟨(p.takeUntil (.inl Bk) hBk_mem).length, by rw [Walk.length_support]; omega⟩)
          (a₂ := ⟨2 * k, by rw [Walk.length_support]; omega⟩)
          (show p.support[(p.takeUntil (.inl Bk) hBk_mem).length]'(by
              rw [Walk.length_support]; omega) =
            p.support[2 * k]'(by rw [Walk.length_support]; omega) from hget1.trans hget2.symm))
      have hck_in : (.inr ck : G.BlockCutVertex) ∈ (p.takeUntil (.inl Bk) hBk_mem).support := by
        have hgv := Walk.getVert_takeUntil (p := p) hBk_mem
          (n := 2 * (k - 1) + 1) (by omega)
        rw [← hck_eq, ← hgv]
        exact Walk.getVert_mem_support _ _
      rw [← huniq] at hck_in
      exact q.support_bypass_subset_support hck_in
  -- Find the largest index `k ≤ m` with `4 * G.dist f (vseq k) < b`!
  let S_lo : Finset (Fin (m + 2)) :=
    Finset.univ.filter fun i ↦ 4 * G.dist f (vseq i.val (by omega)) < b
  have h0_mem : (⟨0, by omega⟩ : Fin (m + 2)) ∈ S_lo := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [vseq, ↓reduceDIte, SimpleGraph.dist_self, mul_zero]
    omega
  obtain ⟨kmax, hkmax_mem, hkmax_ge⟩ := S_lo.exists_max_image Fin.val ⟨⟨0, by omega⟩, h0_mem⟩
  have hkmax_lt_b : 4 * G.dist f (vseq kmax.val (by omega)) < b :=
    (Finset.mem_filter.mp hkmax_mem).2
  have hkmax_lt : kmax.val ≤ m := by
    by_contra hgt
    have heq : kmax.val = m + 1 := by omega
    have : vseq kmax.val (by omega) = r := by
      have h1 : ∀ h, vseq kmax.val h = vseq (m + 1) le_rfl := by
        intro h; congr 1
      rw [h1 (by omega), hvseq_end]
    rw [this] at hkmax_lt_b
    omega
  -- For `kmax + 1`, `4 * G.dist f (vseq (kmax + 1)) ≥ b`, hence by `hno`, `> 7 * b`!
  have hnext_ge : b ≤ 4 * G.dist f (vseq (kmax.val + 1) (by omega)) := by
    by_contra hlt
    push Not at hlt
    have hmem : (⟨kmax.val + 1, by omega⟩ : Fin (m + 2)) ∈ S_lo := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hlt⟩
    have hle := hkmax_ge ⟨kmax.val + 1, by omega⟩ hmem
    dsimp only at hle
    omega
  have hnext_gt : 7 * b < 4 * G.dist f (vseq (kmax.val + 1) (by omega)) := by
    by_contra hle
    push Not at hle
    exact hno (vseq (kmax.val + 1) (by omega)) (hvseq_cut _ (by omega) (by omega))
      (hvseq_sep _ (by omega)) hnext_ge hle
  have hadd := dist_eq_add_of_separates hG_conn (hvseq_sep_next kmax.val hkmax_lt)
  have hdist_big : 3 * b < 2 * G.dist (vseq kmax.val (by omega)) (vseq (kmax.val + 1) (by omega)) :=
    by omega
  set Bk := (hblk_at kmax.val hkmax_lt).choose
  have ⟨huBk, hvBk⟩ := hvseq_same_block kmax.val hkmax_lt
  have hBk_card3 : 3 ≤ (Bk : Set V).ncard := by
    by_contra hlt3
    push Not at hlt3
    have hle2 : (Bk : Set V).ncard ≤ 2 := by omega
    have hdist_le1 : G.dist (vseq kmax.val (by omega)) (vseq (kmax.val + 1) (by omega)) ≤ 1 := by
      by_cases heq : vseq kmax.val (by omega) = vseq (kmax.val + 1) (by omega)
      · rw [heq, SimpleGraph.dist_self]; omega
      · obtain ⟨w, hwBk, hadj⟩ := Bk.2.exists_adj_of_mem_of_ne huBk hvBk heq
        have hw_eq : w = vseq (kmax.val + 1) (by omega) := by
          by_contra hne_w
          let u1 := vseq kmax.val (by omega)
          let u2 := vseq (kmax.val + 1) (by omega)
          have h3 : ({u1, u2, w} : Set V) ⊆ Bk := by
            intro z hz
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
          have hnc3 : ({u1, u2, w} : Set V).ncard = 3 := by
            rw [Set.ncard_insert_of_notMem, Set.ncard_pair (Ne.symm hne_w)]
            simp [u1, u2, heq, hadj.ne]
          have := Set.ncard_le_ncard h3 (Set.toFinite (Bk : Set V))
          omega
        subst hw_eq
        exact SimpleGraph.dist_le (Walk.cons hadj Walk.nil)
    omega
  have hBk_len : 3 * b < (Bk : Set V).ncard := by
    have h1 := hG_cac.two_mul_dist_le_ncard_of_block Bk.2 hBk_card3 huBk hvBk
    omega
  obtain ⟨v, cG, hcG, hlen, -⟩ := hG_cac.exists_cycle_of_isBlock Bk.2 hBk_card3
  exact ⟨v, cG, hcG, by omega⟩

/-- **Counterexample to literal Lemma 2 without `d(f, r) ≥ 0.25 * b` (`## Formalization Notes`)**:
On the 3-vertex path `0 - 1 - 2` (a tree, hence a cactus graph with articulation point `r = 1`)
with `b = 5`, `f = 0` is a farthest vertex from `r = 1`, there is no articulation point `v` with
`0.25 * b ≤ d(f, v) ≤ 1.75 * b`, yet `G` has no cycle at all. -/
theorem not_lemma2_small_dist :
    ∃ (G : SimpleGraph (Fin 3)) (r f : Fin 3),
      G.Connected ∧ IsCactus G ∧ G.IsCutVertex r ∧
      (∀ u, G.dist r u ≤ G.dist r f) ∧
      (∀ v, G.IsCutVertex v → 5 ≤ 4 * G.dist f v → 4 * G.dist f v ≤ 35 → False) ∧
      (∀ u (c : G.Walk u u), ¬ c.IsCycle) := by
  let G : SimpleGraph (Fin 3) := pathGraph 3
  have hconn : G.Connected := by
    refine ⟨fun x y ↦ ?_⟩
    have to1 : ∀ u : Fin 3, G.Reachable u 1 := by
      intro u
      fin_cases u
      · exact Adj.reachable (by simp [G, pathGraph_adj])
      · exact Reachable.refl _
      · exact Adj.reachable (by simp [G, pathGraph_adj])
    exact (to1 x).trans (to1 y).symm
  have hno_cyc : ∀ (u : Fin 3) (c : G.Walk u u), ¬ c.IsCycle := by
    intro u c hc
    have hlen : 3 ≤ c.length := hc.three_le_length
    have hnod : c.support.tail.Nodup := hc.support_nodup
    -- In `Fin 3`, any cycle of length ≥ 3 must have `c.support.tail.length = c.length ≥ 3`,
    -- and every vertex of `c` has 2 distinct neighbors in `c`, impossible for `0` and `2` of deg 1!
    have hdeg1 : ∀ (a : Fin 3), a = 0 ∨ a = 2 → a ∉ c.support := by
      intro a ha hmem
      let cr := c.rotate a hmem
      have hcr : cr.IsCycle := hc.rotate hmem
      have hlen' : 3 ≤ cr.length := hcr.three_le_length
      have h1 : G.Adj a (cr.getVert 1) := by
        have := cr.adj_getVert_succ (i := 0) (by omega)
        simpa [Walk.getVert_zero] using this
      have h2 : G.Adj (cr.getVert (cr.length - 1)) a := by
        have := cr.adj_getVert_succ (i := cr.length - 1) (by omega)
        have h1' : cr.length - 1 + 1 = cr.length := by omega
        rw [h1', Walk.getVert_length] at this
        exact this
      have hne1 : cr.getVert 1 = 1 := by
        simp only [G, pathGraph_adj] at h1
        rcases ha with rfl | rfl <;> omega
      have hne2 : cr.getVert (cr.length - 1) = 1 := by
        simp only [G, pathGraph_adj] at h2
        rcases ha with rfl | rfl <;> omega
      have hlt1 : 0 < cr.support.tail.length := by simp [Walk.length_support]; omega
      have hlt2 : cr.length - 2 < cr.support.tail.length := by simp [Walk.length_support]; omega
      have hget1 : cr.support.tail[0]'hlt1 = cr.getVert 1 := by
        rw [List.getElem_tail, ← Walk.getVert_eq_support_getElem cr (by omega)]
      have hget2 : cr.support.tail[cr.length - 2]'hlt2 = cr.getVert (cr.length - 1) := by
        rw [List.getElem_tail, ← Walk.getVert_eq_support_getElem cr (by omega)]
        have : cr.length - 2 + 1 = cr.length - 1 := by omega
        rw [this]
      have hinj := (List.nodup_iff_injective_getElem.mp hcr.support_nodup)
        (a₁ := ⟨0, hlt1⟩) (a₂ := ⟨cr.length - 2, hlt2⟩)
        (show cr.support.tail[0]'hlt1 = cr.support.tail[cr.length - 2]'hlt2 by
          rw [hget1, hget2, hne1, hne2])
      have : 0 = cr.length - 2 := congrArg Fin.val hinj
      omega
    have h0 : (0 : Fin 3) ∉ c.support := hdeg1 0 (Or.inl rfl)
    have h2 : (2 : Fin 3) ∉ c.support := hdeg1 2 (Or.inr rfl)
    have hu1 : u = 1 := by
      fin_cases u
      · exact absurd c.start_mem_support h0
      · rfl
      · exact absurd c.start_mem_support h2
    have h1_mem : c.getVert 1 ∈ c.support := c.getVert_mem_support 1
    have hadj : G.Adj u (c.getVert 1) := by
      have := c.adj_getVert_succ (i := 0) (by omega)
      simpa [Walk.getVert_zero] using this
    have h1adj : G.Adj 1 (c.getVert 1) := by
      have : ∀ a, a = 1 → G.Adj a (c.getVert 1) → G.Adj 1 (c.getVert 1) := by
        intro a ha h; exact ha ▸ h
      exact this u hu1 hadj
    have hw_lt : (c.getVert 1).val < 3 := (c.getVert 1).isLt
    have hw0 : (c.getVert 1).val ≠ 0 := fun h ↦ h0 ((Fin.ext (b := (0 : Fin 3)) h) ▸ h1_mem)
    have hw1 : (c.getVert 1).val ≠ 1 := fun h ↦
      G.loopless.irrefl 1 ((Fin.ext (b := (1 : Fin 3)) h) ▸ h1adj)
    have hw2 : (c.getVert 1).val ≠ 2 := fun h ↦ h2 ((Fin.ext (b := (2 : Fin 3)) h) ▸ h1_mem)
    omega
  refine ⟨G, 1, 0, hconn, ?_, ?_, ?_, ?_, hno_cyc⟩
  · rw [isCactus_iff]
    intro u₁ _ c₁ _ hc₁; exact absurd hc₁ (hno_cyc u₁ c₁)
  · rw [isCutVertex_iff_exists_forall_walk_mem_support]
    refine ⟨0, 2, by decide, by decide, hconn.preconnected 0 2, fun p ↦ ?_⟩
    cases p with
    | cons hadj rest =>
      rename_i w
      have hw : w = 1 := by
        simp only [G, pathGraph_adj] at hadj
        omega
      subst hw
      exact List.mem_cons_of_mem _ rest.start_mem_support
  · intro u
    rw [SimpleGraph.dist_pathGraph, SimpleGraph.dist_pathGraph]
    fin_cases u <;> decide
  · intro v hv hlo _
    rw [SimpleGraph.dist_pathGraph] at hlo
    fin_cases v
    · simp at hlo
    · simp at hlo
    · -- `v = 2` is a leaf of `pathGraph 3`, hence NOT a cut-vertex!
      rw [isCutVertex_iff_exists_forall_walk_mem_support] at hv
      obtain ⟨x, y, hx2, hy2, -, hsep⟩ := hv
      fin_cases x <;> fin_cases y
      · have hm := hsep Walk.nil; simp at hm
      · have h01 : G.Adj 0 1 := by simp [G, pathGraph_adj]
        have hm := hsep (Walk.cons h01 Walk.nil); simp at hm
      · exact absurd rfl hy2
      · have h10 : G.Adj 1 0 := by simp [G, pathGraph_adj]
        have hm := hsep (Walk.cons h10 Walk.nil); simp at hm
      · have hm := hsep Walk.nil; simp at hm
      · exact absurd rfl hy2
      · exact absurd rfl hx2
      · exact absurd rfl hx2
      · exact absurd rfl hx2

end Lemma2

end Papers.arxiv_2307_08505
