module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I-Cheng Liao, Hsueh-I Lu, "A Simple
   2-Approximation for Maximum-Leaf Spanning Tree", arXiv:2303.03125,
   https://arxiv.org/abs/2303.03125, DOI: https://doi.org/10.1142/S0129054123420029. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03125.LinearTimeStep
public import Papers.arxiv_2303_03125.Examples
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
public import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 4 Main-Loop Correctness, Potential Analysis, and Headline Theorem 1

This module completes the linear-time Word RAM correctness and amortized runtime analysis of
Section 4 (`main.tex:573-613`) and proves **Theorem 1** (`main.tex:109-113`): a single fixed
width-blind standard-basis Word RAM program computes a 2-approximate maximum-leaf spanning tree of
every connected simple graph `G` on `n ≥ 1` vertices and `m` edges in `O(m)` time.

## Main results

* `Papers.arxiv_2303_03125.mlstProg_spec`: functional correctness, loop safety (`MlstSafe`), and
  linear `memoryCost ≤ 129 * (m + 1)` bound for `mlstProg`.
* `Papers.arxiv_2303_03125.theorem1_linear_time_two_approx`: **Theorem 1** (`main.tex:109-113`):
  there exists a fixed width-blind standard-basis Word RAM program `prog` (`¬prog.ReadsWidth`) and
  constant `C` that, for every connected simple graph `G` on `Fin n` (`1 ≤ n`), every edge-list
  input `inp : GraphInput G`, and every word width `w` with `Fits w (20 + 8 * n + 16 * m)`, halts
  in `≤ C * (m + 1)` steps (hence `≤ 2 * C * m` for `1 ≤ m`) and outputs a parent array whose
  `SimpleGraph.parentGraph` is a 2-approximate maximum-leaf spanning tree of `G`.
* `Papers.arxiv_2303_03125.nonvacuity_theorem1`: unconditional cyclic non-vacuity witness on
  `tightGraph 2` (`Fin 5`, `7` edges, word width `w = 8`).
-/

public section

namespace Papers.arxiv_2303_03125

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization SimpleGraph
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### 4. Main-Loop Induction and Top-Level `mlstProg_spec` -/

private theorem boundedWhile_main_spec {n : ℕ} {G : SimpleGraph (Fin n)} {inp : GraphInput G}
    {c : WramCtx} {a : Fin n} :
    ∀ (k active : ℕ) (s : Memory.State) (st : LoopState inp c a active s),
      st.rank ≤ k →
      let p := boundedWhile (fun (_ : WramCtx) (act : ℕ) => act ≠ 0) mainStepProg c k active
      whileSafe (fun (_ : WramCtx) (act : ℕ) => act ≠ 0) mainStepProg
        (fun _ d t => MainStepExpandSafe d.1 t) 0 c k active s ∧
      Nonempty (LoopState inp c a 0 ((Memory.spec 0).clientState s p)) ∧
      memoryCost p s ≤ st.pot
  | 0, active, s, st, hr => by
    have hact0 : active = 0 := by have := st.active_le_rank; omega
    subst hact0
    dsimp only
    rw [boundedWhile_of_not (fun (_ : WramCtx) (act : ℕ) => act ≠ 0) mainStepProg c 0 0
      (not_not.mpr rfl), clientState_pure, memoryCost_pure]
    exact ⟨not_not.mpr rfl, ⟨st⟩, Nat.zero_le _⟩
  | k + 1, active, s, st, hr => by
    by_cases hact : active ≠ 0
    · obtain ⟨hsafe, st', hrank_lt, hpot_le⟩ := mainStepProg_spec st hact
      obtain ⟨hws_ih, ⟨st_end⟩, hcost_ih⟩ :=
        boundedWhile_main_spec k _ _ st' (by omega)
      dsimp only at hws_ih st_end hcost_ih ⊢
      rw [whileSafe, ite_eq_left hact, boundedWhile, ite_eq_left hact, clientState_bind,
        memoryCost_bind']
      exact ⟨⟨hsafe, hws_ih⟩, ⟨st_end⟩, by omega⟩
    · have hact0 : active = 0 := not_not.mp hact
      subst hact0
      dsimp only
      rw [whileSafe, ite_eq_right hact,
        boundedWhile_of_not (fun (_ : WramCtx) (act : ℕ) => act ≠ 0) mainStepProg c (k + 1) 0 hact,
        clientState_pure, memoryCost_pure]
      exact ⟨trivial, ⟨st⟩, Nat.zero_le _⟩

/-- Degenerate connected graphs where every vertex has degree `< 2` satisfy `n ≤ 2` and equal
`parentGraph (fun _ ↦ 0)`. -/
private theorem connected_of_all_deg_lt_two {n : ℕ} (hn : 1 ≤ n) {G : SimpleGraph (Fin n)}
    (hG : G.Connected) (hdeg : ∀ v : Fin n, (G.neighborSet v).ncard < 2) :
    let zeroFn : Fin n → Fin n := fun _ ↦ ⟨0, hn⟩
    SimpleGraph.parentGraph zeroFn = G ∧
    G.IsSpanningTree (SimpleGraph.parentGraph zeroFn) ∧
    ∀ R : SimpleGraph (Fin n), G.IsSpanningTree R →
      (leafSet R).ncard ≤ 2 * (leafSet (SimpleGraph.parentGraph zeroFn)).ncard := by
  intro zeroFn
  have hn_le2 : n ≤ 2 := by
    by_contra h3
    push Not at h3
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    let v2 : Fin n := ⟨2, by omega⟩
    obtain ⟨p1⟩ := hG v0 v1
    have h0_has : ∃ u : Fin n, G.Adj v0 u := by
      generalize hb : v1 = b at p1
      cases p1 with
      | nil =>
        have : (0 : ℕ) = 1 := congrArg Fin.val hb.symm
        omega
      | @cons _ u _ hadj _ => exact ⟨u, hadj⟩
    obtain ⟨u, h0u⟩ := h0_has
    have hu_uniq : ∀ w : Fin n, G.Adj v0 w → w = u := by
      intro w h0w
      by_contra hne
      have hsub : ({u, w} : Set (Fin n)) ⊆ G.neighborSet v0 := by
        intro z hz
        rcases hz with rfl | rfl
        · exact h0u
        · exact h0w
      have h2 := Set.ncard_pair (Ne.symm hne)
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      have := hdeg v0; omega
    -- Pick a third vertex `w` distinct from `v0` and `u`.
    have hw_ex : ∃ w : Fin n, w ≠ v0 ∧ w ≠ u := by
      by_cases hu1 : u = v1
      · exact ⟨v2, by intro h; have := congrArg Fin.val h; dsimp only [v0, v2] at this; omega,
          by rw [hu1]; intro h; have := congrArg Fin.val h; dsimp only [v1, v2] at this; omega⟩
      · exact ⟨v1, by intro h; have := congrArg Fin.val h; dsimp only [v0, v1] at this; omega,
          Ne.symm hu1⟩
    obtain ⟨w, hw0, hwu⟩ := hw_ex
    obtain ⟨pw⟩ := hG v0 w
    rcases pw.toPath with ⟨q, hpath⟩
    -- In a simple path from `v0` to `w`, the first step must be `v0 → u`, and the second step
    -- gives a neighbor `z ≠ v0` of `u`, so `d_G(u) ≥ 2`.
    generalize ha0 : v0 = a0 at q hpath
    cases q with
    | nil => exact (hw0 ha0.symm).elim
    | @cons _ u1 _ h01 q1 =>
      subst ha0
      have hu1_eq : u1 = u := hu_uniq u1 h01
      subst hu1_eq
      cases q1 with
      | nil => exact (hwu rfl).elim
      | @cons _ z _ huz q2 =>
        have hnd : (Walk.cons h01 (Walk.cons huz q2)).support.Nodup := hpath.support_nodup
        have hz_ne0 : z ≠ v0 := by
          intro hz0; subst hz0
          simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
          exact hnd.1 (Or.inr (Walk.start_mem_support _))
        have hsub : ({v0, z} : Set (Fin n)) ⊆ G.neighborSet u1 := by
          intro x hx
          rcases hx with rfl | rfl
          · exact h01.symm
          · exact huz
        have h2 := Set.ncard_pair (Ne.symm hz_ne0)
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        have := hdeg u1; omega
  have hG_eq : SimpleGraph.parentGraph zeroFn = G := by
    ext x y
    rw [SimpleGraph.parentGraph_adj]
    rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl
    · constructor
      · rintro ⟨hne, _⟩; exact (hne (Subsingleton.elim x y)).elim
      · intro h; exact (G.ne_of_adj h (Subsingleton.elim x y)).elim
    · have h01 : G.Adj 0 1 := by
        obtain ⟨p⟩ := hG 0 1
        cases p with
        | @cons _ z _ h0z _ =>
          have hz1 : z = 1 := by
            fin_cases z
            · exact (G.ne_of_adj h0z rfl).elim
            · rfl
          rwa [← hz1]
      constructor
      · rintro ⟨hne, _⟩
        fin_cases x <;> fin_cases y
        · exact (hne rfl).elim
        · exact h01
        · exact h01.symm
        · exact (hne rfl).elim
      · intro h
        refine ⟨G.ne_of_adj h, ?_⟩
        fin_cases x <;> fin_cases y <;> simp [zeroFn] at h ⊢
  have htree : G.IsTree := by
    refine ⟨hG, fun v p hp ↦ ?_⟩
    have h3 : 3 ≤ p.length := hp.three_le_length
    have hnd := hp.support_nodup
    have hlen : p.support.tail.length = p.length := by
      rw [List.length_tail, Walk.length_support]; omega
    have hcard : p.support.tail.length ≤ n := by
      have := hnd.length_le_card; simpa [Fintype.card_fin] using this
    omega
  refine ⟨hG_eq, ⟨le_of_eq hG_eq, hG_eq ▸ htree⟩, fun R hR ↦ ?_⟩
  have hRG : R = G := by
    ext x y
    constructor
    · exact fun h ↦ hR.1 h
    · intro h
      have hne : x ≠ y := G.ne_of_adj h
      rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl
      · exact (hne (Subsingleton.elim x y)).elim
      · have hR01 : R.Adj 0 1 := by
          obtain ⟨p⟩ := hR.2.connected 0 1
          cases p with
          | @cons _ z _ h0z _ =>
            have hz1 : z = 1 := by
              fin_cases z
              · exact (R.ne_of_adj h0z rfl).elim
              · rfl
            rwa [← hz1]
        fin_cases x <;> fin_cases y
        · exact (hne rfl).elim
        · exact hR01
        · exact hR01.symm
        · exact (hne rfl).elim
  rw [hG_eq, hRG]; omega

/-- Complete functional correctness, safety (`MlstSafe`), and linear `memoryCost` specification of
`mlstProg` for every connected simple graph `G` on `Fin n` (`1 ≤ n`). -/
theorem mlstProg_spec {n w : ℕ} (hn : 1 ≤ n) {G : SimpleGraph (Fin n)} (hG : G.Connected)
    (inp : GraphInput G) (hfit : Fits w (20 + 8 * n + 16 * inp.edges.length)) :
    let words := encodeGraphInput inp
    let m := inp.edges.length
    let s0 := Memory.State.init words
    let pBase := (Memory.spec 0).clientResult s0 (mlstProg (n, m))
    let sEnd := (Memory.spec 0).clientState s0 (mlstProg (n, m))
    let T := SimpleGraph.parentGraph (decodeParent n pBase sEnd.mem)
    MlstSafe w (n, m) s0 ∧
    memoryCost (mlstProg (n, m)) s0 ≤ 129 * (m + 1) ∧
    G.IsSpanningTree T ∧
    ∀ R : SimpleGraph (Fin n), G.IsSpanningTree R →
      (leafSet R).ncard ≤ 2 * (leafSet T).ncard := by
  intro words m s0 pBase sEnd T
  have hfr0 : s0.frontier = 3 + 2 * m := by
    dsimp only [s0, Memory.State.init, words]; rw [length_encodeGraphInput]; omega
  let c : WramCtx := ⟨n, m, s0.frontier⟩
  have hfit_alloc : Fits w (s0.frontier + scratchSize n m) := by
    rw [hfr0]; simp only [scratchSize_eq_add]; exact hfit.of_le (by omega)
  have hnm : n ≤ m + 1 := vertex_le_edges_add_one hG inp
  let sInit : Memory.State := ⟨s0.mem, s0.frontier + scratchSize n m⟩
  let s1 := (Memory.spec 0).clientState sInit (initGraphProg c)
  obtain ⟨hs1, hd1, hmeta1, hinT1, hpar1⟩ := initGraphProg_spec inp
  have hcost_init := memoryCost_initGraphProg_le c sInit
  have hcost_find := memoryCost_findRootProg_le c s1
  let root := (Memory.spec 0).clientResult s1 (findRootProg c)
  have hroot_spec := findRootProg_spec hd1
  rcases hroot_spec with ⟨hroot_lt, hr_lt, hdeg_root⟩ | ⟨hroot_eq, hall_lt2⟩
  · -- Non-degenerate branch: `root < n` with `2 ≤ d_G(a)`.
    let a : Fin n := ⟨root, hr_lt⟩
    have hadd_spec := addVertexProg_spec hs1 hd1 a a 0 (fun h ↦ absurd h (by decide))
    let s2 := (Memory.spec 0).clientState s1 (addVertexProg (c, ((a.1, a.1), 0)))
    obtain ⟨hs2, hd2, hinTa, hpara, hoth_a, hpres_a, _, hcost_add⟩ := hadd_spec
    have hw2t_s2 : s2.mem (w2TailAddr c) = 0 := by
      have := hpres_a rfl (w2TailAddr c)
        (Or.inl (by simp only [c, s0, words, headerAddr_offsets, vertexAddr_offsets]; omega))
      rw [this]; exact hmeta1 1 (by decide)
    have hw2h_s2 : s2.mem (w2HeadAddr c) = 0 := by
      have := hpres_a rfl (w2HeadAddr c)
        (Or.inl (by simp only [c, s0, words, headerAddr_offsets, vertexAddr_offsets]; omega))
      rw [this]; exact hmeta1 0 (by decide)
    have hw1h_s2 : s2.mem (w1HeadAddr c) = 0 := by
      have := hpres_a rfl (w1HeadAddr c)
        (Or.inl (by simp only [c, s0, words, headerAddr_offsets, vertexAddr_offsets]; omega))
      rw [this]; exact hmeta1 2 (by decide)
    have hw1t_s2 : s2.mem (w1TailAddr c) = 0 := by
      have := hpres_a rfl (w1TailAddr c)
        (Or.inl (by simp only [c, s0, words, headerAddr_offsets, vertexAddr_offsets]; omega))
      rw [this]; exact hmeta1 3 (by decide)
    have hw0t_s2 : s2.mem (w0TopAddr c) = 0 := by
      have := hpres_a rfl (w0TopAddr c)
        (Or.inl (by simp only [c, s0, words, headerAddr_offsets, vertexAddr_offsets]; omega))
      rw [this]; exact hmeta1 4 (by decide)
    have hS2_eq : insert a (∅ : Set (Fin n)) = (G.singletonSubgraph a).verts := by
      ext x; simp [SimpleGraph.singletonSubgraph_verts]
    have hVout_le : s2.mem (w2TailAddr c) +
        {x : Fin n | x ∉ insert a (∅ : Set (Fin n)) ∧ G.Adj a x}.ncard ≤ n := by
      rw [hw2t_s2, Nat.zero_add]
      calc
        {x : Fin n | x ∉ insert a (∅ : Set (Fin n)) ∧ G.Adj a x}.ncard ≤
            (Set.univ : Set (Fin n)).ncard :=
          Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
        _ = n := by rw [Set.ncard_univ, Nat.card_fin]
    let s3 := (Memory.spec 0).clientState s2 (expandProg (c, a.1))
    obtain ⟨hexp_term, hs3, hd3,
      ⟨nv, hnv_nd, hnv_mem, hnv_tail, hnv_arr, _, hnv_cost⟩,
      hinT3, hoth3, hw2h3, hw1h3, hw1t3, hw0t3, _, _⟩ :=
      expandProg_spec hs2 hd2 a (Set.mem_insert a ∅) hVout_le
    -- Build the initial 1-step `PartialTrace` (root `a` expanded in `W2`).
    let pt0 : PartialTrace G a :=
      { steps := 0
        tree := fun _ ↦ G.singletonSubgraph a
        expanded := fun i ↦ nomatch i
        tree_zero := rfl
        tree_succ := fun i ↦ nomatch i
        joined := [a]
        joined_nodup := List.nodup_singleton a
        joined_mem := fun v ↦ by simp [SimpleGraph.singletonSubgraph_verts]
        joined_step_lt := fun i ↦ nomatch i
        choice_rule := fun i ↦ nomatch i }
    have hcur0 : pt0.curTree = G.singletonSubgraph a := pt0.curTree_of_steps_zero rfl
    have ha_W2 : a ∈ W2 G pt0.curTree := by
      refine ⟨by rw [hcur0]; rfl, ?_⟩
      have hout : outsideNeighbors G pt0.curTree a = G.neighborSet a := by
        ext x
        rw [hcur0, mem_outsideNeighbors, SimpleGraph.singletonSubgraph_verts,
          Set.mem_singleton_iff, mem_neighborSet]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨G.ne_of_adj h.symm, h⟩⟩
      rw [hout]; exact hdeg_root
    have hnv_mem0 : ∀ x : Fin n, x ∈ nv ↔ x ∈ outsideNeighbors G pt0.curTree a := fun x ↦ by
      rw [hnv_mem, hcur0, mem_outsideNeighbors, SimpleGraph.singletonSubgraph_verts]
      simp
    let pt1 := pt0.extend a (by rw [hcur0]; rfl) nv hnv_nd hnv_mem0
      ⟨fun _ ↦ ha_W2, fun h2e _ ↦ (h2e ▸ ha_W2).elim, fun h2e _ ↦ (h2e ▸ ha_W2).elim⟩
    have hcur1 : pt1.curTree = expandSubgraph G (G.singletonSubgraph a) a :=
      (pt0.curTree_extend ..).trans (by rw [hcur0])
    have hverts1 : pt1.curTree.verts =
        insert a (∅ : Set (Fin n)) ∪
          {x : Fin n | x ∉ insert a (∅ : Set (Fin n)) ∧ G.Adj a x} := by
      rw [hcur1, verts_expandSubgraph G (show a ∈ (G.singletonSubgraph a).verts from rfl)]
      ext x
      rw [Set.mem_union, Set.mem_union, mem_outsideNeighbors, SimpleGraph.singletonSubgraph_verts]
      simp
    have hpar0 : (∀ x ∈ (G.singletonSubgraph a).verts, s2.mem (parentAddr c x.1) < n) ∧
        (∀ x ∈ (G.singletonSubgraph a).verts, ∀ (h : s2.mem (parentAddr c x.1) < n),
          (⟨s2.mem (parentAddr c x.1), h⟩ : Fin n) ∈ (G.singletonSubgraph a).verts) ∧
        (∀ x y : Fin n, (G.singletonSubgraph a).Adj x y ↔
          x ≠ y ∧ x ∈ (G.singletonSubgraph a).verts ∧ y ∈ (G.singletonSubgraph a).verts ∧
          (s2.mem (parentAddr c x.1) = y.1 ∨ s2.mem (parentAddr c y.1) = x.1)) := by
      refine ⟨fun x hx ↦ ?_, fun x hx h ↦ ?_, fun x y ↦ ?_⟩
      · have hxa : x = a := by simpa [SimpleGraph.singletonSubgraph_verts] using hx
        subst hxa; rw [hpara]; exact a.2
      · have hxa : x = a := by simpa [SimpleGraph.singletonSubgraph_verts] using hx
        subst hxa
        have : (⟨s2.mem (parentAddr c a.1), h⟩ : Fin n) = a := Fin.ext hpara
        rw [this]; rfl
      · simp only [SimpleGraph.singletonSubgraph_adj, SimpleGraph.singletonSubgraph_verts,
          Set.mem_singleton_iff]
        exact ⟨False.elim, fun ⟨hne, hxa, hya, _⟩ ↦ hne (hxa.trans hya.symm)⟩
    have hpar1_ext := parent_inv_after_expand (show a ∈ (G.singletonSubgraph a).verts from rfl)
      hpar0.1 hpar0.2.1 hpar0.2.2
      (fun x hx ↦ (hinT3 x (by
        rw [mem_outsideNeighbors, SimpleGraph.singletonSubgraph_verts] at hx
        simpa using hx)).2)
      (fun x hx ↦ (hoth3 x (by
        rw [mem_outsideNeighbors, SimpleGraph.singletonSubgraph_verts] at hx
        simpa using hx)).2)
    let st3 : LoopState inp c a 1 s3 :=
      { pt := pt1
        q2 := nv
        q1 := []
        q0 := []
        active_le := le_rfl
        static_inv := hs3
        dyn_inv := by rw [hverts1]; exact hd3
        parent_lt := by rw [hcur1]; exact hpar1_ext.1
        parent_mem := by rw [hcur1]; exact hpar1_ext.2.1
        parent_adj := by rw [hcur1]; exact hpar1_ext.2.2
        w2t_eq := by
          rw [hnv_tail, hw2t_s2]
          change 0 + nv.length + 1 = ([a] ++ nv).length
          simp
        w2h_le := by rw [hw2h3, hw2h_s2]; exact Nat.zero_le _
        w1t_le := by rw [hw1t3, hw1t_s2, hw2h3, hw2h_s2]
        w1h_le := by rw [hw1h3, hw1h_s2, hw1t3, hw1t_s2]
        w0t_le := by rw [hw0t3, hw0t_s2, hw1h3, hw1h_s2]
        q2_len := by rw [hnv_tail, hw2t_s2, hw2h3, hw2h_s2]; omega
        q2_arr := fun i hi ↦ by
          rw [hw2h3, hw2h_s2, ← hw2t_s2]
          exact hnv_arr i hi
        q1_len := by rw [hw1t3, hw1t_s2, hw1h3, hw1h_s2]; simp
        q1_arr := fun i hi ↦ by simp at hi
        q0_len := by rw [hw0t3, hw0t_s2]; simp
        q0_arr := fun i hi ↦ by simp at hi
        sublist_joined := by
          change ([] ++ [] ++ nv).Sublist ([a] ++ nv)
          exact List.sublist_cons_self a nv
        covered := fun x hx hpos ↦ by
          rw [hverts1] at hx
          rcases hx with hx0 | hxnew
          · have hxa : x = a := by simpa using hx0
            subst hxa
            exfalso
            obtain ⟨y, hy_not, hadj⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
            exact hy_not (by
              rw [hverts1]
              by_cases hya : y = a
              · exact Or.inl (by simp [hya])
              · exact Or.inr ⟨by simp [hya], hadj⟩)
          · simpa using (hnv_mem x).mpr hxnew
        q1_deg := fun x hx ↦ by simp at hx
        q0_spec := fun x hx ↦ by simp at hx
        inactive_empty := fun h ↦ absurd h (by decide) }
    have hrank3 : st3.rank ≤ 4 * c.n + 1 :=
      st3.rank_le_of_init rfl rfl (by change ([a] ++ nv).length = 1 + nv.length; simp; omega)
    obtain ⟨hmain_safe, ⟨stEnd⟩, hcost_main⟩ :=
      boundedWhile_main_spec (4 * c.n + 1) 1 s3 st3 hrank3
    have hmlst_safe : MlstSafe w (n, m) s0 := by
      refine ⟨by omega, hfit_alloc, fun _ ↦ ⟨hs1.allAdjTerminate, hexp_term, hmain_safe⟩⟩
    have hev := mlstProg_eval_of_lt (n := n) (m := m) (s0 := s0) hroot_lt
    have hmlst_st : sEnd = (Memory.spec 0).clientState s3
        (boundedWhile (fun (_ : WramCtx) (act : ℕ) => act ≠ 0) mainStepProg c (4 * c.n + 1) 1) :=
      hev.1
    have hmlst_res : pBase = parentAddr c 0 := hev.2.1
    have hmlst_cost : memoryCost (mlstProg (n, m)) s0 ≤ 129 * (m + 1) := by
      have hmc : memoryCost (mlstProg (n, m)) s0 =
          1 + (memoryCost (initGraphProg c) sInit +
            (memoryCost (findRootProg c) s1 +
              (memoryCost (addVertexProg (c, ((a.1, a.1), 0))) s1 +
                (memoryCost (expandProg (c, a.1)) s2 +
                  memoryCost (boundedWhile (fun (_ : WramCtx) (act : ℕ) => act ≠ 0)
                    mainStepProg c (4 * c.n + 1) 1) s3)))) := hev.2.2
      rw [hmc]
      rw [map_cost_sum_eq] at hnv_cost
      have hdeg_le : degSum G ([a] ++ nv) ≤ totalDeg G := degSum_le_totalDeg G st3.pt.joined_nodup
      have htot := totalDeg_eq_two_mul_edges inp
      have hds_eq : degSum G ([a] ++ nv) = (G.neighborSet a).ncard + degSum G nv :=
        degSum_cons G a nv
      have hlen_nv : nv.length ≤ n := by
        have := st3.joined_length_le
        change ([a] ++ nv).length ≤ n at this; simp at this; omega
      have hcn : c.n = n := rfl
      have hcm : c.m = m := rfl
      have hpot3 : st3.pot ≤ 14 * (4 * n + 1) + 13 * (totalDeg G - degSum G ([a] ++ nv)) :=
        st3.pot_le_of_rank_le hrank3
      rw [hcn, hcm] at hcost_init
      rw [hcn] at hcost_find
      change memoryCost (addVertexProg (c, ((a.1, a.1), 0))) s1 ≤ _ at hcost_add
      change memoryCost (expandProg (c, a.1)) s2 ≤ _ at hnv_cost
      omega
    obtain ⟨hq2_e, hq1_e, hq0_e⟩ := stEnd.inactive_empty rfl
    have hverts_univ : stEnd.pt.curTree.verts = Set.univ :=
      stEnd.verts_univ_of_empty hG hq2_e hq1_e hq0_e
    let tr : TreeAlgoTrace G a := stEnd.pt.toTreeAlgoTrace hdeg_root hverts_univ
    have hT_eq : T = tr.outputTree := by
      ext x y
      dsimp only [T]
      rw [SimpleGraph.parentGraph_adj, tr.outputTree_adj_iff]
      change (x ≠ y ∧ (decodeParent n pBase sEnd.mem x = y ∨
        decodeParent n pBase sEnd.mem y = x)) ↔ stEnd.pt.curTree.Adj x y
      rw [stEnd.parent_adj x y]
      have hxT : x ∈ stEnd.pt.curTree.verts := by rw [hverts_univ]; trivial
      have hyT : y ∈ stEnd.pt.curTree.verts := by rw [hverts_univ]; trivial
      have hxlt : sEnd.mem (parentAddr c x.1) < n := hmlst_st ▸ stEnd.parent_lt x hxT
      have hylt : sEnd.mem (parentAddr c y.1) < n := hmlst_st ▸ stEnd.parent_lt y hyT
      have hdec : ∀ z : Fin n, sEnd.mem (parentAddr c z.1) < n →
          (decodeParent n pBase sEnd.mem z).1 = sEnd.mem (parentAddr c z.1) := fun z hz ↦ by
        have haddr : pBase + z.1 = parentAddr c z.1 := by rw [hmlst_res]
        exact (decodeParent_val_of_lt (haddr ▸ hz)).trans (by rw [haddr])
      rw [hmlst_st] at hxlt hylt
      constructor
      · rintro ⟨hne, hpx | hpy⟩
        · refine ⟨hne, hxT, hyT, Or.inl ?_⟩
          have := congrArg Fin.val hpx
          rw [hdec x (hmlst_st ▸ hxlt), hmlst_st] at this
          exact this
        · refine ⟨hne, hxT, hyT, Or.inr ?_⟩
          have := congrArg Fin.val hpy
          rw [hdec y (hmlst_st ▸ hylt), hmlst_st] at this
          exact this
      · rintro ⟨hne, _, _, hpx | hpy⟩
        · refine ⟨hne, Or.inl (Fin.ext ?_)⟩
          rw [hdec x (hmlst_st ▸ hxlt), hmlst_st]; exact hpx
        · refine ⟨hne, Or.inr (Fin.ext ?_)⟩
          rw [hdec y (hmlst_st ▸ hylt), hmlst_st]; exact hpy
    rw [hT_eq]
    exact ⟨hmlst_safe, hmlst_cost, tr.isSpanningTree_outputTree,
      fun R hR ↦ tr.two_approx_of_trace hR⟩
  · -- Degenerate branch: `root = n`, every vertex has degree `< 2`, `fillRange` writes `0`.
    have hroot_eq' : root = n := hroot_eq
    have hroot_not : ¬(root < n) := by omega
    have hmlst_safe : MlstSafe w (n, m) s0 :=
      ⟨by omega, hfit_alloc, fun hlt ↦ (hroot_not hlt).elim⟩
    have hev := mlstProg_eval_of_not_lt (n := n) (m := m) (s0 := s0) hroot_not
    have hmlst_st : sEnd = (Memory.spec 0).clientState s1 (fillRange ((parentAddr c 0, 0), n)) :=
      hev.1
    have hmlst_res : pBase = parentAddr c 0 := hev.2.1
    have hmlst_cost : memoryCost (mlstProg (n, m)) s0 ≤ 129 * (m + 1) := by
      have hmc : memoryCost (mlstProg (n, m)) s0 =
          1 + (memoryCost (initGraphProg c) sInit +
            (memoryCost (findRootProg c) s1 +
              memoryCost (fillRange ((parentAddr c 0, 0), n)) s1)) := hev.2.2
      have hcost_fill := memoryCost_fillRange_le (parentAddr c 0) 0 n s1
      have hcn : c.n = n := rfl
      have hcm : c.m = m := rfl
      rw [hcn, hcm] at hcost_init
      rw [hcn] at hcost_find
      rw [hmc]
      omega
    have hdec_zero : decodeParent n pBase sEnd.mem = fun _ ↦ ⟨0, hn⟩ := by
      ext v
      have hfill := (fillRange_spec (parentAddr c 0) 0 n s1).1 v.1 v.2
      have haddr : pBase + v.1 = parentAddr c 0 + v.1 := by rw [hmlst_res]
      exact (decodeParent_val_of_lt (by rw [haddr, hmlst_st, hfill]; exact hn)).trans
        (by rw [haddr, hmlst_st, hfill])
    have hdeg := connected_of_all_deg_lt_two hn hG hall_lt2
    have hT_eq : T = SimpleGraph.parentGraph (fun _ ↦ ⟨0, hn⟩) := by
      dsimp only [T]; rw [hdec_zero]
    rw [hT_eq]
    exact ⟨hmlst_safe, hmlst_cost, hdeg.2.1, hdeg.2.2⟩

/-! ### 5. Headline Theorem 1 (`main.tex:109-113`) and Non-Vacuity Witness -/

/-- **Theorem 1 (Liao–Lu, `main.tex:109-113`)**:
There exists a fixed width-blind standard-basis Word RAM program `prog` (`¬prog.ReadsWidth`) and a
universal constant `C : ℕ` such that for every `n ≥ 1`, every connected simple graph `G` on
`Fin n`, every undirected edge-list representation `inp : GraphInput G`, and every word width `w`
with `Fits w (20 + 8 * n + 16 * inp.edges.length)`:
running `prog` on `State.init (encodeGraphInput inp)` halts in `t + 1 ≤ C * (inp.edges.length + 1)`
steps (hence `O(m)` time, and `≤ 2 * C * inp.edges.length` whenever `1 ≤ inp.edges.length`),
returning the base address `parentBase` of a parent array in final memory whose
`SimpleGraph.parentGraph` is a spanning tree `T` of `G` achieving the 2-approximation ratio
`|L(R)| ≤ 2 * |L(T)|` against every spanning tree `R` of `G`. -/
theorem theorem1_linear_time_two_approx :
    ∃ r C pc : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧
      ∃ frontier : Fin r,
      ∀ (n w : ℕ), 1 ≤ n →
        ∀ (G : SimpleGraph (Fin n)), G.Connected →
        ∀ (inp : GraphInput G),
          Fits w (20 + 8 * n + 16 * inp.edges.length) →
          ∃ (y : Data r) (t parentBase : ℕ),
            Runs w prog (State.init (encodeGraphInput inp)) ⟨pc, y⟩ t ∧
            step w prog ⟨pc, y⟩ = .halt parentBase ∧
            t + 1 ≤ C * (inp.edges.length + 1) ∧
            let T := SimpleGraph.parentGraph
              (decodeParent n parentBase (memoryState frontier y).mem)
            G.IsSpanningTree T ∧
            ∀ R : SimpleGraph (Fin n), G.IsSpanningTree R →
              (leafSet R).ncard ≤ 2 * (leafSet T).ncard := by
  obtain ⟨r, C₀, pc, prog, hnw, frontier, out, hrun⟩ :=
    mlstProg_realizes.exists_standard_basis_init_program_state_from_words (0 : Fin 1)
  refine ⟨r, 130 * C₀ + 1, pc, prog, hnw, frontier, fun n w hn G hG inp hfit ↦ ?_⟩
  let words := encodeGraphInput inp
  let m := inp.edges.length
  let s0 := Memory.State.init words
  have hlen : words.length = 2 + 2 * m := length_encodeGraphInput inp
  have hfr0 : s0.frontier = 3 + 2 * m := by
    dsimp only [s0, Memory.State.init, words]; rw [hlen]; omega
  have hinp_words : ∀ j : Fin (WordEncoding.width (ℕ × ℕ)),
      words.getD j.val 0 = WordEncoding.encode (n, m) j := by
    intro j
    fin_cases j
    · exact encodeGraphInput_getD_zero inp
    · exact encodeGraphInput_getD_one inp
  have hfit_len : Fits w (words.length + 1) := hfit.of_le (by omega)
  have hfit_in : InputFits w words := inputFits_encodeGraphInput inp hfit
  have hspec := mlstProg_spec hn hG inp hfit
  have hwf0 : Memory.WellFormed w s0 := Memory.wellFormed_init hfit_in hfit_len
  have hvh : (Memory.spec w).ValidHistory s0 ((Memory.spec w).clientHistory s0 (mlstProg (n, m))) :=
    validHistory_mlstProg hwf0 (by omega)
      (by rw [hfr0]; simp only [scratchSize_eq_add]; exact hfit.of_le (by omega))
  have hwidth : WordEncoding.width (ℕ × ℕ) ≤ words.length := by
    change 2 ≤ words.length; omega
  obtain ⟨y, t, hruns, hhalt, hmem, _, htime⟩ :=
    hrun w (n, m) words hinp_words hwidth hfit_len hfit_in hspec.1 hvh
  have hres_w : (Memory.spec w).clientResult s0 (mlstProg (n, m)) =
      (Memory.spec 0).clientResult s0 (mlstProg (n, m)) :=
    clientResult_width w (mlstProg (n, m)) s0
  have hst_w : (Memory.spec w).clientState s0 (mlstProg (n, m)) =
      (Memory.spec 0).clientState s0 (mlstProg (n, m)) :=
    clientState_width w (mlstProg (n, m)) s0
  refine ⟨y, t, (Memory.spec 0).clientResult s0 (mlstProg (n, m)), hruns, ?_, ?_, ?_, ?_⟩
  · change step w prog ⟨pc, y⟩ = .halt ((Memory.spec w).clientResult s0 (mlstProg (n, m))) at hhalt
    rw [hres_w] at hhalt
    exact hhalt
  · have hmc : memoryCost (mlstProg (n, m)) s0 ≤ 129 * (m + 1) := hspec.2.1
    have htime' : t + 1 ≤ C₀ * (memoryCost (mlstProg (n, m)) s0 + 1) + 1 := by
      simpa [s0] using htime
    calc
      t + 1 ≤ C₀ * (memoryCost (mlstProg (n, m)) s0 + 1) + 1 := htime'
      _ ≤ C₀ * (129 * (m + 1) + 1) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left C₀ (by omega)) 1
      _ ≤ C₀ * (130 * (m + 1)) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left C₀ (by omega)) 1
      _ ≤ (130 * C₀ + 1) * (m + 1) := by
        have h1 : C₀ * (130 * (m + 1)) = 130 * C₀ * (m + 1) := by ring
        have h2 : (130 * C₀ + 1) * (m + 1) = 130 * C₀ * (m + 1) + (m + 1) := by ring
        omega
  · rw [hmem, hst_w]; exact hspec.2.2.1
  · rw [hmem, hst_w]; exact hspec.2.2.2

/-- **Unconditional Cyclic Non-Vacuity Witness for Theorem 1**:
`tightGraph 2` (`Fin 5`, `7` edges, containing triangle `0-1-2`) satisfies all hypotheses of
`theorem1_linear_time_two_approx` at concrete word width `w = 8`
(`20 + 8 * 5 + 16 * 7 = 172 < 256`). -/
theorem nonvacuity_theorem1 :
    ∃ (n w : ℕ) (_ : 1 ≤ n) (G : SimpleGraph (Fin n)) (inp : GraphInput G),
      G.Connected ∧
      Fits w (20 + 8 * n + 16 * inp.edges.length) ∧
      (∃ u v z : Fin n, G.Adj u v ∧ G.Adj v z ∧ G.Adj z u) := by
  let edges : List (Fin 5 × Fin 5) := [(1, 0), (1, 2), (1, 3), (1, 4), (0, 2), (2, 3), (2, 4)]
  have hloopless : ∀ p ∈ edges, p.1 ≠ p.2 := by decide
  have hnodup : edges.Pairwise fun e₁ e₂ ↦ s(e₁.1, e₁.2) ≠ s(e₂.1, e₂.2) := by decide
  have hadj : ∀ u v : Fin 5, (tightGraph 2).Adj u v ↔ (u, v) ∈ edges ∨ (v, u) ∈ edges := by
    intro u v
    fin_cases u <;> fin_cases v
    all_goals first
      | exact ⟨fun h ↦ by
          rw [tightGraph_adj_iff] at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
            ⟨i, hi1, hik, ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩⟩ <;> dsimp only at * <;> omega,
          fun h ↦ by exfalso; revert h; decide⟩
      | exact ⟨fun _ ↦ by decide, fun _ ↦ Or.inl ⟨rfl, by decide⟩⟩
      | exact ⟨fun _ ↦ by decide, fun _ ↦ Or.inr (Or.inl ⟨rfl, by decide⟩)⟩
      | exact ⟨fun _ ↦ by decide, fun _ ↦ Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      | exact ⟨fun _ ↦ by decide, fun _ ↦ Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
      | exact ⟨fun _ ↦ by decide, fun _ ↦
          Or.inr (Or.inr (Or.inr (Or.inr ⟨1, le_rfl, by decide, Or.inl ⟨rfl, Or.inl rfl⟩⟩)))⟩
      | exact ⟨fun _ ↦ by decide, fun _ ↦
          Or.inr (Or.inr (Or.inr (Or.inr ⟨1, le_rfl, by decide, Or.inl ⟨rfl, Or.inr rfl⟩⟩)))⟩
      | exact ⟨fun _ ↦ by decide, fun _ ↦
          Or.inr (Or.inr (Or.inr (Or.inr ⟨1, le_rfl, by decide, Or.inr ⟨rfl, Or.inl rfl⟩⟩)))⟩
      | exact ⟨fun _ ↦ by decide, fun _ ↦
          Or.inr (Or.inr (Or.inr (Or.inr ⟨1, le_rfl, by decide, Or.inr ⟨rfl, Or.inr rfl⟩⟩)))⟩
  let inp : GraphInput (tightGraph 2) := ⟨edges, hloopless, hnodup, hadj⟩
  have hconn : (tightGraph 2).Connected := (tightness_family 2 le_rfl).1
  have hfit : Fits 8 (20 + 8 * 5 + 16 * inp.edges.length) := by
    change 20 + 8 * 5 + 16 * 7 < 2 ^ 8
    decide
  refine ⟨5, 8, by decide, tightGraph 2, inp, hconn, hfit, 0, 1, 2, ?_, ?_, ?_⟩
  · exact Or.inr (Or.inl ⟨rfl, by decide⟩)
  · exact Or.inl ⟨rfl, by decide⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))


end Papers.arxiv_2303_03125
