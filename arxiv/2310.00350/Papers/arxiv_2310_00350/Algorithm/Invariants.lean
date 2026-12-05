module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Bobrowski, Primoz Skraba,
   "Cluster-Persistence for Weighted Graphs", arXiv:2310.00350v1,
   https://arxiv.org/abs/2310.00350v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00350.Algorithm.Core

import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Loop Invariants, Spanning-Tree Optimality, and Vertex Filtration Correctness

This module establishes the inductive loop invariants (`OnePassMstInv`, `OnePassInv`) for the
repaired Section 4 one-pass union-find algorithm (`main.tex` lines 156–265) of Bobrowski–Skraba,
*Cluster-Persistence for Weighted Graphs* (`arXiv:2310.00350v1`), and derives:

1. Spanning-forest and spanning-tree correctness (`onePassRun_mst_isSpanningForest`,
   `onePassRun_mstEdgeFinset_card_le`, `onePassRun_mst_isSpanningTree`).
2. Minimum spanning tree optimality for both standard weights ($k = 1$) and $k$-cluster edge
   weights (`onePassRun_mst_min_cost_standard`, `onePassRun_mst_min_cost_kCluster`, Lemma 4.2).
3. Exact vertex filtration recovery (`onePassRun_tau_eq_kClusterVertexTime`,
   `onePassRunZeroInit_one_tau_eq_kClusterVertexTime`), canonical root minimality
   (`onePassRun_root_eq_canonicalComponentRep`, `onePassRun_tau_root_le`), and the $O(|V|)$
   vertex-update bound (`onePassRun_tauUpdates_eq_card_ne_top`, `onePassRun_tauUpdates_le_card`).

## Main declarations

- `Papers.arxiv_2310_00350.OnePassMstInv`, `Papers.arxiv_2310_00350.OnePassInv`,
  `Papers.arxiv_2310_00350.onePassInv_step`, `Papers.arxiv_2310_00350.onePassInv_foldl`,
  `Papers.arxiv_2310_00350.onePassInv_foldl_zeroInit`: inductive union-find invariants.
- `Papers.arxiv_2310_00350.onePassRun_mst_isSpanningForest`,
  `Papers.arxiv_2310_00350.onePassRun_mstEdgeFinset_card_le`,
  `Papers.arxiv_2310_00350.onePassRun_mst_isSpanningTree`,
  `Papers.arxiv_2310_00350.onePassRun_mst_min_cost_standard`,
  `Papers.arxiv_2310_00350.onePassRun_mst_min_cost_kCluster`: MST optimality theorems.
- `Papers.arxiv_2310_00350.onePassRun_tau_eq_kClusterVertexTime`,
  `Papers.arxiv_2310_00350.onePassRun_root_eq_canonicalComponentRep`,
  `Papers.arxiv_2310_00350.onePassRun_tau_root_le`,
  `Papers.arxiv_2310_00350.onePassRun_tauUpdates_eq_card_ne_top`,
  `Papers.arxiv_2310_00350.onePassRun_tauUpdates_le_card`,
  `Papers.arxiv_2310_00350.onePassRunZeroInit_one_tau_eq_kClusterVertexTime`: vertex filtration,
  canonical root, and update-count correctness theorems.

## Source correspondence

- `main.tex` Section 4 (`sec:alg`, lines 156–265, Algorithm 1 & Lemma 4.2).

## Formalization Notes

- Uses the repaired condition `SIZE(u) + SIZE(v) ≥ k` (fixing literal `> k` at `main.tex:223`);
  see `Papers.arxiv_2310_00350.Algorithm.Counterexample` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2310_00350

open SimpleGraph NNReal

universe u

section LoopInvariants

variable {V : Type u}

/-- Reachability characterization after adjoining a single undirected edge `s(u, v)`. -/
private lemma reachable_sup_edge_iff {H : SimpleGraph V} {u v : V} (huv : u ≠ v) (x y : V) :
    (H ⊔ SimpleGraph.edge u v).Reachable x y ↔
      H.Reachable x y ∨
        (H.Reachable x u ∧ H.Reachable v y) ∨
        (H.Reachable x v ∧ H.Reachable u y) := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact Or.inl (Reachable.refl _)
    | cons hadj p' ih =>
      rename_i a b c
      simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hadj
      rcases hadj with hH | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
      · rcases ih with hr | ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
        · exact Or.inl (hH.reachable.trans hr)
        · exact Or.inr (Or.inl ⟨hH.reachable.trans hr1, hr2⟩)
        · exact Or.inr (Or.inr ⟨hH.reachable.trans hr1, hr2⟩)
      · rcases ih with hr | ⟨_, hr2⟩ | ⟨_, hr2⟩
        · exact Or.inr (Or.inl ⟨Reachable.refl _, hr⟩)
        · exact Or.inr (Or.inl ⟨Reachable.refl _, hr2⟩)
        · exact Or.inl hr2
      · rcases ih with hr | ⟨_, hr2⟩ | ⟨_, hr2⟩
        · exact Or.inr (Or.inr ⟨Reachable.refl _, hr⟩)
        · exact Or.inl hr2
        · exact Or.inr (Or.inr ⟨Reachable.refl _, hr2⟩)
  · have hadj : (H ⊔ SimpleGraph.edge u v).Adj u v :=
      Or.inr ((SimpleGraph.edge_adj u v u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩)
    rintro (hr | ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩)
    · exact hr.mono le_sup_left
    · exact (hr1.mono le_sup_left).trans (hadj.reachable.trans (hr2.mono le_sup_left))
    · exact (hr1.mono le_sup_left).trans (hadj.symm.reachable.trans (hr2.mono le_sup_left))

/-- Two elements of `WithTop ℝ≥0` coincide if they have the same finite upper bounds. -/
private lemma withTop_eq_of_forall_le_coe_iff {a b : WithTop ℝ≥0}
    (h : ∀ r : ℝ≥0, a ≤ (r : WithTop ℝ≥0) ↔ b ≤ (r : WithTop ℝ≥0)) : a = b := by
  cases a with
  | top =>
    cases b with
    | top => rfl
    | coe r =>
      have := (h r).mpr le_rfl
      exact absurd this (not_le_of_gt (WithTop.coe_lt_top r))
  | coe r₁ =>
    cases b with
    | top =>
      have := (h r₁).mp le_rfl
      exact absurd this (not_le_of_gt (WithTop.coe_lt_top r₁))
    | coe r₂ =>
      have h1 : r₁ ≤ r₂ := WithTop.coe_le_coe.mp ((h r₂).mpr le_rfl)
      have h2 : r₂ ≤ r₁ := WithTop.coe_le_coe.mp ((h r₁).mp le_rfl)
      exact congrArg WithTop.some (le_antisymm h1 h2)

/-- Forest/union-find invariant valid for all `k : ℕ` (independent of `τ`-initialization). -/
structure OnePassMstInv [Fintype V] [LinearOrder V] (W : Sym2 V → ℝ≥0)
    (pref : List (V × V)) (s : OnePassState V) : Prop where
  /-- Current forest is a subgraph of the processed edge prefix. -/
  mst_le : s.mst ≤ edgeListGraph pref
  /-- Current forest is acyclic. -/
  mst_acyclic : s.mst.IsAcyclic
  /-- Connected components of `s.mst` coincide with those of `edgeListGraph pref`. -/
  reachable_iff : ∀ x y : V, s.mst.Reachable x y ↔ (edgeListGraph pref).Reachable x y
  /-- Union-find roots coincide iff vertices are connected in `s.mst`. -/
  root_eq_iff : ∀ x y : V, s.root x = s.root y ↔ s.mst.Reachable x y
  /-- Root pointer is idempotent. -/
  root_idem : ∀ x : V, s.root (s.root x) = s.root x
  /-- Kruskal cycle optimality along every path in `s.mst`. -/
  cycle_opt : ∀ ⦃u v : V⦄, (edgeListGraph pref).Adj u v →
    ∀ p : s.mst.Walk u v, p.IsPath → ∀ f ∈ p.edges, W f ≤ W s(u, v)

/-- Full inductive invariant of Algorithm 1 (valid for `2 ≤ k` from `init`, and `k = 1` from
`initZero`). -/
structure OnePassInv [Fintype V] [LinearOrder V] (W : Sym2 V → ℝ≥0) (k : ℕ)
    (pref : List (V × V)) (s : OnePassState V) : Prop where
  /-- Underlying spanning-forest and union-find invariant. -/
  mstInv : OnePassMstInv W pref s
  /-- `τ(x) = ⊤` iff `x`'s current component has size strictly less than `k`. -/
  tau_eq_top_iff : ∀ x : V, s.tau x = ⊤ ↔ (s.component x).card < k
  /-- Every finite `τ(x)` is either `0` (when `k ≤ 1`) or the weight of a processed edge. -/
  tau_mem_weights : ∀ x : V, ∀ t : ℝ≥0, s.tau x = (t : WithTop ℝ≥0) →
    (k ≤ 1 ∧ t = 0) ∨ ∃ e ∈ pref, t = W s(e.1, e.2)
  /-- `s.tau` equals the $k$-cluster vertex filtration on `edgeListGraph pref`. -/
  tau_eq_kCluster : ∀ x : V, s.tau x = kClusterVertexTime (edgeListGraph pref) W k x
  /-- `s.root x` is the canonical earliest representative of `s.component x`. -/
  root_canonical : ∀ x : V,
    s.root x = canonicalComponentRep s.tau (s.component x) (s.component_nonempty x)
  /-- Exact count of `τ`-updates performed so far. -/
  tauUpdates_eq :
    (2 ≤ k → s.tauUpdates = (Finset.univ.filter fun x : V ↦ s.tau x ≠ ⊤).card) ∧
    (k ≤ 1 → s.tauUpdates = 0)
  /-- Every emitted diagram pair satisfies `b ≤ d` with `d` a weight of a processed edge. -/
  dgm_mem : ∀ p ∈ s.dgm, p.1 ≤ p.2 ∧ ∃ e ∈ pref, p.2 = W s(e.1, e.2)

private lemma onePassMstInv_init [Fintype V] [LinearOrder V] (W : Sym2 V → ℝ≥0)
    (tau₀ : V → WithTop ℝ≥0) :
    OnePassMstInv W [] ⟨⊥, tau₀, id, 0, 0⟩ where
  mst_le := by simp
  mst_acyclic := by simp
  reachable_iff x y := by simp
  root_eq_iff x y := by
    simp only [id_eq]
    constructor
    · rintro rfl; exact Reachable.refl _
    · rintro ⟨p⟩; cases p with | nil => rfl | cons h _ => exact h.elim
  root_idem _ := rfl
  cycle_opt _ _ hadj := by simp at hadj

private lemma onePassMstInv_step [Fintype V] [LinearOrder V] {W : Sym2 V → ℝ≥0} {k : ℕ}
    {pref : List (V × V)} {s : OnePassState V} {e : V × V}
    (hinv : OnePassMstInv W pref s) (hne : e.1 ≠ e.2)
    (hmax : ∀ e₀ ∈ pref, W s(e₀.1, e₀.2) ≤ W s(e.1, e.2)) :
    OnePassMstInv W (pref ++ [e]) (onePassStep W k s e) := by
  let u := e.1
  let v := e.2
  have huv : u ≠ v := hne
  by_cases hsame : s.root u = s.root v
  · have hstep : onePassStep W k s e = s := onePassStep_of_root_eq W k s e hsame
    rw [hstep]
    have hreach_uv : (edgeListGraph pref).Reachable u v :=
      (hinv.reachable_iff u v).mp ((hinv.root_eq_iff u v).mp hsame)
    refine
      { mst_le := by
          rw [edgeListGraph_append_singleton]
          exact hinv.mst_le.trans le_sup_left
        mst_acyclic := hinv.mst_acyclic
        reachable_iff := fun x y ↦ by
          rw [edgeListGraph_append_singleton, reachable_sup_edge_iff huv, hinv.reachable_iff]
          constructor
          · exact Or.inl
          · rintro (hr | ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩)
            · exact hr
            · exact hr1.trans (hreach_uv.trans hr2)
            · exact hr1.trans (hreach_uv.symm.trans hr2)
        root_eq_iff := hinv.root_eq_iff
        root_idem := hinv.root_idem
        cycle_opt := fun a b hab p hp f hf ↦ by
          rw [edgeListGraph_append_singleton, SimpleGraph.sup_adj] at hab
          rcases hab with habH | habE
          · exact hinv.cycle_opt habH p hp f hf
          · have hf_edge : f ∈ (edgeListGraph pref).edgeSet :=
              SimpleGraph.edgeSet_mono hinv.mst_le (p.edges_subset_edgeSet hf)
            induction f using Sym2.ind with
            | _ x y =>
              have hxy : (edgeListGraph pref).Adj x y :=
                (edgeListGraph pref).mem_edgeSet.mp hf_edge
              obtain ⟨⟨e₀, he₀, heq⟩, _⟩ := (edgeListGraph_adj pref x y).mp hxy
              rw [SimpleGraph.edge_adj] at habE
              have hab_eq : s(a, b) = s(u, v) := by
                rcases habE.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rfl
                · exact Sym2.eq_swap
              rw [heq, hab_eq]
              exact hmax e₀ he₀ }
  · have hnreach_mst : ¬ s.mst.Reachable u v := by
      rwa [← hinv.root_eq_iff]
    let s' := onePassStep W k s e
    have hmst' : s'.mst = s.mst ⊔ SimpleGraph.edge u v :=
      onePassStep_mst_of_root_ne W k s e hsame
    let Cu := s.component u
    let Cv := s.component v
    let newRoot :=
      if filtrationVertexKey s'.tau (s.root u) ≤ filtrationVertexKey s'.tau (s.root v) then
        s.root u
      else s.root v
    have hroot' : ∀ x : V, s'.root x = if x ∈ Cu ∨ x ∈ Cv then newRoot else s.root x :=
      onePassStep_root_of_root_ne W k s e hsame
    have hnew_mem : newRoot ∈ Cu ∨ newRoot ∈ Cv := by
      dsimp only [newRoot]
      split_ifs
      · exact Or.inl (by simp [Cu, hinv.root_idem])
      · exact Or.inr (by simp [Cv, hinv.root_idem])
    have hnew_idem : s.root newRoot = newRoot := by
      dsimp only [newRoot]
      split_ifs <;> exact hinv.root_idem _
    have hmem_iff_u : ∀ x : V, x ∈ Cu ↔ s.mst.Reachable x u := fun x ↦ by
      rw [OnePassState.mem_component, hinv.root_eq_iff]
    have hmem_iff_v : ∀ x : V, x ∈ Cv ↔ s.mst.Reachable x v := fun x ↦ by
      rw [OnePassState.mem_component, hinv.root_eq_iff]
    have hacyc' : s'.mst.IsAcyclic := by
      rw [hmst']
      exact hinv.mst_acyclic.sup_edge_of_not_reachable hnreach_mst
    refine
      { mst_le := by
          rw [hmst', edgeListGraph_append_singleton]
          exact sup_le_sup_right hinv.mst_le _
        mst_acyclic := hacyc'
        reachable_iff := fun x y ↦ by
          rw [hmst', edgeListGraph_append_singleton, reachable_sup_edge_iff huv,
            reachable_sup_edge_iff huv]
          simp only [hinv.reachable_iff]
        root_eq_iff := fun x y ↦ by
          rw [hmst', reachable_sup_edge_iff huv, hroot', hroot']
          by_cases hx : x ∈ Cu ∨ x ∈ Cv <;> by_cases hy : y ∈ Cu ∨ y ∈ Cv
          · simp only [hx, hy, ↓reduceIte, true_iff]
            rcases hx with hxu | hxv <;> rcases hy with hyu | hyv
            · exact Or.inl (((hmem_iff_u x).mp hxu).trans ((hmem_iff_u y).mp hyu).symm)
            · exact Or.inr (Or.inl ⟨(hmem_iff_u x).mp hxu, ((hmem_iff_v y).mp hyv).symm⟩)
            · exact Or.inr (Or.inr ⟨(hmem_iff_v x).mp hxv, ((hmem_iff_u y).mp hyu).symm⟩)
            · exact Or.inl (((hmem_iff_v x).mp hxv).trans ((hmem_iff_v y).mp hyv).symm)
          · simp only [hx, hy, ↓reduceIte]
            constructor
            · intro hEq
              exfalso
              have : y ∈ Cu ∨ y ∈ Cv := by
                have hny : s.root newRoot = s.root y := by
                  rw [hEq, hinv.root_idem]
                rcases hnew_mem with hnu | hnv
                · left; rw [OnePassState.mem_component] at hnu ⊢; exact hny.symm.trans hnu
                · right; rw [OnePassState.mem_component] at hnv ⊢; exact hny.symm.trans hnv
              exact hy this
            · rintro (hr | ⟨_, hr2⟩ | ⟨_, hr2⟩)
              · exfalso
                rcases hx with hxu | hxv
                · exact hy (Or.inl ((hmem_iff_u y).mpr (hr.symm.trans ((hmem_iff_u x).mp hxu))))
                · exact hy (Or.inr ((hmem_iff_v y).mpr (hr.symm.trans ((hmem_iff_v x).mp hxv))))
              · exact absurd (Or.inr ((hmem_iff_v y).mpr hr2.symm)) hy
              · exact absurd (Or.inl ((hmem_iff_u y).mpr hr2.symm)) hy
          · simp only [hx, hy, ↓reduceIte]
            constructor
            · intro hEq
              exfalso
              have : x ∈ Cu ∨ x ∈ Cv := by
                have hnx : s.root x = s.root newRoot := hEq.trans hnew_idem.symm
                rcases hnew_mem with hnu | hnv
                · left; rw [OnePassState.mem_component] at hnu ⊢; exact hnx.trans hnu
                · right; rw [OnePassState.mem_component] at hnv ⊢; exact hnx.trans hnv
              exact hx this
            · rintro (hr | ⟨hr1, _⟩ | ⟨hr1, _⟩)
              · exfalso
                rcases hy with hyu | hyv
                · exact hx (Or.inl ((hmem_iff_u x).mpr (hr.trans ((hmem_iff_u y).mp hyu))))
                · exact hx (Or.inr ((hmem_iff_v x).mpr (hr.trans ((hmem_iff_v y).mp hyv))))
              · exact absurd (Or.inl ((hmem_iff_u x).mpr hr1)) hx
              · exact absurd (Or.inr ((hmem_iff_v x).mpr hr1)) hx
          · simp only [hx, hy, ↓reduceIte, hinv.root_eq_iff]
            constructor
            · exact Or.inl
            · rintro (hr | ⟨hr1, _⟩ | ⟨hr1, _⟩)
              · exact hr
              · exact absurd (Or.inl ((hmem_iff_u x).mpr hr1)) hx
              · exact absurd (Or.inr ((hmem_iff_v x).mpr hr1)) hx
        root_idem := fun x ↦ by
          rw [hroot' x]
          by_cases hx : x ∈ Cu ∨ x ∈ Cv
          · simp only [hx, ↓reduceIte]
            change s'.root newRoot = newRoot
            rw [hroot' newRoot]
            simp only [hnew_mem, ↓reduceIte]
          · simp only [hx, ↓reduceIte]
            have hrx : ¬ (s.root x ∈ Cu ∨ s.root x ∈ Cv) := by
              rintro (h1 | h2)
              · exact hx (Or.inl (by simpa [Cu, hinv.root_idem] using h1))
              · exact hx (Or.inr (by simpa [Cv, hinv.root_idem] using h2))
            change s'.root (s.root x) = s.root x
            rw [hroot' (s.root x)]
            simp only [hrx, ↓reduceIte, hinv.root_idem]
        cycle_opt := fun a b hab p hp f hf ↦ by
          rw [edgeListGraph_append_singleton, SimpleGraph.sup_adj] at hab
          rcases hab with habH | habE
          · obtain ⟨w0⟩ := (hinv.reachable_iff a b).mpr habH.reachable
            let q : s.mst.Walk a b := w0.toPath.val
            have hq : q.IsPath := w0.toPath.property
            have hle_mst : s.mst ≤ s'.mst := by rw [hmst']; exact le_sup_left
            let q' : s'.mst.Walk a b := q.map (Hom.ofLE hle_mst)
            have hq' : q'.IsPath := hq.map (fun _ _ h ↦ h)
            have hp_eq : p = q' := by
              have hsub := (SimpleGraph.isAcyclic_iff_subsingleton_path.mp hacyc') a b
              exact congrArg Subtype.val (hsub.elim ⟨p, hp⟩ ⟨q', hq'⟩)
            rw [hp_eq] at hf
            have hf' : f ∈ q.edges := by simpa [q'] using hf
            exact hinv.cycle_opt habH q hq f hf'
          · rw [SimpleGraph.edge_adj] at habE
            have hab_eq : s(a, b) = s(u, v) := by
              rcases habE.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · exact Sym2.eq_swap
            have hf_edge : f ∈ s'.mst.edgeSet := p.edges_subset_edgeSet hf
            rw [hmst', SimpleGraph.edgeSet_sup] at hf_edge
            rw [hab_eq]
            rcases hf_edge with hf_old | hf_new
            · have hfH : f ∈ (edgeListGraph pref).edgeSet :=
                SimpleGraph.edgeSet_mono hinv.mst_le hf_old
              induction f using Sym2.ind with
              | _ x y =>
                have hxy : (edgeListGraph pref).Adj x y :=
                  (edgeListGraph pref).mem_edgeSet.mp hfH
                obtain ⟨⟨e₀, he₀, heq⟩, _⟩ := (edgeListGraph_adj pref x y).mp hxy
                rw [heq]
                exact hmax e₀ he₀
            · induction f using Sym2.ind with
              | _ x y =>
                have hxy : (SimpleGraph.edge u v).Adj x y :=
                  (SimpleGraph.edge u v).mem_edgeSet.mp hf_new
                rw [SimpleGraph.edge_adj] at hxy
                rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact le_rfl
                · rw [Sym2.eq_swap] }

private lemma foldl_inv_of_step [Fintype V] [LinearOrder V]
    {P : List (V × V) → OnePassState V → Prop} {W : Sym2 V → ℝ≥0} {k : ℕ}
    {initSt : OnePassState V} (hinit : P [] initSt)
    (hstep : ∀ ⦃pref : List (V × V)⦄ ⦃s : OnePassState V⦄ ⦃e : V × V⦄,
      P pref s → e.1 ≠ e.2 → (∀ e₀ ∈ pref, W s(e₀.1, e₀.2) ≤ W s(e.1, e.2)) →
      P (pref ++ [e]) (onePassStep W k s e))
    (pref : List (V × V)) (hne : ∀ e ∈ pref, e.1 ≠ e.2)
    (hsort : pref.Pairwise fun e₁ e₂ ↦ W s(e₁.1, e₁.2) ≤ W s(e₂.1, e₂.2)) :
    P pref (pref.foldl (onePassStep W k) initSt) := by
  induction pref using List.reverseRecOn with
  | nil => exact hinit
  | append_singleton l e ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hne_l : ∀ e₀ ∈ l, e₀.1 ≠ e₀.2 := fun e₀ h ↦ hne e₀ (List.mem_append_left _ h)
    have hne_e : e.1 ≠ e.2 := hne e (List.mem_append_right _ (List.mem_singleton_self _))
    have hpair := List.pairwise_append.mp hsort
    have hmax : ∀ e₀ ∈ l, W s(e₀.1, e₀.2) ≤ W s(e.1, e.2) := fun e₀ h ↦
      hpair.2.2 e₀ h e (List.mem_singleton_self _)
    exact hstep (ih hne_l hpair.1) hne_e hmax

private lemma onePassMstInv_foldl [Fintype V] [LinearOrder V] (W : Sym2 V → ℝ≥0) (k : ℕ)
    (tau₀ : V → WithTop ℝ≥0) (pref : List (V × V))
    (hne : ∀ e ∈ pref, e.1 ≠ e.2)
    (hsort : pref.Pairwise fun e₁ e₂ ↦ W s(e₁.1, e₁.2) ≤ W s(e₂.1, e₂.2)) :
    OnePassMstInv W pref (pref.foldl (onePassStep W k) ⟨⊥, tau₀, id, 0, 0⟩) :=
  foldl_inv_of_step (onePassMstInv_init W tau₀) (fun _ _ _ h ↦ onePassMstInv_step h) pref hne hsort

private lemma onePassInv_init [Fintype V] [LinearOrder V] (W : Sym2 V → ℝ≥0) {k : ℕ}
    (hk : 2 ≤ k) :
    OnePassInv W k [] (OnePassState.init V) where
  mstInv := by rw [OnePassState.init_eq]; exact onePassMstInv_init W (fun _ ↦ ⊤)
  tau_eq_top_iff x := by
    have hcomp : (OnePassState.init V).component x = {x} := by
      ext y; simp
    rw [hcomp]
    simp
    omega
  tau_mem_weights _ _ h := by
    simp only [OnePassState.init_tau] at h
    exact absurd h WithTop.top_ne_coe
  tau_eq_kCluster x := by
    rw [edgeListGraph_nil, OnePassState.init_tau]
    symm
    rw [kClusterVertexTime_eq_top_iff]
    intro r
    have hbot : standardSublevel (⊥ : SimpleGraph V) W r = ⊥ := by
      ext a b; simp
    have hsz : clusterSize (⊥ : SimpleGraph V) W r x = 1 := by
      classical
      rw [clusterSize_eq_card_filter]
      have hsub : (Finset.univ.filter fun u : V ↦
          (standardSublevel (⊥ : SimpleGraph V) W r).Reachable x u) = {x} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hbot]
        constructor
        · rintro ⟨p⟩; cases p with | nil => rfl | cons h _ => exact h.elim
        · rintro rfl; exact Reachable.refl _
      rw [hsub, Finset.card_singleton]
    omega
  root_canonical x := by
    have hmem := (canonicalComponentRep_spec (OnePassState.init V).tau
      ((OnePassState.init V).component x) ((OnePassState.init V).component_nonempty x)).1
    rw [OnePassState.mem_component, OnePassState.init_root] at hmem
    exact hmem.symm
  tauUpdates_eq := ⟨fun _ ↦ by simp, fun h ↦ by omega⟩
  dgm_mem _ hp := by simp at hp

private lemma onePassInv_initZero [Fintype V] [LinearOrder V] (W : Sym2 V → ℝ≥0) :
    OnePassInv W 1 [] (OnePassState.initZero V) where
  mstInv := by
    rw [OnePassState.initZero_eq]
    exact onePassMstInv_init W (fun _ ↦ (0 : WithTop ℝ≥0))
  tau_eq_top_iff x := by
    have hcomp : (OnePassState.initZero V).component x = {x} := by
      ext y; simp
    rw [hcomp]
    simp
  tau_mem_weights _ t h := by
    simp only [OnePassState.initZero_tau] at h
    exact Or.inl ⟨le_rfl, (WithTop.coe_eq_coe.mp h).symm⟩
  tau_eq_kCluster x := by
    rw [kClusterVertexTime_one, OnePassState.initZero_tau]
  root_canonical x := by
    have hmem := (canonicalComponentRep_spec (OnePassState.initZero V).tau
      ((OnePassState.initZero V).component x) ((OnePassState.initZero V).component_nonempty x)).1
    rw [OnePassState.mem_component, OnePassState.initZero_root] at hmem
    exact hmem.symm
  tauUpdates_eq := ⟨fun h ↦ by omega, fun _ ↦ OnePassState.initZero_tauUpdates V⟩
  dgm_mem _ hp := by simp at hp

/-- `clusterSize` of `H` at `t ≥ max_{e ∈ pref} W(e)` equals full component size in `H`. -/
private lemma standardSublevel_edgeListGraph_eq_of_le {W : Sym2 V → ℝ≥0}
    {pref : List (V × V)} {t : ℝ≥0} (hmax : ∀ e ∈ pref, W s(e.1, e.2) ≤ t) :
    standardSublevel (edgeListGraph pref) W t = edgeListGraph pref := by
  refine le_antisymm (standardSublevel_le _ _ _) fun a b hab ↦ ?_
  rw [standardSublevel_adj]
  refine ⟨hab, ?_⟩
  obtain ⟨⟨e₀, he₀, heq⟩, _⟩ := (edgeListGraph_adj pref a b).mp hab
  rw [heq]
  exact hmax e₀ he₀

/-- Appending an edge of weight `w` does not change `standardSublevel · W r` for any `r < w`. -/
private lemma standardSublevel_edgeListGraph_append_of_lt {W : Sym2 V → ℝ≥0}
    {pref : List (V × V)} {e : V × V} {r : ℝ≥0} (hr : r < W s(e.1, e.2)) :
    standardSublevel (edgeListGraph (pref ++ [e])) W r =
      standardSublevel (edgeListGraph pref) W r := by
  refine le_antisymm ?_ (standardSublevel_mono_graph
    (by rw [edgeListGraph_append_singleton]; exact le_sup_left) W r)
  intro a b hab
  rw [standardSublevel_adj, edgeListGraph_append_singleton, SimpleGraph.sup_adj] at hab
  rw [standardSublevel_adj]
  rcases hab.1 with hH | hE
  · exact ⟨hH, hab.2⟩
  · rw [SimpleGraph.edge_adj] at hE
    have heq : s(a, b) = s(e.1, e.2) := by
      rcases hE.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
    rw [heq] at hab
    exact absurd hab.2 (not_le_of_gt hr)

/-- Single-edge preservation of `OnePassInv` when appending an edge of weight at least all
previously processed edges. -/
theorem onePassInv_step [Fintype V] [LinearOrder V] {W : Sym2 V → ℝ≥0} {k : ℕ}
    {pref : List (V × V)} {s : OnePassState V} {e : V × V}
    (hinv : OnePassInv W k pref s) (hne : e.1 ≠ e.2)
    (hmax : ∀ e₀ ∈ pref, W s(e₀.1, e₀.2) ≤ W s(e.1, e.2)) :
    OnePassInv W k (pref ++ [e]) (onePassStep W k s e) := by
  classical
  have hmst' : OnePassMstInv W (pref ++ [e]) (onePassStep W k s e) :=
    onePassMstInv_step hinv.mstInv hne hmax
  let u := e.1
  let v := e.2
  let w := W s(u, v)
  let H := edgeListGraph pref
  let H' := edgeListGraph (pref ++ [e])
  have hcomp_card_eq_clusterSize_H : ∀ x : V, ∀ r : ℝ≥0, w ≤ r →
      clusterSize H W r x = (s.component x).card := by
    intro x r hr
    rw [clusterSize_eq_card_filter,
      standardSublevel_edgeListGraph_eq_of_le (fun e₀ he₀ ↦ (hmax e₀ he₀).trans hr)]
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, OnePassState.mem_component,
      hinv.mstInv.root_eq_iff, hinv.mstInv.reachable_iff]
    exact SimpleGraph.reachable_comm
  have hcomp_card_eq_clusterSize_H' : ∀ x : V, ∀ r : ℝ≥0, w ≤ r →
      clusterSize H' W r x = ((onePassStep W k s e).component x).card := by
    intro x r hr
    have hmax' : ∀ e₀ ∈ pref ++ [e], W s(e₀.1, e₀.2) ≤ r := by
      intro e₀ he₀
      rcases List.mem_append.mp he₀ with h1 | h2
      · exact (hmax e₀ h1).trans hr
      · rw [List.mem_singleton.mp h2]; exact hr
    rw [clusterSize_eq_card_filter, standardSublevel_edgeListGraph_eq_of_le hmax']
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, OnePassState.mem_component,
      hmst'.root_eq_iff, hmst'.reachable_iff]
    exact SimpleGraph.reachable_comm
  have htau_kCluster_step : ∀ s' : OnePassState V, s' = onePassStep W k s e →
      (∀ x : V,
        (k ≤ (s.component x).card → s'.tau x = s.tau x) ∧
        ((s.component x).card < k → k ≤ (s'.component x).card → s'.tau x = (w : WithTop ℝ≥0)) ∧
        ((s'.component x).card < k → s'.tau x = ⊤)) →
      ∀ x : V, s'.tau x = kClusterVertexTime H' W k x := by
    intro s' hs' hcases x
    subst hs'
    rcases le_or_gt k (s.component x).card with hge | hlt
    · rw [(hcases x).1 hge, hinv.tau_eq_kCluster x]
      refine withTop_eq_of_forall_le_coe_iff fun r ↦ ?_
      rw [kClusterVertexTime_le_coe_iff, kClusterVertexTime_le_coe_iff]
      rcases lt_or_ge r w with hr | hr
      · have hsub := standardSublevel_edgeListGraph_append_of_lt (W := W) (pref := pref) hr
        have hsz : clusterSize H W r x = clusterSize H' W r x :=
          clusterSize_congr_standardSublevel hsub.symm x
        rw [hsz]
      · rw [hcomp_card_eq_clusterSize_H x r hr, hcomp_card_eq_clusterSize_H' x r hr]
        have hle_comp : (s.component x).card ≤ ((onePassStep W k s e).component x).card := by
          rw [← hcomp_card_eq_clusterSize_H x r hr, ← hcomp_card_eq_clusterSize_H' x r hr]
          exact clusterSize_mono_graph_weight
            (by dsimp only [H, H']; rw [edgeListGraph_append_singleton]; exact le_sup_left)
            le_rfl r x
        exact ⟨fun _ ↦ hge.trans hle_comp, fun _ ↦ hge⟩
    · rcases le_or_gt k ((onePassStep W k s e).component x).card with hge' | hlt'
      · rw [(hcases x).2.1 hlt hge']
        refine withTop_eq_of_forall_le_coe_iff fun r ↦ ?_
        rw [WithTop.coe_le_coe, kClusterVertexTime_le_coe_iff]
        rcases lt_or_ge r w with hr | hr
        · have hsub := standardSublevel_edgeListGraph_append_of_lt (W := W) (pref := pref) hr
          have hsz : clusterSize H' W r x = clusterSize H W r x :=
            clusterSize_congr_standardSublevel hsub x
          have hlt_r : clusterSize H' W r x < k := by
            rw [hsz]
            exact (clusterSize_mono_time H W hr.le x).trans_lt
              (by rw [hcomp_card_eq_clusterSize_H x w le_rfl]; exact hlt)
          exact ⟨fun h ↦ absurd h (not_le_of_gt hr), fun h ↦ absurd h (not_le_of_gt hlt_r)⟩
        · rw [hcomp_card_eq_clusterSize_H' x r hr]
          exact ⟨fun _ ↦ hge', fun _ ↦ hr⟩
      · rw [(hcases x).2.2 hlt']
        symm
        rw [kClusterVertexTime_eq_top_iff]
        intro r
        have hle_top : clusterSize H' W r x ≤ clusterSize H' W (max r w) x :=
          clusterSize_mono_time H' W (le_max_left r w) x
        rw [hcomp_card_eq_clusterSize_H' x (max r w) (le_max_right r w)] at hle_top
        exact lt_of_le_of_lt hle_top hlt'
  by_cases hsame : s.root u = s.root v
  · have hstep : onePassStep W k s e = s := onePassStep_of_root_eq W k s e hsame
    refine
      { mstInv := hmst'
        tau_eq_top_iff := by rw [hstep]; exact hinv.tau_eq_top_iff
        tau_mem_weights := by
          rw [hstep]
          intro x t ht
          rcases hinv.tau_mem_weights x t ht with h0 | ⟨e₀, he₀, heq⟩
          · exact Or.inl h0
          · exact Or.inr ⟨e₀, List.mem_append_left _ he₀, heq⟩
        tau_eq_kCluster := htau_kCluster_step (onePassStep W k s e) rfl (fun x ↦ by
          rw [hstep]
          refine ⟨fun _ ↦ rfl, fun h1 h2 ↦ absurd h2 (not_le_of_gt h1),
            fun h1 ↦ (hinv.tau_eq_top_iff x).mpr h1⟩)
        root_canonical := by rw [hstep]; exact hinv.root_canonical
        tauUpdates_eq := by rw [hstep]; exact hinv.tauUpdates_eq
        dgm_mem := by
          rw [hstep]
          intro p hp
          obtain ⟨hle, e₀, he₀, heq⟩ := hinv.dgm_mem p hp
          exact ⟨hle, e₀, List.mem_append_left _ he₀, heq⟩ }
  · let s' := onePassStep W k s e
    let Cu := s.component u
    let Cv := s.component v
    have hdisj : Disjoint Cu Cv := by
      refine Finset.disjoint_left.mpr fun x hxu hxv ↦ ?_
      rw [OnePassState.mem_component] at hxu hxv
      exact hsame (hxu.symm.trans hxv)
    have hcomp_eq : ∀ x : V,
        s'.component x = if x ∈ Cu ∨ x ∈ Cv then Cu ∪ Cv else s.component x := by
      intro x
      ext y
      simp only [OnePassState.mem_component]
      rw [hmst'.root_eq_iff, hmst'.reachable_iff]
      have hmst_eq : s'.mst = s.mst ⊔ SimpleGraph.edge u v :=
        onePassStep_mst_of_root_ne W k s e hsame
      rw [← hmst'.reachable_iff, hmst_eq, reachable_sup_edge_iff hne]
      have hxu : x ∈ Cu ↔ s.mst.Reachable x u := by
        rw [OnePassState.mem_component, hinv.mstInv.root_eq_iff]
      have hxv : x ∈ Cv ↔ s.mst.Reachable x v := by
        rw [OnePassState.mem_component, hinv.mstInv.root_eq_iff]
      have hyu : y ∈ Cu ↔ s.mst.Reachable y u := by
        rw [OnePassState.mem_component, hinv.mstInv.root_eq_iff]
      have hyv : y ∈ Cv ↔ s.mst.Reachable y v := by
        rw [OnePassState.mem_component, hinv.mstInv.root_eq_iff]
      split_ifs with hx
      · simp only [Finset.mem_union, hyu, hyv]
        constructor
        · rintro (hr | ⟨hr1, _⟩ | ⟨hr1, _⟩)
          · rcases hx with h1 | h2
            · exact Or.inl (hr.trans (hxu.mp h1))
            · exact Or.inr (hr.trans (hxv.mp h2))
          · exact Or.inl hr1
          · exact Or.inr hr1
        · rintro (h1 | h2)
          · rcases hx with h3 | h4
            · exact Or.inl (h1.trans (hxu.mp h3).symm)
            · exact Or.inr (Or.inl ⟨h1, (hxv.mp h4).symm⟩)
          · rcases hx with h3 | h4
            · exact Or.inr (Or.inr ⟨h2, (hxu.mp h3).symm⟩)
            · exact Or.inl (h2.trans (hxv.mp h4).symm)
      · rw [OnePassState.mem_component, hinv.mstInv.root_eq_iff]
        constructor
        · rintro (hr | ⟨_, hr2⟩ | ⟨_, hr2⟩)
          · exact hr
          · exact absurd (Or.inr (hxv.mpr hr2.symm)) hx
          · exact absurd (Or.inl (hxu.mpr hr2.symm)) hx
        · exact Or.inl
    have hcomp_same_u : ∀ x ∈ Cu, s.component x = Cu := fun x hx ↦ by
      ext y; simp only [Cu, OnePassState.mem_component] at hx ⊢; rw [hx]
    have hcomp_same_v : ∀ x ∈ Cv, s.component x = Cv := fun x hx ↦ by
      ext y; simp only [Cv, OnePassState.mem_component] at hx ⊢; rw [hx]
    have htau'_def : ∀ x : V, s'.tau x =
        if k ≤ Cu.card + Cv.card then
          if (Cu.card < k ∧ x ∈ Cu) ∨ (Cv.card < k ∧ x ∈ Cv) then (w : WithTop ℝ≥0) else s.tau x
        else s.tau x := onePassStep_tau_of_root_ne W k s e hsame
    let newRoot :=
      if filtrationVertexKey s'.tau (s.root u) ≤ filtrationVertexKey s'.tau (s.root v) then
        s.root u
      else s.root v
    have hroot' : ∀ z : V, s'.root z = if z ∈ Cu ∨ z ∈ Cv then newRoot else s.root z :=
      onePassStep_root_of_root_ne W k s e hsame
    have htau_cases : ∀ x : V,
        (k ≤ (s.component x).card → s'.tau x = s.tau x) ∧
        ((s.component x).card < k → k ≤ (s'.component x).card → s'.tau x = (w : WithTop ℝ≥0)) ∧
        ((s'.component x).card < k → s'.tau x = ⊤) := by
      intro x
      rw [htau'_def x, hcomp_eq x]
      by_cases hx : x ∈ Cu ∨ x ∈ Cv
      · simp only [hx, ↓reduceIte, Finset.card_union_of_disjoint hdisj]
        rcases hx with hxu | hxv
        · have hnotv : x ∉ Cv := Finset.disjoint_left.mp hdisj hxu
          rw [hcomp_same_u x hxu]
          refine ⟨fun hge ↦ ?_, fun hlt hsum ↦ ?_, fun hsum ↦ ?_⟩
          · split_ifs with h1 h2
            · rcases h2 with ⟨hlt, _⟩ | ⟨_, hxv⟩
              · exact absurd hlt (not_lt_of_ge hge)
              · exact absurd hxv hnotv
            · rfl
            · rfl
          · simp only [hsum, hlt, hxu, and_self, true_or, ↓reduceIte]
          · have hlt : Cu.card < k := by omega
            simp only [not_le_of_gt hsum, ↓reduceIte]
            exact (hinv.tau_eq_top_iff x).mpr (by rw [hcomp_same_u x hxu]; exact hlt)
        · have hnotu : x ∉ Cu := Finset.disjoint_right.mp hdisj hxv
          rw [hcomp_same_v x hxv]
          refine ⟨fun hge ↦ ?_, fun hlt hsum ↦ ?_, fun hsum ↦ ?_⟩
          · split_ifs with h1 h2
            · rcases h2 with ⟨_, hxu⟩ | ⟨hlt, _⟩
              · exact absurd hxu hnotu
              · exact absurd hlt (not_lt_of_ge hge)
            · rfl
            · rfl
          · simp only [hsum, hlt, hxv, and_self, or_true, ↓reduceIte]
          · have hlt : Cv.card < k := by omega
            simp only [not_le_of_gt hsum, ↓reduceIte]
            exact (hinv.tau_eq_top_iff x).mpr (by rw [hcomp_same_v x hxv]; exact hlt)
      · push Not at hx
        simp only [hx.1, hx.2, or_self, ↓reduceIte, and_false]
        refine ⟨fun _ ↦ by split_ifs <;> rfl, fun h1 h2 ↦ absurd h2 (not_le_of_gt h1),
          fun hlt ↦ by split_ifs <;> exact (hinv.tau_eq_top_iff x).mpr hlt⟩
    have htau_top' : ∀ x : V, s'.tau x = ⊤ ↔ (s'.component x).card < k := by
      intro x
      rcases le_or_gt k (s.component x).card with hge | hlt
      · have hge' : k ≤ (s'.component x).card := by
          rw [hcomp_eq x]
          split_ifs with hx
          · rw [Finset.card_union_of_disjoint hdisj]
            rcases hx with hxu | hxv
            · rw [hcomp_same_u x hxu] at hge; omega
            · rw [hcomp_same_v x hxv] at hge; omega
          · exact hge
        rw [(htau_cases x).1 hge, hinv.tau_eq_top_iff x]
        exact ⟨fun h ↦ absurd hge (not_le_of_gt h), fun h ↦ absurd hge' (not_le_of_gt h)⟩
      · rcases le_or_gt k (s'.component x).card with hge' | hlt'
        · rw [(htau_cases x).2.1 hlt hge']
          exact ⟨fun h ↦ absurd h WithTop.coe_ne_top, fun h ↦ absurd hge' (not_le_of_gt h)⟩
        · rw [(htau_cases x).2.2 hlt']
          exact ⟨fun _ ↦ hlt', fun _ ↦ rfl⟩
    have hkey_comp : ∀ z ∈ ({u, v} : Finset V), ∀ y ∈ s.component z,
        filtrationVertexKey s'.tau (s.root z) ≤ filtrationVertexKey s'.tau y := by
      intro z hz y hy
      have hspec := canonicalComponentRep_spec s.tau (s.component z) (s.component_nonempty z)
      have hrz_key : filtrationVertexKey s.tau (s.root z) ≤ filtrationVertexKey s.tau y := by
        rw [hinv.root_canonical z]
        exact hspec.2.1 y hy
      have hrz_mem : s.root z ∈ s.component z := by
        simp [hinv.mstInv.root_idem]
      have hsame_sz : s.component (s.root z) = s.component z ∧ s.component y = s.component z := by
        refine ⟨?_, ?_⟩
        · ext a; simp [hinv.mstInv.root_idem]
        · ext a; simp only [OnePassState.mem_component] at hy ⊢; rw [hy]
      have hsz_z : ∀ a ∈ s.component z, s'.tau a = s'.tau (s.root z) ∨
          (s'.tau a = s.tau a ∧ s'.tau (s.root z) = s.tau (s.root z)) := by
        intro a ha
        have ha_comp : s.component a = s.component z := by
          ext b; simp only [OnePassState.mem_component] at ha ⊢; rw [ha]
        rcases le_or_gt k (s.component z).card with hge | hlt
        · right
          exact ⟨(htau_cases a).1 (ha_comp.symm ▸ hge),
            (htau_cases (s.root z)).1 (hsame_sz.1.symm ▸ hge)⟩
        · left
          have hmem_uv : a ∈ Cu ∨ a ∈ Cv := by
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Or.inl ha
            · have hzv := Finset.mem_singleton.mp hz'
              subst hzv
              exact Or.inr ha
          have hrz_uv : s.root z ∈ Cu ∨ s.root z ∈ Cv := by
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Or.inl hrz_mem
            · have hzv := Finset.mem_singleton.mp hz'
              subst hzv
              exact Or.inr hrz_mem
          have hcard_a : (s'.component a).card = Cu.card + Cv.card := by
            rw [hcomp_eq a]
            simp only [hmem_uv, ↓reduceIte, Finset.card_union_of_disjoint hdisj]
          have hcard_r : (s'.component (s.root z)).card = Cu.card + Cv.card := by
            rw [hcomp_eq (s.root z)]
            simp only [hrz_uv, ↓reduceIte, Finset.card_union_of_disjoint hdisj]
          rcases le_or_gt k (Cu.card + Cv.card) with hsum | hsum
          · rw [(htau_cases a).2.1 (ha_comp.symm ▸ hlt) (hcard_a.symm ▸ hsum),
              (htau_cases (s.root z)).2.1 (hsame_sz.1.symm ▸ hlt) (hcard_r.symm ▸ hsum)]
          · rw [(htau_cases a).2.2 (hcard_a.symm ▸ hsum),
              (htau_cases (s.root z)).2.2 (hcard_r.symm ▸ hsum)]
      rcases hsz_z y hy with heq | ⟨hy_eq, hr_eq⟩
      · rcases le_or_gt k (s.component z).card with hge | hlt
        · have hy_eq := (htau_cases y).1 (hsame_sz.2.symm ▸ hge)
          have hr_eq := (htau_cases (s.root z)).1 (hsame_sz.1.symm ▸ hge)
          rw [filtrationVertexKey_le_iff, hy_eq, hr_eq]
          exact (filtrationVertexKey_le_iff s.tau _ _).mp hrz_key
        · have htau_y : s.tau y = ⊤ := (hinv.tau_eq_top_iff y).mpr (hsame_sz.2.symm ▸ hlt)
          have htau_r : s.tau (s.root z) = ⊤ :=
            (hinv.tau_eq_top_iff (s.root z)).mpr (hsame_sz.1.symm ▸ hlt)
          rw [filtrationVertexKey_le_iff, htau_y, htau_r] at hrz_key
          have hle_v : s.root z ≤ y := by
            rcases hrz_key with hlt_top | ⟨_, hle⟩
            · exact absurd hlt_top (lt_irrefl ⊤)
            · exact hle
          rw [filtrationVertexKey_le_iff, heq]
          exact Or.inr ⟨rfl, hle_v⟩
      · rw [filtrationVertexKey_le_iff, hy_eq, hr_eq]
        exact (filtrationVertexKey_le_iff s.tau _ _).mp hrz_key
    refine
      { mstInv := hmst'
        tau_eq_top_iff := htau_top'
        tau_mem_weights := fun x t ht ↦ by
          rw [htau'_def x] at ht
          split_ifs at ht with h1 h2
          · exact Or.inr ⟨e, List.mem_append_right _ (List.mem_singleton_self _),
              (WithTop.coe_eq_coe.mp ht).symm⟩
          · rcases hinv.tau_mem_weights x t ht with h0 | ⟨e₀, he₀, heq⟩
            · exact Or.inl h0
            · exact Or.inr ⟨e₀, List.mem_append_left _ he₀, heq⟩
          · rcases hinv.tau_mem_weights x t ht with h0 | ⟨e₀, he₀, heq⟩
            · exact Or.inl h0
            · exact Or.inr ⟨e₀, List.mem_append_left _ he₀, heq⟩
        tau_eq_kCluster := htau_kCluster_step s' rfl htau_cases
        root_canonical := fun x ↦ by
          have hspec' := canonicalComponentRep_spec s'.tau (s'.component x)
            (s'.component_nonempty x)
          refine hspec'.2.2.2 (s'.root x)
            (by rw [OnePassState.mem_component]; exact hmst'.root_idem x) (fun y hy ↦ ?_)
          rw [hcomp_eq x] at hy
          by_cases hx : x ∈ Cu ∨ x ∈ Cv
          · simp only [hx, ↓reduceIte, Finset.mem_union] at hy
            have hrx : s'.root x = newRoot := by
              rw [hroot' x]
              simp only [hx, ↓reduceIte]
            rw [hrx]
            dsimp only [newRoot]
            split_ifs with hcmp
            · rcases hy with hyu | hyv
              · exact hkey_comp u (by simp) y hyu
              · exact hcmp.trans (hkey_comp v (by simp) y hyv)
            · have hcmp' : filtrationVertexKey s'.tau (s.root v) ≤
                  filtrationVertexKey s'.tau (s.root u) := le_of_not_ge hcmp
              rcases hy with hyu | hyv
              · exact hcmp'.trans (hkey_comp u (by simp) y hyu)
              · exact hkey_comp v (by simp) y hyv
          · simp only [hx, ↓reduceIte] at hy
            have hrx : s'.root x = s.root x := by
              rw [hroot' x]
              simp only [hx, ↓reduceIte]
            have hnot_y : ¬ (y ∈ Cu ∨ y ∈ Cv) := by
              rintro (hyu | hyv)
              · exact hx (Or.inl (by
                  rw [OnePassState.mem_component] at hy hyu ⊢; exact hy.symm.trans hyu))
              · exact hx (Or.inr (by
                  rw [OnePassState.mem_component] at hy hyv ⊢; exact hy.symm.trans hyv))
            have hnot_rx : ¬ (s.root x ∈ Cu ∨ s.root x ∈ Cv) := by
              rintro (h1 | h2)
              · exact hx (Or.inl (by simpa [Cu, hinv.mstInv.root_idem] using h1))
              · exact hx (Or.inr (by simpa [Cv, hinv.mstInv.root_idem] using h2))
            have hty : s'.tau y = s.tau y := by
              rw [htau'_def y]; push Not at hnot_y
              simp [hnot_y.1, hnot_y.2]
            have htr : s'.tau (s.root x) = s.tau (s.root x) := by
              rw [htau'_def (s.root x)]; push Not at hnot_rx
              simp [hnot_rx.1, hnot_rx.2]
            rw [hrx, filtrationVertexKey_le_iff, hty, htr, ← filtrationVertexKey_le_iff,
              hinv.root_canonical x]
            exact (canonicalComponentRep_spec s.tau (s.component x)
              (s.component_nonempty x)).2.1 y hy
        tauUpdates_eq := by
          have hupd_def : s'.tauUpdates = s.tauUpdates +
              if k ≤ Cu.card + Cv.card then
                (if Cu.card < k then Cu.card else 0) + (if Cv.card < k then Cv.card else 0)
              else 0 := onePassStep_tauUpdates_of_root_ne W k s e hsame
          constructor
          · intro hk2
            rw [hupd_def, hinv.tauUpdates_eq.1 hk2]
            let A := Finset.univ.filter fun x : V ↦ s.tau x ≠ ⊤
            let A' := Finset.univ.filter fun x : V ↦ s'.tau x ≠ ⊤
            by_cases hsum : k ≤ Cu.card + Cv.card
            · simp only [hsum, ↓reduceIte]
              let Bu := if Cu.card < k then Cu else ∅
              let Bv := if Cv.card < k then Cv else ∅
              have hBu_card : Bu.card = if Cu.card < k then Cu.card else 0 := by
                dsimp only [Bu]; split_ifs <;> simp
              have hBv_card : Bv.card = if Cv.card < k then Cv.card else 0 := by
                dsimp only [Bv]; split_ifs <;> simp
              have hA' : A' = A ∪ (Bu ∪ Bv) := by
                ext x
                simp only [A', A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                  ne_eq, htau_top' x, hinv.tau_eq_top_iff x, not_lt]
                rw [hcomp_eq x]
                by_cases hxu : x ∈ Cu
                · have hnotv : x ∉ Cv := Finset.disjoint_left.mp hdisj hxu
                  have hcx : s.component x = Cu := hcomp_same_u x hxu
                  have hx_uv : x ∈ Cu ∨ x ∈ Cv := Or.inl hxu
                  simp only [hx_uv, ↓reduceIte, Finset.card_union_of_disjoint hdisj, hcx, Bu, Bv]
                  split_ifs with h1 h2 <;>
                    simp only [hsum, hxu, hnotv, Finset.notMem_empty, or_false, or_true,
                      true_iff] <;> omega
                · by_cases hxv : x ∈ Cv
                  · have hcx : s.component x = Cv := hcomp_same_v x hxv
                    have hx_uv : x ∈ Cu ∨ x ∈ Cv := Or.inr hxv
                    simp only [hx_uv, ↓reduceIte, Finset.card_union_of_disjoint hdisj, hcx, Bu, Bv]
                    split_ifs with h1 h2 <;>
                      simp only [hsum, hxu, hxv, Finset.notMem_empty, or_false, or_true,
                        true_iff] <;> omega
                  · have hx_uv : ¬ (x ∈ Cu ∨ x ∈ Cv) := by simp [hxu, hxv]
                    simp only [hx_uv, ↓reduceIte, Bu, Bv]
                    split_ifs <;> simp only [hxu, hxv, Finset.notMem_empty, or_false]
              have hdisj_B : Disjoint Bu Bv := by
                dsimp only [Bu, Bv]; split_ifs
                · exact hdisj
                · exact Finset.disjoint_empty_right _
                · exact Finset.disjoint_empty_left _
                · exact Finset.disjoint_empty_left _
              have hdisj_AB : Disjoint A (Bu ∪ Bv) := by
                refine Finset.disjoint_left.mpr fun x hxA hxB ↦ ?_
                simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
                  hinv.tau_eq_top_iff x, not_lt] at hxA
                rcases Finset.mem_union.mp hxB with h1 | h2
                · dsimp only [Bu] at h1
                  split_ifs at h1 with hlt
                  · rw [hcomp_same_u x h1] at hxA; omega
                  · exact Finset.notMem_empty x h1
                · dsimp only [Bv] at h2
                  split_ifs at h2 with hlt
                  · rw [hcomp_same_v x h2] at hxA; omega
                  · exact Finset.notMem_empty x h2
              rw [show (Finset.univ.filter fun x : V ↦ s'.tau x ≠ ⊤).card = A'.card from rfl,
                hA', Finset.card_union_of_disjoint hdisj_AB, Finset.card_union_of_disjoint hdisj_B,
                hBu_card, hBv_card]
            · simp only [hsum, ↓reduceIte, add_zero]
              congr 1; ext x
              have htx : (onePassStep W k s e).tau x = s.tau x := by
                change s'.tau x = s.tau x
                rw [htau'_def x]
                simp only [hsum, ↓reduceIte]
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, htx]
          · intro hk1
            have hu1 : ¬ Cu.card < k := by
              have : 1 ≤ Cu.card := Finset.card_pos.mpr (s.component_nonempty u); omega
            have hv1 : ¬ Cv.card < k := by
              have : 1 ≤ Cv.card := Finset.card_pos.mpr (s.component_nonempty v); omega
            rw [hupd_def, hinv.tauUpdates_eq.2 hk1]
            simp [hu1, hv1]
        dgm_mem := fun p hp ↦ by
          have hdgm' : s'.dgm =
              if k ≤ Cu.card + Cv.card ∧ k ≤ Cu.card ∧ k ≤ Cv.card then
                (max ((s.tau (s.root u)).untopD 0) ((s.tau (s.root v)).untopD 0), w) ::ₘ s.dgm
              else s.dgm := onePassStep_dgm_of_root_ne W k s e hsame
          rw [hdgm'] at hp
          split_ifs at hp with hcond
          · rcases Multiset.mem_cons.mp hp with rfl | hp_old
            · refine ⟨?_, e, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
              have hle_w : ∀ z ∈ ({u, v} : Finset V), k ≤ (s.component z).card →
                  (s.tau (s.root z)).untopD 0 ≤ w := by
                intro z _ hkz
                have hne_top : s.tau (s.root z) ≠ ⊤ := by
                  rw [ne_eq, hinv.tau_eq_top_iff]
                  have hcz : s.component (s.root z) = s.component z := by
                    ext a; simp [hinv.mstInv.root_idem]
                  rw [hcz]; omega
                cases htz : s.tau (s.root z) with
                | top => exact absurd htz hne_top
                | coe t =>
                  simp only [WithTop.untopD_coe]
                  rcases hinv.tau_mem_weights (s.root z) t htz with ⟨_, rfl⟩ | ⟨e₀, he₀, rfl⟩
                  · exact bot_le
                  · exact hmax e₀ he₀
              exact max_le (hle_w u (by simp) hcond.2.1) (hle_w v (by simp) hcond.2.2)
            · obtain ⟨hle, e₀, he₀, heq⟩ := hinv.dgm_mem p hp_old
              exact ⟨hle, e₀, List.mem_append_left _ he₀, heq⟩
          · obtain ⟨hle, e₀, he₀, heq⟩ := hinv.dgm_mem p hp
            exact ⟨hle, e₀, List.mem_append_left _ he₀, heq⟩ }

/-- `OnePassInv` holds after folding any nondecreasing list of non-loop edges from `init`
for `2 ≤ k`. -/
theorem onePassInv_foldl [Fintype V] [LinearOrder V] (W : Sym2 V → ℝ≥0) {k : ℕ}
    (hk : 2 ≤ k) (pref : List (V × V)) (hne : ∀ e ∈ pref, e.1 ≠ e.2)
    (hsort : pref.Pairwise fun e₁ e₂ ↦ W s(e₁.1, e₁.2) ≤ W s(e₂.1, e₂.2)) :
    OnePassInv W k pref (onePassRun W k pref) := by
  rw [onePassRun_def]
  exact foldl_inv_of_step (onePassInv_init W hk) (fun _ _ _ h ↦ onePassInv_step h) pref hne hsort

/-- `OnePassInv` holds after folding any nondecreasing list of non-loop edges from `initZero`
for `k = 1`. -/
theorem onePassInv_foldl_zeroInit [Fintype V] [LinearOrder V] (W : Sym2 V → ℝ≥0)
    (pref : List (V × V)) (hne : ∀ e ∈ pref, e.1 ≠ e.2)
    (hsort : pref.Pairwise fun e₁ e₂ ↦ W s(e₁.1, e₁.2) ≤ W s(e₂.1, e₂.2)) :
    OnePassInv W 1 pref (onePassRunZeroInit W 1 pref) := by
  rw [onePassRunZeroInit_def]
  exact foldl_inv_of_step (onePassInv_initZero W) (fun _ _ _ h ↦ onePassInv_step h) pref hne hsort

/-- **MST Spanning-Forest Theorem**: for any `k : ℕ`, the edge set built by `onePassRun` is a
maximal spanning forest of `G`. -/
theorem onePassRun_mst_isSpanningForest [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    {W : Sym2 V → ℝ≥0} {edges : List (V × V)} (hsorted : IsSortedEdgeList G W edges) (k : ℕ) :
    G.IsSpanningForest ((onePassRun W k edges).mstEdgeFinset : Set (Sym2 V)) := by
  have hinv : OnePassMstInv W edges (onePassRun W k edges) := by
    rw [onePassRun_def, OnePassState.init_eq]
    exact onePassMstInv_foldl W k (fun _ ↦ ⊤) edges
      (fun e he ↦ G.ne_of_adj (hsorted.adj he)) hsorted.pairwise
  have hG : edgeListGraph edges = G := edgeListGraph_eq_of_isSortedEdgeList hsorted
  rw [SimpleGraph.isSpanningForest_iff, OnePassState.coe_mstEdgeFinset,
    SimpleGraph.fromEdgeSet_edgeSet]
  refine ⟨SimpleGraph.edgeSet_mono (hG ▸ hinv.mst_le), hinv.mst_acyclic, ?_⟩
  ext x y
  exact hG ▸ hinv.reachable_iff x y

/-- **MST Edge-Count Upper Bound**: on any nonempty finite vertex set `V`, the forest built by
`onePassRun` has at most `Fintype.card V - 1` edges. -/
theorem onePassRun_mstEdgeFinset_card_le [Fintype V] [LinearOrder V] [Nonempty V]
    {G : SimpleGraph V} {W : Sym2 V → ℝ≥0} {edges : List (V × V)}
    (hsorted : IsSortedEdgeList G W edges) (k : ℕ) :
    (onePassRun W k edges).mstEdgeFinset.card ≤ Fintype.card V - 1 := by
  have hsf := onePassRun_mst_isSpanningForest hsorted k
  have hsum := SimpleGraph.card_add_card_connectedComponent_of_subset_edgeSet_fintype hsf.1 hsf.2.1
  have hpos : 0 < Nat.card (SimpleGraph.fromEdgeSet
      ((onePassRun W k edges).mstEdgeFinset : Set (Sym2 V))).ConnectedComponent := by
    have : Nonempty (SimpleGraph.fromEdgeSet
        ((onePassRun W k edges).mstEdgeFinset : Set (Sym2 V))).ConnectedComponent :=
      ⟨SimpleGraph.connectedComponentMk _ (Classical.arbitrary V)⟩
    exact Nat.card_pos
  omega

/-- **MST Spanning-Tree Theorem**: when `G` is connected, `onePassRun` outputs a spanning tree of
`G` for every `k : ℕ`. -/
theorem onePassRun_mst_isSpanningTree [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    (hG : G.Connected) {W : Sym2 V → ℝ≥0} {edges : List (V × V)}
    (hsorted : IsSortedEdgeList G W edges) (k : ℕ) :
    G.IsSpanningTree ((onePassRun W k edges).mstEdgeFinset : Set (Sym2 V)) :=
  (hG.isSpanningForest_iff_isSpanningTree).mp (onePassRun_mst_isSpanningForest hsorted k)

/-- **Kruskal Minimum Spanning Tree Correctness ($k = 1$)**: when `G` is connected, the spanning
tree constructed by `onePassRun` has minimum total `W`-weight among all spanning trees of `G`. -/
theorem onePassRun_mst_min_cost_standard [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    (hG : G.Connected) {W : Sym2 V → ℝ≥0} {edges : List (V × V)}
    (hsorted : IsSortedEdgeList G W edges) (k : ℕ)
    (T' : Finset (Sym2 V)) (hT' : G.IsSpanningTree T') :
    ∑ e ∈ (onePassRun W k edges).mstEdgeFinset, (W e : ℝ) ≤ ∑ e ∈ T', (W e : ℝ) := by
  have hinv : OnePassMstInv W edges (onePassRun W k edges) := by
    rw [onePassRun_def, OnePassState.init_eq]
    exact onePassMstInv_foldl W k (fun _ ↦ ⊤) edges
      (fun e he ↦ G.ne_of_adj (hsorted.adj he)) hsorted.pairwise
  have hEqG : edgeListGraph edges = G := edgeListGraph_eq_of_isSortedEdgeList hsorted
  have hT := onePassRun_mst_isSpanningTree hG hsorted k
  refine (SimpleGraph.spanning_tree_min_cost_iff_cycle_optimality
    (fun e ↦ (W e : ℝ)) hT.1 hT.2).mpr (fun u v huv p hp f hf ↦ ?_) T' hT'
  have hfrom : SimpleGraph.fromEdgeSet ((onePassRun W k edges).mstEdgeFinset : Set (Sym2 V)) =
      (onePassRun W k edges).mst := OnePassState.fromEdgeSet_mstEdgeFinset _
  have hab : (edgeListGraph edges).Adj u v := hEqG.symm ▸ G.mem_edgeSet.mp huv.1
  have hcycle : ∀ {H : SimpleGraph V}, H = (onePassRun W k edges).mst →
      ∀ (q : H.Walk u v), q.IsPath → f ∈ q.edges → W f ≤ W s(u, v) := by
    rintro H rfl q hq hfq
    exact hinv.cycle_opt hab q hq f hfq
  exact NNReal.coe_le_coe.mpr (hcycle hfrom p hp hf)

/-- **Section 4 Lemma 4.2 + Algorithm 1 MST Optimality for $k$-Cluster Weights**: when `G` is
connected and `k ≤ Fintype.card V`, the tree constructed by `onePassRun` is also a minimum
spanning tree with respect to `kClusterEdgeWeight G W k`. -/
theorem onePassRun_mst_min_cost_kCluster [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    (hG : G.Connected) {W : Sym2 V → ℝ≥0} {edges : List (V × V)}
    (hsorted : IsSortedEdgeList G W edges) {k : ℕ} (hk : k ≤ Fintype.card V)
    (T' : Finset (Sym2 V)) (hT' : G.IsSpanningTree T') :
    ∑ e ∈ (onePassRun W k edges).mstEdgeFinset, (kClusterEdgeWeight G W k e : ℝ) ≤
      ∑ e ∈ T', (kClusterEdgeWeight G W k e : ℝ) :=
  isSpanningTree_kCluster_of_isSpanningTree_standard hG W hk
    (onePassRun_mst_isSpanningTree hG hsorted k)
    (onePassRun_mst_min_cost_standard hG hsorted k) T' hT'

/-- **Section 4 Vertex Filtration Correctness (`main.tex:251`)**: for `2 ≤ k` and any sorted edge
list covering `G`, `onePassRun` computes `kClusterVertexTime G W k` exactly at every vertex. -/
theorem onePassRun_tau_eq_kClusterVertexTime [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    {W : Sym2 V → ℝ≥0} {edges : List (V × V)} (hsorted : IsSortedEdgeList G W edges)
    {k : ℕ} (hk : 2 ≤ k) (v : V) :
    (onePassRun W k edges).tau v = kClusterVertexTime G W k v := by
  have hinv := onePassInv_foldl W hk edges
    (fun e he ↦ G.ne_of_adj (hsorted.adj he)) hsorted.pairwise
  rw [hinv.tau_eq_kCluster v, edgeListGraph_eq_of_isSortedEdgeList hsorted]

/-- **Section 4 Canonical Root Correctness**: for `2 ≤ k`, `final.root v` is the unique canonical
representative `canonicalComponentRep final.tau (final.component v)` of `v`'s component. -/
theorem onePassRun_root_eq_canonicalComponentRep [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    {W : Sym2 V → ℝ≥0} {edges : List (V × V)} (hsorted : IsSortedEdgeList G W edges)
    {k : ℕ} (hk : 2 ≤ k) (v : V) :
    (onePassRun W k edges).root v =
      canonicalComponentRep (onePassRun W k edges).tau ((onePassRun W k edges).component v)
        ((onePassRun W k edges).component_nonempty v) := by
  have hinv := onePassInv_foldl W hk edges
    (fun e he ↦ G.ne_of_adj (hsorted.adj he)) hsorted.pairwise
  exact hinv.root_canonical v

/-- **Section 4 Root Birth Minimality (`main.tex:210`)**:
$\tau(\mathrm{ROOT}(v)) = \min_{x \in C_v} \tau(x)$, stated as `τ(root v) ≤ τ x` for every
`x ∈ component v` (with `root v ∈ component v`). -/
theorem onePassRun_tau_root_le [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    {W : Sym2 V → ℝ≥0} {edges : List (V × V)} (hsorted : IsSortedEdgeList G W edges)
    {k : ℕ} (hk : 2 ≤ k) (v x : V) (hx : x ∈ (onePassRun W k edges).component v) :
    (onePassRun W k edges).tau ((onePassRun W k edges).root v) ≤ (onePassRun W k edges).tau x := by
  rw [onePassRun_root_eq_canonicalComponentRep hsorted hk v]
  exact (canonicalComponentRep_spec _ _ _).2.2.1 x hx

/-- **Section 4 Vertex-Update Count Identity (`main.tex:262`)**: each vertex `v` has its
filtration value updated at most once, so `final.tauUpdates` equals the number of vertices with
finite `kClusterVertexTime`. -/
theorem onePassRun_tauUpdates_eq_card_ne_top [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    {W : Sym2 V → ℝ≥0} {edges : List (V × V)} (hsorted : IsSortedEdgeList G W edges)
    {k : ℕ} (hk : 2 ≤ k) :
    (onePassRun W k edges).tauUpdates =
      (Finset.univ.filter fun x : V ↦ (onePassRun W k edges).tau x ≠ ⊤).card := by
  have hinv := onePassInv_foldl W hk edges
    (fun e he ↦ G.ne_of_adj (hsorted.adj he)) hsorted.pairwise
  exact hinv.tauUpdates_eq.1 hk

/-- **Section 4 Linear Vertex-Update Bound (`main.tex:262`)**:
`final.tauUpdates ≤ Fintype.card V`. -/
theorem onePassRun_tauUpdates_le_card [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    {W : Sym2 V → ℝ≥0} {edges : List (V × V)} (hsorted : IsSortedEdgeList G W edges)
    {k : ℕ} (hk : 2 ≤ k) :
    (onePassRun W k edges).tauUpdates ≤ Fintype.card V := by
  rw [onePassRun_tauUpdates_eq_card_ne_top hsorted hk]
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- For `k = 1`, starting with `τ ≡ 0` (`OnePassState.initZero`, `main.tex:187–188`) computes
`kClusterVertexTime G W 1 = 0` directly with zero vertex updates. -/
theorem onePassRunZeroInit_one_tau_eq_kClusterVertexTime [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} {W : Sym2 V → ℝ≥0} {edges : List (V × V)}
    (hsorted : IsSortedEdgeList G W edges) (v : V) :
    (onePassRunZeroInit W 1 edges).tau v = kClusterVertexTime G W 1 v := by
  have hinv := onePassInv_foldl_zeroInit W edges
    (fun e he ↦ G.ne_of_adj (hsorted.adj he)) hsorted.pairwise
  rw [hinv.tau_eq_kCluster v, edgeListGraph_eq_of_isSortedEdgeList hsorted]

end LoopInvariants

end Papers.arxiv_2310_00350
