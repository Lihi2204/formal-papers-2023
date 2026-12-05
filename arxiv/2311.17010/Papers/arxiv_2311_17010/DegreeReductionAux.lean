module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waldo Galvez, Dylan Hyatt-Denesik, Afrouz
   Jabal Ameli, Laura Sanita, "Node Connectivity Augmentation of Highly Connected Graphs",
   arXiv:2311.17010, https://arxiv.org/abs/2311.17010. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2311_17010.DegreeReductionCore
import Papers.arxiv_2311_17010.Obstructions
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Auxiliary Multigraph & Half-Cost Partial Cover (`Lemma~\ref{lem:reducedegrees}`)

Proves `computePartialCover_spec`: `computePartialCover inst` returns a half-cost partial link set
`F₁ ⊆ inst.links` (`2 * coverCost inst F₁ ≤ coverCost inst opt`) leaving at most `2` uncovered
corners in every high-degree chain component.

## Main results

* `Papers.arxiv_2311_17010.computePartialCover_spec`: exact specification of the half-cost
  partial cover `F₁`.
-/

public section

namespace Papers.arxiv_2311_17010

open Cslib.Algorithms.Lean.Euler

private lemma degree_eq_of_perm_undirected {L₁ L₂ : List (ℕ × ℕ)}
    (h : (L₁.map undirected).Perm (L₂.map undirected)) (v : ℕ) :
    degree L₁ v = degree L₂ v := by
  have hsum : ∀ L : List (ℕ × ℕ), degree L v =
      ((L.map undirected).map (Sym2.lift ⟨fun a b => (if v = a then 1 else 0) +
        (if v = b then 1 else 0), fun a b => by dsimp only; omega⟩)).sum := by
    intro L; induction L with
    | nil => simp [degree]
    | cons e L ih => rw [degree_cons, List.map_cons, List.map_cons, List.sum_cons, ih]; rfl
  rw [hsum L₁, hsum L₂]; exact (h.map _).sum_eq

private lemma map_undirected_filter (p : ℕ → ℕ → Bool) (hp : ∀ a b, p a b = p b a)
    (L : List (ℕ × ℕ)) :
    (L.filter fun e => p e.1 e.2).map undirected =
      (L.map undirected).filter (Sym2.lift ⟨p, hp⟩) := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    rw [List.filter_cons, List.map_cons, List.filter_cons]
    by_cases h : p e.1 e.2 = true <;> simp [h, undirected, ih]

/-- Specification of `computePartialCover` (`main.tex:203-229`):
1. `computePartialCover inst = none` implies `inst` has no feasible `4`-obstruction cover.
2. `computePartialCover inst = some F₁` guarantees `F₁ ⊆ inst.links`,
   `2 * coverCost inst F₁ ≤ coverCost inst opt` for every feasible cover `opt`, and that `F₁`
   covers at least `|corners(G_i)| - 2` corners of every high-degree chain component `G_i`. -/
theorem computePartialCover_spec (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] :
    (computePartialCover inst = none → ¬ ∃ opt, IsFeasibleObstructionCover inst opt) ∧
    (∀ F₁, computePartialCover inst = some F₁ →
      F₁ ⊆ inst.links ∧
      (∀ opt, IsFeasibleObstructionCover inst opt → 2 * coverCost inst F₁ ≤ coverCost inst opt) ∧
      (∀ (j : ℕ) (hj : j < (highDegComps inst).length),
        (corners inst.graph ((highDegComps inst)[j]'hj).verts).card - 2 ≤
          ((corners inst.graph ((highDegComps inst)[j]'hj).verts).filter
            fun u => ∃ f ∈ F₁, u ∈ f).card)) := by
  have hspec := findChainDecompositionData_spec inst.graph inst.no_larger_obstruction
  -- Every feasible `4`-obstruction cover of `inst` is an `N`-edge cover of `cornerEdgeCoverInst`:
  have hopt_to_ec : ∀ opt, IsFeasibleObstructionCover inst opt →
      IsNEdgeCover (cornerEdgeCoverInst inst) opt := by
    intro opt hopt
    obtain ⟨hsub, hdeg3, -⟩ := (isFeasibleObstructionCover_four_iff inst opt).mp hopt
    refine (isNEdgeCover_iff (cornerEdgeCoverInst inst) opt).mpr ⟨fun e he => ?_, fun v hv => ?_⟩
    · have hne : ¬ e.IsDiag :=
        inst.graph.not_isDiag_of_mem_edgeSet (inst.links_subset_edges e (hsub he))
      change e ∈ (SimpleGraph.fromEdgeSet (inst.links : Set (Sym2 (Fin inst.n)))).edgeSet
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      exact ⟨hsub he, hne⟩
    · obtain ⟨c, hc_hi, hvc⟩ := (mem_highDegCorners_iff inst v).mp hv
      have hval := hspec.1 c (List.mem_filter.mp hc_hi).1
      exact hdeg3 v (degree_eq_three_of_mem_corners inst.degree_le_three hval hvc)
  constructor
  · intro hnone ⟨opt, hopt⟩
    rw [computePartialCover_eq] at hnone
    cases hsol : solveNEdgeCover (cornerEdgeCoverInst inst) with
    | none =>
      exact (solveNEdgeCover_none_iff (cornerEdgeCoverInst inst)).mp hsol ⟨opt, hopt_to_ec opt hopt⟩
    | some E_C =>
      rw [hsol] at hnone; dsimp only at hnone; split_ifs at hnone
  · intro F₁ hsome
    rw [computePartialCover_eq] at hsome
    cases hsol : solveNEdgeCover (cornerEdgeCoverInst inst) with
    | none => rw [hsol] at hsome; cases hsome
    | some E_C =>
      rw [hsol] at hsome; dsimp only at hsome
      obtain ⟨hEC_cov_full, hEC_opt⟩ := solveNEdgeCover_some_spec (cornerEdgeCoverInst inst) hsol
      obtain ⟨hEC_edges, hEC_cov⟩ :=
        (isNEdgeCover_iff (cornerEdgeCoverInst inst) E_C).mp hEC_cov_full
      have hEC_sub : E_C ⊆ inst.links := fun e he => by
        have hmem : e ∈ (SimpleGraph.fromEdgeSet (inst.links : Set (Sym2 (Fin inst.n)))).edgeSet :=
          hEC_edges e he
        rw [SimpleGraph.edgeSet_fromEdgeSet] at hmem
        exact hmem.1
      set pairs := edgeFinsetToOrderedPairs E_C
      set H_lab := buildAuxMultigraph inst pairs
      set comps := highDegComps inst
      set k := comps.length
      set n₀ := k + pairs.length
      set H := H_lab.map Prod.fst
      set padRes := safePadTo4Regular n₀ H
      set N := padRes.1
      set H_pad := padRes.2
      set decRes := decompose4RegularList N H_pad
      set P₁ := decRes.1
      set P₂ := decRes.2
      set extRes := extractRealEntries n₀ P₁ H_lab
      set L₁ := extRes.1
      set L₂ := extRes.2
      set Fc₁ : Finset (Sym2 (Fin inst.n)) := (L₁.map fun x => x.2.1).toFinset
      set Fc₂ : Finset (Sym2 (Fin inst.n)) := (L₂.map fun x => x.2.1).toFinset
      have hbuild := buildAuxMultigraph_spec inst hEC_sub hEC_cov
      change (∀ x ∈ H_lab, x.1.1 < n₀ ∧ x.1.2 < n₀) ∧
        (∀ x ∈ H_lab, x.2.1 ∈ E_C ∧ ∀ u ∈ x.2.2, u ∈ x.2.1 ∧ u ∈ highDegCorners inst) ∧
        ((H_lab.map fun x => x.2.1).Nodup) ∧
        (H_lab.Pairwise fun x y => Disjoint x.2.2 y.2.2) ∧
        (∀ (j : ℕ) (hj : j < k),
          (∀ x ∈ H_lab, (x.2.2 ∩ corners inst.graph (comps[j]'hj).verts).card = ends j x.1) ∧
          degree H j = (corners inst.graph (comps[j]'hj).verts).card) ∧
        (∀ t < pairs.length, degree H (k + t) ≤ 1) at hbuild
      obtain ⟨hH_dom, hH_mem, hH_nd, hH_pw, hH_deg_j, hH_deg_t⟩ := hbuild
      have hH_deg_le4 : ∀ v < n₀, degree H v ≤ 4 := by
        intro v hv
        by_cases hvk : v < k
        · rw [(hH_deg_j v hvk).2]
          have hval := hspec.1 (comps[v]'hvk) (List.mem_filter.mp (List.getElem_mem hvk)).1
          rw [← componentDegree_eq_card_corners inst.degree_le_three hval]
          exact ChainComponent.componentDegree_le_four inst.degree_le_three hval
        · have ht : v - k < pairs.length := by omega
          rw [show v = k + (v - k) by omega]
          exact (hH_deg_t (v - k) ht).trans (by omega)
      have hpad := safePadTo4Regular_spec (H := H)
        (fun e he => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he; exact hH_dom x hx) hH_deg_le4
      change n₀ ≤ N ∧ (∀ e ∈ H_pad, e.1 < N ∧ e.2 < N) ∧ (∀ v < N, degree H_pad v = 4) ∧
        (H_pad.filter fun e => decide (e.1 < n₀ ∧ e.2 < n₀)) = H ∧
        (∀ v < n₀, degree (H_pad.filter fun e => !(decide (e.1 < n₀ ∧ e.2 < n₀))) v =
          4 - degree H v) at hpad
      obtain ⟨hN_ge, hHpad_dom, hHpad_deg4, hHpad_real, hHpad_dum_deg⟩ := hpad
      have hdec := decompose4RegularList_isTwoRegular hHpad_dom hHpad_deg4
      change ((P₁ ++ P₂).map undirected).Perm (H_pad.map undirected) ∧
        (∀ v < N, degree P₁ v = 2) ∧ (∀ v < N, degree P₂ v = 2) at hdec
      obtain ⟨hdec_perm, hdec_deg1, hdec_deg2⟩ := hdec
      have hperm_real :
          (((P₁.filter fun e => decide (e.1 < n₀ ∧ e.2 < n₀)) ++
            (P₂.filter fun e => decide (e.1 < n₀ ∧ e.2 < n₀))).map undirected).Perm
          (H.map undirected) := by
        rw [← hHpad_real, ← List.filter_append,
          map_undirected_filter (fun a b => decide (a < n₀ ∧ b < n₀))
            (fun a b => by simp [and_comm]),
          map_undirected_filter (fun a b => decide (a < n₀ ∧ b < n₀))
            (fun a b => by simp [and_comm])]
        exact hdec_perm.filter _
      have hP_sub : ∀ p : Sym2 ℕ,
          ((P₁.filter fun e => decide (e.1 < n₀ ∧ e.2 < n₀)).map undirected).count p ≤
            (H.map undirected).count p := by
        intro p
        rw [← hperm_real.count_eq, List.map_append, List.count_append]
        exact Nat.le_add_right _ _
      have hext := extractRealEntries_spec n₀ P₁ H_lab hP_sub
      change (L₁ ++ L₂).Perm H_lab ∧
        ((L₁.map Prod.fst).map undirected).Perm
          ((P₁.filter fun e => decide (e.1 < n₀ ∧ e.2 < n₀)).map undirected) at hext
      obtain ⟨hL_perm, hL1_perm⟩ := hext
      have hL2_perm : ((L₂.map Prod.fst).map undirected).Perm
          ((P₂.filter fun e => decide (e.1 < n₀ ∧ e.2 < n₀)).map undirected) := by
        have hperm_all : (((L₁ ++ L₂).map Prod.fst).map undirected).Perm
            (((P₁.filter fun e => decide (e.1 < n₀ ∧ e.2 < n₀)) ++
              (P₂.filter fun e => decide (e.1 < n₀ ∧ e.2 < n₀))).map undirected) :=
          ((hL_perm.map Prod.fst).map undirected).trans hperm_real.symm
        rw [List.map_append, List.map_append, List.map_append] at hperm_all
        refine List.perm_iff_count.mpr fun p => ?_
        have hc := ((hL1_perm.symm.append_right _).trans hperm_all).count_eq (a := p)
        rw [List.count_append, List.count_append] at hc
        omega
      -- Helper: any factor `(Lc, Pc)` with `Lc ⊆ H_lab` and `Lc.map fst ~ Pc.filter real`
      -- covers at least `deg(comps[j]) - 2` corners of every high-degree component `j < k`!
      have hfactor_props : ∀ (Lc : List ((ℕ × ℕ) × Sym2 (Fin inst.n) × Finset (Fin inst.n)))
          (Pc : List (ℕ × ℕ)),
          (∀ x ∈ Lc, x ∈ H_lab) → Lc.Nodup →
          (Lc.Pairwise fun x y => Disjoint x.2.2 y.2.2) →
          (∀ v < n₀, degree Pc v = 2) →
          (∀ v < n₀, degree (Pc.filter fun e => !decide (e.1 < n₀ ∧ e.2 < n₀)) v ≤
            4 - degree H v) →
          ((Lc.map Prod.fst).map undirected).Perm
            ((Pc.filter fun e => decide (e.1 < n₀ ∧ e.2 < n₀)).map undirected) →
          let Fc : Finset (Sym2 (Fin inst.n)) := (Lc.map fun x => x.2.1).toFinset
          Fc ⊆ E_C ∧
          ∀ (j : ℕ) (hj : j < k),
            (corners inst.graph (comps[j]'hj).verts).card - 2 ≤
              ((corners inst.graph (comps[j]'hj).verts).filter fun u => ∃ f ∈ Fc, u ∈ f).card := by
        intro Lc Pc hLc_sub _ hLc_pw hPc_deg hPc_dum hLc_perm Fc
        refine ⟨fun e he => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
          exact (hH_mem x (hLc_sub x hx)).1, fun j hj => ?_⟩
        set S_j := corners inst.graph (comps[j]'hj).verts
        -- Sum of `(x.2.2 ∩ S_j).card` over `x ∈ Lc` equals `degree (Lc.map Prod.fst) j`:
        have hdeg_eq : degree (Lc.map Prod.fst) j =
            degree (Pc.filter fun e => decide (e.1 < n₀ ∧ e.2 < n₀)) j :=
          degree_eq_of_perm_undirected hLc_perm j
        have hPc_split : degree Pc j =
            degree (Pc.filter fun e => decide (e.1 < n₀ ∧ e.2 < n₀)) j +
            degree (Pc.filter fun e => !decide (e.1 < n₀ ∧ e.2 < n₀)) j := by
          have haux : ∀ L : List (ℕ × ℕ),
              degree L j = degree (L.filter fun e => decide (e.1 < n₀ ∧ e.2 < n₀)) j +
                degree (L.filter fun e => !decide (e.1 < n₀ ∧ e.2 < n₀)) j := by
            intro L
            induction L with
            | nil => simp [degree]
            | cons e L ih =>
              rw [degree_cons, List.filter_cons, List.filter_cons]
              by_cases h : e.1 < n₀ ∧ e.2 < n₀
              · simp [h, degree_cons, ih]; omega
              · simp [h, degree_cons, ih]; omega
          exact haux Pc
        have hj_n0 : j < n₀ := by omega
        have hdeg_ge : S_j.card - 2 ≤ degree (Lc.map Prod.fst) j := by
          have h1 := hPc_deg j hj_n0
          have h2 := hPc_dum j hj_n0
          have h3 := (hH_deg_j j hj).2
          have h4 := hH_deg_le4 j hj_n0
          dsimp only [S_j] at *
          omega
        -- Union of `x.2.2 ∩ S_j` over `x ∈ Lc` has card = `degree (Lc.map Prod.fst) j` and is a
        -- subset of `S_j.filter (fun u => ∃ f ∈ Fc, u ∈ f)`!
        have hU_card : (Lc.foldl (fun acc x => acc ∪ (x.2.2 ∩ S_j)) ∅).card =
            degree (Lc.map Prod.fst) j :=
          foldl_union_card_eq_degree S_j j Lc hLc_pw
            (fun x hx => (hH_deg_j j hj).1 x (hLc_sub x hx))
        have hU_sub : Lc.foldl (fun acc x => acc ∪ (x.2.2 ∩ S_j)) ∅ ⊆
            S_j.filter fun u => ∃ f ∈ Fc, u ∈ f := by
          intro u hu
          rw [mem_foldl_union_iff] at hu
          rcases hu with h0 | ⟨x, hx, huI⟩
          · cases h0
          · obtain ⟨hux, huS⟩ := Finset.mem_inter.mp huI
            refine Finset.mem_filter.mpr ⟨huS, x.2.1, ?_, ((hH_mem x (hLc_sub x hx)).2 u hux).1⟩
            exact List.mem_toFinset.mpr (List.mem_map_of_mem hx)
        exact hdeg_ge.trans (hU_card ▸ Finset.card_le_card hU_sub)
      -- Dummy degree of `P₁` and `P₂` at `v < n₀` is `≤ 4 - degree H v`:
      have hPc_dum_bound : ∀ v < n₀,
          degree (P₁.filter fun e => !decide (e.1 < n₀ ∧ e.2 < n₀)) v ≤ 4 - degree H v ∧
          degree (P₂.filter fun e => !decide (e.1 < n₀ ∧ e.2 < n₀)) v ≤ 4 - degree H v := by
        intro v hv
        have hperm_dum :
            (((P₁.filter fun e => !decide (e.1 < n₀ ∧ e.2 < n₀)) ++
              (P₂.filter fun e => !decide (e.1 < n₀ ∧ e.2 < n₀))).map undirected).Perm
            ((H_pad.filter fun e => !decide (e.1 < n₀ ∧ e.2 < n₀)).map undirected) := by
          rw [← List.filter_append,
            map_undirected_filter (fun a b => !decide (a < n₀ ∧ b < n₀))
              (fun a b => by simp [and_comm]),
            map_undirected_filter (fun a b => !decide (a < n₀ ∧ b < n₀))
              (fun a b => by simp [and_comm])]
          exact hdec_perm.filter _
        have hsum_dum := degree_eq_of_perm_undirected hperm_dum v
        rw [degree_append, hHpad_dum_deg v hv] at hsum_dum
        exact ⟨by omega, by omega⟩
      -- Disjointness & nodup of `L₁, L₂` inherited from `hL_perm`:
      have hnd12 : ((L₁ ++ L₂).map fun x => x.2.1).Nodup :=
        (hL_perm.map fun x => x.2.1).nodup_iff.mpr hH_nd
      rw [List.map_append, List.nodup_append] at hnd12
      have hdisj_Fc : Disjoint Fc₁ Fc₂ := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        exact hnd12.2.2 e (List.mem_toFinset.mp h1) e (List.mem_toFinset.mp h2) rfl
      have hcost_sum : coverCost inst Fc₁ + coverCost inst Fc₂ ≤ coverCost inst E_C := by
        have hsub_u : Fc₁ ∪ Fc₂ ⊆ E_C := fun e he => by
          rcases Finset.mem_union.mp he with h1 | h2
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h1)
            exact (hH_mem x (hL_perm.subset (List.mem_append_left _ hx))).1
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h2)
            exact (hH_mem x (hL_perm.subset (List.mem_append_right _ hx))).1
        have hmono := coverCost_mono inst hsub_u
        simp only [coverCost_eq_sum] at hmono ⊢
        rw [Finset.sum_union hdisj_Fc] at hmono
        exact hmono
      have hpw_sub : ∀ (Lc : List ((ℕ × ℕ) × Sym2 (Fin inst.n) × Finset (Fin inst.n))),
          (∀ x ∈ Lc, x ∈ H_lab) → (Lc.map fun x => x.2.1).Nodup →
          Lc.Pairwise fun x y => Disjoint x.2.2 y.2.2 := by
        intro Lc hsub hnd
        -- Any two entries of `H_lab` with distinct links have disjoint `x.2.2`!
        have hdisj_ne : ∀ x ∈ H_lab, ∀ y ∈ H_lab, x.2.1 ≠ y.2.1 → Disjoint x.2.2 y.2.2 := by
          have haux : ∀ (M : List ((ℕ × ℕ) × Sym2 (Fin inst.n) × Finset (Fin inst.n))),
              (M.Pairwise fun a b => Disjoint a.2.2 b.2.2) →
              ∀ a ∈ M, ∀ b ∈ M, a.2.1 ≠ b.2.1 → Disjoint a.2.2 b.2.2 := by
            intro M hM
            induction M with
            | nil => intro _ h; cases h
            | cons hd tl ih =>
              obtain ⟨hhd, htl⟩ := List.pairwise_cons.mp hM
              intro a ha b hb hne
              rcases List.mem_cons.mp ha with rfl | hat <;>
                rcases List.mem_cons.mp hb with rfl | hbt
              · exact absurd rfl hne
              · exact hhd b hbt
              · exact (hhd a hat).symm
              · exact ih htl a hat b hbt hne
          exact haux H_lab hH_pw
        induction Lc with
        | nil => exact List.Pairwise.nil
        | cons x xs ihx =>
          obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
          refine List.pairwise_cons.mpr ⟨fun y hy => ?_,
            ihx (fun z hz => hsub z (List.mem_cons_of_mem x hz)) hxs_nd⟩
          exact hdisj_ne x (hsub x List.mem_cons_self) y (hsub y (List.mem_cons_of_mem x hy))
            (fun heq => hx_not (by
              have hm : y.2.1 ∈ xs.map (fun z => z.2.1) := List.mem_map_of_mem hy
              rwa [← heq] at hm))
      have hF1_props := hfactor_props L₁ P₁ (fun x hx => hL_perm.subset (List.mem_append_left _ hx))
        (List.Nodup.of_map _ hnd12.1)
        (hpw_sub L₁ (fun x hx => hL_perm.subset (List.mem_append_left _ hx)) hnd12.1)
        (fun v hv => hdec_deg1 v (by omega)) (fun v hv => (hPc_dum_bound v hv).1) hL1_perm
      have hF2_props := hfactor_props L₂ P₂
        (fun x hx => hL_perm.subset (List.mem_append_right _ hx))
        (List.Nodup.of_map _ hnd12.2.1)
        (hpw_sub L₂ (fun x hx => hL_perm.subset (List.mem_append_right _ hx)) hnd12.2.1)
        (fun v hv => hdec_deg2 v (by omega)) (fun v hv => (hPc_dum_bound v hv).2) hL2_perm
      have hF1_eq_and_cov : F₁ ⊆ inst.links ∧ 2 * coverCost inst F₁ ≤ coverCost inst E_C ∧
          ∀ (j : ℕ) (hj : j < k),
            (corners inst.graph (comps[j]'hj).verts).card - 2 ≤
              ((corners inst.graph (comps[j]'hj).verts).filter fun u => ∃ f ∈ F₁, u ∈ f).card := by
        split_ifs at hsome with hle
        · have heq : F₁ = Fc₁ := (Option.some.inj hsome).symm; subst heq
          exact ⟨hF1_props.1.trans hEC_sub, by omega, hF1_props.2⟩
        · have heq : F₁ = Fc₂ := (Option.some.inj hsome).symm; subst heq
          exact ⟨hF2_props.1.trans hEC_sub, by omega, hF2_props.2⟩
      obtain ⟨hF1_sub, hF1_half_EC, hF1_cov_j⟩ := hF1_eq_and_cov
      refine ⟨hF1_sub, ?_, hF1_cov_j⟩
      -- Claim (a): `2 * coverCost inst F₁ ≤ coverCost inst opt`:
      · intro opt hopt
        have hle_Z : nEdgeCoverCost (cornerEdgeCoverInst inst) E_C ≤
            nEdgeCoverCost (cornerEdgeCoverInst inst) opt :=
          hEC_opt opt (hopt_to_ec opt hopt)
        have hcast_eq : ∀ F : Finset (Sym2 (Fin inst.n)),
            nEdgeCoverCost (cornerEdgeCoverInst inst) F = (coverCost inst F : ℤ) := fun F => by
          change ∑ e ∈ F, (inst.cost e : ℤ) = ((∑ e ∈ F, inst.cost e : ℕ) : ℤ)
          induction F using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, ih, Int.natCast_add]
        rw [hcast_eq E_C, hcast_eq opt] at hle_Z
        have hle_N : coverCost inst E_C ≤ coverCost inst opt := Int.ofNat_le.mp hle_Z
        omega

end Papers.arxiv_2311_17010
