module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Friggstad, Ramin Mousavi, "An
   $O(\log k)$-Approximation for Directed Steiner Tree in Planar Graphs", arXiv:2302.04747,
   https://arxiv.org/abs/2302.04747. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04747.PlanarMinor

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Distance Scaling Reduction (Lemma 5, Appendix A)

This module formalizes Lemma 5 (`\label{lem: poly bounded dist}`, Appendix A) of Friggstad and
Mousavi (`arXiv:2302.04747`): by pruning unreachable/distant vertices and expensive edges and
scaling edge costs to positive integers `c'_e = ⌊c_e · n' / (ε · Δ)⌋ + 1 ≥ 1`, any `α`-approximation
for planar MR-DST instances with positive integer edge costs and polynomially bounded distances
`d_{c'}(R, v) ≤ |X| · |V| / ε + |V|` yields an `α (1 + ε)`-approximation for general planar MR-DST
instances (and in particular single-rooted planar DST).

## Main definitions

* `Papers.arxiv_2302_04747.HasPolyBoundedIntDistances`: positive integer edge costs `c_e ≥ 1`
  and distance bound `d_c(R, v) ≤ |X| · |V| / ε + |V|` for all `v ∈ V`.

## Main results

* `Papers.arxiv_2302_04747.poly_bounded_distances`: Lemma 5.
-/

public section

namespace Papers.arxiv_2302_04747

open Cslib.Complexity Cslib.Complexity.Graph
open scoped List

/-- A planar MR-DST instance has positive integer edge costs `c_e ≥ 1` and shortest-dipath
distances from `I.roots` bounded by `|X| · |V| / ε + |V|`. -/
def HasPolyBoundedIntDistances (ε : ℝ) (I : MRDSTInstance) : Prop :=
  (∀ e : Fin I.graph.edges.length, ∃ m : ℕ, 1 ≤ m ∧ I.cost e = (m : ℝ)) ∧
  (∀ v ∈ I.graph.vertices,
    distFromSet I.graph I.cost I.roots v ≤
      (((I.terminals.card * (vertexFinset I.graph).card : ℕ) : ℝ) / ε +
        ((vertexFinset I.graph).card : ℝ) : ℝ))

/-- Characterization of `HasPolyBoundedIntDistances`. -/
theorem hasPolyBoundedIntDistances_iff (ε : ℝ) (I : MRDSTInstance) :
    HasPolyBoundedIntDistances ε I ↔
      (∀ e : Fin I.graph.edges.length, ∃ m : ℕ, 1 ≤ m ∧ I.cost e = (m : ℝ)) ∧
      (∀ v ∈ I.graph.vertices,
        distFromSet I.graph I.cost I.roots v ≤
          (((I.terminals.card * (vertexFinset I.graph).card : ℕ) : ℝ) / ε +
            ((vertexFinset I.graph).card : ℝ) : ℝ)) := Iff.rfl

/-- Every edge on a dipath starting from `r ∈ I.roots` with total cost `≤ B` has both endpoints
at distance `≤ B` from `I.roots` and cost `≤ B`. -/
theorem dipath_edges_le_bound {I : MRDSTInstance} {B : ℝ} {r v : ℕ}
    {p : List (Fin I.graph.edges.length)}
    (hr : r ∈ I.roots) (hp : IsDiwalk I.graph Finset.univ r v p) (hpcost : walkCost I.cost p ≤ B) :
    ∀ e ∈ p,
      distFromSet I.graph I.cost I.roots (I.graph.edges[e]).1 ≤ (B : WithTop ℝ) ∧
      distFromSet I.graph I.cost I.roots (I.graph.edges[e]).2 ≤ (B : WithTop ℝ) ∧
      I.cost e ≤ B := by
  have hgen : ∀ {u : ℕ} {l : List (Fin I.graph.edges.length)},
      IsDiwalk I.graph Finset.univ u v l →
      distFromSet I.graph I.cost I.roots u + (walkCost I.cost l : WithTop ℝ) ≤ (B : WithTop ℝ) →
      ∀ e ∈ l,
        distFromSet I.graph I.cost I.roots (I.graph.edges[e]).1 ≤ (B : WithTop ℝ) ∧
        distFromSet I.graph I.cost I.roots (I.graph.edges[e]).2 ≤ (B : WithTop ℝ) ∧
        I.cost e ≤ B := by
    intro u l hl hbound e he
    induction l generalizing u with
    | nil => cases he
    | cons a as ih =>
      rw [isDiwalk_cons] at hl; rcases hl with ⟨-, hasrc, harest⟩
      rw [walkCost_cons, WithTop.coe_add, ← add_assoc] at hbound
      have hdu_le : distFromSet I.graph I.cost I.roots u ≤ (B : WithTop ℝ) := by
        have hnn : (0 : WithTop ℝ) ≤ ((I.cost a + walkCost I.cost as : ℝ) : WithTop ℝ) :=
          WithTop.coe_le_coe.mpr
            (add_nonneg (I.cost_nonneg a) (walkCost_nonneg I.cost_nonneg as))
        have hstep := add_le_add_right hnn (distFromSet I.graph I.cost I.roots u)
        rw [add_zero] at hstep
        exact hstep.trans (by simpa [WithTop.coe_add, add_assoc] using hbound)
      have hdv_le_sum : distFromSet I.graph I.cost I.roots (I.graph.edges[a]).2 ≤
          distFromSet I.graph I.cost I.roots u + (I.cost a : WithTop ℝ) := by
        obtain ⟨r', hr', hdeq⟩ := exists_mem_distFromSet_eq (G := I.graph) (c := I.cost)
          I.roots_nonempty u
        rw [hdeq]
        have hstep_da : dist I.graph I.cost u (I.graph.edges[a]).2 ≤ (I.cost a : WithTop ℝ) := by
          have hw : IsDiwalk I.graph Finset.univ u (I.graph.edges[a]).2 [a] := by
            rw [isDiwalk_cons, isDiwalk_nil]; exact ⟨Finset.mem_univ a, hasrc, rfl⟩
          simpa [walkCost_cons, walkCost_nil] using dist_le_walkCost I.cost_nonneg hw
        exact (distFromSet_le hr').trans
          ((dist_triangle I.cost_nonneg r' u _).trans (add_le_add_right hstep_da _))
      have hdv_bound : distFromSet I.graph I.cost I.roots (I.graph.edges[a]).2 +
          (walkCost I.cost as : WithTop ℝ) ≤ (B : WithTop ℝ) :=
        (add_le_add_left hdv_le_sum _).trans hbound
      rcases List.mem_cons.mp he with rfl | he'
      · have hdv_le : distFromSet I.graph I.cost I.roots (I.graph.edges[e]).2 ≤
            (B : WithTop ℝ) := by
          have hnn : (0 : WithTop ℝ) ≤ (walkCost I.cost as : WithTop ℝ) :=
            WithTop.coe_le_coe.mpr (walkCost_nonneg I.cost_nonneg as)
          have hstep :=
            add_le_add_right hnn (distFromSet I.graph I.cost I.roots (I.graph.edges[e]).2)
          rw [add_zero] at hstep
          exact hstep.trans hdv_bound
        have hca_le : I.cost e ≤ B := by
          have hdu_nn : (0 : WithTop ℝ) ≤ distFromSet I.graph I.cost I.roots u := by
            obtain ⟨r', -, hdeq⟩ := exists_mem_distFromSet_eq (G := I.graph) (c := I.cost)
              I.roots_nonempty u
            rw [hdeq]; exact dist_nonneg I.cost_nonneg r' u
          have hws_nn : (0 : WithTop ℝ) ≤ (walkCost I.cost as : WithTop ℝ) :=
            WithTop.coe_le_coe.mpr (walkCost_nonneg I.cost_nonneg as)
          have h1 : (I.cost e : WithTop ℝ) ≤ (B : WithTop ℝ) := by
            calc (I.cost e : WithTop ℝ) = 0 + (I.cost e : WithTop ℝ) + 0 := by simp
              _ ≤ distFromSet I.graph I.cost I.roots u + (I.cost e : WithTop ℝ) +
                    (walkCost I.cost as : WithTop ℝ) :=
                  add_le_add (add_le_add_left hdu_nn _) hws_nn
              _ ≤ (B : WithTop ℝ) := hbound
          exact WithTop.coe_le_coe.mp h1
        exact ⟨hasrc.symm ▸ hdu_le, hdv_le, hca_le⟩
      · exact ih harest hdv_bound he'
  have hr0 : distFromSet I.graph I.cost I.roots r ≤ (0 : ℝ) :=
    (distFromSet_le hr).trans_eq (dist_self I.cost_nonneg r)
  have hb0 : distFromSet I.graph I.cost I.roots r + (walkCost I.cost p : WithTop ℝ) ≤
      (B : WithTop ℝ) := by
    calc distFromSet I.graph I.cost I.roots r + (walkCost I.cost p : WithTop ℝ)
        ≤ (0 : WithTop ℝ) + (walkCost I.cost p : WithTop ℝ) := add_le_add_left hr0 _
      _ = (walkCost I.cost p : WithTop ℝ) := zero_add _
      _ ≤ (B : WithTop ℝ) := WithTop.coe_le_coe.mpr hpcost
  exact hgen hp hb0

/-- Pruned subgraph keeping vertices `v ∈ V'` and edges with both endpoints in `V'` and cost
`≤ kΔ`, together with its injective edge correspondence back to `I.graph`. -/
private theorem exists_pruned_scaled_instance {I : MRDSTInstance} (hP : IsPlanar I.graph)
    {ε Δ : ℝ} (hε : 0 < ε) (hΔ_pos : 0 < Δ)
    (hopt_le : I.optCost ≤ (I.terminals.card : ℝ) * Δ)
    (hI : I.Feasible)
    (hterms_le : ∀ t ∈ I.terminals,
      distFromSet I.graph I.cost I.roots t ≤ ((I.terminals.card : ℝ) * Δ : WithTop ℝ)) :
    ∃ (I' : MRDSTInstance) (origE : Fin I'.graph.edges.length → Fin I.graph.edges.length),
      IsPlanar I'.graph ∧ I'.Feasible ∧
      I'.roots = I.roots ∧ I'.terminals = I.terminals ∧
      HasPolyBoundedIntDistances ε I' ∧
      Function.Injective origE ∧
      (∀ j, I'.graph.edges[j] = I.graph.edges[origE j]) ∧
      0 < (vertexFinset I'.graph).card ∧
      (∀ j, I.cost (origE j) * ((vertexFinset I'.graph).card : ℝ) / (ε * Δ) ≤ I'.cost j) ∧
      I'.optCost ≤
        I.optCost * ((vertexFinset I'.graph).card : ℝ) / (ε * Δ) +
          ((vertexFinset I'.graph).card : ℝ) := by
  classical
  let kΔ : ℝ := (I.terminals.card : ℝ) * Δ
  let V' : Finset ℕ := (vertexFinset I.graph).filter fun v =>
    distFromSet I.graph I.cost I.roots v ≤ (kΔ : WithTop ℝ)
  have hroots_V' : I.roots ⊆ V' := by
    intro r hr
    refine Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr (I.roots_sub r hr), ?_⟩
    have h0 : distFromSet I.graph I.cost I.roots r ≤ (0 : ℝ) :=
      (distFromSet_le hr).trans_eq (dist_self I.cost_nonneg r)
    exact h0.trans (WithTop.coe_le_coe.mpr (mul_nonneg (Nat.cast_nonneg _) hΔ_pos.le))
  have hterms_V' : I.terminals ⊆ V' := fun t ht =>
    Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr (I.terminals_sub t ht), hterms_le t ht⟩
  let edgePred (e : Fin I.graph.edges.length) : Bool :=
    decide ((I.graph.edges[e]).1 ∈ V' ∧ (I.graph.edges[e]).2 ∈ V' ∧ I.cost e ≤ kΔ)
  let keptIdxs : List (Fin I.graph.edges.length) :=
    (List.finRange I.graph.edges.length).filter edgePred
  let G' : Graph := ⟨V'.toList, keptIdxs.map fun e => I.graph.edges[e]⟩
  have hVG' : ValidGraph G' := by
    rw [validGraph_iff]
    intro p hp
    simp only [G', List.mem_map, keptIdxs, List.mem_filter, edgePred, decide_eq_true_eq] at hp
    obtain ⟨e, ⟨-, h1, h2, -⟩, rfl⟩ := hp
    exact ⟨Finset.mem_toList.mpr h1, Finset.mem_toList.mpr h2⟩
  have hPG' : IsPlanar G' := by
    have hsub_edges : G'.edges <+ I.graph.edges := by
      have hmap_all : (List.finRange I.graph.edges.length).map (fun e => I.graph.edges[e]) =
          I.graph.edges := List.map_getElem_finRange I.graph.edges
      rw [← hmap_all]
      exact (List.filter_sublist).map _
    have hPmid : IsPlanar ⟨I.graph.vertices, G'.edges⟩ :=
      isPlanar_of_sublist_edges I.valid hsub_edges hP
    have hVmid : ValidGraph ⟨I.graph.vertices, G'.edges⟩ := by
      have hVI := I.valid
      rw [validGraph_iff] at hVI ⊢
      intro p hp
      exact hVI p (hsub_edges.subset hp)
    exact isPlanar_of_edges_eq hVmid hVG' rfl hPmid
  have hkept_len : G'.edges.length = keptIdxs.length := List.length_map _
  let origE (j : Fin G'.edges.length) : Fin I.graph.edges.length := keptIdxs[finCongr hkept_len j]
  have horigE_inj : Function.Injective origE := by
    have hnd : keptIdxs.Nodup := (List.nodup_finRange _).filter edgePred
    intro j₁ j₂ h
    exact (finCongr hkept_len).injective (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h))
  have horigE_eq : ∀ j : Fin G'.edges.length, G'.edges[j] = I.graph.edges[origE j] := fun j => by
    simp only [G', origE, Fin.getElem_fin, List.getElem_map]; rfl
  have hex_origE : ∀ e : Fin I.graph.edges.length, edgePred e = true →
      ∃ j : Fin G'.edges.length, origE j = e := by
    intro e he
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem
      (List.mem_filter.mpr ⟨List.mem_finRange e, he⟩ : e ∈ keptIdxs)
    exact ⟨(finCongr hkept_len).symm ⟨idx, hidx⟩,
      by simp only [origE, Equiv.apply_symm_apply]; rfl⟩
  have hV'eq : vertexFinset G' = V' := by ext v; simp [mem_vertexFinset, G']
  have hn'_pos : 0 < V'.card := by
    obtain ⟨r₀, hr₀⟩ := I.roots_nonempty
    exact Finset.card_pos.mpr ⟨r₀, hroots_V' hr₀⟩
  let n' : ℕ := V'.card
  have hn'R_pos : (0 : ℝ) < (n' : ℝ) := Nat.cast_pos.mpr hn'_pos
  have hεΔ_pos : 0 < ε * Δ := mul_pos hε hΔ_pos
  let cNat (j : Fin G'.edges.length) : ℕ :=
    Nat.floor (I.cost (origE j) * (n' : ℝ) / (ε * Δ)) + 1
  have hcNat_ge : ∀ j, I.cost (origE j) * (n' : ℝ) / (ε * Δ) ≤ (cNat j : ℝ) := fun j => by
    simpa [cNat] using (Nat.lt_floor_add_one (I.cost (origE j) * (n' : ℝ) / (ε * Δ))).le
  have hcNat_le : ∀ j, (cNat j : ℝ) ≤ I.cost (origE j) * (n' : ℝ) / (ε * Δ) + 1 := fun j => by
    have hle := Nat.floor_le
      (div_nonneg (mul_nonneg (I.cost_nonneg (origE j)) (Nat.cast_nonneg n')) hεΔ_pos.le)
    dsimp only [cNat]; push_cast; linarith
  let I' : MRDSTInstance :=
    { graph := G', cost := fun j => (cNat j : ℝ), cost_nonneg := fun j => Nat.cast_nonneg _
      valid := hVG', roots := I.roots, roots_sub := fun r hr => Finset.mem_toList.mpr (hroots_V' hr)
      roots_nonempty := I.roots_nonempty, terminals := I.terminals
      terminals_sub := fun t ht => Finset.mem_toList.mpr (hterms_V' ht)
      disjoint_roots_terminals := I.disjoint_roots_terminals }
  have hlift_path : ∀ {r v : ℕ} {p : List (Fin I.graph.edges.length)},
      r ∈ I.roots → IsDipath I.graph Finset.univ r v p → walkCost I.cost p ≤ kΔ →
      ∃ p' : List (Fin G'.edges.length),
        IsDipath G' Finset.univ r v p' ∧ p'.map origE = p := by
    intro r v p hr hp hpcost
    have hall_pred : ∀ e ∈ p, edgePred e = true := fun e he => by
      obtain ⟨h1, h2, h3⟩ := dipath_edges_le_bound hr hp.isDiwalk hpcost e he
      simp only [edgePred, decide_eq_true_eq]
      exact ⟨Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr (I.valid.endpoints_mem e).1, h1⟩,
        Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr (I.valid.endpoints_mem e).2, h2⟩, h3⟩
    have hbuild : ∀ {u : ℕ} {l : List (Fin I.graph.edges.length)},
        IsDiwalk I.graph Finset.univ u v l → (∀ e ∈ l, edgePred e = true) →
        ∃ l' : List (Fin G'.edges.length),
          IsDiwalk G' Finset.univ u v l' ∧ l'.map origE = l ∧
          diwalkVertices G' u l' = diwalkVertices I.graph u l := by
      intro u l hl hpr
      induction l generalizing u with
      | nil =>
        rw [isDiwalk_nil] at hl
        exact ⟨[], by rw [isDiwalk_nil]; exact hl, rfl, by simp [diwalkVertices_nil]⟩
      | cons e es ih =>
        rw [isDiwalk_cons] at hl
        obtain ⟨j, hj⟩ := hex_origE e (hpr e List.mem_cons_self)
        obtain ⟨ls', hls', hmap, hverts⟩ :=
          ih hl.2.2 fun x hx => hpr x (List.mem_cons_of_mem e hx)
        have hge : G'.edges[j] = I.graph.edges[e] :=
          (horigE_eq j).trans (congrArg (fun x : Fin I.graph.edges.length => I.graph.edges[x]) hj)
        refine ⟨j :: ls', ?_, by simp [hj, hmap], ?_⟩
        · rw [isDiwalk_cons]; exact ⟨Finset.mem_univ j, hge.symm ▸ hl.2.1, hge.symm ▸ hls'⟩
        · simp only [diwalkVertices_cons]; exact congrArg (u :: ·) (hge.symm ▸ hverts)
    obtain ⟨p', hp'w, hp'map, hp'v⟩ := hbuild hp.isDiwalk hall_pred
    exact ⟨p', IsDipath.mk hp'w (hp'v.symm ▸ hp.nodup_vertices), hp'map⟩
  have hpoly : HasPolyBoundedIntDistances ε I' := by
    refine ⟨fun j => ⟨cNat j, Nat.succ_pos _, rfl⟩, fun v hv => ?_⟩
    have hvV' : v ∈ V' := Finset.mem_toList.mp hv
    have hdv_le : distFromSet I.graph I.cost I.roots v ≤ (kΔ : WithTop ℝ) :=
      (Finset.mem_filter.mp hvV').2
    have hdv_ne_top : distFromSet I.graph I.cost I.roots v ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top hdv_le
    obtain ⟨r, hr, hdeq⟩ := exists_mem_distFromSet_eq (G := I.graph) (c := I.cost)
      I.roots_nonempty v
    have hreach : Reachable I.graph Finset.univ r v := by
      rw [← dist_ne_top_iff_reachable, ← hdeq]; exact hdv_ne_top
    obtain ⟨p, hp, hpcost, -⟩ := exists_min_dipath_of_reachable I.cost_nonneg hreach
    have hpcost_le : walkCost I.cost p ≤ kΔ :=
      WithTop.coe_le_coe.mp (hpcost.trans_le (hdeq.symm.trans_le hdv_le))
    obtain ⟨p', hp', hp'map⟩ := hlift_path hr hp hpcost_le
    have hlen_le : p'.length ≤ n' := by
      have hsub : (diwalkVertices G' r p').toFinset ⊆ V' := by
        intro x hx
        have hwalk_v : ∀ {u w : ℕ} {l : List (Fin G'.edges.length)},
            IsDiwalk G' Finset.univ u w l → u ∈ V' →
            ∀ y ∈ diwalkVertices G' u l, y ∈ V' := by
          intro u w l hl hu y hy
          induction l generalizing u with
          | nil => simp only [diwalkVertices_nil, List.mem_singleton] at hy; exact hy ▸ hu
          | cons j js ih =>
            rw [isDiwalk_cons] at hl; rw [diwalkVertices_cons] at hy
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact hu
            · exact ih hl.2.2 (Finset.mem_toList.mp (hVG'.endpoints_mem j).2) hy'
        exact hwalk_v hp'.isDiwalk (hroots_V' hr) x (List.mem_toFinset.mp hx)
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hp'.nodup_vertices, length_diwalkVertices] at hcard
      omega
    have hcost_p' : walkCost I'.cost p' ≤
        walkCost I.cost p * (n' : ℝ) / (ε * Δ) + (p'.length : ℝ) := by
      have hgen : ∀ (l : List (Fin G'.edges.length)),
          walkCost I'.cost l ≤
            walkCost I.cost (l.map origE) * (n' : ℝ) / (ε * Δ) + (l.length : ℝ) := by
        intro l
        induction l with
        | nil => simp [walkCost_nil]
        | cons j js ih =>
          rw [List.map_cons, walkCost_cons, walkCost_cons, List.length_cons]
          have hj := hcNat_le j
          push_cast
          have hdiv : (I.cost (origE j) + walkCost I.cost (js.map origE)) * (n' : ℝ) / (ε * Δ) =
              I.cost (origE j) * (n' : ℝ) / (ε * Δ) +
                walkCost I.cost (js.map origE) * (n' : ℝ) / (ε * Δ) := by ring
          rw [hdiv]; linarith
      simpa only [hp'map] using hgen p'
    have hbound : walkCost I'.cost p' ≤
        (((I.terminals.card * (vertexFinset G').card : ℕ) : ℝ) / ε +
          ((vertexFinset G').card : ℝ)) := by
      rw [hV'eq]
      have h1 : walkCost I.cost p * (n' : ℝ) / (ε * Δ) ≤
          (I.terminals.card : ℝ) * (n' : ℝ) / ε := by
        have hstep : walkCost I.cost p * (n' : ℝ) / (ε * Δ) ≤ kΔ * (n' : ℝ) / (ε * Δ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpcost_le hn'R_pos.le) hεΔ_pos.le
        have hsimp : kΔ * (n' : ℝ) / (ε * Δ) = (I.terminals.card : ℝ) * (n' : ℝ) / ε := by
          dsimp only [kΔ]; field_simp [hΔ_pos.ne', hε.ne']
        exact hstep.trans_eq hsimp
      have h2 : (p'.length : ℝ) ≤ (n' : ℝ) := Nat.cast_le.mpr hlen_le
      push_cast; linarith
    exact (distFromSet_le hr).trans
      ((dist_le_walkCost I'.cost_nonneg hp'.isDiwalk).trans (WithTop.coe_le_coe.mpr hbound))
  -- Lift an optimal branching `B` of `I` into `I'`.
  obtain ⟨Fopt, hFopt, hFopt_cost⟩ := I.exists_opt_solution hI
  obtain ⟨B, -, hBfeas, _, hBindeg, hBinc, -, hBcost_le⟩ :=
    exists_feasible_branching_le_cost hFopt
  have hBcost_eq : edgeSetCost I.cost B = I.optCost :=
    le_antisymm (hBcost_le.trans_eq hFopt_cost) (I.optCost_le hBfeas)
  have hB_pred : ∀ e ∈ B, edgePred e = true := by
    intro e heB
    have hce : I.cost e ≤ kΔ := by
      have h1 : I.cost e ≤ edgeSetCost I.cost B := by
        rw [edgeSetCost_eq_sum]; exact Finset.single_le_sum (fun x _ => I.cost_nonneg x) heB
      exact h1.trans (hBcost_eq.trans_le hopt_le)
    obtain ⟨r, hr, hru⟩ := hBinc e heB
    have hreach_bound : ∀ {w : ℕ}, Reachable I.graph B r w →
        distFromSet I.graph I.cost I.roots w ≤ (kΔ : WithTop ℝ) := by
      intro w hrw
      obtain ⟨pw, hpw⟩ := reachable_iff_exists_isDipath.mp hrw
      have h1 : distFromSet I.graph I.cost I.roots w ≤ (walkCost I.cost pw : WithTop ℝ) :=
        (distFromSet_le hr).trans
          (dist_le_walkCost I.cost_nonneg (hpw.isDiwalk.mono (Finset.subset_univ _)))
      have h2 : walkCost I.cost pw ≤ kΔ := by
        rw [hpw.walkCost_eq_edgeSetCost]
        exact (edgeSetCost_mono I.cost_nonneg fun x hx =>
          hpw.isDiwalk.mem_edges (List.mem_toFinset.mp hx)).trans (hBcost_eq.trans_le hopt_le)
      exact h1.trans (WithTop.coe_le_coe.mpr h2)
    have hrv : Reachable I.graph B r (I.graph.edges[e]).2 :=
      hru.trans (Reachable.of_isDiwalk (p := [e])
        (by rw [isDiwalk_cons, isDiwalk_nil]; exact ⟨heB, rfl, rfl⟩))
    simp only [edgePred, decide_eq_true_eq]
    exact ⟨Finset.mem_filter.mpr
        ⟨mem_vertexFinset.mpr (I.valid.endpoints_mem e).1, hreach_bound hru⟩,
      Finset.mem_filter.mpr
        ⟨mem_vertexFinset.mpr (I.valid.endpoints_mem e).2, hreach_bound hrv⟩,
      hce⟩
  let B' : Finset (Fin G'.edges.length) := Finset.univ.filter fun j => origE j ∈ B
  have hB'_feas : I'.IsFeasible B' := by
    rw [MRDSTInstance.isFeasible_iff]
    intro t ht
    obtain ⟨r, hr, hreach⟩ := (MRDSTInstance.isFeasible_iff I B).mp hBfeas t ht
    obtain ⟨p, hp⟩ := reachable_iff_exists_isDipath.mp hreach
    refine ⟨r, hr, ?_⟩
    have hgen : ∀ {u w : ℕ} {l : List (Fin I.graph.edges.length)},
        IsDiwalk I.graph B u w l → Reachable G' B' u w := by
      intro u w l hl
      induction l generalizing u with
      | nil => rw [isDiwalk_nil] at hl; subst hl; exact Reachable.refl _ _ _
      | cons e es ih =>
        rw [isDiwalk_cons] at hl
        obtain ⟨j, hj⟩ := hex_origE e (hB_pred e hl.1)
        have hjB' : j ∈ B' := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm ▸ hl.1⟩
        have hge : G'.edges[j] = I.graph.edges[e] :=
          (horigE_eq j).trans (congrArg (fun x : Fin I.graph.edges.length => I.graph.edges[x]) hj)
        have hstep : Reachable G' B' u (I.graph.edges[e]).2 :=
          Reachable.of_isDiwalk (p := [j]) (by
            rw [isDiwalk_cons, isDiwalk_nil]; exact ⟨hjB', hge.symm ▸ hl.2.1, hge.symm ▸ rfl⟩)
        exact hstep.trans (ih hl.2.2)
    exact hgen hp.isDiwalk
  have hB'_img : B'.image origE = B := by
    ext e
    simp only [Finset.mem_image, B', Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, h, heq⟩ => heq ▸ h, fun heB => by
      obtain ⟨j, hj⟩ := hex_origE e (hB_pred e heB); exact ⟨j, hj.symm ▸ heB, hj⟩⟩
  have hB'_card : B'.card ≤ n' := by
    have hcard_eq : B'.card = B.card := by
      rw [← hB'_img]
      exact (Finset.card_image_of_injective B' horigE_inj).symm
    have hinjB : Set.InjOn (fun e : Fin I.graph.edges.length => (I.graph.edges[e]).2) (B : Set _) :=
      fun e₁ he₁ e₂ he₂ heq => hBindeg e₁ he₁ e₂ he₂ heq
    have himg_sub : B.image (fun e => (I.graph.edges[e]).2) ⊆ V' := by
      intro v hv
      obtain ⟨e, heB, rfl⟩ := Finset.mem_image.mp hv
      have hpr := hB_pred e heB
      simp only [edgePred, decide_eq_true_eq] at hpr
      exact hpr.2.1
    rw [hcard_eq]
    calc B.card
        = (B.image fun e => (I.graph.edges[e]).2).card := (Finset.card_image_of_injOn hinjB).symm
      _ ≤ V'.card := Finset.card_le_card himg_sub
  have hI'_opt_le : I'.optCost ≤ I.optCost * (n' : ℝ) / (ε * Δ) + (n' : ℝ) := by
    have h1 := I'.optCost_le hB'_feas
    have h2 : edgeSetCost I'.cost B' ≤
        (∑ j ∈ B', I.cost (origE j)) * (n' : ℝ) / (ε * Δ) + (B'.card : ℝ) := by
      rw [edgeSetCost_eq_sum]
      calc ∑ j ∈ B', (cNat j : ℝ)
          ≤ ∑ j ∈ B', (I.cost (origE j) * (n' : ℝ) / (ε * Δ) + 1) :=
            Finset.sum_le_sum fun j _ => hcNat_le j
        _ = (∑ j ∈ B', I.cost (origE j)) * (n' : ℝ) / (ε * Δ) + (B'.card : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
              ← Finset.sum_div, ← Finset.sum_mul]
    have hsumB : ∑ j ∈ B', I.cost (origE j) = I.optCost := by
      rw [← hBcost_eq, edgeSetCost_eq_sum, ← hB'_img]
      exact (Finset.sum_image fun _ _ _ _ h => horigE_inj h).symm
    have hcardR : (B'.card : ℝ) ≤ (n' : ℝ) := Nat.cast_le.mpr hB'_card
    rw [hsumB] at h2
    linarith
  have hcardG' : (vertexFinset I'.graph).card = n' := congrArg Finset.card hV'eq
  exact ⟨I', origE, hPG', I'.feasible_iff_exists.mpr ⟨B', hB'_feas⟩, rfl, rfl, hpoly,
    horigE_inj, horigE_eq, hcardG'.symm ▸ hn'_pos,
    fun j => by rw [hcardG']; exact hcNat_ge j,
    by rw [hcardG']; exact hI'_opt_le⟩

/-- **Lemma 5** (`\label{lem: poly bounded dist}`, Appendix A):
For any `ε > 0` and approximation ratio `α ≥ 0`, if every feasible planar MR-DST instance with
positive integer edge costs `c'_e ≥ 1` and `d_{c'}(R, v) ≤ |X| · |V| / ε + |V|` admits a feasible
solution of cost at most `α · opt`, then every feasible planar MR-DST instance `I` (with the same
root and terminal sets) admits a feasible solution of cost at most `α · (1 + ε) · opt(I)`. -/
theorem poly_bounded_distances {ε α : ℝ} (hε : 0 < ε) (hα : 0 ≤ α)
    (I : MRDSTInstance) (hP : IsPlanar I.graph) (hI : I.Feasible)
    (hsolve : ∀ I' : MRDSTInstance, IsPlanar I'.graph → I'.Feasible →
      I'.roots = I.roots → I'.terminals = I.terminals →
      HasPolyBoundedIntDistances ε I' →
      ∃ F' : Finset (Fin I'.graph.edges.length),
        I'.IsFeasible F' ∧ edgeSetCost I'.cost F' ≤ α * I'.optCost) :
    ∃ F : Finset (Fin I.graph.edges.length),
      I.IsFeasible F ∧ edgeSetCost I.cost F ≤ α * (1 + ε) * I.optCost := by
  classical
  by_cases hXempty : I.terminals = ∅
  · refine ⟨∅, ?_, ?_⟩
    · rw [MRDSTInstance.isFeasible_iff]
      intro t ht; rw [hXempty] at ht; exact (Finset.notMem_empty t ht).elim
    · rw [edgeSetCost_empty]
      exact mul_nonneg (mul_nonneg hα (by linarith)) I.optCost_nonneg
  have hXne : I.terminals.Nonempty := Finset.nonempty_iff_ne_empty.mpr hXempty
  have hterm_ne_top : ∀ t ∈ I.terminals, distFromSet I.graph I.cost I.roots t ≠ ⊤ := fun t ht =>
    distFromSet_ne_top_iff.mpr ((MRDSTInstance.isFeasible_iff I Finset.univ).mp
      ((MRDSTInstance.feasible_iff I).mp hI) t ht)
  let dReal (v : ℕ) : ℝ := (distFromSet I.graph I.cost I.roots v).untopD 0
  have hdReal_coe : ∀ v, distFromSet I.graph I.cost I.roots v ≠ ⊤ →
      (dReal v : WithTop ℝ) = distFromSet I.graph I.cost I.roots v := by
    intro v hv; dsimp only [dReal]
    cases h : distFromSet I.graph I.cost I.roots v with
    | top => exact (hv h).elim
    | coe x => rfl
  have hdReal_nonneg : ∀ v, 0 ≤ dReal v := by
    intro v; dsimp only [dReal]
    cases h : distFromSet I.graph I.cost I.roots v with
    | top => exact le_rfl
    | coe x =>
      obtain ⟨r, -, hr⟩ := exists_mem_distFromSet_eq (G := I.graph) (c := I.cost) I.roots_nonempty v
      have hge := dist_nonneg I.cost_nonneg r v
      rw [← hr, h] at hge
      exact WithTop.coe_le_coe.mp hge
  let Δ : ℝ := (I.terminals.image dReal).max' (hXne.image dReal)
  have hdReal_le_Δ : ∀ t ∈ I.terminals, dReal t ≤ Δ := fun t ht =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem dReal ht)
  have hΔ_nonneg : 0 ≤ Δ := by
    obtain ⟨t₀, ht₀⟩ := hXne; exact (hdReal_nonneg t₀).trans (hdReal_le_Δ t₀ ht₀)
  have hΔ_le_opt : Δ ≤ I.optCost := by
    obtain ⟨tStar, htStar, hΔ_eq⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hXne.image dReal))
    obtain ⟨Fopt, hFopt, hFopt_cost⟩ := I.exists_opt_solution hI
    obtain ⟨r, hr, hreach⟩ := (MRDSTInstance.isFeasible_iff I Fopt).mp hFopt tStar htStar
    obtain ⟨p, hp⟩ := reachable_iff_exists_isDipath.mp hreach
    have h1 : distFromSet I.graph I.cost I.roots tStar ≤ (walkCost I.cost p : WithTop ℝ) :=
      (distFromSet_le hr).trans
        (dist_le_walkCost I.cost_nonneg (hp.isDiwalk.mono (Finset.subset_univ _)))
    rw [← hdReal_coe tStar (hterm_ne_top tStar htStar), hΔ_eq] at h1
    have h2 : walkCost I.cost p ≤ I.optCost := by
      rw [hp.walkCost_eq_edgeSetCost, ← hFopt_cost]
      exact edgeSetCost_mono I.cost_nonneg fun e he =>
        hp.isDiwalk.mem_edges (List.mem_toFinset.mp he)
    exact (WithTop.coe_le_coe.mp h1).trans h2
  have hex_term_path : ∀ t ∈ I.terminals, ∃ r ∈ I.roots, ∃ p : List (Fin I.graph.edges.length),
      IsDipath I.graph Finset.univ r t p ∧ walkCost I.cost p = dReal t := by
    intro t ht
    obtain ⟨r, hr, hdeq⟩ :=
      exists_mem_distFromSet_eq (G := I.graph) (c := I.cost) I.roots_nonempty t
    have hreach : Reachable I.graph Finset.univ r t := by
      rw [← dist_ne_top_iff_reachable, ← hdeq]; exact hterm_ne_top t ht
    obtain ⟨p, hp, hpcost, -⟩ := exists_min_dipath_of_reachable I.cost_nonneg hreach
    refine ⟨r, hr, p, hp, WithTop.coe_injective ?_⟩
    rw [hpcost, ← hdeq, hdReal_coe t (hterm_ne_top t ht)]
  let Funion : Finset (Fin I.graph.edges.length) :=
    I.terminals.attach.biUnion fun t =>
      (Classical.choose (Classical.choose_spec (hex_term_path t.1 t.2)).2).toFinset
  have hFunion_feas : I.IsFeasible Funion := by
    rw [MRDSTInstance.isFeasible_iff]
    intro t ht
    let spec := Classical.choose_spec (hex_term_path t ht)
    let p := Classical.choose spec.2
    have hp := (Classical.choose_spec spec.2).1
    refine ⟨Classical.choose (hex_term_path t ht), spec.1, Reachable.of_isDiwalk (p := p) ?_⟩
    have hgen : ∀ {u w : ℕ} {l : List (Fin I.graph.edges.length)},
        IsDiwalk I.graph Finset.univ u w l → (∀ e ∈ l, e ∈ Funion) →
        IsDiwalk I.graph Funion u w l := by
      intro u w l hl hle
      induction l generalizing u with
      | nil => rw [isDiwalk_nil] at hl ⊢; exact hl
      | cons e es ih =>
        rw [isDiwalk_cons] at hl ⊢
        exact ⟨hle e List.mem_cons_self, hl.2.1,
          ih hl.2.2 fun x hx => hle x (List.mem_cons_of_mem e hx)⟩
    exact hgen hp.isDiwalk fun e he =>
      Finset.mem_biUnion.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, List.mem_toFinset.mpr he⟩
  have hFunion_cost : edgeSetCost I.cost Funion ≤ (I.terminals.card : ℝ) * Δ := by
    have hgen : ∀ S : Finset {t // t ∈ I.terminals},
        edgeSetCost I.cost (S.biUnion fun t =>
          (Classical.choose (Classical.choose_spec (hex_term_path t.1 t.2)).2).toFinset) ≤
        ∑ t ∈ S, dReal t.1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert x S' hx ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert hx]
        have h1 := edgeSetCost_union_le I.cost_nonneg
          (Classical.choose (Classical.choose_spec (hex_term_path x.1 x.2)).2).toFinset
          (S'.biUnion fun t =>
            (Classical.choose (Classical.choose_spec (hex_term_path t.1 t.2)).2).toFinset)
        have hspec := Classical.choose_spec (Classical.choose_spec (hex_term_path x.1 x.2)).2
        rw [← hspec.1.walkCost_eq_edgeSetCost, hspec.2] at h1
        linarith
    calc edgeSetCost I.cost Funion
        ≤ ∑ t ∈ I.terminals.attach, dReal t.1 := hgen I.terminals.attach
      _ ≤ ∑ _t ∈ I.terminals.attach, Δ := Finset.sum_le_sum fun t _ => hdReal_le_Δ t.1 t.2
      _ = (I.terminals.card : ℝ) * Δ := by simp
  by_cases hΔ0 : Δ = 0
  · refine ⟨Funion, hFunion_feas, ?_⟩
    rw [hΔ0, mul_zero] at hFunion_cost
    exact hFunion_cost.trans (mul_nonneg (mul_nonneg hα (by linarith)) I.optCost_nonneg)
  have hΔ_pos : 0 < Δ := lt_of_le_of_ne hΔ_nonneg (Ne.symm hΔ0)
  have hterms_le : ∀ t ∈ I.terminals,
      distFromSet I.graph I.cost I.roots t ≤ ((I.terminals.card : ℝ) * Δ : WithTop ℝ) := by
    intro t ht
    rw [← hdReal_coe t (hterm_ne_top t ht)]
    have hk1 : (1 : ℝ) ≤ (I.terminals.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hXne
    exact WithTop.coe_le_coe.mpr ((hdReal_le_Δ t ht).trans (by nlinarith))
  obtain ⟨I', origE, hPG', hI'feas, hR_eq, hX_eq, hpoly, horigE_inj, horigE_eq, hn'_pos,
      hcNat_ge, hI'_opt_le⟩ :=
    exists_pruned_scaled_instance hP hε hΔ_pos ((I.optCost_le hFunion_feas).trans hFunion_cost)
      hI hterms_le
  obtain ⟨F', hF'feas, hF'cost⟩ := hsolve I' hPG' hI'feas hR_eq hX_eq hpoly
  refine ⟨F'.image origE, ?_, ?_⟩
  · rw [MRDSTInstance.isFeasible_iff]
    intro t ht
    obtain ⟨r, hr, hreach⟩ :=
      (MRDSTInstance.isFeasible_iff I' F').mp hF'feas t (hX_eq.symm ▸ ht)
    obtain ⟨p', hp'⟩ := reachable_iff_exists_isDipath.mp hreach
    refine ⟨r, hR_eq ▸ hr, ?_⟩
    have hgen : ∀ {u w : ℕ} {l : List (Fin I'.graph.edges.length)},
        IsDiwalk I'.graph F' u w l → Reachable I.graph (F'.image origE) u w := by
      intro u w l hl
      induction l generalizing u with
      | nil => rw [isDiwalk_nil] at hl; subst hl; exact Reachable.refl _ _ _
      | cons j js ih =>
        rw [isDiwalk_cons] at hl
        have hstep : Reachable I.graph (F'.image origE) u (I'.graph.edges[j]).2 :=
          Reachable.of_isDiwalk (p := [origE j]) (by
            rw [isDiwalk_cons, isDiwalk_nil]
            exact ⟨Finset.mem_image_of_mem _ hl.1, (horigE_eq j).symm ▸ hl.2.1,
              (horigE_eq j).symm ▸ rfl⟩)
        exact hstep.trans (ih hl.2.2)
    exact hgen hp'.isDiwalk
  · let n' : ℕ := (vertexFinset I'.graph).card
    have hn'R_pos : (0 : ℝ) < (n' : ℝ) := Nat.cast_pos.mpr hn'_pos
    have hεΔ_pos : 0 < ε * Δ := mul_pos hε hΔ_pos
    have hcoeff_nn : 0 ≤ ε * Δ / (n' : ℝ) := div_nonneg hεΔ_pos.le hn'R_pos.le
    have hscale_back : edgeSetCost I.cost (F'.image origE) ≤
        (ε * Δ / (n' : ℝ)) * edgeSetCost I'.cost F' := by
      rw [edgeSetCost_eq_sum, Finset.sum_image (fun _ _ _ _ h => horigE_inj h),
        edgeSetCost_eq_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hmul := mul_le_mul_of_nonneg_left (hcNat_ge j) hcoeff_nn
      have hsimp : ε * Δ / (n' : ℝ) * (I.cost (origE j) * (n' : ℝ) / (ε * Δ)) =
          I.cost (origE j) := by field_simp [hn'R_pos.ne', hεΔ_pos.ne']
      exact hsimp ▸ hmul
    calc edgeSetCost I.cost (F'.image origE)
        ≤ (ε * Δ / (n' : ℝ)) * edgeSetCost I'.cost F' := hscale_back
      _ ≤ (ε * Δ / (n' : ℝ)) * (α * I'.optCost) := mul_le_mul_of_nonneg_left hF'cost hcoeff_nn
      _ ≤ (ε * Δ / (n' : ℝ)) * (α * (I.optCost * (n' : ℝ) / (ε * Δ) + (n' : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI'_opt_le hα) hcoeff_nn
      _ = α * I.optCost + α * ε * Δ := by field_simp [hn'R_pos.ne', hεΔ_pos.ne']
      _ ≤ α * I.optCost + α * ε * I.optCost := by
          have : α * ε * Δ ≤ α * ε * I.optCost :=
            mul_le_mul_of_nonneg_left hΔ_le_opt (mul_nonneg hα hε.le)
          linarith
      _ = α * (1 + ε) * I.optCost := by ring

end Papers.arxiv_2302_04747
