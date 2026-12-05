module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad T. Anaqreh, Boglárka G. -Tóth, Tamás
   Vinkó, "Exact Methods for the Longest Induced Cycle Problem", arXiv:2311.15899,
   https://arxiv.org/abs/2311.15899. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2311_15899.Defs
public import Papers.arxiv_2311_15899.SubtourModel

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2311_15899.CycleStructure

/-!
# Cycle-Elimination (`cec`) and Chordless-Cycle (`CCP` / `BC1`–`BC3`) Models (`arXiv:2311.15899`)

This module formalizes Section 2.4 (`cec` model, equations (17)–(22), `main.tex:197–215`) and
Section 2.5 (Pereira et al.'s `CCP` formulation and `BC1`, `BC2`, `BC3` valid inequalities,
equations (23)–(34), `main.tex:217–283`) of Ahmad T. Anaqreh, Boglárka G. -Tóth, and Tamás Vinkó,
*"Exact Methods for the Longest Induced Cycle Problem"* (`arXiv:2311.15899`).

## Main definitions

- `Papers.arxiv_2311_15899.vertIndicator`, `edgeIndicator`: vertex and undirected-edge
  indicators of `G[S]`.
- `Papers.arxiv_2311_15899.CECRelaxedFeasible`, `CECCut`: relaxed `cec` model (`$cec$:c1`–`c3`)
  and cycle-elimination cut (`$cec$:c4`).
- `Papers.arxiv_2311_15899.CCPFeasible`: full chordless-cycle formulation `CCP` (`BC:c1`–`c9`).

## Main results

- `Papers.arxiv_2311_15899.cecRelaxedFeasible_iff`: relaxed `cec` feasible solutions correspond
  exactly to `2`-regular induced subgraphs `G[S]` (vertex-disjoint unions of induced cycles).
- `Papers.arxiv_2311_15899.cec_c4_all_cycles_only_zero`: quantifying `$cec$:c4` statically over
  all cycles eliminates every cycle, leaving only `y ≡ 0, x ≡ 0` (`main.tex:210, 215`).
- `Papers.arxiv_2311_15899.cec_c4_valid_for_other_induced_cycle` and
  `Papers.arxiv_2311_15899.cec_c4_cuts_subset`: validity and separation of `$cec$:c4`.
- `Papers.arxiv_2311_15899.ccp_c1_redundant`: `BC:c1` is implied by `BC:c3` via handshaking.
- `Papers.arxiv_2311_15899.ccpFeasible_iff` and `Papers.arxiv_2311_15899.ccp_exact_opt`:
  exactness of `CCP` for holes (induced cycles of length `≥ 4`).
- `Papers.arxiv_2311_15899.bc1_valid`, `bc1_strictly_stronger_lp`,
  `bc2_clique_vertex_valid` (`BC:c14`), `bc2_clique_vertex_fails_on_triangle`,
  `bc2_clique_edge_valid` (`BC:c17`), `bc2_clique_at_most_one_edge`.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2311_15899

section Definitions

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Vertex indicator `y_i ∈ {0, 1}` of a subset `S : Finset V`. -/
def vertIndicator (S : Finset V) (i : V) : ℝ :=
  if i ∈ S then 1 else 0

/-- Undirected edge indicator `x_e ∈ {0, 1}` of the induced subgraph `G[S]` on `G.edgeFinset`. -/
def edgeIndicator (S : Finset V) (e : Sym2 V) : ℝ :=
  if e ∈ G.edgeFinset ∧ ∀ v ∈ e, v ∈ S then 1 else 0

/-- Relaxed `cec` feasibility (`main.tex:207–212`, excluding `$cec$:c4`):
constraints `$cec$:c1`, `$cec$:c2`, `$cec$:c3`, and binary bounds. -/
structure CECRelaxedFeasible (x : Sym2 V → ℝ) (y : V → ℝ) : Prop where
  /-- Constraint (`$cec$:c1`, `main.tex:207`): `∑ e ∈ δ(i), x e = 2 y_i`. -/
  c1 : ∀ i : V, ∑ e ∈ G.incidenceFinset i, x e = 2 * y i
  /-- Constraint (`$cec$:c2`, `main.tex:208`): `x e ≤ y i` for every incident edge `e ∈ δ(i)`. -/
  c2 : ∀ i : V, ∀ e ∈ G.incidenceFinset i, x e ≤ y i
  /-- Constraint (`$cec$:c3`, `main.tex:209`): `x e ≥ y i + y j - 1` for every edge `e = (i, j)`. -/
  c3 : ∀ i j : V, G.Adj i j → x s(i, j) ≥ y i + y j - 1
  /-- Integrality `y i ∈ {0, 1}` (`main.tex:211`). -/
  y_bin : ∀ i : V, y i = 0 ∨ y i = 1
  /-- Integrality `x e ∈ {0, 1}` for `e ∈ E` (`main.tex:212`). -/
  x_bin : ∀ e ∈ G.edgeFinset, x e = 0 ∨ x e = 1

/-- Cycle-elimination cut (`$cec$:c4`, `main.tex:210`) for a cycle vertex set `C`:
`∑ i ∈ C, y i ≤ |C| - 1`. -/
def CECCut (y : V → ℝ) (C : Finset V) : Prop :=
  ∑ i ∈ C, y i ≤ (C.card : ℝ) - 1

/-- Full feasibility of Pereira et al.'s `CCP` chordless-cycle formulation (`main.tex:236–249`). -/
structure CCPFeasible (x : Sym2 V → ℝ) (y : V → ℝ) : Prop where
  /-- Constraint (`BC:c1`, `main.tex:236`): `∑ e ∈ E, x e = ∑ i ∈ V, y i`. -/
  c1 : ∑ e ∈ G.edgeFinset, x e = ∑ i : V, y i
  /-- Constraint (`BC:c2`, `main.tex:238`): `∑ i ∈ V, y i ≥ 4`. -/
  c2 : (4 : ℝ) ≤ ∑ i : V, y i
  /-- Constraint (`BC:c3`, `main.tex:240`): `∑ e ∈ δ(i), x e = 2 y_i`. -/
  c3 : ∀ i : V, ∑ e ∈ G.incidenceFinset i, x e = 2 * y i
  /-- Constraint (`BC:c4`, `main.tex:243`): subtour elimination
  `∑ g ∈ δ(C), x g ≥ 2 (y_i + y_j - 1)`. -/
  c4 : ∀ C : Finset V, ∀ i ∈ C, ∀ j, j ∉ C →
    ∑ g ∈ cutEdges G C, x g ≥ 2 * (y i + y j - 1)
  /-- Constraint (`BC:c5`, `main.tex:244`): `x e ≤ y i`. -/
  c5 : ∀ i : V, ∀ e ∈ G.incidenceFinset i, x e ≤ y i
  /-- Constraint (`BC:c7`, `main.tex:247`): `x e ≥ y i + y j - 1`. -/
  c7 : ∀ i j : V, G.Adj i j → x s(i, j) ≥ y i + y j - 1
  /-- Integrality `x e ∈ {0, 1}` (`main.tex:248`). -/
  x_bin : ∀ e ∈ G.edgeFinset, x e = 0 ∨ x e = 1
  /-- Integrality `y i ∈ {0, 1}` (`main.tex:249`). -/
  y_bin : ∀ i : V, y i = 0 ∨ y i = 1

end Definitions

section CECTheorems

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- On `G.Dart`, `edgeIndicator G S d.edge` coincides with `dartIndicator G S d`. -/
theorem edgeIndicator_dart_eq (S : Finset V) (d : G.Dart) :
    edgeIndicator G S d.edge = dartIndicator G S d := by
  have hmem : d.edge ∈ G.edgeFinset := mem_edgeFinset.mpr d.edge_mem
  by_cases h : d.fst ∈ S ∧ d.snd ∈ S
  · rw [dartIndicator_of_mem h.1 h.2]
    have hall : ∀ v ∈ d.edge, v ∈ S := by
      intro v hv
      change v ∈ s(d.fst, d.snd) at hv
      rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact h.1
      · exact h.2
    dsimp [edgeIndicator]
    split_ifs with hc
    · rfl
    · exact (hc ⟨hmem, hall⟩).elim
  · rw [dartIndicator_of_not_mem h]
    dsimp [edgeIndicator]
    split_ifs with hc
    · exact (h ⟨hc.2 d.fst (Sym2.mem_mk_left _ _), hc.2 d.snd (Sym2.mem_mk_right _ _)⟩).elim
    · rfl

/-- Incident edge sum of `edgeIndicator G S` at vertex `i` equals `(G.induce S).degree i` when
`i ∈ S`, and `0` otherwise. -/
theorem sum_incidenceFinset_edgeIndicator {S : Finset V} (i : V) :
    ∑ e ∈ G.incidenceFinset i, edgeIndicator G S e =
      if hi : i ∈ S then ((G.induce (S : Set V)).degree ⟨i, Finset.mem_coe.mpr hi⟩ : ℝ) else 0 := by
  rw [← sum_outDarts_edge_eq_sum_incidenceFinset G (edgeIndicator G S) i]
  rw [Finset.sum_congr rfl fun d _ ↦ edgeIndicator_dart_eq (G := G) S d]
  exact sum_outDarts_dartIndicator i

/-- Sum of `vertIndicator S` over all vertices equals `S.card`. -/
theorem sum_vertIndicator (S : Finset V) : ∑ i : V, vertIndicator S i = (S.card : ℝ) := by
  simp [vertIndicator]

/-- Exact characterization of relaxed `cec` (`main.tex:207–212`):
`(x, y)` satisfies `CECRelaxedFeasible G x y` iff `S = {i | y i = 1}` induces a `2`-regular
subgraph (`IsInducedCycleUnion G S`), `y = vertIndicator S`, and `x` agrees with
`edgeIndicator G S` on `G.edgeFinset`. -/
theorem cecRelaxedFeasible_iff {x : Sym2 V → ℝ} {y : V → ℝ} :
    CECRelaxedFeasible G x y ↔
      ∃ S : Finset V, IsInducedCycleUnion G S ∧
        y = vertIndicator S ∧ ∀ e ∈ G.edgeFinset, x e = edgeIndicator G S e := by
  classical
  constructor
  · intro h
    let S : Finset V := Finset.univ.filter fun i : V ↦ y i = 1
    have hy_eq : y = vertIndicator S := by
      funext i
      dsimp [vertIndicator, S]
      split_ifs with hi
      · exact (Finset.mem_filter.mp hi).2
      · exact (h.y_bin i).resolve_right fun h1 ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    have hx_eq : ∀ e ∈ G.edgeFinset, x e = edgeIndicator G S e := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := mem_edgeFinset.mp he
        have hiff : (s(u, v) ∈ G.edgeFinset ∧ ∀ w ∈ s(u, v), w ∈ S) ↔ (u ∈ S ∧ v ∈ S) := by
          simp [he, Sym2.mem_iff]
        dsimp [edgeIndicator]
        rw [if_congr hiff rfl rfl]
        split_ifs with hmem
        · obtain ⟨hu, hv⟩ := hmem
          have hyu : y u = 1 := (Finset.mem_filter.mp hu).2
          have hyv : y v = 1 := (Finset.mem_filter.mp hv).2
          have hc3 := h.c3 u v hadj
          exact (h.x_bin s(u, v) he).resolve_left fun h0 ↦ by linarith
        · refine (h.x_bin s(u, v) he).resolve_right fun h1 ↦ hmem ?_
          have hu_inc : s(u, v) ∈ G.incidenceFinset u :=
            mem_incidenceFinset.mpr ⟨hadj, Sym2.mem_mk_left u v⟩
          have hv_inc : s(u, v) ∈ G.incidenceFinset v :=
            mem_incidenceFinset.mpr ⟨hadj, Sym2.mem_mk_right u v⟩
          have hle_u := h.c2 u s(u, v) hu_inc
          have hle_v := h.c2 v s(u, v) hv_inc
          have hyu : y u = 1 := (h.y_bin u).resolve_left fun h0 ↦ by linarith
          have hyv : y v = 1 := (h.y_bin v).resolve_left fun h0 ↦ by linarith
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyu⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyv⟩⟩
    have hreg : IsInducedCycleUnion G S := by
      rw [isInducedCycleUnion_iff]
      intro v
      have hvS : v.1 ∈ S := Finset.mem_coe.mp v.2
      have hsum : ∑ e ∈ G.incidenceFinset v.1, x e =
          ∑ e ∈ G.incidenceFinset v.1, edgeIndicator G S e :=
        Finset.sum_congr rfl fun e he ↦
          hx_eq e (mem_edgeFinset.mpr (mem_incidenceFinset.mp he).1)
      rw [h.c1 v.1, hy_eq, sum_incidenceFinset_edgeIndicator] at hsum
      simp only [vertIndicator, hvS, ↓reduceIte, ↓reduceDIte, mul_one] at hsum
      exact_mod_cast hsum.symm
    exact ⟨S, hreg, hy_eq, hx_eq⟩
  · rintro ⟨S, hS, rfl, hx_eq⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [Finset.sum_congr rfl fun e he ↦
        hx_eq e (mem_edgeFinset.mpr (mem_incidenceFinset.mp he).1)]
      rw [sum_incidenceFinset_edgeIndicator]
      dsimp [vertIndicator]
      split_ifs with hi
      · have h2 := hS.degree_eq_two ⟨i, Finset.mem_coe.mpr hi⟩
        rw [h2]; norm_num
      · ring
    · intro i e he
      have heG : e ∈ G.edgeFinset := mem_edgeFinset.mpr (mem_incidenceFinset.mp he).1
      have hie : i ∈ e := (mem_incidenceFinset.mp he).2
      rw [hx_eq e heG]
      dsimp [edgeIndicator, vertIndicator]
      split_ifs with h1 h2
      · linarith
      · exact (h2 (h1.2 i hie)).elim
      · linarith
      · linarith
    · intro i j hadj
      have heG : s(i, j) ∈ G.edgeFinset := mem_edgeFinset.mpr hadj
      rw [hx_eq s(i, j) heG]
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
        simp [edgeIndicator, vertIndicator, heG, Sym2.mem_iff, hi, hj]
    · intro i; dsimp [vertIndicator]; split_ifs <;> simp
    · intro e he; rw [hx_eq e he]; dsimp [edgeIndicator]; split_ifs <;> simp

/-- Exact correspondence between relaxed `cec` and repaired relaxed `ILP_cut`, preserving the
objective value `∑ i, y i = (1/2) * ∑ d, x_dart d`. -/
theorem cecRelaxed_corresponds_ilpCutRelaxed {S : Finset V} (hS : IsInducedCycleUnion G S) :
    CECRelaxedFeasible G (edgeIndicator G S) (vertIndicator S) ∧
      ILPCutRelaxedFeasible G (dartIndicator G S) ∧
      ∑ i : V, vertIndicator S i = ilpCutObj G (dartIndicator G S) :=
  ⟨cecRelaxedFeasible_iff.mpr ⟨S, hS, rfl, fun _ _ ↦ rfl⟩,
    ilpCutRelaxedFeasible_iff.mpr ⟨S, hS, rfl⟩,
    by rw [sum_vertIndicator, ilpCutObj_dartIndicator hS]⟩

omit [DecidableEq V] in
/-- Discrepancy witness for static all-cycles quantification in `$cec$:c4` (`main.tex:210, 215`):
if a relaxed `cec` solution satisfies `CECCut y C` for *every* induced cycle `C` of `G`, then
`y ≡ 0` and `x ≡ 0` on `G.edgeFinset`. -/
theorem cec_c4_all_cycles_only_zero {x : Sym2 V → ℝ} {y : V → ℝ} (h : CECRelaxedFeasible G x y)
    (hall : ∀ C : Finset V, IsInducedCycleVerts G C → CECCut y C) :
    (∀ i : V, y i = 0) ∧ (∀ e ∈ G.edgeFinset, x e = 0) := by
  classical
  obtain ⟨S, hS, rfl, hx_eq⟩ := cecRelaxedFeasible_iff.mp h
  by_cases hne : S.Nonempty
  · exfalso
    obtain ⟨C, hCS, hC_cyc, _⟩ := exists_inducedCycleComponent_of_isInducedCycleUnion hS hne
    have hcut := hall C hC_cyc
    unfold CECCut at hcut
    have h1 : ∀ i ∈ C, vertIndicator S i = 1 := fun i hi ↦ by simp [vertIndicator, hCS hi]
    have hsum : ∑ i ∈ C, vertIndicator S i = (C.card : ℝ) := by
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    refine ⟨fun i ↦ by simp [vertIndicator], fun e he ↦ ?_⟩
    rw [hx_eq e he]
    have hex : ∃ v, v ∈ e := Sym2.ind (fun u _ ↦ ⟨u, Sym2.mem_mk_left u _⟩) e
    simp [edgeIndicator, hex]

omit [Fintype V] [DecidableRel G.Adj] in
/-- Validity of `$cec$:c4` for any other induced cycle: if `c` is any simple cycle in `G` and `S`
is an induced cycle distinct from `c.support.toFinset`, then `vertIndicator S` satisfies
`CECCut (vertIndicator S) c.support.toFinset`. -/
theorem cec_c4_valid_for_other_induced_cycle {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    {S : Finset V} (hS : IsInducedCycleVerts G S) (hne : c.support.toFinset ≠ S) :
    CECCut (vertIndicator S) c.support.toFinset := by
  classical
  have hnot_sub : ¬ c.support.toFinset ⊆ S :=
    fun hsub ↦ hne (eq_of_cycle_subset_isInducedCycleVerts hc hS hsub)
  obtain ⟨w, hwC, hwS⟩ := Finset.not_subset.mp hnot_sub
  unfold CECCut
  rw [sum_bin_eq_card_filter _ _ fun i _ ↦ by dsimp [vertIndicator]; split_ifs <;> simp]
  have hssub : (c.support.toFinset.filter fun i ↦ vertIndicator S i = 1) ⊂ c.support.toFinset := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, fun hEq ↦ ?_⟩
    have : w ∈ c.support.toFinset.filter fun i ↦ vertIndicator S i = 1 := hEq.symm ▸ hwC
    have h1 := (Finset.mem_filter.mp this).2
    simp [vertIndicator, hwS] at h1
  have hlt : (c.support.toFinset.filter fun i ↦ vertIndicator S i = 1).card <
      c.support.toFinset.card := Finset.card_lt_card hssub
  have hle : (c.support.toFinset.filter fun i ↦ vertIndicator S i = 1).card + 1 ≤
      c.support.toFinset.card := hlt
  have hleR : ((c.support.toFinset.filter fun i ↦ vertIndicator S i = 1).card : ℝ) + 1 ≤
      (c.support.toFinset.card : ℝ) := by exact_mod_cast hle
  linarith

omit [Fintype V] in
/-- Separation of `$cec$:c4`: any solution `S` containing `C` violates `CECCut (vertIndicator S) C`.
-/
theorem cec_c4_cuts_subset {S C : Finset V} (hCS : C ⊆ S) :
    ¬ CECCut (vertIndicator S) C := by
  intro hcut
  unfold CECCut at hcut
  have h1 : ∀ i ∈ C, vertIndicator S i = 1 := fun i hi ↦ by simp [vertIndicator, hCS hi]
  have hsum : ∑ i ∈ C, vertIndicator S i = (C.card : ℝ) := by
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith

end CECTheorems

section CCPAndValidInequalities

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- Constraint `BC:c1` (`∑ e ∈ E, x e = ∑ i ∈ V, y i`, `main.tex:236`) is automatically implied
by `BC:c3` (`∑ e ∈ δ(i), x e = 2 y_i`, `main.tex:240`) via the weighted handshaking lemma. -/
theorem ccp_c1_redundant {x : Sym2 V → ℝ} {y : V → ℝ}
    (hc3 : ∀ i : V, ∑ e ∈ G.incidenceFinset i, x e = 2 * y i) :
    ∑ e ∈ G.edgeFinset, x e = ∑ i : V, y i := by
  have hhand := sum_incidenceFinset_eq_two_mul_sum_edgeFinset G x
  have hsum : ∑ i : V, ∑ e ∈ G.incidenceFinset i, x e = 2 * ∑ i : V, y i := by
    rw [Finset.sum_congr rfl fun i _ ↦ hc3 i, ← Finset.mul_sum]
  linarith

/-- Exact characterization of Pereira et al.'s `CCP` formulation (`main.tex:236–255`):
`(x, y)` is `CCPFeasible G x y` iff `S = {i | y i = 1}` is a hole (`IsHoleVerts G S`, i.e., an
induced cycle of length `≥ 4`), `y = vertIndicator S`, and `x = edgeIndicator G S` on `E`. -/
theorem ccpFeasible_iff {x : Sym2 V → ℝ} {y : V → ℝ} :
    CCPFeasible G x y ↔
      ∃ S : Finset V, IsHoleVerts G S ∧
        y = vertIndicator S ∧ ∀ e ∈ G.edgeFinset, x e = edgeIndicator G S e := by
  classical
  constructor
  · intro h
    have hcec : CECRelaxedFeasible G x y := ⟨h.c3, h.c5, h.c7, h.y_bin, h.x_bin⟩
    obtain ⟨S, hS_reg, rfl, hx_eq⟩ := cecRelaxedFeasible_iff.mp hcec
    have hcard4 : 4 ≤ S.card := by
      have hc2 := h.c2
      rw [sum_vertIndicator] at hc2
      exact_mod_cast hc2
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨C, hCS, hC_cyc, hno_cross⟩ :=
      exists_inducedCycleComponent_of_isInducedCycleUnion hS_reg hne
    -- Show `S = C` using `BC:c4`: if `j ∈ S \ C`, then `∑_{δ(C)} x ≥ 2`, contradicting `hno_cross`.
    have hSC : S = C := by
      refine Finset.Subset.antisymm (fun j hjS ↦ ?_) hCS
      by_contra hjC
      obtain ⟨i, hiC⟩ := hC_cyc.nonempty
      have hc4 := h.c4 C i hiC j hjC
      have hyi : vertIndicator S i = 1 := by simp [vertIndicator, hCS hiC]
      have hyj : vertIndicator S j = 1 := by simp [vertIndicator, hjS]
      have hcut0 : ∑ g ∈ cutEdges G C, x g = 0 := by
        refine Finset.sum_eq_zero fun e he ↦ ?_
        have heG : e ∈ G.edgeFinset := mem_edgeFinset_of_mem_cutEdges G he
        rw [hx_eq e heG]
        have hex : ∃ v ∈ e, v ∉ S := by
          by_contra hall
          push Not at hall
          induction e using Sym2.ind with
          | _ u v =>
            rw [mem_cutEdges_sym2Mk] at he
            rcases he with ⟨hadj, ⟨huC, hvC⟩ | ⟨hvC, huC⟩⟩
            · exact hno_cross u huC v
                (Finset.mem_sdiff.mpr ⟨hall v (Sym2.mem_mk_right u v), hvC⟩) hadj
            · exact hno_cross v hvC u
                (Finset.mem_sdiff.mpr ⟨hall u (Sym2.mem_mk_left u v), huC⟩) hadj.symm
        simp [edgeIndicator, hex]
      rw [hyi, hyj, hcut0] at hc4
      linarith
    rw [← hSC] at hC_cyc
    exact ⟨S, isHoleVerts_iff.mpr ⟨hC_cyc, hcard4⟩, rfl, hx_eq⟩
  · rintro ⟨S, hHole, rfl, hx_eq⟩
    obtain ⟨hS_cyc, hcard4⟩ := isHoleVerts_iff.mp hHole
    have hcec : CECRelaxedFeasible G x (vertIndicator S) :=
      cecRelaxedFeasible_iff.mpr ⟨S, hS_cyc.isInducedCycleUnion, rfl, hx_eq⟩
    refine ⟨ccp_c1_redundant hcec.c1, ?_, hcec.c1, ?_, hcec.c2, hcec.c3, hcec.x_bin, hcec.y_bin⟩
    · rw [sum_vertIndicator]
      exact_mod_cast hcard4
    · intro C i hiC j hjC
      by_cases hiS : i ∈ S
      · by_cases hjS : j ∈ S
        · have hyi : vertIndicator S i = 1 := by simp [vertIndicator, hiS]
          have hyj : vertIndicator S j = 1 := by simp [vertIndicator, hjS]
          rw [hyi, hyj]
          have hcard_cut : 2 ≤ ((cutEdges G C).filter fun e ↦ ∀ v ∈ e, v ∈ S).card :=
            two_le_card_cutEdges_of_isInducedCycleVerts hS_cyc hiS hiC hjS hjC
          have hsum_cut : ∑ g ∈ cutEdges G C, x g =
              (((cutEdges G C).filter fun e ↦ ∀ v ∈ e, v ∈ S).card : ℝ) := by
            have hcongr : ∑ g ∈ cutEdges G C, x g =
                ∑ g ∈ cutEdges G C, edgeIndicator G S g :=
              Finset.sum_congr rfl fun g hg ↦ hx_eq g (mem_edgeFinset_of_mem_cutEdges G hg)
            rw [hcongr,
              sum_bin_eq_card_filter _ _ fun g _ ↦ by dsimp [edgeIndicator]; split_ifs <;> simp]
            have hfilt : (cutEdges G C).filter (fun g ↦ edgeIndicator G S g = 1) =
                (cutEdges G C).filter (fun g ↦ ∀ v ∈ g, v ∈ S) := by
              refine Finset.ext fun g ↦ ?_
              rw [Finset.mem_filter, Finset.mem_filter]
              constructor
              · rintro ⟨hg, h1⟩
                refine ⟨hg, ?_⟩
                dsimp [edgeIndicator] at h1
                split_ifs at h1 with hcond
                · exact hcond.2
                · norm_num at h1
              · rintro ⟨hg, hall⟩
                have hgG : g ∈ G.edgeFinset := mem_edgeFinset_of_mem_cutEdges G hg
                refine ⟨hg, ?_⟩
                dsimp [edgeIndicator]
                split_ifs with hc
                · rfl
                · exact (hc ⟨hgG, hall⟩).elim
            exact_mod_cast congrArg Finset.card hfilt
          rw [hsum_cut]
          have hge2 : (2 : ℝ) ≤ (((cutEdges G C).filter fun e ↦ ∀ v ∈ e, v ∈ S).card : ℝ) := by
            exact_mod_cast hcard_cut
          linarith
        · have hyj : vertIndicator S j = 0 := by simp [vertIndicator, hjS]
          have hyi : vertIndicator S i = 1 := by simp [vertIndicator, hiS]
          have hnn : 0 ≤ ∑ g ∈ cutEdges G C, x g := Finset.sum_nonneg fun g hg ↦ by
            rcases hcec.x_bin g (mem_edgeFinset_of_mem_cutEdges G hg) with h0 | h1
            · rw [h0]
            · rw [h1]; norm_num
          rw [hyi, hyj]; linarith
      · have hyi : vertIndicator S i = 0 := by simp [vertIndicator, hiS]
        have hyj_le : vertIndicator S j ≤ 1 := by dsimp [vertIndicator]; split_ifs <;> norm_num
        have hnn : 0 ≤ ∑ g ∈ cutEdges G C, x g := Finset.sum_nonneg fun g hg ↦ by
          rcases hcec.x_bin g (mem_edgeFinset_of_mem_cutEdges G hg) with h0 | h1
          · rw [h0]
          · rw [h1]; norm_num
        rw [hyi]; linarith

/-- Exactness of `CCP` for the longest hole problem (`main.tex:226–255`). -/
theorem ccp_exact_opt :
    ((∃ x y, CCPFeasible G x y) ↔ 0 < longestHoleLen G) ∧
    (∀ x y, CCPFeasible G x y → ∑ i : V, y i ≤ (longestHoleLen G : ℝ)) ∧
    (0 < longestHoleLen G →
      ∃ x y, CCPFeasible G x y ∧ ∑ i : V, y i = (longestHoleLen G : ℝ)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨x, y, h⟩
    obtain ⟨S, hS, _, _⟩ := ccpFeasible_iff.mp h
    have hle := card_le_longestHoleLen hS
    have h4 := (isHoleVerts_iff.mp hS).2
    omega
  · intro hpos
    obtain ⟨S, hS, _⟩ := exists_isHoleVerts_of_pos hpos
    exact ⟨edgeIndicator G S, vertIndicator S, ccpFeasible_iff.mpr ⟨S, hS, rfl, fun _ _ ↦ rfl⟩⟩
  · intro x y h
    obtain ⟨S, hS, rfl, _⟩ := ccpFeasible_iff.mp h
    rw [sum_vertIndicator]
    exact_mod_cast card_le_longestHoleLen hS
  · intro hpos
    obtain ⟨S, hS, hScard⟩ := exists_isHoleVerts_of_pos hpos
    refine ⟨edgeIndicator G S, vertIndicator S,
      ccpFeasible_iff.mpr ⟨S, hS, rfl, fun _ _ ↦ rfl⟩, ?_⟩
    rw [sum_vertIndicator, hScard]

/-- Validity of `BC1` inequality (`BC:c13`, `main.tex:261`): for every `CCP` feasible solution,
`∑ g ∈ δ(C), x g ≥ 2 x_e` whenever `e = s(i, j) ∈ E` crosses `C`. -/
theorem bc1_valid {x : Sym2 V → ℝ} {y : V → ℝ} (h : CCPFeasible G x y)
    (C : Finset V) {i j : V} (hadj : G.Adj i j) (hiC : i ∈ C) (hjC : j ∉ C) :
    ∑ g ∈ cutEdges G C, x g ≥ 2 * x s(i, j) := by
  have heG : s(i, j) ∈ G.edgeFinset := mem_edgeFinset.mpr hadj
  rcases h.x_bin s(i, j) heG with h0 | h1
  · rw [h0, mul_zero]
    exact Finset.sum_nonneg fun g hg ↦ by
      rcases h.x_bin g (mem_edgeFinset_of_mem_cutEdges G hg) with h0' | h1'
      · rw [h0']
      · rw [h1']; norm_num
  · have hi_inc : s(i, j) ∈ G.incidenceFinset i :=
      mem_incidenceFinset.mpr ⟨hadj, Sym2.mem_mk_left i j⟩
    have hj_inc : s(i, j) ∈ G.incidenceFinset j :=
      mem_incidenceFinset.mpr ⟨hadj, Sym2.mem_mk_right i j⟩
    have hyi : y i = 1 := (h.y_bin i).resolve_left fun h0 ↦ by have := h.c5 i _ hi_inc; linarith
    have hyj : y j = 1 := (h.y_bin j).resolve_left fun h0 ↦ by have := h.c5 j _ hj_inc; linarith
    have hc4 := h.c4 C i hiC j hjC
    rw [hyi, hyj] at hc4
    rw [h1]
    linarith

/-- Strict LP strengthening of `BC1` (`BC:c13`) over `BC:c4` (`main.tex:265`): on `cycleGraph 4`
with fractional assignment `y_i = 1/2`, `x_{01} = 1/2`, and `x_e = 0` on all other edges
(including `x_{23} = 0`), cut `C = {0, 3}` satisfies `BC:c4` (`RHS = 0 ≤ 1/2`) for all `i ∈ C`,
`j ∉ C` but violates `BC:c13` (`LHS = 1/2 < 1 = 2 x_{01}`). -/
theorem bc1_strictly_stronger_lp :
    let G := cycleGraph 4
    let C : Finset (Fin 4) := {0, 3}
    let y : Fin 4 → ℝ := fun _ ↦ 1 / 2
    let x : Sym2 (Fin 4) → ℝ := fun e ↦ if e = s(0, 1) then 1 / 2 else 0
    (∀ i ∈ C, ∀ j, j ∉ C → ∑ g ∈ cutEdges G C, x g ≥ 2 * (y i + y j - 1)) ∧
    ¬ (∑ g ∈ cutEdges G C, x g ≥ 2 * x s(0, 1)) := by
  intro G C y x
  have hmem : s((0 : Fin 4), 1) ∈ cutEdges G C := by
    rw [mem_cutEdges_sym2Mk]
    refine ⟨by decide, Or.inl ⟨by decide, by decide⟩⟩
  have hsum : ∑ g ∈ cutEdges G C, x g = 1 / 2 := by
    rw [Finset.sum_eq_single s((0 : Fin 4), 1)]
    · simp [x]
    · intro g _ hne; simp [x, hne]
    · intro hnot; exact (hnot hmem).elim
  constructor
  · intro i _ j _
    rw [hsum]; dsimp [y]; norm_num
  · rw [hsum]; simp [x]; norm_num

/-- Validity of `BC2`/`BC3` clique-vertex inequality (`BC:c14`, `main.tex:271–272`):
for every clique `Q` with `|Q| ≥ 3`, every `CCP` feasible solution selects at most `2` vertices
from `Q`. -/
theorem bc2_clique_vertex_valid {x : Sym2 V → ℝ} {y : V → ℝ} (h : CCPFeasible G x y)
    {Q : Finset V} (hQ : G.IsClique (Q : Set V)) :
    ∑ i ∈ Q, y i ≤ 2 := by
  classical
  obtain ⟨S, hHole, rfl, _⟩ := ccpFeasible_iff.mp h
  obtain ⟨hS_cyc, hcard4⟩ := isHoleVerts_iff.mp hHole
  rw [sum_bin_eq_card_filter _ _ fun i _ ↦ by dsimp [vertIndicator]; split_ifs <;> simp]
  have hfilt : Q.filter (fun i ↦ vertIndicator S i = 1) = Q ∩ S := by
    ext i; simp [vertIndicator]
  rw [hfilt]
  suffices hle : (Q ∩ S).card ≤ 2 by exact_mod_cast hle
  by_contra hgt
  push Not at hgt
  have hge3 : 3 ≤ (Q ∩ S).card := by omega
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hgt
  have haQ := (Finset.mem_inter.mp ha).1
  have hbQ := (Finset.mem_inter.mp hb).1
  have hcQ := (Finset.mem_inter.mp hc).1
  have haS := (Finset.mem_inter.mp ha).2
  have hbS := (Finset.mem_inter.mp hb).2
  have hcS := (Finset.mem_inter.mp hc).2
  have h_ab : G.Adj a b := hQ haQ hbQ hab
  have h_bc : G.Adj b c := hQ hbQ hcQ hbc
  have h_ca : G.Adj c a := hQ hcQ haQ hac.symm
  -- Triangle `a - b - c - a` is a cycle whose support `{a, b, c}` is contained in `S`.
  let tri : G.Walk a a := Walk.cons h_ab (Walk.cons h_bc (Walk.cons h_ca Walk.nil))
  have htri_cyc : tri.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, by simp [tri]⟩
    rw [Walk.isPath_def]
    simp [tri, hab.symm, hac.symm, hbc]
  have hsub : tri.support.toFinset ⊆ S := by
    intro v hv
    simp only [tri, Walk.support_cons, Walk.support_nil, List.toFinset_cons, List.toFinset_nil,
      Finset.mem_insert, Finset.notMem_empty, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have heq := eq_of_cycle_subset_isInducedCycleVerts htri_cyc hS_cyc hsub
  have hcard_tri : tri.support.toFinset.card ≤ 3 := by
    simp only [tri, Walk.support_cons, Walk.support_nil, List.toFinset_cons, List.toFinset_nil]
    calc ({a, b, c, a} : Finset V).card
        = ({a, b, c} : Finset V).card := by
          congr 1; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> simp,
            fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
      _ ≤ 3 := Finset.card_le_three
  rw [heq] at hcard_tri
  omega

/-- Sharpness of `BC:c2` (`|S| ≥ 4`) for `BC:c14`: on `cycleGraph 3` (a triangle), the induced
`3`-cycle satisfies `∑ i ∈ Q, y_i = 3 > 2` for the clique `Q = Finset.univ`. -/
theorem bc2_clique_vertex_fails_on_triangle :
    (cycleGraph 3).IsClique ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) ∧
    3 ≤ (Finset.univ : Finset (Fin 3)).card ∧
    IsInducedCycleVerts (cycleGraph 3) Finset.univ ∧
    ¬ (∑ i ∈ (Finset.univ : Finset (Fin 3)),
        vertIndicator (Finset.univ : Finset (Fin 3)) i ≤ 2) := by
  refine ⟨?_, by decide, ?_, ?_⟩
  · intro a _ b _ hab
    fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | decide
  · rw [isInducedCycleVerts_iff]
    refine ⟨by decide, ⟨?_⟩⟩
    have hcard : (Finset.univ : Finset (Fin 3)).card = 3 := Fintype.card_fin 3
    rw [hcard, Finset.coe_univ]
    exact (SimpleGraph.induceUnivIso (cycleGraph 3)).symm
  · rw [sum_vertIndicator]
    norm_num

/-- Validity of `BC2`/`BC3` clique-edge inequality (`BC:c17`, `main.tex:276–277`):
for every clique `Q` and every `CCP` feasible solution (in fact, for every induced subgraph),
`∑ e ∈ E(Q), x_e ≥ ∑ i ∈ Q, y_i - 1`. -/
theorem bc2_clique_edge_valid {x : Sym2 V → ℝ} {y : V → ℝ} (h : CCPFeasible G x y)
    {Q : Finset V} (hQ : G.IsClique (Q : Set V)) :
    ∑ e ∈ cliqueEdges G Q, x e ≥ (∑ i ∈ Q, y i) - 1 := by
  classical
  obtain ⟨S, _, rfl, hx_eq⟩ := ccpFeasible_iff.mp h
  have hsum_y : ∑ i ∈ Q, vertIndicator S i = ((Q ∩ S).card : ℝ) := by
    rw [sum_bin_eq_card_filter _ _ fun i _ ↦ by dsimp [vertIndicator]; split_ifs <;> simp]
    have hfilt : Q.filter (fun i ↦ vertIndicator S i = 1) = Q ∩ S := by
      ext i; simp [vertIndicator]
    exact_mod_cast congrArg Finset.card hfilt
  have hsum_x : ∑ e ∈ cliqueEdges G Q, x e =
      (((cliqueEdges G Q).filter fun e ↦ ∀ v ∈ e, v ∈ S).card : ℝ) := by
    have hcongr : ∑ e ∈ cliqueEdges G Q, x e = ∑ e ∈ cliqueEdges G Q, edgeIndicator G S e :=
      Finset.sum_congr rfl fun e he ↦ hx_eq e (mem_edgeFinset_of_mem_cliqueEdges G he)
    rw [hcongr,
      sum_bin_eq_card_filter _ _ fun e _ ↦ by dsimp [edgeIndicator]; split_ifs <;> simp]
    have hfilt : (cliqueEdges G Q).filter (fun e ↦ edgeIndicator G S e = 1) =
        (cliqueEdges G Q).filter (fun e ↦ ∀ v ∈ e, v ∈ S) := by
      refine Finset.ext fun e ↦ ?_
      rw [Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro ⟨he, h1⟩
        refine ⟨he, ?_⟩
        dsimp [edgeIndicator] at h1
        split_ifs at h1 with hcond
        · exact hcond.2
        · norm_num at h1
      · rintro ⟨he, hall⟩
        have heG : e ∈ G.edgeFinset := mem_edgeFinset_of_mem_cliqueEdges G he
        refine ⟨he, ?_⟩
        dsimp [edgeIndicator]
        split_ifs with hc
        · rfl
        · exact (hc ⟨heG, hall⟩).elim
    exact_mod_cast congrArg Finset.card hfilt
  rw [hsum_y, hsum_x]
  by_cases hne : (Q ∩ S).Nonempty
  · obtain ⟨v₀, hv₀⟩ := hne
    have hstar : ((Q ∩ S).erase v₀).card ≤
        ((cliqueEdges G Q).filter fun e ↦ ∀ v ∈ e, v ∈ S).card := by
      refine Finset.card_le_card_of_injOn (fun u ↦ s(v₀, u)) ?_ ?_
      · intro u hu
        rw [Finset.mem_coe, Finset.mem_erase] at hu
        obtain ⟨hne_u, huQS⟩ := hu
        rw [Finset.mem_coe, Finset.mem_filter]
        have hadj : G.Adj v₀ u :=
          hQ (Finset.mem_inter.mp hv₀).1 (Finset.mem_inter.mp huQS).1 hne_u.symm
        refine ⟨(mem_cliqueEdges_sym2Mk G).mpr ⟨hadj, (Finset.mem_inter.mp hv₀).1,
          (Finset.mem_inter.mp huQS).1⟩, fun z hz ↦ ?_⟩
        rw [Sym2.mem_iff] at hz
        rcases hz with rfl | rfl
        · exact (Finset.mem_inter.mp hv₀).2
        · exact (Finset.mem_inter.mp huQS).2
      · intro u₁ hu₁ u₂ hu₂ hEq
        rw [Finset.mem_coe, Finset.mem_erase] at hu₁ hu₂
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · exact (hu₂.1 h1.symm).elim
    have hcard_er : ((Q ∩ S).erase v₀).card + 1 = (Q ∩ S).card := Finset.card_erase_add_one hv₀
    have hleR : (((Q ∩ S).erase v₀).card : ℝ) ≤
        (((cliqueEdges G Q).filter fun e ↦ ∀ v ∈ e, v ∈ S).card : ℝ) := by
      exact_mod_cast hstar
    have hcardR : (((Q ∩ S).erase v₀).card : ℝ) + 1 = ((Q ∩ S).card : ℝ) := by
      exact_mod_cast hcard_er
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty]
    have hnn : (0 : ℝ) ≤ (((cliqueEdges G Q).filter fun e ↦ ∀ v ∈ e, v ∈ S).card : ℝ) := by
      positivity
    norm_num
    linarith

/-- In any `CCP` feasible solution, at most one edge from any clique `Q` is selected
(`main.tex:279`). -/
theorem bc2_clique_at_most_one_edge {x : Sym2 V → ℝ} {y : V → ℝ} (h : CCPFeasible G x y)
    {Q : Finset V} (hQ : G.IsClique (Q : Set V)) :
    ∑ e ∈ cliqueEdges G Q, x e ≤ 1 := by
  classical
  have hle2 := bc2_clique_vertex_valid h hQ
  obtain ⟨S, _, rfl, hx_eq⟩ := ccpFeasible_iff.mp h
  have hcard_le2 : (Q ∩ S).card ≤ 2 := by
    have hsum_y : ∑ i ∈ Q, vertIndicator S i = ((Q ∩ S).card : ℝ) := by
      rw [sum_bin_eq_card_filter _ _ fun i _ ↦ by dsimp [vertIndicator]; split_ifs <;> simp]
      have hfilt : Q.filter (fun i ↦ vertIndicator S i = 1) = Q ∩ S := by
        ext i; simp [vertIndicator]
      exact_mod_cast congrArg Finset.card hfilt
    rw [hsum_y] at hle2
    exact_mod_cast hle2
  have hsum_x : ∑ e ∈ cliqueEdges G Q, x e =
      (((cliqueEdges G Q).filter fun e ↦ ∀ v ∈ e, v ∈ S).card : ℝ) := by
    have hcongr : ∑ e ∈ cliqueEdges G Q, x e = ∑ e ∈ cliqueEdges G Q, edgeIndicator G S e :=
      Finset.sum_congr rfl fun e he ↦ hx_eq e (mem_edgeFinset_of_mem_cliqueEdges G he)
    rw [hcongr,
      sum_bin_eq_card_filter _ _ fun e _ ↦ by dsimp [edgeIndicator]; split_ifs <;> simp]
    have hfilt : (cliqueEdges G Q).filter (fun e ↦ edgeIndicator G S e = 1) =
        (cliqueEdges G Q).filter (fun e ↦ ∀ v ∈ e, v ∈ S) := by
      refine Finset.ext fun e ↦ ?_
      rw [Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro ⟨he, h1⟩
        refine ⟨he, ?_⟩
        dsimp [edgeIndicator] at h1
        split_ifs at h1 with hcond
        · exact hcond.2
        · norm_num at h1
      · rintro ⟨he, hall⟩
        have heG : e ∈ G.edgeFinset := mem_edgeFinset_of_mem_cliqueEdges G he
        refine ⟨he, ?_⟩
        dsimp [edgeIndicator]
        split_ifs with hc
        · rfl
        · exact (hc ⟨heG, hall⟩).elim
    exact_mod_cast congrArg Finset.card hfilt
  rw [hsum_x]
  suffices hcard1 : ((cliqueEdges G Q).filter fun e ↦ ∀ v ∈ e, v ∈ S).card ≤ 1 by
    exact_mod_cast hcard1
  refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
  have hpair_eq : ∀ {e : Sym2 V}, e ∈ (cliqueEdges G Q).filter (fun e ↦ ∀ v ∈ e, v ∈ S) →
      ∀ u v : V, e = s(u, v) → ({u, v} : Finset V) = Q ∩ S := by
    intro e he u v huv
    rw [Finset.mem_filter] at he
    obtain ⟨heQ, hallS⟩ := he
    have heG : e ∈ G.edgeFinset := mem_edgeFinset_of_mem_cliqueEdges G heQ
    have hadj : G.Adj u v := mem_edgeFinset.mp (huv ▸ heG)
    have hne : u ≠ v := hadj.ne
    have hsub : ({u, v} : Finset V) ⊆ Q ∩ S := by
      intro w hw
      rw [Finset.mem_insert, Finset.mem_singleton] at hw
      have hwe : w ∈ e := by rw [huv, Sym2.mem_iff]; exact hw
      exact Finset.mem_inter.mpr ⟨mem_of_mem_cliqueEdges G heQ hwe, hallS w hwe⟩
    exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne]; exact hcard_le2)
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      have h1 := hpair_eq he₁ u₁ v₁ rfl
      have h2 := hpair_eq he₂ u₂ v₂ rfl
      have hset : ({u₁, v₁} : Finset V) = {u₂, v₂} := h1.trans h2.symm
      have hu₁ : u₁ ∈ ({u₂, v₂} : Finset V) := hset ▸ Finset.mem_insert_self u₁ {v₁}
      have hv₁ : v₁ ∈ ({u₂, v₂} : Finset V) :=
        hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
      have hne₁ : u₁ ≠ v₁ :=
        (mem_edgeFinset.mp (mem_edgeFinset_of_mem_cliqueEdges G (Finset.mem_filter.mp he₁).1)).ne
      rw [Finset.mem_insert, Finset.mem_singleton] at hu₁ hv₁
      rw [Sym2.eq_iff]
      rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl
      · exact (hne₁ rfl).elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact (hne₁ rfl).elim

/-- Non-degenerate joint-hypothesis witness for `CCP`, `BC1`, and `BC2` on `cycleGraph 5`. -/
theorem ccp_nonvacuity_cycleGraph_five :
    CCPFeasible (cycleGraph 5) (edgeIndicator (cycleGraph 5) Finset.univ)
      (vertIndicator (Finset.univ : Finset (Fin 5))) ∧
      ∑ i : Fin 5, vertIndicator (Finset.univ : Finset (Fin 5)) i = 5 := by
  have hS : IsHoleVerts (cycleGraph 5) Finset.univ := by
    rw [isHoleVerts_iff, isInducedCycleVerts_iff]
    refine ⟨⟨by decide, ⟨?_⟩⟩, by decide⟩
    have hcard : (Finset.univ : Finset (Fin 5)).card = 5 := Fintype.card_fin 5
    rw [hcard, Finset.coe_univ]
    exact (SimpleGraph.induceUnivIso (cycleGraph 5)).symm
  refine ⟨ccpFeasible_iff.mpr ⟨Finset.univ, hS, rfl, fun _ _ ↦ rfl⟩, ?_⟩
  rw [sum_vertIndicator]
  norm_num

end CCPAndValidInequalities

end Papers.arxiv_2311_15899
