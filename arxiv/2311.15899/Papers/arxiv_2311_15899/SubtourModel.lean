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

public import Papers.arxiv_2311_15899.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2311_15899.CycleStructure

/-!
# Subtour-Elimination Model `ILP_cut` (`arXiv:2311.15899`, Section 2.3)

This module formalizes the subtour-elimination integer linear program `ILP_cut` (equations
(11)–(16), `main.tex:171–195`) from Ahmad T. Anaqreh, Boglárka G. -Tóth, and Tamás Vinkó,
*"Exact Methods for the Longest Induced Cycle Problem"* (`arXiv:2311.15899`).

## Formalization Notes on Literal `main.tex:182, 186, 190`

Three discrepancies in the printed equations of Section 2.3 are formally proved and sharply
repaired here (see `Papers/arxiv_2311_15899/README.md`, `## Formalization Notes`):

1. **Equation (13) (`ilp:c2`, `main.tex:182`)**: the printed sum over all `g ∈ δ⁻(i)` includes
   `ē = (j, i)`, where `x ē = x e` by (12), making (13) a tautology (`literal_ilp_c2_tautology`).
   Excluding `ē` (`(inDarts G e.fst).erase e.symm`) restores the intended degree-`≥ 2` condition.
2. **Equation (14) (`ilp:c3`, `main.tex:186`)**: the printed sum `∑_{δ⁻(i)} x_g + ∑_{δ⁺(j)} x_g ≤ 2`
   double-counts `ē = (j, i)` (which lies in both `δ⁻(i)` and `δ⁺(j)`), forcing every binary
   feasible solution to have vertex degree `≤ 1` (`literal_ilp_c3_degree_le_one`) and excluding
   every cycle (e.g. `literal_ilp_c3_refuted_on_cycleGraph_three`, where the cycle indicator has
   LHS `4 > 2`). Excluding `ē` from both sums yields the exact induced `2`-regular relaxation.
3. **Equation (15) (`ilp:c4`, `main.tex:190`)**: quantifying `∀ C ∈ 𝒞` over *all* cycles of `G`
   eliminates every cycle, leaving only `x ≡ 0` (`ilpCut_c4_all_cycles_only_zero`). Restricting
   to dynamically generated subtour cuts (Algorithm 2) preserves every un-cut induced cycle
   (`ilpCut_c4_valid_for_other_induced_cycle`) while strictly separating every component `C`
   (`ilpCut_c4_cuts_component`).

## Main definitions

- `Papers.arxiv_2311_15899.dartIndicator`: symmetric dart indicator `x_d ∈ {0, 1}` of `G[S]`.
- `Papers.arxiv_2311_15899.ILPCutLiteralRelaxed`: literal printed constraints (12)–(14), (16).
- `Papers.arxiv_2311_15899.ILPCutRelaxedFeasible`: sharp repaired relaxed `ILP_cut` model.
- `Papers.arxiv_2311_15899.ILPCutCut`: subtour-elimination cut (15) (`ilp:c4`) for a set `C`.

## Main results

- `Papers.arxiv_2311_15899.literal_ilp_c2_tautology`,
  `Papers.arxiv_2311_15899.literal_ilp_c3_degree_le_one`,
  `Papers.arxiv_2311_15899.literal_ilp_c3_refuted_on_cycleGraph_three`.
- `Papers.arxiv_2311_15899.ilpCutRelaxedFeasible_iff` and
  `Papers.arxiv_2311_15899.ilpCut_objective_dartIndicator`: exact characterization of repaired
  relaxed `ILP_cut` as induced `2`-regular subgraphs with objective `|S|`.
- `Papers.arxiv_2311_15899.ilpCut_c4_all_cycles_only_zero`,
  `Papers.arxiv_2311_15899.ilpCut_c4_valid_for_other_induced_cycle`,
  `Papers.arxiv_2311_15899.ilpCut_c4_cuts_component`.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2311_15899

section Definitions

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Symmetric dart indicator of the induced subgraph `G[S]`: equals `1` on darts with both
endpoints in `S`, and `0` otherwise. -/
def dartIndicator (S : Finset V) (d : G.Dart) : ℝ :=
  if d.fst ∈ S ∧ d.snd ∈ S then 1 else 0

/-- Objective function `(1/2) * ∑ e ∈ E*, x e` of `ILP_cut` (`main.tex:175`). -/
noncomputable def ilpCutObj (x : G.Dart → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ d : G.Dart, x d

/-- Literal printed relaxed `ILP_cut` constraints (12), (13), (14), (16) (`main.tex:180–191`). -/
structure ILPCutLiteralRelaxed (x : G.Dart → ℝ) : Prop where
  /-- Constraint (12) (`ilp:c1`): symmetry `x e = x ē`. -/
  c1 : ∀ e : G.Dart, x e = x e.symm
  /-- Literal constraint (13) (`ilp:c2`): `x e ≤ ∑ g ∈ δ⁻(i), x g`. -/
  c2_lit : ∀ e : G.Dart, x e ≤ ∑ g ∈ inDarts G e.fst, x g
  /-- Literal constraint (14) (`ilp:c3`): `∑ g ∈ δ⁻(i), x g + ∑ g ∈ δ⁺(j), x g ≤ 2`. -/
  c3_lit : ∀ e : G.Dart, (∑ g ∈ inDarts G e.fst, x g) + (∑ g ∈ outDarts G e.snd, x g) ≤ 2
  /-- Integrality `x e ∈ {0, 1}` (`main.tex:191`). -/
  x_bin : ∀ e : G.Dart, x e = 0 ∨ x e = 1

/-- Repaired relaxed `ILP_cut` constraints (12), repaired (13), repaired (14), (16), excluding
`ē = (j, i)` from `δ⁻(i)` and `δ⁺(j)` (`main.tex:180–191`). -/
structure ILPCutRelaxedFeasible (x : G.Dart → ℝ) : Prop where
  /-- Constraint (12) (`ilp:c1`): symmetry `x e = x ē`. -/
  c1 : ∀ e : G.Dart, x e = x e.symm
  /-- Repaired constraint (13) (`ilp:c2`): `x e ≤ ∑ g ∈ δ⁻(i) \ {ē}, x g`. -/
  c2 : ∀ e : G.Dart, x e ≤ ∑ g ∈ (inDarts G e.fst).erase e.symm, x g
  /-- Repaired constraint (14) (`ilp:c3`):
  `∑ g ∈ δ⁻(i) \ {ē}, x g + ∑ g ∈ δ⁺(j) \ {ē}, x g ≤ 2`. -/
  c3 : ∀ e : G.Dart,
    (∑ g ∈ (inDarts G e.fst).erase e.symm, x g) +
      (∑ g ∈ (outDarts G e.snd).erase e.symm, x g) ≤ 2
  /-- Integrality `x e ∈ {0, 1}` (`main.tex:191`). -/
  x_bin : ∀ e : G.Dart, x e = 0 ∨ x e = 1

/-- Subtour-elimination inequality (15) (`ilp:c4`, `main.tex:190`) for a vertex subset `C`:
`∑ e ∈ δ(i), x e ≤ ∑ g ∈ δ(C), x g` for every `i ∈ C`. -/
def ILPCutCut (x : G.Dart → ℝ) (C : Finset V) : Prop :=
  ∀ i ∈ C, ∑ e ∈ incDarts G i, x e ≤ ∑ g ∈ cutDartsSet G C, x g

end Definitions

section LiteralDisproofs

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Discrepancy witness for literal equation (13) (`ilp:c2`, `main.tex:182`): for any symmetric
nonnegative dart assignment `x`, `x e ≤ ∑ g ∈ δ⁻(e.fst), x g` holds tautologically because
`e.symm ∈ δ⁻(e.fst)` and `x e.symm = x e`. -/
theorem literal_ilp_c2_tautology {x : G.Dart → ℝ} (hsym : ∀ e, x e = x e.symm)
    (hnn : ∀ e, 0 ≤ x e) (e : G.Dart) :
    x e ≤ ∑ g ∈ inDarts G e.fst, x g := by
  have hmem : e.symm ∈ inDarts G e.fst := (mem_inDarts G).mpr rfl
  rw [hsym e]
  exact Finset.single_le_sum (fun g _ ↦ hnn g) hmem

/-- Discrepancy witness for literal equation (14) (`ilp:c3`, `main.tex:186`): every binary
solution of `ILPCutLiteralRelaxed` has at most one selected outgoing dart at every vertex (so its
support is a matching and can never contain a cycle). -/
theorem literal_ilp_c3_degree_le_one {x : G.Dart → ℝ} (h : ILPCutLiteralRelaxed G x) (i : V) :
    ∑ g ∈ outDarts G i, x g ≤ 1 := by
  classical
  have hnn : ∀ d : G.Dart, 0 ≤ x d := fun d ↦ by
    rcases h.x_bin d with h0 | h1
    · rw [h0]
    · rw [h1]; norm_num
  by_cases hex : ∃ e ∈ outDarts G i, x e = 1
  · obtain ⟨e, he_out, hxe⟩ := hex
    have hfst : e.fst = i := (mem_outDarts G).mp he_out
    have hc3 := h.c3_lit e
    have hsym_mem : e.symm ∈ outDarts G e.snd := (mem_outDarts G).mpr rfl
    have hge1 : 1 ≤ ∑ g ∈ outDarts G e.snd, x g := by
      have hle := Finset.single_le_sum (fun g _ ↦ hnn g) hsym_mem
      rw [← h.c1 e, hxe] at hle
      exact hle
    rw [hfst, sum_inDarts_eq_sum_outDarts_of_symm G h.c1 i] at hc3
    linarith
  · push Not at hex
    have hzero : ∑ g ∈ outDarts G i, x g = 0 := by
      refine Finset.sum_eq_zero fun g hg ↦ (h.x_bin g).resolve_right (hex g hg)
    linarith

/-- Concrete disproof of literal `ILP_cut` (`main.tex:186`): on `cycleGraph 3`, the dart
indicator of the unique induced `3`-cycle violates literal (14) (`ilp:c3`). -/
theorem literal_ilp_c3_refuted_on_cycleGraph_three :
    ¬ ILPCutLiteralRelaxed (cycleGraph 3) (dartIndicator (cycleGraph 3) Finset.univ) := by
  intro h
  have hle := literal_ilp_c3_degree_le_one h (0 : Fin 3)
  have hsum : ∑ g ∈ outDarts (cycleGraph 3) (0 : Fin 3),
      dartIndicator (cycleGraph 3) Finset.univ g = 2 := by
    have hcard : (outDarts (cycleGraph 3) (0 : Fin 3)).card = 2 := by
      rw [card_outDarts_eq_degree]
      exact cycleGraph_degree_three_le (n := 0) (v := 0)
    have hall1 : ∑ g ∈ outDarts (cycleGraph 3) (0 : Fin 3),
        dartIndicator (cycleGraph 3) Finset.univ g =
        ((outDarts (cycleGraph 3) (0 : Fin 3)).card : ℝ) := by
      have h1 : ∀ g ∈ outDarts (cycleGraph 3) (0 : Fin 3),
          dartIndicator (cycleGraph 3) Finset.univ g = 1 := fun g _ ↦ by simp [dartIndicator]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hall1, hcard]
    norm_num
  linarith

end LiteralDisproofs

section RepairedCharacterization

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Outgoing dart sum of `dartIndicator G S` at vertex `i` equals `(G.induce S).degree i` when
`i ∈ S`, and `0` when `i ∉ S`. -/
theorem sum_outDarts_dartIndicator {S : Finset V} (i : V) :
    ∑ d ∈ outDarts G i, dartIndicator G S d =
      if hi : i ∈ S then ((G.induce (S : Set V)).degree ⟨i, Finset.mem_coe.mpr hi⟩ : ℝ) else 0 := by
  classical
  split_ifs with hi
  · rw [sum_bin_eq_card_filter _ _ fun d _ ↦ by dsimp [dartIndicator]; split_ifs <;> simp]
    congr 1
    rw [SimpleGraph.degree]
    refine Finset.card_bij
      (fun d hd ↦ (⟨d.snd, Finset.mem_coe.mpr (by
        have h1 := (Finset.mem_filter.mp hd).2
        dsimp [dartIndicator] at h1
        split_ifs at h1 with hmem
        · exact hmem.2
        · norm_num at h1)⟩ : ↥(S : Set V))) ?_ ?_ ?_
    · intro d hd
      have hfst : d.fst = i := (mem_outDarts G).mp (Finset.mem_filter.mp hd).1
      exact (mem_neighborFinset (G.induce (S : Set V)) _ _).mpr (hfst ▸ d.adj)
    · intro d₁ hd₁ d₂ hd₂ hEq
      have hf₁ : d₁.fst = i := (mem_outDarts G).mp (Finset.mem_filter.mp hd₁).1
      have hf₂ : d₂.fst = i := (mem_outDarts G).mp (Finset.mem_filter.mp hd₂).1
      have hs : d₁.snd = d₂.snd := congrArg (fun z : ↥(S : Set V) ↦ z.1) hEq
      exact Dart.ext _ _ (Prod.ext (hf₁.trans hf₂.symm) hs)
    · intro w hw
      have hadj : G.Adj i w.1 :=
        (mem_neighborFinset (G.induce (S : Set V)) ⟨i, Finset.mem_coe.mpr hi⟩ w).mp hw
      refine ⟨⟨(i, w.1), hadj⟩,
        Finset.mem_filter.mpr ⟨(mem_outDarts G).mpr rfl, ?_⟩, Subtype.ext rfl⟩
      simp [dartIndicator, hi, Finset.mem_coe.mp w.2]
  · refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hfst : d.fst = i := (mem_outDarts G).mp hd
    have hnot : ¬ (d.fst ∈ S ∧ d.snd ∈ S) := fun h ↦ hi (hfst ▸ h.1)
    simp [dartIndicator, hnot]

omit [Fintype V] [DecidableRel G.Adj] in
/-- Symmetry of `dartIndicator G S`. -/
theorem dartIndicator_symm (S : Finset V) (d : G.Dart) :
    dartIndicator G S d = dartIndicator G S d.symm := by
  dsimp [dartIndicator, Dart.symm]
  simp [and_comm]

omit [Fintype V] [DecidableRel G.Adj] in
/-- Value of `dartIndicator G S` when both dart endpoints lie in `S`. -/
theorem dartIndicator_of_mem {S : Finset V} {d : G.Dart} (h1 : d.fst ∈ S) (h2 : d.snd ∈ S) :
    dartIndicator G S d = 1 := by
  simp [dartIndicator, h1, h2]

omit [Fintype V] [DecidableRel G.Adj] in
/-- Value of `dartIndicator G S` when at least one dart endpoint lies outside `S`. -/
theorem dartIndicator_of_not_mem {S : Finset V} {d : G.Dart} (h : ¬ (d.fst ∈ S ∧ d.snd ∈ S)) :
    dartIndicator G S d = 0 := by
  simp [dartIndicator, h]

/-- For a `2`-regular induced subgraph `G[S]`, the `ILP_cut` objective of `dartIndicator G S`
equals `S.card` (`main.tex:175`). -/
theorem ilpCutObj_dartIndicator {S : Finset V} (hS : IsInducedCycleUnion G S) :
    ilpCutObj G (dartIndicator G S) = (S.card : ℝ) := by
  classical
  unfold ilpCutObj
  rw [sum_dart_eq_sum_outDarts G (dartIndicator G S)]
  have hterm : ∀ i : V, ∑ d ∈ outDarts G i, dartIndicator G S d = if i ∈ S then 2 else 0 := by
    intro i
    rw [sum_outDarts_dartIndicator]
    split_ifs with hi
    · have h2 : (G.induce (S : Set V)).degree ⟨i, Finset.mem_coe.mpr hi⟩ = 2 :=
        hS.degree_eq_two ⟨i, Finset.mem_coe.mpr hi⟩
      rw [h2]; norm_num
    · rfl
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    Finset.filter_mem_eq_inter, Finset.univ_inter]
  ring

/-- Exact characterization of repaired relaxed `ILP_cut` (`main.tex:180–191`):
a dart vector `x` satisfies `ILPCutRelaxedFeasible G x` iff `x = dartIndicator G S` for some
`2`-regular induced subgraph `G[S]` (a vertex-disjoint union of induced cycles with no edges
between components). -/
theorem ilpCutRelaxedFeasible_iff {x : G.Dart → ℝ} :
    ILPCutRelaxedFeasible G x ↔
      ∃ S : Finset V, IsInducedCycleUnion G S ∧ x = dartIndicator G S := by
  classical
  constructor
  · intro h
    let degX : V → ℝ := fun i ↦ ∑ g ∈ outDarts G i, x g
    have hdeg_in : ∀ i : V, ∑ g ∈ inDarts G i, x g = degX i :=
      fun i ↦ sum_inDarts_eq_sum_outDarts_of_symm G h.c1 i
    have hdeg_erase_in : ∀ e : G.Dart,
        ∑ g ∈ (inDarts G e.fst).erase e.symm, x g = degX e.fst - x e := by
      intro e
      have hmem : e.symm ∈ inDarts G e.fst := (mem_inDarts G).mpr rfl
      have hadd := Finset.add_sum_erase (inDarts G e.fst) x hmem
      rw [hdeg_in e.fst, ← h.c1 e] at hadd
      linarith
    have hdeg_erase_out : ∀ e : G.Dart,
        ∑ g ∈ (outDarts G e.snd).erase e.symm, x g = degX e.snd - x e := by
      intro e
      have hmem : e.symm ∈ outDarts G e.snd := (mem_outDarts G).mpr rfl
      have hadd := Finset.add_sum_erase (outDarts G e.snd) x hmem
      rw [← h.c1 e] at hadd
      linarith
    let S : Finset V := Finset.univ.filter fun i : V ↦ 1 ≤ degX i
    -- Step 1: Every selected dart has `degX e.fst = 2` and `degX e.snd = 2`.
    have hdeg_eq_two : ∀ e : G.Dart, x e = 1 → degX e.fst = 2 ∧ degX e.snd = 2 := by
      intro e hxe
      have hc2a := h.c2 e
      have hc2b := h.c2 e.symm
      have hc3 := h.c3 e
      rw [hdeg_erase_in e, hxe] at hc2a
      rw [hdeg_erase_in e.symm, ← h.c1 e, hxe] at hc2b
      rw [hdeg_erase_in e, hdeg_erase_out e, hxe] at hc3
      change 1 ≤ degX e.snd - 1 at hc2b
      constructor <;> linarith
    -- Step 2: Every `i ∈ S` has `degX i = 2`.
    have hS_deg2 : ∀ i ∈ S, degX i = 2 := by
      intro i hi
      have hge1 : 1 ≤ degX i := (Finset.mem_filter.mp hi).2
      have hne : ((outDarts G i).filter fun d ↦ x d = 1).Nonempty := by
        have hcard := sum_bin_eq_card_filter (outDarts G i) x fun d _ ↦ h.x_bin d
        change degX i = _ at hcard
        have hcpos : 0 < ((outDarts G i).filter fun d ↦ x d = 1).card := by
          by_contra h0
          have heq0 : ((outDarts G i).filter fun d ↦ x d = 1).card = 0 := by omega
          rw [heq0] at hcard; norm_num at hcard; linarith
        exact Finset.card_pos.mp hcpos
      obtain ⟨e, he⟩ := hne
      obtain ⟨he_out, hxe⟩ := Finset.mem_filter.mp he
      have hfst : e.fst = i := (mem_outDarts G).mp he_out
      rw [← hfst]
      exact (hdeg_eq_two e hxe).1
    -- Step 3: `x = dartIndicator G S` (no chords and no outside darts).
    have hx_eq : x = dartIndicator G S := by
      funext e
      dsimp [dartIndicator]
      split_ifs with hmem
      · obtain ⟨hf, hs⟩ := hmem
        refine (h.x_bin e).resolve_left fun h0 ↦ ?_
        have hc3 := h.c3 e
        rw [hdeg_erase_in e, hdeg_erase_out e, h0, hS_deg2 e.fst hf, hS_deg2 e.snd hs] at hc3
        linarith
      · refine (h.x_bin e).resolve_right fun h1 ↦ hmem ?_
        obtain ⟨hd1, hd2⟩ := hdeg_eq_two e h1
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩⟩
    -- Step 4: `IsInducedCycleUnion G S`.
    have hreg : IsInducedCycleUnion G S := by
      rw [isInducedCycleUnion_iff]
      intro v
      have hvS : v.1 ∈ S := Finset.mem_coe.mp v.2
      have hsum := sum_outDarts_dartIndicator (G := G) (S := S) v.1
      rw [← hx_eq] at hsum
      simp only [hvS, ↓reduceDIte] at hsum
      have h2 := hS_deg2 v.1 hvS
      change ∑ d ∈ outDarts G v.1, x d = 2 at h2
      rw [h2] at hsum
      exact_mod_cast hsum.symm
    exact ⟨S, hreg, hx_eq⟩
  · rintro ⟨S, hS, rfl⟩
    have hsym : ∀ d : G.Dart, dartIndicator G S d = dartIndicator G S d.symm :=
      dartIndicator_symm S
    have hbin : ∀ d : G.Dart, dartIndicator G S d = 0 ∨ dartIndicator G S d = 1 := fun d ↦ by
      dsimp [dartIndicator]; split_ifs <;> simp
    have hdeg : ∀ i : V, ∑ g ∈ outDarts G i, dartIndicator G S g = if i ∈ S then 2 else 0 := by
      intro i
      rw [sum_outDarts_dartIndicator]
      split_ifs with hi
      · have h2 := hS.degree_eq_two ⟨i, Finset.mem_coe.mpr hi⟩
        rw [h2]; norm_num
      · rfl
    have hin_erase : ∀ e : G.Dart,
        ∑ g ∈ (inDarts G e.fst).erase e.symm, dartIndicator G S g =
          (if e.fst ∈ S then 2 else 0) - dartIndicator G S e := by
      intro e
      have hmem : e.symm ∈ inDarts G e.fst := (mem_inDarts G).mpr rfl
      have hadd := Finset.add_sum_erase (inDarts G e.fst) (dartIndicator G S) hmem
      rw [sum_inDarts_eq_sum_outDarts_of_symm G hsym e.fst, hdeg e.fst, ← hsym e] at hadd
      linarith
    have hout_erase : ∀ e : G.Dart,
        ∑ g ∈ (outDarts G e.snd).erase e.symm, dartIndicator G S g =
          (if e.snd ∈ S then 2 else 0) - dartIndicator G S e := by
      intro e
      have hmem : e.symm ∈ outDarts G e.snd := (mem_outDarts G).mpr rfl
      have hadd := Finset.add_sum_erase (outDarts G e.snd) (dartIndicator G S) hmem
      rw [hdeg e.snd, ← hsym e] at hadd
      linarith
    refine ⟨hsym, fun e ↦ ?_, fun e ↦ ?_, hbin⟩
    · rw [hin_erase e]
      by_cases h1 : e.fst ∈ S <;> by_cases h2 : e.snd ∈ S <;>
        simp [dartIndicator, h1, h2]
      norm_num
    · rw [hin_erase e, hout_erase e]
      by_cases h1 : e.fst ∈ S <;> by_cases h2 : e.snd ∈ S <;>
        simp [dartIndicator, h1, h2]
      norm_num

/-- Discrepancy witness for static all-cycles quantification in (15) (`ilp:c4`,
`main.tex:172, 190`): if a feasible solution of repaired `ILP_cut` satisfies `ILPCutCut G x C`
for *every* induced cycle `C` of `G`, then `x ≡ 0`. -/
theorem ilpCut_c4_all_cycles_only_zero {x : G.Dart → ℝ} (h : ILPCutRelaxedFeasible G x)
    (hall : ∀ C : Finset V, IsInducedCycleVerts G C → ILPCutCut G x C) :
    ∀ d : G.Dart, x d = 0 := by
  classical
  obtain ⟨S, hS, rfl⟩ := ilpCutRelaxedFeasible_iff.mp h
  by_cases hne : S.Nonempty
  · exfalso
    obtain ⟨C, hCS, hC_cyc, hno_cross⟩ := exists_inducedCycleComponent_of_isInducedCycleUnion hS hne
    obtain ⟨v₀, hv₀⟩ := hC_cyc.nonempty
    have hcut := hall C hC_cyc v₀ hv₀
    have hsym := dartIndicator_symm (G := G) S
    rw [sum_incDarts_eq_two_mul_outDarts_of_symm G hsym v₀,
      sum_cutDartsSet_eq_two_mul_outDartsSet_of_symm G hsym C] at hcut
    have hlhs : ∑ d ∈ outDarts G v₀, dartIndicator G S d = 2 := by
      rw [sum_outDarts_dartIndicator]
      simp only [hCS hv₀, ↓reduceDIte]
      have h2 := hS.degree_eq_two ⟨v₀, Finset.mem_coe.mpr (hCS hv₀)⟩
      rw [h2]; norm_num
    have hrhs : ∑ d ∈ outDartsSet G C, dartIndicator G S d = 0 := by
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      obtain ⟨hfC, hsC⟩ := (mem_outDartsSet G).mp hd
      have hnot : ¬ (d.fst ∈ S ∧ d.snd ∈ S) := fun hmem ↦
        hno_cross d.fst hfC d.snd (Finset.mem_sdiff.mpr ⟨hmem.2, hsC⟩) d.adj
      simp [dartIndicator, hnot]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    intro d
    simp [dartIndicator]

/-- Validity of `ilp:c4` for any other induced cycle: if `C` and `S` are distinct induced cycles
of `G` (as generated by DFS on relaxed `ILP_cut` solutions in Algorithm 2), then
`dartIndicator G S` satisfies `ilp:c4` for `C`. -/
theorem ilpCut_c4_valid_for_other_induced_cycle {C S : Finset V} (hC : IsInducedCycleVerts G C)
    (hS : IsInducedCycleVerts G S) (hne : C ≠ S) :
    ILPCutCut G (dartIndicator G S) C := by
  classical
  have hnot_sub : ¬ S ⊆ C := by
    intro hsub
    obtain ⟨u, c, hc, _, hsup⟩ := isInducedCycleVerts_iff_exists_chordless_cycle.mp hS
    rw [← hsup] at hsub
    exact hne ((eq_of_cycle_subset_isInducedCycleVerts hc hC hsub).symm.trans hsup)
  intro i hi
  have hsym := dartIndicator_symm (G := G) S
  rw [sum_incDarts_eq_two_mul_outDarts_of_symm G hsym i,
    sum_cutDartsSet_eq_two_mul_outDartsSet_of_symm G hsym C]
  by_cases hiS : i ∈ S
  · have hlhs : ∑ d ∈ outDarts G i, dartIndicator G S d = 2 := by
      rw [sum_outDarts_dartIndicator]
      simp only [hiS, ↓reduceDIte]
      have h2 := hS.isInducedCycleUnion.degree_eq_two ⟨i, Finset.mem_coe.mpr hiS⟩
      rw [h2]; norm_num
    obtain ⟨b, hbS, hbC⟩ := Finset.not_subset.mp hnot_sub
    have hcard_cut : 2 ≤ ((cutEdges G C).filter fun e ↦ ∀ v ∈ e, v ∈ S).card :=
      two_le_card_cutEdges_of_isInducedCycleVerts hS hiS hi hbS hbC
    let edgeInd : Sym2 V → ℝ := fun e ↦ if ∀ v ∈ e, v ∈ S then 1 else 0
    have hdart_eq : ∀ d : G.Dart, dartIndicator G S d = edgeInd d.edge := by
      intro d
      change (if d.fst ∈ S ∧ d.snd ∈ S then (1 : ℝ) else 0) =
        if ∀ v ∈ s(d.fst, d.snd), v ∈ S then 1 else 0
      refine if_congr ?_ rfl rfl
      simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]
    have hrhs_eq : ∑ d ∈ outDartsSet G C, dartIndicator G S d =
        ∑ e ∈ cutEdges G C, edgeInd e := by
      rw [Finset.sum_congr rfl fun d _ ↦ hdart_eq d]
      exact sum_outDartsSet_edge_eq_sum_cutEdges G edgeInd C
    have hrhs_card : ∑ e ∈ cutEdges G C, edgeInd e =
        (((cutEdges G C).filter fun e ↦ ∀ v ∈ e, v ∈ S).card : ℝ) := by
      rw [sum_bin_eq_card_filter _ edgeInd fun e _ ↦ by dsimp [edgeInd]; split_ifs <;> simp]
      have hfilt : (cutEdges G C).filter (fun e ↦ edgeInd e = 1) =
          (cutEdges G C).filter (fun e ↦ ∀ v ∈ e, v ∈ S) := by
        ext e
        simp [edgeInd]
      exact_mod_cast congrArg Finset.card hfilt
    have hrhs_ge2 : (2 : ℝ) ≤ ∑ d ∈ outDartsSet G C, dartIndicator G S d := by
      rw [hrhs_eq, hrhs_card]
      exact_mod_cast hcard_cut
    linarith
  · have hlhs : ∑ d ∈ outDarts G i, dartIndicator G S d = 0 := by
      rw [sum_outDarts_dartIndicator]
      simp only [hiS, ↓reduceDIte]
    have hrhs : 0 ≤ ∑ d ∈ outDartsSet G C, dartIndicator G S d :=
      Finset.sum_nonneg fun d _ ↦ by dsimp [dartIndicator]; split_ifs <;> norm_num
    linarith

/-- Separation of `ilp:c4`: if `G[S]` is a `2`-regular induced subgraph containing an isolated
induced cycle component `C ⊆ S`, then `dartIndicator G S` violates `ILPCutCut G _ C`. -/
theorem ilpCut_c4_cuts_component {S C : Finset V} (hS : IsInducedCycleUnion G S) (hCS : C ⊆ S)
    (hC : IsInducedCycleVerts G C) (hiso : ∀ u ∈ C, ∀ v ∈ S \ C, ¬ G.Adj u v) :
    ¬ ILPCutCut G (dartIndicator G S) C := by
  classical
  intro hcut
  obtain ⟨v₀, hv₀⟩ := hC.nonempty
  have h1 := hcut v₀ hv₀
  have hsym := dartIndicator_symm (G := G) S
  rw [sum_incDarts_eq_two_mul_outDarts_of_symm G hsym v₀,
    sum_cutDartsSet_eq_two_mul_outDartsSet_of_symm G hsym C] at h1
  have hlhs : ∑ d ∈ outDarts G v₀, dartIndicator G S d = 2 := by
    rw [sum_outDarts_dartIndicator]
    simp only [hCS hv₀, ↓reduceDIte]
    have h2 := hS.degree_eq_two ⟨v₀, Finset.mem_coe.mpr (hCS hv₀)⟩
    rw [h2]; norm_num
  have hrhs : ∑ d ∈ outDartsSet G C, dartIndicator G S d = 0 := by
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    obtain ⟨hfC, hsC⟩ := (mem_outDartsSet G).mp hd
    have hnot : ¬ (d.fst ∈ S ∧ d.snd ∈ S) := fun hmem ↦
      hiso d.fst hfC d.snd (Finset.mem_sdiff.mpr ⟨hmem.2, hsC⟩) d.adj
    simp [dartIndicator, hnot]
  linarith

/-- Non-degenerate joint-hypothesis witness for repaired `ILP_cut` on `cycleGraph 5`. -/
theorem ilpCut_nonvacuity_cycleGraph_five :
    ILPCutRelaxedFeasible (cycleGraph 5) (dartIndicator (cycleGraph 5) Finset.univ) ∧
      ilpCutObj (cycleGraph 5) (dartIndicator (cycleGraph 5) Finset.univ) = 5 := by
  have hS : IsInducedCycleUnion (cycleGraph 5) Finset.univ := by
    rw [isInducedCycleUnion_iff]
    intro v
    have heq : (cycleGraph 5).induce ((Finset.univ : Finset (Fin 5)) : Set (Fin 5)) ≃g
        cycleGraph 5 := by
      rw [Finset.coe_univ]
      exact SimpleGraph.induceUnivIso (cycleGraph 5)
    have hd := heq.degree_eq v
    rw [← hd]
    exact cycleGraph_degree_three_le (n := 2) (v := heq v)
  refine ⟨ilpCutRelaxedFeasible_iff.mpr ⟨Finset.univ, hS, rfl⟩, ?_⟩
  simpa using ilpCutObj_dartIndicator (G := cycleGraph 5) hS

end RepairedCharacterization

end Papers.arxiv_2311_15899
