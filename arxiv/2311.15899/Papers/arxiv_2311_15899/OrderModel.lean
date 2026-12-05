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

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2311_15899.CycleStructure

/-!
# Order-Based MILP Models `LIC` and `LIC2` (`arXiv:2311.15899`, Section 2.2)

This module formalizes the order-based mixed-integer linear programming formulations `LIC`
(equations (1)–(9), `main.tex:136–157`) and `LIC2` (substituting constraint (3) `lic:c2` with
constraint (10) `lic:c11`, `main.tex:164–170`) from Ahmad T. Anaqreh, Boglárka G. -Tóth, and
Tamás Vinkó, *"Exact Methods for the Longest Induced Cycle Problem"* (`arXiv:2311.15899`).

## Main definitions

- `Papers.arxiv_2311_15899.LICRelaxFeasible`, `LICFeasible`: continuous relaxation and MILP
  feasible sets of the `LIC` model (`main.tex:141–156`).
- `Papers.arxiv_2311_15899.LIC2RelaxFeasible`, `LIC2Feasible`: continuous relaxation and MILP
  feasible sets of the `LIC2` model (`main.tex:165–170`).

## Main results

- `Papers.arxiv_2311_15899.licRelaxFeasible_iff_lic2RelaxFeasible` and
  `Papers.arxiv_2311_15899.licFeasible_iff_lic2Feasible`: exact equivalence of `LIC` and `LIC2`
  both as MILPs and as LP relaxations, via the algebraic identity
  `∑ g ∈ δ⁺(e), x g = y i + y j - (x e + x ē)`.
- `Papers.arxiv_2311_15899.LICFeasible.y_binary`: every `LIC` (and `LIC2`) feasible solution
  automatically satisfies `y i ∈ {0, 1}` despite only assuming `y i ≥ 0`.
- `Papers.arxiv_2311_15899.LICFeasible.isInducedCycleVerts`: every `LIC` feasible solution
  selects an induced cycle of `G` with objective `∑ i, y i = |S|` and `w` marking the
  minimum-index vertex of `S`.
- `Papers.arxiv_2311_15899.exists_licFeasible_of_isInducedCycleVerts`: every induced cycle of
  `G` yields a `LIC` (and `LIC2`) feasible solution with objective `|S|`.
- `Papers.arxiv_2311_15899.lic_exact_opt` and `Papers.arxiv_2311_15899.lic2_exact_opt`:
  exactness of `LIC` and `LIC2` for the longest induced cycle problem.
- `Papers.arxiv_2311_15899.lic_nonvacuity_cycleGraph_five`: concrete non-degenerate witness on
  `cycleGraph 5`.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2311_15899

section Models

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- LP relaxation of the order-based `LIC` model (`main.tex:141–156`), with `1`-based vertex
indices `i.val + 1 ∈ {1, ..., n}` matching symmetry-breaking constraint (9) (`lic:c8`). -/
structure LICRelaxFeasible (x : G.Dart → ℝ) (y w u : Fin n → ℝ) : Prop where
  /-- Constraint (2) (`lic:c1`): at most one direction of each edge may be selected. -/
  c1 : ∀ e : G.Dart, x e + x e.symm ≤ 1
  /-- Constraint (3) (`lic:c2`): at most one outgoing neighbor dart of `e = (i, j)` is selected. -/
  c2 : ∀ e : G.Dart, ∑ g ∈ outDartsDart G e, x g ≤ 1
  /-- Constraint (4) (`lic:c3`): `y i` equals the outgoing dart sum at `i`. -/
  c3 : ∀ i : Fin n, y i = ∑ g ∈ outDarts G i, x g
  /-- Constraint (5) (`lic:c4`): `y i` equals the incoming dart sum at `i`. -/
  c4 : ∀ i : Fin n, y i = ∑ g ∈ inDarts G i, x g
  /-- Constraint (6) (`lic:c5`): exactly one vertex is marked as the last cycle vertex. -/
  c5 : ∑ i : Fin n, w i = 1
  /-- Constraint (7) (`lic:c6`): the marked vertex must belong to the cycle. -/
  c6 : ∀ i : Fin n, w i ≤ y i
  /-- Constraint (8) (`lic:c7`): modified Miller–Tucker–Zemlin subtour elimination. -/
  c7 : ∀ e : G.Dart, u e.fst - u e.snd ≤ (n : ℝ) * (1 - x e) - 1 + (n : ℝ) * w e.fst
  /-- Constraint (9) (`lic:c8`): symmetry breaking enforcing that the marked vertex has minimum
  index among selected vertices. -/
  c8 : ∀ j : Fin n,
    ∑ i : Fin n, ((i.val + 1 : ℕ) : ℝ) * w i ≤
      ((j.val + 1 : ℕ) : ℝ) * y j + (n : ℝ) * (1 - y j)
  /-- Nonnegativity of `y` (`main.tex:153`). -/
  y_nonneg : ∀ i : Fin n, 0 ≤ y i
  /-- Nonnegativity of `u` (`main.tex:153`). -/
  u_nonneg : ∀ i : Fin n, 0 ≤ u i
  /-- Continuous relaxation bounds `0 ≤ x e ≤ 1`. -/
  x_bounds : ∀ e : G.Dart, 0 ≤ x e ∧ x e ≤ 1
  /-- Continuous relaxation bounds `0 ≤ w i ≤ 1`. -/
  w_bounds : ∀ i : Fin n, 0 ≤ w i ∧ w i ≤ 1

/-- Full MILP feasibility of the order-based `LIC` model (`main.tex:141–156`). -/
structure LICFeasible (x : G.Dart → ℝ) (y w u : Fin n → ℝ) : Prop extends
    LICRelaxFeasible G x y w u where
  /-- Integrality `x e ∈ {0, 1}` (`main.tex:154`). -/
  x_bin : ∀ e : G.Dart, x e = 0 ∨ x e = 1
  /-- Integrality `w i ∈ {0, 1}` (`main.tex:155`). -/
  w_bin : ∀ i : Fin n, w i = 0 ∨ w i = 1

/-- LP relaxation of the `LIC2` model (`main.tex:165–170`), replacing constraint (3) (`lic:c2`)
with constraint (10) (`lic:c11`). -/
structure LIC2RelaxFeasible (x : G.Dart → ℝ) (y w u : Fin n → ℝ) : Prop where
  /-- Constraint (2) (`lic:c1`). -/
  c1 : ∀ e : G.Dart, x e + x e.symm ≤ 1
  /-- Constraint (10) (`lic:c11`): chord-exclusion inequality `x e + x ē ≥ y i + y j - 1`. -/
  c11 : ∀ e : G.Dart, x e + x e.symm ≥ y e.fst + y e.snd - 1
  /-- Constraint (4) (`lic:c3`). -/
  c3 : ∀ i : Fin n, y i = ∑ g ∈ outDarts G i, x g
  /-- Constraint (5) (`lic:c4`). -/
  c4 : ∀ i : Fin n, y i = ∑ g ∈ inDarts G i, x g
  /-- Constraint (6) (`lic:c5`). -/
  c5 : ∑ i : Fin n, w i = 1
  /-- Constraint (7) (`lic:c6`). -/
  c6 : ∀ i : Fin n, w i ≤ y i
  /-- Constraint (8) (`lic:c7`). -/
  c7 : ∀ e : G.Dart, u e.fst - u e.snd ≤ (n : ℝ) * (1 - x e) - 1 + (n : ℝ) * w e.fst
  /-- Constraint (9) (`lic:c8`). -/
  c8 : ∀ j : Fin n,
    ∑ i : Fin n, ((i.val + 1 : ℕ) : ℝ) * w i ≤
      ((j.val + 1 : ℕ) : ℝ) * y j + (n : ℝ) * (1 - y j)
  /-- Nonnegativity of `y`. -/
  y_nonneg : ∀ i : Fin n, 0 ≤ y i
  /-- Nonnegativity of `u`. -/
  u_nonneg : ∀ i : Fin n, 0 ≤ u i
  /-- Continuous relaxation bounds `0 ≤ x e ≤ 1`. -/
  x_bounds : ∀ e : G.Dart, 0 ≤ x e ∧ x e ≤ 1
  /-- Continuous relaxation bounds `0 ≤ w i ≤ 1`. -/
  w_bounds : ∀ i : Fin n, 0 ≤ w i ∧ w i ≤ 1

/-- Full MILP feasibility of the `LIC2` model (`main.tex:165–170`). -/
structure LIC2Feasible (x : G.Dart → ℝ) (y w u : Fin n → ℝ) : Prop extends
    LIC2RelaxFeasible G x y w u where
  /-- Integrality `x e ∈ {0, 1}`. -/
  x_bin : ∀ e : G.Dart, x e = 0 ∨ x e = 1
  /-- Integrality `w i ∈ {0, 1}`. -/
  w_bin : ∀ i : Fin n, w i = 0 ∨ w i = 1

end Models

section EquivalenceAndExactness

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- Under `lic:c3` (`y i = ∑ g ∈ δ⁺(i), x g`), constraints `lic:c2` and `lic:c11` are
algebraically equivalent at every dart `e`. -/
theorem lic_c2_iff_lic_c11 {x : G.Dart → ℝ} {y : Fin n → ℝ}
    (hc3 : ∀ i : Fin n, y i = ∑ g ∈ outDarts G i, x g) (e : G.Dart) :
    ∑ g ∈ outDartsDart G e, x g ≤ 1 ↔ x e + x e.symm ≥ y e.fst + y e.snd - 1 := by
  rw [sum_outDartsDart_eq G x e, ← hc3 e.fst, ← hc3 e.snd]
  constructor <;> intro h <;> linarith

/-- `LIC` and `LIC2` have the exact same continuous LP relaxation feasible set. -/
theorem licRelaxFeasible_iff_lic2RelaxFeasible {x : G.Dart → ℝ} {y w u : Fin n → ℝ} :
    LICRelaxFeasible G x y w u ↔ LIC2RelaxFeasible G x y w u := by
  constructor
  · intro h
    exact
      { c1 := h.c1
        c11 := fun e ↦ (lic_c2_iff_lic_c11 h.c3 e).mp (h.c2 e)
        c3 := h.c3
        c4 := h.c4
        c5 := h.c5
        c6 := h.c6
        c7 := h.c7
        c8 := h.c8
        y_nonneg := h.y_nonneg
        u_nonneg := h.u_nonneg
        x_bounds := h.x_bounds
        w_bounds := h.w_bounds }
  · intro h
    exact
      { c1 := h.c1
        c2 := fun e ↦ (lic_c2_iff_lic_c11 h.c3 e).mpr (h.c11 e)
        c3 := h.c3
        c4 := h.c4
        c5 := h.c5
        c6 := h.c6
        c7 := h.c7
        c8 := h.c8
        y_nonneg := h.y_nonneg
        u_nonneg := h.u_nonneg
        x_bounds := h.x_bounds
        w_bounds := h.w_bounds }

/-- `LIC` and `LIC2` have the exact same MILP feasible set (`main.tex:169`). -/
theorem licFeasible_iff_lic2Feasible {x : G.Dart → ℝ} {y w u : Fin n → ℝ} :
    LICFeasible G x y w u ↔ LIC2Feasible G x y w u := by
  constructor
  · intro h
    exact ⟨licRelaxFeasible_iff_lic2RelaxFeasible.mp h.toLICRelaxFeasible, h.x_bin, h.w_bin⟩
  · intro h
    exact ⟨licRelaxFeasible_iff_lic2RelaxFeasible.mpr h.toLIC2RelaxFeasible, h.x_bin, h.w_bin⟩

/-- Every `LIC` feasible solution automatically has `y i ∈ {0, 1}`, even though `y` is only
constrained by `y i ≥ 0` (`main.tex:153`). -/
theorem LICFeasible.y_binary {x : G.Dart → ℝ} {y w u : Fin n → ℝ}
    (h : LICFeasible G x y w u) (i : Fin n) : y i = 0 ∨ y i = 1 := by
  classical
  have hcard : y i = (((outDarts G i).filter fun d ↦ x d = 1).card : ℝ) := by
    rw [h.c3 i]
    simpa using sum_bin_eq_card_filter (outDarts G i) x fun d _ ↦ h.x_bin d
  set k := ((outDarts G i).filter fun d ↦ x d = 1).card with hk_def
  by_cases hk0 : k = 0
  · left; rw [hcard, hk0]; norm_num
  · by_cases hk1 : k = 1
    · right; rw [hcard, hk1]; norm_num
    · exfalso
      have hge2 : 2 ≤ k := by omega
      have hne : ((outDarts G i).filter fun d ↦ x d = 1).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨e, he⟩ := hne
      obtain ⟨he_out, hxe⟩ := Finset.mem_filter.mp he
      have hfst : e.fst = i := (mem_outDarts G).mp he_out
      have hyj : 1 ≤ y e.snd := by
        rw [h.c4 e.snd]
        have hmem : e ∈ inDarts G e.snd := (mem_inDarts G).mpr rfl
        have hle : x e ≤ ∑ g ∈ inDarts G e.snd, x g :=
          Finset.single_le_sum (fun g _ ↦ (h.x_bounds g).1) hmem
        linarith
      have hc11 : x e + x e.symm ≥ y e.fst + y e.snd - 1 :=
        (lic_c2_iff_lic_c11 h.c3 e).mp (h.c2 e)
      have hc1 : x e + x e.symm ≤ 1 := h.c1 e
      have hyi : (2 : ℝ) ≤ y i := by
        rw [hcard]
        exact_mod_cast hge2
      rw [hfst] at hc11
      linarith

/-- Soundness of `LIC`: the selected vertex set `S = {i | y i = 1}` induces a cycle in `G`, the
objective `∑ i, y i` equals `S.card`, and the unique vertex `i*` with `w i* = 1` is the
minimum-index vertex of `S` (`main.tex:136–162`). -/
theorem LICFeasible.isInducedCycleVerts {x : G.Dart → ℝ} {y w u : Fin n → ℝ}
    (h : LICFeasible G x y w u) :
    let S : Finset (Fin n) := by classical exact Finset.univ.filter fun i ↦ y i = 1
    IsInducedCycleVerts G S ∧
      ∑ i : Fin n, y i = (S.card : ℝ) ∧
      ∃ iStar ∈ S, w iStar = 1 ∧ (∀ j, j ≠ iStar → w j = 0) ∧ ∀ j ∈ S, iStar ≤ j := by
  classical
  set S : Finset (Fin n) := Finset.univ.filter fun i ↦ y i = 1 with hS_def
  have hsum_y : ∑ i : Fin n, y i = (S.card : ℝ) := by
    simpa [hS_def] using sum_bin_eq_card_filter Finset.univ y fun i _ ↦ h.y_binary i
  -- Step 1: Unique vertex `iStar` with `w iStar = 1`, `iStar ∈ S`, and minimality of `iStar`.
  have hw_card : (Finset.univ.filter fun i : Fin n ↦ w i = 1).card = 1 := by
    have h1 : ∑ i : Fin n, w i = ((Finset.univ.filter fun i : Fin n ↦ w i = 1).card : ℝ) := by
      simpa using sum_bin_eq_card_filter Finset.univ w fun i _ ↦ h.w_bin i
    rw [h.c5] at h1
    exact_mod_cast h1.symm
  obtain ⟨iStar, hiStar_eq⟩ := Finset.card_eq_one.mp hw_card
  have hiStar_w : w iStar = 1 := by
    have : iStar ∈ Finset.univ.filter fun i : Fin n ↦ w i = 1 := by rw [hiStar_eq]; simp
    exact (Finset.mem_filter.mp this).2
  have hw_zero : ∀ j : Fin n, j ≠ iStar → w j = 0 := by
    intro j hj
    refine (h.w_bin j).resolve_right fun h1 ↦ hj ?_
    have : j ∈ Finset.univ.filter fun i : Fin n ↦ w i = 1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    rw [hiStar_eq, Finset.mem_singleton] at this
    exact this
  have hiStar_S : iStar ∈ S := by
    rw [hS_def, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hc6 := h.c6 iStar
    rcases h.y_binary iStar with h0 | h1
    · linarith
    · exact h1
  have hiStar_min : ∀ j ∈ S, iStar ≤ j := by
    intro j hj
    have hyj : y j = 1 := (Finset.mem_filter.mp hj).2
    have hc8 := h.c8 j
    have hsum_w : ∑ i : Fin n, ((i.val + 1 : ℕ) : ℝ) * w i = ((iStar.val + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_eq_single iStar]
      · rw [hiStar_w, mul_one]
      · intro b _ hb; rw [hw_zero b hb, mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [hsum_w, hyj] at hc8
    have hle : ((iStar.val + 1 : ℕ) : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) := by linarith
    have hnat : iStar.val + 1 ≤ j.val + 1 := by exact_mod_cast hle
    exact Fin.le_def.mpr (by omega)
  -- Step 2: Every `i ∈ S` has unique outgoing and incoming selected darts,
  -- whose endpoints lie in `S`.
  have hx_mem_S : ∀ d : G.Dart, x d = 1 → d.fst ∈ S ∧ d.snd ∈ S := by
    intro d hd
    have h1 : y d.fst = 1 := by
      have hle : x d ≤ ∑ g ∈ outDarts G d.fst, x g :=
        Finset.single_le_sum (fun g _ ↦ (h.x_bounds g).1) ((mem_outDarts G).mpr rfl)
      rw [← h.c3 d.fst] at hle
      exact (h.y_binary d.fst).resolve_left fun h0 ↦ by linarith
    have h2 : y d.snd = 1 := by
      have hle : x d ≤ ∑ g ∈ inDarts G d.snd, x g :=
        Finset.single_le_sum (fun g _ ↦ (h.x_bounds g).1) ((mem_inDarts G).mpr rfl)
      rw [← h.c4 d.snd] at hle
      exact (h.y_binary d.snd).resolve_left fun h0 ↦ by linarith
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
  have hex_out : ∀ i ∈ S, ∃! d : G.Dart, d.fst = i ∧ x d = 1 := by
    intro i hi
    have hyi : y i = 1 := (Finset.mem_filter.mp hi).2
    have hcard : ((outDarts G i).filter fun d ↦ x d = 1).card = 1 := by
      have hsum : ∑ d ∈ outDarts G i, x d = (((outDarts G i).filter fun d ↦ x d = 1).card : ℝ) := by
        simpa using sum_bin_eq_card_filter (outDarts G i) x fun d _ ↦ h.x_bin d
      rw [← h.c3 i, hyi] at hsum
      exact_mod_cast hsum.symm
    obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hcard
    refine ⟨d, ?_, ?_⟩
    · have : d ∈ (outDarts G i).filter fun d ↦ x d = 1 := by rw [hd_eq]; simp
      obtain ⟨hd1, hd2⟩ := Finset.mem_filter.mp this
      exact ⟨(mem_outDarts G).mp hd1, hd2⟩
    · intro d' ⟨hd'1, hd'2⟩
      have : d' ∈ (outDarts G i).filter fun d ↦ x d = 1 :=
        Finset.mem_filter.mpr ⟨(mem_outDarts G).mpr hd'1, hd'2⟩
      rw [hd_eq, Finset.mem_singleton] at this
      exact this
  have hex_in : ∀ i ∈ S, ∃! d : G.Dart, d.snd = i ∧ x d = 1 := by
    intro i hi
    have hyi : y i = 1 := (Finset.mem_filter.mp hi).2
    have hcard : ((inDarts G i).filter fun d ↦ x d = 1).card = 1 := by
      have hsum : ∑ d ∈ inDarts G i, x d = (((inDarts G i).filter fun d ↦ x d = 1).card : ℝ) := by
        simpa using sum_bin_eq_card_filter (inDarts G i) x fun d _ ↦ h.x_bin d
      rw [← h.c4 i, hyi] at hsum
      exact_mod_cast hsum.symm
    obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hcard
    refine ⟨d, ?_, ?_⟩
    · have : d ∈ (inDarts G i).filter fun d ↦ x d = 1 := by rw [hd_eq]; simp
      obtain ⟨hd1, hd2⟩ := Finset.mem_filter.mp this
      exact ⟨(mem_inDarts G).mp hd1, hd2⟩
    · intro d' ⟨hd'1, hd'2⟩
      have : d' ∈ (inDarts G i).filter fun d ↦ x d = 1 :=
        Finset.mem_filter.mpr ⟨(mem_inDarts G).mpr hd'1, hd'2⟩
      rw [hd_eq, Finset.mem_singleton] at this
      exact this
  -- Step 3: `G.induce S` is `2`-regular.
  have hreg : (G.induce (S : Set (Fin n))).IsRegularOfDegree 2 := by
    intro v
    have hvS : v.1 ∈ S := Finset.mem_coe.mp v.2
    obtain ⟨dOut, ⟨hdOut_fst, hdOut_x⟩, hdOut_uniq⟩ := hex_out v.1 hvS
    obtain ⟨dIn, ⟨hdIn_snd, hdIn_x⟩, hdIn_uniq⟩ := hex_in v.1 hvS
    let vNext : ↥(S : Set (Fin n)) :=
      ⟨dOut.snd, Finset.mem_coe.mpr (hx_mem_S dOut hdOut_x).2⟩
    let vPrev : ↥(S : Set (Fin n)) :=
      ⟨dIn.fst, Finset.mem_coe.mpr (hx_mem_S dIn hdIn_x).1⟩
    have hne : vNext ≠ vPrev := by
      intro hEq
      have hval : dOut.snd = dIn.fst := congrArg (fun z : ↥(S : Set (Fin n)) ↦ z.1) hEq
      have hsym : dIn = dOut.symm :=
        Dart.ext dIn dOut.symm (Prod.ext hval.symm (hdIn_snd.trans hdOut_fst.symm))
      have hc1 := h.c1 dOut
      rw [← hsym] at hc1
      linarith
    have hnbr_eq : (G.induce (S : Set (Fin n))).neighborFinset v = {vNext, vPrev} := by
      ext z
      rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hadj
        have hzS : z.1 ∈ S := Finset.mem_coe.mp z.2
        have hyv : y v.1 = 1 := (Finset.mem_filter.mp hvS).2
        have hyz : y z.1 = 1 := (Finset.mem_filter.mp hzS).2
        let e : G.Dart := ⟨(v.1, z.1), hadj⟩
        have hc11 : x e + x e.symm ≥ y v.1 + y z.1 - 1 :=
          (lic_c2_iff_lic_c11 h.c3 e).mp (h.c2 e)
        rcases h.x_bin e with h0 | h1
        · have hsym1 : x e.symm = 1 :=
            (h.x_bin e.symm).resolve_left fun h0' ↦ by linarith
          have heq : e.symm = dIn := hdIn_uniq e.symm ⟨rfl, hsym1⟩
          right
          apply Subtype.ext
          change z.1 = dIn.fst
          rw [← heq]; rfl
        · have heq : e = dOut := hdOut_uniq e ⟨rfl, h1⟩
          left
          apply Subtype.ext
          change z.1 = dOut.snd
          rw [← heq]
      · rintro (rfl | rfl)
        · change G.Adj v.1 dOut.snd
          rw [← hdOut_fst]; exact dOut.adj
        · change G.Adj v.1 dIn.fst
          rw [← hdIn_snd]; exact dIn.adj.symm
    rw [SimpleGraph.degree, hnbr_eq, Finset.card_pair hne]
  -- Step 4: `G.induce S` is connected via the MTZ constraint `c7`.
  let nextVert : ↥(S : Set (Fin n)) → ↥(S : Set (Fin n)) := fun v ↦
    let d := (hex_out v.1 (Finset.mem_coe.mp v.2)).choose
    ⟨d.snd, Finset.mem_coe.mpr (hx_mem_S d (hex_out v.1 (Finset.mem_coe.mp v.2)).choose_spec.1.2).2⟩
  have hnext_dart : ∀ v : ↥(S : Set (Fin n)),
      ∃ d : G.Dart, d.fst = v.1 ∧ d.snd = (nextVert v).1 ∧ x d = 1 := by
    intro v
    refine ⟨(hex_out v.1 (Finset.mem_coe.mp v.2)).choose,
      (hex_out v.1 (Finset.mem_coe.mp v.2)).choose_spec.1.1, rfl,
      (hex_out v.1 (Finset.mem_coe.mp v.2)).choose_spec.1.2⟩
  have hnext_inj : Function.Injective nextVert := by
    intro v₁ v₂ hEq
    obtain ⟨d₁, h1f, h1s, h1x⟩ := hnext_dart v₁
    obtain ⟨d₂, h2f, h2s, h2x⟩ := hnext_dart v₂
    have hsnd : d₁.snd = d₂.snd :=
      h1s.trans ((congrArg (fun z : ↥(S : Set (Fin n)) ↦ z.1) hEq).trans h2s.symm)
    obtain ⟨dIn, _, hdIn_uniq⟩ := hex_in d₂.snd (hx_mem_S d₂ h2x).2
    have h1eq := hdIn_uniq d₁ ⟨hsnd, h1x⟩
    have h2eq := hdIn_uniq d₂ ⟨rfl, h2x⟩
    exact Subtype.ext (h1f.symm.trans (by rw [h1eq, ← h2eq, h2f]))
  have hnext_adj : ∀ v : ↥(S : Set (Fin n)), (G.induce (S : Set (Fin n))).Adj v (nextVert v) := by
    intro v
    obtain ⟨d, hf, hs, _⟩ := hnext_dart v
    change G.Adj v.1 (nextVert v).1
    rw [← hf, ← hs]
    exact d.adj
  have hiter_reach : ∀ (v : ↥(S : Set (Fin n))) (k : ℕ),
      (G.induce (S : Set (Fin n))).Reachable v (nextVert^[k] v) := by
    intro v k
    induction k with
    | zero => exact Reachable.refl _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (hnext_adj _).reachable
  have hreach_star : ∀ v : ↥(S : Set (Fin n)),
      (G.induce (S : Set (Fin n))).Reachable v ⟨iStar, Finset.mem_coe.mpr hiStar_S⟩ := by
    intro v
    -- Since `S` is finite, the orbit of `v` under `nextVert` is periodic.
    have hnot_inj : ¬ Function.Injective (fun k : ℕ ↦ nextVert^[k] v) := fun hinj ↦ by
      have : Finite ℕ := Finite.of_injective _ hinj
      exact not_finite ℕ
    rw [Function.not_injective_iff] at hnot_inj
    obtain ⟨p, q, hpq_eq, hpq_ne⟩ := hnot_inj
    obtain ⟨m, hm_pos, hm_fix⟩ : ∃ m > 0, nextVert^[m] v = v := by
      rcases lt_or_gt_of_ne hpq_ne with hlt | hgt
      · refine ⟨q - p, by omega, ?_⟩
        apply hnext_inj.iterate p
        rw [← Function.iterate_add_apply, show p + (q - p) = q by omega]
        exact hpq_eq.symm
      · refine ⟨p - q, by omega, ?_⟩
        apply hnext_inj.iterate q
        rw [← Function.iterate_add_apply, show q + (p - q) = p by omega]
        exact hpq_eq
    by_cases hhit : ∃ k < m, (nextVert^[k] v).1 = iStar
    · obtain ⟨k, _, hk⟩ := hhit
      have : nextVert^[k] v = ⟨iStar, Finset.mem_coe.mpr hiStar_S⟩ := Subtype.ext hk
      rw [← this]
      exact hiter_reach v k
    · exfalso
      push Not at hhit
      have hu_inc : ∀ t ≤ m, u v.1 + (t : ℝ) ≤ u (nextVert^[t] v).1 := by
        intro t ht
        induction t with
        | zero => simp
        | succ t ih =>
          have hprev := ih (by omega)
          have hne_star : (nextVert^[t] v).1 ≠ iStar := hhit t (by omega)
          obtain ⟨d, hdf, hds, hdx⟩ := hnext_dart (nextVert^[t] v)
          have hc7 := h.c7 d
          rw [hdf, hds, hdx, hw_zero _ hne_star] at hc7
          rw [Function.iterate_succ_apply']
          push_cast
          linarith
      have hcontra := hu_inc m le_rfl
      rw [hm_fix] at hcontra
      have hm_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
      linarith
  have hconn : (G.induce (S : Set (Fin n))).Connected :=
    { preconnected := fun a b ↦ (hreach_star a).trans (hreach_star b).symm
      nonempty := ⟨⟨iStar, Finset.mem_coe.mpr hiStar_S⟩⟩ }
  exact ⟨isInducedCycleVerts_iff_connected_twoRegular.mpr ⟨hconn, hreg⟩, hsum_y,
    iStar, hiStar_S, hiStar_w, hw_zero, hiStar_min⟩

/-- Completeness of `LIC`: every induced cycle vertex set `S` in `G` yields a feasible solution of
`LIC` (and hence of `LIC2`) with objective value `S.card` (`main.tex:136–170`). -/
theorem exists_licFeasible_of_isInducedCycleVerts {S : Finset (Fin n)}
    (hS : IsInducedCycleVerts G S) :
    ∃ (x : G.Dart → ℝ) (y w u : Fin n → ℝ),
      LICFeasible G x y w u ∧
      (∀ i : Fin n, y i = if i ∈ S then 1 else 0) ∧
      ∑ i : Fin n, y i = (S.card : ℝ) := by
  classical
  obtain ⟨h3, ⟨e₀⟩⟩ := isInducedCycleVerts_iff.mp hS
  set m := S.card with hm_def
  have hm_le_n : m ≤ n := by
    simpa [hm_def] using Finset.card_le_univ S
  have : NeZero m := ⟨by omega⟩
  have h1val : (1 : Fin m).val = 1 := by
    rw [Fin.val_one' m, Nat.mod_eq_of_lt (by omega)]
  let iStar : Fin n := S.min' (Finset.card_pos.mp (by omega))
  have hiStar_S : iStar ∈ S := Finset.min'_mem S _
  let kStar : Fin m := e₀.symm ⟨iStar, Finset.mem_coe.mpr hiStar_S⟩
  let lastIdx : Fin m := ⟨m - 1, by omega⟩
  let shift : Fin m := kStar - lastIdx
  -- Rotate `e₀` by `shift` so `e lastIdx = iStar`.
  let rotEquiv : Fin m ≃ Fin m := Equiv.addRight shift
  let e : cycleGraph m ≃g G.induce (S : Set (Fin n)) :=
    { toEquiv := rotEquiv.trans e₀.toEquiv
      map_rel_iff' := by
        intro a b
        change (G.induce (S : Set (Fin n))).Adj (e₀ (a + shift)) (e₀ (b + shift)) ↔
          (cycleGraph m).Adj a b
        rw [e₀.map_adj_iff, cycleGraph_adj', cycleGraph_adj']
        have h1 : (a + shift) - (b + shift) = a - b := by abel
        have h2 : (b + shift) - (a + shift) = b - a := by abel
        rw [h1, h2] }
  have he_last : (e lastIdx).1 = iStar := by
    have : lastIdx + shift = kStar := by dsimp [shift]; abel
    change (e₀ (lastIdx + shift)).1 = iStar
    rw [this]
    change (e₀ (e₀.symm ⟨iStar, Finset.mem_coe.mpr hiStar_S⟩)).1 = iStar
    simp
  have hadj_step : ∀ k : Fin m, G.Adj (e k).1 (e (k + 1)).1 := by
    intro k
    change (G.induce (S : Set (Fin n))).Adj (e k) (e (k + 1))
    rw [e.map_adj_iff, cycleGraph_adj']
    right
    rw [add_sub_cancel_left, h1val]
  let dartOfIdx : Fin m → G.Dart := fun k ↦ ⟨((e k).1, (e (k + 1)).1), hadj_step k⟩
  have hdart_inj : Function.Injective dartOfIdx := by
    intro a b hab
    have hfst : (e a).1 = (e b).1 := congrArg (fun d : G.Dart ↦ d.fst) hab
    exact e.injective (Subtype.ext hfst)
  let x : G.Dart → ℝ := fun d ↦ if ∃ k : Fin m, dartOfIdx k = d then 1 else 0
  let y : Fin n → ℝ := fun i ↦ if i ∈ S then 1 else 0
  let w : Fin n → ℝ := fun i ↦ if i = iStar then 1 else 0
  let u : Fin n → ℝ := fun i ↦
    if hi : i ∈ S then ((e.symm ⟨i, Finset.mem_coe.mpr hi⟩).val : ℝ) else 0
  have hx_bin : ∀ d, x d = 0 ∨ x d = 1 := fun d ↦ by
    dsimp [x]; split_ifs <;> simp
  have hw_bin : ∀ i, w i = 0 ∨ w i = 1 := fun i ↦ by
    dsimp [w]; split_ifs <;> simp
  have hsum_y : ∑ i : Fin n, y i = (S.card : ℝ) := by
    simp [y]
  -- Prove `LIC2Feasible` first, then convert to `LICFeasible` via `licFeasible_iff_lic2Feasible`.
  have hlic2 : LIC2Feasible G x y w u := by
    refine ⟨{
      c1 := fun d ↦ ?_
      c11 := fun d ↦ ?_
      c3 := fun i ↦ ?_
      c4 := fun i ↦ ?_
      c5 := ?_
      c6 := fun i ↦ ?_
      c7 := fun d ↦ ?_
      c8 := fun j ↦ ?_
      y_nonneg := fun i ↦ by dsimp [y]; split_ifs <;> norm_num
      u_nonneg := fun i ↦ by dsimp [u]; split_ifs <;> positivity
      x_bounds := fun d ↦ by rcases hx_bin d with h | h <;> rw [h] <;> norm_num
      w_bounds := fun i ↦ by rcases hw_bin i with h | h <;> rw [h] <;> norm_num
    }, hx_bin, hw_bin⟩
    · -- `c1`: `x d + x d.symm ≤ 1`
      by_contra hgt
      push Not at hgt
      have h1 : x d = 1 := (hx_bin d).resolve_left fun h0 ↦ by
        rcases hx_bin d.symm with h0' | h1' <;> linarith
      have h2 : x d.symm = 1 := (hx_bin d.symm).resolve_left fun h0 ↦ by linarith
      have hd1 : ∃ k : Fin m, dartOfIdx k = d := by
        dsimp [x] at h1
        split_ifs at h1 with hk
        · exact hk
        · norm_num at h1
      have hd2 : ∃ k : Fin m, dartOfIdx k = d.symm := by
        dsimp [x] at h2
        split_ifs at h2 with hk
        · exact hk
        · norm_num at h2
      obtain ⟨k₁, hk₁⟩ := hd1
      obtain ⟨k₂, hk₂⟩ := hd2
      have hfeq : e k₂ = e (k₁ + 1) := Subtype.ext (by
        calc (e k₂).1 = (dartOfIdx k₂).fst := rfl
          _ = d.symm.fst := by rw [hk₂]
          _ = d.snd := rfl
          _ = (dartOfIdx k₁).snd := by rw [← hk₁]
          _ = (e (k₁ + 1)).1 := rfl)
      have hseq : e (k₂ + 1) = e k₁ := Subtype.ext (by
        calc (e (k₂ + 1)).1 = (dartOfIdx k₂).snd := rfl
          _ = d.symm.snd := by rw [hk₂]
          _ = d.fst := rfl
          _ = (dartOfIdx k₁).fst := by rw [← hk₁]
          _ = (e k₁).1 := rfl)
      have hk2_eq : k₂ = k₁ + 1 := e.injective hfeq
      have hk1_eq : k₂ + 1 = k₁ := e.injective hseq
      have htwo : (1 : Fin m) + 1 = 0 := by
        have h : k₁ + ((1 : Fin m) + 1) = k₁ := by rw [← add_assoc, ← hk2_eq, hk1_eq]
        simpa using congrArg (· - k₁) h
      have h2val : ((1 : Fin m) + 1).val = 2 := by
        rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
      have : ((1 : Fin m) + 1).val = 0 := congrArg Fin.val htwo
      omega
    · -- `c11`: `x d + x d.symm ≥ y d.fst + y d.snd - 1`
      dsimp [y]
      split_ifs with hf hs
      · have hadj : (G.induce (S : Set (Fin n))).Adj
            ⟨d.fst, Finset.mem_coe.mpr hf⟩ ⟨d.snd, Finset.mem_coe.mpr hs⟩ := d.adj
        let a := e.symm ⟨d.fst, Finset.mem_coe.mpr hf⟩
        let b := e.symm ⟨d.snd, Finset.mem_coe.mpr hs⟩
        have hab : (cycleGraph m).Adj a b := by
          rw [← e.map_adj_iff]
          simp [a, b]
        rw [cycleGraph_adj'] at hab
        rcases hab with h1 | h2
        · have hb : a = b + 1 := by
            have hsub1 : a - b = 1 := Fin.ext (h1.trans h1val.symm)
            rw [← hsub1]; abel
          have hsym_eq : dartOfIdx b = d.symm := by
            apply Dart.ext
            apply Prod.ext
            · change (e b).1 = d.snd
              simp [b]
            · change (e (b + 1)).1 = d.fst
              rw [← hb]; simp [a]
          have hxs : x d.symm = 1 := by
            simp [x, show ∃ k : Fin m, dartOfIdx k = d.symm from ⟨b, hsym_eq⟩]
          have hxd0 : 0 ≤ x d := by dsimp [x]; split_ifs <;> norm_num
          linarith
        · have hb : b = a + 1 := by
            have hsub1 : b - a = 1 := Fin.ext (h2.trans h1val.symm)
            rw [← hsub1]; abel
          have hd_eq : dartOfIdx a = d := by
            apply Dart.ext
            apply Prod.ext
            · change (e a).1 = d.fst
              simp [a]
            · change (e (a + 1)).1 = d.snd
              rw [← hb]; simp [b]
          have hxd : x d = 1 := by
            simp [x, show ∃ k : Fin m, dartOfIdx k = d from ⟨a, hd_eq⟩]
          have hxs0 : 0 ≤ x d.symm := by dsimp [x]; split_ifs <;> norm_num
          linarith
      · rcases hx_bin d with h0 | h1 <;> rcases hx_bin d.symm with h0' | h1' <;> linarith
      · rcases hx_bin d with h0 | h1 <;> rcases hx_bin d.symm with h0' | h1' <;> linarith
      · rcases hx_bin d with h0 | h1 <;> rcases hx_bin d.symm with h0' | h1' <;> linarith
    · -- `c3`: `y i = ∑ g ∈ outDarts G i, x g`
      by_cases hi : i ∈ S
      · simp only [y, hi, ↓reduceIte]
        let a := e.symm ⟨i, Finset.mem_coe.mpr hi⟩
        have hmem : dartOfIdx a ∈ outDarts G i := by
          rw [mem_outDarts]; change (e a).1 = i; simp [a]
        symm
        rw [Finset.sum_eq_single (dartOfIdx a)]
        · simp [x]
        · intro d hd hne
          have hno : ¬ ∃ k : Fin m, dartOfIdx k = d := by
            rintro ⟨k, rfl⟩
            apply hne
            have hka : k = a := by
              apply e.injective
              apply Subtype.ext
              have hfst : (e k).1 = i := (mem_outDarts G).mp hd
              simpa [a] using hfst
            rw [hka]
          simp [x, hno]
        · intro hnot; exact (hnot hmem).elim
      · simp only [y, hi, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        have hno : ¬ ∃ k : Fin m, dartOfIdx k = d := by
          rintro ⟨k, rfl⟩
          have hfst : (e k).1 = i := (mem_outDarts G).mp hd
          exact hi (hfst ▸ Finset.mem_coe.mp (e k).2)
        simp [x, hno]
    · -- `c4`: `y i = ∑ g ∈ inDarts G i, x g`
      by_cases hi : i ∈ S
      · simp only [y, hi, ↓reduceIte]
        let a := e.symm ⟨i, Finset.mem_coe.mpr hi⟩
        have hmem : dartOfIdx (a - 1) ∈ inDarts G i := by
          rw [mem_inDarts]; change (e (a - 1 + 1)).1 = i; simp [a]
        symm
        rw [Finset.sum_eq_single (dartOfIdx (a - 1))]
        · simp [x]
        · intro d hd hne
          have hno : ¬ ∃ k : Fin m, dartOfIdx k = d := by
            rintro ⟨k, rfl⟩
            apply hne
            have hka : k + 1 = a := by
              apply e.injective
              apply Subtype.ext
              have hsnd : (e (k + 1)).1 = i := (mem_inDarts G).mp hd
              simpa [a] using hsnd
            have hk : k = a - 1 := by rw [← hka]; abel
            rw [hk]
          simp [x, hno]
        · intro hnot; exact (hnot hmem).elim
      · simp only [y, hi, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        have hno : ¬ ∃ k : Fin m, dartOfIdx k = d := by
          rintro ⟨k, rfl⟩
          have hsnd : (e (k + 1)).1 = i := (mem_inDarts G).mp hd
          exact hi (hsnd ▸ Finset.mem_coe.mp (e (k + 1)).2)
        simp [x, hno]
    · -- `c5`: `∑ i, w i = 1`
      simp [w]
    · -- `c6`: `w i ≤ y i`
      dsimp [w, y]
      split_ifs with h1 h2
      · linarith
      · subst h1; exact (h2 hiStar_S).elim
      · linarith
      · linarith
    · -- `c7`: MTZ inequality
      have hu_le : ∀ i : Fin n, u i ≤ (n : ℝ) - 1 := by
        intro i
        dsimp [u]
        split_ifs with hi
        · have hlt : (e.symm ⟨i, Finset.mem_coe.mpr hi⟩).val < m := (e.symm _).isLt
          have : ((e.symm ⟨i, Finset.mem_coe.mpr hi⟩).val : ℝ) ≤ (m : ℝ) - 1 := by
            have hle : (e.symm ⟨i, Finset.mem_coe.mpr hi⟩).val + 1 ≤ m := hlt
            have hleR : ((e.symm ⟨i, Finset.mem_coe.mpr hi⟩).val : ℝ) + 1 ≤ (m : ℝ) := by
              exact_mod_cast hle
            linarith
          have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_le_n
          linarith
        · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
            have : 1 ≤ n := by omega
            exact_mod_cast this
          linarith
      by_cases hx1 : ∃ k : Fin m, dartOfIdx k = d
      · obtain ⟨k, rfl⟩ := hx1
        have hxd : x (dartOfIdx k) = 1 := by simp [x]
        have hu1 : u (dartOfIdx k).fst = (k.val : ℝ) := by
          have hkS : (e k).1 ∈ S := Finset.mem_coe.mp (e k).2
          dsimp [u, dartOfIdx]
          simp only [hkS, ↓reduceIte, e.symm_apply_apply]
        have hu2 : u (dartOfIdx k).snd = ((k + 1).val : ℝ) := by
          have hk1S : (e (k + 1)).1 ∈ S := Finset.mem_coe.mp (e (k + 1)).2
          dsimp [u, dartOfIdx]
          simp only [hk1S, ↓reduceIte, e.symm_apply_apply]
        rw [hxd, hu1, hu2]
        by_cases hlast : k.val + 1 = m
        · have hk_last : k = lastIdx := Fin.ext (by dsimp [lastIdx]; omega)
          have hfst_star : (dartOfIdx k).fst = iStar := by
            change (e k).1 = iStar; rw [hk_last, he_last]
          have hw1 : w (dartOfIdx k).fst = 1 := by simp [w, hfst_star]
          have hk1_zero : (k + 1).val = 0 := by
            rw [Fin.val_add, h1val, hlast, Nat.mod_self]
          rw [hw1, hk1_zero]
          have hkle : (k.val : ℝ) ≤ (n : ℝ) - 1 := by
            have : k.val + 1 ≤ n := by omega
            have hR : (k.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
            linarith
          push_cast
          linarith
        · have hk1 : (k + 1).val = k.val + 1 := by
            rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
          have hw0 : 0 ≤ w (dartOfIdx k).fst := by dsimp [w]; split_ifs <;> norm_num
          have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
          rw [hk1]
          push_cast
          nlinarith
      · have hxd : x d = 0 := by simp [x, hx1]
        have hu1 := hu_le d.fst
        have hu2 : 0 ≤ u d.snd := by dsimp [u]; split_ifs <;> positivity
        have hw0 : 0 ≤ w d.fst := by dsimp [w]; split_ifs <;> norm_num
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
        rw [hxd]
        nlinarith
    · -- `c8`: symmetry breaking
      have hsum_w : ∑ i : Fin n, ((i.val + 1 : ℕ) : ℝ) * w i = ((iStar.val + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_eq_single iStar]
        · dsimp [w]; simp
        · intro b _ hb; simp [w, hb]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      rw [hsum_w]
      dsimp [y]
      split_ifs with hj
      · have hle : iStar ≤ j := Finset.min'_le S j hj
        have hnat : iStar.val + 1 ≤ j.val + 1 := by
          have := Fin.le_def.mp hle; omega
        have hR : ((iStar.val + 1 : ℕ) : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      · have hnat : iStar.val + 1 ≤ n := iStar.isLt
        have hR : ((iStar.val + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
        linarith
  exact ⟨x, y, w, u, licFeasible_iff_lic2Feasible.mpr hlic2, fun _ ↦ rfl, hsum_y⟩

/-- Exactness of the `LIC` model (`main.tex:136–162`):
1. `LIC` is feasible iff `G` has an induced cycle (`0 < longestInducedCycleLen G`);
2. Every `LIC` feasible solution has objective `∑ i, y i ≤ longestInducedCycleLen G`;
3. When `0 < longestInducedCycleLen G`, there exists a `LIC` feasible solution attaining
   `∑ i, y i = longestInducedCycleLen G`. -/
theorem lic_exact_opt :
    ((∃ x y w u, LICFeasible G x y w u) ↔ 0 < longestInducedCycleLen G) ∧
    (∀ x y w u, LICFeasible G x y w u → ∑ i : Fin n, y i ≤ (longestInducedCycleLen G : ℝ)) ∧
    (0 < longestInducedCycleLen G →
      ∃ x y w u, LICFeasible G x y w u ∧ ∑ i : Fin n, y i = (longestInducedCycleLen G : ℝ)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨x, y, w, u, h⟩
    obtain ⟨hS, _, _⟩ := h.isInducedCycleVerts
    have hle := card_le_longestInducedCycleLen hS
    have h3 := hS.three_le_card
    omega
  · intro hpos
    obtain ⟨S, hS, _⟩ := exists_isInducedCycleVerts_of_pos hpos
    obtain ⟨x, y, w, u, hfeas, _, _⟩ := exists_licFeasible_of_isInducedCycleVerts hS
    exact ⟨x, y, w, u, hfeas⟩
  · intro x y w u h
    obtain ⟨hS, hsum, _⟩ := h.isInducedCycleVerts
    rw [hsum]
    exact_mod_cast card_le_longestInducedCycleLen hS
  · intro hpos
    obtain ⟨S, hS, hScard⟩ := exists_isInducedCycleVerts_of_pos hpos
    obtain ⟨x, y, w, u, hfeas, _, hsum⟩ := exists_licFeasible_of_isInducedCycleVerts hS
    exact ⟨x, y, w, u, hfeas, by rw [hsum, hScard]⟩

/-- Exactness of the `LIC2` model (`main.tex:165–170`). -/
theorem lic2_exact_opt :
    ((∃ x y w u, LIC2Feasible G x y w u) ↔ 0 < longestInducedCycleLen G) ∧
    (∀ x y w u, LIC2Feasible G x y w u → ∑ i : Fin n, y i ≤ (longestInducedCycleLen G : ℝ)) ∧
    (0 < longestInducedCycleLen G →
      ∃ x y w u, LIC2Feasible G x y w u ∧ ∑ i : Fin n, y i = (longestInducedCycleLen G : ℝ)) := by
  obtain ⟨h1, h2, h3⟩ := lic_exact_opt (G := G)
  refine ⟨?_, ?_, ?_⟩
  · simpa [licFeasible_iff_lic2Feasible] using h1
  · intro x y w u h
    exact h2 x y w u (licFeasible_iff_lic2Feasible.mpr h)
  · intro hpos
    obtain ⟨x, y, w, u, hfeas, hopt⟩ := h3 hpos
    exact ⟨x, y, w, u, licFeasible_iff_lic2Feasible.mp hfeas, hopt⟩

/-- Non-degenerate joint-hypothesis witness for `LIC` and `LIC2` on `cycleGraph 5`. -/
theorem lic_nonvacuity_cycleGraph_five :
    ∃ x y w u, LICFeasible (cycleGraph 5) x y w u ∧
      LIC2Feasible (cycleGraph 5) x y w u ∧
      ∑ i : Fin 5, y i = 5 := by
  have hS : IsInducedCycleVerts (cycleGraph 5) Finset.univ := by
    rw [isInducedCycleVerts_iff]
    refine ⟨by decide, ⟨?_⟩⟩
    have hcard : (Finset.univ : Finset (Fin 5)).card = 5 := Fintype.card_fin 5
    rw [hcard, Finset.coe_univ]
    exact (SimpleGraph.induceUnivIso (cycleGraph 5)).symm
  obtain ⟨x, y, w, u, hfeas, _, hsum⟩ := exists_licFeasible_of_isInducedCycleVerts hS
  refine ⟨x, y, w, u, hfeas, licFeasible_iff_lic2Feasible.mp hfeas, ?_⟩
  simpa using hsum

end EquivalenceAndExactness

end Papers.arxiv_2311_15899
