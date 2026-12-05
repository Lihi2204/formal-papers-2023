module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiongzhi Zheng, Mingming Jin, Kun He, "Two
   New Upper Bounds for the Maximum k-plex Problem", arXiv:2301.07300,
   https://arxiv.org/abs/2301.07300. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07300.RelaxPUB

import Mathlib.Data.Fin.Basic

/-!
# Worked Examples, Complementarity Separation, and Non-Vacuity Witnesses

This module formalizes the illustrative examples from Section 3.3 (`fig-bound`,
`main.tex:428-439`) and Section 4.2 (`fig-complementary`, `main.tex:534-552`) of Jiongzhi
Zheng, Mingming Jin, and Kun He, *Two New Upper Bounds for the Maximum $k$-plex Problem*
(`arXiv:2301.07300`), together with intended-domain joint non-vacuity witnesses for the main
theorems.

## Main definitions

* `Papers.arxiv_2301_07300.fig1Graph`, `fig1S`, `fig1C`: 12-vertex graph realizing the
  4-plex illustration of Section 3.3 (`main.tex:428-439`).
* `Papers.arxiv_2301_07300.compGraphGCB`: 6-vertex graph realizing the "GCB prevails"
  complementarity example of Section 4.2 (`main.tex:548-550`).
* `Papers.arxiv_2301_07300.compGraphPUB`: 6-vertex graph realizing the "PUB prevails"
  complementarity example of Section 4.2 (`main.tex:550-551`).

## Main results

* `Papers.arxiv_2301_07300.fig1_bound_chain`: reproduces the exact Section 3.3 progression
  $\mathrm{RelaxGCB} = |S| + 3 < |S| + 4 < \mathrm{TISUB} = |S| + 6 < \mathrm{GCB} = |S| + 8$.
* `Papers.arxiv_2301_07300.compGraphGCB_bounds` and
  `Papers.arxiv_2301_07300.compGraphPUB_bounds`: reproduces both Section 4.2 complementarity
  examples (`GCB = 4 < 6 = PUB` and `PUB = 3 < 6 = GCB`), with `SelectUB` achieving the
  tighter bound on each.
* `Papers.arxiv_2301_07300.exists_gcb_pub_complementarity`: strict mutual complementarity
  between GCB and DisePUB.
* `Papers.arxiv_2301_07300.joint_nonvacuity_witness`: non-degenerate intended-domain joint
  inhabitation of the main definitions, lemmas, and algorithm soundness theorems.
-/

public section

namespace Papers.arxiv_2301_07300

/-! ### Section 3.3: An Example for Illustration (`main.tex:428-439`) -/

/-- Symmetric adjacency relation for the 12-vertex Section 3.3 illustration graph
(`main.tex:428-439`): vertices `0..3` form the 4-plex `S` ($K_4$), and vertices `4..11`
correspond to candidate vertices $v_1, \dots, v_8$ with $\delta_4^-(S, v_i)$ equal to
$(4, 3, 3, 1, 1, 2, 2, 2)$. -/
@[expose] def fig1Adj (u v : Fin 12) : Bool :=
  let a := min u.1 v.1
  let b := max u.1 v.1
  if a = b then false
  else if b < 4 then true
  else if a < 4 then
    match b with
    | 4 => true
    | 5 => a < 3
    | 6 => a < 3
    | 7 => a < 1
    | 8 => a < 1
    | 9 => a < 2
    | 10 => a < 2
    | 11 => a < 2
    | _ => false
  else
    (a == 4 && b == 9) || (a == 4 && b == 10) ||
    (a == 5 && b == 7) || (a == 5 && b == 8) ||
    (a == 6 && b == 7) || (a == 6 && b == 8) || (a == 6 && b == 11) ||
    (a == 9 && b == 10)

/-- The 12-vertex simple graph for Section 3.3 (`main.tex:428-439`). -/
@[expose] def fig1Graph : SimpleGraph (Fin 12) where
  Adj u v := fig1Adj u v = true
  symm := ⟨fun u v h ↦ by simpa [fig1Adj, min_comm, max_comm] using h⟩
  loopless := ⟨fun u h ↦ by simp [fig1Adj] at h⟩

/-- Decidable adjacency instance for `fig1Graph`. -/
instance instDecidableRelFig1GraphAdj : DecidableRel fig1Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (fig1Adj u v = true))

/-- The 4-plex `S = {0, 1, 2, 3}` in `fig1Graph`. -/
@[expose] def fig1S : Finset (Fin 12) := {0, 1, 2, 3}

/-- Ordered candidate list `C = [v₁, ..., v₈] = [4, ..., 11]` in `fig1Graph`. -/
@[expose] def fig1C : List (Fin 12) := [4, 5, 6, 7, 8, 9, 10, 11]

/-- `fig1S` is a 4-plex in `fig1Graph`. -/
theorem fig1S_isKPlex : IsKPlex fig1Graph 4 fig1S := by
  rw [isKPlex_iff]
  intro v hv
  rw [← deltaComp_eq_delta]
  revert v hv
  decide

/-- `fig1C.toFinset` is a valid candidate set for `fig1S` in `fig1Graph`. -/
theorem fig1C_isValidCandidateSet : IsValidCandidateSet fig1Graph 4 fig1S fig1C.toFinset := by
  rw [isValidCandidateSet_iff]
  refine ⟨by decide, ?_⟩
  intro P _ _ v _
  fin_cases v <;> simp [fig1S, fig1C]

/-- Exact greedy GCB value on `fig1Graph`: $|S| + 3 + 4 + 1 = |S| + 8 = 12$
(`main.tex:433`). -/
theorem fig1_greedyGCB : greedyGCB fig1Graph 4 fig1S fig1C = 12 := by
  rw [greedyGCB_eq_card_add]
  have h1 : greedyMaxIndepSet fig1Graph fig1C = {4, 5, 6} := by decide
  have h2 : fig1C.filter (fun v ↦ decide (v ∉ ({4, 5, 6} : Finset (Fin 12)))) =
      [7, 8, 9, 10, 11] := by decide
  have h3 : greedyMaxIndepSet fig1Graph [7, 8, 9, 10, 11] = {7, 8, 9, 11} := by decide
  have h4 : ([7, 8, 9, 10, 11] : List (Fin 12)).filter
      (fun v ↦ decide (v ∉ ({7, 8, 9, 11} : Finset (Fin 12)))) = [10] := by decide
  have h5 : greedyMaxIndepSet fig1Graph [10] = {10} := by decide
  have h6 : ([10] : List (Fin 12)).filter
      (fun v ↦ decide (v ∉ ({10} : Finset (Fin 12)))) = [] := by decide
  have hS : fig1S.card = 4 := by decide
  rw [hS, fig1C, greedyGCBAux_cons, show ([4, 5, 6, 7, 8, 9, 10, 11] : List (Fin 12)) = fig1C
    from rfl, h1, h2, greedyGCBAux_cons, h3, h4, greedyGCBAux_cons, h5, h6, greedyGCBAux_nil]
  decide

/-- Exact greedy TISUB value on `fig1Graph`: $|S| + 3 + 2 + 1 = |S| + 6 = 10$
(`main.tex:433`). -/
theorem fig1_greedyTISUB : greedyTISUB fig1Graph 4 fig1S fig1C = 10 := by
  rw [greedyTISUB_eq_card_add]
  have h1 : greedyMaxIndepSet fig1Graph fig1C = {4, 5, 6} := by decide
  have h2 : fig1C.filter (fun v ↦ decide (v ∉ ({4, 5, 6} : Finset (Fin 12)))) =
      [7, 8, 9, 10, 11] := by decide
  have h3 : greedyMaxIndepSet fig1Graph [7, 8, 9, 10, 11] = {7, 8, 9, 11} := by decide
  have h4 : ([7, 8, 9, 10, 11] : List (Fin 12)).filter
      (fun v ↦ decide (v ∉ ({7, 8, 9, 11} : Finset (Fin 12)))) = [10] := by decide
  have h5 : greedyMaxIndepSet fig1Graph [10] = {10} := by decide
  have h6 : ([10] : List (Fin 12)).filter
      (fun v ↦ decide (v ∉ ({10} : Finset (Fin 12)))) = [] := by decide
  have hS : fig1S.card = 4 := by decide
  rw [hS, fig1C, greedyTISUBAux_cons, show ([4, 5, 6, 7, 8, 9, 10, 11] : List (Fin 12)) = fig1C
    from rfl, h1, h2, greedyTISUBAux_cons, h3, h4, greedyTISUBAux_cons, h5, h6, greedyTISUBAux_nil]
  decide

/-- Intermediate Rule 1 stage on `fig1Graph` (`main.tex:436`): Rule 1 expands
$I_1 = \{v_1, v_2, v_3\}$ to $I_5 = \{v_1, v_2, v_3, v_6, v_7\}$ with bound $3$ and leaves
$I_6 = \{v_4, v_5, v_8\}$ with $\mathrm{TISUB}(I_6, S) = 1$, giving $|S| + 3 + 1 = 8$. -/
theorem fig1_rule1_stage :
    let I₀ := greedyMaxIndepSet fig1Graph fig1C
    let ub := tisubComp fig1Graph 4 fig1S I₀
    let I₅ := (tryColorRule1 fig1Graph ub fig1C I₀ (looseVertices fig1Graph 4 fig1S ub I₀)).1
    let I₆ := fig1C.toFinset \ I₅
    I₅ = {4, 5, 6, 9, 10} ∧ I₆ = {7, 8, 11} ∧
      fig1S.card + ub + tisubComp fig1Graph 4 fig1S I₆ = 8 := by
  dsimp only
  have hI₀ : greedyMaxIndepSet fig1Graph fig1C = {4, 5, 6} := by decide
  have hub : tisubComp fig1Graph 4 fig1S {4, 5, 6} = 3 := by decide
  have hLC₀ : looseVertices fig1Graph 4 fig1S 3 {4, 5, 6} = {4} := by decide
  have hI₅ : (tryColorRule1 fig1Graph 3 fig1C {4, 5, 6} {4}).1 = {4, 5, 6, 9, 10} := by decide
  have hI₆ : fig1C.toFinset \ ({4, 5, 6, 9, 10} : Finset (Fin 12)) = {7, 8, 11} := by decide
  have hsum : fig1S.card + 3 + tisubComp fig1Graph 4 fig1S {7, 8, 11} = 8 := by decide
  rw [hI₀, hub, hLC₀, hI₅, hI₆]
  exact ⟨rfl, rfl, hsum⟩

/-- Exact RelaxGCB (`relaxColoring`) value on `fig1Graph`: Rule 2 absorbs $I_6$ into $I_5$ in a
single `TryColor` pass, giving $|S| + 3 = 7$ (`main.tex:438`). -/
theorem fig1_relaxColoring : relaxColoring fig1Graph 4 fig1S fig1C = 7 := by
  rw [relaxColoring_eq_card_add]
  have hS : fig1S.card = 4 := by decide
  have hI₀ : greedyMaxIndepSet fig1Graph fig1C = {4, 5, 6} := by decide
  have hub : tisubComp fig1Graph 4 fig1S {4, 5, 6} = 3 := by decide
  have hLC₀ : looseVertices fig1Graph 4 fig1S 3 {4, 5, 6} = {4} := by decide
  have hI₁ : (tryColorRule1 fig1Graph 3 fig1C {4, 5, 6} {4}).1 = {4, 5, 6, 9, 10} := by decide
  have hI₂ : tryColorRule2 fig1Graph 4 fig1S 3 fig1C {4, 5, 6, 9, 10} = fig1C.toFinset := by decide
  have htc : tryColor fig1Graph 4 fig1S fig1C = (fig1C.toFinset, 3) := by
    rw [tryColor_eq]
    dsimp only
    rw [hI₀, hub, hLC₀, hI₁, hI₂]
  have hfilt : fig1C.filter (fun v ↦ decide (v ∉ fig1C.toFinset)) = [] := by decide
  rw [hS, fig1C, relaxColoringAux_cons, show ([4, 5, 6, 7, 8, 9, 10, 11] : List (Fin 12)) = fig1C
    from rfl, htc]
  dsimp only
  rw [hfilt, relaxColoringAux_nil]

/-- Complete strict inequality chain of Section 3.3 (`main.tex:428-439`):
$\omega_4(G, S) \le \mathrm{RelaxGCB} = 7 < 8 < \mathrm{TISUB} = 10 < \mathrm{GCB} = 12$. -/
theorem fig1_bound_chain :
    omegaK fig1Graph 4 fig1S ≤ relaxColoring fig1Graph 4 fig1S fig1C ∧
      relaxColoring fig1Graph 4 fig1S fig1C < greedyTISUB fig1Graph 4 fig1S fig1C ∧
      greedyTISUB fig1Graph 4 fig1S fig1C < greedyGCB fig1Graph 4 fig1S fig1C := by
  refine ⟨omegaK_le_relaxColoring fig1Graph 4 fig1C_isValidCandidateSet, ?_, ?_⟩
  · rw [fig1_relaxColoring, fig1_greedyTISUB]
    omega
  · rw [fig1_greedyTISUB, fig1_greedyGCB]
    omega

/-! ### Section 4.2: Complementarity of GCB and PUB (`main.tex:534-552`) -/

/-- Adjacency for Figure 2(a) (`Complementary1`, `main.tex:548-550`):
$k = 2$, $S = \{0\}$, $C = \{1,2,3,4,5\}$, all of $C$ adjacent to $0$, and vertex $4$ adjacent
to $1, 2, 3, 5$ inside $C$. -/
@[expose] def compGCBAdj (u v : Fin 6) : Bool :=
  let a := min u.1 v.1
  let b := max u.1 v.1
  if a = b then false
  else if a = 0 then true
  else a == 4 || b == 4

/-- The 6-vertex simple graph where GCB strictly beats PUB (`Complementary1`). -/
@[expose] def compGraphGCB : SimpleGraph (Fin 6) where
  Adj u v := compGCBAdj u v = true
  symm := ⟨fun u v h ↦ by simpa [compGCBAdj, min_comm, max_comm] using h⟩
  loopless := ⟨fun u h ↦ by simp [compGCBAdj] at h⟩

/-- Decidable adjacency instance for `compGraphGCB`. -/
instance instDecidableRelCompGraphGCBAdj : DecidableRel compGraphGCB.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (compGCBAdj u v = true))

/-- Adjacency for Figure 2(b) (`Complementary2`, `main.tex:550-551`):
$k = 2$, $S = \{0\}$, $C = \{1,2,3,4,5\}$, only vertex $1 \in C$ is adjacent to $0$, and $C$
is the complete tripartite graph on $\{1,5\}$, $\{2,3\}$, $\{4\}$. -/
@[expose] def compPUBAdj (u v : Fin 6) : Bool :=
  let a := min u.1 v.1
  let b := max u.1 v.1
  if a = b then false
  else if a = 0 then b == 1
  else
    let part : ℕ → ℕ := fun x ↦
      if x == 1 || x == 5 then 0 else if x == 2 || x == 3 then 1 else 2
    part a != part b

/-- The 6-vertex simple graph where PUB strictly beats GCB (`Complementary2`). -/
@[expose] def compGraphPUB : SimpleGraph (Fin 6) where
  Adj u v := compPUBAdj u v = true
  symm := ⟨fun u v h ↦ by simpa [compPUBAdj, min_comm, max_comm] using h⟩
  loopless := ⟨fun u h ↦ by simp [compPUBAdj] at h⟩

/-- Decidable adjacency instance for `compGraphPUB`. -/
instance instDecidableRelCompGraphPUBAdj : DecidableRel compGraphPUB.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (compPUBAdj u v = true))

/-- Shared partial 2-plex list `[0]` for the Section 4.2 examples (`main.tex:548`). -/
@[expose] def compS : List (Fin 6) := [0]

/-- Shared candidate list `[1, 2, 3, 4, 5]` for the Section 4.2 examples (`main.tex:548`). -/
@[expose] def compC : List (Fin 6) := [1, 2, 3, 4, 5]

/-- Exact bounds on Figure 2(a) (`Complementary1`, `main.tex:550`):
$\mathrm{GCB} = \mathrm{RelaxGCB} = \mathrm{RelaxPUB} = 4 < 6 = \mathrm{DisePUB}$. -/
theorem compGraphGCB_bounds :
    greedyGCB compGraphGCB 2 compS.toFinset compC = 4 ∧
      relaxColoring compGraphGCB 2 compS.toFinset compC = 4 ∧
      disePUB compGraphGCB 2 compS compC.toFinset = 6 ∧
      selectUB compGraphGCB 2 compS compC = 4 := by
  have hS : compS.toFinset.card = 1 := by decide
  have hGCB : greedyGCB compGraphGCB 2 compS.toFinset compC = 4 := by
    rw [greedyGCB_eq_card_add, hS, compC, greedyGCBAux_cons]
    have h1 : greedyMaxIndepSet compGraphGCB [1, 2, 3, 4, 5] = {1, 2, 3, 5} := by decide
    have h2 : ([1, 2, 3, 4, 5] : List (Fin 6)).filter
        (fun v ↦ decide (v ∉ ({1, 2, 3, 5} : Finset (Fin 6)))) = [4] := by decide
    have h3 : greedyMaxIndepSet compGraphGCB [4] = {4} := by decide
    have h4 : ([4] : List (Fin 6)).filter
        (fun v ↦ decide (v ∉ ({4} : Finset (Fin 6)))) = [] := by decide
    rw [h1, h2, greedyGCBAux_cons, h3, h4, greedyGCBAux_nil]
    decide
  have hRelax : relaxColoring compGraphGCB 2 compS.toFinset compC = 4 := by
    rw [relaxColoring_eq_card_add, hS, compC, relaxColoringAux_cons]
    have h1 : tryColor compGraphGCB 2 compS.toFinset [1, 2, 3, 4, 5] = ({1, 2, 3, 5}, 2) := by
      decide
    have h2 : ([1, 2, 3, 4, 5] : List (Fin 6)).filter
        (fun v ↦ decide (v ∉ ({1, 2, 3, 5} : Finset (Fin 6)))) = [4] := by decide
    have h3 : tryColor compGraphGCB 2 compS.toFinset [4] = ({4}, 1) := by decide
    have h4 : ([4] : List (Fin 6)).filter
        (fun v ↦ decide (v ∉ ({4} : Finset (Fin 6)))) = [] := by decide
    rw [h1]
    dsimp only
    rw [h2, relaxColoringAux_cons, h3]
    dsimp only
    rw [h4, relaxColoringAux_nil]
  have hPUB : disePUB compGraphGCB 2 compS compC.toFinset = 6 := by
    rw [disePUB_eq_card_add, hS, disePUBAux_unfold]
    have hsp : selectPartition compGraphGCB 2 compS compC.toFinset = (∅, 0) := by decide
    rw [hsp]
    dsimp only
    have hC : compC.toFinset.card = 5 := by decide
    simp [hC]
  have hSel : selectUB compGraphGCB 2 compS compC = 4 := by
    have hall : ∀ v ∈ compS.toFinset, 0 < deltaMinus compGraphGCB 2 compS.toFinset v →
        ∀ u ∈ compC.toFinset, compGraphGCB.Adj v u := by
      intro v hv _ u hu
      have hsub : ∀ v ∈ compS.toFinset, ∀ u ∈ compC.toFinset, compGraphGCB.Adj v u := by decide
      exact hsub v hv u hu
    rw [selectUB_eq_relaxColoring_of_all_adj compGraphGCB 2 compS compC hall, hRelax]
  exact ⟨hGCB, hRelax, hPUB, hSel⟩

/-- Exact bounds on Figure 2(b) (`Complementary2`, `main.tex:550-551`):
$\mathrm{DisePUB} = \mathrm{RelaxPUB} = 3 < 6 = \mathrm{GCB}$. -/
theorem compGraphPUB_bounds :
    greedyGCB compGraphPUB 2 compS.toFinset compC = 6 ∧
      disePUB compGraphPUB 2 compS compC.toFinset = 3 ∧
      selectUB compGraphPUB 2 compS compC = 3 := by
  have hS : compS.toFinset.card = 1 := by decide
  have hGCB : greedyGCB compGraphPUB 2 compS.toFinset compC = 6 := by
    rw [greedyGCB_eq_card_add, hS, compC, greedyGCBAux_cons]
    have h1 : greedyMaxIndepSet compGraphPUB [1, 2, 3, 4, 5] = {1, 5} := by decide
    have h2 : ([1, 2, 3, 4, 5] : List (Fin 6)).filter
        (fun v ↦ decide (v ∉ ({1, 5} : Finset (Fin 6)))) = [2, 3, 4] := by decide
    have h3 : greedyMaxIndepSet compGraphPUB [2, 3, 4] = {2, 3} := by decide
    have h4 : ([2, 3, 4] : List (Fin 6)).filter
        (fun v ↦ decide (v ∉ ({2, 3} : Finset (Fin 6)))) = [4] := by decide
    have h5 : greedyMaxIndepSet compGraphPUB [4] = {4} := by decide
    have h6 : ([4] : List (Fin 6)).filter
        (fun v ↦ decide (v ∉ ({4} : Finset (Fin 6)))) = [] := by decide
    rw [h1, h2, greedyGCBAux_cons, h3, h4, greedyGCBAux_cons, h5, h6, greedyGCBAux_nil]
    decide
  have hPUB : disePUB compGraphPUB 2 compS compC.toFinset = 3 := by
    rw [disePUB_eq_card_add, hS, disePUBAux_unfold]
    have hsp1 : selectPartition compGraphPUB 2 compS compC.toFinset = ({2, 3, 4, 5}, 1) := by
      decide
    have hdiff : compC.toFinset \ ({2, 3, 4, 5} : Finset (Fin 6)) = {1} := by decide
    have hsp2 : selectPartition compGraphPUB 2 compS {1} = (∅, 0) := by decide
    rw [hsp1]
    dsimp only
    have hne : ({2, 3, 4, 5} : Finset (Fin 6)).Nonempty := by decide
    simp only [hne, ↓reduceIte, hdiff]
    rw [disePUBAux_unfold, hsp2]
    simp
  have hSel : selectUB compGraphPUB 2 compS compC = 3 := by
    rw [selectUB_eq_card_add, hS, compC, selectUBAux_cons]
    have htc1 : tryColor compGraphPUB 2 compS.toFinset [1, 2, 3, 4, 5] = ({1, 5}, 1) := by decide
    have hsp1 : selectPartition compGraphPUB 2 compS ([1, 2, 3, 4, 5] : List (Fin 6)).toFinset =
        ({2, 3, 4, 5}, 1) := by decide
    have hnot : ¬ betterExtraction ({1, 5} : Finset (Fin 6)) 1 ({2, 3, 4, 5} : Finset (Fin 6)) 1 :=
      by decide
    have hfilt1 : ([1, 2, 3, 4, 5] : List (Fin 6)).filter
        (fun v ↦ decide (v ∉ ({2, 3, 4, 5} : Finset (Fin 6)))) = [1] := by decide
    have htc2 : tryColor compGraphPUB 2 compS.toFinset [1] = ({1}, 1) := by decide
    have hsp2 : selectPartition compGraphPUB 2 compS ([1] : List (Fin 6)).toFinset = (∅, 0) := by
      decide
    have hbet2 : betterExtraction ({1} : Finset (Fin 6)) 1 (∅ : Finset (Fin 6)) 0 := by decide
    have hfilt2 : ([1] : List (Fin 6)).filter
        (fun v ↦ decide (v ∉ ({1} : Finset (Fin 6)))) = [] := by decide
    dsimp only
    rw [htc1, hsp1]
    simp only [hnot, ↓reduceIte, hfilt1]
    rw [selectUBAux_cons]
    dsimp only
    rw [htc2, hsp2]
    simp only [hbet2, ↓reduceIte, hfilt2, selectUBAux_nil]
  exact ⟨hGCB, hPUB, hSel⟩

/-- **Strict complementarity of GCB and DisePUB** (`main.tex:534-552`):
there exist finite 2-plex instances where GCB strictly beats DisePUB and vice versa, and on
both instances `SelectUB` (RelaxPUB) attains the strictly smaller bound. -/
theorem exists_gcb_pub_complementarity :
    (greedyGCB compGraphGCB 2 compS.toFinset compC <
        disePUB compGraphGCB 2 compS compC.toFinset ∧
      selectUB compGraphGCB 2 compS compC =
        greedyGCB compGraphGCB 2 compS.toFinset compC) ∧
    (disePUB compGraphPUB 2 compS compC.toFinset <
        greedyGCB compGraphPUB 2 compS.toFinset compC ∧
      selectUB compGraphPUB 2 compS compC =
        disePUB compGraphPUB 2 compS compC.toFinset) := by
  obtain ⟨hG1, _, hP1, hS1⟩ := compGraphGCB_bounds
  obtain ⟨hG2, hP2, hS2⟩ := compGraphPUB_bounds
  omega

/-! ### Joint Non-Vacuity Witness on Intended-Domain Objects -/

/-- Non-degenerate intended-domain witness jointly inhabiting `IsKPlex`, `IsValidCandidateSet`,
`IsIndepSet`, `Rule1Cond`, `Rule2Cond`, and the soundness theorems for `lemma_tisub`,
`lemma_rule1`, `lemma_rule2`, `relaxColoring`, `disePUB`, and `selectUB` on `fig1Graph`
($|V| = 12$, $k = 4$, $|S| = 4$, $|C| = 8$). -/
theorem joint_nonvacuity_witness :
    let I₁ : Finset (Fin 12) := {4, 5, 6}
    let I₅ : Finset (Fin 12) := {4, 5, 6, 9, 10}
    IsKPlex fig1Graph 4 fig1S ∧
      IsValidCandidateSet fig1Graph 4 fig1S fig1C.toFinset ∧
      fig1Graph.IsIndepSet (I₁ : Set (Fin 12)) ∧
      Rule1Cond fig1Graph 4 fig1S 3 I₁ 9 ∧
      Rule2Cond fig1Graph 4 fig1S 3 I₅ 7 ∧
      omegaK fig1Graph 4 fig1S ≤ relaxColoring fig1Graph 4 fig1S fig1C ∧
      omegaK fig1Graph 4 fig1S ≤ disePUB fig1Graph 4 [0, 1, 2, 3] fig1C.toFinset ∧
      omegaK fig1Graph 4 fig1S ≤ selectUB fig1Graph 4 [0, 1, 2, 3] fig1C := by
  have hS_eq : ([0, 1, 2, 3] : List (Fin 12)).toFinset = fig1S := by decide
  have hCvalid := fig1C_isValidCandidateSet
  have hCvalid' : IsValidCandidateSet fig1Graph 4
      ([0, 1, 2, 3] : List (Fin 12)).toFinset fig1C.toFinset := by
    rwa [hS_eq]
  have hind : fig1Graph.IsIndepSet (({4, 5, 6} : Finset (Fin 12)) : Set (Fin 12)) := by
    intro u hu v hv hne hadj
    revert u hu v hv hne hadj
    decide
  have hr1 : Rule1Cond fig1Graph 4 fig1S 3 {4, 5, 6} 9 := by
    rw [rule1Cond_iff, ← looseOrConflict_card_eq]
    decide
  have hr2 : Rule2Cond fig1Graph 4 fig1S 3 {4, 5, 6, 9, 10} 7 := by
    have hle : deltaMinus fig1Graph 4 fig1S 7 ≤ 3 := by
      rw [← deltaMinusComp_eq_deltaMinus]
      decide
    rw [rule2Cond_iff_sub hle, ← deltaMinusComp_eq_deltaMinus]
    decide
  refine ⟨fig1S_isKPlex, hCvalid, hind, hr1, hr2,
    omegaK_le_relaxColoring fig1Graph 4 hCvalid, ?_, ?_⟩
  · simpa only [hS_eq] using omegaK_le_disePUB fig1Graph 4 hCvalid'
  · simpa only [hS_eq] using omegaK_le_selectUB fig1Graph 4 hCvalid'

end Papers.arxiv_2301_07300

end
