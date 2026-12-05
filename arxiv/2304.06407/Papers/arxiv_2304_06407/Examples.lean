module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Sunil Chandran, Rishikesh Gajjala,
   "Graph-theoretic insights on the constructability of complex entangled states",
   arXiv:2304.06407, https://arxiv.org/abs/2304.06407, DOI:
   https://doi.org/10.22331/q-2024-07-03-1396. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06407.SparseSubgraph

import Mathlib.Data.Finset.Card
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Graph.Simple

/-!
# Concrete Witnesses, Sharpness, and `SimpleGraph.matchingIndex` Bridge

This module provides non-degenerate intended-domain witnesses and bridges for `arXiv:2304.06407`:

* **Figure 1 (`fig:main_example`, `main.tex:117-162`)**: `figureOneGraph` on `Fin 6`, featuring
  bi-chromatic edges and genuine destructive interference (`(-1) + 1 = 0` on the feasible
  non-monochromatic coloring `111001`), proved valid with `dimension = 2`.
* **Edge-minimum witness (`n = 6 > 4`, `μ = 2`)**: `cycleSixGraph` on `Fin 6`, proved valid,
  edge-minimum, and satisfying all standing hypotheses of Sections 3 and 4 (`IsEdgeMinimum`,
  `4 < Fintype.card (Fin 6)`, `0 < dimension`, and distinct color-isolated edges in `R`).
* **Sharpness of `n > 4` (`K_4`, `n = 4`, `μ = 3 > 4 / √2`)**: `completeFourGraph` on `Fin 4`,
  proved valid with `dimension = 3 ≥ 4 / √2`, showing that `4 < Fintype.card V` in Theorem 1
  cannot be relaxed to `4 ≤ Fintype.card V`.
* **Bridge to `PaperLib.Combinatorics.SimpleGraph.Ghz.Basic`**:
  `simpleGraph_matchingIndex_lt_div_sqrt_two`, showing that for every finite simple graph `G` with
  `4 < Fintype.card V`, `(G.matchingIndex : ℝ) < (Fintype.card V : ℝ) / Real.sqrt 2`.
-/

public section

namespace Papers.arxiv_2304_06407

open ExperimentGraph
open scoped Graph

/-! ### 1. Sharpness Witness: `K_4` (`n = 4`, `μ = 3 > 4 / √2`) -/

private def k4Color (a b : Fin 4) : ℕ :=
  if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then 0
  else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then 1
  else 2

/-- The complete graph `K_4` decomposed into three monochromatic perfect matchings (colors `0, 1, 2`
and unit weights), achieving dimension `3 > 4 / √2` on `n = 4` vertices. -/
def completeFourGraph : ExperimentGraph (Fin 4) where
  graph := ⊤
  halfColor := fun d ↦ k4Color d.fst d.snd
  weight := fun _ ↦ 1
  weight_ne_zero := fun _ ↦ one_ne_zero

private def k4PM0 : Finset (Sym2 (Fin 4)) := {s(0, 1), s(2, 3)}
private def k4PM1 : Finset (Sym2 (Fin 4)) := {s(0, 2), s(1, 3)}
private def k4PM2 : Finset (Sym2 (Fin 4)) := {s(0, 3), s(1, 2)}

private theorem k4_pm_cases (P : Finset (Sym2 (Fin 4)))
    (hP : completeFourGraph.IsPerfectMatching P) :
    P = k4PM0 ∨ P = k4PM1 ∨ P = k4PM2 := by
  have hpartner : ∀ v : Fin 4, ∃ w : Fin 4, v ≠ w ∧ s(v, w) ∈ P := by
    intro v
    obtain ⟨e, heP, hve⟩ := hP.exists_mem v
    have heE := hP.subset_edgeSet heP
    have hadj : (⊤ : SimpleGraph (Fin 4)).Adj v hve.other := by
      rwa [← SimpleGraph.mem_edgeSet, Sym2.other_spec hve]
    exact ⟨hve.other, hadj, (Sym2.other_spec hve).symm ▸ heP⟩
  have huniq_ext : ∀ (a b c d : Fin 4),
      s(a, b) ∈ P → s(c, d) ∈ P →
      (∀ v : Fin 4, v = a ∨ v = b ∨ v = c ∨ v = d) →
      P = {s(a, b), s(c, d)} := by
    intro a b c d hab hcd hcov
    ext e
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro heP
      induction e using Sym2.ind with
      | _ x y =>
        rcases hcov x with rfl | rfl | rfl | rfl
        · exact Or.inl (hP.eq_of_mem_of_mem heP hab
            (Sym2.mem_mk_left x y) (Sym2.mem_mk_left x b))
        · exact Or.inl (hP.eq_of_mem_of_mem heP hab
            (Sym2.mem_mk_left x y) (Sym2.mem_mk_right a x))
        · exact Or.inr (hP.eq_of_mem_of_mem heP hcd
            (Sym2.mem_mk_left x y) (Sym2.mem_mk_left x d))
        · exact Or.inr (hP.eq_of_mem_of_mem heP hcd
            (Sym2.mem_mk_left x y) (Sym2.mem_mk_right c x))
    · rintro (rfl | rfl) <;> assumption
  obtain ⟨w0, hw0_ne, hw0_mem⟩ := hpartner 0
  fin_cases w0
  · exact (hw0_ne rfl).elim
  · left
    obtain ⟨w2, hw2_ne, hw2_mem⟩ := hpartner 2
    fin_cases w2
    · have h := hP.eq_of_mem_of_mem hw2_mem hw0_mem
        (Sym2.mem_mk_right 2 0) (Sym2.mem_mk_left 0 1)
      simp at h
    · have h := hP.eq_of_mem_of_mem hw2_mem hw0_mem
        (Sym2.mem_mk_right 2 1) (Sym2.mem_mk_right 0 1)
      simp at h
    · exact (hw2_ne rfl).elim
    · exact huniq_ext 0 1 2 3 hw0_mem hw2_mem (by decide)
  · right; left
    obtain ⟨w1, hw1_ne, hw1_mem⟩ := hpartner 1
    fin_cases w1
    · have h := hP.eq_of_mem_of_mem hw1_mem hw0_mem
        (Sym2.mem_mk_right 1 0) (Sym2.mem_mk_left 0 2)
      simp at h
    · exact (hw1_ne rfl).elim
    · have h := hP.eq_of_mem_of_mem hw1_mem hw0_mem
        (Sym2.mem_mk_right 1 2) (Sym2.mem_mk_right 0 2)
      simp at h
    · exact huniq_ext 0 2 1 3 hw0_mem hw1_mem (by decide)
  · right; right
    obtain ⟨w1, hw1_ne, hw1_mem⟩ := hpartner 1
    fin_cases w1
    · have h := hP.eq_of_mem_of_mem hw1_mem hw0_mem
        (Sym2.mem_mk_right 1 0) (Sym2.mem_mk_left 0 3)
      simp at h
    · exact (hw1_ne rfl).elim
    · exact huniq_ext 0 3 1 2 hw0_mem hw1_mem (by decide)
    · have h := hP.eq_of_mem_of_mem hw1_mem hw0_mem
        (Sym2.mem_mk_right 1 3) (Sym2.mem_mk_right 0 3)
      simp at h

private theorem existsUnique_of_pair {α : Type*} [DecidableEq α] {e₁ e₂ : Sym2 α} {v : α}
    (hv : v ∈ e₁) (hnot : v ∉ e₂) :
    ∃! e, e ∈ ({e₁, e₂} : Finset (Sym2 α)) ∧ v ∈ e := by
  refine ⟨e₁, ⟨Finset.mem_insert_self _ _, hv⟩, fun e ⟨he, hve⟩ ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl
  · rfl
  · exact (hnot hve).elim

private theorem existsUnique_of_triple {α : Type*} [DecidableEq α] {e₁ e₂ e₃ : Sym2 α} {v : α}
    (hv : v ∈ e₁) (hnot2 : v ∉ e₂) (hnot3 : v ∉ e₃) :
    ∃! e, e ∈ ({e₁, e₂, e₃} : Finset (Sym2 α)) ∧ v ∈ e := by
  refine ⟨e₁, ⟨Finset.mem_insert_self _ _, hv⟩, fun e ⟨he, hve⟩ ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · rfl
  · exact (hnot2 hve).elim
  · exact (hnot3 hve).elim

private theorem k4_induces_pm0 : completeFourGraph.InducesColoring k4PM0 (fun _ ↦ 0) := by
  rw [inducesColoring_iff, isPerfectMatching_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro e he
    simp only [k4PM0, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;>
      exact completeFourGraph.graph.mem_edgeSet.mpr (show (_ : Fin 4) ≠ _ by decide)
  · intro v
    fin_cases v
    · exact existsUnique_of_pair (by decide) (by decide)
    · exact existsUnique_of_pair (by decide) (by decide)
    · rw [show k4PM0 = {s(2, 3), s(0, 1)} by decide]
      exact existsUnique_of_pair (by decide) (by decide)
    · rw [show k4PM0 = {s(2, 3), s(0, 1)} by decide]
      exact existsUnique_of_pair (by decide) (by decide)
  · intro v e he heE hv
    simp only [k4PM0, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
    · rw [completeFourGraph.colorAt_mk_left_of_mem heE]; rfl
    · rw [completeFourGraph.colorAt_mk_right_of_mem heE]; rfl
    · rw [completeFourGraph.colorAt_mk_left_of_mem heE]; rfl
    · rw [completeFourGraph.colorAt_mk_right_of_mem heE]; rfl

private theorem k4_induces_pm1 : completeFourGraph.InducesColoring k4PM1 (fun _ ↦ 1) := by
  rw [inducesColoring_iff, isPerfectMatching_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro e he
    simp only [k4PM1, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;>
      exact completeFourGraph.graph.mem_edgeSet.mpr (show (_ : Fin 4) ≠ _ by decide)
  · intro v
    fin_cases v
    · exact existsUnique_of_pair (by decide) (by decide)
    · rw [show k4PM1 = {s(1, 3), s(0, 2)} by decide]
      exact existsUnique_of_pair (by decide) (by decide)
    · exact existsUnique_of_pair (by decide) (by decide)
    · rw [show k4PM1 = {s(1, 3), s(0, 2)} by decide]
      exact existsUnique_of_pair (by decide) (by decide)
  · intro v e he heE hv
    simp only [k4PM1, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
    · rw [completeFourGraph.colorAt_mk_left_of_mem heE]; rfl
    · rw [completeFourGraph.colorAt_mk_right_of_mem heE]; rfl
    · rw [completeFourGraph.colorAt_mk_left_of_mem heE]; rfl
    · rw [completeFourGraph.colorAt_mk_right_of_mem heE]; rfl

private theorem k4_induces_pm2 : completeFourGraph.InducesColoring k4PM2 (fun _ ↦ 2) := by
  rw [inducesColoring_iff, isPerfectMatching_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro e he
    simp only [k4PM2, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;>
      exact completeFourGraph.graph.mem_edgeSet.mpr (show (_ : Fin 4) ≠ _ by decide)
  · intro v
    fin_cases v
    · exact existsUnique_of_pair (by decide) (by decide)
    · rw [show k4PM2 = {s(1, 2), s(0, 3)} by decide]
      exact existsUnique_of_pair (by decide) (by decide)
    · rw [show k4PM2 = {s(1, 2), s(0, 3)} by decide]
      exact existsUnique_of_pair (by decide) (by decide)
    · exact existsUnique_of_pair (by decide) (by decide)
  · intro v e he heE hv
    simp only [k4PM2, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
    · rw [completeFourGraph.colorAt_mk_left_of_mem heE]; rfl
    · rw [completeFourGraph.colorAt_mk_right_of_mem heE]; rfl
    · rw [completeFourGraph.colorAt_mk_left_of_mem heE]; rfl
    · rw [completeFourGraph.colorAt_mk_right_of_mem heE]; rfl

private theorem k4_weight_eq_one (P : Finset (Sym2 (Fin 4)))
    (hP : completeFourGraph.IsPerfectMatching P) : completeFourGraph.matchingWeight P = 1 := by
  rw [matchingWeight_eq_prod]
  refine Finset.prod_eq_one fun e he ↦ ?_
  rw [completeFourGraph.edgeWeight_of_mem (hP.subset_edgeSet he)]
  rfl

/-- `completeFourGraph` is a valid experiment graph on `4` vertices. -/
theorem completeFourGraph_isValid : completeFourGraph.IsValid := by
  rw [isValid_iff]
  refine ⟨fun vc hf _ ↦ ?_, fun vc hnm ↦ ?_⟩
  · obtain ⟨P, hP⟩ := (completeFourGraph.isFeasibleColoring_iff vc).mp hf
    have hcases := k4_pm_cases P hP.isPerfectMatching
    have hsingle : completeFourGraph.matchingsOfColoring vc = {P} := by
      ext Q
      simp only [mem_matchingsOfColoring_iff, Finset.mem_singleton]
      constructor
      · intro hQ
        rcases hcases with rfl | rfl | rfl <;>
        rcases k4_pm_cases Q hQ.isPerfectMatching with rfl | rfl | rfl
        · rfl
        · exfalso
          have h := congrFun ((hQ.unique k4_induces_pm1).symm.trans (hP.unique k4_induces_pm0)) 0
          norm_num at h
        · exfalso
          have h := congrFun ((hQ.unique k4_induces_pm2).symm.trans (hP.unique k4_induces_pm0)) 0
          norm_num at h
        · exfalso
          have h := congrFun ((hQ.unique k4_induces_pm0).symm.trans (hP.unique k4_induces_pm1)) 0
          norm_num at h
        · rfl
        · exfalso
          have h := congrFun ((hQ.unique k4_induces_pm2).symm.trans (hP.unique k4_induces_pm1)) 0
          norm_num at h
        · exfalso
          have h := congrFun ((hQ.unique k4_induces_pm0).symm.trans (hP.unique k4_induces_pm2)) 0
          norm_num at h
        · exfalso
          have h := congrFun ((hQ.unique k4_induces_pm1).symm.trans (hP.unique k4_induces_pm2)) 0
          norm_num at h
        · rfl
      · rintro rfl; exact hP
    rw [coloringWeight_eq_sum, hsingle, Finset.sum_singleton]
    exact k4_weight_eq_one P hP.isPerfectMatching
  · apply completeFourGraph.coloringWeight_eq_zero_of_not_feasible
    intro hf
    obtain ⟨P, hP⟩ := (completeFourGraph.isFeasibleColoring_iff vc).mp hf
    rcases k4_pm_cases P hP.isPerfectMatching with rfl | rfl | rfl
    · rw [hP.unique k4_induces_pm0] at hnm
      exact hnm (Graph.isMonochromaticColoring_const _ 0)
    · rw [hP.unique k4_induces_pm1] at hnm
      exact hnm (Graph.isMonochromaticColoring_const _ 1)
    · rw [hP.unique k4_induces_pm2] at hnm
      exact hnm (Graph.isMonochromaticColoring_const _ 2)

/-- `completeFourGraph` has dimension `3`. -/
theorem completeFourGraph_dimension : completeFourGraph.dimension = 3 := by
  rw [completeFourGraph_isValid.dimension_eq_card_feasibleMonoColors]
  have hset : completeFourGraph.feasibleMonoColors = {0, 1, 2} := by
    ext c
    rw [completeFourGraph.mem_feasibleMonoColors_iff c]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hf
      obtain ⟨P, hP⟩ := (completeFourGraph.isFeasibleColoring_iff _).mp hf
      rcases k4_pm_cases P hP.isPerfectMatching with rfl | rfl | rfl
      · exact Or.inl (congrFun (hP.unique k4_induces_pm0) 0)
      · exact Or.inr (Or.inl (congrFun (hP.unique k4_induces_pm1) 0))
      · exact Or.inr (Or.inr (congrFun (hP.unique k4_induces_pm2) 0))
    · rintro (rfl | rfl | rfl)
      · exact (completeFourGraph.isFeasibleColoring_iff _).mpr ⟨k4PM0, k4_induces_pm0⟩
      · exact (completeFourGraph.isFeasibleColoring_iff _).mpr ⟨k4PM1, k4_induces_pm1⟩
      · exact (completeFourGraph.isFeasibleColoring_iff _).mpr ⟨k4PM2, k4_induces_pm2⟩
  rw [hset]
  decide

/-- Sharpness of `4 < Fintype.card V` in Theorem 1 (`main_thm`): on `n = 4` vertices,
`completeFourGraph` has `dimension = 3 ≥ 4 / √2`. -/
theorem completeFourGraph_exceeds_bound :
    (completeFourGraph.dimension : ℝ) ≥ (Fintype.card (Fin 4) : ℝ) / Real.sqrt 2 := by
  rw [completeFourGraph_dimension]
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [ge_iff_le, div_le_iff₀ hsqrt_pos]
  norm_num
  nlinarith

/-! ### 2. Edge-Minimum Witness on `n = 6 > 4` Vertices: `C_6` (`μ = 2`) -/

private abbrev c6Adj (a b : Fin 6) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
  (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
  (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨
  (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) ∨
  (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4) ∨
  (a = 5 ∧ b = 0) ∨ (a = 0 ∧ b = 5)

private def c6Color (a b : Fin 6) : ℕ :=
  if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
     (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨
     (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4) then 0 else 1

/-- The 6-cycle `C_6` decomposed into two monochromatic perfect matchings (colors `0` and `1`,
unit weights): an edge-minimum valid experiment graph on `n = 6 > 4` vertices with dimension `2`.
-/
def cycleSixGraph : ExperimentGraph (Fin 6) where
  graph :=
    { Adj := c6Adj
      symm := ⟨fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all [c6Adj]⟩
      loopless := ⟨fun a h ↦ by fin_cases a <;> simp [c6Adj] at h⟩ }
  halfColor := fun d ↦ c6Color d.fst d.snd
  weight := fun _ ↦ 1
  weight_ne_zero := fun _ ↦ one_ne_zero

private def c6PM0 : Finset (Sym2 (Fin 6)) := {s(0, 1), s(2, 3), s(4, 5)}
private def c6PM1 : Finset (Sym2 (Fin 6)) := {s(1, 2), s(3, 4), s(5, 0)}

private theorem c6_pm_cases (P : Finset (Sym2 (Fin 6)))
    (hP : cycleSixGraph.IsPerfectMatching P) : P = c6PM0 ∨ P = c6PM1 := by
  have hpartner : ∀ v : Fin 6, ∃ w : Fin 6, c6Adj v w ∧ s(v, w) ∈ P := by
    intro v
    obtain ⟨e, heP, hve⟩ := hP.exists_mem v
    have heE := hP.subset_edgeSet heP
    have hadj : c6Adj v hve.other := by
      change cycleSixGraph.graph.Adj v hve.other
      rwa [← SimpleGraph.mem_edgeSet, Sym2.other_spec hve]
    exact ⟨hve.other, hadj, (Sym2.other_spec hve).symm ▸ heP⟩
  have huniq3 : ∀ (a b c d x y : Fin 6),
      s(a, b) ∈ P → s(c, d) ∈ P → s(x, y) ∈ P →
      (∀ v : Fin 6, v = a ∨ v = b ∨ v = c ∨ v = d ∨ v = x ∨ v = y) →
      P = {s(a, b), s(c, d), s(x, y)} := by
    intro a b c d x y hab hcd hxy hcov
    ext e
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro heP
      induction e using Sym2.ind with
      | _ u w =>
        rcases hcov u with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (hP.eq_of_mem_of_mem heP hab
            (Sym2.mem_mk_left u w) (Sym2.mem_mk_left u b))
        · exact Or.inl (hP.eq_of_mem_of_mem heP hab
            (Sym2.mem_mk_left u w) (Sym2.mem_mk_right a u))
        · exact Or.inr (Or.inl (hP.eq_of_mem_of_mem heP hcd
            (Sym2.mem_mk_left u w) (Sym2.mem_mk_left u d)))
        · exact Or.inr (Or.inl (hP.eq_of_mem_of_mem heP hcd
            (Sym2.mem_mk_left u w) (Sym2.mem_mk_right c u)))
        · exact Or.inr (Or.inr (hP.eq_of_mem_of_mem heP hxy
            (Sym2.mem_mk_left u w) (Sym2.mem_mk_left u y)))
        · exact Or.inr (Or.inr (hP.eq_of_mem_of_mem heP hxy
            (Sym2.mem_mk_left u w) (Sym2.mem_mk_right x u)))
    · rintro (rfl | rfl | rfl) <;> assumption
  obtain ⟨w0, hw0_adj, hw0_mem⟩ := hpartner 0
  fin_cases w0
  · simp [c6Adj] at hw0_adj
  · left
    obtain ⟨w2, hw2_adj, hw2_mem⟩ := hpartner 2
    fin_cases w2
    · simp [c6Adj] at hw2_adj
    · have h := hP.eq_of_mem_of_mem hw2_mem hw0_mem
        (Sym2.mem_mk_right 2 1) (Sym2.mem_mk_right 0 1)
      simp at h
    · simp [c6Adj] at hw2_adj
    · obtain ⟨w4, hw4_adj, hw4_mem⟩ := hpartner 4
      fin_cases w4
      · simp [c6Adj] at hw4_adj
      · simp [c6Adj] at hw4_adj
      · simp [c6Adj] at hw4_adj
      · have h := hP.eq_of_mem_of_mem hw4_mem hw2_mem
          (Sym2.mem_mk_right 4 3) (Sym2.mem_mk_right 2 3)
        simp at h
      · simp [c6Adj] at hw4_adj
      · exact huniq3 0 1 2 3 4 5 hw0_mem hw2_mem hw4_mem (by decide)
    · simp [c6Adj] at hw2_adj
    · simp [c6Adj] at hw2_adj
  · simp [c6Adj] at hw0_adj
  · simp [c6Adj] at hw0_adj
  · simp [c6Adj] at hw0_adj
  · right
    have h50 : s(5, 0) ∈ P := by rwa [Sym2.eq_swap]
    obtain ⟨w1, hw1_adj, hw1_mem⟩ := hpartner 1
    fin_cases w1
    · have h := hP.eq_of_mem_of_mem hw1_mem hw0_mem
        (Sym2.mem_mk_right 1 0) (Sym2.mem_mk_left 0 5)
      simp at h
    · simp [c6Adj] at hw1_adj
    · obtain ⟨w3, hw3_adj, hw3_mem⟩ := hpartner 3
      fin_cases w3
      · simp [c6Adj] at hw3_adj
      · simp [c6Adj] at hw3_adj
      · have h := hP.eq_of_mem_of_mem hw3_mem hw1_mem
          (Sym2.mem_mk_right 3 2) (Sym2.mem_mk_right 1 2)
        simp at h
      · simp [c6Adj] at hw3_adj
      · exact huniq3 1 2 3 4 5 0 hw1_mem hw3_mem h50 (by decide)
      · simp [c6Adj] at hw3_adj
    · simp [c6Adj] at hw1_adj
    · simp [c6Adj] at hw1_adj
    · simp [c6Adj] at hw1_adj

private theorem c6_induces_pm0 : cycleSixGraph.InducesColoring c6PM0 (fun _ ↦ 0) := by
  rw [inducesColoring_iff, isPerfectMatching_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro e he
    simp only [c6PM0, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;>
      exact cycleSixGraph.graph.mem_edgeSet.mpr (show c6Adj _ _ by decide)
  · intro v
    fin_cases v
    · exact existsUnique_of_triple (by decide) (by decide) (by decide)
    · exact existsUnique_of_triple (by decide) (by decide) (by decide)
    · rw [show c6PM0 = {s(2, 3), s(0, 1), s(4, 5)} by decide]
      exact existsUnique_of_triple (by decide) (by decide) (by decide)
    · rw [show c6PM0 = {s(2, 3), s(0, 1), s(4, 5)} by decide]
      exact existsUnique_of_triple (by decide) (by decide) (by decide)
    · rw [show c6PM0 = {s(4, 5), s(0, 1), s(2, 3)} by decide]
      exact existsUnique_of_triple (by decide) (by decide) (by decide)
    · rw [show c6PM0 = {s(4, 5), s(0, 1), s(2, 3)} by decide]
      exact existsUnique_of_triple (by decide) (by decide) (by decide)
  · intro v e he heE hv
    simp only [c6PM0, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
    · rw [cycleSixGraph.colorAt_mk_left_of_mem heE]; rfl
    · rw [cycleSixGraph.colorAt_mk_right_of_mem heE]; rfl
    · rw [cycleSixGraph.colorAt_mk_left_of_mem heE]; rfl
    · rw [cycleSixGraph.colorAt_mk_right_of_mem heE]; rfl
    · rw [cycleSixGraph.colorAt_mk_left_of_mem heE]; rfl
    · rw [cycleSixGraph.colorAt_mk_right_of_mem heE]; rfl

private theorem c6_induces_pm1 : cycleSixGraph.InducesColoring c6PM1 (fun _ ↦ 1) := by
  rw [inducesColoring_iff, isPerfectMatching_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro e he
    simp only [c6PM1, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;>
      exact cycleSixGraph.graph.mem_edgeSet.mpr (show c6Adj _ _ by decide)
  · intro v
    fin_cases v
    · rw [show c6PM1 = {s(5, 0), s(1, 2), s(3, 4)} by decide]
      exact existsUnique_of_triple (by decide) (by decide) (by decide)
    · exact existsUnique_of_triple (by decide) (by decide) (by decide)
    · exact existsUnique_of_triple (by decide) (by decide) (by decide)
    · rw [show c6PM1 = {s(3, 4), s(1, 2), s(5, 0)} by decide]
      exact existsUnique_of_triple (by decide) (by decide) (by decide)
    · rw [show c6PM1 = {s(3, 4), s(1, 2), s(5, 0)} by decide]
      exact existsUnique_of_triple (by decide) (by decide) (by decide)
    · rw [show c6PM1 = {s(5, 0), s(1, 2), s(3, 4)} by decide]
      exact existsUnique_of_triple (by decide) (by decide) (by decide)
  · intro v e he heE hv
    simp only [c6PM1, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
    · rw [cycleSixGraph.colorAt_mk_left_of_mem heE]; rfl
    · rw [cycleSixGraph.colorAt_mk_right_of_mem heE]; rfl
    · rw [cycleSixGraph.colorAt_mk_left_of_mem heE]; rfl
    · rw [cycleSixGraph.colorAt_mk_right_of_mem heE]; rfl
    · rw [cycleSixGraph.colorAt_mk_left_of_mem heE]; rfl
    · rw [cycleSixGraph.colorAt_mk_right_of_mem heE]; rfl

private theorem c6_weight_eq_one (P : Finset (Sym2 (Fin 6)))
    (hP : cycleSixGraph.IsPerfectMatching P) : cycleSixGraph.matchingWeight P = 1 := by
  rw [matchingWeight_eq_prod]
  refine Finset.prod_eq_one fun e he ↦ ?_
  rw [cycleSixGraph.edgeWeight_of_mem (hP.subset_edgeSet he)]
  rfl

/-- `cycleSixGraph` is a valid experiment graph on `6` vertices. -/
theorem cycleSixGraph_isValid : cycleSixGraph.IsValid := by
  rw [isValid_iff]
  refine ⟨fun vc hf _ ↦ ?_, fun vc hnm ↦ ?_⟩
  · obtain ⟨P, hP⟩ := (cycleSixGraph.isFeasibleColoring_iff vc).mp hf
    have hcases := c6_pm_cases P hP.isPerfectMatching
    have hsingle : cycleSixGraph.matchingsOfColoring vc = {P} := by
      ext Q
      simp only [mem_matchingsOfColoring_iff, Finset.mem_singleton]
      constructor
      · intro hQ
        rcases hcases with rfl | rfl <;> rcases c6_pm_cases Q hQ.isPerfectMatching with rfl | rfl
        · rfl
        · exfalso
          have h := congrFun ((hQ.unique c6_induces_pm1).symm.trans (hP.unique c6_induces_pm0)) 0
          norm_num at h
        · exfalso
          have h := congrFun ((hQ.unique c6_induces_pm0).symm.trans (hP.unique c6_induces_pm1)) 0
          norm_num at h
        · rfl
      · rintro rfl; exact hP
    rw [coloringWeight_eq_sum, hsingle, Finset.sum_singleton]
    exact c6_weight_eq_one P hP.isPerfectMatching
  · apply cycleSixGraph.coloringWeight_eq_zero_of_not_feasible
    intro hf
    obtain ⟨P, hP⟩ := (cycleSixGraph.isFeasibleColoring_iff vc).mp hf
    rcases c6_pm_cases P hP.isPerfectMatching with rfl | rfl
    · rw [hP.unique c6_induces_pm0] at hnm
      exact hnm (Graph.isMonochromaticColoring_const _ 0)
    · rw [hP.unique c6_induces_pm1] at hnm
      exact hnm (Graph.isMonochromaticColoring_const _ 1)

/-- `cycleSixGraph` has dimension `2`. -/
theorem cycleSixGraph_dimension : cycleSixGraph.dimension = 2 := by
  rw [cycleSixGraph_isValid.dimension_eq_card_feasibleMonoColors]
  have hset : cycleSixGraph.feasibleMonoColors = {0, 1} := by
    ext c
    rw [cycleSixGraph.mem_feasibleMonoColors_iff c]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hf
      obtain ⟨P, hP⟩ := (cycleSixGraph.isFeasibleColoring_iff _).mp hf
      rcases c6_pm_cases P hP.isPerfectMatching with rfl | rfl
      · exact Or.inl (congrFun (hP.unique c6_induces_pm0) 0)
      · exact Or.inr (congrFun (hP.unique c6_induces_pm1) 0)
    · rintro (rfl | rfl)
      · exact (cycleSixGraph.isFeasibleColoring_iff _).mpr ⟨c6PM0, c6_induces_pm0⟩
      · exact (cycleSixGraph.isFeasibleColoring_iff _).mpr ⟨c6PM1, c6_induces_pm1⟩
  rw [hset]
  decide

/-- `cycleSixGraph` has `6` edges. -/
theorem cycleSixGraph_edgeCount : cycleSixGraph.edgeCount = 6 := by
  rw [edgeCount_eq_card]
  have hset : cycleSixGraph.edgeFinset =
      {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 0)} := by
    ext e
    rw [mem_edgeFinset_iff]
    induction e using Sym2.ind with
    | _ a b =>
      rw [cycleSixGraph.graph.mem_edgeSet]
      change c6Adj a b ↔ _
      simp only [Finset.mem_insert, Finset.mem_singleton]
      fin_cases a <;> fin_cases b <;> decide
  rw [hset]
  decide

/-- `cycleSixGraph` is an edge-minimum valid experiment graph on `n = 6 > 4` vertices with
dimension `2` (joint non-vacuity witness for all edge-minimum theorems of Sections 3 and 4). -/
theorem cycleSixGraph_isEdgeMinimum : cycleSixGraph.IsEdgeMinimum := by
  classical
  rw [isEdgeMinimum_iff]
  refine ⟨cycleSixGraph_isValid, fun G' hG' hdim ↦ ?_⟩
  rw [cycleSixGraph_edgeCount]
  have hS : G'.feasibleMonoColors.card = 2 := by
    rw [← hG'.dimension_eq_card_feasibleMonoColors, hdim, cycleSixGraph_dimension]
  have hdeg_ge : ∀ v : Fin 6, 2 ≤ (G'.edgeFinset.filter (fun e ↦ v ∈ e)).card := by
    intro v
    have hdisj : Set.PairwiseDisjoint (G'.feasibleMonoColors : Set ℕ)
        (fun i ↦ G'.incidentColorEdges v i) := by
      intro i _ j _ hij
      change Disjoint (G'.incidentColorEdges v i) (G'.incidentColorEdges v j)
      rw [Finset.disjoint_left]
      intro e hi hj
      obtain ⟨he₁, hv₁, hc₁⟩ := (G'.mem_incidentColorEdges_iff v i e).mp hi
      obtain ⟨he₂, hv₂, hc₂⟩ := (G'.mem_incidentColorEdges_iff v j e).mp hj
      exact hij (hc₁.symm.trans ((G'.colorAt_congr rfl he₁ he₂ hv₁ hv₂).trans hc₂))
    have hsub : G'.feasibleMonoColors.biUnion (G'.incidentColorEdges v) ⊆
        G'.edgeFinset.filter (fun e ↦ v ∈ e) := by
      intro e he
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
      obtain ⟨heE, hve, _⟩ := (G'.mem_incidentColorEdges_iff v i e).mp hi
      exact Finset.mem_filter.mpr ⟨(G'.mem_edgeFinset_iff e).mpr heE, hve⟩
    have hsum : 2 ≤ ∑ i ∈ G'.feasibleMonoColors, (G'.incidentColorEdges v i).card := by
      calc 2 = ∑ _i ∈ G'.feasibleMonoColors, 1 := by simp [hS]
        _ ≤ ∑ i ∈ G'.feasibleMonoColors, (G'.incidentColorEdges v i).card := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [← G'.colorDegree_eq_card_incidentColorEdges v i]
            exact G'.one_le_colorDegree_of_mem_feasibleMonoColors v hi
    calc 2 ≤ ∑ i ∈ G'.feasibleMonoColors, (G'.incidentColorEdges v i).card := hsum
      _ = (G'.feasibleMonoColors.biUnion (G'.incidentColorEdges v)).card :=
            (Finset.card_biUnion hdisj).symm
      _ ≤ (G'.edgeFinset.filter (fun e ↦ v ∈ e)).card := Finset.card_le_card hsub
  have hdouble :
      ∑ v : Fin 6, (G'.edgeFinset.filter (fun e ↦ v ∈ e)).card = 2 * G'.edgeCount := by
    rw [edgeCount_eq_card]
    calc ∑ v : Fin 6, (G'.edgeFinset.filter (fun e ↦ v ∈ e)).card
        = ∑ v : Fin 6, ∑ e ∈ G'.edgeFinset, if v ∈ e then 1 else 0 := by
            simp only [Finset.card_filter]
      _ = ∑ e ∈ G'.edgeFinset, ∑ v : Fin 6, if v ∈ e then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ G'.edgeFinset, (Finset.univ.filter (fun v : Fin 6 ↦ v ∈ e)).card := by
            simp only [Finset.card_filter]
      _ = ∑ _e ∈ G'.edgeFinset, 2 := by
            refine Finset.sum_congr rfl fun e he ↦ ?_
            have heE := (G'.mem_edgeFinset_iff e).mp he
            induction e using Sym2.ind with
            | _ a b =>
              have hne : a ≠ b := G'.graph.ne_of_adj (G'.graph.mem_edgeSet.mp heE)
              have hpair : Finset.univ.filter (fun v : Fin 6 ↦ v ∈ s(a, b)) = {a, b} := by
                ext v; simp [Sym2.mem_iff]
              rw [hpair, Finset.card_pair hne]
      _ = 2 * G'.edgeFinset.card := by simp [mul_comm]
  have hsum12 : 12 ≤ ∑ v : Fin 6, (G'.edgeFinset.filter (fun e ↦ v ∈ e)).card := by
    calc 12 = ∑ _v : Fin 6, 2 := by decide
      _ ≤ ∑ v : Fin 6, (G'.edgeFinset.filter (fun e ↦ v ∈ e)).card :=
            Finset.sum_le_sum fun v _ ↦ hdeg_ge v
  omega

/-! ### 3. Figure 1 (`fig:main_example`, `main.tex:117-162`): Destructive Interference -/

private abbrev fig1Adj (a b : Fin 6) : Prop :=
  c6Adj a b ∨
  (a = 2 ∧ b = 5) ∨ (a = 5 ∧ b = 2) ∨
  (a = 3 ∧ b = 5) ∨ (a = 5 ∧ b = 3) ∨
  (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2)

/-- Half-edge coloring for Figure 1 (`main.tex:122`, with vertices `{0..5}` representing `{1..6}`,
red = `0`, green = `1`). Bi-chromatic edges `{3, 5}` (`{4, 6}`) and `{2, 4}` (`{3, 5}`) carry red
at `{3, 4}` (`{4, 5}`) and green at `{2, 5}` (`{3, 6}`). -/
private def fig1HalfColor (a b : Fin 6) : ℕ :=
  if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
     (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨
     (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4) ∨
     (a = 2 ∧ b = 5) ∨ (a = 5 ∧ b = 2) ∨
     (a = 5 ∧ b = 3) ∨ (a = 2 ∧ b = 4) then 1 else 0

/-- Edge weights for Figure 1: weight `-1` on `{2, 5}` (`{3, 6}`) and `1` on all other edges, so
the two matchings inducing `111001` cancel (`-1 + 1 = 0`). -/
private def fig1Weight (e : Sym2 (Fin 6)) : ℂ :=
  if e = s(2, 5) then -1 else 1

/-- The 6-vertex valid experiment graph of Figure 1 (`\label{fig:main_example}`,
`main.tex:117-162`), featuring two bi-chromatic edges and destructive interference on the feasible
non-monochromatic vertex coloring `111001`. -/
def figureOneGraph : ExperimentGraph (Fin 6) where
  graph :=
    { Adj := fig1Adj
      symm := ⟨fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all [fig1Adj, c6Adj]⟩
      loopless := ⟨fun a h ↦ by fin_cases a <;> simp [fig1Adj, c6Adj] at h⟩ }
  halfColor := fun d ↦ fig1HalfColor d.fst d.snd
  weight := fun e ↦ fig1Weight e.1
  weight_ne_zero := fun e ↦ by
    dsimp only [fig1Weight]
    split_ifs
    · norm_num
    · exact one_ne_zero

private def fig1PM1 : Finset (Sym2 (Fin 6)) := {s(0, 1), s(2, 3), s(4, 5)}
private def fig1PM2 : Finset (Sym2 (Fin 6)) := {s(5, 0), s(1, 2), s(3, 4)}
private def fig1PM3 : Finset (Sym2 (Fin 6)) := {s(0, 1), s(2, 5), s(3, 4)}
private def fig1PM4 : Finset (Sym2 (Fin 6)) := {s(0, 1), s(2, 4), s(3, 5)}

private def fig1NonMonoVC : Fin 6 → ℕ := fun v ↦
  if v = 3 ∨ v = 4 then 0 else 1

/-- Figure 1 contains genuine bi-chromatic edges (`{4, 6}` and `{3, 5}`, here `s(3, 5)` and
`s(2, 4)`). -/
theorem figureOneGraph_has_bichromatic :
    figureOneGraph.IsBichromaticEdge s(3, 5) ∧ figureOneGraph.IsBichromaticEdge s(2, 4) := by
  have h35 : s((3 : Fin 6), 5) ∈ figureOneGraph.graph.edgeSet :=
    figureOneGraph.graph.mem_edgeSet.mpr (show fig1Adj 3 5 by decide)
  have h24 : s((2 : Fin 6), 4) ∈ figureOneGraph.graph.edgeSet :=
    figureOneGraph.graph.mem_edgeSet.mpr (show fig1Adj 2 4 by decide)
  rw [figureOneGraph.isBichromaticEdge_iff_not_isMonochromaticEdge h35,
    figureOneGraph.isBichromaticEdge_iff_not_isMonochromaticEdge h24,
    figureOneGraph.isMonochromaticEdge_iff, figureOneGraph.isMonochromaticEdge_iff]
  constructor
  · rintro ⟨i, hi⟩
    have h1 := hi.colorAt_eq h35 (Sym2.mem_mk_left 3 5)
    have h2 := hi.colorAt_eq h35 (Sym2.mem_mk_right 3 5)
    rw [figureOneGraph.colorAt_mk_left_of_mem h35] at h1
    rw [figureOneGraph.colorAt_mk_right_of_mem h35] at h2
    have hEq : fig1HalfColor 3 5 = fig1HalfColor 5 3 := h1.trans h2.symm
    norm_num [fig1HalfColor] at hEq
  · rintro ⟨i, hi⟩
    have h1 := hi.colorAt_eq h24 (Sym2.mem_mk_left 2 4)
    have h2 := hi.colorAt_eq h24 (Sym2.mem_mk_right 2 4)
    rw [figureOneGraph.colorAt_mk_left_of_mem h24] at h1
    rw [figureOneGraph.colorAt_mk_right_of_mem h24] at h2
    have hEq : fig1HalfColor 2 4 = fig1HalfColor 4 2 := h1.trans h2.symm
    norm_num [fig1HalfColor] at hEq

private theorem fig1_pm_cases (P : Finset (Sym2 (Fin 6)))
    (hP : figureOneGraph.IsPerfectMatching P) :
    P = fig1PM1 ∨ P = fig1PM2 ∨ P = fig1PM3 ∨ P = fig1PM4 := by
  have hpartner : ∀ v : Fin 6, ∃ w : Fin 6, fig1Adj v w ∧ s(v, w) ∈ P := by
    intro v
    obtain ⟨e, heP, hve⟩ := hP.exists_mem v
    have heE := hP.subset_edgeSet heP
    have hadj : fig1Adj v hve.other := by
      change figureOneGraph.graph.Adj v hve.other
      rwa [← SimpleGraph.mem_edgeSet, Sym2.other_spec hve]
    exact ⟨hve.other, hadj, (Sym2.other_spec hve).symm ▸ heP⟩
  have huniq3 : ∀ (a b c d x y : Fin 6),
      s(a, b) ∈ P → s(c, d) ∈ P → s(x, y) ∈ P →
      (∀ v : Fin 6, v = a ∨ v = b ∨ v = c ∨ v = d ∨ v = x ∨ v = y) →
      P = {s(a, b), s(c, d), s(x, y)} := by
    intro a b c d x y hab hcd hxy hcov
    ext e
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro heP
      induction e using Sym2.ind with
      | _ u w =>
        rcases hcov u with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (hP.eq_of_mem_of_mem heP hab
            (Sym2.mem_mk_left u w) (Sym2.mem_mk_left u b))
        · exact Or.inl (hP.eq_of_mem_of_mem heP hab
            (Sym2.mem_mk_left u w) (Sym2.mem_mk_right a u))
        · exact Or.inr (Or.inl (hP.eq_of_mem_of_mem heP hcd
            (Sym2.mem_mk_left u w) (Sym2.mem_mk_left u d)))
        · exact Or.inr (Or.inl (hP.eq_of_mem_of_mem heP hcd
            (Sym2.mem_mk_left u w) (Sym2.mem_mk_right c u)))
        · exact Or.inr (Or.inr (hP.eq_of_mem_of_mem heP hxy
            (Sym2.mem_mk_left u w) (Sym2.mem_mk_left u y)))
        · exact Or.inr (Or.inr (hP.eq_of_mem_of_mem heP hxy
            (Sym2.mem_mk_left u w) (Sym2.mem_mk_right x u)))
    · rintro (rfl | rfl | rfl) <;> assumption
  obtain ⟨w0, hw0_adj, hw0_mem⟩ := hpartner 0
  fin_cases w0
  · simp [fig1Adj, c6Adj] at hw0_adj
  · obtain ⟨w2, hw2_adj, hw2_mem⟩ := hpartner 2
    fin_cases w2
    · simp [fig1Adj, c6Adj] at hw2_adj
    · have h := hP.eq_of_mem_of_mem hw2_mem hw0_mem
        (Sym2.mem_mk_right 2 1) (Sym2.mem_mk_right 0 1)
      simp at h
    · simp [fig1Adj, c6Adj] at hw2_adj
    · left
      obtain ⟨w4, hw4_adj, hw4_mem⟩ := hpartner 4
      fin_cases w4
      · simp [fig1Adj, c6Adj] at hw4_adj
      · simp [fig1Adj, c6Adj] at hw4_adj
      · have h := hP.eq_of_mem_of_mem hw4_mem hw2_mem
          (Sym2.mem_mk_right 4 2) (Sym2.mem_mk_left 2 3)
        simp at h
      · have h := hP.eq_of_mem_of_mem hw4_mem hw2_mem
          (Sym2.mem_mk_right 4 3) (Sym2.mem_mk_right 2 3)
        simp at h
      · simp [fig1Adj, c6Adj] at hw4_adj
      · exact huniq3 0 1 2 3 4 5 hw0_mem hw2_mem hw4_mem (by decide)
    · right; right; right
      obtain ⟨w3, hw3_adj, hw3_mem⟩ := hpartner 3
      fin_cases w3
      · simp [fig1Adj, c6Adj] at hw3_adj
      · simp [fig1Adj, c6Adj] at hw3_adj
      · have h := hP.eq_of_mem_of_mem hw3_mem hw2_mem
          (Sym2.mem_mk_right 3 2) (Sym2.mem_mk_left 2 4)
        simp at h
      · simp [fig1Adj, c6Adj] at hw3_adj
      · have h := hP.eq_of_mem_of_mem hw3_mem hw2_mem
          (Sym2.mem_mk_right 3 4) (Sym2.mem_mk_right 2 4)
        simp at h
      · exact huniq3 0 1 2 4 3 5 hw0_mem hw2_mem hw3_mem (by decide)
    · right; right; left
      obtain ⟨w3, hw3_adj, hw3_mem⟩ := hpartner 3
      fin_cases w3
      · simp [fig1Adj, c6Adj] at hw3_adj
      · simp [fig1Adj, c6Adj] at hw3_adj
      · have h := hP.eq_of_mem_of_mem hw3_mem hw2_mem
          (Sym2.mem_mk_right 3 2) (Sym2.mem_mk_left 2 5)
        simp at h
      · simp [fig1Adj, c6Adj] at hw3_adj
      · exact huniq3 0 1 2 5 3 4 hw0_mem hw2_mem hw3_mem (by decide)
      · have h := hP.eq_of_mem_of_mem hw3_mem hw2_mem
          (Sym2.mem_mk_right 3 5) (Sym2.mem_mk_right 2 5)
        simp at h
  · simp [fig1Adj, c6Adj] at hw0_adj
  · simp [fig1Adj, c6Adj] at hw0_adj
  · simp [fig1Adj, c6Adj] at hw0_adj
  · right; left
    have h50 : s(5, 0) ∈ P := by rwa [Sym2.eq_swap]
    obtain ⟨w1, hw1_adj, hw1_mem⟩ := hpartner 1
    fin_cases w1
    · have h := hP.eq_of_mem_of_mem hw1_mem hw0_mem
        (Sym2.mem_mk_right 1 0) (Sym2.mem_mk_left 0 5)
      simp at h
    · simp [fig1Adj, c6Adj] at hw1_adj
    · obtain ⟨w3, hw3_adj, hw3_mem⟩ := hpartner 3
      fin_cases w3
      · simp [fig1Adj, c6Adj] at hw3_adj
      · simp [fig1Adj, c6Adj] at hw3_adj
      · have h := hP.eq_of_mem_of_mem hw3_mem hw1_mem
          (Sym2.mem_mk_right 3 2) (Sym2.mem_mk_right 1 2)
        simp at h
      · simp [fig1Adj, c6Adj] at hw3_adj
      · exact huniq3 5 0 1 2 3 4 h50 hw1_mem hw3_mem (by decide)
      · have h := hP.eq_of_mem_of_mem hw3_mem hw0_mem
          (Sym2.mem_mk_right 3 5) (Sym2.mem_mk_right 0 5)
        simp at h
    · simp [fig1Adj, c6Adj] at hw1_adj
    · simp [fig1Adj, c6Adj] at hw1_adj
    · simp [fig1Adj, c6Adj] at hw1_adj

private theorem inducesColoring_of_triple {V : Type*} [DecidableEq V]
    (G : ExperimentGraph V) {a₁ b₁ a₂ b₂ a₃ b₃ : V} {vc : V → ℕ}
    (h1 : G.graph.Adj a₁ b₁) (h2 : G.graph.Adj a₂ b₂) (h3 : G.graph.Adj a₃ b₃)
    (hc1a : G.halfColor ⟨(a₁, b₁), h1⟩ = vc a₁) (hc1b : G.halfColor ⟨(b₁, a₁), h1.symm⟩ = vc b₁)
    (hc2a : G.halfColor ⟨(a₂, b₂), h2⟩ = vc a₂) (hc2b : G.halfColor ⟨(b₂, a₂), h2.symm⟩ = vc b₂)
    (hc3a : G.halfColor ⟨(a₃, b₃), h3⟩ = vc a₃) (hc3b : G.halfColor ⟨(b₃, a₃), h3.symm⟩ = vc b₃)
    (huniq : ∀ v : V, ∃! e, e ∈ ({s(a₁, b₁), s(a₂, b₂), s(a₃, b₃)} : Finset (Sym2 V)) ∧ v ∈ e) :
    G.InducesColoring {s(a₁, b₁), s(a₂, b₂), s(a₃, b₃)} vc := by
  rw [inducesColoring_iff, isPerfectMatching_iff]
  refine ⟨⟨fun e he ↦ ?_, huniq⟩, fun v e he heE hv ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact G.graph.mem_edgeSet.mpr h1
    · exact G.graph.mem_edgeSet.mpr h2
    · exact G.graph.mem_edgeSet.mpr h3
  · simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
    · rw [G.colorAt_mk_left_of_mem heE]; exact hc1a
    · rw [G.colorAt_mk_right_of_mem heE]; exact hc1b
    · rw [G.colorAt_mk_left_of_mem heE]; exact hc2a
    · rw [G.colorAt_mk_right_of_mem heE]; exact hc2b
    · rw [G.colorAt_mk_left_of_mem heE]; exact hc3a
    · rw [G.colorAt_mk_right_of_mem heE]; exact hc3b

private theorem fig1_induces_pm1 : figureOneGraph.InducesColoring fig1PM1 (fun _ ↦ 1) :=
  inducesColoring_of_triple figureOneGraph
    (show fig1Adj 0 1 by decide) (show fig1Adj 2 3 by decide) (show fig1Adj 4 5 by decide)
    rfl rfl rfl rfl rfl rfl fun v ↦ by
      fin_cases v
      · exact existsUnique_of_triple (by decide) (by decide) (by decide)
      · exact existsUnique_of_triple (by decide) (by decide) (by decide)
      · rw [show ({s(0, 1), s(2, 3), s(4, 5)} : Finset (Sym2 (Fin 6))) =
            {s(2, 3), s(0, 1), s(4, 5)} by decide]
        exact existsUnique_of_triple (by decide) (by decide) (by decide)
      · rw [show ({s(0, 1), s(2, 3), s(4, 5)} : Finset (Sym2 (Fin 6))) =
            {s(2, 3), s(0, 1), s(4, 5)} by decide]
        exact existsUnique_of_triple (by decide) (by decide) (by decide)
      · rw [show ({s(0, 1), s(2, 3), s(4, 5)} : Finset (Sym2 (Fin 6))) =
            {s(4, 5), s(0, 1), s(2, 3)} by decide]
        exact existsUnique_of_triple (by decide) (by decide) (by decide)
      · rw [show ({s(0, 1), s(2, 3), s(4, 5)} : Finset (Sym2 (Fin 6))) =
            {s(4, 5), s(0, 1), s(2, 3)} by decide]
        exact existsUnique_of_triple (by decide) (by decide) (by decide)

private theorem fig1_induces_pm2 : figureOneGraph.InducesColoring fig1PM2 (fun _ ↦ 0) :=
  inducesColoring_of_triple figureOneGraph
    (show fig1Adj 5 0 by decide) (show fig1Adj 1 2 by decide) (show fig1Adj 3 4 by decide)
    rfl rfl rfl rfl rfl rfl fun v ↦ by
      fin_cases v
      · exact existsUnique_of_triple (by decide) (by decide) (by decide)
      · rw [show ({s(5, 0), s(1, 2), s(3, 4)} : Finset (Sym2 (Fin 6))) =
            {s(1, 2), s(5, 0), s(3, 4)} by decide]
        exact existsUnique_of_triple (by decide) (by decide) (by decide)
      · rw [show ({s(5, 0), s(1, 2), s(3, 4)} : Finset (Sym2 (Fin 6))) =
            {s(1, 2), s(5, 0), s(3, 4)} by decide]
        exact existsUnique_of_triple (by decide) (by decide) (by decide)
      · rw [show ({s(5, 0), s(1, 2), s(3, 4)} : Finset (Sym2 (Fin 6))) =
            {s(3, 4), s(5, 0), s(1, 2)} by decide]
        exact existsUnique_of_triple (by decide) (by decide) (by decide)
      · rw [show ({s(5, 0), s(1, 2), s(3, 4)} : Finset (Sym2 (Fin 6))) =
            {s(3, 4), s(5, 0), s(1, 2)} by decide]
        exact existsUnique_of_triple (by decide) (by decide) (by decide)
      · exact existsUnique_of_triple (by decide) (by decide) (by decide)

private theorem fig1_induces_pm3 : figureOneGraph.InducesColoring fig1PM3 fig1NonMonoVC :=
  inducesColoring_of_triple figureOneGraph
    (show fig1Adj 0 1 by decide) (show fig1Adj 2 5 by decide) (show fig1Adj 3 4 by decide)
    rfl rfl rfl rfl rfl rfl fun v ↦ by
      fin_cases v
      · exact existsUnique_of_triple (by decide) (by decide) (by decide)
      · exact existsUnique_of_triple (by decide) (by decide) (by decide)
      · rw [show ({s(0, 1), s(2, 5), s(3, 4)} : Finset (Sym2 (Fin 6))) =
            {s(2, 5), s(0, 1), s(3, 4)} by decide]
        exact existsUnique_of_triple (by decide) (by decide) (by decide)
      · rw [show ({s(0, 1), s(2, 5), s(3, 4)} : Finset (Sym2 (Fin 6))) =
            {s(3, 4), s(0, 1), s(2, 5)} by decide]
        exact existsUnique_of_triple (by decide) (by decide) (by decide)
      · rw [show ({s(0, 1), s(2, 5), s(3, 4)} : Finset (Sym2 (Fin 6))) =
            {s(3, 4), s(0, 1), s(2, 5)} by decide]
        exact existsUnique_of_triple (by decide) (by decide) (by decide)
      · rw [show ({s(0, 1), s(2, 5), s(3, 4)} : Finset (Sym2 (Fin 6))) =
            {s(2, 5), s(0, 1), s(3, 4)} by decide]
        exact existsUnique_of_triple (by decide) (by decide) (by decide)

private theorem fig1_induces_pm4 : figureOneGraph.InducesColoring fig1PM4 fig1NonMonoVC :=
  inducesColoring_of_triple figureOneGraph
    (show fig1Adj 0 1 by decide) (show fig1Adj 2 4 by decide) (show fig1Adj 3 5 by decide)
    rfl rfl rfl rfl rfl rfl fun v ↦ by
      fin_cases v
      · exact existsUnique_of_triple (by decide) (by decide) (by decide)
      · exact existsUnique_of_triple (by decide) (by decide) (by decide)
      · rw [show ({s(0, 1), s(2, 4), s(3, 5)} : Finset (Sym2 (Fin 6))) =
            {s(2, 4), s(0, 1), s(3, 5)} by decide]
        exact existsUnique_of_triple (by decide) (by decide) (by decide)
      · rw [show ({s(0, 1), s(2, 4), s(3, 5)} : Finset (Sym2 (Fin 6))) =
            {s(3, 5), s(0, 1), s(2, 4)} by decide]
        exact existsUnique_of_triple (by decide) (by decide) (by decide)
      · rw [show ({s(0, 1), s(2, 4), s(3, 5)} : Finset (Sym2 (Fin 6))) =
            {s(2, 4), s(0, 1), s(3, 5)} by decide]
        exact existsUnique_of_triple (by decide) (by decide) (by decide)
      · rw [show ({s(0, 1), s(2, 4), s(3, 5)} : Finset (Sym2 (Fin 6))) =
            {s(3, 5), s(0, 1), s(2, 4)} by decide]
        exact existsUnique_of_triple (by decide) (by decide) (by decide)

private theorem fig1_weights :
    figureOneGraph.matchingWeight fig1PM1 = 1 ∧
    figureOneGraph.matchingWeight fig1PM2 = 1 ∧
    figureOneGraph.matchingWeight fig1PM3 = -1 ∧
    figureOneGraph.matchingWeight fig1PM4 = 1 := by
  have hmem : ∀ (a b : Fin 6), fig1Adj a b →
      figureOneGraph.edgeWeight s(a, b) = fig1Weight s(a, b) := by
    intro a b h
    rw [figureOneGraph.edgeWeight_of_mem (figureOneGraph.graph.mem_edgeSet.mpr h)]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [matchingWeight_eq_prod, fig1PM1, Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton,
      hmem 0 1 (by decide), hmem 2 3 (by decide), hmem 4 5 (by decide)]
    simp [fig1Weight]
  · rw [matchingWeight_eq_prod, fig1PM2, Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton,
      hmem 5 0 (by decide), hmem 1 2 (by decide), hmem 3 4 (by decide)]
    simp [fig1Weight]
  · rw [matchingWeight_eq_prod, fig1PM3, Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton,
      hmem 0 1 (by decide), hmem 2 5 (by decide), hmem 3 4 (by decide)]
    simp [fig1Weight]
  · rw [matchingWeight_eq_prod, fig1PM4, Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton,
      hmem 0 1 (by decide), hmem 2 4 (by decide), hmem 3 5 (by decide)]
    simp [fig1Weight]

/-- Figure 1 (`fig:main_example`, `main.tex:117-162`) is a valid experiment graph (exhibiting
destructive interference `(-1) + 1 = 0` on the feasible non-monochromatic coloring `111001`). -/
theorem figureOneGraph_isValid : figureOneGraph.IsValid := by
  have hne_01 : (fun _ : Fin 6 ↦ 0) ≠ (fun _ : Fin 6 ↦ 1) :=
    fun h ↦ by have := congrFun h 0; norm_num at this
  have hne_1nm : (fun _ : Fin 6 ↦ 1) ≠ fig1NonMonoVC :=
    fun h ↦ by have := congrFun h 3; norm_num [fig1NonMonoVC] at this
  have hne_0nm : (fun _ : Fin 6 ↦ 0) ≠ fig1NonMonoVC :=
    fun h ↦ by have := congrFun h 0; norm_num [fig1NonMonoVC] at this
  rw [isValid_iff]
  refine ⟨fun vc hf hm ↦ ?_, fun vc hnm ↦ ?_⟩
  · obtain ⟨P, hP⟩ := (figureOneGraph.isFeasibleColoring_iff vc).mp hf
    rcases fig1_pm_cases P hP.isPerfectMatching with rfl | rfl | rfl | rfl
    · have hvc : vc = fun _ ↦ 1 := hP.unique fig1_induces_pm1
      subst hvc
      have hset : figureOneGraph.matchingsOfColoring (fun _ ↦ 1) = {fig1PM1} := by
        ext Q
        simp only [mem_matchingsOfColoring_iff, Finset.mem_singleton]
        constructor
        · intro hQ
          rcases fig1_pm_cases Q hQ.isPerfectMatching with rfl | rfl | rfl | rfl
          · rfl
          · exact (hne_01 (hQ.unique fig1_induces_pm2).symm).elim
          · exact (hne_1nm (hQ.unique fig1_induces_pm3)).elim
          · exact (hne_1nm (hQ.unique fig1_induces_pm4)).elim
        · rintro rfl; exact fig1_induces_pm1
      rw [coloringWeight_eq_sum, hset, Finset.sum_singleton]
      exact fig1_weights.1
    · have hvc : vc = fun _ ↦ 0 := hP.unique fig1_induces_pm2
      subst hvc
      have hset : figureOneGraph.matchingsOfColoring (fun _ ↦ 0) = {fig1PM2} := by
        ext Q
        simp only [mem_matchingsOfColoring_iff, Finset.mem_singleton]
        constructor
        · intro hQ
          rcases fig1_pm_cases Q hQ.isPerfectMatching with rfl | rfl | rfl | rfl
          · exact (hne_01 (hQ.unique fig1_induces_pm1)).elim
          · rfl
          · exact (hne_0nm (hQ.unique fig1_induces_pm3)).elim
          · exact (hne_0nm (hQ.unique fig1_induces_pm4)).elim
        · rintro rfl; exact fig1_induces_pm2
      rw [coloringWeight_eq_sum, hset, Finset.sum_singleton]
      exact fig1_weights.2.1
    · exfalso
      have hvc : vc = fig1NonMonoVC := hP.unique fig1_induces_pm3
      subst hvc
      have := (Graph.isMonochromaticColoring_def fig1NonMonoVC).mp hm 0 3
      norm_num [fig1NonMonoVC] at this
    · exfalso
      have hvc : vc = fig1NonMonoVC := hP.unique fig1_induces_pm4
      subst hvc
      have := (Graph.isMonochromaticColoring_def fig1NonMonoVC).mp hm 0 3
      norm_num [fig1NonMonoVC] at this
  · by_cases hf : figureOneGraph.IsFeasibleColoring vc
    · obtain ⟨P, hP⟩ := (figureOneGraph.isFeasibleColoring_iff vc).mp hf
      rcases fig1_pm_cases P hP.isPerfectMatching with rfl | rfl | rfl | rfl
      · rw [hP.unique fig1_induces_pm1] at hnm
        exact (hnm (Graph.isMonochromaticColoring_const _ 1)).elim
      · rw [hP.unique fig1_induces_pm2] at hnm
        exact (hnm (Graph.isMonochromaticColoring_const _ 0)).elim
      · have hvc : vc = fig1NonMonoVC := hP.unique fig1_induces_pm3
        subst hvc
        have hset : figureOneGraph.matchingsOfColoring fig1NonMonoVC = {fig1PM3, fig1PM4} := by
          ext Q
          simp only [mem_matchingsOfColoring_iff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hQ
            rcases fig1_pm_cases Q hQ.isPerfectMatching with rfl | rfl | rfl | rfl
            · exact (hne_1nm (hQ.unique fig1_induces_pm1).symm).elim
            · exact (hne_0nm (hQ.unique fig1_induces_pm2).symm).elim
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact fig1_induces_pm3
            · exact fig1_induces_pm4
        rw [coloringWeight_eq_sum, hset, Finset.sum_pair (by decide),
          fig1_weights.2.2.1, fig1_weights.2.2.2]
        ring
      · have hvc : vc = fig1NonMonoVC := hP.unique fig1_induces_pm4
        subst hvc
        have hset : figureOneGraph.matchingsOfColoring fig1NonMonoVC = {fig1PM3, fig1PM4} := by
          ext Q
          simp only [mem_matchingsOfColoring_iff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hQ
            rcases fig1_pm_cases Q hQ.isPerfectMatching with rfl | rfl | rfl | rfl
            · exact (hne_1nm (hQ.unique fig1_induces_pm1).symm).elim
            · exact (hne_0nm (hQ.unique fig1_induces_pm2).symm).elim
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact fig1_induces_pm3
            · exact fig1_induces_pm4
        rw [coloringWeight_eq_sum, hset, Finset.sum_pair (by decide),
          fig1_weights.2.2.1, fig1_weights.2.2.2]
        ring
    · exact figureOneGraph.coloringWeight_eq_zero_of_not_feasible hf

/-- Figure 1 (`fig:main_example`) has dimension `2`. -/
theorem figureOneGraph_dimension : figureOneGraph.dimension = 2 := by
  rw [figureOneGraph_isValid.dimension_eq_card_feasibleMonoColors]
  have hset : figureOneGraph.feasibleMonoColors = {0, 1} := by
    ext c
    rw [figureOneGraph.mem_feasibleMonoColors_iff c]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hf
      obtain ⟨P, hP⟩ := (figureOneGraph.isFeasibleColoring_iff _).mp hf
      rcases fig1_pm_cases P hP.isPerfectMatching with rfl | rfl | rfl | rfl
      · exact Or.inr (congrFun (hP.unique fig1_induces_pm1) 0)
      · exact Or.inl (congrFun (hP.unique fig1_induces_pm2) 0)
      · exfalso
        have hEq := hP.unique fig1_induces_pm3
        have h0 := congrFun hEq 0
        have h3 := congrFun hEq 3
        norm_num [fig1NonMonoVC] at h0 h3
        omega
      · exfalso
        have hEq := hP.unique fig1_induces_pm4
        have h0 := congrFun hEq 0
        have h3 := congrFun hEq 3
        norm_num [fig1NonMonoVC] at h0 h3
        omega
    · rintro (rfl | rfl)
      · exact (figureOneGraph.isFeasibleColoring_iff _).mpr ⟨fig1PM2, fig1_induces_pm2⟩
      · exact (figureOneGraph.isFeasibleColoring_iff _).mpr ⟨fig1PM1, fig1_induces_pm1⟩
  rw [hset]
  decide

/-! ### 4. Upstream Bridge to `PaperLib.Combinatorics.SimpleGraph.Ghz.Basic` -/

/-- Bridge to `PaperLib.Combinatorics.SimpleGraph.Ghz.Basic`: for any finite simple graph `G` on
`n > 4` vertices, its monochromatic GHZ matching index satisfies `G.matchingIndex < n / √2`. -/
theorem simpleGraph_matchingIndex_lt_div_sqrt_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hn : 4 < Fintype.card V) :
    (G.matchingIndex : ℝ) < (Fintype.card V : ℝ) / Real.sqrt 2 := by
  classical
  let H := Graph.ofSimpleGraph G
  have hidx : G.matchingIndex = H.matchingIndex := SimpleGraph.matchingIndex_def G
  have hEfin : Finite E(H) := by
    have : E(H) = G.edgeSet := rfl
    rw [this]
    infer_instance
  obtain ⟨c, w, hGhz, hdim⟩ := H.exists_isGhzGraph_ghzDimension_eq_matchingIndex
  let EG : ExperimentGraph V :=
    { graph := G
      halfColor := fun d ↦ c d.edge
      weight := fun e ↦ w e.1
      weight_ne_zero := fun e ↦ hGhz.weight_ne_zero (show e.1 ∈ E(H) from e.2) }
  have hinc_iff : ∀ (e : Sym2 V) (v : V), H.Inc e v ↔ e ∈ G.edgeSet ∧ v ∈ e := by
    intro e v
    constructor
    · rintro ⟨w, hlink⟩
      rcases hlink with ⟨rfl, heG⟩
      exact ⟨heG, Sym2.mem_mk_left v w⟩
    · rintro ⟨heG, hve⟩
      exact ⟨hve.other, (Sym2.other_spec hve).symm, heG⟩
  have hnoloop : ∀ (e : Sym2 V) (x : V), ¬ H.IsLoopAt e x := by
    rintro e x ⟨rfl, heG⟩
    exact G.loopless.irrefl x (G.mem_edgeSet.mp heG)
  have hmatch_bij : ∀ vc : V → ℕ,
      EG.coloringWeight vc = H.coloringWeight c w (fun v : V(H) ↦ vc v.1) ∧
      (EG.IsFeasibleColoring vc ↔
        (H.matchingsOfColoring c (fun v : V(H) ↦ vc v.1)).Nonempty) := by
    intro vc
    let toSet : Finset (Sym2 V) → Set E(H) := fun P ↦ {e : E(H) | e.1 ∈ P}
    have hmem_iff : ∀ P : Finset (Sym2 V),
        P ∈ EG.matchingsOfColoring vc ↔
          (∀ e ∈ P, e ∈ G.edgeSet) ∧
          toSet P ∈ H.matchingsOfColoring c (fun v : V(H) ↦ vc v.1) := by
      intro P
      rw [EG.mem_matchingsOfColoring_iff, inducesColoring_iff, isPerfectMatching_iff,
        H.mem_matchingsOfColoring_iff, Graph.isPerfectMatching_def, Graph.isMatching_def]
      constructor
      · rintro ⟨⟨hsub, huniq⟩, hcol⟩
        refine ⟨hsub, ⟨⟨fun e _ x ↦ hnoloop e.1 x, fun e₁ he₁ e₂ he₂ hne x ⟨hx₁, hx₂⟩ ↦ ?_⟩, ?_⟩,
          ?_⟩
        · have hve₁ : x ∈ e₁.1 := ((hinc_iff e₁.1 x).mp hx₁).2
          have hve₂ : x ∈ e₂.1 := ((hinc_iff e₂.1 x).mp hx₂).2
          obtain ⟨g, _, hgu⟩ := huniq x
          exact hne (Subtype.ext ((hgu e₁.1 ⟨he₁, hve₁⟩).trans (hgu e₂.1 ⟨he₂, hve₂⟩).symm))
        · intro v
          obtain ⟨e, ⟨heP, hve⟩, _⟩ := huniq v.1
          exact ⟨⟨e, hsub e heP⟩, heP, (hinc_iff e v.1).mpr ⟨hsub e heP, hve⟩⟩
        · intro v
          obtain ⟨e, ⟨heP, hve⟩, _⟩ := huniq v.1
          refine ⟨⟨e, hsub e heP⟩, heP, (hinc_iff e v.1).mpr ⟨hsub e heP, hve⟩, ?_⟩
          have hc1 := hcol v.1 e heP (hsub e heP) hve
          have hce : EG.colorAt (hsub e heP) hve = c e := by
            have hadj : G.Adj v.1 hve.other := by
              rw [← G.mem_edgeSet, Sym2.other_spec hve]
              exact hsub e heP
            have h1 := EG.colorAt_congr (Sym2.other_spec hve).symm (hsub e heP)
              (G.mem_edgeSet.mpr hadj) hve (Sym2.mem_mk_left v.1 hve.other)
            rw [h1, EG.colorAt_mk_left hadj]
            change c s(v.1, hve.other) = c e
            rw [Sym2.other_spec hve]
          exact hce.symm.trans hc1
      · rintro ⟨hsub, ⟨⟨_, hdisj⟩, _⟩, hall⟩
        refine ⟨⟨hsub, fun v ↦ ?_⟩, fun v e heP heE hve ↦ ?_⟩
        · obtain ⟨⟨e, heH⟩, heP, hinc, _⟩ := hall ⟨v, trivial⟩
          have hve : v ∈ e := ((hinc_iff e v).mp hinc).2
          refine ⟨e, ⟨heP, hve⟩, fun f ⟨hfP, hvf⟩ ↦ ?_⟩
          by_contra hne
          exact hdisj ⟨f, hsub f hfP⟩ hfP ⟨e, heH⟩ heP
            (fun h ↦ hne (congrArg Subtype.val h)) v
            ⟨(hinc_iff f v).mpr ⟨hsub f hfP, hvf⟩, hinc⟩
        · obtain ⟨⟨f, hfH⟩, hfP, hinc, hcf⟩ := hall ⟨v, trivial⟩
          have heq : e = f := by
            by_contra hne
            exact hdisj ⟨e, heE⟩ heP ⟨f, hfH⟩ hfP
              (fun h ↦ hne (congrArg Subtype.val h)) v
              ⟨(hinc_iff e v).mpr ⟨heE, hve⟩, hinc⟩
          have hadj : G.Adj v hve.other := by rwa [← G.mem_edgeSet, Sym2.other_spec hve]
          have h1 := EG.colorAt_congr (Sym2.other_spec hve).symm heE
            (G.mem_edgeSet.mpr hadj) hve (Sym2.mem_mk_left v hve.other)
          rw [h1, EG.colorAt_mk_left hadj]
          change c s(v, hve.other) = vc v
          rw [Sym2.other_spec hve, heq]
          exact hcf
    constructor
    · rw [coloringWeight_eq_sum, H.coloringWeight_def]
      refine Finset.sum_bij (fun P _ ↦ toSet P) ?_ ?_ ?_ ?_
      · intro P hP
        rw [Set.Finite.mem_toFinset]
        exact ((hmem_iff P).mp hP).2
      · intro P₁ hP₁ P₂ hP₂ hEq
        have hsub1 := ((hmem_iff P₁).mp hP₁).1
        have hsub2 := ((hmem_iff P₂).mp hP₂).1
        ext e
        constructor
        · intro he1
          have h1 : (⟨e, hsub1 e he1⟩ : E(H)) ∈ toSet P₁ := he1
          rw [hEq] at h1
          exact h1
        · intro he2
          have h2 : (⟨e, hsub2 e he2⟩ : E(H)) ∈ toSet P₂ := he2
          rw [← hEq] at h2
          exact h2
      · intro M hM
        rw [Set.Finite.mem_toFinset] at hM
        let P : Finset (Sym2 V) := Finset.univ.filter (fun e ↦ ∃ he : e ∈ E(H), ⟨e, he⟩ ∈ M)
        have hsubP : ∀ e ∈ P, e ∈ G.edgeSet := by
          intro e he
          obtain ⟨heH, _⟩ := (Finset.mem_filter.mp he).2
          exact heH
        have htoSet : toSet P = M := by
          ext ⟨e, heH⟩
          simp [toSet, P]
        refine ⟨P, (hmem_iff P).mpr ⟨hsubP, htoSet.symm ▸ hM⟩, htoSet⟩
      · intro P hP
        have hsub := ((hmem_iff P).mp hP).1
        rw [matchingWeight_eq_prod, H.matchingWeight_def]
        refine Finset.prod_bij (fun e he ↦ ⟨e, hsub e he⟩) ?_ ?_ ?_ ?_
        · intro e he
          rw [Set.Finite.mem_toFinset]
          exact he
        · intro _ _ _ _ h
          exact congrArg Subtype.val h
        · intro ⟨e, heH⟩ heM
          rw [Set.Finite.mem_toFinset] at heM
          exact ⟨e, heM, rfl⟩
        · intro e he
          exact EG.edgeWeight_of_mem (hsub e he)
    · rw [EG.isFeasibleColoring_iff_nonempty]
      constructor
      · rintro ⟨P, hP⟩
        exact ⟨toSet P, ((hmem_iff P).mp hP).2⟩
      · rintro ⟨M, hM⟩
        let P : Finset (Sym2 V) := Finset.univ.filter (fun e ↦ ∃ he : e ∈ E(H), ⟨e, he⟩ ∈ M)
        have hsubP : ∀ e ∈ P, e ∈ G.edgeSet := by
          intro e he
          obtain ⟨heH, _⟩ := (Finset.mem_filter.mp he).2
          exact heH
        have htoSet : toSet P = M := by
          ext ⟨e, heH⟩
          simp [toSet, P]
        exact ⟨P, (hmem_iff P).mpr ⟨hsubP, htoSet.symm ▸ hM⟩⟩
  have hmono_iff : ∀ vc : V → ℕ,
      Graph.IsMonochromaticColoring vc ↔
        Graph.IsMonochromaticColoring (fun v : V(H) ↦ vc v.1) := by
    intro vc
    simp only [Graph.isMonochromaticColoring_def]
    exact ⟨fun h u v ↦ h u.1 v.1, fun h u v ↦ h ⟨u, trivial⟩ ⟨v, trivial⟩⟩
  have hEG_val : EG.IsValid := by
    rw [isValid_iff]
    refine ⟨fun vc hf hm ↦ ?_, fun vc hnm ↦ ?_⟩
    · rw [(hmatch_bij vc).1]
      exact hGhz.monochromatic_weight_eq_one ((hmatch_bij vc).2.mp hf) ((hmono_iff vc).mp hm)
    · rw [(hmatch_bij vc).1]
      exact hGhz.nonmonochromatic_weight_eq_zero (fun hm ↦ hnm ((hmono_iff vc).mpr hm))
  have hEG_dim : EG.dimension = H.ghzDimension c := by
    rw [hEG_val.dimension_eq_ncard, H.ghzDimension_def]
    refine Set.ncard_congr (fun vc _ ↦ (fun v : V(H) ↦ vc v.1)) ?_ ?_ ?_
    · intro vc hvc
      rw [mem_feasibleMonoColorings_iff] at hvc
      rw [H.mem_feasibleMonochromaticColorings_iff]
      exact ⟨(hmatch_bij vc).2.mp hvc.1, (hmono_iff vc).mp hvc.2⟩
    · intro vc₁ vc₂ _ _ hEq
      funext v
      exact congrFun hEq ⟨v, trivial⟩
    · intro f hf
      rw [H.mem_feasibleMonochromaticColorings_iff] at hf
      let vc : V → ℕ := fun v ↦ f ⟨v, trivial⟩
      refine ⟨vc, ?_, by funext ⟨v, hv⟩; rfl⟩
      rw [mem_feasibleMonoColorings_iff]
      exact ⟨(hmatch_bij vc).2.mpr hf.1, (hmono_iff vc).mpr hf.2⟩
  rw [hidx, ← hdim, ← hEG_dim]
  exact EG.dimension_lt_div_sqrt_two hEG_val hn

end Papers.arxiv_2304_06407
