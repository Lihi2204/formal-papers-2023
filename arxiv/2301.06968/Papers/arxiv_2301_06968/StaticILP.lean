module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jannick Borowitz, Ernestine Großmann,
   Christian Schulz, "Engineering Fully Dynamic $\Delta$-Orientation Algorithms",
   arXiv:2301.06968, https://arxiv.org/abs/2301.06968. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2301_06968.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Static Optimal $\Delta$-Orientation ILP and LP Relaxation

This module formalizes Section 3.1 (`sec:ilp`) of Borowitz, Großmann, and Schulz,
*Engineering Fully Dynamic $\Delta$-Orientation Algorithms* (`arXiv:2301.06968`):

1. **Exact Integer Linear Program (Section 3.1, lines 405–415)**:
   - `IsILPFeasible`, `ilpFeasibleEquivCOrientation`, `ilpOptimum`, `ilpOptimum_eq_minMaxOutDegree`:
     feasible binary solutions `(x, φ)` of the paper's ILP correspond bijectively to
     $\phi$-orientations of `G`, so minimizing $\phi$ computes the exact optimal maximum
     out-degree `minMaxOutDegree G`.
2. **Linear Programming Relaxation and Rounding (Section 3.1, lines 417–419)**:
   - `IsLPFeasible`, `IsILPFeasible.toLPFeasible`, `lpOptimum_le_minMaxOutDegree`: relaxing
     `e_{(u,v)} ∈ {0, 1}` to `[0, 1]` yields a valid lower bound on `minMaxOutDegree G`.
   - `ceilRoundDigraph`, `ceilRound_not_orientation_counterexample`: verifies that the literal
     rounding rule `⌈e_{(u,v)}⌉ = 1` (with tie-breaking only at `0.5`) selects both directions
     on fractional solutions such as `(1/3, 2/3)` on $K_2$ (documented in `README.md` under
     `## Formalization Notes`).
   - `IsTieBreaker`, `thresholdRoundDigraph`, `thresholdRound_isCOrientation`,
     `thresholdRound_eq_digraphOfILP`: half-threshold rounding (`e_{(u,v)} > 1/2`, with arbitrary
     antisymmetric tie-breaking at `1/2`) always yields a valid orientation of `G` with maximum
     out-degree at most `⌊2 φ⌋₊` (a 2-approximation of the LP optimum) and is exact on integral
     solutions.
-/

public section

namespace Papers.arxiv_2301_06968

open Finset

/-! ### 1. Integer Linear Program for Optimal Static Edge Orientations -/

section ILP

variable {V : Type*} [Fintype V]

/-- Feasibility of a variable assignment `x : V → V → ℝ` and objective value `φ : ℕ` in the
static edge-orientation integer linear program (Section 3.1). For non-edges `{u, v} ∉ E`,
`x u v = 0` (so `x u u = 0` automatically and `∑ v, x u v = ∑ v ∈ V \ {u}, x u v`). -/
def IsILPFeasible (G : SimpleGraph V) (x : V → V → ℝ) (φ : ℕ) : Prop :=
  (∀ u v, ¬ G.Adj u v → x u v = 0) ∧
  (∀ u v, G.Adj u v → x u v = 0 ∨ x u v = 1) ∧
  (∀ u v, G.Adj u v → x u v + x v u = 1) ∧
  (∀ u, ∑ v : V, x u v ≤ (φ : ℝ))

/-- On any feasible ILP solution, `∑ v ∈ Finset.univ.erase u, x u v` equals `∑ v, x u v` and is
bounded by `φ`, matching the displayed constraint in Section 3.1. -/
theorem IsILPFeasible.sum_erase_le [DecidableEq V] {G : SimpleGraph V} {x : V → V → ℝ} {φ : ℕ}
    (hx : IsILPFeasible G x φ) (u : V) :
    ∑ v ∈ Finset.univ.erase u, x u v ≤ (φ : ℝ) := by
  have huu : x u u = 0 := hx.1 u u (G.loopless.irrefl u)
  have hsum : ∑ v ∈ Finset.univ.erase u, x u v = ∑ v : V, x u v := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), huu, zero_add]
  rw [hsum]
  exact hx.2.2.2 u

/-- Indicator assignment `x_{(u,v)} ∈ {0, 1}` associated with a digraph `D`. -/
noncomputable def indicatorOfDigraph (D : Digraph V) : V → V → ℝ := by
  classical
  exact fun u v ↦ if D.Adj u v then 1 else 0

/-- Digraph extracted from an assignment `x` by taking arcs with `x u v = 1`. -/
def digraphOfILP (x : V → V → ℝ) : Digraph V where
  Adj u v := x u v = 1

/-- Every `φ`-orientation of `G` induces a feasible ILP solution with objective `φ`. -/
theorem IsCOrientation.toILPFeasible {D : Digraph V} {G : SimpleGraph V} {φ : ℕ}
    (hD : IsCOrientation D G φ) :
    IsILPFeasible G (indicatorOfDigraph D) φ := by
  classical
  have hDori : IsOrientationOf D G := hD.isOrientationOf
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v hnadj
    have hndir : ¬ D.Adj u v := fun h ↦ hnadj (hDori.adj_of_dir h)
    simp [indicatorOfDigraph, hndir]
  · intro u v _
    by_cases h : D.Adj u v <;> simp [indicatorOfDigraph, h]
  · intro u v huv
    rcases (hDori.adj_iff u v).1 huv with hdir | hrev
    · have hnrev : ¬ D.Adj v u := hDori.not_adj_symm hdir
      simp [indicatorOfDigraph, hdir, hnrev]
    · have hndir : ¬ D.Adj u v := hDori.not_adj_symm hrev
      simp [indicatorOfDigraph, hndir, hrev]
  · intro u
    have hsum : ∑ v : V, indicatorOfDigraph D u v = (outDegree D u : ℝ) := by
      rw [outDegree_eq_card_outNeighbors, outNeighbors_eq_filter]
      simp only [indicatorOfDigraph, Finset.sum_boole]
    rw [hsum]
    exact_mod_cast (isCOrientation_iff.1 hD).2 u

/-- Every feasible ILP solution `(x, φ)` induces a `φ`-orientation of `G` (Section 3.1). -/
theorem IsILPFeasible.toCOrientation {G : SimpleGraph V} {x : V → V → ℝ} {φ : ℕ}
    (hx : IsILPFeasible G x φ) :
    IsCOrientation (digraphOfILP x) G φ := by
  classical
  have hzero_or_one : ∀ u v, x u v = 0 ∨ x u v = 1 := fun u v ↦ by
    by_cases h : G.Adj u v
    · exact hx.2.1 u v h
    · exact Or.inl (hx.1 u v h)
  refine IsCOrientation.of_maxOutDegree_le ?_ ?_
  · rw [isOrientationOf_iff]
    constructor
    · rintro u v ⟨h1, h2⟩
      by_cases hadj : G.Adj u v
      · have hsum := hx.2.2.1 u v hadj
        change x u v = 1 at h1
        change x v u = 1 at h2
        linarith
      · have h0 := hx.1 u v hadj
        change x u v = 1 at h1
        linarith
    · intro u v
      constructor
      · intro huv
        have hsum := hx.2.2.1 u v huv
        rcases hx.2.1 u v huv with h0 | h1
        · exact Or.inr (show x v u = 1 by linarith)
        · exact Or.inl h1
      · rintro (h1 | h1)
        · by_contra hnadj
          have h0 := hx.1 u v hnadj
          change x u v = 1 at h1
          linarith
        · by_contra hnadj
          have h0 := hx.1 v u (fun h ↦ hnadj h.symm)
          change x v u = 1 at h1
          linarith
  · rw [maxOutDegree_le_iff]
    intro u
    have hsum : ∑ v : V, x u v = (outDegree (digraphOfILP x) u : ℝ) := by
      rw [outDegree_eq_card_outNeighbors, outNeighbors_eq_filter]
      have hite : ∀ v : V, x u v = if (digraphOfILP x).Adj u v then (1 : ℝ) else 0 := by
        intro v
        rcases hzero_or_one u v with h0 | h1
        · simp [digraphOfILP, h0]
        · simp [digraphOfILP, h1]
      simp_rw [hite]
      simp only [Finset.sum_boole]
    have hle : (outDegree (digraphOfILP x) u : ℝ) ≤ (φ : ℝ) := hsum ▸ hx.2.2.2 u
    exact_mod_cast hle

/-- **ILP–Orientation Bijection (Section 3.1)**: feasible binary solutions `(x, φ)` of the static
ILP are in bijection with `φ`-orientations of `G`. -/
noncomputable def ilpFeasibleEquivCOrientation (G : SimpleGraph V) (φ : ℕ) :
    {x : V → V → ℝ // IsILPFeasible G x φ} ≃ {D : Digraph V // IsCOrientation D G φ} where
  toFun x := ⟨digraphOfILP x.1, x.2.toCOrientation⟩
  invFun D := ⟨indicatorOfDigraph D.1, D.2.toILPFeasible⟩
  left_inv := by
    rintro ⟨x, hx⟩
    ext u v
    by_cases hadj : G.Adj u v
    · rcases hx.2.1 u v hadj with h0 | h1
      · simp [indicatorOfDigraph, digraphOfILP, h0]
      · simp [indicatorOfDigraph, digraphOfILP, h1]
    · have h0 := hx.1 u v hadj
      simp [indicatorOfDigraph, digraphOfILP, h0]
  right_inv := by
    rintro ⟨D, hD⟩
    ext u v
    by_cases h : D.Adj u v <;> simp [indicatorOfDigraph, digraphOfILP, h]

/-- Optimal objective value of the static edge-orientation ILP (Section 3.1). -/
noncomputable def ilpOptimum (G : SimpleGraph V) : ℕ :=
  sInf {φ : ℕ | ∃ x : V → V → ℝ, IsILPFeasible G x φ}

/-- **ILP Exactness Theorem (Section 3.1)**: minimizing $\phi$ in the static ILP computes the
exact minimum maximum out-degree `minMaxOutDegree G`. -/
theorem ilpOptimum_eq_minMaxOutDegree (G : SimpleGraph V) :
    ilpOptimum G = minMaxOutDegree G := by
  apply le_antisymm
  · obtain ⟨D, hD⟩ := exists_isCOrientation_minMaxOutDegree G
    exact Nat.sInf_le ⟨indicatorOfDigraph D, hD.toILPFeasible⟩
  · have hne : {φ : ℕ | ∃ x : V → V → ℝ, IsILPFeasible G x φ}.Nonempty := by
      obtain ⟨D, hD⟩ := exists_isCOrientation_minMaxOutDegree G
      exact ⟨minMaxOutDegree G, indicatorOfDigraph D, hD.toILPFeasible⟩
    obtain ⟨x, hx⟩ := Nat.sInf_mem hne
    exact minMaxOutDegree_le_iff.2 ⟨digraphOfILP x, hx.toCOrientation⟩

end ILP

/-! ### 2. LP Relaxation, Ceiling-Rounding Counterexample, and 2-Approximate Threshold Rounding -/

section LPRelaxation

variable {V : Type*} [Fintype V]

/-- Feasibility in the linear programming relaxation of the static edge-orientation ILP
(Section 3.1, lines 417–419): binary constraints `e_{(u,v)} ∈ {0, 1}` are relaxed to
`e_{(u,v)} ∈ [0, 1]`. -/
def IsLPFeasible (G : SimpleGraph V) (x : V → V → ℝ) (φ : ℝ) : Prop :=
  (∀ u v, ¬ G.Adj u v → x u v = 0) ∧
  (∀ u v, 0 ≤ x u v ∧ x u v ≤ 1) ∧
  (∀ u v, G.Adj u v → x u v + x v u = 1) ∧
  (∀ u, ∑ v : V, x u v ≤ φ)

/-- Characterization of `IsLPFeasible`. -/
theorem isLPFeasible_iff {G : SimpleGraph V} {x : V → V → ℝ} {φ : ℝ} :
    IsLPFeasible G x φ ↔
      (∀ u v, ¬ G.Adj u v → x u v = 0) ∧
      (∀ u v, 0 ≤ x u v ∧ x u v ≤ 1) ∧
      (∀ u v, G.Adj u v → x u v + x v u = 1) ∧
      (∀ u, ∑ v : V, x u v ≤ φ) :=
  Iff.rfl

/-- Every feasible ILP solution is feasible for the LP relaxation with the same objective value. -/
theorem IsILPFeasible.toLPFeasible {G : SimpleGraph V} {x : V → V → ℝ} {φ : ℕ}
    (hx : IsILPFeasible G x φ) :
    IsLPFeasible G x (φ : ℝ) := by
  refine ⟨hx.1, fun u v ↦ ?_, hx.2.2.1, hx.2.2.2⟩
  by_cases hadj : G.Adj u v
  · rcases hx.2.1 u v hadj with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num
  · rw [hx.1 u v hadj]; norm_num

/-- Every `c`-orientation induces a feasible LP relaxation solution with objective `(c : ℝ)`. -/
theorem exists_lpFeasible_of_isCOrientation {D : Digraph V} {G : SimpleGraph V} {c : ℕ}
    (hD : IsCOrientation D G c) :
    ∃ x : V → V → ℝ, IsLPFeasible G x (c : ℝ) :=
  ⟨indicatorOfDigraph D, hD.toILPFeasible.toLPFeasible⟩

/-- Optimal value of the LP relaxation on a finite simple graph `G` (Section 3.1). -/
noncomputable def lpOptimum (G : SimpleGraph V) : ℝ :=
  sInf {φ : ℝ | ∃ x : V → V → ℝ, IsLPFeasible G x φ}

/-- Every LP-feasible objective value on a nonempty finite graph is nonnegative. -/
theorem lpFeasible_nonneg [Nonempty V] {G : SimpleGraph V} {x : V → V → ℝ} {φ : ℝ}
    (hx : IsLPFeasible G x φ) : 0 ≤ φ := by
  obtain ⟨u⟩ := ‹Nonempty V›
  have hsum : 0 ≤ ∑ v : V, x u v := Finset.sum_nonneg fun v _ ↦ (hx.2.1 u v).1
  exact hsum.trans (hx.2.2.2 u)

/-- **LP relaxation lower bound (Section 3.1)**: on any nonempty finite simple graph, the LP
relaxation optimum is at most `minMaxOutDegree G`. -/
theorem lpOptimum_le_minMaxOutDegree [Nonempty V] (G : SimpleGraph V) :
    lpOptimum G ≤ (minMaxOutDegree G : ℝ) := by
  obtain ⟨D, hD⟩ := exists_isCOrientation_minMaxOutDegree G
  refine csInf_le ⟨0, fun φ ⟨x, hx⟩ ↦ lpFeasible_nonneg hx⟩ ?_
  exact exists_lpFeasible_of_isCOrientation hD

/-- Literal ceiling-rounding digraph from Section 3.1 (line 418): includes directed arc `(u, v)`
whenever `{u, v} ∈ E` and `⌈x u v⌉ = 1`. -/
def ceilRoundDigraph (G : SimpleGraph V) (x : V → V → ℝ) : Digraph V where
  Adj u v := G.Adj u v ∧ ⌈x u v⌉ = (1 : ℤ)

/-- **Section 3.1 rounding discrepancy counterexample**: on $K_2$, the LP-feasible solution
`x 0 1 = 1/3`, `x 1 0 = 2/3` (`φ = 2/3`) has no `0.5` tie, yet `⌈1/3⌉ = ⌈2/3⌉ = 1`, so the
literal ceiling-rounding rule includes both `(0, 1)` and `(1, 0)` and fails to produce an
orientation. -/
theorem ceilRound_not_orientation_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let x : Fin 2 → Fin 2 → ℝ := fun u v ↦
      if u = 0 ∧ v = 1 then (1 : ℝ) / 3
      else if u = 1 ∧ v = 0 then (2 : ℝ) / 3
      else 0
    IsLPFeasible G x ((2 : ℝ) / 3) ∧
      (∀ u v : Fin 2, G.Adj u v → x u v ≠ (1 : ℝ) / 2) ∧
      ¬ IsOrientationOf (ceilRoundDigraph G x) G := by
  intro G x
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro u v hnadj
    fin_cases u <;> fin_cases v <;> simp [G, x] at hnadj ⊢
  · intro u v
    fin_cases u <;> fin_cases v <;> simp [x] <;> norm_num
  · intro u v huv
    fin_cases u <;> fin_cases v <;> simp [G, x] at huv ⊢ <;> norm_num
  · intro u
    fin_cases u
    · simp [x]; norm_num
    · simp [x]
  · intro u v huv
    fin_cases u <;> fin_cases v
    · simp [G] at huv
    · simp [x]
    · simp [x]; norm_num
    · simp [G] at huv
  · intro hori
    have h01 : (ceilRoundDigraph G x).Adj 0 1 := by
      refine ⟨by simp [G], ?_⟩
      change ⌈(1 : ℝ) / 3⌉ = 1
      rw [Int.ceil_eq_iff]
      norm_num
    have h10 : (ceilRoundDigraph G x).Adj 1 0 := by
      refine ⟨by simp [G], ?_⟩
      change ⌈(2 : ℝ) / 3⌉ = 1
      rw [Int.ceil_eq_iff]
      norm_num
    exact hori.not_adj_symm h01 h10

/-- A tie-breaking relation selects exactly one ordered direction for every pair of distinct
vertices (modeling arbitrary or random tie-breaking when `x u v = x v u = 1/2`). -/
def IsTieBreaker (tie : V → V → Prop) : Prop :=
  ∀ u v : V, u ≠ v → (tie u v ↔ ¬ tie v u)

omit [Fintype V] in
/-- Strict linear order `<` is a valid tie-breaker. -/
theorem isTieBreaker_lt [LinearOrder V] : IsTieBreaker (· < · : V → V → Prop) := by
  intro u v hne
  constructor
  · intro hlt hgt; exact lt_asymm hlt hgt
  · intro hngt
    rcases lt_trichotomy u v with hlt | heq | hgt
    · exact hlt
    · exact (hne heq).elim
    · exact (hngt hgt).elim

/-- Half-threshold LP rounding digraph (repaired Section 3.1 rounding): selects directed arc
`(u, v)` whenever `x u v > 1/2`, breaking exact ties `x u v = x v u = 1/2` by `tie`. -/
def thresholdRoundDigraph (G : SimpleGraph V) (x : V → V → ℝ) (tie : V → V → Prop) :
    Digraph V where
  Adj u v := G.Adj u v ∧ ((1 : ℝ) / 2 < x u v ∨ (x u v = (1 : ℝ) / 2 ∧ tie u v))

/-- Half-threshold LP rounding always produces a valid orientation of `G`. -/
theorem thresholdRound_isOrientationOf {G : SimpleGraph V} {x : V → V → ℝ} {φ : ℝ}
    (hx : IsLPFeasible G x φ) {tie : V → V → Prop} (htie : IsTieBreaker tie) :
    IsOrientationOf (thresholdRoundDigraph G x tie) G := by
  rw [isOrientationOf_iff]
  constructor
  · rintro u v ⟨⟨huv, h1⟩, ⟨_, h2⟩⟩
    have hsum := hx.2.2.1 u v huv
    rcases h1 with hgt1 | ⟨heq1, ht1⟩ <;> rcases h2 with hgt2 | ⟨heq2, ht2⟩
    · linarith
    · linarith
    · linarith
    · exact ((htie u v huv.ne).1 ht1) ht2
  · intro u v
    constructor
    · intro huv
      have hsum := hx.2.2.1 u v huv
      rcases lt_trichotomy ((1 : ℝ) / 2) (x u v) with hgt | heq | hlt
      · exact Or.inl ⟨huv, Or.inl hgt⟩
      · by_cases ht : tie u v
        · exact Or.inl ⟨huv, Or.inr ⟨heq.symm, ht⟩⟩
        · exact Or.inr ⟨huv.symm, Or.inr ⟨by linarith, (htie v u huv.ne.symm).2 ht⟩⟩
      · exact Or.inr ⟨huv.symm, Or.inl (by linarith)⟩
    · rintro (⟨huv, _⟩ | ⟨hvu, _⟩)
      · exact huv
      · exact hvu.symm

/-- **Half-threshold LP rounding 2-approximation**: for any LP-feasible `(x, φ)`,
half-threshold rounding produces a `⌊2 φ⌋₊`-orientation of `G` (since every selected out-arc
contributes at least `1/2` to the out-degree sum `≤ φ`). -/
theorem thresholdRound_isCOrientation {G : SimpleGraph V} {x : V → V → ℝ} {φ : ℝ}
    (hx : IsLPFeasible G x φ) {tie : V → V → Prop} (htie : IsTieBreaker tie) :
    IsCOrientation (thresholdRoundDigraph G x tie) G (Nat.floor (2 * φ)) := by
  classical
  refine IsCOrientation.of_maxOutDegree_le (thresholdRound_isOrientationOf hx htie) ?_
  rw [maxOutDegree_le_iff]
  intro u
  have hge : ∀ v ∈ outNeighbors (thresholdRoundDigraph G x tie) u, (1 : ℝ) / 2 ≤ x u v := by
    intro v hv
    rw [mem_outNeighbors] at hv
    rcases hv.2 with hgt | ⟨heq, _⟩
    · exact hgt.le
    · exact heq.ge
  have hsum_le :
      ∑ v ∈ outNeighbors (thresholdRoundDigraph G x tie) u, ((1 : ℝ) / 2) ≤
        ∑ v : V, x u v := by
    calc ∑ v ∈ outNeighbors (thresholdRoundDigraph G x tie) u, ((1 : ℝ) / 2)
        ≤ ∑ v ∈ outNeighbors (thresholdRoundDigraph G x tie) u, x u v :=
          Finset.sum_le_sum hge
      _ ≤ ∑ v : V, x u v :=
          Finset.sum_le_univ_sum_of_nonneg fun v ↦ (hx.2.1 u v).1
  have hcard_le : ((outDegree (thresholdRoundDigraph G x tie) u : ℕ) : ℝ) ≤ 2 * φ := by
    rw [outDegree_eq_card_outNeighbors]
    have hconst :
        ∑ _v ∈ outNeighbors (thresholdRoundDigraph G x tie) u, ((1 : ℝ) / 2) =
          ((outNeighbors (thresholdRoundDigraph G x tie) u).card : ℝ) * ((1 : ℝ) / 2) := by
      simp
    have hφ := hx.2.2.2 u
    linarith
  exact Nat.le_floor hcard_le

/-- On an integral (ILP-feasible) solution, half-threshold rounding recovers the exact ILP
orientation with maximum out-degree at most `φ` (independent of tie-breaking). -/
theorem thresholdRound_eq_digraphOfILP {G : SimpleGraph V} {x : V → V → ℝ} {φ : ℕ}
    (hx : IsILPFeasible G x φ) (tie : V → V → Prop) :
    thresholdRoundDigraph G x tie = digraphOfILP x := by
  ext u v
  simp only [thresholdRoundDigraph, digraphOfILP]
  constructor
  · rintro ⟨huv, hgt | ⟨heq, _⟩⟩
    · rcases hx.2.1 u v huv with h0 | h1
      · linarith
      · exact h1
    · rcases hx.2.1 u v huv with h0 | h1 <;> linarith
  · intro h1
    have huv : G.Adj u v := by
      by_contra hnadj
      have h0 := hx.1 u v hnadj
      linarith
    exact ⟨huv, Or.inl (by linarith)⟩

end LPRelaxation

end Papers.arxiv_2301_06968
