module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, "A Simple 1.5-Approximation
   Algorithm for a Wide Range of Max-SMTI Problems", arXiv:2304.02558,
   https://arxiv.org/abs/2304.02558. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Preliminaries for Max-$c\gamma$-SMTI (`arXiv:2304.02558`, Section 2)

This module formalizes the one-to-one bipartite multigraph matching market model and all
generalized stability notions introduced in Section 2 of Gergely Csáji, *A Simple
1.5-Approximation Algorithm for a Wide Range of Max-SMTI Problems* (`arXiv:2304.02558`).

## Main definitions

- `BipartiteMultigraph`: a bipartite multigraph $G = (U, W; E)$ with explicit edge-to-endpoint
  maps `left : E → U` and `right : E → W` allowing parallel contracts between the same pair of
  agents, together with `IsMatching`, `CoversU`, `CoversW`, and `swapMatch`.
- `MaxCGSMTIInstance`: an instance of $\textsc{Max-}c\gamma\textsc{-smti}$ with preference
  valuations $p_v : E(v) \to \mathbb{R}_{\ge 0}$, unmatched values $p_v(\emptyset) \le 0$,
  critical vertices $C \subseteq U \cup W$, critical edges $E_c \subseteq E$, and thresholds
  $0 < \gamma_e^v < \delta_e^v$.
- `IsCriticalMatching`: criticality maximizing the number of critical vertices covered by
  critical edges $M_c = M \cap E_c$.
- `IsWeaklyStable`, `IsDeltaMinStable`, `IsDeltaMaxStable`, `IsCriticalRelaxedStable`,
  `IsFreeEdgeStable`, `IsGammaMinStable`, `IsGammaMaxStable`, `IsCGMinStable`, `IsCGMaxStable`,
  `CGBlocks`, `IsCGStable`: all stability notions from Section 2.

## Main results

- `critCount_eq_coveredCrit_card`: equivalence between the edge-weighted critical count and the
  number of critical vertices in $U \cup W$ covered by $M \cap E_c$.
- `isDeltaMinStable_iff_isWeaklyStable_of_small`,
  `isDeltaMaxStable_iff_isWeaklyStable_of_small`: both $\Delta$-min and $\Delta$-max stability
  generalize weak stability for sufficiently small $\Delta > 0$.
- `isFreeEdgeStable_iff_no_freeAgents`: free agents reduce to free edges.
- `isCGStable_of_isCGMinStable`, `isCGMaxStable_iff_isCGStable_of_small_gamma`,
  `isCGMinStable_iff_isCGStable_of_close_delta`, `not_cgBlocks_of_large_thresholds`:
  $c\gamma$-stability unifies $c\gamma$-min stability, $c\gamma$-max stability, and free edges.
-/

public section

namespace Papers.arxiv_2304_02558

open Set Function
open scoped BigOperators Function

/-! ### 1. Bipartite Multigraphs and Matchings -/

/-- A bipartite multigraph $G = (U, W; E)$ with vertex sides `U` and `W` and contract set `E`,
allowing parallel edges between the same pair of agents. -/
@[ext]
structure BipartiteMultigraph (U W E : Type*) where
  /-- The $U$-endpoint of an edge. -/
  left : E → U
  /-- The $W$-endpoint of an edge. -/
  right : E → W

namespace BipartiteMultigraph

variable {U W E : Type*}

/-- The set of edges incident to `u : U`. -/
def incU (G : BipartiteMultigraph U W E) (u : U) : Set E :=
  {e | G.left e = u}

/-- The set of edges incident to `w : W`. -/
def incW (G : BipartiteMultigraph U W E) (w : W) : Set E :=
  {e | G.right e = w}

@[simp]
lemma mem_incU_iff {G : BipartiteMultigraph U W E} {u : U} {e : E} :
    e ∈ G.incU u ↔ G.left e = u := Iff.rfl

@[simp]
lemma mem_incW_iff {G : BipartiteMultigraph U W E} {w : W} {e : E} :
    e ∈ G.incW w ↔ G.right e = w := Iff.rfl

/-- Pairwise disjointness of the incident-edge sets on the `U` side. -/
theorem pairwise_disjoint_incU (G : BipartiteMultigraph U W E) :
    Pairwise (Disjoint on G.incU) := by
  intro u₁ u₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro e he₁ he₂
  exact hne (he₁.symm.trans he₂)

/-- Pairwise disjointness of the incident-edge sets on the `W` side. -/
theorem pairwise_disjoint_incW (G : BipartiteMultigraph U W E) :
    Pairwise (Disjoint on G.incW) := by
  intro w₁ w₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro e he₁ he₂
  exact hne (he₁.symm.trans he₂)

/-- The union of `G.incU u` over all `u : U` is `Set.univ`. -/
@[simp]
theorem iUnion_incU (G : BipartiteMultigraph U W E) :
    ⋃ u : U, G.incU u = Set.univ := by
  ext e
  simp only [mem_iUnion, mem_incU_iff, mem_univ, iff_true]
  exact ⟨G.left e, rfl⟩

/-- The union of `G.incW w` over all `w : W` is `Set.univ`. -/
@[simp]
theorem iUnion_incW (G : BipartiteMultigraph U W E) :
    ⋃ w : W, G.incW w = Set.univ := by
  ext e
  simp only [mem_iUnion, mem_incW_iff, mem_univ, iff_true]
  exact ⟨G.right e, rfl⟩

/-- A finite edge set `M : Finset E` is a one-to-one matching in `G` if every vertex in `U` and
every vertex in `W` is incident to at most one edge of `M`. -/
def IsMatching (G : BipartiteMultigraph U W E) (M : Finset E) : Prop :=
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, G.left e₁ = G.left e₂ → e₁ = e₂) ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, G.right e₁ = G.right e₂ → e₁ = e₂)

/-- Characterization of `IsMatching`. -/
theorem isMatching_iff {G : BipartiteMultigraph U W E} {M : Finset E} :
    G.IsMatching M ↔
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, G.left e₁ = G.left e₂ → e₁ = e₂) ∧
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, G.right e₁ = G.right e₂ → e₁ = e₂) :=
  Iff.rfl

/-- Uniqueness of edges in a matching sharing a $U$-endpoint. -/
theorem IsMatching.left_inj {G : BipartiteMultigraph U W E} {M : Finset E}
    (hM : G.IsMatching M) {e₁ e₂ : E} (h₁ : e₁ ∈ M) (h₂ : e₂ ∈ M)
    (heq : G.left e₁ = G.left e₂) : e₁ = e₂ :=
  hM.1 e₁ h₁ e₂ h₂ heq

/-- Uniqueness of edges in a matching sharing a $W$-endpoint. -/
theorem IsMatching.right_inj {G : BipartiteMultigraph U W E} {M : Finset E}
    (hM : G.IsMatching M) {e₁ e₂ : E} (h₁ : e₁ ∈ M) (h₂ : e₂ ∈ M)
    (heq : G.right e₁ = G.right e₂) : e₁ = e₂ :=
  hM.2 e₁ h₁ e₂ h₂ heq

/-- The empty edge set is a matching. -/
theorem isMatching_empty (G : BipartiteMultigraph U W E) : G.IsMatching ∅ :=
  ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ h ↦ absurd h (Finset.notMem_empty _)⟩

/-- Every subset of a matching is a matching. -/
theorem IsMatching.subset {G : BipartiteMultigraph U W E} {M N : Finset E}
    (hM : G.IsMatching M) (hNM : N ⊆ M) : G.IsMatching N :=
  ⟨fun e₁ h₁ e₂ h₂ ↦ hM.1 e₁ (hNM h₁) e₂ (hNM h₂),
    fun e₁ h₁ e₂ h₂ ↦ hM.2 e₁ (hNM h₁) e₂ (hNM h₂)⟩

/-- Vertex `u : U` is covered (matched) by `M`. -/
def CoversU (G : BipartiteMultigraph U W E) (M : Finset E) (u : U) : Prop :=
  ∃ e ∈ M, G.left e = u

/-- Vertex `w : W` is covered (matched) by `M`. -/
def CoversW (G : BipartiteMultigraph U W E) (M : Finset E) (w : W) : Prop :=
  ∃ e ∈ M, G.right e = w

/-- Characterization of `CoversU`. -/
theorem coversU_iff {G : BipartiteMultigraph U W E} {M : Finset E} {u : U} :
    G.CoversU M u ↔ ∃ e ∈ M, G.left e = u :=
  Iff.rfl

/-- Characterization of `CoversW`. -/
theorem coversW_iff {G : BipartiteMultigraph U W E} {M : Finset E} {w : W} :
    G.CoversW M w ↔ ∃ e ∈ M, G.right e = w :=
  Iff.rfl

/-- Cardinality characterization of `IsMatching`: every vertex has at most one incident edge in
`M`. -/
theorem isMatching_iff_card_filter_le_one [DecidableEq U] [DecidableEq W]
    {G : BipartiteMultigraph U W E} {M : Finset E} :
    G.IsMatching M ↔
      (∀ u : U, (M.filter (fun e ↦ G.left e = u)).card ≤ 1) ∧
        (∀ w : W, (M.filter (fun e ↦ G.right e = w)).card ≤ 1) := by
  constructor
  · rintro ⟨hL, hR⟩
    refine ⟨fun u ↦ Finset.card_le_one.mpr ?_, fun w ↦ Finset.card_le_one.mpr ?_⟩
    · intro e₁ h₁ e₂ h₂
      rw [Finset.mem_filter] at h₁ h₂
      exact hL e₁ h₁.1 e₂ h₂.1 (h₁.2.trans h₂.2.symm)
    · intro e₁ h₁ e₂ h₂
      rw [Finset.mem_filter] at h₁ h₂
      exact hR e₁ h₁.1 e₂ h₂.1 (h₁.2.trans h₂.2.symm)
  · rintro ⟨hL, hR⟩
    refine ⟨fun e₁ h₁ e₂ h₂ heq ↦ ?_, fun e₁ h₁ e₂ h₂ heq ↦ ?_⟩
    · exact Finset.card_le_one.mp (hL (G.left e₁)) e₁
        (Finset.mem_filter.mpr ⟨h₁, rfl⟩) e₂ (Finset.mem_filter.mpr ⟨h₂, heq.symm⟩)
    · exact Finset.card_le_one.mp (hR (G.right e₁)) e₁
        (Finset.mem_filter.mpr ⟨h₁, rfl⟩) e₂ (Finset.mem_filter.mpr ⟨h₂, heq.symm⟩)

/-- Replacing any edges in `M` incident to `G.left e` or `G.right e` by `e`, corresponding to
$M \setminus \{(u, M(u)), (M(w), w)\} \cup \{e\}$. -/
noncomputable def swapMatch (G : BipartiteMultigraph U W E) (M : Finset E) (e : E) : Finset E := by
  classical
  exact insert e (M.filter fun h ↦ G.left h ≠ G.left e ∧ G.right h ≠ G.right e)

/-- Membership characterization of `swapMatch`. -/
theorem mem_swapMatch_iff {G : BipartiteMultigraph U W E} {M : Finset E} {e h : E} :
    h ∈ G.swapMatch M e ↔ h = e ∨ (h ∈ M ∧ G.left h ≠ G.left e ∧ G.right h ≠ G.right e) := by
  classical
  simp only [swapMatch, Finset.mem_insert, Finset.mem_filter]

/-- `swapMatch` preserves the matching property. -/
theorem IsMatching.swapMatch {G : BipartiteMultigraph U W E} {M : Finset E}
    (hM : G.IsMatching M) (e : E) : G.IsMatching (G.swapMatch M e) := by
  constructor
  · intro e₁ h₁ e₂ h₂ heq
    rw [mem_swapMatch_iff] at h₁ h₂
    rcases h₁ with rfl | ⟨h₁M, h₁L, _⟩
    · rcases h₂ with rfl | ⟨_, h₂L, _⟩
      · rfl
      · exact absurd heq.symm h₂L
    · rcases h₂ with rfl | ⟨h₂M, _, _⟩
      · exact absurd heq h₁L
      · exact hM.1 e₁ h₁M e₂ h₂M heq
  · intro e₁ h₁ e₂ h₂ heq
    rw [mem_swapMatch_iff] at h₁ h₂
    rcases h₁ with rfl | ⟨h₁M, _, h₁R⟩
    · rcases h₂ with rfl | ⟨_, _, h₂R⟩
      · rfl
      · exact absurd heq.symm h₂R
    · rcases h₂ with rfl | ⟨h₂M, _, _⟩
      · exact absurd heq h₁R
      · exact hM.2 e₁ h₁M e₂ h₂M heq

end BipartiteMultigraph

/-! ### 2. Max-$c\gamma$-SMTI Instances and Stability Notions -/

/-- An instance of $\textsc{Max-}c\gamma\textsc{-smti}$ (`arXiv:2304.02558`, Section 2):
a bipartite multigraph with nonnegative edge preference valuations, nonpositive unmatched
valuations, critical vertices $C \subseteq U \cup W$, critical edges $E_c \subseteq E$, and
per-endpoint blocking thresholds $0 < \gamma_e^v < \delta_e^v$. -/
@[ext]
structure MaxCGSMTIInstance (U W E : Type*) where
  /-- Underlying bipartite multigraph $G = (U, W; E)$. -/
  graph : BipartiteMultigraph U W E
  /-- Preference valuation $p_u(e) \ge 0$ for the $U$-endpoint of `e`. -/
  prefU : E → ℝ
  /-- Preference valuation $p_w(e) \ge 0$ for the $W$-endpoint of `e`. -/
  prefW : E → ℝ
  /-- Nonnegativity $p_u(e) \ge 0$. -/
  prefU_nonneg : ∀ e, 0 ≤ prefU e
  /-- Nonnegativity $p_w(e) \ge 0$. -/
  prefW_nonneg : ∀ e, 0 ≤ prefW e
  /-- Unmatched valuation $p_u(\emptyset) \le 0$ for each $u \in U$. -/
  unmatchedU : U → ℝ
  /-- Unmatched valuation $p_w(\emptyset) \le 0$ for each $w \in W$. -/
  unmatchedW : W → ℝ
  /-- Nonpositivity $p_u(\emptyset) \le 0$. -/
  unmatchedU_nonpos : ∀ u, unmatchedU u ≤ 0
  /-- Nonpositivity $p_w(\emptyset) \le 0$. -/
  unmatchedW_nonpos : ∀ w, unmatchedW w ≤ 0
  /-- Critical vertices on the $U$ side ($C \cap U$). -/
  critU : Set U
  /-- Critical vertices on the $W$ side ($C \cap W$). -/
  critW : Set W
  /-- Critical edges $E_c \subseteq E$. -/
  critEdge : Set E
  /-- Lower blocking threshold $\gamma_e^u > 0$. -/
  gammaU : E → ℝ
  /-- Upper blocking threshold $\delta_e^u > \gamma_e^u$. -/
  deltaU : E → ℝ
  /-- Lower blocking threshold $\gamma_e^w > 0$. -/
  gammaW : E → ℝ
  /-- Upper blocking threshold $\delta_e^w > \gamma_e^w$. -/
  deltaW : E → ℝ
  /-- Positivity $0 < \gamma_e^u$. -/
  gammaU_pos : ∀ e, 0 < gammaU e
  /-- Strict ordering $\gamma_e^u < \delta_e^u$. -/
  gammaU_lt_deltaU : ∀ e, gammaU e < deltaU e
  /-- Positivity $0 < \gamma_e^w$. -/
  gammaW_pos : ∀ e, 0 < gammaW e
  /-- Strict ordering $\gamma_e^w < \delta_e^w$. -/
  gammaW_lt_deltaW : ∀ e, gammaW e < deltaW e

namespace MaxCGSMTIInstance

variable {U W E : Type*}

/-- Positivity of $\delta_e^u$. -/
theorem deltaU_pos (I : MaxCGSMTIInstance U W E) (e : E) : 0 < I.deltaU e :=
  (I.gammaU_pos e).trans (I.gammaU_lt_deltaU e)

/-- Positivity of $\delta_e^w$. -/
theorem deltaW_pos (I : MaxCGSMTIInstance U W E) (e : E) : 0 < I.deltaW e :=
  (I.gammaW_pos e).trans (I.gammaW_lt_deltaW e)

/-- Preference value $p_u(M(u))$ of vertex `u : U` in a matching `M`, equal to `I.prefU e` when
`e ∈ M` is incident to `u`, and `I.unmatchedU u` when `u` is unmatched in `M`. -/
noncomputable def matchValU (I : MaxCGSMTIInstance U W E) (M : Finset E) (u : U) : ℝ := by
  classical
  exact if h : I.graph.CoversU M u then I.prefU h.choose else I.unmatchedU u

/-- Preference value $p_w(M(w))$ of vertex `w : W` in a matching `M`, equal to `I.prefW e` when
`e ∈ M` is incident to `w`, and `I.unmatchedW w` when `w` is unmatched in `M`. -/
noncomputable def matchValW (I : MaxCGSMTIInstance U W E) (M : Finset E) (w : W) : ℝ := by
  classical
  exact if h : I.graph.CoversW M w then I.prefW h.choose else I.unmatchedW w

/-- For a matching `M` containing `e`, `matchValU` at `left e` equals `prefU e`. -/
theorem matchValU_eq_of_mem {I : MaxCGSMTIInstance U W E} {M : Finset E}
    (hM : I.graph.IsMatching M) {e : E} (he : e ∈ M) :
    I.matchValU M (I.graph.left e) = I.prefU e := by
  classical
  have hcov : I.graph.CoversU M (I.graph.left e) := ⟨e, he, rfl⟩
  simp only [matchValU, hcov, ↓reduceDIte]
  have hspec := hcov.choose_spec
  rw [hM.1 hcov.choose hspec.1 e he hspec.2]

/-- If `u` is unmatched in `M`, `matchValU` at `u` equals `unmatchedU u`. -/
theorem matchValU_eq_unmatched {I : MaxCGSMTIInstance U W E} {M : Finset E} {u : U}
    (hu : ¬ I.graph.CoversU M u) :
    I.matchValU M u = I.unmatchedU u := by
  classical
  simp only [matchValU, hu, ↓reduceDIte]

/-- For a matching `M` containing `e`, `matchValW` at `right e` equals `prefW e`. -/
theorem matchValW_eq_of_mem {I : MaxCGSMTIInstance U W E} {M : Finset E}
    (hM : I.graph.IsMatching M) {e : E} (he : e ∈ M) :
    I.matchValW M (I.graph.right e) = I.prefW e := by
  classical
  have hcov : I.graph.CoversW M (I.graph.right e) := ⟨e, he, rfl⟩
  simp only [matchValW, hcov, ↓reduceDIte]
  have hspec := hcov.choose_spec
  rw [hM.2 hcov.choose hspec.1 e he hspec.2]

/-- If `w` is unmatched in `M`, `matchValW` at `w` equals `unmatchedW w`. -/
theorem matchValW_eq_unmatched {I : MaxCGSMTIInstance U W E} {M : Finset E} {w : W}
    (hw : ¬ I.graph.CoversW M w) :
    I.matchValW M w = I.unmatchedW w := by
  classical
  simp only [matchValW, hw, ↓reduceDIte]

/-- Number of critical endpoints covered by a single edge `e` (nonzero only if `e ∈ E_c`). -/
noncomputable def critWeight (I : MaxCGSMTIInstance U W E) (e : E) : ℕ := by
  classical
  exact if e ∈ I.critEdge then
    (if I.graph.left e ∈ I.critU then 1 else 0) +
      (if I.graph.right e ∈ I.critW then 1 else 0)
  else 0

/-- Total number of critical vertices covered by critical edges in `M`. -/
noncomputable def critCount (I : MaxCGSMTIInstance U W E) (M : Finset E) : ℕ :=
  ∑ e ∈ M, I.critWeight e

/-- Effective criticality of an edge: `e ∈ E_c` and at least one endpoint of `e` is critical. -/
def IsEffCritEdge (I : MaxCGSMTIInstance U W E) (e : E) : Prop :=
  e ∈ I.critEdge ∧ (I.graph.left e ∈ I.critU ∨ I.graph.right e ∈ I.critW)

/-- Characterization of `IsEffCritEdge`. -/
theorem isEffCritEdge_iff {I : MaxCGSMTIInstance U W E} {e : E} :
    I.IsEffCritEdge e ↔ e ∈ I.critEdge ∧ (I.graph.left e ∈ I.critU ∨ I.graph.right e ∈ I.critW) :=
  Iff.rfl

/-- Explicit sum formula for `critCount`. -/
theorem critCount_eq_sum (I : MaxCGSMTIInstance U W E) (M : Finset E) :
    I.critCount M = ∑ e ∈ M, I.critWeight e := by
  rfl

/-- `critWeight` formula for a critical edge `e ∈ E_c`. -/
theorem critWeight_of_mem_critEdge {I : MaxCGSMTIInstance U W E} {e : E} (he : e ∈ I.critEdge)
    [Decidable (I.graph.left e ∈ I.critU)] [Decidable (I.graph.right e ∈ I.critW)] :
    I.critWeight e =
      (if I.graph.left e ∈ I.critU then 1 else 0) +
        (if I.graph.right e ∈ I.critW then 1 else 0) := by
  classical
  simp only [critWeight, he, ↓reduceIte]
  congr 1 <;> split_ifs <;> rfl

/-- `critWeight` vanishes for non-critical edges. -/
theorem critWeight_of_notMem_critEdge {I : MaxCGSMTIInstance U W E} {e : E}
    (he : e ∉ I.critEdge) : I.critWeight e = 0 := by
  classical
  simp only [critWeight, he, ↓reduceIte]

/-- `critWeight` equals `2` iff `e ∈ E_c` and both endpoints are critical. -/
theorem critWeight_eq_two_iff {I : MaxCGSMTIInstance U W E} {e : E} :
    I.critWeight e = 2 ↔ e ∈ I.critEdge ∧ I.graph.left e ∈ I.critU ∧ I.graph.right e ∈ I.critW := by
  classical
  simp only [critWeight]
  split_ifs <;> simp_all

/-- `critWeight` equals `1` iff `e ∈ E_c` and exactly one endpoint is critical. -/
theorem critWeight_eq_one_iff {I : MaxCGSMTIInstance U W E} {e : E} :
    I.critWeight e = 1 ↔
      e ∈ I.critEdge ∧
        ((I.graph.left e ∈ I.critU ∧ I.graph.right e ∉ I.critW) ∨
          (I.graph.left e ∉ I.critU ∧ I.graph.right e ∈ I.critW)) := by
  classical
  simp only [critWeight]
  split_ifs <;> simp_all

/-- `critWeight` is positive if and only if the edge is effectively critical. -/
theorem critWeight_pos_iff (I : MaxCGSMTIInstance U W E) (e : E) :
    0 < I.critWeight e ↔ I.IsEffCritEdge e := by
  classical
  simp only [critWeight, IsEffCritEdge]
  split_ifs <;> simp_all

/-- `critWeight` is zero if and only if the edge is not effectively critical. -/
theorem critWeight_eq_zero_iff (I : MaxCGSMTIInstance U W E) (e : E) :
    I.critWeight e = 0 ↔ ¬ I.IsEffCritEdge e := by
  rw [← critWeight_pos_iff]
  omega

/-- `critWeight` is at most `2`. -/
theorem critWeight_le_two (I : MaxCGSMTIInstance U W E) (e : E) :
    I.critWeight e ≤ 2 := by
  classical
  simp only [critWeight]
  split_ifs <;> omega

/-- Criticality of a matching `M`: no matching `N` has `M_c` covering strictly fewer critical
vertices than `N_c`. -/
def IsCriticalMatching (I : MaxCGSMTIInstance U W E) (M : Finset E) : Prop :=
  I.graph.IsMatching M ∧ ∀ N : Finset E, I.graph.IsMatching N → I.critCount N ≤ I.critCount M

/-- Characterization of `IsCriticalMatching`. -/
theorem isCriticalMatching_iff {I : MaxCGSMTIInstance U W E} {M : Finset E} :
    I.IsCriticalMatching M ↔
      I.graph.IsMatching M ∧ ∀ N : Finset E, I.graph.IsMatching N → I.critCount N ≤ I.critCount M :=
  Iff.rfl

/-- `critCount` change under `swapMatch` when `e ∉ M` and `left e` is unmatched while `g ∈ M`
matches `right e`. -/
theorem critCount_swapMatch_of_left_unmatched {I : MaxCGSMTIInstance U W E} {M : Finset E}
    (hM : I.graph.IsMatching M) {e g : E} (hu : ¬ I.graph.CoversU M (I.graph.left e))
    (hg : g ∈ M) (hgr : I.graph.right g = I.graph.right e) :
    I.critCount (I.graph.swapMatch M e) + I.critWeight g = I.critCount M + I.critWeight e := by
  classical
  have hfilt : M.filter (fun h ↦ I.graph.left h ≠ I.graph.left e ∧
      I.graph.right h ≠ I.graph.right e) = M.erase g := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hM', _, hR⟩
      exact ⟨fun hhg ↦ hR (hhg ▸ hgr), hM'⟩
    · rintro ⟨hne, hM'⟩
      refine ⟨hM', fun hL ↦ hu ⟨h, hM', hL⟩, fun hR ↦ hne (hM.2 h hM' g hg (hR.trans hgr.symm))⟩
  have heNotErase : e ∉ M.erase g := fun h ↦ hu ⟨e, (Finset.mem_erase.mp h).2, rfl⟩
  simp only [critCount, BipartiteMultigraph.swapMatch]
  rw [hfilt, Finset.sum_insert heNotErase]
  have hsum := Finset.sum_erase_add M I.critWeight hg
  omega

/-- `critCount` change under `swapMatch` when `e ∉ M` and `right e` is unmatched while `f ∈ M`
matches `left e`. -/
theorem critCount_swapMatch_of_right_unmatched {I : MaxCGSMTIInstance U W E} {M : Finset E}
    (hM : I.graph.IsMatching M) {e f : E} (hw : ¬ I.graph.CoversW M (I.graph.right e))
    (hf : f ∈ M) (hfl : I.graph.left f = I.graph.left e) :
    I.critCount (I.graph.swapMatch M e) + I.critWeight f = I.critCount M + I.critWeight e := by
  classical
  have hfilt : M.filter (fun h ↦ I.graph.left h ≠ I.graph.left e ∧
      I.graph.right h ≠ I.graph.right e) = M.erase f := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hM', hL, _⟩
      exact ⟨fun hhf ↦ hL (hhf ▸ hfl), hM'⟩
    · rintro ⟨hne, hM'⟩
      refine ⟨hM', fun hL ↦ hne (hM.1 h hM' f hf (hL.trans hfl.symm)), fun hR ↦ hw ⟨h, hM', hR⟩⟩
  have heNotErase : e ∉ M.erase f := fun h ↦ hw ⟨e, (Finset.mem_erase.mp h).2, rfl⟩
  simp only [critCount, BipartiteMultigraph.swapMatch]
  rw [hfilt, Finset.sum_insert heNotErase]
  have hsum := Finset.sum_erase_add M I.critWeight hf
  omega

/-- `critCount` change under `swapMatch` when `f, g ∈ M` are distinct edges matching `left e` and
`right e`. -/
theorem critCount_swapMatch_of_both_matched_ne {I : MaxCGSMTIInstance U W E} {M : Finset E}
    (hM : I.graph.IsMatching M) {e f g : E} (hf : f ∈ M) (hfl : I.graph.left f = I.graph.left e)
    (hg : g ∈ M) (hgr : I.graph.right g = I.graph.right e) (hfg : f ≠ g) :
    I.critCount (I.graph.swapMatch M e) + I.critWeight f + I.critWeight g =
      I.critCount M + I.critWeight e := by
  classical
  have hfilt : M.filter (fun h ↦ I.graph.left h ≠ I.graph.left e ∧
      I.graph.right h ≠ I.graph.right e) = (M.erase f).erase g := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hM', hL, hR⟩
      exact ⟨fun hhg ↦ hR (hhg ▸ hgr), fun hhf ↦ hL (hhf ▸ hfl), hM'⟩
    · rintro ⟨hneg, hnef, hM'⟩
      exact ⟨hM', fun hL ↦ hnef (hM.1 h hM' f hf (hL.trans hfl.symm)),
        fun hR ↦ hneg (hM.2 h hM' g hg (hR.trans hgr.symm))⟩
  have heNotMem : e ∉ (M.erase f).erase g := by
    intro h
    have h' := Finset.mem_erase.mp (Finset.mem_erase.mp h).2
    exact h'.1 (hM.1 e h'.2 f hf hfl.symm)
  have hgErase : g ∈ M.erase f := Finset.mem_erase.mpr ⟨hfg.symm, hg⟩
  simp only [critCount, BipartiteMultigraph.swapMatch]
  rw [hfilt, Finset.sum_insert heNotMem]
  have h1 := Finset.sum_erase_add (M.erase f) I.critWeight hgErase
  have h2 := Finset.sum_erase_add M I.critWeight hf
  omega

/-- `critCount` change under `swapMatch` when `f ∈ M` is a parallel edge to `e` (matching both
`left e` and `right e`) with `e ≠ f`. -/
theorem critCount_swapMatch_of_parallel {I : MaxCGSMTIInstance U W E} {M : Finset E}
    (hM : I.graph.IsMatching M) {e f : E} (hf : f ∈ M) (hfl : I.graph.left f = I.graph.left e)
    (hgr : I.graph.right f = I.graph.right e) (hef : e ≠ f) :
    I.critCount (I.graph.swapMatch M e) + I.critWeight f = I.critCount M + I.critWeight e := by
  classical
  have hfilt : M.filter (fun h ↦ I.graph.left h ≠ I.graph.left e ∧
      I.graph.right h ≠ I.graph.right e) = M.erase f := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hM', hL, _⟩
      exact ⟨fun hhf ↦ hL (hhf ▸ hfl), hM'⟩
    · rintro ⟨hne, hM'⟩
      exact ⟨hM', fun hL ↦ hne (hM.1 h hM' f hf (hL.trans hfl.symm)),
        fun hR ↦ hne (hM.2 h hM' f hf (hR.trans hgr.symm))⟩
  have heNotErase : e ∉ M.erase f := fun h ↦
    hef (hM.1 e (Finset.mem_erase.mp h).2 f hf hfl.symm)
  simp only [critCount, BipartiteMultigraph.swapMatch]
  rw [hfilt, Finset.sum_insert heNotErase]
  have hsum := Finset.sum_erase_add M I.critWeight hf
  omega

/-- The critical vertices in `U` covered by `M ∩ E_c`. -/
def coveredCritU (I : MaxCGSMTIInstance U W E) (M : Finset E) : Set U :=
  {u ∈ I.critU | ∃ e ∈ M, e ∈ I.critEdge ∧ I.graph.left e = u}

/-- The critical vertices in `W` covered by `M ∩ E_c`. -/
def coveredCritW (I : MaxCGSMTIInstance U W E) (M : Finset E) : Set W :=
  {w ∈ I.critW | ∃ e ∈ M, e ∈ I.critEdge ∧ I.graph.right e = w}

/-- Membership characterization of `coveredCritU`. -/
theorem mem_coveredCritU_iff {I : MaxCGSMTIInstance U W E} {M : Finset E} {u : U} :
    u ∈ I.coveredCritU M ↔ u ∈ I.critU ∧ ∃ e ∈ M, e ∈ I.critEdge ∧ I.graph.left e = u :=
  Iff.rfl

/-- Membership characterization of `coveredCritW`. -/
theorem mem_coveredCritW_iff {I : MaxCGSMTIInstance U W E} {M : Finset E} {w : W} :
    w ∈ I.coveredCritW M ↔ w ∈ I.critW ∧ ∃ e ∈ M, e ∈ I.critEdge ∧ I.graph.right e = w :=
  Iff.rfl

/-- For any matching `M`, `I.critCount M` equals the number of critical vertices in `U` plus the
number of critical vertices in `W` covered by `M_c = M ∩ E_c`. -/
theorem critCount_eq_coveredCrit_card {I : MaxCGSMTIInstance U W E} {M : Finset E}
    (hM : I.graph.IsMatching M) :
    I.critCount M = (I.coveredCritU M).ncard + (I.coveredCritW M).ncard := by
  classical
  let MU : Finset E := M.filter fun e ↦ e ∈ I.critEdge ∧ I.graph.left e ∈ I.critU
  let MW : Finset E := M.filter fun e ↦ e ∈ I.critEdge ∧ I.graph.right e ∈ I.critW
  have hsum : I.critCount M = MU.card + MW.card := by
    simp only [critCount, critWeight, MU, MW, Finset.card_filter]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> simp_all
  have hUeq : I.coveredCritU M = (MU.image I.graph.left : Set U) := by
    ext u
    simp only [coveredCritU, mem_ofPred_eq, Finset.coe_image, mem_image, Finset.mem_coe,
      Finset.mem_filter, MU]
    constructor
    · rintro ⟨huC, e, heM, hec, rfl⟩
      exact ⟨e, ⟨heM, hec, huC⟩, rfl⟩
    · rintro ⟨e, ⟨heM, hec, huC⟩, rfl⟩
      exact ⟨huC, e, heM, hec, rfl⟩
  have hWeq : I.coveredCritW M = (MW.image I.graph.right : Set W) := by
    ext w
    simp only [coveredCritW, mem_ofPred_eq, Finset.coe_image, mem_image, Finset.mem_coe,
      Finset.mem_filter, MW]
    constructor
    · rintro ⟨hwC, e, heM, hec, rfl⟩
      exact ⟨e, ⟨heM, hec, hwC⟩, rfl⟩
    · rintro ⟨e, ⟨heM, hec, hwC⟩, rfl⟩
      exact ⟨hwC, e, heM, hec, rfl⟩
  have hUcard : (I.coveredCritU M).ncard = MU.card := by
    rw [hUeq, Set.ncard_coe_finset, Finset.card_image_of_injOn]
    intro e₁ h₁ e₂ h₂ heq
    exact hM.1 e₁ (Finset.mem_filter.mp h₁).1 e₂ (Finset.mem_filter.mp h₂).1 heq
  have hWcard : (I.coveredCritW M).ncard = MW.card := by
    rw [hWeq, Set.ncard_coe_finset, Finset.card_image_of_injOn]
    intro e₁ h₁ e₂ h₂ heq
    exact hM.2 e₁ (Finset.mem_filter.mp h₁).1 e₂ (Finset.mem_filter.mp h₂).1 heq
  omega

/-- Classical blocking edge for weak stability (`arXiv:2304.02558`, Section 2):
`e ∉ M`, $p_u(e) > p_u(M(u))$, and $p_w(e) > p_w(M(w))$. -/
def Blocks (I : MaxCGSMTIInstance U W E) (M : Finset E) (e : E) : Prop :=
  e ∉ M ∧ I.matchValU M (I.graph.left e) < I.prefU e ∧ I.matchValW M (I.graph.right e) < I.prefW e

/-- Characterization of `Blocks`. -/
theorem blocks_iff {I : MaxCGSMTIInstance U W E} {M : Finset E} {e : E} :
    I.Blocks M e ↔
      e ∉ M ∧
        I.matchValU M (I.graph.left e) < I.prefU e ∧
        I.matchValW M (I.graph.right e) < I.prefW e :=
  Iff.rfl

/-- Weak stability (standard SMTI stability): `M` is a matching with no blocking edge. -/
def IsWeaklyStable (I : MaxCGSMTIInstance U W E) (M : Finset E) : Prop :=
  I.graph.IsMatching M ∧ ∀ e : E, ¬ I.Blocks M e

/-- $\Delta$-min stability: no blocking edge where both endpoints improve by at least $\Delta$. -/
def IsDeltaMinStable (I : MaxCGSMTIInstance U W E) (Δ : ℝ) (M : Finset E) : Prop :=
  I.graph.IsMatching M ∧
    ∀ e : E, I.Blocks M e →
      min (I.prefU e - I.matchValU M (I.graph.left e))
          (I.prefW e - I.matchValW M (I.graph.right e)) < Δ

/-- $\Delta$-max stability: no blocking edge where at least one endpoint improves by at least
$\Delta$. -/
def IsDeltaMaxStable (I : MaxCGSMTIInstance U W E) (Δ : ℝ) (M : Finset E) : Prop :=
  I.graph.IsMatching M ∧
    ∀ e : E, I.Blocks M e →
      max (I.prefU e - I.matchValU M (I.graph.left e))
          (I.prefW e - I.matchValW M (I.graph.right e)) < Δ

/-- Critical relaxed stability: `M` is critical and no blocking edge `e` keeps `swapMatch M e`
critical. -/
def IsCriticalRelaxedStable (I : MaxCGSMTIInstance U W E) (M : Finset E) : Prop :=
  I.IsCriticalMatching M ∧
    ∀ e : E, I.Blocks M e → ¬ I.IsCriticalMatching (I.graph.swapMatch M e)

/-- Stability with free edges `F` and free agents `freeU`, `freeW`: every blocking edge either
belongs to `F` or has a free endpoint. -/
def IsFreeEdgeStable (I : MaxCGSMTIInstance U W E) (F : Set E) (freeU : Set U) (freeW : Set W)
    (M : Finset E) : Prop :=
  I.graph.IsMatching M ∧
    ∀ e : E, I.Blocks M e → e ∈ F ∨ I.graph.left e ∈ freeU ∨ I.graph.right e ∈ freeW

/-- $\gamma$-min stability: no blocking edge where both endpoints improve by at least their
respective $\gamma_e^v$ thresholds. -/
def IsGammaMinStable (I : MaxCGSMTIInstance U W E) (M : Finset E) : Prop :=
  I.graph.IsMatching M ∧
    ∀ e : E, I.Blocks M e →
      ¬ (I.gammaU e ≤ I.prefU e - I.matchValU M (I.graph.left e) ∧
          I.gammaW e ≤ I.prefW e - I.matchValW M (I.graph.right e))

/-- $\gamma$-max stability: no blocking edge where at least one endpoint improves by at least its
$\gamma_e^v$ threshold. -/
def IsGammaMaxStable (I : MaxCGSMTIInstance U W E) (M : Finset E) : Prop :=
  I.graph.IsMatching M ∧
    ∀ e : E, I.Blocks M e →
      ¬ (I.gammaU e ≤ I.prefU e - I.matchValU M (I.graph.left e) ∨
          I.gammaW e ≤ I.prefW e - I.matchValW M (I.graph.right e))

/-- $c\gamma$-min blocking edge: a blocking edge whose swap stays critical and where both endpoints
improve by at least $\gamma_e^v$. -/
def CGMinBlocks (I : MaxCGSMTIInstance U W E) (M : Finset E) (e : E) : Prop :=
  I.Blocks M e ∧ I.IsCriticalMatching (I.graph.swapMatch M e) ∧
    I.gammaU e ≤ I.prefU e - I.matchValU M (I.graph.left e) ∧
    I.gammaW e ≤ I.prefW e - I.matchValW M (I.graph.right e)

/-- $c\gamma$-min stability. -/
def IsCGMinStable (I : MaxCGSMTIInstance U W E) (M : Finset E) : Prop :=
  I.IsCriticalMatching M ∧ ∀ e : E, ¬ I.CGMinBlocks M e

/-- $c\gamma$-max blocking edge: a blocking edge whose swap stays critical and where at least one
endpoint improves by at least $\gamma_e^v$. -/
def CGMaxBlocks (I : MaxCGSMTIInstance U W E) (M : Finset E) (e : E) : Prop :=
  I.Blocks M e ∧ I.IsCriticalMatching (I.graph.swapMatch M e) ∧
    (I.gammaU e ≤ I.prefU e - I.matchValU M (I.graph.left e) ∨
      I.gammaW e ≤ I.prefW e - I.matchValW M (I.graph.right e))

/-- $c\gamma$-max stability. -/
def IsCGMaxStable (I : MaxCGSMTIInstance U W E) (M : Finset E) : Prop :=
  I.IsCriticalMatching M ∧ ∀ e : E, ¬ I.CGMaxBlocks M e

/-- $c\gamma$-blocking edge (`arXiv:2304.02558`, Section 2): `e` $c\gamma$-blocks `M` if
`swapMatch M e` is still critical and either $(p_u(e) - p_u(M(u)) \ge \gamma_e^u \land
p_w(e) - p_w(M(w)) \ge \delta_e^w)$ or $(p_u(e) - p_u(M(u)) \ge \delta_e^u \land
p_w(e) - p_w(M(w)) \ge \gamma_e^w)$. Note that since $\gamma, \delta > 0$, this automatically
implies $e \notin M$ whenever `M` is a matching. -/
def CGBlocks (I : MaxCGSMTIInstance U W E) (M : Finset E) (e : E) : Prop :=
  I.IsCriticalMatching (I.graph.swapMatch M e) ∧
    ((I.gammaU e ≤ I.prefU e - I.matchValU M (I.graph.left e) ∧
        I.deltaW e ≤ I.prefW e - I.matchValW M (I.graph.right e)) ∨
      (I.deltaU e ≤ I.prefU e - I.matchValU M (I.graph.left e) ∧
        I.gammaW e ≤ I.prefW e - I.matchValW M (I.graph.right e)))

/-- Characterization of `CGBlocks`. -/
theorem cgBlocks_iff {I : MaxCGSMTIInstance U W E} {M : Finset E} {e : E} :
    I.CGBlocks M e ↔
      I.IsCriticalMatching (I.graph.swapMatch M e) ∧
        ((I.gammaU e ≤ I.prefU e - I.matchValU M (I.graph.left e) ∧
            I.deltaW e ≤ I.prefW e - I.matchValW M (I.graph.right e)) ∨
          (I.deltaU e ≤ I.prefU e - I.matchValU M (I.graph.left e) ∧
            I.gammaW e ≤ I.prefW e - I.matchValW M (I.graph.right e))) :=
  Iff.rfl

/-- $c\gamma$-stability (`arXiv:2304.02558`, Section 2): `M` is critical and no edge
$c\gamma$-blocks `M`. -/
def IsCGStable (I : MaxCGSMTIInstance U W E) (M : Finset E) : Prop :=
  I.IsCriticalMatching M ∧ ∀ e : E, ¬ I.CGBlocks M e

/-- Characterization of `IsCGStable`. -/
theorem isCGStable_iff {I : MaxCGSMTIInstance U W E} {M : Finset E} :
    I.IsCGStable M ↔ I.IsCriticalMatching M ∧ ∀ e : E, ¬ I.CGBlocks M e :=
  Iff.rfl

/-! ### 3. Relationships Between Stability Notions (Section 2) -/

/-- Any edge that $c\gamma$-blocks a matching `M` is automatically a blocking edge (in particular,
`e ∉ M` and both endpoints strictly improve). -/
theorem CGBlocks.blocks {I : MaxCGSMTIInstance U W E} {M : Finset E}
    (hM : I.graph.IsMatching M) {e : E} (hb : I.CGBlocks M e) : I.Blocks M e := by
  have hgtU : I.matchValU M (I.graph.left e) < I.prefU e := by
    rcases hb.2 with ⟨hU, _⟩ | ⟨hU, _⟩
    · linarith [I.gammaU_pos e]
    · linarith [I.deltaU_pos e]
  have hgtW : I.matchValW M (I.graph.right e) < I.prefW e := by
    rcases hb.2 with ⟨_, hW⟩ | ⟨_, hW⟩
    · linarith [I.deltaW_pos e]
    · linarith [I.gammaW_pos e]
  refine ⟨fun heM ↦ ?_, hgtU, hgtW⟩
  rw [matchValU_eq_of_mem hM heM] at hgtU
  exact lt_irrefl _ hgtU

/-- Every $c\gamma$-blocking edge is a $c\gamma$-min blocking edge (since
$\gamma_e^v < \delta_e^v$). -/
theorem CGBlocks.cgMinBlocks {I : MaxCGSMTIInstance U W E} {M : Finset E}
    (hM : I.graph.IsMatching M) {e : E} (hb : I.CGBlocks M e) : I.CGMinBlocks M e := by
  refine ⟨hb.blocks hM, hb.1, ?_⟩
  rcases hb.2 with ⟨hU, hW⟩ | ⟨hU, hW⟩
  · exact ⟨hU, (I.gammaW_lt_deltaW e).le.trans hW⟩
  · exact ⟨(I.gammaU_lt_deltaU e).le.trans hU, hW⟩

/-- Every $c\gamma$-min stable matching is $c\gamma$-stable. -/
theorem IsCGMinStable.isCGStable {I : MaxCGSMTIInstance U W E} {M : Finset E}
    (hM : I.IsCGMinStable M) : I.IsCGStable M :=
  ⟨hM.1, fun e hb ↦ hM.2 e (hb.cgMinBlocks hM.1.1)⟩

/-- Free agents reduce to free edges by declaring every edge incident to a free agent to be free. -/
theorem isFreeEdgeStable_iff_no_freeAgents (I : MaxCGSMTIInstance U W E)
    (F : Set E) (freeU : Set U) (freeW : Set W) (M : Finset E) :
    I.IsFreeEdgeStable F freeU freeW M ↔
      I.IsFreeEdgeStable (F ∪ {e | I.graph.left e ∈ freeU ∨ I.graph.right e ∈ freeW}) ∅ ∅ M := by
  simp only [IsFreeEdgeStable, mem_union, mem_ofPred_eq, mem_empty_iff_false, or_false]

/-- For a finite instance, there exists a positive gap `ε > 0` below every strictly positive
improvement $p_v(e) - p_v(f)$ (including unmatched endpoints). -/
theorem exists_pos_min_improvement [Finite E] (I : MaxCGSMTIInstance U W E) :
    ∃ ε > 0, ∀ M : Finset E, I.graph.IsMatching M → ∀ e : E,
      (I.matchValU M (I.graph.left e) < I.prefU e →
        ε ≤ I.prefU e - I.matchValU M (I.graph.left e)) ∧
      (I.matchValW M (I.graph.right e) < I.prefW e →
        ε ≤ I.prefW e - I.matchValW M (I.graph.right e)) := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  let diffsU : Finset ℝ :=
    (Finset.univ.product Finset.univ).image (fun p : E × E ↦ I.prefU p.1 - I.prefU p.2) ∪
      Finset.univ.image (fun e : E ↦ I.prefU e - I.unmatchedU (I.graph.left e))
  let diffsW : Finset ℝ :=
    (Finset.univ.product Finset.univ).image (fun p : E × E ↦ I.prefW p.1 - I.prefW p.2) ∪
      Finset.univ.image (fun e : E ↦ I.prefW e - I.unmatchedW (I.graph.right e))
  let posDiffs : Finset ℝ := (diffsU ∪ diffsW).filter (0 < ·)
  by_cases hne : posDiffs.Nonempty
  · refine ⟨posDiffs.min' hne, (Finset.mem_filter.mp (posDiffs.min'_mem hne)).2,
      fun M hM e ↦ ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩⟩
    · refine Finset.min'_le posDiffs _ (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ ?_,
        sub_pos.mpr hlt⟩)
      by_cases hcov : I.graph.CoversU M (I.graph.left e)
      · obtain ⟨f, hfM, hfe⟩ := hcov
        rw [← hfe, matchValU_eq_of_mem hM hfM]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(e, f), by simp, rfl⟩)
      · rw [matchValU_eq_unmatched hcov]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩)
    · refine Finset.min'_le posDiffs _ (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ ?_,
        sub_pos.mpr hlt⟩)
      by_cases hcov : I.graph.CoversW M (I.graph.right e)
      · obtain ⟨g, hgM, hge⟩ := hcov
        rw [← hge, matchValW_eq_of_mem hM hgM]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(e, g), by simp, rfl⟩)
      · rw [matchValW_eq_unmatched hcov]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩)
  · refine ⟨1, zero_lt_one, fun M hM e ↦ ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩⟩
    · exfalso; apply hne
      refine ⟨I.prefU e - I.matchValU M (I.graph.left e),
        Finset.mem_filter.mpr ⟨Finset.mem_union_left _ ?_, sub_pos.mpr hlt⟩⟩
      by_cases hcov : I.graph.CoversU M (I.graph.left e)
      · obtain ⟨f, hfM, hfe⟩ := hcov
        rw [← hfe, matchValU_eq_of_mem hM hfM]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(e, f), by simp, rfl⟩)
      · rw [matchValU_eq_unmatched hcov]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩)
    · exfalso; apply hne
      refine ⟨I.prefW e - I.matchValW M (I.graph.right e),
        Finset.mem_filter.mpr ⟨Finset.mem_union_right _ ?_, sub_pos.mpr hlt⟩⟩
      by_cases hcov : I.graph.CoversW M (I.graph.right e)
      · obtain ⟨g, hgM, hge⟩ := hcov
        rw [← hge, matchValW_eq_of_mem hM hgM]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(e, g), by simp, rfl⟩)
      · rw [matchValW_eq_unmatched hcov]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩)

/-- For sufficiently small $\Delta > 0$, $\Delta$-min stability coincides with weak stability. -/
theorem exists_delta_isDeltaMinStable_iff_isWeaklyStable [Finite E]
    (I : MaxCGSMTIInstance U W E) :
    ∃ Δ > 0, ∀ M : Finset E, I.IsDeltaMinStable Δ M ↔ I.IsWeaklyStable M := by
  obtain ⟨ε, hεpos, hε⟩ := I.exists_pos_min_improvement
  refine ⟨ε, hεpos, fun M ↦ ⟨fun ⟨hM, hst⟩ ↦ ⟨hM, fun e hb ↦ ?_⟩, fun ⟨hM, hst⟩ ↦
    ⟨hM, fun e hb ↦ (hst e hb).elim⟩⟩⟩
  have hlt := hst e hb
  have ⟨hU, hW⟩ := hε M hM e
  have hmin : ε ≤ min (I.prefU e - I.matchValU M (I.graph.left e))
      (I.prefW e - I.matchValW M (I.graph.right e)) :=
    le_min (hU hb.2.1) (hW hb.2.2)
  exact not_lt_of_ge hmin hlt

/-- For sufficiently small $\Delta > 0$, $\Delta$-max stability coincides with weak stability. -/
theorem exists_delta_isDeltaMaxStable_iff_isWeaklyStable [Finite E]
    (I : MaxCGSMTIInstance U W E) :
    ∃ Δ > 0, ∀ M : Finset E, I.IsDeltaMaxStable Δ M ↔ I.IsWeaklyStable M := by
  obtain ⟨ε, hεpos, hε⟩ := I.exists_pos_min_improvement
  refine ⟨ε, hεpos, fun M ↦ ⟨fun ⟨hM, hst⟩ ↦ ⟨hM, fun e hb ↦ ?_⟩, fun ⟨hM, hst⟩ ↦
    ⟨hM, fun e hb ↦ (hst e hb).elim⟩⟩⟩
  have hlt := hst e hb
  have ⟨hU, _⟩ := hε M hM e
  have hmax : ε ≤ max (I.prefU e - I.matchValU M (I.graph.left e))
      (I.prefW e - I.matchValW M (I.graph.right e)) :=
    (hU hb.2.1).trans (le_max_left _ _)
  exact not_lt_of_ge hmax hlt

/-- When the $\gamma_e^v$ thresholds are smaller than every positive preference improvement,
$c\gamma$-stability coincides with $c\gamma$-max stability (with respect to the $\delta_e^v$
thresholds). -/
theorem isCGStable_iff_isCGMaxStable_of_small_gamma {I : MaxCGSMTIInstance U W E}
    {M : Finset E}
    (hsmallU : ∀ e : E, I.matchValU M (I.graph.left e) < I.prefU e →
      I.gammaU e ≤ I.prefU e - I.matchValU M (I.graph.left e))
    (hsmallW : ∀ e : E, I.matchValW M (I.graph.right e) < I.prefW e →
      I.gammaW e ≤ I.prefW e - I.matchValW M (I.graph.right e)) :
    I.IsCGStable M ↔
      I.IsCriticalMatching M ∧
        ∀ e : E, I.Blocks M e → I.IsCriticalMatching (I.graph.swapMatch M e) →
          ¬ (I.deltaU e ≤ I.prefU e - I.matchValU M (I.graph.left e) ∨
              I.deltaW e ≤ I.prefW e - I.matchValW M (I.graph.right e)) := by
  constructor
  · rintro ⟨hcrit, hst⟩
    refine ⟨hcrit, fun e hb hswap hdisj ↦ hst e ⟨hswap, ?_⟩⟩
    rcases hdisj with hU | hW
    · exact Or.inr ⟨hU, hsmallW e hb.2.2⟩
    · exact Or.inl ⟨hsmallU e hb.2.1, hW⟩
  · rintro ⟨hcrit, hst⟩
    refine ⟨hcrit, fun e hb ↦ ?_⟩
    have hblk := hb.blocks hcrit.1
    refine hst e hblk hb.1 ?_
    rcases hb.2 with ⟨_, hW⟩ | ⟨hU, _⟩
    · exact Or.inr hW
    · exact Or.inl hU

/-- When $\delta_e^w$ is sufficiently close to $\gamma_e^w$ that no $W$-side improvement lies in
$[\gamma_e^w, \delta_e^w)$, $c\gamma$-stability coincides with $c\gamma$-min stability. -/
theorem isCGStable_iff_isCGMinStable_of_close_delta {I : MaxCGSMTIInstance U W E}
    {M : Finset E}
    (hcloseW : ∀ e : E, I.gammaW e ≤ I.prefW e - I.matchValW M (I.graph.right e) →
      I.deltaW e ≤ I.prefW e - I.matchValW M (I.graph.right e)) :
    I.IsCGStable M ↔ I.IsCGMinStable M := by
  refine ⟨fun ⟨hcrit, hst⟩ ↦ ⟨hcrit, fun e hb ↦ hst e ⟨hb.2.1, Or.inl ⟨hb.2.2.1,
    hcloseW e hb.2.2.2⟩⟩⟩, IsCGMinStable.isCGStable⟩

/-- An edge `e` whose $\gamma_e^u$ exceeds $p_u(e) - p_u(\emptyset)$ (or $\gamma_e^w$ exceeds
$p_w(e) - p_w(\emptyset)$) can never $c\gamma$-block any matching, modeling free edges. -/
theorem not_cgBlocks_of_large_gamma {I : MaxCGSMTIInstance U W E} {M : Finset E}
    (hM : I.graph.IsMatching M) {e : E}
    (hbig : I.prefU e - I.unmatchedU (I.graph.left e) < I.gammaU e ∨
      I.prefW e - I.unmatchedW (I.graph.right e) < I.gammaW e) :
    ¬ I.CGBlocks M e := by
  intro hb
  have hmin := hb.cgMinBlocks hM
  have hvalU : I.unmatchedU (I.graph.left e) ≤ I.matchValU M (I.graph.left e) := by
    by_cases hcov : I.graph.CoversU M (I.graph.left e)
    · obtain ⟨f, hfM, hfe⟩ := hcov
      rw [← hfe, matchValU_eq_of_mem hM hfM]
      exact (I.unmatchedU_nonpos _).trans (I.prefU_nonneg f)
    · rw [matchValU_eq_unmatched hcov]
  have hvalW : I.unmatchedW (I.graph.right e) ≤ I.matchValW M (I.graph.right e) := by
    by_cases hcov : I.graph.CoversW M (I.graph.right e)
    · obtain ⟨g, hgM, hge⟩ := hcov
      rw [← hge, matchValW_eq_of_mem hM hgM]
      exact (I.unmatchedW_nonpos _).trans (I.prefW_nonneg g)
    · rw [matchValW_eq_unmatched hcov]
  rcases hbig with hU | hW
  · linarith [hmin.2.2.1]
  · linarith [hmin.2.2.2]

end MaxCGSMTIInstance

end Papers.arxiv_2304_02558
