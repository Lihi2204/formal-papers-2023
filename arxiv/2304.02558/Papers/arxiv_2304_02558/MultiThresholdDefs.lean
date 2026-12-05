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

public import Papers.arxiv_2304_02558.Defs
public import Papers.arxiv_2304_02558.CopyOrder
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Multi-Threshold Stability and $\gamma$-Sum Stability Definitions (Remark 1 of `arXiv:2304.02558`)

This module defines the $k$-threshold stability framework (`MultiThresholdInstance U W E k`) and
the $\gamma$-sum stability framework (`GammaSumInstance U W E`) from Remark 1 of
`arXiv:2304.02558` (`main.tex:391-394`), embeds `MaxCGSMTIInstance` as the $k = 2$ specialization,
and establishes the exact constructive reduction `gammaSumToMultiThreshold` showing that
$\gamma$-sum stability is an exact special case of $k$-threshold stability with uniform
$k \le 2|E| + 3$ (and $k \le |U| + |W| + 3$ on simple bipartite graphs).

## Main definitions

* `Papers.arxiv_2304_02558.MultiThresholdInstance`: $k$-threshold critical-edge SMTI instance.
* `Papers.arxiv_2304_02558.MultiThresholdInstance.MultiThresholdBlocks`,
  `IsMultiThresholdStable`: $k$-threshold blocking and stability.
* `Papers.arxiv_2304_02558.MultiThresholdInstance.ofMaxCGSMTI`: $k = 2$ embedding.
* `Papers.arxiv_2304_02558.GammaSumInstance`, `GammaSumBlocks`, `IsGammaSumStable`:
  $\gamma$-sum blocking and stability.
* `Papers.arxiv_2304_02558.GammaSumInstance.gammaSumToMultiThreshold`: exact reduction to
  $k$-threshold stability.

## Main results

* `Papers.arxiv_2304_02558.MultiThresholdInstance.ofMaxCGSMTI_isMultiThresholdStable_iff`:
  exact equivalence with `MaxCGSMTIInstance.IsCGStable` at $k = 2$.
* `Papers.arxiv_2304_02558.GammaSumInstance.gammaSumK_le`, `gammaSumK_le_simple`:
  explicit bounds $k \le 2|E| + 3$ and $k \le |U| + |W| + 3$ (simple graphs).
* `Papers.arxiv_2304_02558.GammaSumInstance.gammaSumBlocks_iff_multiThresholdBlocks`,
  `isGammaSumStable_iff_isMultiThresholdStable`: exact equivalence of $\gamma$-sum stability and
  $k$-threshold stability.

## References

* Gergely Csáji, *A Simple 1.5-Approximation Algorithm for a Wide Range of Max-SMTI Problems*,
  `arXiv:2304.02558`, Remark 1 (`main.tex:391-394`).
-/

public section

namespace Papers.arxiv_2304_02558

open Set

/-! ### 1. Matching Partner Lookup Helpers on `BipartiteMultigraph` -/

namespace BipartiteMultigraph

variable {U W E : Type*}

/-- The unique edge of matching `M` incident to `u ∈ U`, if any. -/
noncomputable def matchEdgeU (G : BipartiteMultigraph U W E) (M : Finset E) (u : U) : Option E := by
  classical
  exact if h : ∃ e ∈ M, G.left e = u then some h.choose else none

/-- The unique edge of matching `M` incident to `w ∈ W`, if any. -/
noncomputable def matchEdgeW (G : BipartiteMultigraph U W E) (M : Finset E) (w : W) : Option E := by
  classical
  exact if h : ∃ e ∈ M, G.right e = w then some h.choose else none

/-- Characterization of `G.matchEdgeU M u = some f` for a matching `M`. -/
theorem matchEdgeU_eq_some_iff {G : BipartiteMultigraph U W E} {M : Finset E}
    (hM : G.IsMatching M) {u : U} {f : E} :
    G.matchEdgeU M u = some f ↔ f ∈ M ∧ G.left f = u := by
  classical
  dsimp only [matchEdgeU]
  split_ifs with h
  · constructor
    · intro heq
      have hch := h.choose_spec
      rwa [Option.some.inj heq] at hch
    · rintro ⟨hfM, hfu⟩
      exact congrArg some (hM.left_inj h.choose_spec.1 hfM (h.choose_spec.2.trans hfu.symm))
  · exact ⟨fun h' ↦ h'.elim, fun ⟨hfM, hfu⟩ ↦ absurd ⟨f, hfM, hfu⟩ h⟩

/-- Characterization of `G.matchEdgeW M w = some g` for a matching `M`. -/
theorem matchEdgeW_eq_some_iff {G : BipartiteMultigraph U W E} {M : Finset E}
    (hM : G.IsMatching M) {w : W} {g : E} :
    G.matchEdgeW M w = some g ↔ g ∈ M ∧ G.right g = w := by
  classical
  dsimp only [matchEdgeW]
  split_ifs with h
  · constructor
    · intro heq
      have hch := h.choose_spec
      rwa [Option.some.inj heq] at hch
    · rintro ⟨hgM, hgw⟩
      exact congrArg some (hM.right_inj h.choose_spec.1 hgM (h.choose_spec.2.trans hgw.symm))
  · exact ⟨fun h' ↦ h'.elim, fun ⟨hgM, hgw⟩ ↦ absurd ⟨g, hgM, hgw⟩ h⟩

end BipartiteMultigraph

/-! ### 2. Multi-Threshold Stability Model (`main.tex:391-394`) -/

/-- A $k$-threshold critical-edge SMTI instance (`arXiv:2304.02558`, Remark 1, `main.tex:392`),
generalizing `MaxCGSMTIInstance` ($k = 2$) to $k$ strictly increasing positive thresholds
`0 < threshU e 0 < ... < threshU e (k - 1)` and `0 < threshW e 0 < ... < threshW e (k - 1)`. -/
@[ext]
structure MultiThresholdInstance (U W E : Type*) (k : ℕ) where
  /-- Underlying bipartite multigraph. -/
  graph : BipartiteMultigraph U W E
  /-- Nonnegative preference valuation for $U$-vertices. -/
  prefU : E → ℝ
  /-- Nonnegative preference valuation for $W$-vertices. -/
  prefW : E → ℝ
  /-- Preference valuations on $U$ are nonnegative. -/
  prefU_nonneg : ∀ e, 0 ≤ prefU e
  /-- Preference valuations on $W$ are nonnegative. -/
  prefW_nonneg : ∀ e, 0 ≤ prefW e
  /-- Valuation of remaining unmatched for $U$-vertices (nonpositive). -/
  unmatchedU : U → ℝ
  /-- Valuation of remaining unmatched for $W$-vertices (nonpositive). -/
  unmatchedW : W → ℝ
  /-- Unmatched valuations on $U$ are nonpositive. -/
  unmatchedU_nonpos : ∀ u, unmatchedU u ≤ 0
  /-- Unmatched valuations on $W$ are nonpositive. -/
  unmatchedW_nonpos : ∀ w, unmatchedW w ≤ 0
  /-- Set of critical vertices in $U$. -/
  critU : Set U
  /-- Set of critical vertices in $W$. -/
  critW : Set W
  /-- Set of critical edges $E_c \subseteq E$. -/
  critEdge : Set E
  /-- $k$ positive strictly increasing improvement thresholds on the $U$-side. -/
  threshU : E → Fin k → ℝ
  /-- $k$ positive strictly increasing improvement thresholds on the $W$-side. -/
  threshW : E → Fin k → ℝ
  /-- Positivity of $U$-side thresholds. -/
  threshU_pos : ∀ e i, 0 < threshU e i
  /-- Positivity of $W$-side thresholds. -/
  threshW_pos : ∀ e i, 0 < threshW e i
  /-- Strict monotonicity of $U$-side thresholds. -/
  threshU_strictMono : ∀ e, StrictMono (threshU e)
  /-- Strict monotonicity of $W$-side thresholds. -/
  threshW_strictMono : ∀ e, StrictMono (threshW e)

namespace MultiThresholdInstance

variable {U W E : Type*} {k : ℕ}

/-- Exact $U \leftrightarrow W$ duality involution on `MultiThresholdInstance`. -/
abbrev swap (I : MultiThresholdInstance U W E k) : MultiThresholdInstance W U E k where
  graph := I.graph.swap
  prefU := I.prefW
  prefW := I.prefU
  prefU_nonneg := I.prefW_nonneg
  prefW_nonneg := I.prefU_nonneg
  unmatchedU := I.unmatchedW
  unmatchedW := I.unmatchedU
  unmatchedU_nonpos := I.unmatchedW_nonpos
  unmatchedW_nonpos := I.unmatchedU_nonpos
  critU := I.critW
  critW := I.critU
  critEdge := I.critEdge
  threshU := I.threshW
  threshW := I.threshU
  threshU_pos := I.threshW_pos
  threshW_pos := I.threshU_pos
  threshU_strictMono := I.threshW_strictMono
  threshW_strictMono := I.threshU_strictMono

/-- Critical weight of an edge (0, 1, or 2): number of critical endpoints if `e ∈ I.critEdge`. -/
noncomputable def critWeight (I : MultiThresholdInstance U W E k) (e : E) : ℕ := by
  classical
  exact if e ∈ I.critEdge then
    (if I.graph.left e ∈ I.critU then 1 else 0) +
      (if I.graph.right e ∈ I.critW then 1 else 0)
  else 0

/-- Explicit conditional formula for `critWeight`. -/
theorem critWeight_eq_ite (I : MultiThresholdInstance U W E k) (e : E)
    [Decidable (e ∈ I.critEdge)] [Decidable (I.graph.left e ∈ I.critU)]
    [Decidable (I.graph.right e ∈ I.critW)] :
    I.critWeight e =
      if e ∈ I.critEdge then
        (if I.graph.left e ∈ I.critU then 1 else 0) +
          (if I.graph.right e ∈ I.critW then 1 else 0)
      else 0 := by
  classical
  simp only [critWeight]
  by_cases h1 : e ∈ I.critEdge <;> by_cases h2 : I.graph.left e ∈ I.critU <;>
    by_cases h3 : I.graph.right e ∈ I.critW <;> simp [h1, h2, h3]

/-- `critWeight` is invariant under `swap`. -/
theorem swap_critWeight (I : MultiThresholdInstance U W E k) (e : E) :
    I.swap.critWeight e = I.critWeight e := by
  classical
  rw [critWeight_eq_ite, critWeight_eq_ite]
  by_cases h1 : e ∈ I.critEdge <;> by_cases h2 : I.graph.left e ∈ I.critU <;>
    by_cases h3 : I.graph.right e ∈ I.critW <;> simp [h1, h2, h3]

/-- An edge is effectively critical if it lies in `critEdge` and has a critical endpoint. -/
def IsEffCritEdge (I : MultiThresholdInstance U W E k) (e : E) : Prop :=
  e ∈ I.critEdge ∧ (I.graph.left e ∈ I.critU ∨ I.graph.right e ∈ I.critW)

/-- Characterization of `IsEffCritEdge`. -/
theorem isEffCritEdge_iff (I : MultiThresholdInstance U W E k) (e : E) :
    I.IsEffCritEdge e ↔ e ∈ I.critEdge ∧ (I.graph.left e ∈ I.critU ∨ I.graph.right e ∈ I.critW) :=
  Iff.rfl

/-- Total number of critical vertices covered by critical edges in `M`. -/
noncomputable def critCount (I : MultiThresholdInstance U W E k) (M : Finset E) : ℕ :=
  ∑ e ∈ M, I.critWeight e

/-- Explicit sum formula for `critCount`. -/
theorem critCount_eq_sum (I : MultiThresholdInstance U W E k) (M : Finset E) :
    I.critCount M = ∑ e ∈ M, I.critWeight e := by rfl

/-- `critCount` is invariant under `swap`. -/
theorem swap_critCount (I : MultiThresholdInstance U W E k) (M : Finset E) :
    I.swap.critCount M = I.critCount M := by
  simp only [critCount_eq_sum, swap_critWeight]

/-- Number of critical vertices in $U$. -/
noncomputable def numCritU [Fintype U] (I : MultiThresholdInstance U W E k) : ℕ := by
  classical
  exact (Finset.univ.filter (· ∈ I.critU)).card

/-- Number of critical vertices in $W$. -/
noncomputable def numCritW [Fintype W] (I : MultiThresholdInstance U W E k) : ℕ := by
  classical
  exact (Finset.univ.filter (· ∈ I.critW)).card

/-- `numCritU` of `I.swap` equals `numCritW I`. -/
theorem numCritU_swap [Fintype W] (I : MultiThresholdInstance U W E k) :
    I.swap.numCritU = I.numCritW := by
  classical
  simp only [numCritU, numCritW]

/-- `numCritW` of `I.swap` equals `numCritU I`. -/
theorem numCritW_swap [Fintype U] (I : MultiThresholdInstance U W E k) :
    I.swap.numCritW = I.numCritU := by
  classical
  simp only [numCritU, numCritW]

/-- Explicit cardinality formula for `numCritU`. -/
theorem numCritU_eq_card [Fintype U] (I : MultiThresholdInstance U W E k) :
    I.numCritU = (by classical exact (Finset.univ.filter (· ∈ I.critU)).card) := by
  rfl

/-- A matching `M` is *critical* if it maximizes `I.critCount` among all matchings. -/
def IsCriticalMatching (I : MultiThresholdInstance U W E k) (M : Finset E) : Prop :=
  I.graph.IsMatching M ∧ ∀ N : Finset E, I.graph.IsMatching N → I.critCount N ≤ I.critCount M

/-- Characterization of `IsCriticalMatching`. -/
theorem isCriticalMatching_iff {I : MultiThresholdInstance U W E k} {M : Finset E} :
    I.IsCriticalMatching M ↔
      I.graph.IsMatching M ∧ ∀ N : Finset E, I.graph.IsMatching N → I.critCount N ≤ I.critCount M :=
  Iff.rfl

/-- Valuation of vertex `u ∈ U` under matching `M`. -/
noncomputable def matchValU (I : MultiThresholdInstance U W E k) (M : Finset E) (u : U) : ℝ :=
  match I.graph.matchEdgeU M u with
  | some f => I.prefU f
  | none => I.unmatchedU u

/-- Valuation of vertex `w ∈ W` under matching `M`. -/
noncomputable def matchValW (I : MultiThresholdInstance U W E k) (M : Finset E) (w : W) : ℝ :=
  match I.graph.matchEdgeW M w with
  | some g => I.prefW g
  | none => I.unmatchedW w

/-- If `f ∈ M` has `left f = u` in matching `M`, then `I.matchValU M u = I.prefU f`. -/
theorem matchValU_eq_of_mem {I : MultiThresholdInstance U W E k} {M : Finset E}
    (hM : I.graph.IsMatching M) {f : E} (hfM : f ∈ M) {u : U} (hfu : I.graph.left f = u) :
    I.matchValU M u = I.prefU f := by
  rw [matchValU, (I.graph.matchEdgeU_eq_some_iff hM).mpr ⟨hfM, hfu⟩]

/-- If `u` is unmatched in `M`, then `I.matchValU M u = I.unmatchedU u`. -/
theorem matchValU_eq_of_unmatched {I : MultiThresholdInstance U W E k} {M : Finset E}
    {u : U} (h : I.graph.matchEdgeU M u = none) :
    I.matchValU M u = I.unmatchedU u := by
  rw [matchValU, h]

/-- If `g ∈ M` has `right g = w` in matching `M`, then `I.matchValW M w = I.prefW g`. -/
theorem matchValW_eq_of_mem {I : MultiThresholdInstance U W E k} {M : Finset E}
    (hM : I.graph.IsMatching M) {g : E} (hgM : g ∈ M) {w : W} (hgw : I.graph.right g = w) :
    I.matchValW M w = I.prefW g := by
  rw [matchValW, (I.graph.matchEdgeW_eq_some_iff hM).mpr ⟨hgM, hgw⟩]

/-- If `w` is unmatched in `M`, then `I.matchValW M w = I.unmatchedW w`. -/
theorem matchValW_eq_of_unmatched {I : MultiThresholdInstance U W E k} {M : Finset E}
    {w : W} (h : I.graph.matchEdgeW M w = none) :
    I.matchValW M w = I.unmatchedW w := by
  rw [matchValW, h]

/-- Edge `e ∉ M` *$k$-threshold blocks* matching `M` (`arXiv:2304.02558`, Remark 1, `main.tex:392`)
if `M - M(u) - M(w) + e` is critical and there exists `i : Fin k` such that
`p_u(e) ≥ p_u(M(u)) + (γ_e^u)_i` and `p_w(e) ≥ p_w(M(w)) + (γ_e^w)_{k - 1 - i}`. -/
def MultiThresholdBlocks (I : MultiThresholdInstance U W E k) (M : Finset E) (e : E) : Prop :=
  e ∉ M ∧
  I.IsCriticalMatching (I.graph.swapMatch M e) ∧
  ∃ i : Fin k,
    I.threshU e i ≤ I.prefU e - I.matchValU M (I.graph.left e) ∧
    I.threshW e i.rev ≤ I.prefW e - I.matchValW M (I.graph.right e)

/-- Characterization of `MultiThresholdBlocks`. -/
theorem multiThresholdBlocks_iff {I : MultiThresholdInstance U W E k} {M : Finset E} {e : E} :
    I.MultiThresholdBlocks M e ↔
      e ∉ M ∧
      I.IsCriticalMatching (I.graph.swapMatch M e) ∧
      ∃ i : Fin k,
        I.threshU e i ≤ I.prefU e - I.matchValU M (I.graph.left e) ∧
        I.threshW e i.rev ≤ I.prefW e - I.matchValW M (I.graph.right e) :=
  Iff.rfl

/-- A matching `M` is *$k$-threshold stable* (`arXiv:2304.02558`, Remark 1) if it is critical and
admits no $k$-threshold blocking edge. -/
def IsMultiThresholdStable (I : MultiThresholdInstance U W E k) (M : Finset E) : Prop :=
  I.IsCriticalMatching M ∧ ∀ e : E, ¬ I.MultiThresholdBlocks M e

/-- Characterization of `IsMultiThresholdStable`. -/
theorem isMultiThresholdStable_iff {I : MultiThresholdInstance U W E k} {M : Finset E} :
    I.IsMultiThresholdStable M ↔ I.IsCriticalMatching M ∧ ∀ e : E, ¬ I.MultiThresholdBlocks M e :=
  Iff.rfl

/-- Embedding of a two-threshold `MaxCGSMTIInstance` into `MultiThresholdInstance _ _ _ 2`. -/
def ofMaxCGSMTI (I : MaxCGSMTIInstance U W E) : MultiThresholdInstance U W E 2 where
  graph := I.graph
  prefU := I.prefU
  prefW := I.prefW
  prefU_nonneg := I.prefU_nonneg
  prefW_nonneg := I.prefW_nonneg
  unmatchedU := I.unmatchedU
  unmatchedW := I.unmatchedW
  unmatchedU_nonpos := I.unmatchedU_nonpos
  unmatchedW_nonpos := I.unmatchedW_nonpos
  critU := I.critU
  critW := I.critW
  critEdge := I.critEdge
  threshU e i := if i.1 = 0 then I.gammaU e else I.deltaU e
  threshW e i := if i.1 = 0 then I.gammaW e else I.deltaW e
  threshU_pos e i := by
    rcases i with ⟨i, hi⟩
    by_cases h0 : i = 0
    · simp only [h0, ↓reduceIte]; exact I.gammaU_pos e
    · simp only [h0, ↓reduceIte]; exact I.deltaU_pos e
  threshW_pos e i := by
    rcases i with ⟨i, hi⟩
    by_cases h0 : i = 0
    · simp only [h0, ↓reduceIte]; exact I.gammaW_pos e
    · simp only [h0, ↓reduceIte]; exact I.deltaW_pos e
  threshU_strictMono e i j hij := by
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    have h1 : i = 0 := by change i < j at hij; omega
    have h2 : j = 1 := by change i < j at hij; omega
    subst h1; subst h2; simpa using I.gammaU_lt_deltaU e
  threshW_strictMono e i j hij := by
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    have h1 : i = 0 := by change i < j at hij; omega
    have h2 : j = 1 := by change i < j at hij; omega
    subst h1; subst h2; simpa using I.gammaW_lt_deltaW e

/-- Exact equivalence between `MaxCGSMTIInstance.IsCGStable` and `IsMultiThresholdStable` at
`k = 2`. -/
theorem ofMaxCGSMTI_isMultiThresholdStable_iff (I : MaxCGSMTIInstance U W E) (M : Finset E) :
    (ofMaxCGSMTI I).IsMultiThresholdStable M ↔ I.IsCGStable M := by
  have hcw : ∀ e, (ofMaxCGSMTI I).critWeight e = I.critWeight e := fun e ↦ by
    classical
    rw [critWeight_eq_ite, MaxCGSMTIInstance.critWeight_eq_ite]
    rfl
  have hcc : ∀ K, (ofMaxCGSMTI I).critCount K = I.critCount K := fun K ↦ by
    simp only [critCount_eq_sum, MaxCGSMTIInstance.critCount_eq_sum, hcw]
  have hcrit : ∀ K, (ofMaxCGSMTI I).IsCriticalMatching K ↔ I.IsCriticalMatching K := fun K ↦ by
    rw [isCriticalMatching_iff, MaxCGSMTIInstance.isCriticalMatching_iff]
    simp only [hcc]
    rfl
  have hvalU : ∀ {u}, I.graph.IsMatching M → (ofMaxCGSMTI I).matchValU M u = I.matchValU M u := by
    intro u hM
    cases hm : I.graph.matchEdgeU M u with
    | none =>
      rw [matchValU_eq_of_unmatched hm]
      have hnc : ¬ I.graph.CoversU M u := fun hcov ↦ by
        rcases I.graph.coversU_iff.mp hcov with ⟨f, hfM, hfu⟩
        have := (I.graph.matchEdgeU_eq_some_iff hM).mpr ⟨hfM, hfu⟩; rw [hm] at this; cases this
      exact (I.matchValU_eq_unmatched hnc).symm
    | some f =>
      have ⟨hfM, hfu⟩ := (I.graph.matchEdgeU_eq_some_iff hM).mp hm
      rw [matchValU_eq_of_mem hM hfM hfu, ← hfu, I.matchValU_eq_of_mem hM hfM]
      rfl
  have hvalW : ∀ {w}, I.graph.IsMatching M → (ofMaxCGSMTI I).matchValW M w = I.matchValW M w := by
    intro w hM
    cases hm : I.graph.matchEdgeW M w with
    | none =>
      rw [matchValW_eq_of_unmatched hm]
      have hnc : ¬ I.graph.CoversW M w := fun hcov ↦ by
        rcases I.graph.coversW_iff.mp hcov with ⟨g, hgM, hgw⟩
        have := (I.graph.matchEdgeW_eq_some_iff hM).mpr ⟨hgM, hgw⟩; rw [hm] at this; cases this
      exact (I.matchValW_eq_unmatched hnc).symm
    | some g =>
      have ⟨hgM, hgw⟩ := (I.graph.matchEdgeW_eq_some_iff hM).mp hm
      rw [matchValW_eq_of_mem hM hgM hgw, ← hgw, I.matchValW_eq_of_mem hM hgM]
      rfl
  rw [isMultiThresholdStable_iff, MaxCGSMTIInstance.isCGStable_iff, hcrit]
  refine and_congr_right fun hMcrit ↦ forall_congr' fun e ↦ not_congr ?_
  have hM : I.graph.IsMatching M := (MaxCGSMTIInstance.isCriticalMatching_iff.mp hMcrit).1
  rw [multiThresholdBlocks_iff, MaxCGSMTIInstance.cgBlocks_iff, hcrit]
  change (e ∉ M ∧ I.IsCriticalMatching (I.graph.swapMatch M e) ∧
      ∃ i : Fin 2, (ofMaxCGSMTI I).threshU e i ≤
          I.prefU e - (ofMaxCGSMTI I).matchValU M (I.graph.left e) ∧
        (ofMaxCGSMTI I).threshW e i.rev ≤
          I.prefW e - (ofMaxCGSMTI I).matchValW M (I.graph.right e)) ↔ _
  rw [hvalU hM, hvalW hM]
  constructor
  · rintro ⟨_, hsw, ⟨i, hi⟩, h1, h2⟩
    refine ⟨hsw, ?_⟩
    by_cases h0 : i = 0
    · subst h0
      exact Or.inl ⟨by simpa [ofMaxCGSMTI] using h1,
        by simpa [ofMaxCGSMTI, Fin.rev] using h2⟩
    · have hi1 : i = 1 := by omega
      subst hi1
      exact Or.inr ⟨by simpa [ofMaxCGSMTI] using h1,
        by simpa [ofMaxCGSMTI, Fin.rev] using h2⟩
  · rintro ⟨hsw, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have heNotM : e ∉ M := fun heM ↦ by
        rw [I.matchValU_eq_of_mem hM heM] at h1; linarith [I.gammaU_pos e]
      exact ⟨heNotM, hsw, ⟨0, by omega⟩, by simpa [ofMaxCGSMTI] using h1,
        by simpa [ofMaxCGSMTI, Fin.rev] using h2⟩
    · have heNotM : e ∉ M := fun heM ↦ by
        rw [I.matchValU_eq_of_mem hM heM] at h1; linarith [I.deltaU_pos e]
      exact ⟨heNotM, hsw, ⟨1, by omega⟩, by simpa [ofMaxCGSMTI] using h1,
        by simpa [ofMaxCGSMTI, Fin.rev] using h2⟩

end MultiThresholdInstance

/-! ### 3. $\gamma$-Sum Stability and Exact Reduction (`main.tex:392`) -/

/-- A $\gamma$-sum stability instance (`arXiv:2304.02558`, Remark 1, `main.tex:392`), where each
edge $e$ carries a single positive threshold $\gamma_e > 0$. -/
@[ext]
structure GammaSumInstance (U W E : Type*) where
  /-- Underlying bipartite multigraph. -/
  graph : BipartiteMultigraph U W E
  /-- Nonnegative preference valuation for $U$-vertices. -/
  prefU : E → ℝ
  /-- Nonnegative preference valuation for $W$-vertices. -/
  prefW : E → ℝ
  /-- Preference valuations on $U$ are nonnegative. -/
  prefU_nonneg : ∀ e, 0 ≤ prefU e
  /-- Preference valuations on $W$ are nonnegative. -/
  prefW_nonneg : ∀ e, 0 ≤ prefW e
  /-- Valuation of remaining unmatched for $U$-vertices (nonpositive). -/
  unmatchedU : U → ℝ
  /-- Valuation of remaining unmatched for $W$-vertices (nonpositive). -/
  unmatchedW : W → ℝ
  /-- Unmatched valuations on $U$ are nonpositive. -/
  unmatchedU_nonpos : ∀ u, unmatchedU u ≤ 0
  /-- Unmatched valuations on $W$ are nonpositive. -/
  unmatchedW_nonpos : ∀ w, unmatchedW w ≤ 0
  /-- Set of critical vertices in $U$. -/
  critU : Set U
  /-- Set of critical vertices in $W$. -/
  critW : Set W
  /-- Set of critical edges $E_c \subseteq E$. -/
  critEdge : Set E
  /-- Positive combined improvement threshold $\gamma_e > 0$ per edge. -/
  gamma : E → ℝ
  /-- Positivity of $\gamma_e$. -/
  gamma_pos : ∀ e, 0 < gamma e

namespace GammaSumInstance

variable {U W E : Type*}

/-- Critical weight of an edge in a `GammaSumInstance`. -/
noncomputable def critWeight (I : GammaSumInstance U W E) (e : E) : ℕ := by
  classical
  exact if e ∈ I.critEdge then
    (if I.graph.left e ∈ I.critU then 1 else 0) +
      (if I.graph.right e ∈ I.critW then 1 else 0)
  else 0

/-- Explicit conditional formula for `GammaSumInstance.critWeight`. -/
theorem critWeight_eq_ite (I : GammaSumInstance U W E) (e : E)
    [Decidable (e ∈ I.critEdge)] [Decidable (I.graph.left e ∈ I.critU)]
    [Decidable (I.graph.right e ∈ I.critW)] :
    I.critWeight e =
      if e ∈ I.critEdge then
        (if I.graph.left e ∈ I.critU then 1 else 0) +
          (if I.graph.right e ∈ I.critW then 1 else 0)
      else 0 := by
  classical
  simp only [critWeight]
  by_cases h1 : e ∈ I.critEdge <;> by_cases h2 : I.graph.left e ∈ I.critU <;>
    by_cases h3 : I.graph.right e ∈ I.critW <;> simp [h1, h2, h3]

/-- Total critical-vertex coverage of `M` in a `GammaSumInstance`. -/
noncomputable def critCount (I : GammaSumInstance U W E) (M : Finset E) : ℕ :=
  ∑ e ∈ M, I.critWeight e

/-- Explicit sum formula for `GammaSumInstance.critCount`. -/
theorem critCount_eq_sum (I : GammaSumInstance U W E) (M : Finset E) :
    I.critCount M = ∑ e ∈ M, I.critWeight e := by rfl

/-- A matching is critical in a `GammaSumInstance` if it maximizes `I.critCount`. -/
def IsCriticalMatching (I : GammaSumInstance U W E) (M : Finset E) : Prop :=
  I.graph.IsMatching M ∧ ∀ N : Finset E, I.graph.IsMatching N → I.critCount N ≤ I.critCount M

/-- Characterization of `GammaSumInstance.IsCriticalMatching`. -/
theorem isCriticalMatching_iff {I : GammaSumInstance U W E} {M : Finset E} :
    I.IsCriticalMatching M ↔
      I.graph.IsMatching M ∧ ∀ N : Finset E, I.graph.IsMatching N → I.critCount N ≤ I.critCount M :=
  Iff.rfl

/-- Valuation of `u ∈ U` under matching `M`. -/
noncomputable def matchValU (I : GammaSumInstance U W E) (M : Finset E) (u : U) : ℝ :=
  match I.graph.matchEdgeU M u with
  | some f => I.prefU f
  | none => I.unmatchedU u

/-- Value of `GammaSumInstance.matchValU` at a matched vertex. -/
theorem matchValU_eq_of_mem (I : GammaSumInstance U W E) {M : Finset E}
    (hM : I.graph.IsMatching M) {f : E} {u : U} (hf : f ∈ M) (hfu : I.graph.left f = u) :
    I.matchValU M u = I.prefU f := by
  rw [matchValU, (I.graph.matchEdgeU_eq_some_iff hM).mpr ⟨hf, hfu⟩]

/-- Valuation of `w ∈ W` under matching `M`. -/
noncomputable def matchValW (I : GammaSumInstance U W E) (M : Finset E) (w : W) : ℝ :=
  match I.graph.matchEdgeW M w with
  | some g => I.prefW g
  | none => I.unmatchedW w

/-- Edge `e ∉ M` *$\gamma$-sum blocks* matching `M` (`arXiv:2304.02558`, Remark 1, `main.tex:392`)
if `M - M(u) - M(w) + e` is critical, both endpoints strictly improve, and the sum of the two
improvements is at least `I.gamma e`. -/
def GammaSumBlocks (I : GammaSumInstance U W E) (M : Finset E) (e : E) : Prop :=
  e ∉ M ∧
  I.IsCriticalMatching (I.graph.swapMatch M e) ∧
  I.matchValU M (I.graph.left e) < I.prefU e ∧
  I.matchValW M (I.graph.right e) < I.prefW e ∧
  I.gamma e ≤
    (I.prefU e - I.matchValU M (I.graph.left e)) +
    (I.prefW e - I.matchValW M (I.graph.right e))

/-- Characterization of `GammaSumBlocks`. -/
theorem gammaSumBlocks_iff {I : GammaSumInstance U W E} {M : Finset E} {e : E} :
    I.GammaSumBlocks M e ↔
      e ∉ M ∧
      I.IsCriticalMatching (I.graph.swapMatch M e) ∧
      I.matchValU M (I.graph.left e) < I.prefU e ∧
      I.matchValW M (I.graph.right e) < I.prefW e ∧
      I.gamma e ≤
        (I.prefU e - I.matchValU M (I.graph.left e)) +
        (I.prefW e - I.matchValW M (I.graph.right e)) :=
  Iff.rfl

/-- A matching `M` is *$\gamma$-sum stable* (`arXiv:2304.02558`, Remark 1) if it is critical and
admits no $\gamma$-sum blocking edge. -/
def IsGammaSumStable (I : GammaSumInstance U W E) (M : Finset E) : Prop :=
  I.IsCriticalMatching M ∧ ∀ e : E, ¬ I.GammaSumBlocks M e

/-- Characterization of `IsGammaSumStable`. -/
theorem isGammaSumStable_iff {I : GammaSumInstance U W E} {M : Finset E} :
    I.IsGammaSumStable M ↔ I.IsCriticalMatching M ∧ ∀ e : E, ¬ I.GammaSumBlocks M e :=
  Iff.rfl

/-- Possible $U$-side improvements for edge `e` across incident edges and remaining unmatched. -/
private noncomputable def diffSetU [Fintype E] (I : GammaSumInstance U W E) (e : E) : Finset ℝ := by
  classical
  exact insert (I.prefU e - I.unmatchedU (I.graph.left e))
    ((Finset.univ.filter fun f : E ↦ I.graph.left f = I.graph.left e).image
      fun f ↦ I.prefU e - I.prefU f)

/-- Possible $W$-side improvements for edge `e`. -/
private noncomputable def diffSetW [Fintype E] (I : GammaSumInstance U W E) (e : E) : Finset ℝ := by
  classical
  exact insert (I.prefW e - I.unmatchedW (I.graph.right e))
    ((Finset.univ.filter fun g : E ↦ I.graph.right g = I.graph.right e).image
      fun g ↦ I.prefW e - I.prefW g)

/-- Finite set of split points strictly inside `(0, I.gamma e)` capturing all possible
$\gamma$-sum blocking configurations of edge `e`. -/
private noncomputable def splitPoints [Fintype E] (I : GammaSumInstance U W E) (e : E) :
    Finset ℝ := by
  classical
  exact insert (I.gamma e / 2)
    ((I.diffSetU e).filter (fun c ↦ 0 < c ∧ c < I.gamma e) ∪
      ((I.diffSetW e).filter (fun d ↦ 0 < d ∧ d < I.gamma e)).image (fun d ↦ I.gamma e - d))

private theorem splitPoints_nonempty [Fintype E] (I : GammaSumInstance U W E) (e : E) :
    (I.splitPoints e).Nonempty := by
  classical
  exact ⟨I.gamma e / 2, Finset.mem_insert_self _ _⟩

private theorem mem_splitPoints_bounds [Fintype E] (I : GammaSumInstance U W E) (e : E)
    {x : ℝ} (hx : x ∈ I.splitPoints e) : 0 < x ∧ x < I.gamma e := by
  classical
  have hg := I.gamma_pos e
  simp only [splitPoints, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
    Finset.mem_image] at hx
  rcases hx with rfl | ⟨_, h1, h2⟩ | ⟨d, ⟨_, h1, h2⟩, rfl⟩
  · constructor <;> linarith
  · exact ⟨h1, h2⟩
  · constructor <;> linarith

/-- Uniform number of thresholds $k$ in the reduction of $\gamma$-sum stability to $k$-threshold
stability. -/
noncomputable def gammaSumK [Fintype E] (I : GammaSumInstance U W E) : ℕ :=
  max 1 (Finset.univ.sup fun e : E ↦ (I.splitPoints e).card)

/-- `1 ≤ I.gammaSumK`. -/
theorem one_le_gammaSumK [Fintype E] (I : GammaSumInstance U W E) : 1 ≤ I.gammaSumK :=
  le_max_left _ _

private theorem card_splitPoints_le_gammaSumK [Fintype E] (I : GammaSumInstance U W E) (e : E) :
    (I.splitPoints e).card ≤ I.gammaSumK :=
  (Finset.le_sup (f := fun e' : E ↦ (I.splitPoints e').card) (Finset.mem_univ e)).trans
    (le_max_right _ _)

/-- Multigraph bound: `I.gammaSumK ≤ 2 * Fintype.card E + 3` (Remark 1, `main.tex:392`). -/
theorem gammaSumK_le [Fintype E] (I : GammaSumInstance U W E) :
    I.gammaSumK ≤ 2 * Fintype.card E + 3 := by
  classical
  refine max_le (by omega) (Finset.sup_le fun e _ ↦ ?_)
  have h1 : (I.diffSetU e).card ≤ Fintype.card E + 1 := by
    calc
      (I.diffSetU e).card ≤
          ((Finset.univ.filter fun f : E ↦ I.graph.left f = I.graph.left e).image
            fun f ↦ I.prefU e - I.prefU f).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Finset.univ.filter fun f : E ↦ I.graph.left f = I.graph.left e).card + 1 :=
        Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ (Finset.univ : Finset E).card + 1 :=
        Nat.add_le_add_right (Finset.card_filter_le _ _) 1
      _ = Fintype.card E + 1 := by rw [Finset.card_univ]
  have h2 : (I.diffSetW e).card ≤ Fintype.card E + 1 := by
    calc
      (I.diffSetW e).card ≤
          ((Finset.univ.filter fun g : E ↦ I.graph.right g = I.graph.right e).image
            fun g ↦ I.prefW e - I.prefW g).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Finset.univ.filter fun g : E ↦ I.graph.right g = I.graph.right e).card + 1 :=
        Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ (Finset.univ : Finset E).card + 1 :=
        Nat.add_le_add_right (Finset.card_filter_le _ _) 1
      _ = Fintype.card E + 1 := by rw [Finset.card_univ]
  have h3 : (I.splitPoints e).card ≤ (I.diffSetU e).card + (I.diffSetW e).card + 1 := by
    calc
      (I.splitPoints e).card ≤
          ((I.diffSetU e).filter (fun c ↦ 0 < c ∧ c < I.gamma e) ∪
            ((I.diffSetW e).filter (fun d ↦ 0 < d ∧ d < I.gamma e)).image
              (fun d ↦ I.gamma e - d)).card + 1 := Finset.card_insert_le _ _
      _ ≤ ((I.diffSetU e).filter (fun c ↦ 0 < c ∧ c < I.gamma e)).card +
          (((I.diffSetW e).filter (fun d ↦ 0 < d ∧ d < I.gamma e)).image
            (fun d ↦ I.gamma e - d)).card + 1 :=
        Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ ≤ (I.diffSetU e).card + (I.diffSetW e).card + 1 := by
        have ha : ((I.diffSetU e).filter (fun c ↦ 0 < c ∧ c < I.gamma e)).card ≤
            (I.diffSetU e).card := Finset.card_filter_le _ _
        have hb : (((I.diffSetW e).filter (fun d ↦ 0 < d ∧ d < I.gamma e)).image
            (fun d ↦ I.gamma e - d)).card ≤ (I.diffSetW e).card :=
          Finset.card_image_le.trans (Finset.card_filter_le _ _)
        omega
  omega

/-- Simple-graph bound: when `I.graph` has no parallel edges,
`I.gammaSumK ≤ Fintype.card U + Fintype.card W + 3` (stronger than the $\mathcal{O}(|U \cup W|^2)$
bound stated in `main.tex:392`). -/
theorem gammaSumK_le_simple [Fintype U] [Fintype W] [Fintype E]
    (I : GammaSumInstance U W E)
    (hsimple : ∀ e₁ e₂ : E, I.graph.left e₁ = I.graph.left e₂ →
      I.graph.right e₁ = I.graph.right e₂ → e₁ = e₂) :
    I.gammaSumK ≤ Fintype.card U + Fintype.card W + 3 := by
  classical
  refine max_le (by omega) (Finset.sup_le fun e _ ↦ ?_)
  have hU : (Finset.univ.filter fun f : E ↦ I.graph.left f = I.graph.left e).card ≤
      Fintype.card W := by
    let Fu := Finset.univ.filter fun f : E ↦ I.graph.left f = I.graph.left e
    have hinj : Set.InjOn I.graph.right (Fu : Set E) := fun f₁ hf₁ f₂ hf₂ hr ↦
      hsimple f₁ f₂ ((Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm) hr
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_univ _
  have hW : (Finset.univ.filter fun g : E ↦ I.graph.right g = I.graph.right e).card ≤
      Fintype.card U := by
    let Fw := Finset.univ.filter fun g : E ↦ I.graph.right g = I.graph.right e
    have hinj : Set.InjOn I.graph.left (Fw : Set E) := fun g₁ hg₁ g₂ hg₂ hl ↦
      hsimple g₁ g₂ hl ((Finset.mem_filter.mp hg₁).2.trans (Finset.mem_filter.mp hg₂).2.symm)
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_univ _
  have h1 : (I.diffSetU e).card ≤ Fintype.card W + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_image_le.trans hU) 1)
  have h2 : (I.diffSetW e).card ≤ Fintype.card U + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_image_le.trans hW) 1)
  have h3 : (I.splitPoints e).card ≤ (I.diffSetU e).card + (I.diffSetW e).card + 1 := by
    calc
      (I.splitPoints e).card ≤
          ((I.diffSetU e).filter (fun c ↦ 0 < c ∧ c < I.gamma e) ∪
            ((I.diffSetW e).filter (fun d ↦ 0 < d ∧ d < I.gamma e)).image
              (fun d ↦ I.gamma e - d)).card + 1 := Finset.card_insert_le _ _
      _ ≤ ((I.diffSetU e).filter (fun c ↦ 0 < c ∧ c < I.gamma e)).card +
          (((I.diffSetW e).filter (fun d ↦ 0 < d ∧ d < I.gamma e)).image
            (fun d ↦ I.gamma e - d)).card + 1 :=
        Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ ≤ (I.diffSetU e).card + (I.diffSetW e).card + 1 := by
        have ha : ((I.diffSetU e).filter (fun c ↦ 0 < c ∧ c < I.gamma e)).card ≤
            (I.diffSetU e).card := Finset.card_filter_le _ _
        have hb : (((I.diffSetW e).filter (fun d ↦ 0 < d ∧ d < I.gamma e)).image
            (fun d ↦ I.gamma e - d)).card ≤ (I.diffSetW e).card :=
          Finset.card_image_le.trans (Finset.card_filter_le _ _)
        omega
  omega

/-- Padded strictly increasing threshold sequence on `(0, I.gamma e)` containing
`I.splitPoints e`. -/
private noncomputable def paddedThreshU [Fintype E] (I : GammaSumInstance U W E) (e : E)
    (i : Fin I.gammaSumK) : ℝ :=
  let S := I.splitPoints e
  let m := S.card
  let emb := S.orderEmbOfFin rfl
  if h : i.1 < m then emb ⟨i.1, h⟩
  else
    let top := emb ⟨m - 1, Nat.sub_lt (Finset.card_pos.mpr (I.splitPoints_nonempty e)) Nat.one_pos⟩
    top + ((i.1 - m + 1 : ℕ) : ℝ) / ((I.gammaSumK - m + 1 : ℕ) : ℝ) * (I.gamma e - top)

private theorem paddedThreshU_bounds [Fintype E] (I : GammaSumInstance U W E) (e : E)
    (i : Fin I.gammaSumK) : 0 < I.paddedThreshU e i ∧ I.paddedThreshU e i < I.gamma e := by
  dsimp only [paddedThreshU]
  set S := I.splitPoints e
  set m := S.card
  have hm_pos : 0 < m := Finset.card_pos.mpr (I.splitPoints_nonempty e)
  have hm_le : m ≤ I.gammaSumK := I.card_splitPoints_le_gammaSumK e
  split_ifs with h
  · exact I.mem_splitPoints_bounds e (S.orderEmbOfFin_mem rfl ⟨i.1, h⟩)
  · set top := S.orderEmbOfFin rfl ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩
    have htop := I.mem_splitPoints_bounds e
      (S.orderEmbOfFin_mem rfl ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩)
    have hnum_pos : (0 : ℝ) < ((i.1 - m + 1 : ℕ) : ℝ) := by positivity
    have hden_pos : (0 : ℝ) < ((I.gammaSumK - m + 1 : ℕ) : ℝ) := by positivity
    have hi_lt : i.1 < I.gammaSumK := i.2
    have h_ge : m ≤ i.1 := Nat.le_of_not_lt h
    have hnum_lt : ((i.1 - m + 1 : ℕ) : ℝ) < ((I.gammaSumK - m + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show i.1 - m + 1 < I.gammaSumK - m + 1 by omega)
    have hfrac_pos : 0 < ((i.1 - m + 1 : ℕ) : ℝ) / ((I.gammaSumK - m + 1 : ℕ) : ℝ) :=
      div_pos hnum_pos hden_pos
    have hfrac_lt : ((i.1 - m + 1 : ℕ) : ℝ) / ((I.gammaSumK - m + 1 : ℕ) : ℝ) < 1 :=
      (div_lt_one hden_pos).mpr hnum_lt
    have hdiff_pos : 0 < I.gamma e - top := sub_pos.mpr htop.2
    constructor <;> nlinarith

private theorem paddedThreshU_strictMono [Fintype E] (I : GammaSumInstance U W E) (e : E) :
    StrictMono (I.paddedThreshU e) := by
  intro i₁ i₂ hlt
  have hlt_nat : i₁.1 < i₂.1 := hlt
  dsimp only [paddedThreshU]
  set S := I.splitPoints e
  set m := S.card
  have hm_pos : 0 < m := Finset.card_pos.mpr (I.splitPoints_nonempty e)
  have hm_le : m ≤ I.gammaSumK := I.card_splitPoints_le_gammaSumK e
  set top := S.orderEmbOfFin rfl ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩
  have htop := I.mem_splitPoints_bounds e
    (S.orderEmbOfFin_mem rfl ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩)
  have hdiff_pos : 0 < I.gamma e - top := sub_pos.mpr htop.2
  have hden_pos : (0 : ℝ) < ((I.gammaSumK - m + 1 : ℕ) : ℝ) := by positivity
  split_ifs with h₁ h₂ h₂
  · exact (S.orderEmbOfFin rfl).strictMono (show (⟨i₁.1, h₁⟩ : Fin m) < ⟨i₂.1, h₂⟩ from hlt_nat)
  · have h₁' : i₁.1 < m := h₁
    have hle_top : S.orderEmbOfFin rfl ⟨i₁.1, h₁⟩ ≤ top :=
      (S.orderEmbOfFin rfl).monotone (show (⟨i₁.1, h₁⟩ : Fin m) ≤ ⟨m - 1, _⟩ by
        change i₁.1 ≤ m - 1; omega)
    have hnum_pos : (0 : ℝ) < ((i₂.1 - m + 1 : ℕ) : ℝ) := by positivity
    have hprod_pos :
        0 < ((i₂.1 - m + 1 : ℕ) : ℝ) / ((I.gammaSumK - m + 1 : ℕ) : ℝ) * (I.gamma e - top) :=
      mul_pos (div_pos hnum_pos hden_pos) hdiff_pos
    linarith
  · exact absurd (lt_trans hlt_nat h₂) h₁
  · have h₁_ge : m ≤ i₁.1 := Nat.le_of_not_lt h₁
    have hnum_lt : ((i₁.1 - m + 1 : ℕ) : ℝ) < ((i₂.1 - m + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show i₁.1 - m + 1 < i₂.1 - m + 1 by omega)
    have hdiv_lt :
        ((i₁.1 - m + 1 : ℕ) : ℝ) / ((I.gammaSumK - m + 1 : ℕ) : ℝ) <
        ((i₂.1 - m + 1 : ℕ) : ℝ) / ((I.gammaSumK - m + 1 : ℕ) : ℝ) :=
      div_lt_div_of_pos_right hnum_lt hden_pos
    have hmul_lt := mul_lt_mul_of_pos_right hdiv_lt hdiff_pos
    linarith

private theorem exists_paddedThreshU_eq [Fintype E] (I : GammaSumInstance U W E) (e : E)
    {x : ℝ} (hx : x ∈ I.splitPoints e) : ∃ i : Fin I.gammaSumK, I.paddedThreshU e i = x := by
  set S := I.splitPoints e
  have hmem : x ∈ Set.range (S.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hx
  rcases hmem with ⟨j, rfl⟩
  have hj_lt : j.1 < I.gammaSumK := lt_of_lt_of_le j.2 (I.card_splitPoints_le_gammaSumK e)
  refine ⟨⟨j.1, hj_lt⟩, ?_⟩
  dsimp only [paddedThreshU]
  split_ifs with h
  · rfl
  · exact absurd j.2 h

/-- Constructive reduction of a `GammaSumInstance` to a `MultiThresholdInstance` with
`k = I.gammaSumK` (`arXiv:2304.02558`, Remark 1, `main.tex:392`), satisfying
`threshU e i + threshW e i.rev = I.gamma e`. -/
noncomputable def gammaSumToMultiThreshold [Fintype E] (I : GammaSumInstance U W E) :
    MultiThresholdInstance U W E I.gammaSumK where
  graph := I.graph
  prefU := I.prefU
  prefW := I.prefW
  prefU_nonneg := I.prefU_nonneg
  prefW_nonneg := I.prefW_nonneg
  unmatchedU := I.unmatchedU
  unmatchedW := I.unmatchedW
  unmatchedU_nonpos := I.unmatchedU_nonpos
  unmatchedW_nonpos := I.unmatchedW_nonpos
  critU := I.critU
  critW := I.critW
  critEdge := I.critEdge
  threshU := I.paddedThreshU
  threshW e j := I.gamma e - I.paddedThreshU e j.rev
  threshU_pos e i := (I.paddedThreshU_bounds e i).1
  threshW_pos e j := sub_pos.mpr (I.paddedThreshU_bounds e j.rev).2
  threshU_strictMono := I.paddedThreshU_strictMono
  threshW_strictMono e j₁ j₂ hlt := by
    have hrev : j₂.rev < j₁.rev := Fin.rev_lt_rev.mpr hlt
    have := I.paddedThreshU_strictMono e hrev
    linarith

/-- Complementary threshold identity `threshU e i + threshW e i.rev = I.gamma e`
(`main.tex:392`). -/
theorem gammaSumToMultiThreshold_add [Fintype E] (I : GammaSumInstance U W E) (e : E)
    (i : Fin I.gammaSumK) :
    I.gammaSumToMultiThreshold.threshU e i + I.gammaSumToMultiThreshold.threshW e i.rev =
      I.gamma e := by
  simp [gammaSumToMultiThreshold, Fin.rev_rev]

/-- Exact equivalence of $\gamma$-sum blocking and $k$-threshold blocking for every matching `M`
and edge `e` (`arXiv:2304.02558`, Remark 1, `main.tex:392`). -/
theorem gammaSumBlocks_iff_multiThresholdBlocks [Fintype E] (I : GammaSumInstance U W E)
    {M : Finset E} (hM : I.graph.IsMatching M) (e : E) :
    I.GammaSumBlocks M e ↔ I.gammaSumToMultiThreshold.MultiThresholdBlocks M e := by
  classical
  have hcrit : ∀ K, I.IsCriticalMatching K ↔ I.gammaSumToMultiThreshold.IsCriticalMatching K :=
    fun _ ↦ Iff.rfl
  rw [gammaSumBlocks_iff, MultiThresholdInstance.multiThresholdBlocks_iff, hcrit]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  set du : ℝ := I.prefU e - I.matchValU M (I.graph.left e)
  set dw : ℝ := I.prefW e - I.matchValW M (I.graph.right e)
  have hdu_mem : du ∈ I.diffSetU e := by
    dsimp only [du, matchValU, diffSetU]
    cases h : I.graph.matchEdgeU M (I.graph.left e) with
    | none => exact Finset.mem_insert_self _ _
    | some f =>
      have ⟨_, hfl⟩ := (I.graph.matchEdgeU_eq_some_iff hM).mp h
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfl⟩, rfl⟩)
  have hdw_mem : dw ∈ I.diffSetW e := by
    dsimp only [dw, matchValW, diffSetW]
    cases h : I.graph.matchEdgeW M (I.graph.right e) with
    | none => exact Finset.mem_insert_self _ _
    | some g =>
      have ⟨_, hgr⟩ := (I.graph.matchEdgeW_eq_some_iff hM).mp h
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgr⟩, rfl⟩)
  constructor
  · rintro ⟨hU_lt, hW_lt, hsum⟩
    have hdu_pos : 0 < du := sub_pos.mpr hU_lt
    have hdw_pos : 0 < dw := sub_pos.mpr hW_lt
    by_cases hdu_lt : du < I.gamma e
    · have hx : du ∈ I.splitPoints e := by
        simp only [splitPoints, Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
        exact Or.inr (Or.inl ⟨hdu_mem, hdu_pos, hdu_lt⟩)
      obtain ⟨i, hi⟩ := I.exists_paddedThreshU_eq e hx
      refine ⟨i, ?_, ?_⟩
      · simpa [gammaSumToMultiThreshold, MultiThresholdInstance.matchValU, matchValU, du] using
          le_of_eq hi
      · have hadd := I.gammaSumToMultiThreshold_add e i
        have hti : I.gammaSumToMultiThreshold.threshU e i = du := hi
        change I.gammaSumToMultiThreshold.threshW e i.rev ≤ dw
        linarith
    · push Not at hdu_lt
      by_cases hdw_lt : dw < I.gamma e
      · have hx : I.gamma e - dw ∈ I.splitPoints e := by
          simp only [splitPoints, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
            Finset.mem_image]
          exact Or.inr (Or.inr ⟨dw, ⟨hdw_mem, hdw_pos, hdw_lt⟩, rfl⟩)
        obtain ⟨i, hi⟩ := I.exists_paddedThreshU_eq e hx
        have hadd := I.gammaSumToMultiThreshold_add e i
        have hti : I.gammaSumToMultiThreshold.threshU e i = I.gamma e - dw := hi
        refine ⟨i, ?_, ?_⟩
        · change I.gammaSumToMultiThreshold.threshU e i ≤ du; linarith
        · change I.gammaSumToMultiThreshold.threshW e i.rev ≤ dw; linarith
      · push Not at hdw_lt
        have hx : I.gamma e / 2 ∈ I.splitPoints e := Finset.mem_insert_self _ _
        obtain ⟨i, hi⟩ := I.exists_paddedThreshU_eq e hx
        have hadd := I.gammaSumToMultiThreshold_add e i
        have hti : I.gammaSumToMultiThreshold.threshU e i = I.gamma e / 2 := hi
        have hg := I.gamma_pos e
        refine ⟨i, ?_, ?_⟩
        · change I.gammaSumToMultiThreshold.threshU e i ≤ du; linarith
        · change I.gammaSumToMultiThreshold.threshW e i.rev ≤ dw; linarith
  · rintro ⟨i, h1, h2⟩
    have hposU := I.gammaSumToMultiThreshold.threshU_pos e i
    have hposW := I.gammaSumToMultiThreshold.threshW_pos e i.rev
    have hadd := I.gammaSumToMultiThreshold_add e i
    have h1' : I.gammaSumToMultiThreshold.threshU e i ≤ du := h1
    have h2' : I.gammaSumToMultiThreshold.threshW e i.rev ≤ dw := h2
    exact ⟨by dsimp only [du] at h1'; linarith, by dsimp only [dw] at h2'; linarith, by linarith⟩

/-- Exact equivalence of $\gamma$-sum stability and $k$-threshold stability
(`arXiv:2304.02558`, Remark 1, `main.tex:392`). -/
theorem isGammaSumStable_iff_isMultiThresholdStable [Fintype E] (I : GammaSumInstance U W E)
    (M : Finset E) :
    I.IsGammaSumStable M ↔ I.gammaSumToMultiThreshold.IsMultiThresholdStable M := by
  rw [isGammaSumStable_iff, MultiThresholdInstance.isMultiThresholdStable_iff]
  have hcrit : I.IsCriticalMatching M ↔ I.gammaSumToMultiThreshold.IsCriticalMatching M := Iff.rfl
  rw [hcrit]
  refine and_congr_right fun hMcrit ↦ forall_congr' fun e ↦ not_congr ?_
  exact I.gammaSumBlocks_iff_multiThresholdBlocks hMcrit.1 e

end GammaSumInstance

end Papers.arxiv_2304_02558

end
