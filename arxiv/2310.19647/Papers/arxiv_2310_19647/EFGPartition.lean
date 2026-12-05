module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binghui Peng, Aviad Rubinstein, "Fast swap
   regret minimization and applications to approximate correlated equilibria", arXiv:2310.19647,
   https://arxiv.org/abs/2310.19647. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.Extensive.Basic
public import Papers.arxiv_2310_19647.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extensive-Form Games: Perfect-Recall Tree & Partition Functions (`arXiv:2310.19647`, §4.4)

This module formalizes the extensive-form game definitions, perfect-recall information-set tree
decomposition, and partition-function recursion from Peng and Rubinstein (`arXiv:2310.19647`,
Section 4.4 and Appendix B.2) on top of `Cslib.GameTheory.Extensive.ExtensiveTree`:

- **Definition (`ε`-approximate NFCE of EFG)**: `IsApproxNFCE` (bridged to
  `ExtensiveTree.toCostGame.IsApproxCorrelatedEquilibrium`).
- **Lemma `lem:efg1`** (`aggInfoUtil_congr`): subtree + root-path locality of aggregated
  information-set utilities `ū_i(s_i; h)`.
- **Lemma `lem:efg2`** (`aggInfoUtil_eq_sum_children`): additive decomposition of `ū_i(s_i; h)`
  over direct terminals and child information sets `C_h`.
- **Repaired Lemma `lem:partition-recursive`** (`partV_eq_sum_partU`, `partU_eq_prod_repaired`):
  exact recursive formulas for partition functions `V_i(h)` and `U_i(h.a)`, together with the
  Case-1 counterexample (`partition_recursive_literal_counterexample`) showing that the literal
  product index `T_h \ (C_{h.a} ∪ {h})` in `main.tex:1422` double-counts strict descendants of
  `h' ∈ C_{h.a}` (on a 3-level binary game tree: true `U_i = 4` vs. literal formula `8`).
-/

namespace Papers.arxiv_2310_19647

public section

open Finset Function Real
open Cslib.GameTheory Cslib.GameTheory.Extensive

section EFGBasics

variable {ι : Type*} {H : ι → Type*} {Act : ∀ i, H i → Type}

/-- An extensive-form game has `[0, 1]`-bounded terminal rewards (`main.tex:829`). -/
@[expose] def IsUnitBoundedEFG (T : ExtensiveTree ι H Act) : Prop :=
  ∀ (z : Terminal T) (i : ι), z.payoff i ∈ Set.Icc (0 : ℝ) 1

theorem evalPure_mem_Icc_of_isUnitBoundedEFG :
    ∀ {T : ExtensiveTree ι H Act}, IsUnitBoundedEFG T →
      ∀ (s : ∀ i, PureStrategy H Act i) (i : ι), T.evalPure s i ∈ Set.Icc (0 : ℝ) 1
  | .leaf w, hbd, s, i => by
      simpa only [ExtensiveTree.evalPure_leaf, Terminal.payoff_leaf] using hbd .leaf i
  | @ExtensiveTree.chance _ _ _ C _ prob hprob next, hbd, s, i => by
      rw [ExtensiveTree.evalPure_chance]
      have hsub : ∀ c : C, (next c).evalPure s i ∈ Set.Icc (0 : ℝ) 1 := fun c ↦
        evalPure_mem_Icc_of_isUnitBoundedEFG
          (fun z j ↦ by simpa [Terminal.payoff_chance] using hbd (.chance c z) j) s i
      constructor
      · exact sum_nonneg fun c _ ↦ mul_nonneg (hprob.nonneg c) (hsub c).1
      · calc ∑ c : C, prob c * (next c).evalPure s i
            ≤ ∑ c : C, prob c * 1 := sum_le_sum fun c _ ↦
              mul_le_mul_of_nonneg_left (hsub c).2 (hprob.nonneg c)
          _ = 1 := by simp [hprob.sum_eq_one]
  | .decision j h next, hbd, s, i => by
      rw [ExtensiveTree.evalPure_decision]
      exact evalPure_mem_Icc_of_isUnitBoundedEFG
        (fun z k ↦ by simpa [Terminal.payoff_decision] using hbd (.decision (s j h) z) k) s i

/-- Normal-form representation of an extensive-form game `T` on pure strategies
`PureStrategy H Act i`. -/
def efgToNormalFormGame (T : ExtensiveTree ι H Act) :
    NormalFormGame ι (fun i ↦ PureStrategy H Act i) where
  utility i s := T.evalPure s i

theorem efgToNormalFormGame_utility (T : ExtensiveTree ι H Act) (i : ι)
    (s : ∀ j, PureStrategy H Act j) : (efgToNormalFormGame T).utility i s = T.evalPure s i := by
  rfl

theorem efgToNormalFormGame_isUnitBounded {T : ExtensiveTree ι H Act} (hbd : IsUnitBoundedEFG T) :
    (efgToNormalFormGame T).IsUnitBounded :=
  NormalFormGame.isUnitBounded_iff.mpr fun i s ↦ evalPure_mem_Icc_of_isUnitBoundedEFG hbd s i

/-- **Definition (`ε`-approximate NFCE of EFG)** (`main.tex:845–850`): a distribution `σ` over
pure strategy profiles `∀ i, PureStrategy H Act i` is an `ε`-approximate normal-form correlated
equilibrium of `T` iff it is an `ε`-approximate correlated equilibrium of `T.toCostGame`. -/
abbrev IsApproxNFCE [DecidableEq ι] (T : ExtensiveTree ι H Act) (ε : ℝ)
    (σ : Convexity.StdSimplex ℝ (∀ i, PureStrategy H Act i)) : Prop :=
  T.toCostGame.IsApproxCorrelatedEquilibrium (fun _ ↦ ε) σ

theorem isApproxNFCE_iff [DecidableEq ι] (T : ExtensiveTree ι H Act) (ε : ℝ)
    (σ : Convexity.StdSimplex ℝ (∀ i, PureStrategy H Act i)) :
    IsApproxNFCE T ε σ ↔
      ∀ (i : ι) (φ : PureStrategy H Act i → PureStrategy H Act i),
        σ.weights.sum (fun s w ↦ w * T.evalPure (update s i (φ (s i))) i) - ε ≤
          σ.weights.sum (fun s w ↦ w * T.evalPure s i) := by
  simp only [IsApproxNFCE, CostGame.IsApproxCorrelatedEquilibrium, ExtensiveTree.toCostGame_cost,
    mul_neg, Finsupp.sum_neg]
  refine forall₂_congr fun i φ ↦ ?_
  constructor <;> intro h <;> linarith

theorem isApproxNFCE_iff_normalForm [DecidableEq ι] (T : ExtensiveTree ι H Act) (ε : ℝ)
    (σ : Convexity.StdSimplex ℝ (∀ i, PureStrategy H Act i)) :
    IsApproxNFCE T ε σ ↔ (efgToNormalFormGame T).IsApproxCE ε σ := by
  rw [isApproxNFCE_iff, NormalFormGame.isApproxCE_iff]
  rfl

end EFGBasics

/-! ### Perfect-Recall Information-Set Forest Structure -/

section PerfectRecallSeq

variable {ι : Type*} {H : ι → Type*} {Act : ∀ i, H i → Type}

/-- Along any terminal path `z`, every choice `c` of player `i` in `z.seq i` corresponds to a
decision node `v : Node T` of player `i` at `c.1` whose preceding sequence `v.playerSeq i` is the
prefix of `z.seq i` strictly before `c`. -/
theorem terminal_seq_exists_node_split [DecidableEq ι] {i : ι} :
    ∀ {T : ExtensiveTree ι H Act} (z : Terminal T) {c : Choice H Act i},
      c ∈ z.seq i →
        ∃ (v : Node T) (tail : Seq H Act i),
          v.IsDecisionOf i c.1 ∧ z.seq i = v.playerSeq i ++ c :: tail
  | .leaf _, .leaf, _, hc => by simp at hc
  | @ExtensiveTree.chance _ _ _ _ _ _ _ _, .chance ch sub, _, hc => by
      rw [Terminal.seq_chance] at hc
      obtain ⟨v, tail, hv, hseq⟩ := terminal_seq_exists_node_split sub hc
      exact ⟨.chance ch v, tail, hv, by simpa [Terminal.seq_chance, Node.playerSeq_chance]⟩
  | .decision j h' _, .decision a' sub, c, hc => by
      by_cases hij : j = i
      · subst hij
        rw [Terminal.seq_decision_self] at hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact ⟨.here, sub.seq j, rfl, by simp⟩
        · obtain ⟨v, tail, hv, hseq⟩ := terminal_seq_exists_node_split sub hc'
          exact ⟨.decision a' v, tail, hv, by simp [hseq]⟩
      · rw [Terminal.seq_decision_ne hij] at hc
        obtain ⟨v, tail, hv, hseq⟩ := terminal_seq_exists_node_split sub hc
        exact ⟨.decision a' v, tail, hv, by simp [hij, hseq]⟩

/-- Along any node path `v : Node T`, every choice `c ∈ v.playerSeq i` corresponds to an ancestor
decision node `u : Node T` of player `i` at `c.1` whose `playerSeq i` is the prefix strictly before
`c`. -/
theorem node_playerSeq_exists_node_split [DecidableEq ι] {i : ι} :
    ∀ {T : ExtensiveTree ι H Act} (v : Node T) {c : Choice H Act i},
      c ∈ v.playerSeq i →
        ∃ (u : Node T) (tail : Seq H Act i),
          u.IsDecisionOf i c.1 ∧ v.playerSeq i = u.playerSeq i ++ c :: tail
  | _, .here, _, hc => by simp at hc
  | @ExtensiveTree.chance _ _ _ _ _ _ _ _, .chance ch sub, _, hc => by
      rw [Node.playerSeq_chance] at hc
      obtain ⟨u, tail, hu, hseq⟩ := node_playerSeq_exists_node_split sub hc
      exact ⟨.chance ch u, tail, hu, by simpa [Node.playerSeq_chance]⟩
  | .decision j h' _, .decision a' sub, c, hc => by
      by_cases hij : j = i
      · subst hij
        rw [Node.playerSeq_decision_self] at hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact ⟨.here, sub.playerSeq j, rfl, by simp⟩
        · obtain ⟨u, tail, hu, hseq⟩ := node_playerSeq_exists_node_split sub hc'
          exact ⟨.decision a' u, tail, hu, by simp [hseq]⟩
      · rw [Node.playerSeq_decision_ne hij] at hc
        obtain ⟨u, tail, hu, hseq⟩ := node_playerSeq_exists_node_split sub hc
        exact ⟨.decision a' u, tail, hu, by simp [hij, hseq]⟩

/-- Any node `v` with `v.IsDecisionOf i h` and action `a : Act i h` extends to a terminal node
`z : Terminal T` whose player-`i` sequence begins with `v.playerSeq i ++ [⟨h, a⟩]`. -/
theorem exists_terminal_extending_decision [DecidableEq ι] [∀ j h, Nonempty (Act j h)] {i : ι}
    {h : H i} (a : Act i h) :
    ∀ {T : ExtensiveTree ι H Act} (v : Node T),
      v.IsDecisionOf i h →
        ∃ (z : Terminal T) (tail : Seq H Act i),
          z.seq i = v.playerSeq i ++ ⟨h, a⟩ :: tail
  | .leaf _, .here, hv => False.elim hv
  | @ExtensiveTree.chance _ _ _ _ _ _ _ _, .here, hv => False.elim hv
  | .decision j h' next, .here, hv => by
      simp only [Node.isDecisionOf_decision_here, Sigma.mk.inj_iff] at hv
      rcases hv with ⟨rfl, hheq⟩
      cases eq_of_heq hheq
      obtain ⟨sub⟩ := Terminal.instNonempty (next a)
      exact ⟨.decision a sub, sub.seq j, by simp⟩
  | @ExtensiveTree.chance _ _ _ _ _ _ _ _, .chance ch sub, hv => by
      obtain ⟨z, tail, hz⟩ := exists_terminal_extending_decision a sub hv
      exact ⟨.chance ch z, tail, by simpa [Terminal.seq_chance, Node.playerSeq_chance] using hz⟩
  | .decision j h' _, .decision a' sub, hv => by
      obtain ⟨z, tail, hz⟩ := exists_terminal_extending_decision a sub hv
      by_cases hij : j = i
      · subst hij
        exact ⟨.decision a' z, tail, by simp [hz]⟩
      · exact ⟨.decision a' z, tail, by simp [hij, hz]⟩

/-- Canonical player-`i` action sequence `σ_i(h)` preceding information set `h` in `T` (unique by
`T.PerfectRecall i` whenever `T.OccursInfoSet i h`, and `[]` otherwise). -/
noncomputable def infoSeq [DecidableEq ι] (T : ExtensiveTree ι H Act) (i : ι) (h : H i) :
    Seq H Act i := by
  classical
  exact if ho : T.OccursInfoSet i h then (Classical.choose ho).playerSeq i else []

theorem infoSeq_of_not_occurs [DecidableEq ι] {T : ExtensiveTree ι H Act} {i : ι} {h : H i}
    (hnot : ¬ T.OccursInfoSet i h) : infoSeq T i h = [] := by
  classical simp [infoSeq, hnot]

theorem node_playerSeq_eq_infoSeq [DecidableEq ι] {T : ExtensiveTree ι H Act} {i : ι}
    (hpr : T.PerfectRecall i) {h : H i} {v : Node T} (hv : v.IsDecisionOf i h) :
    v.playerSeq i = infoSeq T i h := by
  classical
  have ho : T.OccursInfoSet i h := ⟨v, hv⟩
  simp only [infoSeq, dite_eq_left ho]
  exact hpr hv (Classical.choose_spec ho)

theorem mem_terminal_seq_iff_prefix [DecidableEq ι] {T : ExtensiveTree ι H Act} {i : ι}
    (hpr : T.PerfectRecall i) (z : Terminal T) (h : H i) (a : Act i h) :
    (⟨h, a⟩ : Choice H Act i) ∈ z.seq i ↔
      T.OccursInfoSet i h ∧ (infoSeq T i h ++ [⟨h, a⟩]) <+: z.seq i := by
  constructor
  · intro hmem
    obtain ⟨v, tail, hv, hseq⟩ := terminal_seq_exists_node_split z hmem
    refine ⟨⟨v, hv⟩, tail, ?_⟩
    rw [← node_playerSeq_eq_infoSeq hpr hv, List.append_assoc, List.singleton_append, ← hseq]
  · rintro ⟨_, tail, hseq⟩
    rw [← hseq]
    simp

theorem mem_infoSeq_iff_prefix [DecidableEq ι] {T : ExtensiveTree ι H Act} {i : ι}
    (hpr : T.PerfectRecall i) {h' : H i} (ho' : T.OccursInfoSet i h') (h : H i) (a : Act i h) :
    (⟨h, a⟩ : Choice H Act i) ∈ infoSeq T i h' ↔
      T.OccursInfoSet i h ∧ (infoSeq T i h ++ [⟨h, a⟩]) <+: infoSeq T i h' := by
  obtain ⟨v', hv'⟩ := ho'
  rw [← node_playerSeq_eq_infoSeq hpr hv']
  constructor
  · intro hmem
    obtain ⟨u, tail, hu, hseq⟩ := node_playerSeq_exists_node_split v' hmem
    refine ⟨⟨u, hu⟩, tail, ?_⟩
    rw [← node_playerSeq_eq_infoSeq hpr hu, List.append_assoc, List.singleton_append, ← hseq]
  · rintro ⟨_, tail, hseq⟩
    rw [← hseq]
    simp

theorem infoSeq_nodup_and_not_mem [DecidableEq ι] [∀ j h, Nonempty (Act j h)]
    {T : ExtensiveTree ι H Act} {i : ι} (hpr : T.PerfectRecall i) {h : H i}
    (ho : T.OccursInfoSet i h) :
    ((infoSeq T i h).map Sigma.fst).Nodup ∧ h ∉ (infoSeq T i h).map Sigma.fst := by
  obtain ⟨v, hv⟩ := ho
  obtain ⟨a⟩ := (inferInstance : Nonempty (Act i h))
  obtain ⟨z, tail, hz⟩ := exists_terminal_extending_decision a v hv
  have hnd := hpr.noRepeatedInfoSet z
  rw [hz, node_playerSeq_eq_infoSeq hpr hv, List.map_append, List.map_cons,
    List.nodup_append] at hnd
  refine ⟨hnd.1, fun hmem ↦ ?_⟩
  exact hnd.2.2 h hmem h List.mem_cons_self rfl

theorem infoSeq_prefix_unique_choice [DecidableEq ι] {T : ExtensiveTree ι H Act} {i : ι}
    {h₁ h₂ : H i} {a₁ : Act i h₁} {a₂ : Act i h₂}
    {σ : Seq H Act i}
    (h₁p : (infoSeq T i h₁ ++ [(⟨h₁, a₁⟩ : Choice H Act i)]) <+: σ)
    (h₂p : (infoSeq T i h₂ ++ [(⟨h₂, a₂⟩ : Choice H Act i)]) <+: σ)
    (hlen : (infoSeq T i h₁).length = (infoSeq T i h₂).length) :
    h₁ = h₂ ∧ HEq a₁ a₂ := by
  let p₁ : Seq H Act i := infoSeq T i h₁ ++ [⟨h₁, a₁⟩]
  let p₂ : Seq H Act i := infoSeq T i h₂ ++ [⟨h₂, a₂⟩]
  have heq : p₁ = p₂ := by
    obtain ⟨t₁, ht₁⟩ := h₁p
    obtain ⟨t₂, ht₂⟩ := h₂p
    have hlen' : p₁.length = p₂.length := by simp [p₁, p₂, hlen]
    have htake := congrArg (List.take p₁.length) (ht₁.trans ht₂.symm)
    rw [List.take_left, hlen', List.take_left] at htake
    exact htake
  have hlast := congrArg List.getLast? heq
  simp only [p₁, p₂, List.getLast?_concat, Option.some.injEq, Sigma.mk.inj_iff] at hlast
  exact hlast

private theorem list_eq_left_of_append_cons_nodup {α : Type*} {l₁ l₂ r₁ r₂ : List α} {x : α}
    (hnd : (l₁ ++ x :: r₁).Nodup) (heq : l₁ ++ x :: r₁ = l₂ ++ x :: r₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
      cases l₂ with
      | nil => rfl
      | cons b l₂' =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, htail⟩
          exact False.elim ((List.nodup_cons.mp hnd).1 (by rw [htail]; simp))
  | cons a l₁' ih =>
      cases l₂ with
      | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, _⟩
          exact False.elim ((List.nodup_cons.mp hnd).1 (by simp))
      | cons b l₂' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, htail⟩
          exact congrArg (a :: ·) (ih (List.nodup_cons.mp hnd).2 htail)

end PerfectRecallSeq

section InfoSetFinsets

variable {ι : Type*} {H : ι → Type*} {Act : ∀ i, H i → Type}

/-- The finset of information sets of player `i` that occur in `T`. -/
noncomputable def occurringInfoSets (T : ExtensiveTree ι H Act) (i : ι) [Fintype (H i)] :
    Finset (H i) := by
  classical exact univ.filter fun h ↦ T.OccursInfoSet i h

/-- The subtree `T_h ⊆ H_i` of information sets rooted at `h` (`main.tex:1335`). -/
noncomputable def infoSubtree [DecidableEq ι] (T : ExtensiveTree ι H Act) (i : ι)
    [Fintype (H i)] (h : H i) : Finset (H i) := by
  classical exact univ.filter fun h' ↦
    T.OccursInfoSet i h' ∧
      (h' = h ∨ ∃ a : Act i h, (infoSeq T i h ++ [⟨h, a⟩]) <+: infoSeq T i h')

/-- Child information sets `C_{h.a}` immediately following `(h, a)` (`main.tex:1336`). -/
noncomputable def infoChildrenAt [DecidableEq ι] (T : ExtensiveTree ι H Act) (i : ι)
    [Fintype (H i)] (h : H i) (a : Act i h) : Finset (H i) := by
  classical exact univ.filter fun h' ↦
    T.OccursInfoSet i h' ∧ infoSeq T i h' = infoSeq T i h ++ [⟨h, a⟩]

/-- All child information sets `C_h = ⋃_{a ∈ A_h} C_{h.a}` (`main.tex:1335–1338`). -/
noncomputable def infoChildren [DecidableEq ι] (T : ExtensiveTree ι H Act) (i : ι)
    [Fintype (H i)] [DecidableEq (H i)] (h : H i) [Fintype (Act i h)] : Finset (H i) :=
  univ.biUnion (infoChildrenAt T i h)

/-- Root information sets of player `i` (`σ_i(h) = []`). -/
noncomputable def rootInfoSets [DecidableEq ι] (T : ExtensiveTree ι H Act) (i : ι)
    [Fintype (H i)] : Finset (H i) := by
  classical exact univ.filter fun h ↦ T.OccursInfoSet i h ∧ infoSeq T i h = []

/-- Information sets in `T_h` not reached under action `a` at `h`:
`T_h \ ({h} ∪ ⋃_{h' ∈ C_{h.a}} T_{h'})` (the corrected index set for `lem:partition-recursive`). -/
noncomputable def infoSubtreeUnused [DecidableEq ι] (T : ExtensiveTree ι H Act) (i : ι)
    [Fintype (H i)] [DecidableEq (H i)] (h : H i) (a : Act i h) : Finset (H i) :=
  infoSubtree T i h \ insert h ((infoChildrenAt T i h a).biUnion (infoSubtree T i))

theorem mem_occurringInfoSets {T : ExtensiveTree ι H Act} {i : ι} [Fintype (H i)] {h : H i} :
    h ∈ occurringInfoSets T i ↔ T.OccursInfoSet i h := by
  classical simp [occurringInfoSets]

theorem mem_infoSubtree [DecidableEq ι] {T : ExtensiveTree ι H Act} {i : ι} [Fintype (H i)]
    {h h' : H i} :
    h' ∈ infoSubtree T i h ↔
      T.OccursInfoSet i h' ∧
        (h' = h ∨ ∃ a : Act i h, (infoSeq T i h ++ [⟨h, a⟩]) <+: infoSeq T i h') := by
  classical simp [infoSubtree]

theorem self_mem_infoSubtree [DecidableEq ι] {T : ExtensiveTree ι H Act} {i : ι} [Fintype (H i)]
    {h : H i} (ho : T.OccursInfoSet i h) : h ∈ infoSubtree T i h :=
  mem_infoSubtree.mpr ⟨ho, Or.inl rfl⟩

theorem mem_infoChildrenAt [DecidableEq ι] {T : ExtensiveTree ι H Act} {i : ι} [Fintype (H i)]
    {h h' : H i} {a : Act i h} :
    h' ∈ infoChildrenAt T i h a ↔
      T.OccursInfoSet i h' ∧ infoSeq T i h' = infoSeq T i h ++ [⟨h, a⟩] := by
  classical simp [infoChildrenAt]

theorem mem_rootInfoSets [DecidableEq ι] {T : ExtensiveTree ι H Act} {i : ι} [Fintype (H i)]
    {h : H i} :
    h ∈ rootInfoSets T i ↔ T.OccursInfoSet i h ∧ infoSeq T i h = [] := by
  classical simp [rootInfoSets]

theorem infoSubtree_disjoint_infoSeq [DecidableEq ι] [∀ j h, Nonempty (Act j h)]
    {T : ExtensiveTree ι H Act} {i : ι} [Fintype (H i)] (hpr : T.PerfectRecall i)
    {h h' : H i} (hh' : h' ∈ infoSubtree T i h) :
    h' ∉ (infoSeq T i h).map Sigma.fst := by
  obtain ⟨ho', rfl | ⟨a, hpref⟩⟩ := mem_infoSubtree.mp hh'
  · exact (infoSeq_nodup_and_not_mem hpr ho').2
  · intro hmem
    have hnd := (infoSeq_nodup_and_not_mem hpr ho').2
    apply hnd
    obtain ⟨tail, htail⟩ := hpref
    rw [← htail, List.map_append, List.map_append]
    exact List.mem_append_left _ (List.mem_append_left _ hmem)

theorem infoSubtree_subset_of_prefix [DecidableEq ι] {T : ExtensiveTree ι H Act} {i : ι}
    [Fintype (H i)] {h h₁ : H i}
    (hh₁ : ∃ a : Act i h, (infoSeq T i h ++ [⟨h, a⟩]) <+: infoSeq T i h₁) :
    infoSubtree T i h₁ ⊆ infoSubtree T i h := by
  intro h' hh'
  obtain ⟨ho', rfl | ⟨a₁, hpref₁⟩⟩ := mem_infoSubtree.mp hh'
  · exact mem_infoSubtree.mpr ⟨ho', Or.inr hh₁⟩
  · obtain ⟨a, ha⟩ := hh₁
    refine mem_infoSubtree.mpr ⟨ho', Or.inr ⟨a, ?_⟩⟩
    exact ha.trans ((List.prefix_append (infoSeq T i h₁) [⟨h₁, a₁⟩]).trans hpref₁)

theorem not_mem_infoSubtree_of_child [DecidableEq ι] [∀ j h, Nonempty (Act j h)]
    {T : ExtensiveTree ι H Act} {i : ι} [Fintype (H i)] (hpr : T.PerfectRecall i)
    {h h' : H i} {a : Act i h} (hh' : h' ∈ infoChildrenAt T i h a) :
    h ∉ infoSubtree T i h' := by
  intro hmem
  have hdisj := infoSubtree_disjoint_infoSeq hpr hmem
  obtain ⟨_, hseq⟩ := mem_infoChildrenAt.mp hh'
  rw [hseq, List.map_append] at hdisj
  exact hdisj (List.mem_append_right _ (by simp))

theorem infoChildrenAt_disjoint [DecidableEq ι] {T : ExtensiveTree ι H Act} {i : ι}
    [Fintype (H i)] {h : H i} {a₁ a₂ : Act i h} (hne : a₁ ≠ a₂) :
    Disjoint (infoChildrenAt T i h a₁) (infoChildrenAt T i h a₂) := by
  rw [Finset.disjoint_left]
  intro h' h₁ h₂
  have heq := (mem_infoChildrenAt.mp h₁).2.symm.trans (mem_infoChildrenAt.mp h₂).2
  have hlast := List.append_cancel_left heq
  simp only [List.cons.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and, and_true] at hlast
  exact hne hlast

theorem infoSubtree_disjoint_of_same_len_ne [DecidableEq ι] {T : ExtensiveTree ι H Act} {i : ι}
    [Fintype (H i)] {h₁ h₂ : H i}
    (hne : h₁ ≠ h₂) (hlen : (infoSeq T i h₁).length = (infoSeq T i h₂).length) :
    Disjoint (infoSubtree T i h₁) (infoSubtree T i h₂) := by
  rw [Finset.disjoint_left]
  intro h' hmem₁ hmem₂
  obtain ⟨_, rfl | ⟨a₁, hp₁⟩⟩ := mem_infoSubtree.mp hmem₁ <;>
    obtain ⟨_, h₂case | ⟨a₂, hp₂⟩⟩ := mem_infoSubtree.mp hmem₂
  · exact hne h₂case
  · have := hp₂.length_le; simp at this; omega
  · subst h₂case; have := hp₁.length_le; simp at this; omega
  · exact hne (infoSeq_prefix_unique_choice hp₁ hp₂ hlen).1

theorem infoSubtree_children_pairwiseDisjoint [DecidableEq ι] {T : ExtensiveTree ι H Act} {i : ι}
    [Fintype (H i)] [DecidableEq (H i)] (h : H i) [Fintype (Act i h)] :
    (infoChildren T i h : Set (H i)).PairwiseDisjoint (infoSubtree T i) :=
  fun h₁ hh₁ h₂ hh₂ hne ↦ by
  obtain ⟨a₁, _, h₁'⟩ := mem_biUnion.mp hh₁
  obtain ⟨a₂, _, h₂'⟩ := mem_biUnion.mp hh₂
  exact infoSubtree_disjoint_of_same_len_ne hne (by
    rw [(mem_infoChildrenAt.mp h₁').2, (mem_infoChildrenAt.mp h₂').2]; simp)

theorem infoSubtree_roots_pairwiseDisjoint [DecidableEq ι] {T : ExtensiveTree ι H Act} {i : ι}
    [Fintype (H i)] : (rootInfoSets T i : Set (H i)).PairwiseDisjoint (infoSubtree T i) :=
  fun _ hh₁ _ hh₂ hne ↦ infoSubtree_disjoint_of_same_len_ne hne
    (by rw [(mem_rootInfoSets.mp hh₁).2, (mem_rootInfoSets.mp hh₂).2])

/-- Every strict descendant of `h` under action `a` lies in the subtree of a child
`h₁ ∈ C_{h.a}`. -/
theorem exists_child_of_prefix_infoSeq [DecidableEq ι] [∀ j h, Nonempty (Act j h)]
    {T : ExtensiveTree ι H Act} {i : ι} [Fintype (H i)] (hpr : T.PerfectRecall i)
    {h h' : H i} (ho' : T.OccursInfoSet i h') {a : Act i h}
    (hpref : (infoSeq T i h ++ [⟨h, a⟩]) <+: infoSeq T i h') :
    ∃ h₁ ∈ infoChildrenAt T i h a, h' ∈ infoSubtree T i h₁ := by
  obtain ⟨tail, htail⟩ := hpref
  cases tail with
  | nil =>
      rw [List.append_nil] at htail
      exact ⟨h', mem_infoChildrenAt.mpr ⟨ho', htail.symm⟩, self_mem_infoSubtree ho'⟩
  | cons c rest =>
      have hcmem : c ∈ infoSeq T i h' := by rw [← htail]; simp
      obtain ⟨ho₁, t₁, ht₁⟩ := (mem_infoSeq_iff_prefix hpr ho' c.1 c.2).mp hcmem
      have hjoin : infoSeq T i c.1 ++ c :: t₁ = (infoSeq T i h ++ [⟨h, a⟩]) ++ c :: rest := by
        simpa [List.append_assoc] using ht₁.trans htail.symm
      have hnd_list : (infoSeq T i h').Nodup :=
        List.Nodup.of_map Sigma.fst (infoSeq_nodup_and_not_mem hpr ho').1
      have hnd₁ : (infoSeq T i c.1 ++ c :: t₁).Nodup := by
        rwa [show infoSeq T i c.1 ++ c :: t₁ = infoSeq T i h' by
          simpa [List.append_assoc] using ht₁]
      exact ⟨c.1, mem_infoChildrenAt.mpr ⟨ho₁, list_eq_left_of_append_cons_nodup hnd₁ hjoin⟩,
        mem_infoSubtree.mpr ⟨ho', Or.inr ⟨c.2, ⟨t₁, ht₁⟩⟩⟩⟩

/-- Every occurring information set lies in the subtree of some root information set. -/
theorem exists_root_of_occurring [DecidableEq ι] [∀ j h, Nonempty (Act j h)]
    {T : ExtensiveTree ι H Act} {i : ι} [Fintype (H i)] (hpr : T.PerfectRecall i)
    {h' : H i} (ho' : T.OccursInfoSet i h') :
    ∃ r ∈ rootInfoSets T i, h' ∈ infoSubtree T i r := by
  cases hseq : infoSeq T i h' with
  | nil => exact ⟨h', mem_rootInfoSets.mpr ⟨ho', hseq⟩, self_mem_infoSubtree ho'⟩
  | cons c rest =>
      have hcmem : c ∈ infoSeq T i h' := by rw [hseq]; exact List.mem_cons_self
      obtain ⟨ho₁, t₁, ht₁⟩ := (mem_infoSeq_iff_prefix hpr ho' c.1 c.2).mp hcmem
      have hjoin : infoSeq T i c.1 ++ c :: t₁ = [] ++ c :: rest := by
        simpa [List.append_assoc] using ht₁.trans hseq
      have hnd_list : (infoSeq T i h').Nodup :=
        List.Nodup.of_map Sigma.fst (infoSeq_nodup_and_not_mem hpr ho').1
      have hnd₁ : (infoSeq T i c.1 ++ c :: t₁).Nodup := by
        rwa [show infoSeq T i c.1 ++ c :: t₁ = infoSeq T i h' by
          simpa [List.append_assoc] using ht₁]
      exact ⟨c.1, mem_rootInfoSets.mpr ⟨ho₁, list_eq_left_of_append_cons_nodup hnd₁ hjoin⟩,
        mem_infoSubtree.mpr ⟨ho', Or.inr ⟨c.2, ⟨t₁, ht₁⟩⟩⟩⟩

theorem infoSubtree_eq_insert_biUnion_children [DecidableEq ι] [∀ j h, Nonempty (Act j h)]
    {T : ExtensiveTree ι H Act} {i : ι} [Fintype (H i)] [DecidableEq (H i)]
    (hpr : T.PerfectRecall i) {h : H i} [Fintype (Act i h)] (ho : T.OccursInfoSet i h) :
    infoSubtree T i h = insert h ((infoChildren T i h).biUnion (infoSubtree T i)) := by
  ext h'
  simp only [mem_insert, mem_biUnion, infoChildren]
  constructor
  · intro hh'
    obtain ⟨ho', rfl | ⟨a, hpref⟩⟩ := mem_infoSubtree.mp hh'
    · exact Or.inl rfl
    · obtain ⟨h₁, hh₁, hsub⟩ := exists_child_of_prefix_infoSeq hpr ho' hpref
      exact Or.inr ⟨h₁, ⟨a, mem_univ a, hh₁⟩, hsub⟩
  · rintro (rfl | ⟨h₁, ⟨a, _, ha⟩, hsub⟩)
    · exact self_mem_infoSubtree ho
    · exact infoSubtree_subset_of_prefix ⟨a, (mem_infoChildrenAt.mp ha).2 ▸ List.prefix_rfl⟩ hsub

theorem occurringInfoSets_eq_biUnion_rootInfoSets [DecidableEq ι] [∀ j h, Nonempty (Act j h)]
    {T : ExtensiveTree ι H Act} {i : ι} [Fintype (H i)] [DecidableEq (H i)]
    (hpr : T.PerfectRecall i) :
    occurringInfoSets T i = (rootInfoSets T i).biUnion (infoSubtree T i) := by
  ext h'
  simp only [mem_occurringInfoSets, mem_biUnion]
  constructor
  · exact exists_root_of_occurring hpr
  · rintro ⟨_, _, hh'⟩
    exact (mem_infoSubtree.mp hh').1

/-- Every element of `infoSubtreeUnused T i h a` lies under some `a' ≠ a` at `h`, so no strategy
with `s h = a` can reach it. -/
theorem not_matchesSeq_of_mem_infoSubtreeUnused [DecidableEq ι] [∀ j h, Nonempty (Act j h)]
    {T : ExtensiveTree ι H Act} {i : ι} [Fintype (H i)] [DecidableEq (H i)]
    (hpr : T.PerfectRecall i) {h h'' : H i} {a : Act i h}
    (hh'' : h'' ∈ infoSubtreeUnused T i h a) {s : PureStrategy H Act i} (hsa : s h = a) :
    ¬ MatchesSeq s (infoSeq T i h'') := by
  rw [infoSubtreeUnused, mem_sdiff, mem_insert, mem_biUnion] at hh''
  obtain ⟨hsub, hnot⟩ := hh''
  obtain ⟨ho'', hne | ⟨a', hpref⟩⟩ := mem_infoSubtree.mp hsub
  · exact False.elim (hnot (Or.inl hne))
  · have hne_a : a' ≠ a := by
      intro heq
      subst heq
      obtain ⟨h₁, hh₁, hh₁_sub⟩ := exists_child_of_prefix_infoSeq hpr ho'' hpref
      exact hnot (Or.inr ⟨h₁, hh₁, hh₁_sub⟩)
    intro hmatch
    obtain ⟨tail, htail⟩ := hpref
    rw [← htail, matchesSeq_append, matchesSeq_append, matchesSeq_cons] at hmatch
    exact hne_a (hsa.symm.trans hmatch.1.2.1).symm

/-- Disjointness of `insert h ((infoChildrenAt T i h a).biUnion (infoSubtree T i))` from
`infoSubtreeUnused T i h a`, whose union is `infoSubtree T i h`. -/
theorem infoSubtree_eq_union_childrenAt_unused [DecidableEq ι] {T : ExtensiveTree ι H Act} {i : ι}
    [Fintype (H i)] [DecidableEq (H i)] {h : H i} (ho : T.OccursInfoSet i h) (a : Act i h) :
    infoSubtree T i h =
      insert h ((infoChildrenAt T i h a).biUnion (infoSubtree T i)) ∪
        infoSubtreeUnused T i h a := by
  have hsub :
      insert h ((infoChildrenAt T i h a).biUnion (infoSubtree T i)) ⊆ infoSubtree T i h := by
    intro h' hh'
    rcases mem_insert.mp hh' with rfl | hh'
    · exact self_mem_infoSubtree ho
    · obtain ⟨h₁, hh₁, h₁sub⟩ := mem_biUnion.mp hh'
      exact infoSubtree_subset_of_prefix ⟨a, (mem_infoChildrenAt.mp hh₁).2 ▸ List.prefix_rfl⟩ h₁sub
  rw [infoSubtreeUnused, Finset.union_sdiff_of_subset hsub]

theorem disjoint_infoSubtreeUnused [DecidableEq ι] {T : ExtensiveTree ι H Act} {i : ι}
    [Fintype (H i)] [DecidableEq (H i)] (h : H i) (a : Act i h) :
    Disjoint (insert h ((infoChildrenAt T i h a).biUnion (infoSubtree T i)))
      (infoSubtreeUnused T i h a) := disjoint_sdiff

end InfoSetFinsets

/-! ### Aggregated Utilities, Lemma `lem:efg1`, and Lemma `lem:efg2` -/

section AggregatedUtilities

variable {ι : Type*} {H : ι → Type*} {Act : ∀ i, H i → Type}

/-- Opponent-weighted terminal contribution `η * ∑_{t < K} P_{-i}(z; s_{-i, t}) * γ_i(z)`
(independent of player `i`'s pure strategy `s_i`). -/
noncomputable def termWeight [Fintype ι] [DecidableEq ι] {K : ℕ} (T : ExtensiveTree ι H Act)
    (i : ι) (η : ℝ) (oppSeq : Fin K → ∀ j, PureStrategy H Act j) (z : Terminal T) : ℝ := by
  classical exact
    η * ∑ t : Fin K,
      z.chanceWeight *
        (∏ j ∈ univ.erase i, if MatchesSeq (oppSeq t j) (z.seq j) then (1 : ℝ) else 0) *
        z.payoff i

/-- Root aggregated utility `ū_i(s_i) = η * ∑_{t < K} u_i(s_i, s_{-i, t})` (`main.tex:1328`). -/
noncomputable def aggRootUtil [DecidableEq ι] {K : ℕ} (T : ExtensiveTree ι H Act) (i : ι) (η : ℝ)
    (oppSeq : Fin K → ∀ j, PureStrategy H Act j) (s_i : PureStrategy H Act i) : ℝ :=
  η * ∑ t : Fin K, T.evalPure (update (oppSeq t) i s_i) i

theorem aggRootUtil_eq_mul_sum [DecidableEq ι] {K : ℕ} (T : ExtensiveTree ι H Act) (i : ι) (η : ℝ)
    (oppSeq : Fin K → ∀ j, PureStrategy H Act j) (s_i : PureStrategy H Act i) :
    aggRootUtil T i η oppSeq s_i = η * ∑ t : Fin K, T.evalPure (update (oppSeq t) i s_i) i := by
  rfl

theorem aggRootUtil_eq_sum_terminal [Fintype ι] [DecidableEq ι] [∀ j h, Fintype (Act j h)]
    {K : ℕ} (T : ExtensiveTree ι H Act) (i : ι) (η : ℝ)
    (oppSeq : Fin K → ∀ j, PureStrategy H Act j) (s_i : PureStrategy H Act i) :
    aggRootUtil T i η oppSeq s_i =
      ∑ z : Terminal T,
        @ite _ (MatchesSeq s_i (z.seq i)) (Classical.propDecidable _)
          (termWeight T i η oppSeq z) 0 := by
  classical
  unfold aggRootUtil termWeight
  have heval : ∀ t : Fin K,
      T.evalPure (update (oppSeq t) i s_i) i =
        ∑ z : Terminal T,
          (if MatchesSeq s_i (z.seq i) then (1 : ℝ) else 0) *
            (z.chanceWeight *
              (∏ j ∈ univ.erase i, if MatchesSeq (oppSeq t j) (z.seq j) then (1 : ℝ) else 0) *
              z.payoff i) := fun t ↦ by
    rw [ExtensiveTree.evalPure_eq_sum_terminal]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [terminalProbPure_eq, ← mul_prod_erase univ _ (mem_univ i)]
    have hself : update (oppSeq t) i s_i i = s_i := update_self i s_i (oppSeq t)
    have hother : ∏ j ∈ univ.erase i,
          (if MatchesSeq (update (oppSeq t) i s_i j) (z.seq j) then (1 : ℝ) else 0) =
        ∏ j ∈ univ.erase i,
          (if MatchesSeq (oppSeq t j) (z.seq j) then (1 : ℝ) else 0) :=
      prod_congr rfl fun j hj ↦ by rw [update_of_ne (ne_of_mem_erase hj)]
    rw [hself, hother]
    ring
  simp_rw [heval]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun z _ ↦ ?_
  by_cases hm : MatchesSeq s_i (z.seq i)
  · simp [hm, mul_sum]
  · simp [hm]

/-- Direct terminal utility `Λ_i(σ)` summed over all terminals whose player-`i` sequence is
literally `σ` (`main.tex:1404`). -/
noncomputable def directTermUtil [Fintype ι] [DecidableEq ι] [∀ j h, Fintype (Act j h)]
    {K : ℕ} (T : ExtensiveTree ι H Act) (i : ι) (η : ℝ)
    (oppSeq : Fin K → ∀ j, PureStrategy H Act j) (σ : Seq H Act i) : ℝ := by
  classical exact ∑ z : Terminal T, if z.seq i = σ then termWeight T i η oppSeq z else 0

/-- Aggregated information-set utility `ū_i(s_i; h)` summed over all terminals reachable through
nodes in `h` (`main.tex:1331`). Under perfect recall, a terminal `z` passes through `h` iff
`(infoSeq T i h ++ [⟨h, a⟩]) <+: z.seq i` for some `a : Act i h`. -/
noncomputable def aggInfoUtil [Fintype ι] [DecidableEq ι] [∀ j h, Fintype (Act j h)]
    {K : ℕ} (T : ExtensiveTree ι H Act) (i : ι) (η : ℝ)
    (oppSeq : Fin K → ∀ j, PureStrategy H Act j) (s_i : PureStrategy H Act i) (h : H i) : ℝ := by
  classical exact
    ∑ z : Terminal T,
      if (∃ a : Act i h, (infoSeq T i h ++ [⟨h, a⟩]) <+: z.seq i) ∧ MatchesSeq s_i (z.seq i) then
        termWeight T i η oppSeq z
      else 0

theorem aggInfoUtil_eq_zero_of_not_matchesSeq [Fintype ι] [DecidableEq ι]
    [∀ j h, Fintype (Act j h)] {K : ℕ} (T : ExtensiveTree ι H Act) (i : ι) (η : ℝ)
    (oppSeq : Fin K → ∀ j, PureStrategy H Act j) {s_i : PureStrategy H Act i} {h : H i}
    (hnot : ¬ MatchesSeq s_i (infoSeq T i h)) :
    aggInfoUtil T i η oppSeq s_i h = 0 := by
  classical
  unfold aggInfoUtil
  refine sum_eq_zero fun z _ ↦ ?_
  split_ifs with hc
  · obtain ⟨⟨a, tail, htail⟩, hmatch⟩ := hc
    rw [← htail, matchesSeq_append, matchesSeq_append] at hmatch
    exact False.elim (hnot hmatch.1.1)
  · rfl

/-- **Lemma `lem:efg1`** (`arXiv:2310.19647`, Appendix B.2, `main.tex:1341–1355`):
if `s_i` and `s_i'` agree on the subtree `T_h` and along the root path `σ_i(h)`, then
`ū_i(s_i; h) = ū_i(s_i'; h)`. -/
theorem aggInfoUtil_congr [Fintype ι] [DecidableEq ι] [∀ j h, Fintype (Act j h)]
    {K : ℕ} {T : ExtensiveTree ι H Act} {i : ι} [Fintype (H i)] (hpr : T.PerfectRecall i)
    (η : ℝ) (oppSeq : Fin K → ∀ j, PureStrategy H Act j) {h : H i}
    {s₁ s₂ : PureStrategy H Act i}
    (hsub : ∀ h' ∈ infoSubtree T i h, s₁ h' = s₂ h')
    (hpath : ∀ c ∈ infoSeq T i h, s₁ c.1 = s₂ c.1) :
    aggInfoUtil T i η oppSeq s₁ h = aggInfoUtil T i η oppSeq s₂ h := by
  classical
  unfold aggInfoUtil
  refine sum_congr rfl fun z _ ↦ ?_
  by_cases hp : ∃ a : Act i h, (infoSeq T i h ++ [(⟨h, a⟩ : Choice H Act i)]) <+: z.seq i
  · obtain ⟨a, tail, htail⟩ := hp
    let pref_ha : Seq H Act i := infoSeq T i h ++ [⟨h, a⟩]
    have htail' : pref_ha ++ tail = z.seq i := htail
    have heq_m : MatchesSeq s₁ (z.seq i) ↔ MatchesSeq s₂ (z.seq i) := by
      have hall : ∀ c ∈ z.seq i, s₁ c.1 = s₂ c.1 := fun c hc ↦ by
        rw [← htail'] at hc
        rcases List.mem_append.mp hc with hpre | hpost
        · rcases List.mem_append.mp hpre with hroot | hself
          · exact hpath c hroot
          · simp only [List.mem_singleton] at hself; subst hself
            have ho : T.OccursInfoSet i h :=
              ((mem_terminal_seq_iff_prefix hpr z h a).mp (by rw [← htail']; simp [pref_ha])).1
            exact hsub h (self_mem_infoSubtree ho)
        · obtain ⟨ho_c, t_c, ht_c⟩ := (mem_terminal_seq_iff_prefix hpr z c.1 c.2).mp (by
            rw [← htail']; exact List.mem_append_right _ hpost)
          have hjoin : infoSeq T i c.1 ++ c :: t_c = pref_ha ++ tail := by
            simpa [List.append_assoc] using ht_c.trans htail'.symm
          have hnd : (z.seq i).Nodup := List.Nodup.of_map Sigma.fst (hpr.noRepeatedInfoSet z)
          have hlen_le : pref_ha.length ≤ (infoSeq T i c.1).length := by
            by_contra hlt; push Not at hlt
            have hc_in : c ∈ pref_ha := by
              have hidx := congrArg (fun l ↦ l[(infoSeq T i c.1).length]?) hjoin
              simp only [List.getElem?_append_right (le_refl _), Nat.sub_self,
                List.getElem?_cons_zero] at hidx
              rw [List.getElem?_append_left hlt] at hidx
              exact List.mem_of_getElem? hidx.symm
            have hnd' : (pref_ha ++ tail).Nodup := by rwa [htail']
            exact (List.nodup_append.mp hnd').2.2 c hc_in c hpost rfl
          have hpref_ha : pref_ha <+: infoSeq T i c.1 := by
            have htake := congrArg (List.take pref_ha.length) hjoin
            rw [List.take_left, List.take_append_of_le_length hlen_le] at htake
            refine ⟨(infoSeq T i c.1).drop pref_ha.length, ?_⟩
            conv_lhs => arg 1; rw [← htake]
            exact List.take_append_drop _ _
          exact hsub c.1 (mem_infoSubtree.mpr ⟨ho_c, Or.inr ⟨a, hpref_ha⟩⟩)
      have hiff : ∀ (σ : Seq H Act i), (∀ c ∈ σ, s₁ c.1 = s₂ c.1) →
          (MatchesSeq s₁ σ ↔ MatchesSeq s₂ σ) := fun σ ↦ by
        induction σ with
        | nil => intro _; simp [matchesSeq_nil]
        | cons c rest ih =>
            intro h
            simp only [matchesSeq_cons, h c List.mem_cons_self,
              ih fun c' hc' ↦ h c' (List.mem_cons_of_mem _ hc')]
      exact hiff (z.seq i) hall
    have hp_ex : ∃ a : Act i h, (infoSeq T i h ++ [⟨h, a⟩]) <+: z.seq i := ⟨a, tail, htail⟩
    simp [hp_ex, heq_m]
  · simp [hp]

/-- **Lemma `lem:efg2`** (`arXiv:2310.19647`, Appendix B.2, `main.tex:1358–1379`):
for every strategy `s_i` and information set `h`, `ū_i(s_i; h)` decomposes additively over all
actions `a ∈ A_h` into the direct terminal utility `Λ_i(h.a)` plus the sum of `ū_i(s_i; h')` over
child information sets `h' ∈ C_{h.a}`. -/
theorem aggInfoUtil_eq_sum_children [Fintype ι] [DecidableEq ι] [∀ j h, Fintype (Act j h)]
    {K : ℕ} {T : ExtensiveTree ι H Act} {i : ι} [Fintype (H i)]
    (hpr : T.PerfectRecall i) (η : ℝ) (oppSeq : Fin K → ∀ j, PureStrategy H Act j)
    (s_i : PureStrategy H Act i) (h : H i) :
    aggInfoUtil T i η oppSeq s_i h =
      ∑ a : Act i h,
        (@ite _ (MatchesSeq s_i (infoSeq T i h ++ [⟨h, a⟩])) (Classical.propDecidable _)
            (directTermUtil T i η oppSeq (infoSeq T i h ++ [⟨h, a⟩])) 0 +
          ∑ h' ∈ infoChildrenAt T i h a, aggInfoUtil T i η oppSeq s_i h') := by
  classical
  unfold aggInfoUtil directTermUtil
  have hrhs_z : ∀ a : Act i h,
      (if MatchesSeq s_i (infoSeq T i h ++ [⟨h, a⟩]) then
        ∑ z : Terminal T,
          if z.seq i = infoSeq T i h ++ [⟨h, a⟩] then termWeight T i η oppSeq z else 0
      else 0) +
      ∑ h' ∈ infoChildrenAt T i h a, ∑ z : Terminal T,
        (if (∃ a', (infoSeq T i h' ++ [⟨h', a'⟩]) <+: z.seq i) ∧ MatchesSeq s_i (z.seq i) then
          termWeight T i η oppSeq z
        else 0) =
      ∑ z : Terminal T,
        if (infoSeq T i h ++ [⟨h, a⟩]) <+: z.seq i ∧ MatchesSeq s_i (z.seq i) then
          termWeight T i η oppSeq z
        else 0 := by
    intro a
    rw [sum_comm]
    have hdir : (if MatchesSeq s_i (infoSeq T i h ++ [⟨h, a⟩]) then
          ∑ z : Terminal T,
            if z.seq i = infoSeq T i h ++ [⟨h, a⟩] then termWeight T i η oppSeq z else 0
        else 0) =
        ∑ z : Terminal T,
          if z.seq i = infoSeq T i h ++ [⟨h, a⟩] ∧ MatchesSeq s_i (z.seq i) then
            termWeight T i η oppSeq z
          else 0 := by
      by_cases hm : MatchesSeq s_i (infoSeq T i h ++ [⟨h, a⟩])
      · simp only [hm, ↓reduceIte]
        refine sum_congr rfl fun z _ ↦ ?_
        by_cases hseq : z.seq i = infoSeq T i h ++ [⟨h, a⟩] <;> simp [hseq, hm]
      · simp only [hm, ↓reduceIte]
        symm
        refine sum_eq_zero fun z _ ↦ ?_
        by_cases hseq : z.seq i = infoSeq T i h ++ [⟨h, a⟩] <;> simp [hseq, hm]
    rw [hdir, ← sum_add_distrib]
    refine sum_congr rfl fun z _ ↦ ?_
    by_cases hmatch : MatchesSeq s_i (z.seq i)
    · simp only [hmatch, and_true]
      by_cases hpref : (infoSeq T i h ++ [⟨h, a⟩]) <+: z.seq i
      · simp only [hpref, ↓reduceIte]
        obtain ⟨tail, htail⟩ := hpref
        cases tail with
        | nil =>
            rw [List.append_nil] at htail
            have hch0 : ∑ h' ∈ infoChildrenAt T i h a,
                (if ∃ a', (infoSeq T i h' ++ [⟨h', a'⟩]) <+: z.seq i then
                  termWeight T i η oppSeq z else 0) = 0 := by
              refine sum_eq_zero fun h' hh' ↦ ?_
              have hnot : ¬ ∃ a', (infoSeq T i h' ++ [⟨h', a'⟩]) <+: z.seq i := by
                rintro ⟨a', hp'⟩
                have hlen := hp'.length_le
                rw [← htail, (mem_infoChildrenAt.mp hh').2] at hlen
                simp at hlen
              simp [hnot]
            rw [hch0]
            simp [htail]
        | cons c rest =>
            have hne_eq : z.seq i ≠ infoSeq T i h ++ [⟨h, a⟩] := fun heq ↦ by
              have hlen := congrArg List.length (htail.trans heq)
              simp at hlen
            have hcmem : c ∈ z.seq i := by rw [← htail]; simp
            obtain ⟨ho_c, hpref_c⟩ := (mem_terminal_seq_iff_prefix hpr z c.1 c.2).mp hcmem
            obtain ⟨t_c, ht_c⟩ := hpref_c
            have hnd : (z.seq i).Nodup := List.Nodup.of_map Sigma.fst (hpr.noRepeatedInfoSet z)
            have hnd₁ : (infoSeq T i c.1 ++ c :: t_c).Nodup := by
              rwa [show infoSeq T i c.1 ++ c :: t_c = z.seq i by
                simpa [List.append_assoc] using ht_c]
            have hjoin : infoSeq T i c.1 ++ c :: t_c =
                (infoSeq T i h ++ [⟨h, a⟩]) ++ c :: rest := by
              simpa [List.append_assoc] using ht_c.trans htail.symm
            have hseq_c : infoSeq T i c.1 = infoSeq T i h ++ [⟨h, a⟩] :=
              list_eq_left_of_append_cons_nodup hnd₁ hjoin
            have hc_child : c.1 ∈ infoChildrenAt T i h a :=
              mem_infoChildrenAt.mpr ⟨ho_c, hseq_c⟩
            have hch_eq : ∑ h' ∈ infoChildrenAt T i h a,
                (if ∃ a', (infoSeq T i h' ++ [⟨h', a'⟩]) <+: z.seq i then
                  termWeight T i η oppSeq z else 0) = termWeight T i η oppSeq z := by
              rw [Finset.sum_eq_single c.1]
              · simp [show ∃ a', (infoSeq T i c.1 ++ [⟨c.1, a'⟩]) <+: z.seq i from
                  ⟨c.2, t_c, ht_c⟩]
              · intro h' hh' hne
                have hnot : ¬ ∃ a', (infoSeq T i h' ++ [⟨h', a'⟩]) <+: z.seq i := by
                  rintro ⟨a', hp'⟩
                  have hlen : (infoSeq T i h').length = (infoSeq T i c.1).length := by
                    rw [(mem_infoChildrenAt.mp hh').2, hseq_c]
                  exact hne (infoSeq_prefix_unique_choice hp' ⟨t_c, ht_c⟩ hlen).1
                simp [hnot]
              · intro hnot; exact False.elim (hnot hc_child)
            simp [hne_eq, hch_eq]
      · simp only [hpref, ↓reduceIte]
        have hne_eq : z.seq i ≠ infoSeq T i h ++ [⟨h, a⟩] := fun heq ↦
          hpref (heq ▸ List.prefix_rfl)
        have hch0 : ∑ h' ∈ infoChildrenAt T i h a,
            (if ∃ a', (infoSeq T i h' ++ [⟨h', a'⟩]) <+: z.seq i then
              termWeight T i η oppSeq z else 0) = 0 := by
          refine sum_eq_zero fun h' hh' ↦ ?_
          have hnot : ¬ ∃ a', (infoSeq T i h' ++ [⟨h', a'⟩]) <+: z.seq i := by
            rintro ⟨a', hp'⟩
            apply hpref
            rw [(mem_infoChildrenAt.mp hh').2] at hp'
            exact (List.prefix_append (infoSeq T i h ++ [⟨h, a⟩]) [⟨h', a'⟩]).trans hp'
          simp [hnot]
        simp [hne_eq, hch0]
    · simp [hmatch]
  simp_rw [hrhs_z]
  rw [sum_comm]
  refine sum_congr rfl fun z _ ↦ ?_
  by_cases hmatch : MatchesSeq s_i (z.seq i)
  · simp only [hmatch, and_true]
    by_cases hp : ∃ a : Act i h, (infoSeq T i h ++ [⟨h, a⟩]) <+: z.seq i
    · obtain ⟨a₀, ha₀⟩ := hp
      simp only [show ∃ a : Act i h, (infoSeq T i h ++ [⟨h, a⟩]) <+: z.seq i from ⟨a₀, ha₀⟩,
        ↓reduceIte]
      symm
      rw [Finset.sum_eq_single a₀]
      · simp [ha₀]
      · intro a _ hne
        have hnot : ¬ (infoSeq T i h ++ [⟨h, a⟩]) <+: z.seq i := fun ha ↦
          hne (eq_of_heq (infoSeq_prefix_unique_choice ha ha₀ rfl).2)
        simp [hnot]
      · intro hnot; exact False.elim (hnot (mem_univ a₀))
    · simp only [hp, ↓reduceIte]
      symm
      refine sum_eq_zero fun a _ ↦ ?_
      have hnot : ¬ (infoSeq T i h ++ [⟨h, a⟩]) <+: z.seq i := fun ha ↦ hp ⟨a, ha⟩
      simp [hnot]
  · simp [hmatch]

/-- Root-level analogue of `lem:efg2`: `ū_i(s_i) = Λ_i([]) + ∑_{r ∈ rootInfoSets} ū_i(s_i; r)`. -/
theorem aggRootUtil_eq_sum_roots [Fintype ι] [DecidableEq ι] [∀ j h, Fintype (Act j h)]
    {K : ℕ} {T : ExtensiveTree ι H Act} {i : ι} [Fintype (H i)]
    (hpr : T.PerfectRecall i) (η : ℝ) (oppSeq : Fin K → ∀ j, PureStrategy H Act j)
    (s_i : PureStrategy H Act i) :
    aggRootUtil T i η oppSeq s_i =
      directTermUtil T i η oppSeq [] +
        ∑ r ∈ rootInfoSets T i, aggInfoUtil T i η oppSeq s_i r := by
  classical
  rw [aggRootUtil_eq_sum_terminal]
  unfold directTermUtil aggInfoUtil
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun z _ ↦ ?_
  by_cases hmatch : MatchesSeq s_i (z.seq i)
  · simp only [hmatch, and_true, ↓reduceIte]
    cases hseq : z.seq i with
    | nil =>
        have hch0 : ∑ r ∈ rootInfoSets T i,
            (if ∃ a, (infoSeq T i r ++ [⟨r, a⟩]) <+: ([] : Seq H Act i) then
              termWeight T i η oppSeq z else 0) = 0 := by
          refine sum_eq_zero fun r _ ↦ ?_
          have hnot : ¬ ∃ a, (infoSeq T i r ++ [⟨r, a⟩]) <+: ([] : Seq H Act i) := by
            rintro ⟨a, hp⟩
            have hlen := hp.length_le
            simp at hlen
          simp only [hnot, ↓reduceIte]
        simp only [↓reduceIte, hch0, add_zero]
    | cons c rest =>
        have hcmem : c ∈ z.seq i := by rw [hseq]; exact List.mem_cons_self
        obtain ⟨ho_c, hpref_c⟩ := (mem_terminal_seq_iff_prefix hpr z c.1 c.2).mp hcmem
        obtain ⟨t_c, ht_c⟩ := hpref_c
        have hnd : (z.seq i).Nodup := List.Nodup.of_map Sigma.fst (hpr.noRepeatedInfoSet z)
        have hnd₁ : (infoSeq T i c.1 ++ c :: t_c).Nodup := by
          rwa [show infoSeq T i c.1 ++ c :: t_c = z.seq i by simpa [List.append_assoc] using ht_c]
        have hjoin : infoSeq T i c.1 ++ c :: t_c = [] ++ c :: rest := by
          simpa [List.append_assoc] using ht_c.trans hseq
        have hseq_c : infoSeq T i c.1 = [] := list_eq_left_of_append_cons_nodup hnd₁ hjoin
        have hc_root : c.1 ∈ rootInfoSets T i := mem_rootInfoSets.mpr ⟨ho_c, hseq_c⟩
        have hsum_r : ∑ r ∈ rootInfoSets T i,
            (if ∃ a, (infoSeq T i r ++ [⟨r, a⟩]) <+: c :: rest then
              termWeight T i η oppSeq z else 0) = termWeight T i η oppSeq z := by
          rw [Finset.sum_eq_single c.1]
          · simp [hseq_c]
          · intro r hr hne
            have hnot : ¬ ∃ a, (infoSeq T i r ++ [⟨r, a⟩]) <+: c :: rest := by
              rintro ⟨a, hp⟩
              rw [(mem_rootInfoSets.mp hr).2, List.nil_append] at hp
              obtain ⟨t, ht⟩ := hp
              simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
              exact hne (congrArg Sigma.fst ht.1)
            simp [hnot]
          · intro hnot; exact False.elim (hnot hc_root)
        simp [hsum_r]
  · simp only [hmatch, and_false, ↓reduceIte, sum_const_zero, add_zero]
    have hne : z.seq i ≠ [] := fun hz ↦ hmatch (hz ▸ matchesSeq_nil s_i)
    simp [hne]

end AggregatedUtilities

/-! ### Partition Functions `V_i`, `U_i`, Repaired `lem:partition-recursive`, and Counterexample -/

section PartitionFunctions

variable {ι : Type*} {H : ι → Type*} {Act : ∀ i, H i → Type}

private theorem pi_dep_apply_congr {α : Type*} {P : α → Finset α} {F : α → Type*}
    {S : Finset α} (f : ∀ r : S, ∀ x : P r.1, F x.1)
    {r₁ r₂ : S} (hr : r₁ = r₂) {x : α} (hx₁ : x ∈ P r₁.1) (hx₂ : x ∈ P r₂.1) :
    f r₁ ⟨x, hx₁⟩ = f r₂ ⟨x, hx₂⟩ := by
  subst hr; rfl

/-- Canonical extension of a sub-strategy `sub : ∀ h' : infoSubtree T i h, Act i h'.1` to a full
`PureStrategy H Act i` that matches `infoSeq T i h` and agrees with `sub` on `infoSubtree T i h`. -/
noncomputable def extendSubStrategy [DecidableEq ι] [∀ j h, Nonempty (Act j h)]
    {T : ExtensiveTree ι H Act} {i : ι} [Fintype (H i)] (h : H i)
    (sub : ∀ h' : infoSubtree T i h, Act i h'.1) : PureStrategy H Act i := by
  classical
  exact fun h' ↦
    if hh' : h' ∈ infoSubtree T i h then sub ⟨h', hh'⟩
    else if hex : ∃ a : Act i h', (⟨h', a⟩ : Choice H Act i) ∈ infoSeq T i h then
      Classical.choose hex
    else Classical.arbitrary (Act i h')

theorem extendSubStrategy_mem_subtree [DecidableEq ι] [∀ j h, Nonempty (Act j h)]
    {T : ExtensiveTree ι H Act} {i : ι} [Fintype (H i)] {h : H i}
    (sub : ∀ h' : infoSubtree T i h, Act i h'.1) {h' : H i} (hh' : h' ∈ infoSubtree T i h) :
    extendSubStrategy h sub h' = sub ⟨h', hh'⟩ := by
  classical
  simp [extendSubStrategy, hh']

theorem extendSubStrategy_matchesSeq [DecidableEq ι] [∀ j h, Nonempty (Act j h)]
    {T : ExtensiveTree ι H Act} {i : ι} [Fintype (H i)] (hpr : T.PerfectRecall i)
    {h : H i} (ho : T.OccursInfoSet i h) (sub : ∀ h' : infoSubtree T i h, Act i h'.1) :
    MatchesSeq (extendSubStrategy h sub) (infoSeq T i h) := by
  classical
  have hnd := (infoSeq_nodup_and_not_mem hpr ho).1
  have hmatch_all : ∀ (σ : Seq H Act i), (σ.map Sigma.fst).Nodup →
      (∀ c ∈ σ, c ∈ infoSeq T i h) → MatchesSeq (extendSubStrategy h sub) σ := fun σ ↦ by
    induction σ with
    | nil => intro _ _; exact matchesSeq_nil _
    | cons c rest ih =>
        intro hnd_σ hsub_σ
        rw [matchesSeq_cons]
        refine ⟨?_, ih (List.nodup_cons.mp hnd_σ).2 fun c' hc' ↦
          hsub_σ c' (List.mem_cons_of_mem _ hc')⟩
        have hc_in : c ∈ infoSeq T i h := hsub_σ c List.mem_cons_self
        have hnot_sub : c.1 ∉ infoSubtree T i h := fun hh ↦
          infoSubtree_disjoint_infoSeq hpr hh (List.mem_map.mpr ⟨c, hc_in, rfl⟩)
        have hex : ∃ a : Act i c.1, (⟨c.1, a⟩ : Choice H Act i) ∈ infoSeq T i h := ⟨c.2, hc_in⟩
        simp only [extendSubStrategy, dite_eq_right hnot_sub, dite_eq_left hex]
        have hchosen := Classical.choose_spec hex
        have huniq : ∀ (a₁ a₂ : Act i c.1),
            (⟨c.1, a₁⟩ : Choice H Act i) ∈ infoSeq T i h →
            (⟨c.1, a₂⟩ : Choice H Act i) ∈ infoSeq T i h → a₁ = a₂ := fun a₁ a₂ h₁ h₂ ↦ by
          have hmem : ∀ (l : Seq H Act i), (l.map Sigma.fst).Nodup →
              (⟨c.1, a₁⟩ : Choice H Act i) ∈ l → (⟨c.1, a₂⟩ : Choice H Act i) ∈ l → a₁ = a₂ := by
            intro l
            induction l with
            | nil => simp
            | cons d tl ihl =>
                intro hnd_l h1 h2
                rw [List.map_cons, List.nodup_cons] at hnd_l
                rcases List.mem_cons.mp h1 with h1eq | h1tl <;>
                  rcases List.mem_cons.mp h2 with h2eq | h2tl
                · exact eq_of_heq (Sigma.mk.inj_iff.mp (h1eq.trans h2eq.symm)).2
                · exfalso
                  apply hnd_l.1
                  rw [← (Sigma.mk.inj_iff.mp h1eq).1]
                  exact List.mem_map.mpr ⟨⟨c.1, a₂⟩, h2tl, rfl⟩
                · exfalso
                  apply hnd_l.1
                  rw [← (Sigma.mk.inj_iff.mp h2eq).1]
                  exact List.mem_map.mpr ⟨⟨c.1, a₁⟩, h1tl, rfl⟩
                · exact ihl hnd_l.2 h1tl h2tl
          exact hmem (infoSeq T i h) hnd h₁ h₂
        exact huniq _ _ hchosen hc_in
  exact hmatch_all (infoSeq T i h) hnd fun _ hc ↦ hc

/-- **Partition function `V_i(h)`** (`main.tex:1393–1396`):
`V_i(h) = ∑_{s_i ∈ S_{i, h}} exp(ū_i(s_i; h))`, canonically indexed by sub-strategies on
`T_h = infoSubtree T i h`. -/
noncomputable def partV [Fintype ι] [DecidableEq ι] [∀ j h, Fintype (Act j h)]
    [∀ j h, Nonempty (Act j h)] {K : ℕ} (T : ExtensiveTree ι H Act) (i : ι) [Fintype (H i)]
    [DecidableEq (H i)] (η : ℝ) (oppSeq : Fin K → ∀ j, PureStrategy H Act j) (h : H i) : ℝ :=
  ∑ sub : (∀ h' : infoSubtree T i h, Act i h'.1),
    exp (aggInfoUtil T i η oppSeq (extendSubStrategy h sub) h)

/-- **Partition function `U_i(h.a)`** (`main.tex:1397–1400`):
`U_i(h.a) = ∑_{s_i ∈ S_{i, h}, s_i(h) = a} exp(ū_i(s_i; h))`. -/
noncomputable def partU [Fintype ι] [DecidableEq ι] [∀ j h, Fintype (Act j h)]
    [∀ j h, Nonempty (Act j h)] {K : ℕ} (T : ExtensiveTree ι H Act) (i : ι) [Fintype (H i)]
    [DecidableEq (H i)] (η : ℝ) (oppSeq : Fin K → ∀ j, PureStrategy H Act j)
    (h : H i) (a : Act i h) : ℝ := by
  classical
  exact ∑ sub : (∀ h' : infoSubtree T i h, Act i h'.1),
    if (extendSubStrategy h sub) h = a then
      exp (aggInfoUtil T i η oppSeq (extendSubStrategy h sub) h)
    else 0

theorem partV_pos [Fintype ι] [DecidableEq ι] [∀ j h, Fintype (Act j h)]
    [∀ j h, Nonempty (Act j h)] {K : ℕ} (T : ExtensiveTree ι H Act) (i : ι) [Fintype (H i)]
    [DecidableEq (H i)] (η : ℝ) (oppSeq : Fin K → ∀ j, PureStrategy H Act j) (h : H i) :
    0 < partV T i η oppSeq h :=
  sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty

theorem partU_nonneg [Fintype ι] [DecidableEq ι] [∀ j h, Fintype (Act j h)]
    [∀ j h, Nonempty (Act j h)] {K : ℕ} (T : ExtensiveTree ι H Act) (i : ι) [Fintype (H i)]
    [DecidableEq (H i)] (η : ℝ) (oppSeq : Fin K → ∀ j, PureStrategy H Act j)
    (h : H i) (a : Act i h) : 0 ≤ partU T i η oppSeq h a := by
  classical
  exact sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

/-- First part of **Lemma `lem:partition-recursive`** (`main.tex:1412–1419`):
`V_i(h) = ∑_{a ∈ A_h} U_i(h.a)`. -/
theorem partV_eq_sum_partU [Fintype ι] [DecidableEq ι] [∀ j h, Fintype (Act j h)]
    [∀ j h, Nonempty (Act j h)] {K : ℕ} (T : ExtensiveTree ι H Act) (i : ι) [Fintype (H i)]
    [DecidableEq (H i)] (η : ℝ) (oppSeq : Fin K → ∀ j, PureStrategy H Act j) (h : H i) :
    partV T i η oppSeq h = ∑ a : Act i h, partU T i η oppSeq h a := by
  classical
  unfold partV partU
  rw [sum_comm]
  exact sum_congr rfl fun sub _ ↦ by simp

/-- Canonical splitting equivalence for sub-strategies on `T_h` fixing `s(h) = a` into child
sub-strategies on `⋃_{h' ∈ C_{h.a}} T_{h'}` and unused sub-strategies on `infoSubtreeUnused`. -/
private noncomputable def subStratSplitEquiv [DecidableEq ι] [∀ j h, Nonempty (Act j h)]
    {T : ExtensiveTree ι H Act} {i : ι} [Fintype (H i)] [DecidableEq (H i)]
    (hpr : T.PerfectRecall i) {h : H i} [Fintype (Act i h)] (ho : T.OccursInfoSet i h)
    (a : Act i h) :
    {sub : ∀ x : infoSubtree T i h, Act i x.1 // sub ⟨h, self_mem_infoSubtree ho⟩ = a} ≃
      (∀ h' : infoChildrenAt T i h a, ∀ x : infoSubtree T i h'.1, Act i x.1) ×
        (∀ h'' : infoSubtreeUnused T i h a, Act i h''.1) := by
  classical
  let C_a := infoChildrenAt T i h a
  let U_a := infoSubtreeUnused T i h a
  let Used := C_a.biUnion (infoSubtree T i)
  have hdisj_C : (C_a : Set (H i)).PairwiseDisjoint (infoSubtree T i) :=
    (infoSubtree_children_pairwiseDisjoint h).subset fun h' hh' ↦
      mem_biUnion.mpr ⟨a, mem_univ a, hh'⟩
  have hpart : infoSubtree T i h = insert h Used ∪ U_a :=
    infoSubtree_eq_union_childrenAt_unused ho a
  have hdisj_part : Disjoint (insert h Used) U_a := disjoint_sdiff
  exact
    { toFun := fun ⟨sub, _⟩ ↦
        (fun h' x ↦ sub ⟨x.1, infoSubtree_subset_of_prefix
            ⟨a, (mem_infoChildrenAt.mp h'.2).2 ▸ List.prefix_rfl⟩ x.2⟩,
         fun h'' ↦ sub ⟨h''.1, (mem_sdiff.mp h''.2).1⟩)
      invFun := fun ⟨cs, us⟩ ↦
        ⟨fun x ↦
          if hx : x.1 = h then hx.symm ▸ a
          else if hu : x.1 ∈ U_a then us ⟨x.1, hu⟩
          else
            have hex : ∃ h' ∈ C_a, x.1 ∈ infoSubtree T i h' := by
              have hmem : x.1 ∈ insert h Used ∪ U_a := (Finset.ext_iff.mp hpart x.1).mp x.2
              rw [mem_union, mem_insert] at hmem
              rcases hmem with (hxh | hused) | hunused
              · exact False.elim (hx hxh)
              · exact mem_biUnion.mp hused
              · exact False.elim (hu hunused)
            cs ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
              ⟨x.1, (Classical.choose_spec hex).2⟩,
         by simp⟩
      left_inv := fun ⟨sub, hsub_a⟩ ↦ by
        ext ⟨x, hx⟩; dsimp only
        by_cases hxh : x = h
        · subst hxh; simpa using hsub_a.symm
        · simp only [dite_eq_right hxh]
          by_cases hxu : x ∈ U_a
          · simp [hxu]
          · simp only [dite_eq_right hxu]
      right_inv := fun ⟨cs, us⟩ ↦ by
        ext h' x
        · dsimp only
          have hne : x.1 ≠ h := fun heq ↦
            not_mem_infoSubtree_of_child hpr h'.2
              (Eq.mp (congrArg (· ∈ infoSubtree T i h'.1) heq) x.2)
          have hnot_u : x.1 ∉ U_a := fun hu ↦
            (Finset.disjoint_left.mp hdisj_part
              (mem_insert_of_mem (mem_biUnion.mpr ⟨h'.1, h'.2, x.2⟩))) hu
          simp only [dite_eq_right hne, dite_eq_right hnot_u]
          have hex : ∃ h₁ ∈ C_a, x.1 ∈ infoSubtree T i h₁ := ⟨h'.1, h'.2, x.2⟩
          have hh₁ := Classical.choose_spec hex
          have heq_h' : Classical.choose hex = h'.1 := by
            by_contra hneq
            exact Finset.disjoint_left.mp (hdisj_C hh₁.1 h'.2 hneq) hh₁.2 x.2
          exact pi_dep_apply_congr cs (Subtype.ext heq_h') _ _
        · dsimp only
          have hne : h'.1 ≠ h := fun heq ↦
            Finset.disjoint_left.mp hdisj_part (mem_insert_self h Used)
              (Eq.mp (congrArg (· ∈ U_a) heq) h'.2)
          simp [hne] }

/-- **Repaired Lemma `lem:partition-recursive`** (`arXiv:2310.19647`, Appendix B.2,
`main.tex:1422`, Case-1 repair):
`U_i(h.a) = exp(Λ_i(h.a)) * (∏_{h' ∈ C_{h.a}} V_i(h')) * (∏_{h'' ∈ unused} |A_{h''}|)`,
where `unused = T_h \ ({h} ∪ ⋃_{h' ∈ C_{h.a}} T_{h'})`.
Note that the literal formula in `main.tex:1422` uses `T_h \ (C_{h.a} ∪ {h})`, which double-counts
strict descendants of `h' ∈ C_{h.a}`; see `partition_recursive_literal_counterexample` below. -/
theorem partU_eq_prod_repaired [Fintype ι] [DecidableEq ι] [∀ j h, Fintype (Act j h)]
    [∀ j h, Nonempty (Act j h)] {K : ℕ} {T : ExtensiveTree ι H Act} {i : ι} [Fintype (H i)]
    [DecidableEq (H i)] (hpr : T.PerfectRecall i) (η : ℝ)
    (oppSeq : Fin K → ∀ j, PureStrategy H Act j) {h : H i} (ho : T.OccursInfoSet i h)
    (a : Act i h) :
    partU T i η oppSeq h a =
      exp (directTermUtil T i η oppSeq (infoSeq T i h ++ [⟨h, a⟩])) *
        (∏ h' ∈ infoChildrenAt T i h a, partV T i η oppSeq h') *
        (∏ h'' ∈ infoSubtreeUnused T i h a, (Fintype.card (Act i h'') : ℝ)) := by
  classical
  let C_a := infoChildrenAt T i h a
  let U_a := infoSubtreeUnused T i h a
  let ChildStrat := ∀ h' : C_a, ∀ x : infoSubtree T i h'.1, Act i x.1
  let UnusedStrat := ∀ h'' : U_a, Act i h''.1
  let eSub := subStratSplitEquiv hpr ho a
  unfold partU
  have hfilter : (∑ sub : (∀ x : infoSubtree T i h, Act i x.1),
        if extendSubStrategy h sub h = a then
          exp (aggInfoUtil T i η oppSeq (extendSubStrategy h sub) h)
        else 0) =
      ∑ sub : {sub : ∀ x : infoSubtree T i h, Act i x.1 // sub ⟨h, self_mem_infoSubtree ho⟩ = a},
        exp (aggInfoUtil T i η oppSeq (extendSubStrategy h sub.1) h) := by
    have h1 : ∀ sub : (∀ x : infoSubtree T i h, Act i x.1),
        (if extendSubStrategy h sub h = a then
          exp (aggInfoUtil T i η oppSeq (extendSubStrategy h sub) h) else 0) =
        if sub ⟨h, self_mem_infoSubtree ho⟩ = a then
          exp (aggInfoUtil T i η oppSeq (extendSubStrategy h sub) h) else 0 := fun sub ↦ by
      rw [extendSubStrategy_mem_subtree sub (self_mem_infoSubtree ho)]
    simp_rw [h1]
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype (univ.filter fun sub : ∀ x : infoSubtree T i h, Act i x.1 ↦
      sub ⟨h, self_mem_infoSubtree ho⟩ = a) (p := fun sub ↦ sub ⟨h, self_mem_infoSubtree ho⟩ = a)
      (fun _ ↦ by simp) (fun sub ↦ exp (aggInfoUtil T i η oppSeq (extendSubStrategy h sub) h))
  rw [hfilter]
  have hexp_eq : ∀ p : {sub : ∀ x : infoSubtree T i h, Act i x.1 //
        sub ⟨h, self_mem_infoSubtree ho⟩ = a},
      exp (aggInfoUtil T i η oppSeq (extendSubStrategy h p.1) h) =
        exp (directTermUtil T i η oppSeq (infoSeq T i h ++ [⟨h, a⟩])) *
          ∏ h' : C_a,
            exp (aggInfoUtil T i η oppSeq (extendSubStrategy h'.1 ((eSub p).1 h')) h'.1) := by
    intro ⟨sub, hsub_a⟩
    have hs_h : extendSubStrategy h sub h = a := by
      rw [extendSubStrategy_mem_subtree sub (self_mem_infoSubtree ho), hsub_a]
    have hms_h : MatchesSeq (extendSubStrategy h sub) (infoSeq T i h) :=
      extendSubStrategy_matchesSeq hpr ho sub
    have hms_ha : MatchesSeq (extendSubStrategy h sub) (infoSeq T i h ++ [⟨h, a⟩]) := by
      rw [matchesSeq_append, matchesSeq_cons]
      exact ⟨hms_h, hs_h, matchesSeq_nil _⟩
    rw [aggInfoUtil_eq_sum_children hpr]
    have hsum_a : (∑ a' : Act i h,
          ((if MatchesSeq (extendSubStrategy h sub) (infoSeq T i h ++ [⟨h, a'⟩]) then
              directTermUtil T i η oppSeq (infoSeq T i h ++ [⟨h, a'⟩]) else 0) +
            ∑ h' ∈ infoChildrenAt T i h a',
              aggInfoUtil T i η oppSeq (extendSubStrategy h sub) h')) =
        directTermUtil T i η oppSeq (infoSeq T i h ++ [⟨h, a⟩]) +
          ∑ h' ∈ C_a, aggInfoUtil T i η oppSeq (extendSubStrategy h sub) h' := by
      rw [Finset.sum_eq_single a]
      · simp [hms_ha, C_a]
      · intro a' _ hne
        have hnot_m : ¬ MatchesSeq (extendSubStrategy h sub) (infoSeq T i h ++ [⟨h, a'⟩]) := by
          rw [matchesSeq_append, matchesSeq_cons, hs_h]
          rintro ⟨_, heq, _⟩
          exact hne heq.symm
        have hch0 : ∑ h' ∈ infoChildrenAt T i h a',
            aggInfoUtil T i η oppSeq (extendSubStrategy h sub) h' = 0 := by
          refine sum_eq_zero fun h' hh' ↦ aggInfoUtil_eq_zero_of_not_matchesSeq _ _ _ _ ?_
          rw [(mem_infoChildrenAt.mp hh').2]
          exact hnot_m
        simp [hnot_m, hch0]
      · intro hnot; exact False.elim (hnot (mem_univ a))
    rw [hsum_a, exp_add, exp_sum, ← Finset.prod_coe_sort C_a]
    congr 1
    refine prod_congr rfl fun h' _ ↦ congrArg exp ?_
    refine aggInfoUtil_congr hpr η oppSeq (fun x hx ↦ ?_) (fun c hc ↦ ?_)
    · rw [extendSubStrategy_mem_subtree sub (infoSubtree_subset_of_prefix
            ⟨a, (mem_infoChildrenAt.mp h'.2).2 ▸ List.prefix_rfl⟩ hx),
        extendSubStrategy_mem_subtree _ hx]
      rfl
    · have hm1 := hms_ha
      rw [← (mem_infoChildrenAt.mp h'.2).2] at hm1
      have hm2 := extendSubStrategy_matchesSeq hpr (mem_infoChildrenAt.mp h'.2).1
        ((eSub ⟨sub, hsub_a⟩).1 h')
      have hall : ∀ (σ : Seq H Act i) (s₁ s₂ : PureStrategy H Act i),
          MatchesSeq s₁ σ → MatchesSeq s₂ σ → ∀ c ∈ σ, s₁ c.1 = s₂ c.1 := fun σ s₁ s₂ ↦ by
        induction σ with
        | nil => simp
        | cons d tl ih =>
            intro h1 h2 c hc
            rw [matchesSeq_cons] at h1 h2
            rcases List.mem_cons.mp hc with rfl | hctl
            · exact h1.1.trans h2.1.symm
            · exact ih h1.2 h2.2 c hctl
      exact hall (infoSeq T i h'.1) _ _ hm1 hm2 c hc
  simp_rw [hexp_eq]
  have hequiv_sum :
      (∑ p : {sub : ∀ x : infoSubtree T i h, Act i x.1 // sub ⟨h, self_mem_infoSubtree ho⟩ = a},
        exp (directTermUtil T i η oppSeq (infoSeq T i h ++ [⟨h, a⟩])) *
          ∏ h' : C_a,
            exp (aggInfoUtil T i η oppSeq (extendSubStrategy h'.1 ((eSub p).1 h')) h'.1)) =
      ∑ pair : ChildStrat × UnusedStrat,
        exp (directTermUtil T i η oppSeq (infoSeq T i h ++ [⟨h, a⟩])) *
          ∏ h' : C_a, exp (aggInfoUtil T i η oppSeq (extendSubStrategy h'.1 (pair.1 h')) h'.1) :=
    Fintype.sum_equiv eSub _ _ (fun _ ↦ rfl)
  rw [hequiv_sum, Fintype.sum_prod_type]
  have hconst_u : ∀ cs : ChildStrat,
      (∑ _us : UnusedStrat,
        exp (directTermUtil T i η oppSeq (infoSeq T i h ++ [⟨h, a⟩])) *
          ∏ h' : C_a, exp (aggInfoUtil T i η oppSeq (extendSubStrategy h'.1 (cs h')) h'.1)) =
      (exp (directTermUtil T i η oppSeq (infoSeq T i h ++ [⟨h, a⟩])) *
          ∏ h' : C_a, exp (aggInfoUtil T i η oppSeq (extendSubStrategy h'.1 (cs h')) h'.1)) *
        (∏ h'' ∈ U_a, (Fintype.card (Act i h'') : ℝ)) := fun cs ↦ by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
    congr 1
    have hcard : Fintype.card UnusedStrat = ∏ h'' ∈ U_a, Fintype.card (Act i h'') := by
      simp only [UnusedStrat, Fintype.card_pi, Finset.univ_eq_attach]
      exact Finset.prod_attach U_a fun h'' ↦ Fintype.card (Act i h'')
    rw [hcard, Nat.cast_prod]
  simp_rw [hconst_u, ← sum_mul, ← mul_sum]
  congr 2
  symm
  rw [← Finset.prod_coe_sort C_a]
  exact Fintype.prod_sum fun (h' : C_a) (sub : ∀ x : infoSubtree T i h'.1, Act i x.1) ↦
    exp (aggInfoUtil T i η oppSeq (extendSubStrategy h'.1 sub) h'.1)

/-- Canonical splitting equivalence for all pure strategies `PureStrategy H Act i` into root
sub-strategies and non-occurring information sets. -/
private noncomputable def allStratSplitEquiv [DecidableEq ι] [∀ j h, Nonempty (Act j h)]
    {T : ExtensiveTree ι H Act} {i : ι} [Fintype (H i)] [DecidableEq (H i)]
    (hpr : T.PerfectRecall i) :
    PureStrategy H Act i ≃
      (∀ r : rootInfoSets T i, ∀ x : infoSubtree T i r.1, Act i x.1) ×
        (∀ h : (univ \ occurringInfoSets T i : Finset (H i)), Act i h.1) := by
  classical
  let R := rootInfoSets T i
  let NonOcc := univ \ occurringInfoSets T i
  have hocc : occurringInfoSets T i = R.biUnion (infoSubtree T i) :=
    occurringInfoSets_eq_biUnion_rootInfoSets hpr
  have hdisj_R : (R : Set (H i)).PairwiseDisjoint (infoSubtree T i) :=
    infoSubtree_roots_pairwiseDisjoint
  exact
    { toFun := fun s ↦ (fun _ x ↦ s x.1, fun h ↦ s h.1)
      invFun := fun ⟨rs, ns⟩ h ↦
        if hno : h ∈ NonOcc then ns ⟨h, hno⟩
        else
          have hex : ∃ r ∈ R, h ∈ infoSubtree T i r := by
            have hmem : h ∈ occurringInfoSets T i := by
              by_contra hn
              exact hno (mem_sdiff.mpr ⟨mem_univ h, hn⟩)
            rw [hocc, mem_biUnion] at hmem
            exact hmem
          rs ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
            ⟨h, (Classical.choose_spec hex).2⟩
      left_inv := fun s ↦ by
        funext h
        by_cases hno : h ∈ NonOcc <;> simp [hno]
      right_inv := fun ⟨rs, ns⟩ ↦ by
        ext r x
        · have hnot : x.1 ∉ NonOcc := fun hno ↦
            (mem_sdiff.mp hno).2 (by rw [hocc]; exact mem_biUnion.mpr ⟨r.1, r.2, x.2⟩)
          simp only [dite_eq_right hnot]
          have hex : ∃ r₁ ∈ R, x.1 ∈ infoSubtree T i r₁ := ⟨r.1, r.2, x.2⟩
          have hr₁ := Classical.choose_spec hex
          have heq_r : Classical.choose hex = r.1 := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj_R hr₁.1 r.2 hne) hr₁.2 x.2
          exact pi_dep_apply_congr rs (Subtype.ext heq_r) _ _
        · simp }

/-- Root partition function factorization:
`∑_{s} exp(ū_i(s)) = exp(Λ_i([])) * (∏_{r ∈ rootInfoSets} V_i(r)) * (∏_{h ∉ occurring} |A_h|)`. -/
theorem rootPartition_eq_prod [Fintype ι] [DecidableEq ι] [∀ j h, Fintype (Act j h)]
    [∀ j h, Nonempty (Act j h)] {K : ℕ} {T : ExtensiveTree ι H Act} {i : ι} [Fintype (H i)]
    [DecidableEq (H i)] (hpr : T.PerfectRecall i) (η : ℝ)
    (oppSeq : Fin K → ∀ j, PureStrategy H Act j) :
    ∑ s : PureStrategy H Act i, exp (aggRootUtil T i η oppSeq s) =
      exp (directTermUtil T i η oppSeq []) *
        (∏ r ∈ rootInfoSets T i, partV T i η oppSeq r) *
        (∏ h ∈ univ \ occurringInfoSets T i, (Fintype.card (Act i h) : ℝ)) := by
  classical
  let R := rootInfoSets T i
  let NonOcc := univ \ occurringInfoSets T i
  let RootStrat := ∀ r : R, ∀ x : infoSubtree T i r.1, Act i x.1
  let NonOccStrat := ∀ h : NonOcc, Act i h.1
  let eAll := allStratSplitEquiv hpr
  have hexp_eq : ∀ s : PureStrategy H Act i,
      exp (aggRootUtil T i η oppSeq s) =
        exp (directTermUtil T i η oppSeq []) *
          ∏ r : R, exp (aggInfoUtil T i η oppSeq (extendSubStrategy r.1 ((eAll s).1 r)) r.1) := by
    intro s
    rw [aggRootUtil_eq_sum_roots hpr, exp_add, exp_sum, ← Finset.prod_coe_sort R]
    congr 1
    refine prod_congr rfl fun r _ ↦ congrArg exp ?_
    refine aggInfoUtil_congr hpr η oppSeq (fun x hx ↦ ?_) (fun c hc ↦ ?_)
    · rw [extendSubStrategy_mem_subtree _ hx]; rfl
    · rw [(mem_rootInfoSets.mp r.2).2] at hc; simp at hc
  simp_rw [hexp_eq]
  have hequiv_sum :
      (∑ s : PureStrategy H Act i,
        exp (directTermUtil T i η oppSeq []) *
          ∏ r : R, exp (aggInfoUtil T i η oppSeq (extendSubStrategy r.1 ((eAll s).1 r)) r.1)) =
      ∑ pair : RootStrat × NonOccStrat,
        exp (directTermUtil T i η oppSeq []) *
          ∏ r : R, exp (aggInfoUtil T i η oppSeq (extendSubStrategy r.1 (pair.1 r)) r.1) :=
    Fintype.sum_equiv eAll _ _ (fun _ ↦ rfl)
  rw [hequiv_sum, Fintype.sum_prod_type]
  have hconst_no : ∀ rs : RootStrat,
      (∑ _ns : NonOccStrat,
        exp (directTermUtil T i η oppSeq []) *
          ∏ r : R, exp (aggInfoUtil T i η oppSeq (extendSubStrategy r.1 (rs r)) r.1)) =
      (exp (directTermUtil T i η oppSeq []) *
          ∏ r : R, exp (aggInfoUtil T i η oppSeq (extendSubStrategy r.1 (rs r)) r.1)) *
        (∏ h ∈ NonOcc, (Fintype.card (Act i h) : ℝ)) := fun rs ↦ by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
    congr 1
    have hcard : Fintype.card NonOccStrat = ∏ h ∈ NonOcc, Fintype.card (Act i h) := by
      simp only [NonOccStrat, Fintype.card_pi, Finset.univ_eq_attach]
      exact Finset.prod_attach NonOcc fun h ↦ Fintype.card (Act i h)
    rw [hcard, Nat.cast_prod]
  simp_rw [hconst_no, ← sum_mul, ← mul_sum]
  congr 2
  symm
  rw [← Finset.prod_coe_sort R]
  exact Fintype.prod_sum fun (r : R) (sub : ∀ x : infoSubtree T i r.1, Act i x.1) ↦
    exp (aggInfoUtil T i η oppSeq (extendSubStrategy r.1 sub) r.1)

end PartitionFunctions

/-! ### Case-1 Counterexample to Literal `lem:partition-recursive` (`main.tex:1422`) -/

section Counterexample

/-- Three-level single-player binary extensive-form game with perfect recall:
`h₀ → (0 → h₁ → (0 → h₂ → (0 → 0, 1 → 0), 1 → 0), 1 → 0)`. -/
def counterexampleEFG : ExtensiveTree Unit (fun _ ↦ Fin 3) (fun _ _ ↦ Fin 2) :=
  .decision () (0 : Fin 3) fun a0 ↦
    match a0 with
    | ⟨0, _⟩ =>
        .decision () (1 : Fin 3) fun a1 ↦
          match a1 with
          | ⟨0, _⟩ => .decision () (2 : Fin 3) fun _ ↦ .leaf (fun _ ↦ 0)
          | ⟨_ + 1, _⟩ => .leaf (fun _ ↦ 0)
    | ⟨_ + 1, _⟩ => .leaf (fun _ ↦ 0)

private theorem counterexampleEFG_node_playerSeq (h : Fin 3) :
    ∀ v : Node counterexampleEFG, v.IsDecisionOf () h →
      v.playerSeq () = match h with | 0 => [] | 1 => [⟨0, 0⟩] | 2 => [⟨0, 0⟩, ⟨1, 0⟩] := by
  dsimp only [counterexampleEFG]
  intro v hv
  cases v with
  | here =>
      simp only [Node.isDecisionOf_decision_here, Sigma.mk.inj_iff, heq_eq_eq, true_and] at hv
      subst hv; rfl
  | decision a0 s1 =>
      rcases a0 with ⟨_ | a0', ha0⟩
      · cases s1 with
        | here =>
            simp only [Node.isDecisionOf_decision, Node.isDecisionOf_decision_here,
              Sigma.mk.inj_iff, heq_eq_eq, true_and] at hv
            subst hv; rfl
        | decision a1 s2 =>
            rcases a1 with ⟨_ | a1', ha1⟩
            · cases s2 with
              | here =>
                  simp only [Node.isDecisionOf_decision, Node.isDecisionOf_decision_here,
                    Sigma.mk.inj_iff, heq_eq_eq, true_and] at hv
                  subst hv; rfl
              | decision _ s3 => cases s3 with | here => simp at hv
            · cases s2 with | here => simp at hv
      · cases s1 with | here => simp at hv

theorem counterexampleEFG_perfectRecall : counterexampleEFG.PerfectRecall () := fun h v₁ v₂ h₁ h₂ ↦
  (counterexampleEFG_node_playerSeq h v₁ h₁).trans (counterexampleEFG_node_playerSeq h v₂ h₂).symm

/-- **Case-1 Counterexample (`main.tex:1422`, `lem:partition-recursive`)**:
on the 3-level binary perfect-recall EFG `counterexampleEFG` (with zero payoffs and `η = 1`),
the true partition value is `U(h₀, 0) = 4`, whereas the literal product in `main.tex:1422`,
`(∏_{h' ∈ C_{h₀.0}} V(h')) * (∏_{h'' ∈ T_{h₀} \ (C_{h₀.0} ∪ {h₀})} |A_{h''}|)`, evaluates to
`V(h₁) * |A_{h₂}| = 4 * 2 = 8 ≠ 4` because `h₂ ∈ T_{h₁} \ C_{h₀.0}` is counted twice. -/
theorem partition_recursive_literal_counterexample :
    let opp : Fin 1 → ∀ _i : Unit, PureStrategy (fun _ ↦ Fin 3) (fun _ _ ↦ Fin 2) () :=
      fun _ _ _ ↦ 0
    let h0 : Fin 3 := 0
    let a0 : Fin 2 := 0
    let T_h := infoSubtree counterexampleEFG () h0
    let C_ha := infoChildrenAt counterexampleEFG () h0 a0
    let literalRHS : ℝ :=
      (∏ h' ∈ C_ha, partV counterexampleEFG () 1 opp h') *
        (∏ _h'' ∈ T_h \ (C_ha ∪ {h0}), (Fintype.card (Fin 2) : ℝ))
    counterexampleEFG.PerfectRecall () ∧
      partU counterexampleEFG () 1 opp h0 a0 = 4 ∧
      literalRHS = 8 ∧
      partU counterexampleEFG () 1 opp h0 a0 ≠ literalRHS := by
  intro opp h0 a0 T_h C_ha literalRHS
  have hpr := counterexampleEFG_perfectRecall
  let v0 : Node counterexampleEFG := .here
  let v1 : Node counterexampleEFG := .decision (0 : Fin 2) .here
  let v2 : Node counterexampleEFG := .decision (0 : Fin 2) (.decision (0 : Fin 2) .here)
  have hv0 : v0.IsDecisionOf () (0 : Fin 3) := rfl
  have hv1 : v1.IsDecisionOf () (1 : Fin 3) := rfl
  have hv2 : v2.IsDecisionOf () (2 : Fin 3) := rfl
  have ho0 : counterexampleEFG.OccursInfoSet () (0 : Fin 3) := ⟨v0, hv0⟩
  have ho1 : counterexampleEFG.OccursInfoSet () (1 : Fin 3) := ⟨v1, hv1⟩
  have ho2 : counterexampleEFG.OccursInfoSet () (2 : Fin 3) := ⟨v2, hv2⟩
  have hseq0 : infoSeq counterexampleEFG () (0 : Fin 3) = [] :=
    (node_playerSeq_eq_infoSeq hpr hv0).symm.trans (counterexampleEFG_node_playerSeq 0 v0 hv0)
  have hseq1 : infoSeq counterexampleEFG () (1 : Fin 3) = [⟨0, 0⟩] :=
    (node_playerSeq_eq_infoSeq hpr hv1).symm.trans (counterexampleEFG_node_playerSeq 1 v1 hv1)
  have hseq2 : infoSeq counterexampleEFG () (2 : Fin 3) = [⟨0, 0⟩, ⟨1, 0⟩] :=
    (node_playerSeq_eq_infoSeq hpr hv2).symm.trans (counterexampleEFG_node_playerSeq 2 v2 hv2)
  have hT0 : T_h = (univ : Finset (Fin 3)) := by
    ext x; simp only [T_h, mem_infoSubtree, mem_univ, iff_true]; fin_cases x
    · exact ⟨ho0, Or.inl rfl⟩
    · exact ⟨ho1, Or.inr ⟨0, by simp [h0, hseq0, hseq1]⟩⟩
    · exact ⟨ho2, Or.inr ⟨0, by simp [h0, hseq0, hseq2]⟩⟩
  have hC0 : C_ha = {(1 : Fin 3)} := by
    ext x; simp only [C_ha, mem_infoChildrenAt, mem_singleton]; fin_cases x
    · simp [hseq0, h0, a0]
    · simp [ho1, hseq0, hseq1, h0, a0]
    · simp [hseq0, hseq2, h0, a0]
  have hT1 : infoSubtree counterexampleEFG () (1 : Fin 3) = {(1 : Fin 3), (2 : Fin 3)} := by
    ext x; simp only [mem_infoSubtree, mem_insert, mem_singleton]; fin_cases x
    · simp [hseq0, hseq1]
    · simp [ho1]
    · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨ho2, Or.inr ⟨0, by simp [hseq1, hseq2]⟩⟩⟩
  have hpay_all : ∀ z : Terminal counterexampleEFG, z.payoff () = 0 := by
    dsimp only [counterexampleEFG]
    intro z
    cases z with
    | decision a0' z1 =>
        rcases a0' with ⟨_ | a0'', _⟩
        · cases z1 with
          | decision a1' z2 =>
              rcases a1' with ⟨_ | a1'', _⟩
              · cases z2 with
                | decision _ z3 => cases z3 with | leaf => simp [Terminal.payoff_decision]
              · cases z2 with | leaf => simp [Terminal.payoff_decision]
        · cases z1 with | leaf => simp [Terminal.payoff_decision]
  have hzero_term :
      ∀ z : Terminal counterexampleEFG, termWeight counterexampleEFG () 1 opp z = 0 := fun z ↦ by
    simp [termWeight, hpay_all z]
  have hzero_agg : ∀ s h, aggInfoUtil counterexampleEFG () 1 opp s h = 0 := fun s h ↦ by
    classical
    unfold aggInfoUtil
    exact sum_eq_zero fun z _ ↦ by split_ifs <;> simp [hzero_term z]
  have hzero_dir : ∀ σ, directTermUtil counterexampleEFG () 1 opp σ = 0 := fun σ ↦ by
    classical
    unfold directTermUtil
    exact sum_eq_zero fun z _ ↦ by split_ifs <;> simp [hzero_term z]
  have hV1 : partV counterexampleEFG () 1 opp (1 : Fin 3) = 4 := by
    unfold partV
    simp only [hzero_agg, exp_zero, sum_const, card_univ, nsmul_eq_mul, mul_one]
    have hcard : Fintype.card (∀ _ : infoSubtree counterexampleEFG () (1 : Fin 3), Fin 2) = 4 := by
      rw [Fintype.card_fun, Fintype.card_coe, hT1]; decide
    exact_mod_cast hcard
  have hU0 : partU counterexampleEFG () 1 opp h0 a0 = 4 := by
    rw [partU_eq_prod_repaired hpr 1 opp ho0 a0, hzero_dir, exp_zero, one_mul]
    have hunused : infoSubtreeUnused counterexampleEFG () h0 a0 = ∅ := by
      ext x
      simp only [infoSubtreeUnused, mem_sdiff, mem_insert, mem_biUnion, notMem_empty, iff_false,
        not_and, not_not]
      intro _
      rw [show infoChildrenAt counterexampleEFG () h0 a0 = {(1 : Fin 3)} from hC0]
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr ⟨1, mem_singleton_self _, by rw [hT1]; simp⟩
      · exact Or.inr ⟨1, mem_singleton_self _, by rw [hT1]; simp⟩
    rw [show infoChildrenAt counterexampleEFG () h0 a0 = {(1 : Fin 3)} from hC0, hunused,
      prod_singleton, prod_empty, mul_one, hV1]
  have hlit : literalRHS = 8 := by
    dsimp only [literalRHS]
    have hsdiff : T_h \ (C_ha ∪ {h0}) = {(2 : Fin 3)} := by rw [hT0, hC0]; decide
    rw [hsdiff, hC0, prod_singleton, prod_singleton, hV1]; norm_num
  exact ⟨hpr, hU0, hlit, by linarith⟩

end Counterexample

end

end Papers.arxiv_2310_19647
