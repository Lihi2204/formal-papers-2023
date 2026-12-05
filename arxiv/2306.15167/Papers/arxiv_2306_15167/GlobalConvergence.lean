module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng-Yang Yu, Mingjie Shao, Wei-Kun Chen,
   Ya-Feng Liu, Wing-Kin Ma, "An Efficient Global Algorithm for One-Bit Maximum-Likelihood MIMO
   Detection", arXiv:2306.15167 (v1), https://arxiv.org/abs/2306.15167v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_15167/README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Papers.arxiv_2306_15167.BranchAndBound

/-!
# Global Convergence, Termination, and Zero-Forcing Initialization of Algorithm 2

This module completes the formalization of Section III-C.2 and Section IV of `arXiv:2306.15167v1`,
covering:
- The global branch-and-bound search invariant (`Alg2Invariant`), its preservation across
  initialization and all four cases of Algorithm 2 (GOBMD), and exact global optimality upon
  termination (`alg2Invariant_empty_optimal`).
- The explicit natural-number termination measure (`branchNodeWeight`, `alg2Measure`), which
  strictly decreases across every LP-solve iteration in Cases (1), (2.1), (2.2), and (3),
  regardless of the subproblem selection or fractional-variable branching strategy.
- The multi-step execution relations (`Alg2Step`, `Alg2Run`) and end-to-end finite termination and
  global ML/MILP optimality theorems (`Alg2Run.optimal`, `Alg2Run.steps_le`, `exists_alg2Run`).
- Section IV zero-forcing (ZF) cut initialization $\hat{\bx}_{\sf ZF} = \mathrm{sgn}(\bH^\dag \br)$
  using the canonical Moore-Penrose pseudoinverse `Matrix.pinv`, initial cut ratio
  $|\setS_0| / |\setC| = 2^{-K}$, end-to-end GOBMD convergence from ZF initialization
  (`exists_alg2Run_from_zfInit`), and a concrete non-degenerate intended-domain $2 \times 2$
  verification witness (`intendedDomain_unique_isMLOptimal`).

## Main declarations

- `Papers.arxiv_2306_15167.Alg2Invariant`, `Papers.arxiv_2306_15167.alg2Invariant_init`,
  `Papers.arxiv_2306_15167.alg2Invariant_case1_prune`,
  `Papers.arxiv_2306_15167.alg2Invariant_case2_1_update`,
  `Papers.arxiv_2306_15167.alg2Invariant_case2_2_tighten`,
  `Papers.arxiv_2306_15167.alg2Invariant_case3_branch`,
  `Papers.arxiv_2306_15167.alg2Invariant_empty_optimal`:
  global search invariant, step-by-step preservation, and exact optimality at termination.
- `Papers.arxiv_2306_15167.branchNodeWeight`, `Papers.arxiv_2306_15167.alg2Measure`,
  `Papers.arxiv_2306_15167.Alg2Step`, `Papers.arxiv_2306_15167.Alg2Step.preserves_invariant`,
  `Papers.arxiv_2306_15167.Alg2Step.measure_lt`, `Papers.arxiv_2306_15167.Alg2Run`,
  `Papers.arxiv_2306_15167.Alg2Run.optimal`, `Papers.arxiv_2306_15167.Alg2Run.steps_le`,
  `Papers.arxiv_2306_15167.exists_alg2Run`:
  multi-step Algorithm 2 semantics, well-founded termination measure, finite LP-solve bound, and
  unconditional global convergence.
- `Papers.arxiv_2306_15167.initCutFinset`, `Papers.arxiv_2306_15167.zfInitVec`,
  `Papers.arxiv_2306_15167.zfInitVec_isSignVec`, `Papers.arxiv_2306_15167.zfInitVec_one`,
  `Papers.arxiv_2306_15167.initCutFinset_card_div_fullCutFinset_card`,
  `Papers.arxiv_2306_15167.exists_alg2Run_from_zfInit`,
  `Papers.arxiv_2306_15167.intendedDomain_unique_isMLOptimal`:
  zero-forcing initialization on canonical `Matrix.pinv`, initial cut ratio $2^{-K}$, GOBMD
  convergence from ZF initialization, and concrete intended-domain verification.

## Source correspondence

- `OneBitMIMO_SPAWC_revision.tex` (`arXiv:2306.15167v1`):
  - `\label{Alg:OTF2}` (lines 541–598): `Alg2Invariant`, `alg2Invariant_init`,
    `alg2Invariant_case1_prune`, `alg2Invariant_case2_1_update`, `alg2Invariant_case2_2_tighten`,
    `alg2Invariant_case3_branch`, `alg2Invariant_empty_optimal`, `branchNodeWeight`, `alg2Measure`,
    `Alg2Step`, `Alg2Run`, `exists_alg2Run`.
  - Section IV (lines 625–679): `initCutFinset`, `zfInitVec`, `zfInitVec_isSignVec`,
    `initCutFinset_card_div_fullCutFinset_card`, `exists_alg2Run_from_zfInit`,
    `intendedDomain_unique_isMLOptimal`.

## Formalization Notes

See `README.md#formalization-notes` for the sharp `CoversAllAntennas S₀` condition on the
initial cut subset (automatically satisfied by `initCutFinset N (zfInitVec H r)`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal Matrix

namespace Papers.arxiv_2306_15167

/-! ### 1. Global search invariant of Algorithm 2 -/

/-- Global correctness and well-posedness invariant maintained by Algorithm 2 across its active
subproblem pool $\mathcal{P}$ and current best known feasible solution (incumbent)
$\mathrm{inc} \in \mathrm{Option}(\mathbb{R}^K \times \mathbb{R}^N)$:
1. Every active node $(\mathcal{F}_+, \mathcal{F}_-, \setS) \in \mathcal{P}$ satisfies
   $\setS \subseteq \setC$, $\mathcal{F}_+ \cap \mathcal{F}_- = \varnothing$, and
   `CoversAllAntennas S`.
2. Whenever an incumbent $(\check{\bx}, \check{\bw})$ is present
   ($U = \sum_{i=1}^N \check{w}_i < +\infty$), $(\check{\bx}, \check{\bw})$ is feasible for the
   full MILP problem.
3. For every feasible solution $(\bx, \bw)$ of the full MILP problem, either the incumbent achieves
   an objective value at most $\sum_{i=1}^N w_i$, or $(\bx, \bw)$ belongs to at least one remaining
   subproblem in $\mathcal{P}$. -/
def Alg2Invariant {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (P : Finset (BranchNode N K))
    (inc : Option ((Fin K → ℝ) × (Fin N → ℝ))) : Prop :=
  (∀ node ∈ P,
      node.activeCuts ⊆ fullCutFinset N K ∧
        Disjoint node.fPos node.fNeg ∧
        CoversAllAntennas node.activeCuts) ∧
    (∀ p, inc = some p → IsFullMILPFeasible H r σ p.1 p.2) ∧
    ∀ x : Fin K → ℝ, ∀ w : Fin N → ℝ, IsFullMILPFeasible H r σ x w →
      (∃ p, inc = some p ∧ epigraphObj p.2 ≤ epigraphObj w) ∨
        ∃ node ∈ P, IsSubproblemFeasible H r σ node.fPos node.fNeg x w

/-- Defining formula for `Alg2Invariant`. -/
theorem alg2Invariant_def {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (P : Finset (BranchNode N K))
    (inc : Option ((Fin K → ℝ) × (Fin N → ℝ))) :
    Alg2Invariant H r σ P inc =
      ((∀ node ∈ P,
          node.activeCuts ⊆ fullCutFinset N K ∧
            Disjoint node.fPos node.fNeg ∧
            CoversAllAntennas node.activeCuts) ∧
        (∀ p, inc = some p → IsFullMILPFeasible H r σ p.1 p.2) ∧
        ∀ x : Fin K → ℝ, ∀ w : Fin N → ℝ, IsFullMILPFeasible H r σ x w →
          (∃ p, inc = some p ∧ epigraphObj p.2 ≤ epigraphObj w) ∨
            ∃ node ∈ P, IsSubproblemFeasible H r σ node.fPos node.fNeg x w) := by
  rfl

/-- Initialization of Algorithm 2 with $\mathcal{P} = \{(\varnothing, \varnothing, \setS_0)\}$
($\setS_0 \subseteq \setC$, `CoversAllAntennas S₀`) and $U = +\infty$ (`inc = none`) satisfies
`Alg2Invariant`. -/
theorem alg2Invariant_init {N K : ℕ}
    (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    {S₀ : Finset (Fin N × (Fin K → ℝ))}
    (hS₀ : S₀ ⊆ fullCutFinset N K) (hCov : CoversAllAntennas S₀) :
    Alg2Invariant H r σ {⟨∅, ∅, S₀⟩} none := by
  rw [alg2Invariant_def]
  refine ⟨?_, ?_, ?_⟩
  · intro node hnode
    rcases Finset.mem_singleton.mp hnode with rfl
    exact ⟨hS₀, Finset.disjoint_empty_left ∅, hCov⟩
  · intro p hp
    cases hp
  · intro x w hFull
    right
    exact ⟨⟨∅, ∅, S₀⟩, Finset.mem_singleton_self _,
      isSubproblemFeasible_iff.mpr ⟨hFull, satisfiesBranchFix_empty x⟩⟩

/-- **Preservation of `Alg2Invariant` in Case (1)**: pruning a subproblem `node ∈ P` whose LP
relaxation optimal value $f_{\sf LP}$ is at least the incumbent upper bound $U$ preserves
`Alg2Invariant`. -/
theorem alg2Invariant_case1_prune {N K : ℕ}
    {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {P : Finset (BranchNode N K)}
    {xCheck : Fin K → ℝ} {wCheck : Fin N → ℝ}
    {node : BranchNode N K}
    {xLP : Fin K → ℝ} {wLP : Fin N → ℝ}
    (hInv : Alg2Invariant H r σ P (some (xCheck, wCheck)))
    (hLP : IsLPRelaxOptimal H r σ node.fPos node.fNeg node.activeCuts xLP wLP)
    (hPrune : epigraphObj wCheck ≤ epigraphObj wLP) :
    Alg2Invariant H r σ (P.erase node) (some (xCheck, wCheck)) := by
  rw [alg2Invariant_def] at hInv ⊢
  refine ⟨fun n hn ↦ hInv.1 n (Finset.mem_of_mem_erase hn), hInv.2.1, ?_⟩
  intro x w hFull
  rcases hInv.2.2 x w hFull with ⟨p, hp, hle⟩ | ⟨n, hnP, hnSub⟩
  · exact Or.inl ⟨p, hp, hle⟩
  · by_cases hEq : n = node
    · subst hEq
      left
      exact ⟨(xCheck, wCheck), rfl, alg2_case1_prune_sound hLP hPrune x w hnSub⟩
    · right
      exact ⟨n, Finset.mem_erase.mpr ⟨hEq, hnP⟩, hnSub⟩

/-- **Preservation of `Alg2Invariant` in Case (2.1)**: when $\bx_{\sf LP} \in \{-1, 1\}^K$,
$[\bw_{\sf LP}]_i \ge g_i(\bx_{\sf LP})$ for all $i$, and $f_{\sf LP} \le U$, updating the
incumbent to $(\bx_{\sf LP}, \bw_{\sf LP})$ and removing `node` from $\mathcal{P}$ preserves
`Alg2Invariant`. -/
theorem alg2Invariant_case2_1_update {N K : ℕ}
    {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {P : Finset (BranchNode N K)}
    {inc : Option ((Fin K → ℝ) × (Fin N → ℝ))}
    {node : BranchNode N K}
    {xLP : Fin K → ℝ} {wLP : Fin N → ℝ}
    (hInv : Alg2Invariant H r σ P inc)
    (hLP : IsLPRelaxOptimal H r σ node.fPos node.fNeg node.activeCuts xLP wLP)
    (hxBin : IsSignVec xLP)
    (hGe : ∀ i : Fin N, antennaLoss H r σ i xLP ≤ wLP i)
    (hImprove : ∀ p, inc = some p → epigraphObj wLP ≤ epigraphObj p.2) :
    Alg2Invariant H r σ (P.erase node) (some (xLP, wLP)) := by
  rw [alg2Invariant_def] at hInv ⊢
  have hCase := alg2_case2_1_subproblem_optimal hLP hxBin hGe
  refine ⟨fun n hn ↦ hInv.1 n (Finset.mem_of_mem_erase hn), ?_, ?_⟩
  · rintro p ⟨rfl⟩
    exact hCase.2.1
  · intro x w hFull
    rcases hInv.2.2 x w hFull with ⟨p, hp, hle⟩ | ⟨n, hnP, hnSub⟩
    · left
      exact ⟨(xLP, wLP), rfl, (hImprove p hp).trans hle⟩
    · by_cases hEq : n = node
      · subst hEq
        left
        exact ⟨(xLP, wLP), rfl, (isSubproblemOptimal_iff.mp hCase.1).2 x w hnSub⟩
      · right
        exact ⟨n, Finset.mem_erase.mpr ⟨hEq, hnP⟩, hnSub⟩

/-- **Preservation of `Alg2Invariant` in Case (2.2)**: tightening the active cut set of `node` by
adding the violated cuts $\{(i, \bx_{\sf LP}) \mid [\bw_{\sf LP}]_i < g_i(\bx_{\sf LP})\}$ preserves
`Alg2Invariant`. -/
theorem alg2Invariant_case2_2_tighten {N K : ℕ}
    {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {P : Finset (BranchNode N K)}
    {inc : Option ((Fin K → ℝ) × (Fin N → ℝ))}
    {node : BranchNode N K}
    {xLP : Fin K → ℝ} (wLP : Fin N → ℝ)
    (hInv : Alg2Invariant H r σ P inc)
    (hNode : node ∈ P)
    (hxBin : IsSignVec xLP) :
    Alg2Invariant H r σ
      (insert ⟨node.fPos, node.fNeg, alg1StepUpdate H r σ node.activeCuts xLP wLP⟩
        (P.erase node))
      inc := by
  rw [alg2Invariant_def] at hInv ⊢
  let node' : BranchNode N K :=
    ⟨node.fPos, node.fNeg, alg1StepUpdate H r σ node.activeCuts xLP wLP⟩
  refine ⟨?_, hInv.2.1, ?_⟩
  · intro n hn
    rcases Finset.mem_insert.mp hn with rfl | hn'
    · have hN := hInv.1 node hNode
      exact ⟨alg1StepUpdate_subset_fullCutFinset H r σ hN.1 hxBin wLP, hN.2.1,
        hN.2.2.mono (subset_alg1StepUpdate H r σ node.activeCuts xLP wLP)⟩
    · exact hInv.1 n (Finset.mem_of_mem_erase hn')
  · intro x w hFull
    rcases hInv.2.2 x w hFull with hInc | ⟨n, hnP, hnSub⟩
    · exact Or.inl hInc
    · right
      by_cases hEq : n = node
      · subst hEq
        exact ⟨node', Finset.mem_insert_self node' _, hnSub⟩
      · exact ⟨n, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hEq, hnP⟩), hnSub⟩

/-- **Preservation of `Alg2Invariant` in Case (3)**: partitioning `node` on an unfixed variable
$x_j$ ($j \notin \mathcal{F}_+ \cup \mathcal{F}_-$) into the two child subproblems
$(\mathcal{F}_+ \cup \{j\}, \mathcal{F}_-, \setS)$ and
$(\mathcal{F}_+, \mathcal{F}_- \cup \{j\}, \setS)$ preserves `Alg2Invariant`. -/
theorem alg2Invariant_case3_branch {N K : ℕ}
    {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {P : Finset (BranchNode N K)}
    {inc : Option ((Fin K → ℝ) × (Fin N → ℝ))}
    {node : BranchNode N K}
    (hInv : Alg2Invariant H r σ P inc)
    (hNode : node ∈ P)
    {j : Fin K} (hNotPos : j ∉ node.fPos) (hNotNeg : j ∉ node.fNeg) :
    Alg2Invariant H r σ
      (insert ⟨insert j node.fPos, node.fNeg, node.activeCuts⟩
        (insert ⟨node.fPos, insert j node.fNeg, node.activeCuts⟩ (P.erase node)))
      inc := by
  rw [alg2Invariant_def] at hInv ⊢
  let childPos : BranchNode N K := ⟨insert j node.fPos, node.fNeg, node.activeCuts⟩
  let childNeg : BranchNode N K := ⟨node.fPos, insert j node.fNeg, node.activeCuts⟩
  have hN := hInv.1 node hNode
  have hIncCard := alg2_case3_fixed_card_strict_increase hN.2.1 hNotPos hNotNeg
  refine ⟨?_, hInv.2.1, ?_⟩
  · intro n hn
    rcases Finset.mem_insert.mp hn with rfl | hn1
    · exact ⟨hN.1, hIncCard.1, hN.2.2⟩
    · rcases Finset.mem_insert.mp hn1 with rfl | hn2
      · exact ⟨hN.1, hIncCard.2.1, hN.2.2⟩
      · exact hInv.1 n (Finset.mem_of_mem_erase hn2)
  · intro x w hFull
    rcases hInv.2.2 x w hFull with hInc | ⟨n, hnP, hnSub⟩
    · exact Or.inl hInc
    · right
      by_cases hEq : n = node
      · subst hEq
        rcases (alg2_case3_branch_partition H r σ n.fPos n.fNeg j x w).mp hnSub with hL | hR
        · exact ⟨childPos, Finset.mem_insert_self childPos _, hL⟩
        · exact ⟨childNeg,
            Finset.mem_insert_of_mem (Finset.mem_insert_self childNeg _), hR⟩
      · exact ⟨n,
          Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hEq, hnP⟩)),
          hnSub⟩

/-- **Global Optimality at Termination**: when Algorithm 2 terminates with
$\mathcal{P} = \varnothing$, a valid incumbent $(\check{\bx}, \check{\bw})$ necessarily exists, is
a global optimal solution to the full MILP problem, and its signal component $\check{\bx}$ is a
global optimal solution to the one-bit ML MIMO detection problem. -/
theorem alg2Invariant_empty_optimal {N K : ℕ}
    {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {inc : Option ((Fin K → ℝ) × (Fin N → ℝ))}
    (hInv : Alg2Invariant H r σ ∅ inc) :
    ∃ xStar : Fin K → ℝ, ∃ wStar : Fin N → ℝ,
      inc = some (xStar, wStar) ∧
        IsFullMILPOptimal H r σ xStar wStar ∧
        IsMLOptimal H r σ xStar := by
  rw [alg2Invariant_def] at hInv
  obtain ⟨x0, w0, hOpt0⟩ := exists_isFullMILPOptimal H r σ
  rcases hInv.2.2 x0 w0 (isFullMILPOptimal_iff.mp hOpt0).1 with
    ⟨⟨xStar, wStar⟩, hInc, _⟩ | ⟨node, hMem, _⟩
  · have hFeas : IsFullMILPFeasible H r σ xStar wStar := hInv.2.1 (xStar, wStar) hInc
    have hFullOpt : IsFullMILPOptimal H r σ xStar wStar := by
      refine isFullMILPOptimal_iff.mpr ⟨hFeas, fun x w hFw ↦ ?_⟩
      rcases hInv.2.2 x w hFw with ⟨p, hp, hle⟩ | ⟨node, hMem, _⟩
      · rw [hInc] at hp
        rcases Option.some.inj hp with ⟨rfl, rfl⟩
        exact hle
      · exact False.elim (Finset.notMem_empty node hMem)
    have hMLOpt : IsMLOptimal H r σ xStar :=
      ((isFullMILPOptimal_iff_isMLOptimal H r σ xStar wStar).mp hFullOpt).1
    exact ⟨xStar, wStar, hInc, hFullOpt, hMLOpt⟩
  · exact False.elim (Finset.notMem_empty node hMem)

/-! ### 2. Termination measure, multi-step execution, and end-to-end global convergence -/

/-- Natural-number weight assigned to a single branch node $(\mathcal{F}_+, \mathcal{F}_-, \setS)$:
$$w(\mathcal{F}_+, \mathcal{F}_-, \setS) =
  2 (N \cdot 2^K + 1) \cdot 3^{K - |\mathcal{F}_+ \cup \mathcal{F}_-|}
  + (N \cdot 2^K - |\setS|).$$
This single natural-number weight is strictly positive, strictly decreases when cuts are added
(Case 2.2), and strictly exceeds the sum of the two child weights when branching (Case 3). -/
def branchNodeWeight (N K : ℕ) (node : BranchNode N K) : ℕ :=
  2 * (N * 2 ^ K + 1) * 3 ^ (K - (node.fPos ∪ node.fNeg).card) +
    (N * 2 ^ K - node.activeCuts.card)

/-- Defining formula for `branchNodeWeight`. -/
theorem branchNodeWeight_def (N K : ℕ) (node : BranchNode N K) :
    branchNodeWeight N K node =
      2 * (N * 2 ^ K + 1) * 3 ^ (K - (node.fPos ∪ node.fNeg).card) +
        (N * 2 ^ K - node.activeCuts.card) := by
  rfl

/-- Every branch node has strictly positive weight. -/
theorem branchNodeWeight_pos (N K : ℕ) (node : BranchNode N K) :
    0 < branchNodeWeight N K node := by
  rw [branchNodeWeight_def]
  have h1 : 0 < 3 ^ (K - (node.fPos ∪ node.fNeg).card) := pow_pos (by norm_num) _
  have h2 : 0 < 2 * (N * 2 ^ K + 1) := by positivity
  have h3 : 0 < 2 * (N * 2 ^ K + 1) * 3 ^ (K - (node.fPos ∪ node.fNeg).card) := mul_pos h2 h1
  omega

/-- Global termination measure $\mu(\mathcal{P}) = \sum_{\mathrm{node} \in \mathcal{P}}
w(\mathrm{node})$ for Algorithm 2. -/
def alg2Measure (N K : ℕ) (P : Finset (BranchNode N K)) : ℕ :=
  ∑ node ∈ P, branchNodeWeight N K node

/-- Defining formula for `alg2Measure`. -/
theorem alg2Measure_def (N K : ℕ) (P : Finset (BranchNode N K)) :
    alg2Measure N K P = ∑ node ∈ P, branchNodeWeight N K node := by
  rfl

/-- Single-iteration transition relation for **Algorithm 2**: captures all
four branches (Cases 1, 2.1, 2.2, and 3) for any choice of unprocessed node `node ∈ P`, any LP
optimal solution `(xLP, wLP)`, and any fractional branching variable `j`. -/
inductive Alg2Step {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ) :
    Finset (BranchNode N K) → Option ((Fin K → ℝ) × (Fin N → ℝ)) →
    Finset (BranchNode N K) → Option ((Fin K → ℝ) × (Fin N → ℝ)) → Prop
  | case1 {P : Finset (BranchNode N K)} {node : BranchNode N K}
      {xCheck xLP : Fin K → ℝ} {wCheck wLP : Fin N → ℝ}
      (hNode : node ∈ P)
      (hLP : IsLPRelaxOptimal H r σ node.fPos node.fNeg node.activeCuts xLP wLP)
      (hPrune : epigraphObj wCheck ≤ epigraphObj wLP) :
      Alg2Step H r σ P (some (xCheck, wCheck)) (P.erase node) (some (xCheck, wCheck))
  | case2_1 {P : Finset (BranchNode N K)} {inc : Option ((Fin K → ℝ) × (Fin N → ℝ))}
      {node : BranchNode N K} {xLP : Fin K → ℝ} {wLP : Fin N → ℝ}
      (hNode : node ∈ P)
      (hLP : IsLPRelaxOptimal H r σ node.fPos node.fNeg node.activeCuts xLP wLP)
      (hImprove : ∀ p, inc = some p → epigraphObj wLP < epigraphObj p.2)
      (hxBin : IsSignVec xLP)
      (hGe : ∀ i : Fin N, antennaLoss H r σ i xLP ≤ wLP i) :
      Alg2Step H r σ P inc (P.erase node) (some (xLP, wLP))
  | case2_2 {P : Finset (BranchNode N K)} {inc : Option ((Fin K → ℝ) × (Fin N → ℝ))}
      {node : BranchNode N K} {xLP : Fin K → ℝ} {wLP : Fin N → ℝ}
      (hNode : node ∈ P)
      (hLP : IsLPRelaxOptimal H r σ node.fPos node.fNeg node.activeCuts xLP wLP)
      (hImprove : ∀ p, inc = some p → epigraphObj wLP < epigraphObj p.2)
      (hxBin : IsSignVec xLP)
      (hViol : ∃ i : Fin N, wLP i < antennaLoss H r σ i xLP) :
      Alg2Step H r σ P inc
        (insert ⟨node.fPos, node.fNeg, alg1StepUpdate H r σ node.activeCuts xLP wLP⟩
          (P.erase node))
        inc
  | case3 {P : Finset (BranchNode N K)} {inc : Option ((Fin K → ℝ) × (Fin N → ℝ))}
      {node : BranchNode N K} {xLP : Fin K → ℝ} {wLP : Fin N → ℝ} {j : Fin K}
      (hNode : node ∈ P)
      (hLP : IsLPRelaxOptimal H r σ node.fPos node.fNeg node.activeCuts xLP wLP)
      (hImprove : ∀ p, inc = some p → epigraphObj wLP < epigraphObj p.2)
      (hFracLow : -1 < xLP j) (hFracHigh : xLP j < 1) :
      Alg2Step H r σ P inc
        (insert ⟨insert j node.fPos, node.fNeg, node.activeCuts⟩
          (insert ⟨node.fPos, insert j node.fNeg, node.activeCuts⟩ (P.erase node)))
        inc

private lemma notMem_fPos_fNeg_of_frac {N K : ℕ}
    {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {node : BranchNode N K} {xLP : Fin K → ℝ} {wLP : Fin N → ℝ} {j : Fin K}
    (hLP : IsLPRelaxOptimal H r σ node.fPos node.fNeg node.activeCuts xLP wLP)
    (hFracLow : -1 < xLP j) (hFracHigh : xLP j < 1) :
    j ∉ node.fPos ∧ j ∉ node.fNeg := by
  have hFix := satisfiesBranchFix_iff.mp
    (isLPRelaxFeasible_iff.mp (isLPRelaxOptimal_iff.mp hLP).1).2.1
  exact ⟨fun hj ↦ hFracHigh.ne (hFix.1 j hj), fun hj ↦ hFracLow.ne' (hFix.2 j hj)⟩

/-- Every transition of Algorithm 2 preserves `Alg2Invariant`. -/
theorem Alg2Step.preserves_invariant {N K : ℕ}
    {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {P P' : Finset (BranchNode N K)} {inc inc' : Option ((Fin K → ℝ) × (Fin N → ℝ))}
    (hStep : Alg2Step H r σ P inc P' inc')
    (hInv : Alg2Invariant H r σ P inc) :
    Alg2Invariant H r σ P' inc' := by
  cases hStep with
  | case1 _ hLP hPrune =>
    exact alg2Invariant_case1_prune hInv hLP hPrune
  | case2_1 _ hLP hImprove hxBin hGe =>
    exact alg2Invariant_case2_1_update hInv hLP hxBin hGe
      (fun p hp ↦ (hImprove p hp).le)
  | case2_2 hNode _ _ hxBin _ =>
    exact alg2Invariant_case2_2_tighten _ hInv hNode hxBin
  | case3 hNode hLP _ hFracLow hFracHigh =>
    obtain ⟨hNotPos, hNotNeg⟩ := notMem_fPos_fNeg_of_frac hLP hFracLow hFracHigh
    exact alg2Invariant_case3_branch hInv hNode hNotPos hNotNeg

private lemma sum_insert_le {α : Type*} [DecidableEq α] (s : Finset α) (a : α) (f : α → ℕ) :
    (∑ x ∈ insert a s, f x) ≤ f a + ∑ x ∈ s, f x := by
  by_cases ha : a ∈ s
  · rw [Finset.insert_eq_of_mem ha]
    omega
  · rw [Finset.sum_insert ha]

/-- **Strict Measure Decrease**: every single LP-solve iteration of Algorithm 2 (whether Case 1,
Case 2.1, Case 2.2, or Case 3) strictly decreases `alg2Measure N K P`. -/
theorem Alg2Step.measure_lt {N K : ℕ}
    {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {P P' : Finset (BranchNode N K)} {inc inc' : Option ((Fin K → ℝ) × (Fin N → ℝ))}
    (hStep : Alg2Step H r σ P inc P' inc')
    (hInv : Alg2Invariant H r σ P inc) :
    alg2Measure N K P' < alg2Measure N K P := by
  rw [alg2Invariant_def] at hInv
  rw [alg2Measure_def, alg2Measure_def]
  cases hStep with
  | @case1 node _ _ _ _ hNode _ _ =>
    have hsplit := Finset.add_sum_erase P (branchNodeWeight N K) hNode
    have hpos := branchNodeWeight_pos N K node
    omega
  | @case2_1 _ node _ _ hNode _ _ _ _ =>
    have hsplit := Finset.add_sum_erase P (branchNodeWeight N K) hNode
    have hpos := branchNodeWeight_pos N K node
    omega
  | @case2_2 _ node xLP wLP hNode hLP _ hxBin hViol =>
    have hsplit := Finset.add_sum_erase P (branchNodeWeight N K) hNode
    have hSub : node.activeCuts ⊆ fullCutFinset N K := (hInv.1 node hNode).1
    have hFeas := (isLPRelaxOptimal_iff.mp hLP).1
    have hTight := alg2_case2_2_tighten hSub hFeas hxBin hViol
    let node' : BranchNode N K :=
      ⟨node.fPos, node.fNeg, alg1StepUpdate H r σ node.activeCuts xLP wLP⟩
    have hWlt : branchNodeWeight N K node' < branchNodeWeight N K node := by
      rw [branchNodeWeight_def, branchNodeWeight_def]
      have h1 : node.activeCuts.card < node'.activeCuts.card := hTight.1
      have h2 : node'.activeCuts.card ≤ N * 2 ^ K := hTight.2.1
      change 2 * (N * 2 ^ K + 1) * 3 ^ (K - (node.fPos ∪ node.fNeg).card) +
          (N * 2 ^ K - node'.activeCuts.card) <
        2 * (N * 2 ^ K + 1) * 3 ^ (K - (node.fPos ∪ node.fNeg).card) +
          (N * 2 ^ K - node.activeCuts.card)
      omega
    have hins := sum_insert_le (P.erase node) node' (branchNodeWeight N K)
    change (∑ x ∈ insert node' (P.erase node), branchNodeWeight N K x) < _
    omega
  | @case3 _ node xLP wLP j hNode hLP _ hFracLow hFracHigh =>
    have hsplit := Finset.add_sum_erase P (branchNodeWeight N K) hNode
    obtain ⟨hNotPos, hNotNeg⟩ := notMem_fPos_fNeg_of_frac hLP hFracLow hFracHigh
    have hDisj : Disjoint node.fPos node.fNeg := (hInv.1 node hNode).2.1
    have hCard := alg2_case3_fixed_card_strict_increase hDisj hNotPos hNotNeg
    let childPos : BranchNode N K := ⟨insert j node.fPos, node.fNeg, node.activeCuts⟩
    let childNeg : BranchNode N K := ⟨node.fPos, insert j node.fNeg, node.activeCuts⟩
    set d : ℕ := K - (node.fPos ∪ node.fNeg).card
    have hdPos : 1 ≤ d := by
      have : (node.fPos ∪ node.fNeg).card + 1 ≤ K := by
        rw [← hCard.2.2.1]; exact hCard.2.2.2.2.1
      omega
    have hdChildPos : K - (childPos.fPos ∪ childPos.fNeg).card = d - 1 := by
      change K - (insert j node.fPos ∪ node.fNeg).card = d - 1
      rw [hCard.2.2.1]; omega
    have hdChildNeg : K - (childNeg.fPos ∪ childNeg.fNeg).card = d - 1 := by
      change K - (node.fPos ∪ insert j node.fNeg).card = d - 1
      rw [hCard.2.2.2.1]; omega
    have hPow : 3 ^ d = 3 * 3 ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    have hPowPos : 1 ≤ 3 ^ (d - 1) := Nat.one_le_pow _ _ (by norm_num)
    set B : ℕ := N * 2 ^ K + 1
    set c : ℕ := N * 2 ^ K - node.activeCuts.card
    have hcLe : c < B := by omega
    have hWChildPos : branchNodeWeight N K childPos = 2 * B * 3 ^ (d - 1) + c := by
      rw [branchNodeWeight_def, hdChildPos]
    have hWChildNeg : branchNodeWeight N K childNeg = 2 * B * 3 ^ (d - 1) + c := by
      rw [branchNodeWeight_def, hdChildNeg]
    have hWNode : branchNodeWeight N K node = 6 * B * 3 ^ (d - 1) + c := by
      rw [branchNodeWeight_def]
      change 2 * B * 3 ^ d + c = 6 * B * 3 ^ (d - 1) + c
      rw [hPow]
      ring
    have hTwoB : 2 * B ≤ 2 * B * 3 ^ (d - 1) := Nat.le_mul_of_pos_right _ hPowPos
    have h6 : 6 * B * 3 ^ (d - 1) = 3 * (2 * B * 3 ^ (d - 1)) := by ring
    have hChildrenLt : branchNodeWeight N K childPos + branchNodeWeight N K childNeg <
        branchNodeWeight N K node := by
      rw [hWChildPos, hWChildNeg, hWNode, h6]
      omega
    have hins1 := sum_insert_le (insert childNeg (P.erase node)) childPos (branchNodeWeight N K)
    have hins2 := sum_insert_le (P.erase node) childNeg (branchNodeWeight N K)
    change (∑ x ∈ insert childPos (insert childNeg (P.erase node)), branchNodeWeight N K x) < _
    omega

/-- Multi-step execution relation for **Algorithm 2**:
`Alg2Run H r σ P inc k xStar wStar` holds if starting from active pool $\mathcal{P}$ and incumbent
`inc`, Algorithm 2 performs $k$ LP-solve iterations (`Alg2Step`) to reach
$\mathcal{P} = \varnothing$ with final incumbent $(\bx^\star, \bw^\star)$. -/
inductive Alg2Run {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ) :
    Finset (BranchNode N K) → Option ((Fin K → ℝ) × (Fin N → ℝ)) →
    ℕ → (Fin K → ℝ) → (Fin N → ℝ) → Prop
  | stop {xStar : Fin K → ℝ} {wStar : Fin N → ℝ} :
      Alg2Run H r σ ∅ (some (xStar, wStar)) 0 xStar wStar
  | step {P P' : Finset (BranchNode N K)} {inc inc' : Option ((Fin K → ℝ) × (Fin N → ℝ))}
      {k : ℕ} {xStar : Fin K → ℝ} {wStar : Fin N → ℝ}
      (hStep : Alg2Step H r σ P inc P' inc')
      (hNext : Alg2Run H r σ P' inc' k xStar wStar) :
      Alg2Run H r σ P inc (k + 1) xStar wStar

/-- **Global Optimality of Algorithm 2**: every terminating execution of Algorithm 2 from an
invariant state outputs an exact global optimal solution $(\bx^\star, \bw^\star)$ to the full MILP
problem `\eqref{eq:ML3}` and a global optimal solution $\bx^\star$ to the one-bit ML detection
problem `\eqref{eq:ML}`. -/
theorem Alg2Run.optimal {N K : ℕ}
    {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {P : Finset (BranchNode N K)} {inc : Option ((Fin K → ℝ) × (Fin N → ℝ))}
    {k : ℕ} {xStar : Fin K → ℝ} {wStar : Fin N → ℝ}
    (hRun : Alg2Run H r σ P inc k xStar wStar)
    (hInv : Alg2Invariant H r σ P inc) :
    IsFullMILPOptimal H r σ xStar wStar ∧ IsMLOptimal H r σ xStar := by
  induction hRun with
  | stop =>
    obtain ⟨x', w', hInc, hFull, hML⟩ := alg2Invariant_empty_optimal hInv
    rcases Option.some.inj hInc with ⟨rfl, rfl⟩
    exact ⟨hFull, hML⟩
  | step hStep _ ih =>
    exact ih (hStep.preserves_invariant hInv)

/-- **Finite-Iteration Bound for Algorithm 2**: every execution from an invariant state performs
at most `alg2Measure N K P` LP-solve iterations. -/
theorem Alg2Run.steps_le {N K : ℕ}
    {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {P : Finset (BranchNode N K)} {inc : Option ((Fin K → ℝ) × (Fin N → ℝ))}
    {k : ℕ} {xStar : Fin K → ℝ} {wStar : Fin N → ℝ}
    (hRun : Alg2Run H r σ P inc k xStar wStar)
    (hInv : Alg2Invariant H r σ P inc) :
    k ≤ alg2Measure N K P := by
  induction hRun with
  | stop => exact Nat.zero_le _
  | step hStep _ ih =>
    have hlt := hStep.measure_lt hInv
    have hk := ih (hStep.preserves_invariant hInv)
    omega

private lemma exists_alg2Run_aux {N K : ℕ}
    (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ) :
    ∀ m : ℕ, ∀ (P : Finset (BranchNode N K))
      (inc : Option ((Fin K → ℝ) × (Fin N → ℝ))),
      Alg2Invariant H r σ P inc → alg2Measure N K P ≤ m →
      ∃ k xStar wStar, Alg2Run H r σ P inc k xStar wStar := by
  intro m
  induction m with
  | zero =>
    intro P inc hInv hm
    have hPempty : P = ∅ := by
      by_contra hNe
      obtain ⟨node, hNode⟩ := Finset.nonempty_iff_ne_empty.mpr hNe
      have hsplit := Finset.add_sum_erase P (branchNodeWeight N K) hNode
      have hpos := branchNodeWeight_pos N K node
      rw [alg2Measure_def] at hm
      omega
    subst hPempty
    obtain ⟨xStar, wStar, hInc, _, _⟩ := alg2Invariant_empty_optimal hInv
    subst hInc
    exact ⟨0, xStar, wStar, Alg2Run.stop⟩
  | succ m ih =>
    intro P inc hInv hm
    by_cases hPempty : P = ∅
    · subst hPempty
      obtain ⟨xStar, wStar, hInc, _, _⟩ := alg2Invariant_empty_optimal hInv
      subst hInc
      exact ⟨0, xStar, wStar, Alg2Run.stop⟩
    · obtain ⟨node, hNode⟩ := Finset.nonempty_iff_ne_empty.mpr hPempty
      have hInv' := (alg2Invariant_def H r σ P inc).mp hInv
      have hNodeInv := hInv'.1 node hNode
      obtain ⟨xLP, wLP, hLP⟩ :=
        exists_isLPRelaxOptimal_of_coversAllAntennas H r σ hNodeInv.2.1 hNodeInv.2.2
      by_cases hPrune : ∃ p, inc = some p ∧ epigraphObj p.2 ≤ epigraphObj wLP
      · rcases hPrune with ⟨⟨xCheck, wCheck⟩, rfl, hBound⟩
        have hStep : Alg2Step H r σ P (some (xCheck, wCheck)) (P.erase node)
            (some (xCheck, wCheck)) := Alg2Step.case1 hNode hLP hBound
        have hlt := hStep.measure_lt hInv
        obtain ⟨k, xStar, wStar, hNext⟩ :=
          ih _ _ (hStep.preserves_invariant hInv) (Nat.le_of_lt_succ (lt_of_lt_of_le hlt hm))
        exact ⟨k + 1, xStar, wStar, Alg2Run.step hStep hNext⟩
      · have hImprove : ∀ p, inc = some p → epigraphObj wLP < epigraphObj p.2 := by
          intro p hp
          by_contra hNotLt
          exact hPrune ⟨p, hp, le_of_not_gt hNotLt⟩
        by_cases hxBin : IsSignVec xLP
        · by_cases hAll : ∀ i : Fin N, antennaLoss H r σ i xLP ≤ wLP i
          · have hStep := Alg2Step.case2_1 hNode hLP hImprove hxBin hAll
            have hlt := hStep.measure_lt hInv
            obtain ⟨k, xStar, wStar, hNext⟩ :=
              ih _ _ (hStep.preserves_invariant hInv) (Nat.le_of_lt_succ (lt_of_lt_of_le hlt hm))
            exact ⟨k + 1, xStar, wStar, Alg2Run.step hStep hNext⟩
          · push Not at hAll
            have hStep := Alg2Step.case2_2 hNode hLP hImprove hxBin hAll
            have hlt := hStep.measure_lt hInv
            obtain ⟨k, xStar, wStar, hNext⟩ :=
              ih _ _ (hStep.preserves_invariant hInv) (Nat.le_of_lt_succ (lt_of_lt_of_le hlt hm))
            exact ⟨k + 1, xStar, wStar, Alg2Run.step hStep hNext⟩
        · obtain ⟨j, hLow, hHigh, _, _⟩ :=
            alg2_case3_exists_fractional_index (isLPRelaxOptimal_iff.mp hLP).1 hxBin
          have hStep := Alg2Step.case3 hNode hLP hImprove hLow hHigh
          have hlt := hStep.measure_lt hInv
          obtain ⟨k, xStar, wStar, hNext⟩ :=
            ih _ _ (hStep.preserves_invariant hInv) (Nat.le_of_lt_succ (lt_of_lt_of_le hlt hm))
          exact ⟨k + 1, xStar, wStar, Alg2Run.step hStep hNext⟩

/-- **End-to-End Finite Termination and Exact Global Convergence of Algorithm 2 (GOBMD)**:
starting from $\mathcal{P} = \{(\varnothing, \varnothing, \setS_0)\}$ and $U = +\infty$ for any
initial cut subset $\setS_0 \subseteq \setC$ covering all $N$ antennas, Algorithm 2 terminates in
at most `alg2Measure N K {⟨∅, ∅, S₀⟩}` LP-solve iterations and outputs an exact global optimal
solution $(\bx^\star, \bw^\star)$ to `\eqref{eq:ML3}` and `\eqref{eq:ML}`. -/
theorem exists_alg2Run {N K : ℕ}
    (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    {S₀ : Finset (Fin N × (Fin K → ℝ))}
    (hS₀ : S₀ ⊆ fullCutFinset N K) (hCov : CoversAllAntennas S₀) :
    ∃ k : ℕ, ∃ xStar : Fin K → ℝ, ∃ wStar : Fin N → ℝ,
      k ≤ alg2Measure N K {⟨∅, ∅, S₀⟩} ∧
        Alg2Run H r σ {⟨∅, ∅, S₀⟩} none k xStar wStar ∧
        IsFullMILPOptimal H r σ xStar wStar ∧
        IsMLOptimal H r σ xStar := by
  have hInit := alg2Invariant_init H r σ hS₀ hCov
  obtain ⟨k, xStar, wStar, hRun⟩ :=
    exists_alg2Run_aux H r σ _ _ none hInit le_rfl
  have hOpt := hRun.optimal hInit
  exact ⟨k, xStar, wStar, hRun.steps_le hInit, hRun, hOpt.1, hOpt.2⟩

/-! ### 3. Section IV zero-forcing initialization on canonical `Matrix.pinv` and verification -/

/-- Initial active cut subset $\setS_0(\hat{\bx}) = \{(i, \hat{\bx}) \mid i \in \{1,\ldots,N\}\}$
generated from a single initial binary estimate $\hat{\bx} \in \{-1, 1\}^K$. -/
def initCutFinset (N : ℕ) {K : ℕ} (xHat : Fin K → ℝ) : Finset (Fin N × (Fin K → ℝ)) :=
  Finset.univ.map ⟨fun i : Fin N ↦ (i, xHat), fun _ _ h ↦ (Prod.mk.inj h).1⟩

/-- Defining formula for `initCutFinset`. -/
theorem initCutFinset_def (N : ℕ) {K : ℕ} (xHat : Fin K → ℝ) :
    initCutFinset N xHat =
      Finset.univ.map ⟨fun i : Fin N ↦ (i, xHat), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
  rfl

@[simp, grind =]
theorem mem_initCutFinset_iff {N K : ℕ} {xHat : Fin K → ℝ} {c : Fin N × (Fin K → ℝ)} :
    c ∈ initCutFinset N xHat ↔ c.2 = xHat := by
  rcases c with ⟨i, x⟩
  rw [initCutFinset_def, Finset.mem_map]
  constructor
  · rintro ⟨j, _, heq⟩
    have hpair : (j, xHat) = (i, x) := heq
    exact (Prod.mk.inj hpair).2.symm
  · rintro (rfl : x = xHat)
    exact ⟨i, Finset.mem_univ i, rfl⟩

@[simp, grind =]
theorem card_initCutFinset (N : ℕ) {K : ℕ} (xHat : Fin K → ℝ) :
    (initCutFinset N xHat).card = N := by
  simp [initCutFinset_def]

/-- For every $\hat{\bx} \in \{-1, 1\}^K$, `initCutFinset N xHat` is a subset of $\setC$ that covers
all $N$ antennas. -/
theorem initCutFinset_subset_and_covers {N K : ℕ} {xHat : Fin K → ℝ} (hxHat : IsSignVec xHat) :
    initCutFinset N xHat ⊆ fullCutFinset N K ∧ CoversAllAntennas (initCutFinset N xHat) := by
  refine ⟨fun c hc ↦ ?_, coversAllAntennas_iff.mpr fun i ↦ ⟨xHat, mem_initCutFinset_iff.mpr rfl⟩⟩
  rw [mem_fullCutFinset_iff, mem_initCutFinset_iff.mp hc]
  exact hxHat

/-- The ratio $|\setS_0| / |\setC|$ for a single-point initialization $\setS_0(\hat{\bx})$ equals
$2^{-K}$ whenever $N > 0$, decreasing exponentially with the user dimension $K$. -/
theorem initCutFinset_card_div_fullCutFinset_card {N K : ℕ} (hN : N ≠ 0) (xHat : Fin K → ℝ) :
    ((initCutFinset N xHat).card : ℝ) / ((fullCutFinset N K).card : ℝ) = (1 / 2 : ℝ) ^ K := by
  have hNreal : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [card_initCutFinset, card_fullCutFinset, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← div_div, div_self hNreal, one_div_pow]

/-- Zero-forcing (ZF) binary initializer $\hat{\bx}_{\sf ZF} = \mathrm{sgn}(\bH^\dag \br)$
(Section IV, line 627), defined directly from the canonical Moore-Penrose pseudoinverse
`Matrix.pinv` of the channel matrix $\bH \in \mathbb{R}^{N \times K}$. -/
def zfInitVec {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) : Fin K → ℝ :=
  vecSgn (H.pinv.mulVec r)

/-- Defining formula for `zfInitVec`. -/
theorem zfInitVec_def {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) :
    zfInitVec H r = vecSgn (H.pinv.mulVec r) := by
  rfl

/-- The zero-forcing initializer $\hat{\bx}_{\sf ZF} = \mathrm{sgn}(\bH^\dag \br)$ always belongs to
$\{-1, 1\}^K$. -/
theorem zfInitVec_isSignVec {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) :
    IsSignVec (zfInitVec H r) := by
  rw [zfInitVec_def]
  exact vecSgn_isSignVec (H.pinv.mulVec r)

/-- For the identity channel $\bH = \bI_K$ and any sign vector $\br \in \{-1, 1\}^K$, the
zero-forcing initializer recovers $\br$ directly: $\mathrm{sgn}(\bI_K^\dag \br) = \br$. -/
theorem zfInitVec_one {K : ℕ} {r : Fin K → ℝ} (hr : IsSignVec r) :
    zfInitVec (1 : Matrix (Fin K) (Fin K) ℝ) r = r := by
  rw [zfInitVec_def, Matrix.pinv_one, Matrix.one_mulVec]
  exact hr.vecSgn_eq

/-- **End-to-End Global Optimality of GOBMD from Zero-Forcing Initialization**: initializing
Algorithm 2 with $\setS_0 = \{(i, \mathrm{sgn}(\bH^\dag \br)) \mid i = 1,\dots,N\}$ (Section IV)
guarantees finite termination and exact global ML and MILP optimality for every channel $\bH$,
observation $\br$, and noise level $\sigma$. -/
theorem exists_alg2Run_from_zfInit {N K : ℕ}
    (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ) :
    let S₀ := initCutFinset N (zfInitVec H r)
    ∃ k : ℕ, ∃ xStar : Fin K → ℝ, ∃ wStar : Fin N → ℝ,
      k ≤ alg2Measure N K {⟨∅, ∅, S₀⟩} ∧
        Alg2Run H r σ {⟨∅, ∅, S₀⟩} none k xStar wStar ∧
        IsFullMILPOptimal H r σ xStar wStar ∧
        IsMLOptimal H r σ xStar := by
  intro S₀
  have hInit := initCutFinset_subset_and_covers (N := N) (zfInitVec_isSignVec H r)
  exact exists_alg2Run H r σ hInit.1 hInit.2

/-- Concrete intended-domain $2 \times 2$ orthogonal real MIMO channel $\bH = \bI_2$ (arising from
the complex single-user QPSK channel $\tilde{\bH} = [1]$ under `Matrix.realify`) with received
one-bit vector $\br = (1, -1)^\top$ and noise standard deviation $\sigma = 1 > 0$:
1. $\br \in \{-1, 1\}^2$ and $\hat{\bx}_{\sf ZF} = \mathrm{sgn}(\bH^\dag \br) = \bx^\star$.
2. $\bx^\star = (1, -1)^\top$ is the unique global optimal solution of `\eqref{eq:ML}`, and
   $(\bx^\star, \bw^\star)$ with $w_i^\star = g_i(\bx^\star)$ is globally optimal for both
   `\eqref{eq:ML2}` and `\eqref{eq:ML3}`.
3. Algorithm 2 initialized from $\setS_0(\hat{\bx}_{\sf ZF})$ terminates and recovers
   $\bx^\star$. -/
theorem intendedDomain_unique_isMLOptimal :
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let r : Fin 2 → ℝ := ![1, -1]
    let xStar : Fin 2 → ℝ := ![1, -1]
    let wStar : Fin 2 → ℝ := fun i ↦ antennaLoss H r 1 i xStar
    IsSignVec r ∧
      zfInitVec H r = xStar ∧
      IsMLOptimal H r 1 xStar ∧
      IsEpigraphOptimal H r 1 xStar wStar ∧
      IsFullMILPOptimal H r 1 xStar wStar ∧
      (∀ x : Fin 2 → ℝ, IsSignVec x → x ≠ xStar →
        mlObjective H r 1 xStar < mlObjective H r 1 x) ∧
      ∃ k : ℕ, Alg2Run H r 1 {⟨∅, ∅, initCutFinset 2 (zfInitVec H r)⟩} none k xStar wStar := by
  intro H r xStar wStar
  have hrSign : IsSignVec r := isSignVec_iff.mpr fun i ↦ by
    fin_cases i <;> simp [r]
  have hxStarSign : IsSignVec xStar := hrSign
  have hZf : zfInitVec H r = xStar := zfInitVec_one hrSign
  have hRow : ∀ (i : Fin 2) (x : Fin 2 → ℝ), H i ⬝ᵥ x = x i := by
    intro i x
    rw [dotProduct, Fin.sum_univ_two]
    fin_cases i <;> simp [H]
  have hTermLe : ∀ (i : Fin 2) (x : Fin 2 → ℝ),
      IsSignVec x → antennaLoss H r 1 i xStar ≤ antennaLoss H r 1 i x := by
    intro i x hx
    rw [antennaLoss_def, antennaLoss_def, hRow i xStar, hRow i x, div_one, div_one]
    have hProdStar : r i * xStar i = 1 := by
      rcases isSignVec_iff.mp hrSign i with hr | hr <;>
        change r i * r i = 1 <;> rw [hr] <;> norm_num
    have hProdLe : r i * x i ≤ 1 := by
      rcases isSignVec_iff.mp hrSign i with hr | hr <;>
        rcases isSignVec_iff.mp hx i with hxi | hxi <;> rw [hr, hxi] <;> norm_num
    rw [hProdStar]
    exact strictAnti_negLogStdNormalCDF.antitone hProdLe
  have hTermLt : ∀ (i : Fin 2) (x : Fin 2 → ℝ),
      IsSignVec x → x i ≠ xStar i → antennaLoss H r 1 i xStar < antennaLoss H r 1 i x := by
    intro i x hx hne
    rw [antennaLoss_def, antennaLoss_def, hRow i xStar, hRow i x, div_one, div_one]
    have hProdStar : r i * xStar i = 1 := by
      rcases isSignVec_iff.mp hrSign i with hr | hr <;>
        change r i * r i = 1 <;> rw [hr] <;> norm_num
    have hProdLt : r i * x i < 1 := by
      have hne' : x i ≠ r i := hne
      rcases isSignVec_iff.mp hrSign i with hr | hr <;>
        rcases isSignVec_iff.mp hx i with hxi | hxi
      · exact False.elim (hne' (hxi.trans hr.symm))
      · rw [hr, hxi]; norm_num
      · rw [hr, hxi]; norm_num
      · exact False.elim (hne' (hxi.trans hr.symm))
    rw [hProdStar]
    exact strictAnti_negLogStdNormalCDF hProdLt
  have hStrict : ∀ x : Fin 2 → ℝ, IsSignVec x → x ≠ xStar →
      mlObjective H r 1 xStar < mlObjective H r 1 x := by
    intro x hx hne
    have hEx : ∃ i : Fin 2, x i ≠ xStar i := by
      by_contra hAll
      push Not at hAll
      exact hne (funext hAll)
    obtain ⟨i, hi⟩ := hEx
    rw [mlObjective_def, mlObjective_def]
    exact Finset.sum_lt_sum (fun j _ ↦ hTermLe j x hx) ⟨i, Finset.mem_univ i, hTermLt i x hx hi⟩
  have hML : IsMLOptimal H r 1 xStar := by
    refine isMLOptimal_iff.mpr ⟨hxStarSign, fun x hx ↦ ?_⟩
    by_cases hEq : x = xStar
    · subst hEq; exact le_rfl
    · exact (hStrict x hx hEq).le
  have hEpi : IsEpigraphOptimal H r 1 xStar wStar :=
    (isEpigraphOptimal_iff_isMLOptimal H r 1 xStar wStar).mpr ⟨hML, fun _ ↦ rfl⟩
  have hMILP : IsFullMILPOptimal H r 1 xStar wStar :=
    (isFullMILPOptimal_iff_isMLOptimal H r 1 xStar wStar).mpr ⟨hML, fun _ ↦ rfl⟩
  have hAlg2 : ∃ k : ℕ,
      Alg2Run H r 1 {⟨∅, ∅, initCutFinset 2 (zfInitVec H r)⟩} none k xStar wStar := by
    obtain ⟨k, xOut, wOut, _, hRun, hOutMILP, hOutML⟩ := exists_alg2Run_from_zfInit H r 1
    have hxEq : xOut = xStar := by
      by_contra hne
      have hLt := hStrict xOut (isMLOptimal_iff.mp hOutML).1 hne
      have hEqVal := hOutML.mlObjective_eq hML
      linarith
    subst hxEq
    have hwEq : wOut = wStar := by
      funext i
      exact ((isFullMILPOptimal_iff_isMLOptimal H r 1 xStar wOut).mp hOutMILP).2 i
    subst hwEq
    exact ⟨k, hRun⟩
  exact ⟨hrSign, hZf, hML, hEpi, hMILP, hStrict, hAlg2⟩

end Papers.arxiv_2306_15167

end
