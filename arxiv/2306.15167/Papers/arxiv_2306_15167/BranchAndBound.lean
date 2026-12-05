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

public import Papers.arxiv_2306_15167.IncrementalFramework

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Branch Subproblems, LP Relaxations, and Case Analysis for Algorithm 2

This module formalizes Section III-C.1 and the four-case step analysis of Section III-C.2 of
`arXiv:2306.15167v1`, covering:
- Branch-fixed subproblems defined by disjoint coordinate sets $(\mathcal{F}_+, \mathcal{F}_-)
  \subseteq \{1,\dots,K\}$ and their continuous linear programming (LP) relaxations over
  $[-1, 1]^K$ and active cut sets $\setS \subseteq \setC$.
- Lower-bound validity of the LP relaxation for each branch subproblem (`lpRelax_lower_bound`).
- Exact solvability characterization of the LP relaxation (`exists_isLPRelaxOptimal_iff`): an LP
  optimal solution exists if and only if $\mathcal{F}_+ \cap \mathcal{F}_- = \varnothing$ and
  $\setS$ covers all $N$ antennas (`CoversAllAntennas S`), proved via compactness of the
  branch-fixed hypercube and continuity of the piecewise-affine cut envelope, together with an
  unboundedness counterexample for $\setS = \varnothing$.
- Soundness and progress guarantees for Cases (1), (2.1), (2.2), and (3) of Algorithm 2 (GOBMD).

## Main declarations

- `Papers.arxiv_2306_15167.SatisfiesBranchFix`, `Papers.arxiv_2306_15167.IsBoxVec`,
  `Papers.arxiv_2306_15167.IsSubproblemFeasible`,
  `Papers.arxiv_2306_15167.IsSubproblemOptimal`,
  `Papers.arxiv_2306_15167.IsLPRelaxFeasible`,
  `Papers.arxiv_2306_15167.IsLPRelaxOptimal`,
  `Papers.arxiv_2306_15167.lpRelax_lower_bound`:
  branch subproblems, continuous LP relaxations, and the LP lower-bound theorem.
- `Papers.arxiv_2306_15167.exists_isLPRelaxOptimal_of_coversAllAntennas`,
  `Papers.arxiv_2306_15167.not_exists_isLPRelaxOptimal_of_not_coversAllAntennas`,
  `Papers.arxiv_2306_15167.exists_isLPRelaxOptimal_iff`,
  `Papers.arxiv_2306_15167.counterexample_lpRelax_unbounded_empty`:
  necessary and sufficient solvability characterization of the LP relaxation `\eqref{eq:rel2}`.
- `Papers.arxiv_2306_15167.alg2_case1_prune_sound`,
  `Papers.arxiv_2306_15167.alg2_case2_1_subproblem_optimal`,
  `Papers.arxiv_2306_15167.alg2_case2_2_tighten`,
  `Papers.arxiv_2306_15167.alg2_case3_exists_fractional_index`,
  `Papers.arxiv_2306_15167.alg2_case3_branch_partition`,
  `Papers.arxiv_2306_15167.alg2_case3_fixed_card_strict_increase`,
  `Papers.arxiv_2306_15167.BranchNode`:
  case-by-case soundness, progress guarantees, and branch-tree node representation.

## Source correspondence

- `OneBitMIMO_SPAWC_revision.tex` (`arXiv:2306.15167v1`):
  - `\label{eq:ML3r}`, `\label{eq:bin}` (lines 500–509):
    `SatisfiesBranchFix`, `IsSubproblemFeasible`, `IsSubproblemOptimal`,
    `isSubproblemFeasible_empty_iff`, `isSubproblemOptimal_empty_iff`.
  - `\label{eq:rel2}`, `\label{eq:cont}` (lines 510–538):
    `IsBoxVec`, `IsLPRelaxFeasible`, `IsLPRelaxOptimal`,
    `IsSubproblemFeasible.isLPRelaxFeasible`, `lpRelax_lower_bound`,
    `exists_isLPRelaxOptimal_iff`.
  - Section III-C.2 Cases (1)–(3) (lines 541–563): `alg2_case1_prune_sound`,
    `alg2_case2_1_subproblem_optimal`, `alg2_case2_2_tighten`,
    `alg2_case3_exists_fractional_index`, `alg2_case3_branch_partition`,
    `alg2_case3_fixed_card_strict_increase`, `BranchNode`.

## Formalization Notes

- `OneBitMIMO_SPAWC_revision.tex` (line 500, `arXiv:2306.15167v1`): the prose writes
  $\mathcal{F}_+, \mathcal{F}_- \subseteq \{1, 2, \dots, N\}$ by a typographical index-set slip,
  whereas $x_j$ is indexed by $j \in \{1, 2, \dots, K\}$ (`Fin K`).
- `OneBitMIMO_SPAWC_revision.tex` (lines 519, 546, and 569, `arXiv:2306.15167v1`): the LP
  relaxation `\eqref{eq:rel2}` admits an optimal solution if and only if
  $\mathcal{F}_+ \cap \mathcal{F}_- = \varnothing$ and $\setS$ covers every antenna
  (`exists_isLPRelaxOptimal_iff`, `counterexample_lpRelax_unbounded_empty`). See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal Matrix

namespace Papers.arxiv_2306_15167

/-! ### 1. Branch subproblems and their continuous LP relaxations -/

/-- Branch-fixing constraint requiring $x_j = 1$ for all $j \in \mathcal{F}_+$ and $x_j = -1$ for
all $j \in \mathcal{F}_-$. -/
def SatisfiesBranchFix {K : ℕ} (Fpos Fneg : Finset (Fin K)) (x : Fin K → ℝ) : Prop :=
  (∀ j ∈ Fpos, x j = 1) ∧ (∀ j ∈ Fneg, x j = -1)

/-- Defining formula for `SatisfiesBranchFix`. -/
theorem satisfiesBranchFix_def {K : ℕ} (Fpos Fneg : Finset (Fin K)) (x : Fin K → ℝ) :
    SatisfiesBranchFix Fpos Fneg x =
      ((∀ j ∈ Fpos, x j = 1) ∧ (∀ j ∈ Fneg, x j = -1)) := by
  rfl

@[simp, grind =]
theorem satisfiesBranchFix_iff {K : ℕ} {Fpos Fneg : Finset (Fin K)} {x : Fin K → ℝ} :
    SatisfiesBranchFix Fpos Fneg x ↔
      (∀ j ∈ Fpos, x j = 1) ∧ (∀ j ∈ Fneg, x j = -1) := by
  rfl

/-- At the root branch $(\varnothing, \varnothing)$, every vector satisfies the branch-fixing
constraints vacuously. -/
theorem satisfiesBranchFix_empty {K : ℕ} (x : Fin K → ℝ) :
    SatisfiesBranchFix ∅ ∅ x :=
  satisfiesBranchFix_iff.mpr
    ⟨fun _ h ↦ False.elim (Finset.notMem_empty _ h),
      fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩

/-- If any vector satisfies the branch-fixing constraints for $(\mathcal{F}_+, \mathcal{F}_-)$,
then $\mathcal{F}_+$ and $\mathcal{F}_-$ must be disjoint. -/
theorem SatisfiesBranchFix.disjoint {K : ℕ} {Fpos Fneg : Finset (Fin K)} {x : Fin K → ℝ}
    (h : SatisfiesBranchFix Fpos Fneg x) :
    Disjoint Fpos Fneg := by
  rcases satisfiesBranchFix_iff.mp h with ⟨hPos, hNeg⟩
  rw [Finset.disjoint_left]
  intro j hjPos hjNeg
  have h1 : x j = 1 := hPos j hjPos
  have h2 : x j = -1 := hNeg j hjNeg
  linarith

/-- For any binary vector $\bx \in \{-1, 1\}^K$ satisfying $(\mathcal{F}_+, \mathcal{F}_-)$ and any
coordinate $j$, $\bx$ satisfies either $(\mathcal{F}_+ \cup \{j\}, \mathcal{F}_-)$ or
$(\mathcal{F}_+, \mathcal{F}_- \cup \{j\})$. -/
theorem satisfiesBranchFix_insert_or {K : ℕ} {Fpos Fneg : Finset (Fin K)} {x : Fin K → ℝ}
    (hx : IsSignVec x) (j : Fin K) :
    SatisfiesBranchFix Fpos Fneg x ↔
      SatisfiesBranchFix (insert j Fpos) Fneg x ∨ SatisfiesBranchFix Fpos (insert j Fneg) x := by
  constructor
  · intro hFix
    rcases satisfiesBranchFix_iff.mp hFix with ⟨hPos, hNeg⟩
    rcases isSignVec_iff.mp hx j with hneg | hpos
    · right
      refine satisfiesBranchFix_iff.mpr ⟨hPos, fun k hk ↦ ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact hneg
      · exact hNeg k hk'
    · left
      refine satisfiesBranchFix_iff.mpr ⟨fun k hk ↦ ?_, hNeg⟩
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact hpos
      · exact hPos k hk'
  · rintro (hLeft | hRight)
    · rcases satisfiesBranchFix_iff.mp hLeft with ⟨hPos, hNeg⟩
      exact satisfiesBranchFix_iff.mpr
        ⟨fun k hk ↦ hPos k (Finset.mem_insert_of_mem hk), hNeg⟩
    · rcases satisfiesBranchFix_iff.mp hRight with ⟨hPos, hNeg⟩
      exact satisfiesBranchFix_iff.mpr
        ⟨hPos, fun k hk ↦ hNeg k (Finset.mem_insert_of_mem hk)⟩

/-- Continuous box constraint $\bx \in [-1, 1]^K$. -/
def IsBoxVec {K : ℕ} (x : Fin K → ℝ) : Prop :=
  ∀ j : Fin K, -1 ≤ x j ∧ x j ≤ 1

/-- Defining formula for `IsBoxVec`. -/
theorem isBoxVec_def {K : ℕ} (x : Fin K → ℝ) :
    IsBoxVec x = ∀ j : Fin K, -1 ≤ x j ∧ x j ≤ 1 := by
  rfl

@[simp, grind =]
theorem isBoxVec_iff {K : ℕ} {x : Fin K → ℝ} :
    IsBoxVec x ↔ ∀ j : Fin K, -1 ≤ x j ∧ x j ≤ 1 := by
  rfl

/-- Every binary sign vector $\bx \in \{-1, 1\}^K$ lies in the continuous hypercube $[-1, 1]^K$. -/
theorem IsSignVec.isBoxVec {K : ℕ} {x : Fin K → ℝ} (hx : IsSignVec x) : IsBoxVec x :=
  isBoxVec_iff.mpr fun j ↦ hx.mem_Icc j

/-- Feasibility predicate for the branch subproblem `\eqref{eq:ML3r}` at
$(\mathcal{F}_+, \mathcal{F}_-)$: $(\bx, \bw)$ is feasible for the full MILP problem and $\bx$
satisfies the branch-fixing constraints $x_j = 1$ ($j \in \mathcal{F}_+$) and $x_j = -1$
($j \in \mathcal{F}_-$). -/
def IsSubproblemFeasible {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (Fpos Fneg : Finset (Fin K)) (x : Fin K → ℝ) (w : Fin N → ℝ) : Prop :=
  IsFullMILPFeasible H r σ x w ∧ SatisfiesBranchFix Fpos Fneg x

/-- Defining formula for `IsSubproblemFeasible`. -/
theorem isSubproblemFeasible_def {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (Fpos Fneg : Finset (Fin K)) (x : Fin K → ℝ) (w : Fin N → ℝ) :
    IsSubproblemFeasible H r σ Fpos Fneg x w =
      (IsFullMILPFeasible H r σ x w ∧ SatisfiesBranchFix Fpos Fneg x) := by
  rfl

@[simp, grind =]
theorem isSubproblemFeasible_iff {N K : ℕ} {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {Fpos Fneg : Finset (Fin K)} {x : Fin K → ℝ} {w : Fin N → ℝ} :
    IsSubproblemFeasible H r σ Fpos Fneg x w ↔
      IsFullMILPFeasible H r σ x w ∧ SatisfiesBranchFix Fpos Fneg x := by
  rfl

/-- At the root node $(\varnothing, \varnothing)$, subproblem feasibility coincides with full MILP
feasibility. -/
theorem isSubproblemFeasible_empty_iff {N K : ℕ}
    (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ) (x : Fin K → ℝ) (w : Fin N → ℝ) :
    IsSubproblemFeasible H r σ ∅ ∅ x w ↔ IsFullMILPFeasible H r σ x w := by
  simp

/-- Optimality predicate for the branch subproblem `\eqref{eq:ML3r}` at
$(\mathcal{F}_+, \mathcal{F}_-)$. -/
def IsSubproblemOptimal {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (Fpos Fneg : Finset (Fin K)) (xStar : Fin K → ℝ) (wStar : Fin N → ℝ) : Prop :=
  IsSubproblemFeasible H r σ Fpos Fneg xStar wStar ∧
    ∀ x : Fin K → ℝ, ∀ w : Fin N → ℝ,
      IsSubproblemFeasible H r σ Fpos Fneg x w → epigraphObj wStar ≤ epigraphObj w

/-- Defining formula for `IsSubproblemOptimal`. -/
theorem isSubproblemOptimal_def {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (Fpos Fneg : Finset (Fin K)) (xStar : Fin K → ℝ) (wStar : Fin N → ℝ) :
    IsSubproblemOptimal H r σ Fpos Fneg xStar wStar =
      (IsSubproblemFeasible H r σ Fpos Fneg xStar wStar ∧
        ∀ x : Fin K → ℝ, ∀ w : Fin N → ℝ,
          IsSubproblemFeasible H r σ Fpos Fneg x w → epigraphObj wStar ≤ epigraphObj w) := by
  rfl

@[simp, grind =]
theorem isSubproblemOptimal_iff {N K : ℕ} {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {Fpos Fneg : Finset (Fin K)} {xStar : Fin K → ℝ} {wStar : Fin N → ℝ} :
    IsSubproblemOptimal H r σ Fpos Fneg xStar wStar ↔
      IsSubproblemFeasible H r σ Fpos Fneg xStar wStar ∧
        ∀ x : Fin K → ℝ, ∀ w : Fin N → ℝ,
          IsSubproblemFeasible H r σ Fpos Fneg x w → epigraphObj wStar ≤ epigraphObj w := by
  rfl

/-- At the root node $(\varnothing, \varnothing)$, subproblem optimality coincides with full MILP
optimality. -/
theorem isSubproblemOptimal_empty_iff {N K : ℕ}
    (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (xStar : Fin K → ℝ) (wStar : Fin N → ℝ) :
    IsSubproblemOptimal H r σ ∅ ∅ xStar wStar ↔ IsFullMILPOptimal H r σ xStar wStar := by
  simp

/-- Feasibility predicate for the continuous LP relaxation `\eqref{eq:rel2}` at branch
$(\mathcal{F}_+, \mathcal{F}_-)$ and active cut subset $\setS$: $\bx \in [-1, 1]^K$, $x_j = 1$ for
$j \in \mathcal{F}_+$, $x_j = -1$ for $j \in \mathcal{F}_-$, and
$w_i \ge g_i(\hat{\bx}) + \langle \nabla g_i(\hat{\bx}), \bx - \hat{\bx} \rangle$ for all
$(i, \hat{\bx}) \in \setS$. -/
def IsLPRelaxFeasible {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (Fpos Fneg : Finset (Fin K)) (S : Finset (Fin N × (Fin K → ℝ)))
    (x : Fin K → ℝ) (w : Fin N → ℝ) : Prop :=
  IsBoxVec x ∧ SatisfiesBranchFix Fpos Fneg x ∧
    ∀ c ∈ S, antennaTangentCut H r σ c.1 c.2 x ≤ w c.1

/-- Defining formula for `IsLPRelaxFeasible`. -/
theorem isLPRelaxFeasible_def {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (Fpos Fneg : Finset (Fin K)) (S : Finset (Fin N × (Fin K → ℝ)))
    (x : Fin K → ℝ) (w : Fin N → ℝ) :
    IsLPRelaxFeasible H r σ Fpos Fneg S x w =
      (IsBoxVec x ∧ SatisfiesBranchFix Fpos Fneg x ∧
        ∀ c ∈ S, antennaTangentCut H r σ c.1 c.2 x ≤ w c.1) := by
  rfl

@[simp, grind =]
theorem isLPRelaxFeasible_iff {N K : ℕ} {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {Fpos Fneg : Finset (Fin K)} {S : Finset (Fin N × (Fin K → ℝ))}
    {x : Fin K → ℝ} {w : Fin N → ℝ} :
    IsLPRelaxFeasible H r σ Fpos Fneg S x w ↔
      IsBoxVec x ∧ SatisfiesBranchFix Fpos Fneg x ∧
        ∀ c ∈ S, antennaTangentCut H r σ c.1 c.2 x ≤ w c.1 := by
  rfl

/-- Every feasible solution $(\bx, \bw)$ of the branch subproblem is feasible for its LP relaxation
over any active cut subset $\setS \subseteq \setC$ (and in fact over any cut set $\setS$). -/
theorem IsSubproblemFeasible.isLPRelaxFeasible {N K : ℕ}
    {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {Fpos Fneg : Finset (Fin K)} {x : Fin K → ℝ} {w : Fin N → ℝ}
    (h : IsSubproblemFeasible H r σ Fpos Fneg x w)
    (S : Finset (Fin N × (Fin K → ℝ))) :
    IsLPRelaxFeasible H r σ Fpos Fneg S x w := by
  rcases isSubproblemFeasible_iff.mp h with ⟨hFull, hFix⟩
  have hRel := isRelaxedMILPFeasible_iff.mp (hFull.isRelaxedMILPFeasible S)
  exact isLPRelaxFeasible_iff.mpr ⟨(isFullMILPFeasible_iff.mp hFull).1.isBoxVec, hFix, hRel.2⟩

/-- Optimality predicate for the continuous LP relaxation `\eqref{eq:rel2}` at branch
$(\mathcal{F}_+, \mathcal{F}_-)$ and active cut set $\setS$. -/
def IsLPRelaxOptimal {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (Fpos Fneg : Finset (Fin K)) (S : Finset (Fin N × (Fin K → ℝ)))
    (xLP : Fin K → ℝ) (wLP : Fin N → ℝ) : Prop :=
  IsLPRelaxFeasible H r σ Fpos Fneg S xLP wLP ∧
    ∀ x : Fin K → ℝ, ∀ w : Fin N → ℝ,
      IsLPRelaxFeasible H r σ Fpos Fneg S x w → epigraphObj wLP ≤ epigraphObj w

/-- Defining formula for `IsLPRelaxOptimal`. -/
theorem isLPRelaxOptimal_def {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (Fpos Fneg : Finset (Fin K)) (S : Finset (Fin N × (Fin K → ℝ)))
    (xLP : Fin K → ℝ) (wLP : Fin N → ℝ) :
    IsLPRelaxOptimal H r σ Fpos Fneg S xLP wLP =
      (IsLPRelaxFeasible H r σ Fpos Fneg S xLP wLP ∧
        ∀ x : Fin K → ℝ, ∀ w : Fin N → ℝ,
          IsLPRelaxFeasible H r σ Fpos Fneg S x w → epigraphObj wLP ≤ epigraphObj w) := by
  rfl

@[simp, grind =]
theorem isLPRelaxOptimal_iff {N K : ℕ} {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {Fpos Fneg : Finset (Fin K)} {S : Finset (Fin N × (Fin K → ℝ))}
    {xLP : Fin K → ℝ} {wLP : Fin N → ℝ} :
    IsLPRelaxOptimal H r σ Fpos Fneg S xLP wLP ↔
      IsLPRelaxFeasible H r σ Fpos Fneg S xLP wLP ∧
        ∀ x : Fin K → ℝ, ∀ w : Fin N → ℝ,
          IsLPRelaxFeasible H r σ Fpos Fneg S x w → epigraphObj wLP ≤ epigraphObj w := by
  rfl

/-- Solving the LP relaxation provides a valid lower bound
$f_{\sf LP} = \sum_{i=1}^N [\bw_{\sf LP}]_i$
for every feasible solution $(\bx, \bw)$ of the branch subproblem. -/
theorem lpRelax_lower_bound {N K : ℕ}
    {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {Fpos Fneg : Finset (Fin K)} {S : Finset (Fin N × (Fin K → ℝ))}
    {xLP : Fin K → ℝ} {wLP : Fin N → ℝ}
    {x : Fin K → ℝ} {w : Fin N → ℝ}
    (hLP : IsLPRelaxOptimal H r σ Fpos Fneg S xLP wLP)
    (hSub : IsSubproblemFeasible H r σ Fpos Fneg x w) :
    epigraphObj wLP ≤ epigraphObj w :=
  (isLPRelaxOptimal_iff.mp hLP).2 x w (hSub.isLPRelaxFeasible S)

/-! ### 2. Solvability characterization of the LP relaxation `\eqref{eq:rel2}` -/

/-- Whenever $\mathcal{F}_+ \cap \mathcal{F}_- = \varnothing$ and $\setS$ covers every antenna,
the continuous LP relaxation `\eqref{eq:rel2}` attains a global optimal solution
$(\bx_{\sf LP}, \bw_{\sf LP})$ by compactness of the branch-fixed hypercube and continuity of the
piecewise-affine cut envelope. -/
theorem exists_isLPRelaxOptimal_of_coversAllAntennas {N K : ℕ}
    (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    {Fpos Fneg : Finset (Fin K)} {S : Finset (Fin N × (Fin K → ℝ))}
    (hDisj : Disjoint Fpos Fneg) (hCov : CoversAllAntennas S) :
    ∃ xLP : Fin K → ℝ, ∃ wLP : Fin N → ℝ, IsLPRelaxOptimal H r σ Fpos Fneg S xLP wLP := by
  let box : Set (Fin K → ℝ) := {x | IsBoxVec x ∧ SatisfiesBranchFix Fpos Fneg x}
  let coordSet (j : Fin K) : Set ℝ :=
    if j ∈ Fpos then {1} else if j ∈ Fneg then {-1} else Set.Icc (-1 : ℝ) 1
  have hBoxEq : box = Set.pi Set.univ coordSet := by
    ext x
    simp only [box, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, isBoxVec_iff,
      satisfiesBranchFix_iff, coordSet]
    constructor
    · rintro ⟨hBox, hPos, hNeg⟩ j
      split_ifs with hjP hjN
      · exact hPos j hjP
      · exact hNeg j hjN
      · exact hBox j
    · intro hx
      refine ⟨fun j ↦ ?_, fun j hjP ↦ ?_, fun j hjN ↦ ?_⟩
      · specialize hx j
        split_ifs at hx
        · simp only [Set.mem_singleton_iff] at hx
          rw [hx]; norm_num
        · simp only [Set.mem_singleton_iff] at hx
          rw [hx]; norm_num
        · exact hx
      · specialize hx j
        simpa [hjP] using hx
      · have hjNotPos : j ∉ Fpos := Finset.disjoint_right.mp hDisj hjN
        specialize hx j
        simpa [hjNotPos, hjN] using hx
  have hCompact : IsCompact box := by
    rw [hBoxEq]
    refine isCompact_univ_pi fun j ↦ ?_
    simp only [coordSet]
    split_ifs
    · exact isCompact_singleton
    · exact isCompact_singleton
    · exact isCompact_Icc
  have hNonempty : box.Nonempty := by
    refine ⟨fun j ↦ if j ∈ Fpos then 1 else if j ∈ Fneg then -1 else 0, ?_⟩
    rw [hBoxEq]
    intro j _
    simp only [coordSet]
    split_ifs <;> norm_num
  have hFibNe : ∀ i : Fin N, (S.filter fun c ↦ c.1 = i).Nonempty := fun i ↦ by
    obtain ⟨xHat, hx⟩ := coversAllAntennas_iff.mp hCov i
    exact ⟨(i, xHat), Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  let env (i : Fin N) (x : Fin K → ℝ) : ℝ :=
    (S.filter fun c ↦ c.1 = i).sup' (hFibNe i) fun c ↦ antennaTangentCut H r σ i c.2 x
  have hContSup : ∀ (i : Fin N) (s : Finset (Fin N × (Fin K → ℝ))) (hs : s.Nonempty),
      Continuous (fun x ↦ s.sup' hs fun c ↦ antennaTangentCut H r σ i c.2 x) := by
    intro i s
    classical
    refine Finset.induction_on s ?_ ?_
    · intro hEmpty
      exact False.elim (Finset.not_nonempty_empty hEmpty)
    · intro a t _ ih hs
      by_cases htNe : t.Nonempty
      · have heq : (fun x ↦ (insert a t).sup' (Finset.insert_nonempty a t)
            fun c ↦ antennaTangentCut H r σ i c.2 x) =
            fun x ↦ max (antennaTangentCut H r σ i a.2 x)
              (t.sup' htNe fun c ↦ antennaTangentCut H r σ i c.2 x) := by
          ext x
          exact Finset.sup'_insert htNe _
        rw [heq]
        exact (continuous_antennaTangentCut H r σ i a.2).max (ih htNe)
      · have htEmpty : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp htNe
        subst htEmpty
        have heq : (fun x ↦ Finset.sup' (insert a ∅) hs
            fun c ↦ antennaTangentCut H r σ i c.2 x) =
            antennaTangentCut H r σ i a.2 := by
          ext x
          exact Finset.sup'_singleton _
        rw [heq]
        exact continuous_antennaTangentCut H r σ i a.2
  have hContEnv : ∀ i : Fin N, Continuous (env i) := fun i ↦
    hContSup i (S.filter fun c ↦ c.1 = i) (hFibNe i)
  have hContSum : Continuous (fun x : Fin K → ℝ ↦ ∑ i : Fin N, env i x) := by
    fun_prop
  obtain ⟨xLP, hxLPMem, hxLPMin⟩ :=
    hCompact.exists_isMinOn hNonempty hContSum.continuousOn
  have hle_env : ∀ (x : Fin K → ℝ) (c : Fin N × (Fin K → ℝ)),
      c ∈ S → antennaTangentCut H r σ c.1 c.2 x ≤ env c.1 x := by
    intro x c hc
    exact Finset.le_sup' (s := S.filter fun d ↦ d.1 = c.1)
      (f := fun d : Fin N × (Fin K → ℝ) ↦ antennaTangentCut H r σ c.1 d.2 x)
      (Finset.mem_filter.mpr ⟨hc, rfl⟩)
  have henv_le : ∀ (x : Fin K → ℝ) (w : Fin N → ℝ),
      (∀ c ∈ S, antennaTangentCut H r σ c.1 c.2 x ≤ w c.1) → ∀ i : Fin N, env i x ≤ w i := by
    intro x w hw i
    refine Finset.sup'_le (hFibNe i) _ fun c hc ↦ ?_
    obtain ⟨hcS, rfl⟩ := Finset.mem_filter.mp hc
    exact hw c hcS
  refine ⟨xLP, fun i ↦ env i xLP, isLPRelaxOptimal_iff.mpr
    ⟨isLPRelaxFeasible_iff.mpr ⟨hxLPMem.1, hxLPMem.2, hle_env xLP⟩, ?_⟩⟩
  intro x w hFeas
  rcases isLPRelaxFeasible_iff.mp hFeas with ⟨hxBox, hxFix, hw⟩
  rw [epigraphObj_def, epigraphObj_def]
  have h1 : (∑ i : Fin N, env i xLP) ≤ ∑ i : Fin N, env i x :=
    hxLPMin ⟨hxBox, hxFix⟩
  have h2 : (∑ i : Fin N, env i x) ≤ ∑ i : Fin N, w i :=
    Finset.sum_le_sum fun i _ ↦ henv_le x w hw i
  exact h1.trans h2

/-- Necessity of `CoversAllAntennas` for the LP relaxation `\eqref{eq:rel2}`: if some antenna
$i_0$ has no cut in $\setS$, then $w_{i_0}$ is unconstrained below and no LP optimum exists. -/
theorem not_exists_isLPRelaxOptimal_of_not_coversAllAntennas {N K : ℕ}
    (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    {Fpos Fneg : Finset (Fin K)} {S : Finset (Fin N × (Fin K → ℝ))}
    (hNotCov : ¬ CoversAllAntennas S) :
    ¬ ∃ xLP : Fin K → ℝ, ∃ wLP : Fin N → ℝ, IsLPRelaxOptimal H r σ Fpos Fneg S xLP wLP := by
  rw [coversAllAntennas_iff] at hNotCov
  push Not at hNotCov
  obtain ⟨i₀, hi₀⟩ := hNotCov
  rintro ⟨xLP, wLP, hOpt⟩
  rcases isLPRelaxOptimal_iff.mp hOpt with ⟨hFeas, hMin⟩
  rcases isLPRelaxFeasible_iff.mp hFeas with ⟨hxBox, hxFix, hCuts⟩
  let w' : Fin N → ℝ := Function.update wLP i₀ (wLP i₀ - 1)
  have hFeas' : IsLPRelaxFeasible H r σ Fpos Fneg S xLP w' := by
    refine isLPRelaxFeasible_iff.mpr ⟨hxBox, hxFix, fun c hc ↦ ?_⟩
    have hne : c.1 ≠ i₀ := by
      intro heq
      exact hi₀ c.2 (heq ▸ hc)
    simpa [w', Function.update_of_ne hne] using hCuts c hc
  have hLe := hMin xLP w' hFeas'
  have hSum : epigraphObj w' = epigraphObj wLP - 1 := by
    rw [epigraphObj_def, epigraphObj_def,
      Finset.sum_update_of_mem (Finset.mem_univ i₀), Finset.sdiff_singleton_eq_erase]
    have hsplit : (∑ i ∈ Finset.univ.erase i₀, wLP i) + wLP i₀ = ∑ i : Fin N, wLP i :=
      Finset.sum_erase_add Finset.univ wLP (Finset.mem_univ i₀)
    linarith
  linarith

/-- Exact solvability characterization of the LP relaxation `\eqref{eq:rel2}`: an optimal solution
exists if and only if $\mathcal{F}_+ \cap \mathcal{F}_- = \varnothing$ and $\setS$ covers every
antenna. -/
theorem exists_isLPRelaxOptimal_iff {N K : ℕ}
    (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (Fpos Fneg : Finset (Fin K)) (S : Finset (Fin N × (Fin K → ℝ))) :
    (∃ xLP : Fin K → ℝ, ∃ wLP : Fin N → ℝ, IsLPRelaxOptimal H r σ Fpos Fneg S xLP wLP) ↔
      Disjoint Fpos Fneg ∧ CoversAllAntennas S := by
  constructor
  · intro h
    obtain ⟨xLP, wLP, hOpt⟩ := h
    have hDisj : Disjoint Fpos Fneg :=
      (isLPRelaxFeasible_iff.mp (isLPRelaxOptimal_iff.mp hOpt).1).2.1.disjoint
    have hCov : CoversAllAntennas S := by
      by_contra hNotCov
      exact not_exists_isLPRelaxOptimal_of_not_coversAllAntennas H r σ hNotCov ⟨xLP, wLP, hOpt⟩
    exact ⟨hDisj, hCov⟩
  · rintro ⟨hDisj, hCov⟩
    exact exists_isLPRelaxOptimal_of_coversAllAntennas H r σ hDisj hCov

/-- Concrete counterexample for `OneBitMIMO_SPAWC_revision.tex` (lines 519, 546, and 569,
`arXiv:2306.15167v1`): at the root node $(\varnothing, \varnothing, \varnothing)$ with $N = K = 1$,
$\bH = [1]$, $\br = [1]$, $\sigma = 1 > 0$, the LP relaxation `\eqref{eq:rel2}` has no optimal
solution. -/
theorem counterexample_lpRelax_unbounded_empty :
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    let r : Fin 1 → ℝ := ![1]
    let S : Finset (Fin 1 × (Fin 1 → ℝ)) := ∅
    IsSignVec r ∧ S ⊆ fullCutFinset 1 1 ∧
      ¬ ∃ xLP : Fin 1 → ℝ, ∃ wLP : Fin 1 → ℝ, IsLPRelaxOptimal H r 1 ∅ ∅ S xLP wLP := by
  intro H r S
  refine ⟨isSignVec_iff.mpr fun i ↦ by fin_cases i; exact Or.inr rfl, Finset.empty_subset _, ?_⟩
  refine not_exists_isLPRelaxOptimal_of_not_coversAllAntennas H r 1 ?_
  rw [coversAllAntennas_iff]
  push Not
  exact ⟨0, fun _ h ↦ Finset.notMem_empty _ h⟩

/-! ### 3. Soundness and progress of the four cases in Algorithm 2 -/

/-- **Algorithm 2, Case (1) (Pruning by incumbent upper bound)**: if the LP relaxation optimal
objective value $f_{\sf LP} = \sum_{i=1}^N [\bw_{\sf LP}]_i$ is at least the incumbent objective
value $U = \sum_{i=1}^N \check{w}_i$, then no feasible solution $(\bx, \bw)$ of the branch
subproblem can improve upon the incumbent value $U$. -/
theorem alg2_case1_prune_sound {N K : ℕ}
    {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {Fpos Fneg : Finset (Fin K)} {S : Finset (Fin N × (Fin K → ℝ))}
    {xLP : Fin K → ℝ} {wLP wCheck : Fin N → ℝ}
    (hLP : IsLPRelaxOptimal H r σ Fpos Fneg S xLP wLP)
    (hBound : epigraphObj wCheck ≤ epigraphObj wLP) :
    ∀ x : Fin K → ℝ, ∀ w : Fin N → ℝ,
      IsSubproblemFeasible H r σ Fpos Fneg x w → epigraphObj wCheck ≤ epigraphObj w :=
  fun _ _ hSub ↦ hBound.trans (lpRelax_lower_bound hLP hSub)

/-- **Algorithm 2, Case (2.1) (Exact node optimality and incumbent update)**: if the LP relaxation
optimal solution $(\bx_{\sf LP}, \bw_{\sf LP})$ satisfies $\bx_{\sf LP} \in \{-1, 1\}^K$ and
$[\bw_{\sf LP}]_i \ge g_i(\bx_{\sf LP})$ for all $i \in \{1,\ldots,N\}$, then
$(\bx_{\sf LP}, \bw_{\sf LP})$ is an optimal solution to the branch subproblem, is feasible for the
full MILP problem, and satisfies $[\bw_{\sf LP}]_i = g_i(\bx_{\sf LP})$ for all $i$ with
$f_{\sf LP} = f(\bx_{\sf LP})$. -/
theorem alg2_case2_1_subproblem_optimal {N K : ℕ}
    {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {Fpos Fneg : Finset (Fin K)} {S : Finset (Fin N × (Fin K → ℝ))}
    {xLP : Fin K → ℝ} {wLP : Fin N → ℝ}
    (hLP : IsLPRelaxOptimal H r σ Fpos Fneg S xLP wLP)
    (hxBin : IsSignVec xLP)
    (hGe : ∀ i : Fin N, antennaLoss H r σ i xLP ≤ wLP i) :
    IsSubproblemOptimal H r σ Fpos Fneg xLP wLP ∧
      IsFullMILPFeasible H r σ xLP wLP ∧
      (∀ i : Fin N, wLP i = antennaLoss H r σ i xLP) ∧
      epigraphObj wLP = mlObjective H r σ xLP := by
  have hFix : SatisfiesBranchFix Fpos Fneg xLP :=
    (isLPRelaxFeasible_iff.mp (isLPRelaxOptimal_iff.mp hLP).1).2.1
  have hEpi : IsEpigraphFeasible H r σ xLP wLP := isEpigraphFeasible_iff.mpr ⟨hxBin, hGe⟩
  have hFull : IsFullMILPFeasible H r σ xLP wLP :=
    (isFullMILPFeasible_iff_isEpigraphFeasible H r σ xLP wLP).mpr hEpi
  have hSubFeas : IsSubproblemFeasible H r σ Fpos Fneg xLP wLP :=
    isSubproblemFeasible_iff.mpr ⟨hFull, hFix⟩
  have hSubOpt : IsSubproblemOptimal H r σ Fpos Fneg xLP wLP :=
    isSubproblemOptimal_iff.mpr ⟨hSubFeas, fun _ _ hFeas ↦ lpRelax_lower_bound hLP hFeas⟩
  have hSelfSub : IsSubproblemFeasible H r σ Fpos Fneg xLP (fun i ↦ antennaLoss H r σ i xLP) :=
    isSubproblemFeasible_iff.mpr
      ⟨(isFullMILPFeasible_iff_isEpigraphFeasible H r σ xLP _).mpr
        (hxBin.isEpigraphFeasible_self H r σ), hFix⟩
  have hSumLe : epigraphObj wLP ≤ mlObjective H r σ xLP := by
    rw [← epigraphObj_antennaLoss]
    exact lpRelax_lower_bound hLP hSelfSub
  have hSumLe' : (∑ i : Fin N, wLP i) ≤ ∑ i : Fin N, antennaLoss H r σ i xLP := by
    rwa [epigraphObj_def, mlObjective_def] at hSumLe
  have hEq : ∀ i : Fin N, wLP i = antennaLoss H r σ i xLP := by
    intro i
    have h1 := (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hGe j)).mp
      (le_antisymm (Finset.sum_le_sum fun j _ ↦ hGe j) hSumLe') i (Finset.mem_univ i)
    exact h1.symm
  have hObjEq : epigraphObj wLP = mlObjective H r σ xLP := by
    simp [mlObjective_def, hEq]
  exact ⟨hSubOpt, hFull, hEq, hObjEq⟩

/-- **Algorithm 2, Case (2.2) (Incremental cut addition)**: if $\bx_{\sf LP} \in \{-1, 1\}^K$ and
$[\bw_{\sf LP}]_i < g_i(\bx_{\sf LP})$ for some $i$, then adding the violated cuts
$\{(i, \bx_{\sf LP}) \mid [\bw_{\sf LP}]_i < g_i(\bx_{\sf LP})\}$ strictly increases the cardinality
of $\setS$ inside $\setC$ and eliminates $(\bx_{\sf LP}, \bw_{\sf LP})$ from the tightened LP
relaxation. -/
theorem alg2_case2_2_tighten {N K : ℕ}
    {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {Fpos Fneg : Finset (Fin K)} {S : Finset (Fin N × (Fin K → ℝ))}
    {xLP : Fin K → ℝ} {wLP : Fin N → ℝ}
    (hS : S ⊆ fullCutFinset N K)
    (hFeas : IsLPRelaxFeasible H r σ Fpos Fneg S xLP wLP)
    (hxBin : IsSignVec xLP)
    (hViol : ∃ i : Fin N, wLP i < antennaLoss H r σ i xLP) :
    S.card < (alg1StepUpdate H r σ S xLP wLP).card ∧
      (alg1StepUpdate H r σ S xLP wLP).card ≤ N * 2 ^ K ∧
      alg1StepUpdate H r σ S xLP wLP ⊆ fullCutFinset N K ∧
      ¬ IsLPRelaxFeasible H r σ Fpos Fneg (alg1StepUpdate H r σ S xLP wLP) xLP wLP := by
  have hCard := card_lt_card_alg1StepUpdate hS hxBin (isLPRelaxFeasible_iff.mp hFeas).2.2 hViol
  have hSubFull := alg1StepUpdate_subset_fullCutFinset H r σ hS hxBin wLP
  refine ⟨hCard.1, hCard.2, hSubFull, ?_⟩
  intro hNewFeas
  obtain ⟨i, hi⟩ := hViol
  have hMemViol : (i, xLP) ∈ violatedCuts H r σ xLP wLP :=
    mem_violatedCuts_iff.mpr ⟨rfl, hi⟩
  have hMemNew : (i, xLP) ∈ alg1StepUpdate H r σ S xLP wLP := by
    rw [alg1StepUpdate_def]
    exact Finset.mem_union_right S hMemViol
  have hCutLe : antennaLoss H r σ i xLP ≤ wLP i := by
    simpa using (isLPRelaxFeasible_iff.mp hNewFeas).2.2 (i, xLP) hMemNew
  exact hi.not_ge hCutLe

/-- **Algorithm 2, Case (3) (Existence of an unfixed fractional variable)**: if
$(\bx_{\sf LP}, \bw_{\sf LP})$ is feasible for the LP relaxation and
$\bx_{\sf LP} \notin \{-1, 1\}^K$, then there exists a coordinate index $j \in \{1,\ldots,K\}$ such
that $-1 < [\bx_{\sf LP}]_j < 1$, and any such index satisfies $j \notin \mathcal{F}_+$ and
$j \notin \mathcal{F}_-$. -/
theorem alg2_case3_exists_fractional_index {N K : ℕ}
    {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {Fpos Fneg : Finset (Fin K)} {S : Finset (Fin N × (Fin K → ℝ))}
    {xLP : Fin K → ℝ} {wLP : Fin N → ℝ}
    (hFeas : IsLPRelaxFeasible H r σ Fpos Fneg S xLP wLP)
    (hNotBin : ¬ IsSignVec xLP) :
    ∃ j : Fin K, -1 < xLP j ∧ xLP j < 1 ∧ j ∉ Fpos ∧ j ∉ Fneg := by
  rcases isLPRelaxFeasible_iff.mp hFeas with ⟨hBoxAll, hFix, _⟩
  rcases satisfiesBranchFix_iff.mp hFix with ⟨hPos, hNeg⟩
  rw [isSignVec_iff] at hNotBin
  push Not at hNotBin
  obtain ⟨j, hneNeg, hnePos⟩ := hNotBin
  have hBox := isBoxVec_iff.mp hBoxAll j
  have hlt1 : -1 < xLP j := lt_of_le_of_ne hBox.1 hneNeg.symm
  have hlt2 : xLP j < 1 := lt_of_le_of_ne hBox.2 hnePos
  have hNotPos : j ∉ Fpos := fun hj ↦ hnePos (hPos j hj)
  have hNotNeg : j ∉ Fneg := fun hj ↦ hneNeg (hNeg j hj)
  exact ⟨j, hlt1, hlt2, hNotPos, hNotNeg⟩

/-- **Algorithm 2, Case (3) (Exact binary branch partitioning)**: branching on any coordinate $j$
partitions the branch subproblem at $(\mathcal{F}_+, \mathcal{F}_-)$ into the two child subproblems
at $(\mathcal{F}_+ \cup \{j\}, \mathcal{F}_-)$ and $(\mathcal{F}_+, \mathcal{F}_- \cup \{j\})$. -/
theorem alg2_case3_branch_partition {N K : ℕ}
    (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (Fpos Fneg : Finset (Fin K)) (j : Fin K) (x : Fin K → ℝ) (w : Fin N → ℝ) :
    IsSubproblemFeasible H r σ Fpos Fneg x w ↔
      IsSubproblemFeasible H r σ (insert j Fpos) Fneg x w ∨
        IsSubproblemFeasible H r σ Fpos (insert j Fneg) x w := by
  constructor
  · intro hSub
    rcases isSubproblemFeasible_iff.mp hSub with ⟨hFull, hFix⟩
    rcases (satisfiesBranchFix_insert_or (isFullMILPFeasible_iff.mp hFull).1 j).mp hFix with
      hL | hR
    · exact Or.inl (isSubproblemFeasible_iff.mpr ⟨hFull, hL⟩)
    · exact Or.inr (isSubproblemFeasible_iff.mpr ⟨hFull, hR⟩)
  · rintro (hLeft | hRight)
    · rcases isSubproblemFeasible_iff.mp hLeft with ⟨hFull, hL⟩
      exact isSubproblemFeasible_iff.mpr
        ⟨hFull, (satisfiesBranchFix_insert_or (isFullMILPFeasible_iff.mp hFull).1 j).mpr
          (Or.inl hL)⟩
    · rcases isSubproblemFeasible_iff.mp hRight with ⟨hFull, hR⟩
      exact isSubproblemFeasible_iff.mpr
        ⟨hFull, (satisfiesBranchFix_insert_or (isFullMILPFeasible_iff.mp hFull).1 j).mpr
          (Or.inr hR)⟩

/-- When $j \notin \mathcal{F}_+ \cup \mathcal{F}_-$ and
$\mathcal{F}_+ \cap \mathcal{F}_- = \varnothing$, both child branches preserve disjointness of the
fixed-variable sets and strictly increase the number of fixed variables
$|\mathcal{F}_+ \cup \mathcal{F}_-|$ by $1$. -/
theorem alg2_case3_fixed_card_strict_increase {K : ℕ}
    {Fpos Fneg : Finset (Fin K)} {j : Fin K}
    (hDisj : Disjoint Fpos Fneg) (hNotPos : j ∉ Fpos) (hNotNeg : j ∉ Fneg) :
    Disjoint (insert j Fpos) Fneg ∧
      Disjoint Fpos (insert j Fneg) ∧
      (insert j Fpos ∪ Fneg).card = (Fpos ∪ Fneg).card + 1 ∧
      (Fpos ∪ insert j Fneg).card = (Fpos ∪ Fneg).card + 1 ∧
      (insert j Fpos ∪ Fneg).card ≤ K ∧
      (Fpos ∪ insert j Fneg).card ≤ K := by
  have hNotUnion : j ∉ Fpos ∪ Fneg := by
    simp [hNotPos, hNotNeg]
  have hDisjL : Disjoint (insert j Fpos) Fneg :=
    Finset.disjoint_insert_left.mpr ⟨hNotNeg, hDisj⟩
  have hDisjR : Disjoint Fpos (insert j Fneg) :=
    Finset.disjoint_insert_right.mpr ⟨hNotPos, hDisj⟩
  have hCardL : (insert j Fpos ∪ Fneg).card = (Fpos ∪ Fneg).card + 1 := by
    rw [Finset.insert_union, Finset.card_insert_of_notMem hNotUnion]
  have hCardR : (Fpos ∪ insert j Fneg).card = (Fpos ∪ Fneg).card + 1 := by
    rw [Finset.union_insert, Finset.card_insert_of_notMem hNotUnion]
  have hLeL : (insert j Fpos ∪ Fneg).card ≤ K := by
    simpa using Finset.card_le_univ (insert j Fpos ∪ Fneg)
  have hLeR : (Fpos ∪ insert j Fneg).card ≤ K := by
    simpa using Finset.card_le_univ (Fpos ∪ insert j Fneg)
  exact ⟨hDisjL, hDisjR, hCardL, hCardR, hLeL, hLeR⟩

/-- A node $(\mathcal{F}_+, \mathcal{F}_-, \setS)$ in the branch-and-bound search pool
$\mathcal{P}$ of Algorithm 2. -/
@[ext]
structure BranchNode (N K : ℕ) where
  /-- Indices of binary variables fixed to $+1$. -/
  fPos : Finset (Fin K)
  /-- Indices of binary variables fixed to $-1$. -/
  fNeg : Finset (Fin K)
  /-- Active supporting-hyperplane cut indices $\setS \subseteq \setC$ for the LP relaxation. -/
  activeCuts : Finset (Fin N × (Fin K → ℝ))
  deriving DecidableEq

end Papers.arxiv_2306_15167

end
