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

public import Papers.arxiv_2306_15167.MILPReformulation

/-!
# Incremental Cutting-Plane Framework for One-Bit ML MIMO Detection

This module formalizes Section III-B of `arXiv:2306.15167v1`, including:
- The relaxed MILP problem over an active supporting-hyperplane cut subset $\setS \subseteq \setC$.
- Fact 2: lower-bound property and exactness criterion for the relaxed MILP.
- Exact characterization of existence of an optimal solution to the relaxed MILP: a global optimum
  exists if and only if $\setS$ covers every antenna $i \in \{1,\dots,N\}$ (`CoversAllAntennas`),
  with a concrete counterexample showing unboundedness below when an antenna has no cut.
- Algorithm 1: violated-cut generation, strict constraint-set growth
  $|\setS| < |\setS'| \le N \cdot 2^K$, the multi-step execution relation `Alg1Run`, finite
  termination in at most $N \cdot 2^K - |\setS_0|$ cut-addition iterations, and exact global
  optimality upon termination.

## Main declarations

- `Papers.arxiv_2306_15167.IsRelaxedMILPFeasible`,
  `Papers.arxiv_2306_15167.IsRelaxedMILPOptimal`,
  `Papers.arxiv_2306_15167.fact_rex_lower_bound`,
  `Papers.arxiv_2306_15167.fact_rex_optimal_of_ge`,
  `Papers.arxiv_2306_15167.fact_rex`:
  relaxed MILP formulation and Fact 2 lower-bound and exactness results.
- `Papers.arxiv_2306_15167.CoversAllAntennas`,
  `Papers.arxiv_2306_15167.exists_isRelaxedMILPOptimal_of_coversAllAntennas`,
  `Papers.arxiv_2306_15167.not_exists_isRelaxedMILPOptimal_of_not_coversAllAntennas`,
  `Papers.arxiv_2306_15167.exists_isRelaxedMILPOptimal_iff`,
  `Papers.arxiv_2306_15167.counterexample_relaxedMILP_unbounded_empty`:
  necessary and sufficient antenna-coverage condition for relaxed-MILP solvability and explicit
  unboundedness counterexample for $\setS = \varnothing$.
- `Papers.arxiv_2306_15167.violatedCuts`, `Papers.arxiv_2306_15167.alg1StepUpdate`,
  `Papers.arxiv_2306_15167.card_lt_card_alg1StepUpdate`,
  `Papers.arxiv_2306_15167.alg1_terminates_optimal_of_empty_violatedCuts`,
  `Papers.arxiv_2306_15167.Alg1Run`, `Papers.arxiv_2306_15167.Alg1Run.optimal`,
  `Papers.arxiv_2306_15167.Alg1Run.steps_le`, `Papers.arxiv_2306_15167.exists_alg1Run`:
  Algorithm 1 step updates, multi-step execution trace, finite-iteration bound, and global
  convergence to an exact ML and MILP optimum.

## Source correspondence

- `OneBitMIMO_SPAWC_revision.tex` (`arXiv:2306.15167v1`):
  - `\label{eq:rel}`, `\label{fact:rex}` (lines 384–417): `IsRelaxedMILPFeasible`,
    `IsRelaxedMILPOptimal`, `fact_rex_lower_bound`, `fact_rex_optimal_of_ge`, `fact_rex`.
  - `\label{eq:cons}`, `\label{Alg:OTF}` (lines 421–461): `violatedCuts`, `alg1StepUpdate`,
    `disjoint_violatedCuts_of_feasible`, `violatedCuts_eq_empty_iff`,
    `card_lt_card_alg1StepUpdate`, `alg1_terminates_optimal_of_empty_violatedCuts`,
    `Alg1Run`, `Alg1Run.optimal`, `Alg1Run.steps_le`, `exists_alg1Run`.

## Formalization Notes

- `OneBitMIMO_SPAWC_revision.tex` (lines 390 and 440, `arXiv:2306.15167v1`): selecting an arbitrary
  subset $\setS \subseteq \setC$ does not guarantee that problem `\eqref{eq:rel}` admits an optimal
  solution whenever some antenna $i$ has no cut in $\setS$ (`epigraphObj` is unbounded below; see
  `not_exists_isRelaxedMILPOptimal_of_not_coversAllAntennas` and
  `counterexample_relaxedMILP_unbounded_empty`). The sharp necessary and sufficient condition is
  `CoversAllAntennas S` (`exists_isRelaxedMILPOptimal_iff`), which holds automatically for the
  Section IV zero-forcing initialization. See `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal Matrix

namespace Papers.arxiv_2306_15167

/-! ### 1. Relaxed MILP over $\setS \subseteq \setC$ and Fact 2 -/

/-- Feasibility predicate for the relaxed MILP problem defined by an active cut subset
$\setS \subseteq \setC$: $\bx \in \{-1, 1\}^K$ and
$w_i \ge g_i(\hat{\bx}) + \langle \nabla g_i(\hat{\bx}), \bx - \hat{\bx} \rangle$ for all
$(i, \hat{\bx}) \in \setS$. -/
def IsRelaxedMILPFeasible {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (S : Finset (Fin N × (Fin K → ℝ))) (x : Fin K → ℝ) (w : Fin N → ℝ) : Prop :=
  IsSignVec x ∧ ∀ c ∈ S, antennaTangentCut H r σ c.1 c.2 x ≤ w c.1

/-- Defining formula for `IsRelaxedMILPFeasible`. -/
theorem isRelaxedMILPFeasible_def {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (S : Finset (Fin N × (Fin K → ℝ))) (x : Fin K → ℝ) (w : Fin N → ℝ) :
    IsRelaxedMILPFeasible H r σ S x w =
      (IsSignVec x ∧ ∀ c ∈ S, antennaTangentCut H r σ c.1 c.2 x ≤ w c.1) := by
  rfl

@[simp, grind =]
theorem isRelaxedMILPFeasible_iff {N K : ℕ} {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {S : Finset (Fin N × (Fin K → ℝ))} {x : Fin K → ℝ} {w : Fin N → ℝ} :
    IsRelaxedMILPFeasible H r σ S x w ↔
      IsSignVec x ∧ ∀ c ∈ S, antennaTangentCut H r σ c.1 c.2 x ≤ w c.1 := by
  rfl

/-- Every epigraph-feasible pair $(\bx, \bw)$ is feasible for the relaxed MILP problem for any
cut set $\setS$. -/
theorem IsEpigraphFeasible.isRelaxedMILPFeasible {N K : ℕ}
    {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {x : Fin K → ℝ} {w : Fin N → ℝ} (h : IsEpigraphFeasible H r σ x w)
    (S : Finset (Fin N × (Fin K → ℝ))) :
    IsRelaxedMILPFeasible H r σ S x w := by
  rcases isEpigraphFeasible_iff.mp h with ⟨hx, hw⟩
  exact isRelaxedMILPFeasible_iff.mpr
    ⟨hx, fun c _ ↦ (antennaTangentCut_le_antennaLoss H r σ c.1 c.2 x).trans (hw c.1)⟩

/-- Every full-MILP-feasible pair $(\bx, \bw)$ is feasible for the relaxed MILP problem for any
cut subset $\setS \subseteq \setC$. -/
theorem IsFullMILPFeasible.isRelaxedMILPFeasible {N K : ℕ}
    {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {x : Fin K → ℝ} {w : Fin N → ℝ} (h : IsFullMILPFeasible H r σ x w)
    (S : Finset (Fin N × (Fin K → ℝ))) :
    IsRelaxedMILPFeasible H r σ S x w :=
  ((isFullMILPFeasible_iff_isEpigraphFeasible H r σ x w).mp h).isRelaxedMILPFeasible S

/-- Global optimality predicate for the relaxed MILP problem over $\setS$. -/
def IsRelaxedMILPOptimal {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (S : Finset (Fin N × (Fin K → ℝ))) (xBar : Fin K → ℝ) (wBar : Fin N → ℝ) : Prop :=
  IsRelaxedMILPFeasible H r σ S xBar wBar ∧
    ∀ x : Fin K → ℝ, ∀ w : Fin N → ℝ,
      IsRelaxedMILPFeasible H r σ S x w → epigraphObj wBar ≤ epigraphObj w

/-- Defining formula for `IsRelaxedMILPOptimal`. -/
theorem isRelaxedMILPOptimal_def {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (S : Finset (Fin N × (Fin K → ℝ))) (xBar : Fin K → ℝ) (wBar : Fin N → ℝ) :
    IsRelaxedMILPOptimal H r σ S xBar wBar =
      (IsRelaxedMILPFeasible H r σ S xBar wBar ∧
        ∀ x : Fin K → ℝ, ∀ w : Fin N → ℝ,
          IsRelaxedMILPFeasible H r σ S x w → epigraphObj wBar ≤ epigraphObj w) := by
  rfl

@[simp, grind =]
theorem isRelaxedMILPOptimal_iff {N K : ℕ} {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {S : Finset (Fin N × (Fin K → ℝ))} {xBar : Fin K → ℝ} {wBar : Fin N → ℝ} :
    IsRelaxedMILPOptimal H r σ S xBar wBar ↔
      IsRelaxedMILPFeasible H r σ S xBar wBar ∧
        ∀ x : Fin K → ℝ, ∀ w : Fin N → ℝ,
          IsRelaxedMILPFeasible H r σ S x w → epigraphObj wBar ≤ epigraphObj w := by
  rfl

/-- **Fact 2(a)**: if $(\bar{\bx}, \bar{\bw})$ is optimal for the relaxed MILP
problem over $\setS$ and $(\bx^\star, \bw^\star)$ is feasible (in particular optimal) for the full
MILP problem, then $\sum_{i=1}^N \bar{w}_i \le \sum_{i=1}^N w_i^\star$. -/
theorem fact_rex_lower_bound {N K : ℕ}
    {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {S : Finset (Fin N × (Fin K → ℝ))}
    {xBar : Fin K → ℝ} {wBar : Fin N → ℝ}
    {xStar : Fin K → ℝ} {wStar : Fin N → ℝ}
    (hBar : IsRelaxedMILPOptimal H r σ S xBar wBar)
    (hStar : IsFullMILPFeasible H r σ xStar wStar) :
    epigraphObj wBar ≤ epigraphObj wStar :=
  (isRelaxedMILPOptimal_iff.mp hBar).2 xStar wStar (hStar.isRelaxedMILPFeasible S)

/-- **Fact 2(b)**: if $(\bar{\bx}, \bar{\bw})$ is optimal for the relaxed MILP
problem over $\setS$ and $\bar{w}_i \ge g_i(\bar{\bx})$ holds for all $i \in \{1,\ldots,N\}$, then
$(\bar{\bx}, \bar{\bw})$ is optimal for the full MILP problem. -/
theorem fact_rex_optimal_of_ge {N K : ℕ}
    {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {S : Finset (Fin N × (Fin K → ℝ))}
    {xBar : Fin K → ℝ} {wBar : Fin N → ℝ}
    (hBar : IsRelaxedMILPOptimal H r σ S xBar wBar)
    (hGe : ∀ i : Fin N, antennaLoss H r σ i xBar ≤ wBar i) :
    IsFullMILPOptimal H r σ xBar wBar := by
  have hEpiFeas : IsEpigraphFeasible H r σ xBar wBar :=
    isEpigraphFeasible_iff.mpr
      ⟨(isRelaxedMILPFeasible_iff.mp (isRelaxedMILPOptimal_iff.mp hBar).1).1, hGe⟩
  have hFullFeas : IsFullMILPFeasible H r σ xBar wBar :=
    (isFullMILPFeasible_iff_isEpigraphFeasible H r σ xBar wBar).mpr hEpiFeas
  exact isFullMILPOptimal_iff.mpr ⟨hFullFeas, fun _ _ hFeas ↦ fact_rex_lower_bound hBar hFeas⟩

/-- Combined statement of **Fact 2**: for an optimal solution
$(\bar{\bx}, \bar{\bw})$ of the relaxed MILP and an optimal solution $(\bx^\star, \bw^\star)$ of
the full MILP, both (a) $\sum_{i=1}^N \bar{w}_i \le \sum_{i=1}^N w_i^\star$ and (b) exact
optimality of $(\bar{\bx}, \bar{\bw})$ under $\bar{w}_i \ge g_i(\bar{\bx})$ hold. -/
theorem fact_rex {N K : ℕ}
    {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {S : Finset (Fin N × (Fin K → ℝ))}
    {xBar : Fin K → ℝ} {wBar : Fin N → ℝ}
    {xStar : Fin K → ℝ} {wStar : Fin N → ℝ}
    (hBar : IsRelaxedMILPOptimal H r σ S xBar wBar)
    (hStar : IsFullMILPOptimal H r σ xStar wStar) :
    epigraphObj wBar ≤ epigraphObj wStar ∧
      ((∀ i : Fin N, antennaLoss H r σ i xBar ≤ wBar i) → IsFullMILPOptimal H r σ xBar wBar) :=
  ⟨fact_rex_lower_bound hBar (isFullMILPOptimal_iff.mp hStar).1, fact_rex_optimal_of_ge hBar⟩

/-- Corollary of Fact 2(b): whenever an optimal solution $(\bar{\bx}, \bar{\bw})$ of the relaxed
MILP satisfies $\bar{w}_i \ge g_i(\bar{\bx})$ for all $i$, $\bar{\bx}$ is a global optimal solution
of the one-bit ML MIMO detection problem and $\bar{w}_i = g_i(\bar{\bx})$ for all $i$. -/
theorem fact_rex_isMLOptimal_of_ge {N K : ℕ}
    {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {S : Finset (Fin N × (Fin K → ℝ))}
    {xBar : Fin K → ℝ} {wBar : Fin N → ℝ}
    (hBar : IsRelaxedMILPOptimal H r σ S xBar wBar)
    (hGe : ∀ i : Fin N, antennaLoss H r σ i xBar ≤ wBar i) :
    IsMLOptimal H r σ xBar ∧ ∀ i : Fin N, wBar i = antennaLoss H r σ i xBar :=
  (isFullMILPOptimal_iff_isMLOptimal H r σ xBar wBar).mp (fact_rex_optimal_of_ge hBar hGe)

/-! ### 2. Antenna coverage: necessary and sufficient condition for relaxed-MILP solvability -/

/-- Predicate stating that an active cut subset $\setS$ contains at least one supporting hyperplane
cut for every antenna index $i \in \{1,\ldots,N\}$. -/
def CoversAllAntennas {N K : ℕ} (S : Finset (Fin N × (Fin K → ℝ))) : Prop :=
  ∀ i : Fin N, ∃ xHat : Fin K → ℝ, (i, xHat) ∈ S

/-- Defining formula for `CoversAllAntennas`. -/
theorem coversAllAntennas_def {N K : ℕ} (S : Finset (Fin N × (Fin K → ℝ))) :
    CoversAllAntennas S = ∀ i : Fin N, ∃ xHat : Fin K → ℝ, (i, xHat) ∈ S := by
  rfl

@[simp, grind =]
theorem coversAllAntennas_iff {N K : ℕ} {S : Finset (Fin N × (Fin K → ℝ))} :
    CoversAllAntennas S ↔ ∀ i : Fin N, ∃ xHat : Fin K → ℝ, (i, xHat) ∈ S := by
  rfl

/-- Adding cuts preserves `CoversAllAntennas`. -/
theorem CoversAllAntennas.mono {N K : ℕ} {S S' : Finset (Fin N × (Fin K → ℝ))}
    (h : CoversAllAntennas S) (hSub : S ⊆ S') : CoversAllAntennas S' :=
  coversAllAntennas_iff.mpr fun i ↦
    let ⟨xHat, hx⟩ := coversAllAntennas_iff.mp h i
    ⟨xHat, hSub hx⟩

/-- Whenever $\setS$ contains at least one cut for each antenna $i \in \{1,\ldots,N\}$, the relaxed
MILP problem over $\setS$ is bounded below and attains a global optimal solution
$(\bar{\bx}, \bar{\bw})$. -/
theorem exists_isRelaxedMILPOptimal_of_coversAllAntennas {N K : ℕ}
    (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    {S : Finset (Fin N × (Fin K → ℝ))} (hCov : CoversAllAntennas S) :
    ∃ xBar : Fin K → ℝ, ∃ wBar : Fin N → ℝ, IsRelaxedMILPOptimal H r σ S xBar wBar := by
  have hFibNe : ∀ i : Fin N, (S.filter fun c ↦ c.1 = i).Nonempty := fun i ↦ by
    obtain ⟨xHat, hx⟩ := coversAllAntennas_iff.mp hCov i
    exact ⟨(i, xHat), Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  let env (i : Fin N) (x : Fin K → ℝ) : ℝ :=
    (S.filter fun c ↦ c.1 = i).sup' (hFibNe i) fun c ↦ antennaTangentCut H r σ i c.2 x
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
  obtain ⟨xBar, hxBarMem, hxBarMin⟩ :=
    Finset.exists_min_image (signVecFinset K) (fun x ↦ ∑ i : Fin N, env i x)
      (nonempty_signVecFinset K)
  refine ⟨xBar, fun i ↦ env i xBar, isRelaxedMILPOptimal_iff.mpr
    ⟨isRelaxedMILPFeasible_iff.mpr ⟨mem_signVecFinset_iff.mp hxBarMem, hle_env xBar⟩, ?_⟩⟩
  intro x w hFeas
  rcases isRelaxedMILPFeasible_iff.mp hFeas with ⟨hx, hw⟩
  rw [epigraphObj_def, epigraphObj_def]
  have h1 : (∑ i : Fin N, env i xBar) ≤ ∑ i : Fin N, env i x :=
    hxBarMin x (mem_signVecFinset_iff.mpr hx)
  have h2 : (∑ i : Fin N, env i x) ≤ ∑ i : Fin N, w i :=
    Finset.sum_le_sum fun i _ ↦ henv_le x w hw i
  exact h1.trans h2

/-- Necessity of `CoversAllAntennas`: if some antenna $i_0 \in \{1,\dots,N\}$ has no cut in
$\setS$, then $w_{i_0}$ is unconstrained below, so the relaxed MILP problem `\eqref{eq:rel}` is
unbounded below and admits no optimal solution. -/
theorem not_exists_isRelaxedMILPOptimal_of_not_coversAllAntennas {N K : ℕ}
    (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    {S : Finset (Fin N × (Fin K → ℝ))} (hNotCov : ¬ CoversAllAntennas S) :
    ¬ ∃ xBar : Fin K → ℝ, ∃ wBar : Fin N → ℝ, IsRelaxedMILPOptimal H r σ S xBar wBar := by
  rw [coversAllAntennas_iff] at hNotCov
  push Not at hNotCov
  obtain ⟨i₀, hi₀⟩ := hNotCov
  rintro ⟨xBar, wBar, hOpt⟩
  rcases isRelaxedMILPOptimal_iff.mp hOpt with ⟨hFeas, hMin⟩
  rcases isRelaxedMILPFeasible_iff.mp hFeas with ⟨hxBar, hCuts⟩
  let w' : Fin N → ℝ := Function.update wBar i₀ (wBar i₀ - 1)
  have hFeas' : IsRelaxedMILPFeasible H r σ S xBar w' := by
    refine isRelaxedMILPFeasible_iff.mpr ⟨hxBar, fun c hc ↦ ?_⟩
    have hne : c.1 ≠ i₀ := by
      intro heq
      exact hi₀ c.2 (heq ▸ hc)
    simpa [w', Function.update_of_ne hne] using hCuts c hc
  have hLe := hMin xBar w' hFeas'
  have hSum : epigraphObj w' = epigraphObj wBar - 1 := by
    rw [epigraphObj_def, epigraphObj_def,
      Finset.sum_update_of_mem (Finset.mem_univ i₀), Finset.sdiff_singleton_eq_erase]
    have hsplit : (∑ i ∈ Finset.univ.erase i₀, wBar i) + wBar i₀ = ∑ i : Fin N, wBar i :=
      Finset.sum_erase_add Finset.univ wBar (Finset.mem_univ i₀)
    linarith
  linarith

/-- Exact characterization: the relaxed MILP problem `\eqref{eq:rel}` over $\setS$ admits an optimal
solution if and only if $\setS$ covers every antenna (`CoversAllAntennas S`). -/
theorem exists_isRelaxedMILPOptimal_iff {N K : ℕ}
    (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (S : Finset (Fin N × (Fin K → ℝ))) :
    (∃ xBar : Fin K → ℝ, ∃ wBar : Fin N → ℝ, IsRelaxedMILPOptimal H r σ S xBar wBar) ↔
      CoversAllAntennas S := by
  constructor
  · intro h
    by_contra hNotCov
    exact not_exists_isRelaxedMILPOptimal_of_not_coversAllAntennas H r σ hNotCov h
  · exact exists_isRelaxedMILPOptimal_of_coversAllAntennas H r σ

/-- Concrete counterexample for `OneBitMIMO_SPAWC_revision.tex` (lines 390 and 440,
`arXiv:2306.15167v1`): with $N = K = 1$, $\bH = [1]$, $\br = [1] \in \{-1, 1\}^1$, $\sigma = 1 > 0$,
and the valid subset $\setS = \varnothing \subseteq \setC$, the relaxed MILP `\eqref{eq:rel}` has
no optimal solution. -/
theorem counterexample_relaxedMILP_unbounded_empty :
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    let r : Fin 1 → ℝ := ![1]
    let S : Finset (Fin 1 × (Fin 1 → ℝ)) := ∅
    IsSignVec r ∧ S ⊆ fullCutFinset 1 1 ∧
      ¬ ∃ xBar : Fin 1 → ℝ, ∃ wBar : Fin 1 → ℝ, IsRelaxedMILPOptimal H r 1 S xBar wBar := by
  intro H r S
  refine ⟨isSignVec_iff.mpr fun i ↦ by fin_cases i; exact Or.inr rfl, Finset.empty_subset _, ?_⟩
  refine not_exists_isRelaxedMILPOptimal_of_not_coversAllAntennas H r 1 ?_
  rw [coversAllAntennas_iff]
  push Not
  exact ⟨0, fun _ h ↦ Finset.notMem_empty _ h⟩

/-! ### 3. Algorithm 1: violated cuts, multi-step execution, termination, and global optimality -/

/-- The set of violated constraint indices $\{(i, \bar{\bx}) \mid \bar{w}_i < g_i(\bar{\bx}),\
i = 1,\ldots,N\}$ identified at an iterate $(\bar{\bx}, \bar{\bw})$ in Algorithm 1 and Case (2.2)
of Algorithm 2. -/
def violatedCuts {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (xBar : Fin K → ℝ) (wBar : Fin N → ℝ) : Finset (Fin N × (Fin K → ℝ)) :=
  (Finset.univ.filter fun i : Fin N ↦ wBar i < antennaLoss H r σ i xBar).map
    ⟨fun i ↦ (i, xBar), fun _ _ h ↦ (Prod.mk.inj h).1⟩

/-- Defining formula for `violatedCuts`. -/
theorem violatedCuts_def {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (xBar : Fin K → ℝ) (wBar : Fin N → ℝ) :
    violatedCuts H r σ xBar wBar =
      (Finset.univ.filter fun i : Fin N ↦ wBar i < antennaLoss H r σ i xBar).map
        ⟨fun i ↦ (i, xBar), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
  rfl

@[simp, grind =]
theorem mem_violatedCuts_iff {N K : ℕ} {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {xBar : Fin K → ℝ} {wBar : Fin N → ℝ} {c : Fin N × (Fin K → ℝ)} :
    c ∈ violatedCuts H r σ xBar wBar ↔
      c.2 = xBar ∧ wBar c.1 < antennaLoss H r σ c.1 xBar := by
  rcases c with ⟨i, x⟩
  rw [violatedCuts_def, Finset.mem_map]
  constructor
  · rintro ⟨j, hj, heq⟩
    have hjlt : wBar j < antennaLoss H r σ j xBar := (Finset.mem_filter.mp hj).2
    have hpair : (j, xBar) = (i, x) := heq
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    exact ⟨rfl, hjlt⟩
  · rintro ⟨rfl, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩

/-- When $\bar{\bx} \in \{-1, 1\}^K$, every violated cut $(i, \bar{\bx})$ belongs to the full
constraint set $\setC$. -/
theorem violatedCuts_subset_fullCutFinset {N K : ℕ}
    (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    {xBar : Fin K → ℝ} (hxBar : IsSignVec xBar) (wBar : Fin N → ℝ) :
    violatedCuts H r σ xBar wBar ⊆ fullCutFinset N K := by
  intro c hc
  rw [mem_fullCutFinset_iff, (mem_violatedCuts_iff.mp hc).1]
  exact hxBar

/-- The set of violated cuts is empty if and only if $\bar{w}_i \ge g_i(\bar{\bx})$ holds for all
$i \in \{1,\ldots,N\}$. -/
theorem violatedCuts_eq_empty_iff {N K : ℕ}
    (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (xBar : Fin K → ℝ) (wBar : Fin N → ℝ) :
    violatedCuts H r σ xBar wBar = ∅ ↔ ∀ i : Fin N, antennaLoss H r σ i xBar ≤ wBar i := by
  simp only [Finset.ext_iff, mem_violatedCuts_iff, Finset.notMem_empty, iff_false, not_and,
    not_lt, Prod.forall]
  constructor
  · intro h i
    exact h i xBar rfl
  · rintro h i _ rfl
    exact h i

/-- The set of violated cuts is nonempty if and only if $\bar{w}_i < g_i(\bar{\bx})$ for some
$i \in \{1,\ldots,N\}$. -/
theorem violatedCuts_nonempty_iff {N K : ℕ}
    (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (xBar : Fin K → ℝ) (wBar : Fin N → ℝ) :
    (violatedCuts H r σ xBar wBar).Nonempty ↔
      ∃ i : Fin N, wBar i < antennaLoss H r σ i xBar := by
  rw [Finset.nonempty_iff_ne_empty, Ne, violatedCuts_eq_empty_iff]
  push Not
  rfl

/-- Every violated cut $(i, \bar{\bx})$ at an $\setS$-feasible solution $(\bar{\bx}, \bar{\bw})$ is
strictly new (disjoint from $\setS$), because any $(i, \bar{\bx}) \in \setS$ already forces
$\bar{w}_i \ge g_i(\bar{\bx})$. -/
theorem disjoint_violatedCuts_of_feasible {N K : ℕ}
    {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {S : Finset (Fin N × (Fin K → ℝ))} {xBar : Fin K → ℝ} {wBar : Fin N → ℝ}
    (hFeas : ∀ c ∈ S, antennaTangentCut H r σ c.1 c.2 xBar ≤ wBar c.1) :
    Disjoint S (violatedCuts H r σ xBar wBar) := by
  rw [Finset.disjoint_left]
  rintro ⟨i, x⟩ hS hViol
  obtain ⟨rfl, hlt⟩ := mem_violatedCuts_iff.mp hViol
  have hle : antennaLoss H r σ i x ≤ wBar i := by
    simpa using hFeas (i, x) hS
  exact hlt.not_ge hle

/-- Single-iteration constraint-set update
$\setS \leftarrow \setS \cup \{(i, \bar{\bx}) \mid \bar{w}_i < g_i(\bar{\bx}),\ i = 1,\ldots,N\}$
in Algorithm 1 and Case (2.2) of Algorithm 2. -/
def alg1StepUpdate {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (S : Finset (Fin N × (Fin K → ℝ))) (xBar : Fin K → ℝ) (wBar : Fin N → ℝ) :
    Finset (Fin N × (Fin K → ℝ)) :=
  S ∪ violatedCuts H r σ xBar wBar

/-- Defining formula for `alg1StepUpdate`. -/
theorem alg1StepUpdate_def {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (S : Finset (Fin N × (Fin K → ℝ))) (xBar : Fin K → ℝ) (wBar : Fin N → ℝ) :
    alg1StepUpdate H r σ S xBar wBar = S ∪ violatedCuts H r σ xBar wBar := by
  rfl

/-- Inclusion $\setS \subseteq \mathrm{alg1StepUpdate}(\setS, \bar{\bx}, \bar{\bw})$. -/
theorem subset_alg1StepUpdate {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (S : Finset (Fin N × (Fin K → ℝ))) (xBar : Fin K → ℝ) (wBar : Fin N → ℝ) :
    S ⊆ alg1StepUpdate H r σ S xBar wBar := by
  rw [alg1StepUpdate_def]
  exact Finset.subset_union_left

/-- When $\setS \subseteq \setC$ and $\bar{\bx} \in \{-1, 1\}^K$, the updated constraint set
remains a subset of $\setC$. -/
theorem alg1StepUpdate_subset_fullCutFinset {N K : ℕ}
    (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    {S : Finset (Fin N × (Fin K → ℝ))} (hS : S ⊆ fullCutFinset N K)
    {xBar : Fin K → ℝ} (hxBar : IsSignVec xBar) (wBar : Fin N → ℝ) :
    alg1StepUpdate H r σ S xBar wBar ⊆ fullCutFinset N K := by
  rw [alg1StepUpdate_def]
  exact Finset.union_subset hS (violatedCuts_subset_fullCutFinset H r σ hxBar wBar)

/-- In every non-terminal iteration of Algorithm 1 (or Case (2.2) of Algorithm 2), the cardinality
of the active constraint set $\setS$ strictly increases while remaining bounded by $N \cdot 2^K$. -/
theorem card_lt_card_alg1StepUpdate {N K : ℕ}
    {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {S : Finset (Fin N × (Fin K → ℝ))} {xBar : Fin K → ℝ} {wBar : Fin N → ℝ}
    (hS : S ⊆ fullCutFinset N K)
    (hxBar : IsSignVec xBar)
    (hFeas : ∀ c ∈ S, antennaTangentCut H r σ c.1 c.2 xBar ≤ wBar c.1)
    (hViol : ∃ i : Fin N, wBar i < antennaLoss H r σ i xBar) :
    S.card < (alg1StepUpdate H r σ S xBar wBar).card ∧
      (alg1StepUpdate H r σ S xBar wBar).card ≤ N * 2 ^ K := by
  have hDisj := disjoint_violatedCuts_of_feasible hFeas
  have hNe := (violatedCuts_nonempty_iff H r σ xBar wBar).mpr hViol
  have hCardPos : 0 < (violatedCuts H r σ xBar wBar).card := Finset.card_pos.mpr hNe
  have hCardUnion : (alg1StepUpdate H r σ S xBar wBar).card =
      S.card + (violatedCuts H r σ xBar wBar).card := by
    rw [alg1StepUpdate_def]
    exact Finset.card_union_of_disjoint hDisj
  have hSubFull := alg1StepUpdate_subset_fullCutFinset H r σ hS hxBar wBar
  have hLeFull : (alg1StepUpdate H r σ S xBar wBar).card ≤ N * 2 ^ K := by
    simpa [card_fullCutFinset] using Finset.card_le_card hSubFull
  exact ⟨by omega, hLeFull⟩

/-- Upon termination of Algorithm 1 (when no violated cuts remain), the current relaxed MILP
solution $(\bar{\bx}, \bar{\bw})$ is globally optimal for the full MILP problem and $\bar{\bx}$ is
globally optimal for the one-bit ML MIMO detection problem. -/
theorem alg1_terminates_optimal_of_empty_violatedCuts {N K : ℕ}
    {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {S : Finset (Fin N × (Fin K → ℝ))} {xBar : Fin K → ℝ} {wBar : Fin N → ℝ}
    (hBar : IsRelaxedMILPOptimal H r σ S xBar wBar)
    (hTerm : violatedCuts H r σ xBar wBar = ∅) :
    IsFullMILPOptimal H r σ xBar wBar ∧ IsMLOptimal H r σ xBar := by
  have hGe := (violatedCuts_eq_empty_iff H r σ xBar wBar).mp hTerm
  have hFull := fact_rex_optimal_of_ge hBar hGe
  exact ⟨hFull, (fact_rex_isMLOptimal_of_ge hBar hGe).1⟩

/-- Multi-step execution relation for **Algorithm 1**:
`Alg1Run H r σ S k xStar wStar` holds if starting from active cut set $\setS$, Algorithm 1
performs $k$ cut-addition iterations (solving `\eqref{eq:rel}` at each iteration and adding all
violated cuts `\eqref{eq:cons}`) before terminating with $(\bx^\star, \bw^\star)$. -/
inductive Alg1Run {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ) :
    Finset (Fin N × (Fin K → ℝ)) → ℕ → (Fin K → ℝ) → (Fin N → ℝ) → Prop
  | stop {S : Finset (Fin N × (Fin K → ℝ))} {xBar : Fin K → ℝ} {wBar : Fin N → ℝ}
      (hOpt : IsRelaxedMILPOptimal H r σ S xBar wBar)
      (hTerm : ∀ i : Fin N, antennaLoss H r σ i xBar ≤ wBar i) :
      Alg1Run H r σ S 0 xBar wBar
  | step {S : Finset (Fin N × (Fin K → ℝ))} {k : ℕ}
      {xBar xStar : Fin K → ℝ} {wBar wStar : Fin N → ℝ}
      (hOpt : IsRelaxedMILPOptimal H r σ S xBar wBar)
      (hViol : ∃ i : Fin N, wBar i < antennaLoss H r σ i xBar)
      (hNext : Alg1Run H r σ (alg1StepUpdate H r σ S xBar wBar) k xStar wStar) :
      Alg1Run H r σ S (k + 1) xStar wStar

/-- **Global Optimality of Algorithm 1**: every terminating execution of Algorithm 1 outputs a
global optimal solution $(\bx^\star, \bw^\star)$ to the full MILP problem `\eqref{eq:ML3}` and a
global optimal solution $\bx^\star$ to the one-bit ML detection problem `\eqref{eq:ML}`. -/
theorem Alg1Run.optimal {N K : ℕ} {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {S : Finset (Fin N × (Fin K → ℝ))} {k : ℕ} {xStar : Fin K → ℝ} {wStar : Fin N → ℝ}
    (hRun : Alg1Run H r σ S k xStar wStar) :
    IsFullMILPOptimal H r σ xStar wStar ∧ IsMLOptimal H r σ xStar := by
  induction hRun with
  | stop hOpt hTerm =>
    exact ⟨fact_rex_optimal_of_ge hOpt hTerm, (fact_rex_isMLOptimal_of_ge hOpt hTerm).1⟩
  | step _ _ _ ih =>
    exact ih

/-- **Finite-Iteration Bound for Algorithm 1**: starting from any $\setS \subseteq \setC$, every
execution of Algorithm 1 performs at most $N \cdot 2^K - |\setS|$ cut-addition iterations. -/
theorem Alg1Run.steps_le {N K : ℕ} {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {S : Finset (Fin N × (Fin K → ℝ))} {k : ℕ} {xStar : Fin K → ℝ} {wStar : Fin N → ℝ}
    (hRun : Alg1Run H r σ S k xStar wStar) (hS : S ⊆ fullCutFinset N K) :
    k ≤ N * 2 ^ K - S.card := by
  induction hRun with
  | stop _ _ => exact Nat.zero_le _
  | @step S' k' xBar xStar wBar wStar hOpt hViol _ ih =>
    rcases isRelaxedMILPFeasible_iff.mp (isRelaxedMILPOptimal_iff.mp hOpt).1 with ⟨hxBar, hCuts⟩
    have hSub' := alg1StepUpdate_subset_fullCutFinset H r σ hS hxBar wBar
    have hCard := card_lt_card_alg1StepUpdate hS hxBar hCuts hViol
    have hk := ih hSub'
    omega

/-- **End-to-End Finite Termination and Convergence of Algorithm 1**: starting from any active cut
subset $\setS_0 \subseteq \setC$ covering all $N$ antennas, Algorithm 1 terminates in at most
$N \cdot 2^K - |\setS_0|$ cut-addition iterations and produces an exact global optimal solution
$(\bx^\star, \bw^\star)$ to `\eqref{eq:ML3}` and `\eqref{eq:ML}`. -/
theorem exists_alg1Run {N K : ℕ}
    (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    {S₀ : Finset (Fin N × (Fin K → ℝ))}
    (hS₀ : S₀ ⊆ fullCutFinset N K) (hCov : CoversAllAntennas S₀) :
    ∃ k : ℕ, ∃ xStar : Fin K → ℝ, ∃ wStar : Fin N → ℝ,
      k ≤ N * 2 ^ K - S₀.card ∧
        Alg1Run H r σ S₀ k xStar wStar ∧
        IsFullMILPOptimal H r σ xStar wStar ∧
        IsMLOptimal H r σ xStar := by
  suffices hGen : ∀ m : ℕ, ∀ S : Finset (Fin N × (Fin K → ℝ)),
      S ⊆ fullCutFinset N K → CoversAllAntennas S → N * 2 ^ K - S.card ≤ m →
      ∃ k xStar wStar, Alg1Run H r σ S k xStar wStar by
    obtain ⟨k, xStar, wStar, hRun⟩ := hGen (N * 2 ^ K - S₀.card) S₀ hS₀ hCov le_rfl
    have hOpt := hRun.optimal
    exact ⟨k, xStar, wStar, hRun.steps_le hS₀, hRun, hOpt.1, hOpt.2⟩
  intro m
  induction m with
  | zero =>
    intro S hS hCovS hm
    obtain ⟨xBar, wBar, hOpt⟩ := exists_isRelaxedMILPOptimal_of_coversAllAntennas H r σ hCovS
    rcases isRelaxedMILPFeasible_iff.mp (isRelaxedMILPOptimal_iff.mp hOpt).1 with ⟨hxBar, hCuts⟩
    by_cases hAll : ∀ i : Fin N, antennaLoss H r σ i xBar ≤ wBar i
    · exact ⟨0, xBar, wBar, Alg1Run.stop hOpt hAll⟩
    · push Not at hAll
      have hCard := card_lt_card_alg1StepUpdate hS hxBar hCuts hAll
      omega
  | succ m ih =>
    intro S hS hCovS hm
    obtain ⟨xBar, wBar, hOpt⟩ := exists_isRelaxedMILPOptimal_of_coversAllAntennas H r σ hCovS
    rcases isRelaxedMILPFeasible_iff.mp (isRelaxedMILPOptimal_iff.mp hOpt).1 with ⟨hxBar, hCuts⟩
    by_cases hAll : ∀ i : Fin N, antennaLoss H r σ i xBar ≤ wBar i
    · exact ⟨0, xBar, wBar, Alg1Run.stop hOpt hAll⟩
    · push Not at hAll
      have hSub' := alg1StepUpdate_subset_fullCutFinset H r σ hS hxBar wBar
      have hCov' := hCovS.mono (subset_alg1StepUpdate H r σ S xBar wBar)
      have hCard := card_lt_card_alg1StepUpdate hS hxBar hCuts hAll
      obtain ⟨k, xStar, wStar, hNext⟩ := ih _ hSub' hCov' (by omega)
      exact ⟨k + 1, xStar, wStar, Alg1Run.step hOpt hAll hNext⟩

end Papers.arxiv_2306_15167

end
