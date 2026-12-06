module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Isfakul Anam, Tuyen Vu, "An Advanced
   Fuel Efficiency Optimization Model with Fractional Programming", arXiv:2310.17913,
   https://arxiv.org/abs/2310.17913. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Fractional.HyperbolicCut
import Papers.arxiv_2310_17913.NetworkModel

/-!
# Alternating Hyperbolic Cutting-Plane Algorithm and Conic Quadratic Embeddings

Formalizes Section 3 (Algorithm 1, Equations (29)–(30),
and the rotated/general quadratic cone reformulations) of Md Isfakul Anam
and Tuyen Vu, *An Advanced Fuel Efficiency Optimization Model with Fractional Programming*
(`arXiv:2310.17913`).

## Main declarations

- `Papers.arxiv_2310_17913.primalSubproblemObj`: fixed-multiplier primal subproblem objective
  (Equation (29)).
- `Papers.arxiv_2310_17913.multiplierSubproblemObj`: fixed-dispatch multiplier subproblem
  objective (Equation (30)).
- `Papers.arxiv_2310_17913.IsAlgorithm1Trajectory`: formal specification of Algorithm 1 with exact
  Eq. (30) multiplier optimality (`IsMinOn multiplierSubproblemObj`), Eq. (29) primal descent,
  and Step 4 hyperbolic cut accumulation.
- `Papers.arxiv_2310_17913.algorithm1_multiplier_eq_optRatio`: proves that Eq. (30) optimality
  in `IsAlgorithm1Trajectory` forces `(ζ k i, β k i)` to equal `(optRatioZeta, optRatioBeta)`.
- `Papers.arxiv_2310_17913.algorithm1_monotone_descent`: monotone non-increase (`Antitone`) of
  the sum-of-ratios objective along Algorithm 1 trajectories.
- `Papers.arxiv_2310_17913.algorithm1_cut_valid_and_separating`: validity of every generated
  Konno–Kuno–Yajima hyperbolic cut on `{1 ≤ ζ * β}` and strict separation of infeasible iterates
  with `ζ * β < 1`.
- `Papers.arxiv_2310_17913.algorithm1_fixedPoint_stationarity`: stationarity of the numerator-
  denominator products and multipliers upon zero objective change.
- `Papers.arxiv_2310_17913.IsCuttingPlaneTrajectory`: active outer-approximation cutting-plane
  trajectory where Step 2 solves Eq. (30) over `IsHyperbolicCutFeasible (cuts k i)` and Step 4
  actively separates violated iterates (`ζ k i * β k i < 1`), with non-vacuity witness
  `cuttingPlane_nonvacuity_witness`.
- `Papers.arxiv_2310_17913.hyperbolicConstraint_mem_rotatedCone_iff`: rotated second-order cone
  representation of $\zeta_i \beta_i \ge 1$ in `ProperCone.rotatedSecondOrderCone`.
- `Papers.arxiv_2310_17913.epigraphSq_mem_rotatedCone_iff`: rotated second-order cone
  representation of quadratic epigraph constraints $u^2 \le s$.
- `Papers.arxiv_2310_17913.branchCone_mem_rotatedCone_iff`: rotated second-order cone
  representation of the branch power-flow cone $W_R^2 + W_I^2 \le 2 u_i u_k$.

## Source correspondence

Corresponds to `main.tex` Section 3, Equations (29)–(30), Algorithm 1,
and the general/rotated quadratic cone definitions (`Q^n` and `Q_r^n`).

## Formalization notes

In Algorithm 1 (lines 348–352), Step 3 is omitted from step numbering,
Step 4 reuses the iterate symbols $(\zeta_i, \beta_i)$ for both the cutting-plane variables and
the reference point, and Step 5 writes "return to step 0" (meaning Step 1 after initializing
$i = 0$ once). `IsAlgorithm1Trajectory` models the exact alternating Eq. (29)–Eq. (30) loop
where Eq. (30) optimality over $\{\zeta_i > 0, \beta_i > 0, \zeta_i \beta_i \ge 1\}$ implies
the closed-form ratio multipliers (`algorithm1_multiplier_eq_optRatio`), while
`IsCuttingPlaneTrajectory` models the outer-approximation cutting-plane reading in which Eq. (30)
is solved over `IsHyperbolicCutFeasible (cuts k i)` and Step 4 actively separates any violated
iterate with $\zeta_i^{(k)} \beta_i^{(k)} < 1$.
-/

public section

namespace Papers.arxiv_2310_17913

open PaperLib

/-! ### 1. Alternating subproblems and Algorithm 1 cutting-plane trajectories -/

/-- **Equation (29)**: primal convex subproblem objective
$F(x; \zeta, \beta) = \frac{1}{2} \sum_{i \in \iota} [\zeta_i A_i(x)^2 + \beta_i (1 / B_i(x))^2]$
for fixed hyperbolic multipliers $(\zeta, \beta)$. -/
@[expose] noncomputable def primalSubproblemObj {α ι : Type*} [Fintype ι]
    (A B : α → ι → ℝ) (ζ β : ι → ℝ) (x : α) : ℝ :=
  Optimization.hyperbolicAuxObj (A x) (fun i ↦ 1 / B x i) ζ β

lemma primalSubproblemObj_def {α ι : Type*} [Fintype ι]
    (A B : α → ι → ℝ) (ζ β : ι → ℝ) :
    primalSubproblemObj A B ζ β =
      fun x ↦ Optimization.hyperbolicAuxObj (A x) (fun i ↦ 1 / B x i) ζ β := rfl

@[simp, grind =]
lemma primalSubproblemObj_apply {α ι : Type*} [Fintype ι]
    (A B : α → ι → ℝ) (ζ β : ι → ℝ) (x : α) :
    primalSubproblemObj A B ζ β x =
      Optimization.hyperbolicAuxObj (A x) (fun i ↦ 1 / B x i) ζ β := rfl

/-- **Equation (30)**: auxiliary multiplier subproblem objective
$F_{\mathrm{aux}}(\zeta, \beta) = \frac{1}{2} \sum_{i \in \iota}
[\zeta_i A_i(x^*)^2 + \beta_i (1 / B_i(x^*))^2]$ for a fixed iterate $x^*$. -/
@[expose] noncomputable def multiplierSubproblemObj {α ι : Type*} [Fintype ι]
    (A B : α → ι → ℝ) (xStar : α) (ζ β : ι → ℝ) : ℝ :=
  Optimization.hyperbolicAuxObj (A xStar) (fun i ↦ 1 / B xStar i) ζ β

lemma multiplierSubproblemObj_def {α ι : Type*} [Fintype ι]
    (A B : α → ι → ℝ) (xStar : α) :
    multiplierSubproblemObj A B xStar =
      fun ζ β ↦ Optimization.hyperbolicAuxObj (A xStar) (fun i ↦ 1 / B xStar i) ζ β := rfl

@[simp, grind =]
lemma multiplierSubproblemObj_apply {α ι : Type*} [Fintype ι]
    (A B : α → ι → ℝ) (xStar : α) (ζ β : ι → ℝ) :
    multiplierSubproblemObj A B xStar ζ β =
      Optimization.hyperbolicAuxObj (A xStar) (fun i ↦ 1 / B xStar i) ζ β := rfl

/-- Symmetry between primal subproblem (Equation (29)) and auxiliary multiplier subproblem
(Equation (30)). -/
theorem primalSubproblemObj_eq_multiplierSubproblemObj {α ι : Type*} [Fintype ι]
    (A B : α → ι → ℝ) (x : α) (ζ β : ι → ℝ) :
    primalSubproblemObj A B ζ β x = multiplierSubproblemObj A B x ζ β := rfl

/-- **Algorithm 1 trajectory predicate**: models the iterative alternating primal-multiplier loop
solving Equations (29) and (30) with hyperbolic cut accumulation:
- At step $k$, $(\zeta^{(k)}, \beta^{(k)})$ is hyperbolic-feasible ($0 < \zeta_i^{(k)}$,
  $0 < \beta_i^{(k)}$, $1 \le \zeta_i^{(k)} \beta_i^{(k)}$) and globally minimizes the Equation
  (30) multiplier subproblem `multiplierSubproblemObj A B (x k)` (Step 2);
- Step 1 selects $x^{(k+1)} \in X$ decreasing the Equation (29) primal subproblem objective
  $F(\cdot; \zeta^{(k)}, \beta^{(k)})$ relative to $x^{(k)}$;
- Step 4 updates each component's hyperbolic cut set $S_{k+1, i} = \mathrm{insert}\;
  (\zeta_i^{(k)}, \beta_i^{(k)})\; S_{k, i}$. -/
@[expose] def IsAlgorithm1Trajectory {α ι : Type*} [Fintype ι]
    (A B : α → ι → ℝ) (X : Set α)
    (x : ℕ → α) (ζ β : ℕ → ι → ℝ) (cuts : ℕ → ι → Set (ℝ × ℝ)) : Prop :=
  (∀ k, x k ∈ X) ∧
  (∀ k i, 0 < ζ k i ∧ 0 < β k i ∧ 1 ≤ ζ k i * β k i) ∧
  (∀ k, IsMinOn (fun p : (ι → ℝ) × (ι → ℝ) ↦ multiplierSubproblemObj A B (x k) p.1 p.2)
    {p | ∀ i, 0 < p.1 i ∧ 0 < p.2 i ∧ 1 ≤ p.1 i * p.2 i} (ζ k, β k)) ∧
  (∀ k, primalSubproblemObj A B (ζ k) (β k) (x (k + 1)) ≤
    primalSubproblemObj A B (ζ k) (β k) (x k)) ∧
  (∀ k i, cuts (k + 1) i = insert (ζ k i, β k i) (cuts k i))

/-- **Derived closed-form multipliers from Equation (30) optimality**: along any
`IsAlgorithm1Trajectory` with $A_i(x^{(k)}) > 0$ and $B_i(x^{(k)}) > 0$, global optimality of
$(\zeta^{(k)}, \beta^{(k)})$ for `multiplierSubproblemObj A B (x k)` forces
$\zeta_i^{(k)} = \mathrm{optRatioZeta}(A_i(x^{(k)}), B_i(x^{(k)}))$ and
$\beta_i^{(k)} = \mathrm{optRatioBeta}(A_i(x^{(k)}), B_i(x^{(k)}))$. -/
theorem algorithm1_multiplier_eq_optRatio {α ι : Type*} [Fintype ι]
    {A B : α → ι → ℝ} {X : Set α} {x : ℕ → α} {ζ β : ℕ → ι → ℝ} {cuts : ℕ → ι → Set (ℝ × ℝ)}
    (hA : ∀ k i, 0 < A (x k) i) (hB : ∀ k i, 0 < B (x k) i)
    (htraj : IsAlgorithm1Trajectory A B X x ζ β cuts) (k : ℕ) (i : ι) :
    ζ k i = Optimization.optRatioZeta (A (x k) i) (B (x k) i) ∧
      β k i = Optimization.optRatioBeta (A (x k) i) (B (x k) i) := by
  obtain ⟨_, hmult, hmin, _, _⟩ := htraj
  let ζOpt : ι → ℝ := fun j ↦ Optimization.optRatioZeta (A (x k) j) (B (x k) j)
  let βOpt : ι → ℝ := fun j ↦ Optimization.optRatioBeta (A (x k) j) (B (x k) j)
  have hopt_mem : (ζOpt, βOpt) ∈ {p : (ι → ℝ) × (ι → ℝ) |
      ∀ j, 0 < p.1 j ∧ 0 < p.2 j ∧ 1 ≤ p.1 j * p.2 j} := fun j ↦
    ⟨Optimization.optRatioZeta_pos (hA k j) (hB k j),
      Optimization.optRatioBeta_pos (hA k j) (hB k j),
      (Optimization.optRatioZeta_mul_optRatioBeta (hA k j).ne' (hB k j).ne').ge⟩
  have hle_opt := hmin k hopt_mem
  change multiplierSubproblemObj A B (x k) (ζ k) (β k) ≤
    multiplierSubproblemObj A B (x k) ζOpt βOpt at hle_opt
  rw [multiplierSubproblemObj_apply, multiplierSubproblemObj_apply,
    Optimization.hyperbolicAuxObj_optRatio_self
      (fun j ↦ (hA k j).ne') (fun j ↦ (hB k j).ne')] at hle_opt
  rw [Optimization.hyperbolicAuxObj_apply] at hle_opt
  have hterm_le : ∀ j, A (x k) j / B (x k) j ≤
      Optimization.hyperbolicAuxTerm (A (x k) j) (1 / B (x k) j) (ζ k j) (β k j) := fun j ↦
    Optimization.div_le_hyperbolicAuxTerm_one_div (A (x k) j) (B (x k) j)
      (hmult k j).1.le (hmult k j).2.1.le (hmult k j).2.2
  have hterm_eq : Optimization.hyperbolicAuxTerm (A (x k) i) (1 / B (x k) i) (ζ k i) (β k i) =
      A (x k) i * (1 / B (x k) i) := by
    rw [← div_eq_mul_one_div]
    refine le_antisymm ?_ (hterm_le i)
    by_contra hlt
    push Not at hlt
    have hsum_lt :
        ∑ j : ι, A (x k) j / B (x k) j <
          ∑ j : ι, Optimization.hyperbolicAuxTerm (A (x k) j) (1 / B (x k) j) (ζ k j) (β k j) :=
      Finset.sum_lt_sum (fun j _ ↦ hterm_le j) ⟨i, Finset.mem_univ i, hlt⟩
    linarith
  have heq_aux := (Optimization.hyperbolicAuxTerm_eq_mul_iff (hA k i)
    (one_div_pos.mpr (hB k i)) (hmult k i).1.le (hmult k i).2.1.le (hmult k i).2.2).mp hterm_eq
  rw [← Optimization.optRatioZeta_eq_optAuxZeta_one_div,
    ← Optimization.optRatioBeta_eq_optAuxBeta_one_div] at heq_aux
  exact heq_aux

/-- **Monotone objective descent of Algorithm 1**: along any Algorithm 1 trajectory with
strictly positive numerators and denominators, the sum-of-ratios objective
$k \mapsto \sum_{i \in \iota} A_i(x^{(k)}) / B_i(x^{(k)})$ is antitone (`Antitone`). -/
theorem algorithm1_monotone_descent {α ι : Type*} [Fintype ι]
    {A B : α → ι → ℝ} {X : Set α} {x : ℕ → α} {ζ β : ℕ → ι → ℝ} {cuts : ℕ → ι → Set (ℝ × ℝ)}
    (hA : ∀ k i, 0 < A (x k) i) (hB : ∀ k i, 0 < B (x k) i)
    (htraj : IsAlgorithm1Trajectory A B X x ζ β cuts) :
    Antitone (fun k ↦ ∑ i, A (x k) i / B (x k) i) := by
  have hζ : ∀ k i, ζ k i = Optimization.optRatioZeta (A (x k) i) (B (x k) i) :=
    fun k i ↦ (algorithm1_multiplier_eq_optRatio hA hB htraj k i).1
  have hβ : ∀ k i, β k i = Optimization.optRatioBeta (A (x k) i) (B (x k) i) :=
    fun k i ↦ (algorithm1_multiplier_eq_optRatio hA hB htraj k i).2
  obtain ⟨_, _, _, hstep, _⟩ := htraj
  refine Optimization.alternating_sum_div_antitone hA hB fun k ↦ ?_
  have hζk : ζ k = fun i ↦ Optimization.optRatioZeta (A (x k) i) (B (x k) i) := funext (hζ k)
  have hβk : β k = fun i ↦ Optimization.optRatioBeta (A (x k) i) (B (x k) i) := funext (hβ k)
  have hk := hstep k
  simp only [primalSubproblemObj_apply, hζk, hβk] at hk
  exact hk

/-- **Cut-set accumulation containment**: at iteration $k$, every generator pair
$(\zeta_i^{(j)}, \beta_i^{(j)})$ with $j < k$ belongs to `cuts k i`. -/
theorem mem_cuts_of_lt {α ι : Type*} [Fintype ι]
    {A B : α → ι → ℝ} {X : Set α} {x : ℕ → α} {ζ β : ℕ → ι → ℝ} {cuts : ℕ → ι → Set (ℝ × ℝ)}
    (htraj : IsAlgorithm1Trajectory A B X x ζ β cuts) {j k : ℕ} (hjk : j < k) (i : ι) :
    (ζ j i, β j i) ∈ cuts k i := by
  obtain ⟨_, _, _, _, hcuts⟩ := htraj
  induction k with
  | zero => omega
  | succ m ih =>
    rw [hcuts m i]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | rfl
    · exact Set.mem_insert_of_mem _ (ih hlt)
    · exact Set.mem_insert _ _

/-- **Hyperbolic cut soundness and separation (Algorithm 1, Step 4)**:
1. Every cut $l_{k,i}(\zeta, \beta) \le 0$ generated at positive multipliers
   $(\zeta_i^{(k)}, \beta_i^{(k)})$ holds for all hyperbolic-feasible pairs $(\zeta, \beta)$ with
   $\zeta \ge 0$, $\beta \ge 0$, and $1 \le \zeta \beta$;
2. Any violated outer-approximation iterate $(\tilde{\zeta}, \tilde{\beta})$ with
   $0 < \tilde{\zeta}$, $0 < \tilde{\beta}$, and $\tilde{\zeta} \tilde{\beta} < 1$ is strictly
   separated ($0 < l(\tilde{\zeta}, \tilde{\beta})$) and eliminated once inserted into the cut
   set. -/
theorem algorithm1_cut_valid_and_separating {ζ₀ β₀ : ℝ} (hζ₀ : 0 < ζ₀) (hβ₀ : 0 < β₀) :
    (∀ ζ β : ℝ, 0 ≤ ζ → 0 ≤ β → 1 ≤ ζ * β → Optimization.hyperbolicCut ζ₀ β₀ ζ β ≤ 0) ∧
      (ζ₀ * β₀ < 1 →
        0 < Optimization.hyperbolicCut ζ₀ β₀ ζ₀ β₀ ∧
          ∀ S : Set (ℝ × ℝ), ¬ Optimization.IsHyperbolicCutFeasible (insert (ζ₀, β₀) S) ζ₀ β₀) := by
  refine ⟨fun ζ β hζ hβ hζβ ↦ Optimization.hyperbolicCut_nonpos_of_one_le_mul hζ₀ hβ₀ hζ hβ hζβ,
    fun hlt ↦ ⟨Optimization.hyperbolicCut_self_pos_of_mul_lt_one hζ₀ hβ₀ hlt,
      fun S ↦ Optimization.not_isHyperbolicCutFeasible_insert_self S hζ₀ hβ₀ hlt⟩⟩

/-- **Fixed-point stationarity of Algorithm 1**: if step $k$ yields zero sum-of-ratios decrease
$\sum_i A_i(x^{(k+1)}) / B_i(x^{(k+1)}) = \sum_i A_i(x^{(k)}) / B_i(x^{(k)})$, then
$A_i(x^{(k+1)}) B_i(x^{(k+1)}) = A_i(x^{(k)}) B_i(x^{(k)})$ and the multipliers $(\zeta_i, \beta_i)$
remain stationary at every index $i$. -/
theorem algorithm1_fixedPoint_stationarity {α ι : Type*} [Fintype ι]
    {A B : α → ι → ℝ} {X : Set α} {x : ℕ → α} {ζ β : ℕ → ι → ℝ} {cuts : ℕ → ι → Set (ℝ × ℝ)}
    (hA : ∀ k i, 0 < A (x k) i) (hB : ∀ k i, 0 < B (x k) i)
    (htraj : IsAlgorithm1Trajectory A B X x ζ β cuts) (k : ℕ)
    (heq : ∑ i, A (x (k + 1)) i / B (x (k + 1)) i = ∑ i, A (x k) i / B (x k) i) (i : ι) :
    A (x (k + 1)) i * B (x (k + 1)) i = A (x k) i * B (x k) i ∧
      ζ (k + 1) i = ζ k i ∧ β (k + 1) i = β k i := by
  have hζ : ∀ m j, ζ m j = Optimization.optRatioZeta (A (x m) j) (B (x m) j) :=
    fun m j ↦ (algorithm1_multiplier_eq_optRatio hA hB htraj m j).1
  have hβ : ∀ m j, β m j = Optimization.optRatioBeta (A (x m) j) (B (x m) j) :=
    fun m j ↦ (algorithm1_multiplier_eq_optRatio hA hB htraj m j).2
  obtain ⟨_, _, _, hstep, _⟩ := htraj
  have hζk : ζ k = fun j ↦ Optimization.optRatioZeta (A (x k) j) (B (x k) j) := funext (hζ k)
  have hβk : β k = fun j ↦ Optimization.optRatioBeta (A (x k) j) (B (x k) j) := funext (hβ k)
  have hk := hstep k
  simp only [primalSubproblemObj_apply, hζk, hβk] at hk
  have hmul := Optimization.alternating_fixedPoint_mul_eq (hA k) (hB k) (hB (k + 1)) hk heq i
  have hopt := Optimization.alternating_fixedPoint_optRatio_eq (hA k) (hB k) (hB (k + 1)) hk heq i
  refine ⟨hmul, ?_, ?_⟩
  · rw [hζ (k + 1), hζ k]
    exact hopt.1
  · rw [hβ (k + 1), hβ k]
    exact hopt.2

/-- **Active outer-approximation cutting-plane trajectory for Algorithm 1**: models the reading of
Algorithm 1 (Steps 1–5) in which Step 2 minimizes the Equation (30) subproblem over the current
outer-approximated cut region `IsHyperbolicCutFeasible (cuts k i)` (so iterates may violate
$\zeta_i^{(k)} \beta_i^{(k)} \ge 1$) and Step 4 actively cuts off violated iterates by inserting
$(\zeta_i^{(k)}, \beta_i^{(k)})$ into `cuts (k + 1) i`. -/
@[expose] def IsCuttingPlaneTrajectory {α ι : Type*} [Fintype ι]
    (A B : α → ι → ℝ) (X : Set α)
    (x : ℕ → α) (ζ β : ℕ → ι → ℝ) (cuts : ℕ → ι → Set (ℝ × ℝ)) : Prop :=
  (∀ k, x k ∈ X) ∧
  (∀ i, cuts 0 i ⊆ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}) ∧
  (∀ k i, 0 < ζ k i ∧ 0 < β k i ∧
    Optimization.IsHyperbolicCutFeasible (cuts k i) (ζ k i) (β k i)) ∧
  (∀ k, IsMinOn (fun p : (ι → ℝ) × (ι → ℝ) ↦ multiplierSubproblemObj A B (x k) p.1 p.2)
    {p | ∀ i, 0 < p.1 i ∧ 0 < p.2 i ∧
      Optimization.IsHyperbolicCutFeasible (cuts k i) (p.1 i) (p.2 i)} (ζ k, β k)) ∧
  (∀ k, primalSubproblemObj A B (ζ k) (β k) (x (k + 1)) ≤
    primalSubproblemObj A B (ζ k) (β k) (x k)) ∧
  (∀ k i, cuts (k + 1) i = insert (ζ k i, β k i) (cuts k i))

/-- Every cut point accumulated along an `IsCuttingPlaneTrajectory` remains strictly positive. -/
theorem cuttingPlane_cuts_pos {α ι : Type*} [Fintype ι]
    {A B : α → ι → ℝ} {X : Set α} {x : ℕ → α} {ζ β : ℕ → ι → ℝ} {cuts : ℕ → ι → Set (ℝ × ℝ)}
    (htraj : IsCuttingPlaneTrajectory A B X x ζ β cuts) (k : ℕ) (i : ι) :
    cuts k i ⊆ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by
  obtain ⟨_, h0, hfeas, _, _, hcuts⟩ := htraj
  induction k with
  | zero => exact h0 i
  | succ m ih =>
    rw [hcuts m i]
    rintro p (rfl | hp)
    · exact ⟨(hfeas m i).1, (hfeas m i).2.1⟩
    · exact ih hp

/-- **Valid outer approximation along cutting-plane trajectories**: every true hyperbolic-feasible
pair `(ζ', β')` (`0 ≤ ζ'`, `0 ≤ β'`, `1 ≤ ζ' * β'`) satisfies `IsHyperbolicCutFeasible (cuts k i)`
at every iteration `k` and component `i`. -/
theorem cuttingPlane_valid_outerApprox {α ι : Type*} [Fintype ι]
    {A B : α → ι → ℝ} {X : Set α} {x : ℕ → α} {ζ β : ℕ → ι → ℝ} {cuts : ℕ → ι → Set (ℝ × ℝ)}
    (htraj : IsCuttingPlaneTrajectory A B X x ζ β cuts) (k : ℕ) (i : ι)
    {ζ' β' : ℝ} (hζ' : 0 ≤ ζ') (hβ' : 0 ≤ β') (h1 : 1 ≤ ζ' * β') :
    Optimization.IsHyperbolicCutFeasible (cuts k i) ζ' β' :=
  Optimization.isHyperbolicCutFeasible_of_one_le_mul (cuttingPlane_cuts_pos htraj k i) hζ' hβ' h1

/-- **Active separation along cutting-plane trajectories**: whenever an iterate `(ζ k i, β k i)`
violates `1 ≤ ζ k i * β k i`, Step 4 strictly separates `(ζ k i, β k i)` from `cuts (k + 1) i`
and forces every subsequent iterate `m > k` to satisfy the generated cut and differ from
`(ζ k i, β k i)`. -/
theorem cuttingPlane_active_separation {α ι : Type*} [Fintype ι]
    {A B : α → ι → ℝ} {X : Set α} {x : ℕ → α} {ζ β : ℕ → ι → ℝ} {cuts : ℕ → ι → Set (ℝ × ℝ)}
    (htraj : IsCuttingPlaneTrajectory A B X x ζ β cuts) (k : ℕ) (i : ι)
    (hlt : ζ k i * β k i < 1) :
    0 < Optimization.hyperbolicCut (ζ k i) (β k i) (ζ k i) (β k i) ∧
      ¬ Optimization.IsHyperbolicCutFeasible (cuts (k + 1) i) (ζ k i) (β k i) ∧
      ∀ m : ℕ, k < m →
        Optimization.hyperbolicCut (ζ k i) (β k i) (ζ m i) (β m i) ≤ 0 ∧
        (ζ m i, β m i) ≠ (ζ k i, β k i) := by
  have hfeas := htraj.2.2.1
  have hcuts := htraj.2.2.2.2.2
  have hpos := Optimization.hyperbolicCut_self_pos_of_mul_lt_one (hfeas k i).1 (hfeas k i).2.1 hlt
  have hsep : ¬ Optimization.IsHyperbolicCutFeasible (cuts (k + 1) i) (ζ k i) (β k i) := by
    rw [hcuts k i]
    exact Optimization.not_isHyperbolicCutFeasible_insert_self (cuts k i)
      (hfeas k i).1 (hfeas k i).2.1 hlt
  refine ⟨hpos, hsep, fun m hm ↦ ?_⟩
  have hmem : (ζ k i, β k i) ∈ cuts m i := by
    induction m with
    | zero => omega
    | succ r ih =>
      rw [hcuts r i]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt' | rfl
      · exact Set.mem_insert_of_mem _ (ih hlt')
      · exact Set.mem_insert _ _
  have hcut_le : Optimization.hyperbolicCut (ζ k i) (β k i) (ζ m i) (β m i) ≤ 0 :=
    (hfeas m i).2.2.2.2 (ζ k i, β k i) hmem
  refine ⟨hcut_le, fun heq ↦ ?_⟩
  have hζeq : ζ m i = ζ k i := congrArg Prod.fst heq
  have hβeq : β m i = β k i := congrArg Prod.snd heq
  rw [hζeq, hβeq] at hcut_le
  linarith

/-- **Lower bound and exactness on feasible termination**: along an `IsCuttingPlaneTrajectory`
with `0 < A (x k) i` and `0 < B (x k) i`, the cut-relaxed multiplier subproblem value lower-bounds
the true sum-of-ratios value at `x k`; if moreover `1 ≤ ζ k i * β k i` holds for every `i`, then
the gap vanishes and `(ζ k i, β k i)` equals the exact closed-form multipliers. -/
theorem cuttingPlane_multiplierObj_le_sumOfRatios {α ι : Type*} [Fintype ι]
    {A B : α → ι → ℝ} {X : Set α} {x : ℕ → α} {ζ β : ℕ → ι → ℝ} {cuts : ℕ → ι → Set (ℝ × ℝ)}
    {k : ℕ} (hA : ∀ i, 0 < A (x k) i) (hB : ∀ i, 0 < B (x k) i)
    (htraj : IsCuttingPlaneTrajectory A B X x ζ β cuts) :
    multiplierSubproblemObj A B (x k) (ζ k) (β k) ≤ ∑ i, A (x k) i / B (x k) i ∧
      ((∀ i, 1 ≤ ζ k i * β k i) →
        multiplierSubproblemObj A B (x k) (ζ k) (β k) = ∑ i, A (x k) i / B (x k) i ∧
        ∀ i, ζ k i = Optimization.optRatioZeta (A (x k) i) (B (x k) i) ∧
          β k i = Optimization.optRatioBeta (A (x k) i) (B (x k) i)) := by
  have hfeas := htraj.2.2.1
  have hmin := htraj.2.2.2.1
  let ζOpt : ι → ℝ := fun i ↦ Optimization.optRatioZeta (A (x k) i) (B (x k) i)
  let βOpt : ι → ℝ := fun i ↦ Optimization.optRatioBeta (A (x k) i) (B (x k) i)
  have hopt_mem : (ζOpt, βOpt) ∈ {p : (ι → ℝ) × (ι → ℝ) |
      ∀ i, 0 < p.1 i ∧ 0 < p.2 i ∧
        Optimization.IsHyperbolicCutFeasible (cuts k i) (p.1 i) (p.2 i)} := by
    intro i
    have hζp := Optimization.optRatioZeta_pos (hA i) (hB i)
    have hβp := Optimization.optRatioBeta_pos (hA i) (hB i)
    have hmul : 1 ≤ ζOpt i * βOpt i :=
      (Optimization.optRatioZeta_mul_optRatioBeta (hA i).ne' (hB i).ne').ge
    exact ⟨hζp, hβp, cuttingPlane_valid_outerApprox htraj k i hζp.le hβp.le hmul⟩
  have hle := hmin k hopt_mem
  change multiplierSubproblemObj A B (x k) (ζ k) (β k) ≤
    multiplierSubproblemObj A B (x k) ζOpt βOpt at hle
  rw [multiplierSubproblemObj_apply, multiplierSubproblemObj_apply] at hle
  dsimp only [ζOpt, βOpt] at hle
  rw [Optimization.hyperbolicAuxObj_optRatio_self (fun i ↦ (hA i).ne') (fun i ↦ (hB i).ne')]
    at hle
  refine ⟨hle, fun hhyp ↦ ?_⟩
  have hge : ∑ i, A (x k) i / B (x k) i ≤ multiplierSubproblemObj A B (x k) (ζ k) (β k) := by
    rw [multiplierSubproblemObj_apply, Optimization.hyperbolicAuxObj_apply]
    exact Finset.sum_le_sum fun i _ ↦
      Optimization.div_le_hyperbolicAuxTerm_one_div (A (x k) i) (B (x k) i)
        (hfeas k i).1.le (hfeas k i).2.1.le (hhyp i)
  have heq : multiplierSubproblemObj A B (x k) (ζ k) (β k) = ∑ i, A (x k) i / B (x k) i :=
    le_antisymm hle hge
  refine ⟨heq, fun i ↦ ?_⟩
  have hterm_le : ∀ j, A (x k) j / B (x k) j ≤
      Optimization.hyperbolicAuxTerm (A (x k) j) (1 / B (x k) j) (ζ k j) (β k j) := fun j ↦
    Optimization.div_le_hyperbolicAuxTerm_one_div (A (x k) j) (B (x k) j)
      (hfeas k j).1.le (hfeas k j).2.1.le (hhyp j)
  have hterm_eq : Optimization.hyperbolicAuxTerm (A (x k) i) (1 / B (x k) i) (ζ k i) (β k i) =
      A (x k) i * (1 / B (x k) i) := by
    rw [← div_eq_mul_one_div]
    refine le_antisymm ?_ (hterm_le i)
    by_contra hlt
    push Not at hlt
    have hsum_lt :
        ∑ j : ι, A (x k) j / B (x k) j <
          ∑ j : ι, Optimization.hyperbolicAuxTerm (A (x k) j) (1 / B (x k) j) (ζ k j) (β k j) :=
      Finset.sum_lt_sum (fun j _ ↦ hterm_le j) ⟨i, Finset.mem_univ i, hlt⟩
    rw [multiplierSubproblemObj_apply, Optimization.hyperbolicAuxObj_apply] at heq
    linarith
  have heq_aux := (Optimization.hyperbolicAuxTerm_eq_mul_iff (hA i)
    (one_div_pos.mpr (hB i)) (hfeas k i).1.le (hfeas k i).2.1.le (hhyp i)).mp hterm_eq
  rw [← Optimization.optRatioZeta_eq_optAuxZeta_one_div,
    ← Optimization.optRatioBeta_eq_optAuxBeta_one_div] at heq_aux
  exact heq_aux

/-- **Non-vacuity and active-separation witness for `IsCuttingPlaneTrajectory`**: on
`Set.Ici (1 : ℝ)` with $A(y) = y, B(y) = 1$ and initial cuts $\{(1/4, 1), (1, 1/4)\}$, Step 2
produces the infeasible outer-approximation iterate `(ζ 0 0, β 0 0) = (4/5, 4/5)`
(`16/25 < 1`), Step 4 strictly cuts it off from `cuts 1 0`, and all subsequent steps `k ≥ 1`
converge to `(1, 1)`. -/
theorem cuttingPlane_nonvacuity_witness :
    ∃ (x : ℕ → ℝ) (ζ β : ℕ → Fin 1 → ℝ) (cuts : ℕ → Fin 1 → Set (ℝ × ℝ)),
      IsCuttingPlaneTrajectory (fun y _ ↦ y) (fun _ _ ↦ 1) (Set.Ici (1 : ℝ)) x ζ β cuts ∧
      ζ 0 0 * β 0 0 < 1 ∧
      ¬ Optimization.IsHyperbolicCutFeasible (cuts 1 0) (ζ 0 0) (β 0 0) ∧
      1 ≤ ζ 1 0 * β 1 0 := by
  let x : ℕ → ℝ := fun _ ↦ 1
  let ζ : ℕ → Fin 1 → ℝ := fun k _ ↦ if k = 0 then 4 / 5 else 1
  let β : ℕ → Fin 1 → ℝ := fun k _ ↦ if k = 0 then 4 / 5 else 1
  let cuts : ℕ → Fin 1 → Set (ℝ × ℝ) := Nat.rec
    (fun _ ↦ {(1 / 4, 1), (1, 1 / 4)})
    (fun k prev i ↦ insert (ζ k i, β k i) (prev i))
  have h0_sub : ∀ i : Fin 1, cuts 0 i ⊆ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by
    intro _ p hp
    rcases hp with rfl | rfl <;> norm_num
  have hcut_a : √((1 / 4 : ℝ) / 1) = 1 / 2 := by
    rw [div_one, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcut_b : √((1 : ℝ) / (1 / 4)) = 2 := by
    rw [show (1 : ℝ) / (1 / 4) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcuts_sub : ∀ k (i : Fin 1), cuts k i ⊆ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by
    intro k i
    induction k with
    | zero => exact h0_sub i
    | succ m ih =>
      intro p hp
      rcases hp with rfl | hp
      · by_cases hm : m = 0 <;> simp [ζ, β, hm]
      · exact ih hp
  have hfeas : ∀ k (i : Fin 1), 0 < ζ k i ∧ 0 < β k i ∧
      Optimization.IsHyperbolicCutFeasible (cuts k i) (ζ k i) (β k i) := by
    intro k i
    cases k with
    | zero =>
      refine ⟨by norm_num [ζ], by norm_num [β], by norm_num [ζ], by norm_num [β], ?_⟩
      intro p hp
      rcases hp with rfl | rfl
      · simp only [Optimization.hyperbolicCut_apply, ζ, β, ↓reduceIte, hcut_a, hcut_b]; norm_num
      · simp only [Optimization.hyperbolicCut_apply, ζ, β, ↓reduceIte, hcut_a, hcut_b]; norm_num
    | succ m =>
      have hζ1 : ζ (m + 1) i = 1 := by simp [ζ]
      have hβ1 : β (m + 1) i = 1 := by simp [β]
      rw [hζ1, hβ1]
      exact ⟨zero_lt_one, zero_lt_one,
        Optimization.isHyperbolicCutFeasible_of_one_le_mul (hcuts_sub (m + 1) i)
          zero_le_one zero_le_one (by norm_num)⟩
  have hmem_cut0 : ∀ m : ℕ, (4 / 5, 4 / 5) ∈ cuts (m + 1) 0 := by
    intro m
    induction m with
    | zero => exact Set.mem_insert _ _
    | succ r ih => exact Set.mem_insert_of_mem _ ih
  have hmin : ∀ k, IsMinOn
      (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        multiplierSubproblemObj (fun y _ ↦ y) (fun _ _ ↦ (1 : ℝ)) (x k) p.1 p.2)
      {p | ∀ i, 0 < p.1 i ∧ 0 < p.2 i ∧
        Optimization.IsHyperbolicCutFeasible (cuts k i) (p.1 i) (p.2 i)} (ζ k, β k) := by
    intro k p hp
    change multiplierSubproblemObj (fun y _ ↦ y) (fun _ _ ↦ (1 : ℝ)) (x k) (ζ k) (β k) ≤
      multiplierSubproblemObj (fun y _ ↦ y) (fun _ _ ↦ (1 : ℝ)) (x k) p.1 p.2
    simp only [multiplierSubproblemObj_apply, Optimization.hyperbolicAuxObj_apply,
      Optimization.hyperbolicAuxTerm_apply, x, div_one, one_pow, mul_one, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    have hp0 := (hp 0).2.2
    cases k with
    | zero =>
      have h1 := hp0.2.2 (1 / 4, 1) (Set.mem_insert _ _)
      have h2 := hp0.2.2 (1, 1 / 4) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      simp only [Optimization.hyperbolicCut_apply, hcut_a, hcut_b] at h1 h2
      simp only [ζ, β, ↓reduceIte]
      linarith
    | succ m =>
      have hcut0 := hp0.2.2 (4 / 5, 4 / 5) (hmem_cut0 m)
      have hdiv1 : (4 / 5 : ℝ) / (4 / 5 : ℝ) = 1 := by norm_num
      simp only [Optimization.hyperbolicCut_apply, hdiv1, Real.sqrt_one] at hcut0
      simp only [ζ, β, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      linarith
  have htraj : IsCuttingPlaneTrajectory (fun y _ ↦ y) (fun _ _ ↦ 1) (Set.Ici (1 : ℝ))
      x ζ β cuts :=
    ⟨fun _ ↦ le_rfl, h0_sub, hfeas, hmin, fun _ ↦ le_rfl, fun _ _ ↦ rfl⟩
  have hlt0 : ζ 0 0 * β 0 0 < 1 := by simp [ζ, β]; norm_num
  have hsep := (cuttingPlane_active_separation htraj 0 0 hlt0).2.1
  exact ⟨x, ζ, β, cuts, htraj, hlt0, hsep, by simp [ζ, β]⟩

/-! ### 2. General and rotated quadratic cone embeddings (Section 3, lines 357–367) -/

/-- General quadratic cone $Q^{n+1} = \{(x_0, x) \in \mathbb{R} \times \mathbb{R}^n \mid
\sqrt{\sum_{j=0}^{n-1} x_j^2} \le x_0\}$ from Section 3 (line 361). -/
@[expose] def GeneralQuadraticCone (n : ℕ) : Set (ℝ × (Fin n → ℝ)) :=
  {p | Real.sqrt (∑ j : Fin n, (p.2 j) ^ 2) ≤ p.1}

/-- Rotated quadratic cone $Q_r^{n+2} = \{((x_0, x_1), x) \in \mathbb{R}^2 \times \mathbb{R}^n
\mid 0 \le x_0 \wedge 0 \le x_1 \wedge \sum_{j=0}^{n-1} x_j^2 \le 2 x_0 x_1\}$ from Section 3
(line 364). -/
@[expose] def RotatedQuadraticCone (n : ℕ) : Set ((ℝ × ℝ) × (Fin n → ℝ)) :=
  {p | 0 ≤ p.1.1 ∧ 0 ≤ p.1.2 ∧ ∑ j : Fin n, (p.2 j) ^ 2 ≤ 2 * p.1.1 * p.1.2}

/-- Equivalence between `GeneralQuadraticCone n` and PaperLib's canonical
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin n))`. -/
theorem mem_generalQuadraticCone_iff_secondOrderCone {n : ℕ} (x₀ : ℝ) (x : Fin n → ℝ) :
    (x₀, x) ∈ GeneralQuadraticCone n ↔
      WithLp.toLp 2 (x₀, (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin n)) :=
  (Optimization.mem_secondOrderCone_euclideanSpace_iff x₀ x).symm

/-- Equivalence between `RotatedQuadraticCone n` and PaperLib's canonical
`ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin n))`. -/
theorem mem_rotatedQuadraticCone_iff_rotatedSecondOrderCone {n : ℕ}
    (x₀ x₁ : ℝ) (x : Fin n → ℝ) :
    ((x₀, x₁), x) ∈ RotatedQuadraticCone n ↔
      WithLp.toLp 2 (WithLp.toLp 2 (x₀, x₁), (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))) ∈
        ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin n)) :=
  (Optimization.mem_rotatedSecondOrderCone_euclideanSpace_iff x₀ x₁ x).symm

/-- **Rotated quadratic cone representation of hyperbolic constraints (Equation (20)–(21))**:
$0 \le \zeta \wedge 0 \le \beta \wedge 1 \le \zeta \beta$ holds if and only if
$((\zeta, \beta), ![ \sqrt{2} ]) \in Q_r^3$ (equivalently
`ProperCone.polarLiftVec 1 0 ζ β ∈ ProperCone.rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ))`). -/
theorem hyperbolicConstraint_mem_rotatedCone_iff (ζ β : ℝ) :
    (0 ≤ ζ ∧ 0 ≤ β ∧ 1 ≤ ζ * β) ↔
      ((ζ, β), (![Real.sqrt 2] : Fin 1 → ℝ)) ∈ RotatedQuadraticCone 1 := by
  simp only [RotatedQuadraticCone, Set.mem_ofPred_eq, Fin.sum_univ_one, Matrix.cons_val_zero,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  constructor
  · rintro ⟨hζ, hβ, h1⟩
    exact ⟨hζ, hβ, by linarith⟩
  · rintro ⟨hζ, hβ, h2⟩
    exact ⟨hζ, hβ, by linarith⟩

/-- **Rotated quadratic cone representation of quadratic epigraphs**:
$u^2 \le s$ holds if and only if $((s, 1 / 2), ![u]) \in Q_r^3$. -/
theorem epigraphSq_mem_rotatedCone_iff (s u : ℝ) :
    u ^ 2 ≤ s ↔ ((s, (1 / 2 : ℝ)), (![u] : Fin 1 → ℝ)) ∈ RotatedQuadraticCone 1 := by
  simp only [RotatedQuadraticCone, Set.mem_ofPred_eq, Fin.sum_univ_one, Matrix.cons_val_zero]
  constructor
  · intro h
    exact ⟨(sq_nonneg u).trans h, by norm_num, by linarith⟩
  · rintro ⟨_, _, h⟩
    linarith

/-- **Rotated quadratic cone representation of the SOCP branch constraint (Equation (26))**:
$0 \le u_i \wedge 0 \le u_k \wedge W_{R_{ik}}^2 + W_{I_{ik}}^2 \le 2 u_i u_k$ holds if and only if
$((u_i, u_k), ![W_{R_{ik}}, W_{I_{ik}}]) \in Q_r^4$. -/
theorem branchCone_mem_rotatedCone_iff (uᵢ uₖ wR wI : ℝ) :
    (0 ≤ uᵢ ∧ 0 ≤ uₖ ∧ wR ^ 2 + wI ^ 2 ≤ 2 * uᵢ * uₖ) ↔
      ((uᵢ, uₖ), (![wR, wI] : Fin 2 → ℝ)) ∈ RotatedQuadraticCone 2 := by
  simp only [RotatedQuadraticCone, Set.mem_ofPred_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]

end Papers.arxiv_2310_17913
