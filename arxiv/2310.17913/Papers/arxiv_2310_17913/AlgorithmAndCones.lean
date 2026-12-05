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
public import Papers.arxiv_2310_17913.NetworkModel

/-!
# Alternating Hyperbolic Cutting-Plane Algorithm and Conic Quadratic Embeddings

Formalizes Section 3 (`\label{System_Efficiency:section3}`, Algorithm 1 `\label{alg:alg1}`,
Equations (29)–(30), and the rotated/general quadratic cone reformulations) of Md Isfakul Anam
and Tuyen Vu, *An Advanced Fuel Efficiency Optimization Model with Fractional Programming*
(`arXiv:2310.17913`).

## Main declarations

- `Papers.arxiv_2310_17913.primalSubproblemObj`: fixed-multiplier primal subproblem objective
  (Equation (29)).
- `Papers.arxiv_2310_17913.multiplierSubproblemObj`: fixed-dispatch multiplier subproblem
  objective (Equation (30)).
- `Papers.arxiv_2310_17913.IsAlgorithm1Trajectory`: formal specification of Algorithm 1, coupling
  primal subproblem descent, hyperbolic cut-set updates, and closed-form multiplier updates.
- `Papers.arxiv_2310_17913.algorithm1_monotone_descent`: monotone non-increase (`Antitone`) of
  the sum-of-ratios objective along Algorithm 1 trajectories.
- `Papers.arxiv_2310_17913.algorithm1_cut_valid_and_separating`: validity of every generated
  Konno–Kuno–Yajima hyperbolic cut on `{1 ≤ ζ * β}` and strict separation of infeasible iterates
  with `ζ * β < 1`.
- `Papers.arxiv_2310_17913.algorithm1_fixedPoint_stationarity`: stationarity of the numerator-
  denominator products and multipliers upon zero objective change.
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

In Algorithm 1 (`\label{alg:alg1}`, lines 348–352), Step 3 is omitted from step numbering,
Step 4 reuses the iterate symbols $(\zeta_i, \beta_i)$ for both the cutting-plane variables and
the reference point, and Step 5 writes "return to step 0" (meaning Step 1 after initializing
$i = 0$ once). `IsAlgorithm1Trajectory` formalizes the intended iterative cutting-plane loop.
-/

@[expose] public section

namespace Papers.arxiv_2310_17913

open PaperLib

/-! ### 1. Alternating subproblems and Algorithm 1 cutting-plane trajectories -/

/-- **Equation (29)**: primal convex subproblem objective
$F(x; \zeta, \beta) = \frac{1}{2} \sum_{i \in \iota} [\zeta_i A_i(x)^2 + \beta_i (1 / B_i(x))^2]$
for fixed hyperbolic multipliers $(\zeta, \beta)$. -/
noncomputable def primalSubproblemObj {α ι : Type*} [Fintype ι]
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
noncomputable def multiplierSubproblemObj {α ι : Type*} [Fintype ι]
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

/-- **Algorithm 1 trajectory predicate**: models the iterative alternating
primal-multiplier and hyperbolic cutting-plane scheme:
- At step $k$, $(\zeta^{(k)}, \beta^{(k)})$ are the exact optimal ratio multipliers
  $(\mathrm{optRatioZeta}(A_i(x^{(k)}), B_i(x^{(k)})),
   \mathrm{optRatioBeta}(A_i(x^{(k)}), B_i(x^{(k)})))$ at iterate $x^{(k)}$;
- Step 1 selects $x^{(k+1)} \in X$ decreasing the primal subproblem objective
  $F(\cdot; \zeta^{(k)}, \beta^{(k)})$ relative to $x^{(k)}$;
- Step 4 updates each component's hyperbolic cut set $S_{k+1, i} = \mathrm{insert}\;
  (\zeta_i^{(k)}, \beta_i^{(k)})\; S_{k, i}$ via the linear cut
  $l_{k, i}(\zeta, \beta) = 2 - \beta \sqrt{\zeta_i^{(k)}/\beta_i^{(k)}} -
  \zeta \sqrt{\beta_i^{(k)}/\zeta_i^{(k)}} \le 0$. -/
def IsAlgorithm1Trajectory {α ι : Type*} [Fintype ι]
    (A B : α → ι → ℝ) (X : Set α)
    (x : ℕ → α) (ζ β : ℕ → ι → ℝ) (cuts : ℕ → ι → Set (ℝ × ℝ)) : Prop :=
  (∀ k, x k ∈ X) ∧
  (∀ k i, ζ k i = Optimization.optRatioZeta (A (x k) i) (B (x k) i)) ∧
  (∀ k i, β k i = Optimization.optRatioBeta (A (x k) i) (B (x k) i)) ∧
  (∀ k, primalSubproblemObj A B (ζ k) (β k) (x (k + 1)) ≤
    primalSubproblemObj A B (ζ k) (β k) (x k)) ∧
  (∀ k i, cuts (k + 1) i = insert (ζ k i, β k i) (cuts k i))

/-- **Monotone objective descent of Algorithm 1**: along any Algorithm 1 trajectory with
strictly positive numerators and denominators, the sum-of-ratios objective
$k \mapsto \sum_{i \in \iota} A_i(x^{(k)}) / B_i(x^{(k)})$ is antitone (`Antitone`). -/
theorem algorithm1_monotone_descent {α ι : Type*} [Fintype ι]
    {A B : α → ι → ℝ} {X : Set α} {x : ℕ → α} {ζ β : ℕ → ι → ℝ} {cuts : ℕ → ι → Set (ℝ × ℝ)}
    (hA : ∀ k i, 0 < A (x k) i) (hB : ∀ k i, 0 < B (x k) i)
    (htraj : IsAlgorithm1Trajectory A B X x ζ β cuts) :
    Antitone (fun k ↦ ∑ i, A (x k) i / B (x k) i) := by
  obtain ⟨_, hζ, hβ, hstep, _⟩ := htraj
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
  obtain ⟨_, hζ, hβ, hstep, _⟩ := htraj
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

/-! ### 2. General and rotated quadratic cone embeddings (Section 3, lines 357–367) -/

/-- General quadratic cone $Q^{n+1} = \{(x_0, x) \in \mathbb{R} \times \mathbb{R}^n \mid
\sqrt{\sum_{j=0}^{n-1} x_j^2} \le x_0\}$ from Section 3 (line 361). -/
def GeneralQuadraticCone (n : ℕ) : Set (ℝ × (Fin n → ℝ)) :=
  {p | Real.sqrt (∑ j : Fin n, (p.2 j) ^ 2) ≤ p.1}

/-- Rotated quadratic cone $Q_r^{n+2} = \{((x_0, x_1), x) \in \mathbb{R}^2 \times \mathbb{R}^n
\mid 0 \le x_0 \wedge 0 \le x_1 \wedge \sum_{j=0}^{n-1} x_j^2 \le 2 x_0 x_1\}$ from Section 3
(line 364). -/
def RotatedQuadraticCone (n : ℕ) : Set ((ℝ × ℝ) × (Fin n → ℝ)) :=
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
