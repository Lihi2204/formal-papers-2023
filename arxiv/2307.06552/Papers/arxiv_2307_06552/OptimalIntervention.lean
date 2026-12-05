module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ante Bing, Donna Spiegelman, Daniel Nevo,
   Judith J. Lok, "Learn-As-you-GO (LAGO) Trials: Optimizing Treatments and Preventing Trial
   Failure Through Ongoing Learning", arXiv:2307.06552 (v1), https://arxiv.org/abs/2307.06552.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2307_06552.Setting
import Mathlib.MeasureTheory.Measure.Real

/-!
# Constrained Optimal Intervention Packages and Plug-In Consistency

This module formalizes the box-constrained minimum-cost optimal intervention problem, binding
target-outcome constraints, closed-form greedy linear-cost optimization, separable cubic cost
monotonicity, and plug-in optimizer consistency for Learn-As-you-GO (LAGO) trials from Bing,
Spiegelman, Nevo, and Lok (`arXiv:2307.06552v1`):

1. **Feasible Set, Cost Models & Binding Constraint**: box constraint set `boxSet` (compactness and
   convexity), mean-outcome feasible set `feasibleSet`, optimality predicate
   `IsOptimalIntervention`, linear and separable cubic cost models (`linearCost`, `cubicCost2D`),
   and binding target-outcome theorems (`glmMean_eq_of_isOptimalIntervention_of_strictMono_coord`,
   `glmMean_eq_of_isOptimalIntervention_linearCost`, `cubicCost2D_update_lt_of_lt`,
   `glmMean_eq_of_isOptimalIntervention_cubicCost2D`).
2. **Uniqueness, Greedy Closed-Form Optimizer & Continuity**: uniqueness and existence-uniqueness of
   linear-cost optimal interventions (`unique_optimalIntervention_linearCost`,
   `unique_optimalIntervention_linearCost_two`), closed-form two-component greedy optimizer
   `greedyLinearOpt2D` (`isOptimalIntervention_greedyLinearOpt2D`, `glmMean_greedyLinearOpt2D_eq`,
   `continuousAt_greedyLinearOpt2D`), and plug-in consistency in probability
   (`tendsto_measureReal_dist_ge_greedyLinearOpt2D`,
   `tendsto_measureReal_dist_ge_of_isOptimalIntervention`), plus compact-outcome error boundedness
   (`exists_abs_error_le_of_isCompact_outcomes`).

## Main declarations

* `Papers.arxiv_2307_06552.boxSet`, `Papers.arxiv_2307_06552.feasibleSet`,
  `Papers.arxiv_2307_06552.IsOptimalIntervention`, `Papers.arxiv_2307_06552.linearCost`,
  `Papers.arxiv_2307_06552.cubicCost2D`: constrained cost minimization carriers.
* `Papers.arxiv_2307_06552.glmMean_eq_of_isOptimalIntervention_linearCost`,
  `Papers.arxiv_2307_06552.glmMean_eq_of_isOptimalIntervention_cubicCost2D`: binding
  target-outcome constraint $\mu(x^{\mathrm{opt}}, z; \beta) = \theta$ when
  $\mu(L, z; \beta) \le \theta$.
* `Papers.arxiv_2307_06552.unique_optimalIntervention_linearCost`,
  `Papers.arxiv_2307_06552.unique_optimalIntervention_linearCost_two`,
  `Papers.arxiv_2307_06552.greedyLinearOpt2D`,
  `Papers.arxiv_2307_06552.isOptimalIntervention_greedyLinearOpt2D`,
  `Papers.arxiv_2307_06552.continuousAt_greedyLinearOpt2D`: uniqueness, closed-form greedy
  optimizer, and continuity.
* `Papers.arxiv_2307_06552.tendsto_measureReal_dist_ge_greedyLinearOpt2D`,
  `Papers.arxiv_2307_06552.tendsto_measureReal_dist_ge_of_isOptimalIntervention`,
  `Papers.arxiv_2307_06552.exists_abs_error_le_of_isCompact_outcomes`: plug-in optimizer
  consistency and compact-domain uniform error bound.

## Source correspondence

From `main.tex` (`arXiv:2307.06552v1`):

* Section `\ref{setting}`, eq. `(\ref{aim})`, Remark `\ref{remark}`, Assumption
  `\ref{glm_unif_bound_assu}`, and Section `\ref{est beta}`: `boxSet`, `feasibleSet`,
  `IsOptimalIntervention`, `linearCost`, `cubicCost2D`, `unique_optimalIntervention_linearCost_two`,
  `unique_optimalIntervention_linearCost`, `greedyLinearOpt2D`,
  `isOptimalIntervention_greedyLinearOpt2D`, `glmMean_greedyLinearOpt2D_eq`,
  `continuousAt_greedyLinearOpt2D`, `tendsto_measureReal_dist_ge_greedyLinearOpt2D`,
  `tendsto_measureReal_dist_ge_of_isOptimalIntervention`,
  `exists_abs_error_le_of_isCompact_outcomes`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2307_06552

/-! ### 1. Box-Constrained Feasible Set, Cost Models, and Binding Constraint -/

/-- Box constraint set $\prod_{r=1}^p [L_r, U_r] \subseteq \mathbb{R}^p$ for admissible
intervention package dosages. -/
def boxSet {p : ℕ} (L U : Fin p → ℝ) : Set (EuclideanSpace ℝ (Fin p)) :=
  {x | ∀ r, L r ≤ x r ∧ x r ≤ U r}

/-- Unfolding lemma for `boxSet`. -/
theorem mem_boxSet_def {p : ℕ} (L U : Fin p → ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    (x ∈ boxSet L U) = ∀ r, L r ≤ x r ∧ x r ≤ U r := rfl

/-- Membership characterization for `boxSet`. -/
@[simp, grind =]
theorem mem_boxSet_iff {p : ℕ} {L U : Fin p → ℝ} {x : EuclideanSpace ℝ (Fin p)} :
    x ∈ boxSet L U ↔ ∀ r, L r ≤ x r ∧ x r ≤ U r := by rfl

private theorem boxSet_eq_image {p : ℕ} (L U : Fin p → ℝ) :
    boxSet L U = (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin p ↦ ℝ)).symm ''
      Set.pi Set.univ (fun r ↦ Set.Icc (L r) (U r)) := by
  ext x
  simp only [mem_boxSet_iff, Set.mem_image, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
    forall_true_left]
  exact ⟨fun hx ↦ ⟨fun r ↦ x r, hx, by ext r; rfl⟩, fun ⟨y, hy, h⟩ r ↦ h ▸ hy r⟩

/-- The box constraint set `boxSet L U` is compact in $\mathbb{R}^p$. -/
theorem isCompact_boxSet {p : ℕ} (L U : Fin p → ℝ) : IsCompact (boxSet L U) := by
  rw [boxSet_eq_image]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin p ↦ ℝ)).symm.continuous

/-- The box constraint set `boxSet L U` is convex in $\mathbb{R}^p$. -/
theorem convex_boxSet {p : ℕ} (L U : Fin p → ℝ) : Convex ℝ (boxSet L U) := by
  rw [boxSet_eq_image]
  exact (convex_pi fun _ _ ↦ convex_Icc _ _).linear_image
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin p ↦ ℝ)).symm.toLinearEquiv.toLinearMap

/-- Feasible intervention set for a center with covariates `z` and target mean outcome `θ`:
all box-constrained interventions $x \in \mathrm{boxSet}(L, U)$ achieving
$h(\langle (1, x^T, z^T)^T, \beta \rangle) \ge \theta$. -/
def feasibleSet {p q : ℕ} (h : ℝ → ℝ) (L U : Fin p → ℝ)
    (z : EuclideanSpace ℝ (Fin q)) (β : EuclideanSpace ℝ (ParamIdx p q)) (θ : ℝ) :
    Set (EuclideanSpace ℝ (Fin p)) :=
  {x ∈ boxSet L U | θ ≤ glmMean h x z β}

/-- Unfolding lemma for `feasibleSet`. -/
theorem mem_feasibleSet_def {p q : ℕ} (h : ℝ → ℝ) (L U : Fin p → ℝ)
    (z : EuclideanSpace ℝ (Fin q)) (β : EuclideanSpace ℝ (ParamIdx p q)) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    (x ∈ feasibleSet h L U z β θ) = (x ∈ boxSet L U ∧ θ ≤ glmMean h x z β) := rfl

/-- Membership characterization for `feasibleSet`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff {p q : ℕ} {h : ℝ → ℝ} {L U : Fin p → ℝ}
    {z : EuclideanSpace ℝ (Fin q)} {β : EuclideanSpace ℝ (ParamIdx p q)} {θ : ℝ}
    {x : EuclideanSpace ℝ (Fin p)} :
    x ∈ feasibleSet h L U z β θ ↔
      (∀ r, L r ≤ x r ∧ x r ≤ U r) ∧ θ ≤ h ⟪designVec x z, β⟫_ℝ := by rfl

/-- When the inverse link `h` is continuous, `feasibleSet h L U z β θ` is closed. -/
theorem isClosed_feasibleSet {p q : ℕ} {h : ℝ → ℝ} (hh : Continuous h) (L U : Fin p → ℝ)
    (z : EuclideanSpace ℝ (Fin q)) (β : EuclideanSpace ℝ (ParamIdx p q)) (θ : ℝ) :
    IsClosed (feasibleSet h L U z β θ) :=
  (isCompact_boxSet L U).isClosed.inter (isClosed_Ici.preimage (continuous_glmMean_left hh z β))

/-- When the inverse link `h` is continuous, `feasibleSet h L U z β θ` is compact. -/
theorem isCompact_feasibleSet {p q : ℕ} {h : ℝ → ℝ} (hh : Continuous h) (L U : Fin p → ℝ)
    (z : EuclideanSpace ℝ (Fin q)) (β : EuclideanSpace ℝ (ParamIdx p q)) (θ : ℝ) :
    IsCompact (feasibleSet h L U z β θ) :=
  (isCompact_boxSet L U).inter_right (isClosed_Ici.preimage (continuous_glmMean_left hh z β))

/-- An intervention `xOpt` is optimal for cost function `C`, inverse link `h`, box bounds
`L, U`, covariates `z`, parameter `β`, and target mean `θ` if `xOpt` lies in `feasibleSet`
and minimizes `C` over `feasibleSet`. -/
def IsOptimalIntervention {p q : ℕ} (C : EuclideanSpace ℝ (Fin p) → ℝ)
    (h : ℝ → ℝ) (L U : Fin p → ℝ) (z : EuclideanSpace ℝ (Fin q))
    (β : EuclideanSpace ℝ (ParamIdx p q)) (θ : ℝ)
    (xOpt : EuclideanSpace ℝ (Fin p)) : Prop :=
  xOpt ∈ feasibleSet h L U z β θ ∧ ∀ x ∈ feasibleSet h L U z β θ, C xOpt ≤ C x

/-- Unfolding lemma for `IsOptimalIntervention`. -/
theorem isOptimalIntervention_def {p q : ℕ} (C : EuclideanSpace ℝ (Fin p) → ℝ)
    (h : ℝ → ℝ) (L U : Fin p → ℝ) (z : EuclideanSpace ℝ (Fin q))
    (β : EuclideanSpace ℝ (ParamIdx p q)) (θ : ℝ)
    (xOpt : EuclideanSpace ℝ (Fin p)) :
    IsOptimalIntervention C h L U z β θ xOpt =
      (xOpt ∈ feasibleSet h L U z β θ ∧ ∀ x ∈ feasibleSet h L U z β θ, C xOpt ≤ C x) := rfl

/-- Characterization of `IsOptimalIntervention`. -/
@[simp, grind =]
theorem isOptimalIntervention_iff {p q : ℕ} {C : EuclideanSpace ℝ (Fin p) → ℝ}
    {h : ℝ → ℝ} {L U : Fin p → ℝ} {z : EuclideanSpace ℝ (Fin q)}
    {β : EuclideanSpace ℝ (ParamIdx p q)} {θ : ℝ} {xOpt : EuclideanSpace ℝ (Fin p)} :
    IsOptimalIntervention C h L U z β θ xOpt ↔
      ((∀ r, L r ≤ xOpt r ∧ xOpt r ≤ U r) ∧ θ ≤ h ⟪designVec xOpt z, β⟫_ℝ) ∧
        ∀ x, (∀ r, L r ≤ x r ∧ x r ≤ U r) → θ ≤ h ⟪designVec x z, β⟫_ℝ → C xOpt ≤ C x := by
  simp only [IsOptimalIntervention, feasibleSet, boxSet, glmMean_def, Set.mem_ofPred_eq, and_imp]

/-- Linear intervention cost function $C(x) = c_0 + \sum_{r=1}^p c_r x_r$ with fixed cost
$c_0$ and component unit costs $c_r$. -/
def linearCost {p : ℕ} (c₀ : ℝ) (c : Fin p → ℝ) (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  c₀ + ∑ r : Fin p, c r * x r

/-- Evaluation of `linearCost`. -/
@[simp, grind =]
theorem linearCost_apply {p : ℕ} (c₀ : ℝ) (c : Fin p → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    linearCost c₀ c x = c₀ + ∑ r : Fin p, c r * x r := rfl

/-- Continuity of `linearCost`. -/
theorem continuous_linearCost {p : ℕ} (c₀ : ℝ) (c : Fin p → ℝ) :
    Continuous (linearCost c₀ c) := by
  unfold linearCost; fun_prop

/-- Two-component separable cubic intervention cost function
$C(x) = c_0 + (a_1 x_1 + a_2 x_1^2 + a_3 x_1^3) + (b_1 x_2 + b_2 x_2^2 + b_3 x_2^3)$,
modeling initial economies of scale followed by rising marginal costs near capacity limits. -/
def cubicCost2D (c₀ a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  c₀ + (a₁ * x 0 + a₂ * x 0 ^ 2 + a₃ * x 0 ^ 3) +
    (b₁ * x 1 + b₂ * x 1 ^ 2 + b₃ * x 1 ^ 3)

/-- Evaluation of `cubicCost2D`. -/
@[simp, grind =]
theorem cubicCost2D_apply (c₀ a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    cubicCost2D c₀ a₁ a₂ a₃ b₁ b₂ b₃ x =
      c₀ + (a₁ * x 0 + a₂ * x 0 ^ 2 + a₃ * x 0 ^ 3) +
        (b₁ * x 1 + b₂ * x 1 ^ 2 + b₃ * x 1 ^ 3) := rfl

/-- Continuity of `cubicCost2D`. -/
theorem continuous_cubicCost2D (c₀ a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    Continuous (cubicCost2D c₀ a₁ a₂ a₃ b₁ b₂ b₃) := by
  unfold cubicCost2D; fun_prop

private theorem sum_update_sub {p : ℕ} [DecidableEq (Fin p)] (w : Fin p → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (r : Fin p) (val : ℝ) :
    (∑ i : Fin p, w i * Function.update (fun k ↦ x k) r val i) - (∑ i : Fin p, w i * x i) =
      w r * (val - x r) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single r]
  · simp only [Function.update_self]; ring
  · intro k _ hk; simp [Function.update_of_ne hk]
  · intro hr; exact (hr (Finset.mem_univ r)).elim

private theorem inner_designVec_update {p q : ℕ} [DecidableEq (Fin p)]
    (x : EuclideanSpace ℝ (Fin p)) (z : EuclideanSpace ℝ (Fin q))
    (β : EuclideanSpace ℝ (ParamIdx p q)) (r : Fin p) (val : ℝ) :
    ⟪designVec (WithLp.toLp 2 (Function.update (fun i ↦ x i) r val)) z, β⟫_ℝ =
      ⟪designVec x z, β⟫_ℝ + treatmentCoeff β r * (val - x r) := by
  rw [inner_designVec, inner_designVec]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hs := sum_update_sub (fun i ↦ treatmentCoeff β i) x r val
  have hc : ∀ y : EuclideanSpace ℝ (Fin p),
      (∑ i : Fin p, y i * treatmentCoeff β i) = ∑ i : Fin p, treatmentCoeff β i * y i :=
    fun y ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hc2 : (∑ i : Fin p, Function.update (fun k ↦ x k) r val i * treatmentCoeff β i) =
      ∑ i : Fin p, treatmentCoeff β i * Function.update (fun k ↦ x k) r val i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hc x, hc2]
  linarith

private theorem linearCost_update {p : ℕ} [DecidableEq (Fin p)] (c₀ : ℝ) (c : Fin p → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (r : Fin p) (val : ℝ) :
    linearCost c₀ c (WithLp.toLp 2 (Function.update (fun i ↦ x i) r val)) =
      linearCost c₀ c x + c r * (val - x r) := by
  simp only [linearCost_apply]
  linarith [sum_update_sub c x r val]

/-- For any cost function `C` that strictly decreases whenever a single coordinate is decreased,
if the lower box corner `L` has mean outcome `≤ θ` and `h` is continuous, the target-outcome
constraint binds (`glmMean h xOpt z β = θ`) at every optimal solution `xOpt`. -/
theorem glmMean_eq_of_isOptimalIntervention_of_strictMono_coord {p q : ℕ}
    {C : EuclideanSpace ℝ (Fin p) → ℝ} {h : ℝ → ℝ} {L U : Fin p → ℝ}
    {z : EuclideanSpace ℝ (Fin q)} {β : EuclideanSpace ℝ (ParamIdx p q)} {θ : ℝ}
    {xOpt : EuclideanSpace ℝ (Fin p)}
    (hh_cont : Continuous h)
    (hC_mono : ∀ (w : EuclideanSpace ℝ (Fin p)) (r : Fin p) (v : ℝ), v < w r →
      C (WithLp.toLp 2 (Function.update (fun i ↦ w i) r v)) < C w)
    (hL : glmMean h (WithLp.toLp 2 L) z β ≤ θ)
    (hxOpt : IsOptimalIntervention C h L U z β θ xOpt) :
    glmMean h xOpt z β = θ := by
  classical
  refine le_antisymm ?_ hxOpt.1.2
  by_contra hlt
  push Not at hlt
  let xL : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 L
  have hxne : xOpt ≠ xL := fun heq ↦ by
    rw [heq] at hlt
    exact not_le_of_gt hlt hL
  obtain ⟨r, hr_ne⟩ : ∃ r : Fin p, xOpt r ≠ L r := by
    by_contra hall
    push Not at hall
    exact hxne (by ext i; exact hall i)
  have hr_gt : L r < xOpt r := lt_of_le_of_ne (hxOpt.1.1 r).1 hr_ne.symm
  have hContMean : Continuous (fun v : ℝ ↦
      glmMean h (WithLp.toLp 2 (Function.update (fun i ↦ xOpt i) r v)) z β) := by
    refine (continuous_glmMean_left hh_cont z β).comp ?_
    refine (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).comp (continuous_pi_iff.mpr fun k ↦ ?_)
    by_cases hk : k = r
    · subst hk; simp only [Function.update_self]; exact continuous_id'
    · simpa [Function.update_of_ne hk] using continuous_const
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.continuousAt_iff.mp (hContMean.continuousAt (x := xOpt r))
      (glmMean h xOpt z β - θ) (sub_pos.mpr hlt)
  let ε : ℝ := min (xOpt r - L r) (δ / 2)
  have hε_pos : 0 < ε := lt_min (sub_pos.mpr hr_gt) (half_pos hδ_pos)
  let w' : EuclideanSpace ℝ (Fin p) :=
    WithLp.toLp 2 (Function.update (fun i ↦ xOpt i) r (xOpt r - ε))
  have hw'_box : w' ∈ boxSet L U := fun k ↦ by
    by_cases hk : k = r
    · subst hk
      have h1 : ε ≤ xOpt k - L k := min_le_left _ _
      simp only [w', Function.update_self]
      exact ⟨by linarith, by linarith [(hxOpt.1.1 k).2]⟩
    · simpa [w', Function.update_of_ne hk] using hxOpt.1.1 k
  have hw'_dist : dist (xOpt r - ε) (xOpt r) < δ := by
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hε_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  have hw'_mean_dist := hδ_ball hw'_dist
  have hSelf : WithLp.toLp 2 (Function.update (fun i ↦ xOpt i) r (xOpt r)) = xOpt := by
    ext i
    by_cases hi : i = r
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  rw [hSelf, Real.dist_eq, abs_lt] at hw'_mean_dist
  have hw'_feas : w' ∈ feasibleSet h L U z β θ := ⟨hw'_box, by linarith⟩
  have hCostLt : C w' < C xOpt := hC_mono xOpt r (xOpt r - ε) (by linarith)
  exact not_le_of_gt hCostLt (hxOpt.2 w' hw'_feas)

/-- For linear cost with positive unit costs $c_r > 0$, whenever the lower corner `L` has mean
outcome $\le \theta$ and $h$ is continuous, the target-outcome constraint binds at every optimal
intervention (`glmMean h xOpt z β = θ`). -/
theorem glmMean_eq_of_isOptimalIntervention_linearCost {p q : ℕ} {c₀ : ℝ} {c : Fin p → ℝ}
    {h : ℝ → ℝ} {L U : Fin p → ℝ} {z : EuclideanSpace ℝ (Fin q)}
    {β : EuclideanSpace ℝ (ParamIdx p q)} {θ : ℝ} {xOpt : EuclideanSpace ℝ (Fin p)}
    (hh_cont : Continuous h) (hc : ∀ r, 0 < c r)
    (hL : glmMean h (WithLp.toLp 2 L) z β ≤ θ)
    (hxOpt : IsOptimalIntervention (linearCost c₀ c) h L U z β θ xOpt) :
    glmMean h xOpt z β = θ := by
  refine glmMean_eq_of_isOptimalIntervention_of_strictMono_coord hh_cont (fun w r v hv ↦ ?_)
    hL hxOpt
  rw [linearCost_update]
  nlinarith [hc r]

private theorem cubic_poly_strictMono {a₁ a₂ a₃ u v : ℝ}
    (ha₃ : 0 < a₃) (hdisc : a₂ ^ 2 < 3 * a₁ * a₃) (huv : v < u) :
    a₁ * v + a₂ * v ^ 2 + a₃ * v ^ 3 < a₁ * u + a₂ * u ^ 2 + a₃ * u ^ 3 := by
  have hdiff : (a₁ * u + a₂ * u ^ 2 + a₃ * u ^ 3) - (a₁ * v + a₂ * v ^ 2 + a₃ * v ^ 3) =
      (u - v) * (a₁ + a₂ * (u + v) + a₃ * (u ^ 2 + u * v + v ^ 2)) := by ring
  have hquad_pos : 0 < a₁ + a₂ * (u + v) + a₃ * (u ^ 2 + u * v + v ^ 2) := by
    have h12 : 0 < 12 * a₃ * (a₁ + a₂ * (u + v) + a₃ * (u ^ 2 + u * v + v ^ 2)) := by
      have hid : 12 * a₃ * (a₁ + a₂ * (u + v) + a₃ * (u ^ 2 + u * v + v ^ 2)) =
          (3 * a₃ * (u + v) + 2 * a₂) ^ 2 + 3 * a₃ ^ 2 * (u - v) ^ 2 +
            4 * (3 * a₁ * a₃ - a₂ ^ 2) := by ring
      rw [hid]
      nlinarith [sq_nonneg (3 * a₃ * (u + v) + 2 * a₂), sq_nonneg (a₃ * (u - v))]
    nlinarith
  linarith [mul_pos (sub_pos.mpr huv) hquad_pos]

/-- Strict coordinatewise monotonicity of `cubicCost2D` when both component cubic polynomials have
positive leading coefficients and negative derivative discriminants ($a_2^2 < 3 a_1 a_3$ and
$b_2^2 < 3 b_1 b_3$, as in the BetterBirth cubic cost function). -/
theorem cubicCost2D_update_lt_of_lt {c₀ a₁ a₂ a₃ b₁ b₂ b₃ : ℝ}
    (ha₃ : 0 < a₃) (hadisc : a₂ ^ 2 < 3 * a₁ * a₃)
    (hb₃ : 0 < b₃) (hbdisc : b₂ ^ 2 < 3 * b₁ * b₃)
    (w : EuclideanSpace ℝ (Fin 2)) (r : Fin 2) {v : ℝ} (hv : v < w r) :
    cubicCost2D c₀ a₁ a₂ a₃ b₁ b₂ b₃ (WithLp.toLp 2 (Function.update (fun i ↦ w i) r v)) <
      cubicCost2D c₀ a₁ a₂ a₃ b₁ b₂ b₃ w := by
  fin_cases r
  · change cubicCost2D c₀ a₁ a₂ a₃ b₁ b₂ b₃
        (WithLp.toLp 2 (Function.update (fun i ↦ w i) 0 v)) < _
    have hv' : v < w 0 := hv
    simp only [cubicCost2D_apply, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    linarith [cubic_poly_strictMono ha₃ hadisc hv']
  · change cubicCost2D c₀ a₁ a₂ a₃ b₁ b₂ b₃
        (WithLp.toLp 2 (Function.update (fun i ↦ w i) 1 v)) < _
    have hv' : v < w 1 := hv
    simp only [cubicCost2D_apply, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    linarith [cubic_poly_strictMono hb₃ hbdisc hv']

/-- For a strictly increasing separable cubic cost function (`0 < a₃`, `a₂² < 3 a₁ a₃`, `0 < b₃`,
`b₂² < 3 b₁ b₃`), whenever the lower corner `L` has mean outcome `≤ θ` and `h` is continuous, the
target-outcome constraint binds at every optimal intervention (`glmMean h xOpt z β = θ`). -/
theorem glmMean_eq_of_isOptimalIntervention_cubicCost2D {q : ℕ}
    {c₀ a₁ a₂ a₃ b₁ b₂ b₃ : ℝ} {h : ℝ → ℝ} {L U : Fin 2 → ℝ}
    {z : EuclideanSpace ℝ (Fin q)} {β : EuclideanSpace ℝ (ParamIdx 2 q)} {θ : ℝ}
    {xOpt : EuclideanSpace ℝ (Fin 2)}
    (hh_cont : Continuous h)
    (ha₃ : 0 < a₃) (hadisc : a₂ ^ 2 < 3 * a₁ * a₃)
    (hb₃ : 0 < b₃) (hbdisc : b₂ ^ 2 < 3 * b₁ * b₃)
    (hL : glmMean h (WithLp.toLp 2 L) z β ≤ θ)
    (hxOpt : IsOptimalIntervention (cubicCost2D c₀ a₁ a₂ a₃ b₁ b₂ b₃) h L U z β θ xOpt) :
    glmMean h xOpt z β = θ :=
  glmMean_eq_of_isOptimalIntervention_of_strictMono_coord hh_cont
    (fun w r _ hv ↦ cubicCost2D_update_lt_of_lt ha₃ hadisc hb₃ hbdisc w r hv) hL hxOpt

/-! ### 2. Uniqueness, Closed-Form Greedy Linear-Cost Optimizer, and Plug-In Consistency -/

private theorem exists_cheaper_of_strict_eta {p q : ℕ} {c₀ : ℝ} {c : Fin p → ℝ}
    {h : ℝ → ℝ} {L U : Fin p → ℝ} {z : EuclideanSpace ℝ (Fin q)}
    {β : EuclideanSpace ℝ (ParamIdx p q)} {θ η₀ : ℝ} {w : EuclideanSpace ℝ (Fin p)}
    (hh : StrictMono h) (hc : ∀ r, 0 < c r) (hw : w ∈ boxSet L U)
    (hθ : θ ≤ h η₀) (hη : η₀ < ⟪designVec w z, β⟫_ℝ) {r : Fin p} (hr : L r < w r) :
    ∃ w' ∈ feasibleSet h L U z β θ, linearCost c₀ c w' < linearCost c₀ c w := by
  classical
  by_cases hβ : treatmentCoeff β r ≤ 0
  · let w' : EuclideanSpace ℝ (Fin p) :=
      WithLp.toLp 2 (Function.update (fun i ↦ w i) r (L r))
    refine ⟨w', ⟨fun k ↦ ?_, ?_⟩, ?_⟩
    · by_cases hk : k = r
      · subst hk; simp only [w', Function.update_self]
        exact ⟨le_rfl, (hw k).1.trans (hw k).2⟩
      · simpa [w', Function.update_of_ne hk] using hw k
    · rw [glmMean_def, inner_designVec_update]
      exact hθ.trans (hh.monotone (by nlinarith))
    · rw [linearCost_update]
      nlinarith [hc r, sub_neg.mpr hr]
  · push Not at hβ
    let ε := min (w r - L r) ((⟪designVec w z, β⟫_ℝ - η₀) / treatmentCoeff β r)
    have hε_pos : 0 < ε := lt_min (sub_pos.mpr hr) (div_pos (sub_pos.mpr hη) hβ)
    let w' : EuclideanSpace ℝ (Fin p) :=
      WithLp.toLp 2 (Function.update (fun i ↦ w i) r (w r - ε))
    refine ⟨w', ⟨fun k ↦ ?_, ?_⟩, ?_⟩
    · by_cases hk : k = r
      · subst hk
        have h1 : ε ≤ w k - L k := min_le_left _ _
        simp only [w', Function.update_self]
        exact ⟨by linarith, by linarith [(hw k).2]⟩
      · simpa [w', Function.update_of_ne hk] using hw k
    · rw [glmMean_def, inner_designVec_update]
      have hmul : treatmentCoeff β r * ε ≤ ⟪designVec w z, β⟫_ℝ - η₀ :=
        (le_div_iff₀' hβ).mp (min_le_right _ _)
      exact hθ.trans (hh.monotone (by linarith))
    · rw [linearCost_update]
      nlinarith [hc r, hε_pos]

/-- Uniqueness of the optimal intervention for a linear cost function across $p$ components:
when unit costs are positive, the inverse link is strictly increasing, and the cost-efficiency
ratios $\beta_{1r} / c_r$ are pairwise distinct, at most one intervention minimizes linear cost
subject to the mean-outcome and box constraints. -/
theorem unique_optimalIntervention_linearCost {p q : ℕ} {c₀ : ℝ} {c : Fin p → ℝ}
    {h : ℝ → ℝ} {L U : Fin p → ℝ} {z : EuclideanSpace ℝ (Fin q)}
    {β : EuclideanSpace ℝ (ParamIdx p q)} {θ : ℝ} {x y : EuclideanSpace ℝ (Fin p)}
    (hh : StrictMono h) (hc : ∀ r, 0 < c r)
    (hpair : Pairwise (fun r s ↦ treatmentCoeff β r / c r ≠ treatmentCoeff β s / c s))
    (hx : IsOptimalIntervention (linearCost c₀ c) h L U z β θ x)
    (hy : IsOptimalIntervention (linearCost c₀ c) h L U z β θ y) :
    x = y := by
  classical
  by_contra hne
  have hCxy : linearCost c₀ c x = linearCost c₀ c y :=
    le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
  let m : EuclideanSpace ℝ (Fin p) := (2 : ℝ)⁻¹ • (x + y)
  have hm_box : m ∈ boxSet L U := by
    have hm_eq : m = (2 : ℝ)⁻¹ • x + (2 : ℝ)⁻¹ • y := by
      ext r; simp [m, smul_add]
    rw [hm_eq]
    exact (convex_boxSet L U) hx.1.1 hy.1.1 (by norm_num) (by norm_num) (by norm_num)
  have hm_cost : linearCost c₀ c m = linearCost c₀ c x := by
    simp only [linearCost_apply, m, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    have hsum : (∑ r : Fin p, c r * (2⁻¹ * (x r + y r))) =
        2⁻¹ * (∑ r : Fin p, c r * x r) + 2⁻¹ * (∑ r : Fin p, c r * y r) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    simp only [linearCost_apply] at hCxy
    rw [hsum]
    linarith
  have hm_eta :
      ⟪designVec m z, β⟫_ℝ = 2⁻¹ * (⟪designVec x z, β⟫_ℝ + ⟪designVec y z, β⟫_ℝ) := by
    rw [inner_designVec, inner_designVec, inner_designVec]
    simp only [m, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    have hsum : (∑ r : Fin p, 2⁻¹ * (x r + y r) * treatmentCoeff β r) =
        2⁻¹ * (∑ r : Fin p, x r * treatmentCoeff β r) +
          2⁻¹ * (∑ r : Fin p, y r * treatmentCoeff β r) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    linarith
  obtain ⟨r, hr_ne⟩ : ∃ r : Fin p, x r ≠ y r := by
    by_contra hall; push Not at hall; exact hne (by ext r; exact hall r)
  have hη_eq : ⟪designVec x z, β⟫_ℝ = ⟪designVec y z, β⟫_ℝ := by
    by_contra hη_ne
    have hr_gt : L r < m r := by
      simp only [m, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      rcases lt_or_gt_of_ne hr_ne with hlt | hgt <;> linarith [(hx.1.1 r).1, (hy.1.1 r).1]
    rcases lt_or_gt_of_ne hη_ne with hlt | hgt
    · obtain ⟨w', hf, hc'⟩ :=
        exists_cheaper_of_strict_eta hh hc hm_box hx.1.2 (by linarith) hr_gt
      linarith [hx.2 w' hf]
    · obtain ⟨w', hf, hc'⟩ :=
        exists_cheaper_of_strict_eta hh hc hm_box hy.1.2 (by linarith) hr_gt
      linarith [hx.2 w' hf]
  obtain ⟨s, hsr, hs_ne⟩ : ∃ s : Fin p, s ≠ r ∧ x s ≠ y s := by
    by_contra hno
    push Not at hno
    have hdiff : (∑ k : Fin p, c k * x k) - (∑ k : Fin p, c k * y k) =
        c r * (x r - y r) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single r]
      · ring
      · intro k _ hk; rw [hno k hk]; ring
      · intro hr; exact (hr (Finset.mem_univ r)).elim
    simp only [linearCost_apply] at hCxy
    exact mul_ne_zero (hc r).ne' (sub_ne_zero.mpr hr_ne) (by linarith)
  have hmid_bounds : ∀ k : Fin p, x k ≠ y k → L k < m k ∧ m k < U k := fun k hk ↦ by
    simp only [m, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    rcases lt_or_gt_of_ne hk with hlt | hgt <;>
      exact ⟨by linarith [(hx.1.1 k).1, (hy.1.1 k).1], by linarith [(hx.1.1 k).2, (hy.1.1 k).2]⟩
  obtain ⟨hr_lo, hr_hi⟩ := hmid_bounds r hr_ne
  obtain ⟨hs_lo, hs_hi⟩ := hmid_bounds s hs_ne
  suffices hswap : ∀ i j : Fin p, i ≠ j → L i < m i → m i < U i → L j < m j → m j < U j →
      treatmentCoeff β j / c j < treatmentCoeff β i / c i → False by
    rcases lt_or_gt_of_ne (hpair hsr) with hlt | hgt
    · exact hswap r s hsr.symm hr_lo hr_hi hs_lo hs_hi hlt
    · exact hswap s r hsr hs_lo hs_hi hr_lo hr_hi hgt
  intro i j hij _ hi_hi hj_lo _ heff
  let ε := min (c i * (U i - m i)) (c j * (m j - L j))
  have hε_pos : 0 < ε := lt_min (mul_pos (hc i) (sub_pos.mpr hi_hi))
    (mul_pos (hc j) (sub_pos.mpr hj_lo))
  let f1 : Fin p → ℝ := Function.update (fun k ↦ m k) i (m i + ε / c i)
  let w : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (Function.update f1 j (m j - ε / c j))
  have hw_i : w i = m i + ε / c i := by simp [w, f1, Function.update_of_ne hij]
  have hw_j : w j = m j - ε / c j := by simp [w]
  have hw_other : ∀ k, k ≠ i → k ≠ j → w k = m k := fun k hki hkj ↦ by
    simp [w, f1, Function.update_of_ne hkj, Function.update_of_ne hki]
  have hw_box : w ∈ boxSet L U := fun k ↦ by
    by_cases hki : k = i
    · subst hki; rw [hw_i]
      have hdiv_pos : 0 < ε / c k := div_pos hε_pos (hc k)
      have hdiv_le : ε / c k ≤ U k - m k := (div_le_iff₀' (hc k)).mpr (min_le_left _ _)
      exact ⟨by linarith [(hm_box k).1], by linarith⟩
    · by_cases hkj : k = j
      · subst hkj; rw [hw_j]
        have hdiv_pos : 0 < ε / c k := div_pos hε_pos (hc k)
        have hdiv_le : ε / c k ≤ m k - L k := (div_le_iff₀' (hc k)).mpr (min_le_right _ _)
        exact ⟨by linarith, by linarith [(hm_box k).2]⟩
      · rw [hw_other k hki hkj]; exact hm_box k
  have hw_cost : linearCost c₀ c w = linearCost c₀ c m := by
    simp only [linearCost_apply]
    have hsum : (∑ k : Fin p, c k * w k) - (∑ k : Fin p, c k * m k) = 0 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_add i j hij]
      · rw [hw_i, hw_j]
        have hci : c i ≠ 0 := (hc i).ne'
        have hcj : c j ≠ 0 := (hc j).ne'
        field_simp; ring
      · intro k _ ⟨hki, hkj⟩; rw [hw_other k hki hkj]; ring
      · intro hi; exact (hi (Finset.mem_univ i)).elim
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    linarith
  have hw_eta : ⟪designVec x z, β⟫_ℝ < ⟪designVec w z, β⟫_ℝ := by
    have hdiff : ⟪designVec w z, β⟫_ℝ - ⟪designVec m z, β⟫_ℝ =
        ε * (treatmentCoeff β i / c i - treatmentCoeff β j / c j) := by
      rw [inner_designVec, inner_designVec]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      have hsum : (∑ k : Fin p, w k * treatmentCoeff β k) -
          (∑ k : Fin p, m k * treatmentCoeff β k) =
          ε * (treatmentCoeff β i / c i - treatmentCoeff β j / c j) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_add i j hij]
        · rw [hw_i, hw_j]; ring
        · intro k _ ⟨hki, hkj⟩; rw [hw_other k hki hkj]; ring
        · intro hi; exact (hi (Finset.mem_univ i)).elim
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      linarith
    have hpos_diff : 0 < ε * (treatmentCoeff β i / c i - treatmentCoeff β j / c j) :=
      mul_pos hε_pos (sub_pos.mpr heff)
    linarith [hm_eta, hη_eq]
  have hwi_gt : L i < w i := by rw [hw_i]; linarith [(hm_box i).1, div_pos hε_pos (hc i)]
  obtain ⟨w', hf, hc'⟩ := exists_cheaper_of_strict_eta hh hc hw_box hx.1.2 hw_eta hwi_gt
  linarith [hx.2 w' hf, hw_cost, hm_cost]

/-- Uniqueness of the optimal intervention for a two-component linear cost function:
when $c_0, c_1 > 0$, $h$ is strictly increasing, and $\beta_{10}/c_0 \neq \beta_{11}/c_1$,
any two solutions to the constrained optimization problem coincide. -/
theorem unique_optimalIntervention_linearCost_two {q : ℕ} {c₀ : ℝ} {c : Fin 2 → ℝ}
    {h : ℝ → ℝ} {L U : Fin 2 → ℝ} {z : EuclideanSpace ℝ (Fin q)}
    {β : EuclideanSpace ℝ (ParamIdx 2 q)} {θ : ℝ} {x y : EuclideanSpace ℝ (Fin 2)}
    (hh : StrictMono h) (hc0 : 0 < c 0) (hc1 : 0 < c 1)
    (hne : treatmentCoeff β 0 / c 0 ≠ treatmentCoeff β 1 / c 1)
    (hx : IsOptimalIntervention (linearCost c₀ c) h L U z β θ x)
    (hy : IsOptimalIntervention (linearCost c₀ c) h L U z β θ y) :
    x = y := by
  have hc : ∀ r : Fin 2, 0 < c r := fun r ↦ by
    fin_cases r
    · exact hc0
    · exact hc1
  have hpair : Pairwise (fun r s : Fin 2 ↦
      treatmentCoeff β r / c r ≠ treatmentCoeff β s / c s) := by
    intro r s hrs
    fin_cases r <;> fin_cases s
    · exact (hrs rfl).elim
    · exact hne
    · exact hne.symm
    · exact (hrs rfl).elim
  exact unique_optimalIntervention_linearCost hh hc hpair hx hy

/-- Existence and uniqueness of the optimal intervention for a linear cost function across $p$
components when the inverse link `h` is continuous and strictly increasing, unit costs are
positive, cost-efficiency ratios are pairwise distinct, and the feasible set is nonempty. -/
theorem existsUnique_optimalIntervention_linearCost {p q : ℕ} {c₀ : ℝ} {c : Fin p → ℝ}
    {h : ℝ → ℝ} {L U : Fin p → ℝ} {z : EuclideanSpace ℝ (Fin q)}
    {β : EuclideanSpace ℝ (ParamIdx p q)} {θ : ℝ}
    (hh_cont : Continuous h) (hh_mono : StrictMono h) (hc : ∀ r, 0 < c r)
    (hpair : Pairwise (fun r s ↦ treatmentCoeff β r / c r ≠ treatmentCoeff β s / c s))
    (hfeas : (feasibleSet h L U z β θ).Nonempty) :
    ∃! x : EuclideanSpace ℝ (Fin p),
      IsOptimalIntervention (linearCost c₀ c) h L U z β θ x := by
  obtain ⟨xOpt, hxOpt_mem, hxOpt_min⟩ :=
    (isCompact_feasibleSet hh_cont L U z β θ).exists_isMinOn hfeas
      (continuous_linearCost c₀ c).continuousOn
  exact ⟨xOpt, ⟨hxOpt_mem, fun _ hy ↦ hxOpt_min hy⟩, fun _ hy ↦
    unique_optimalIntervention_linearCost hh_mono hc hpair hy
      ⟨hxOpt_mem, fun _ hw ↦ hxOpt_min hw⟩⟩

/-- Existence and uniqueness of the optimal intervention for a two-component linear cost
function. -/
theorem existsUnique_optimalIntervention_linearCost_two {q : ℕ} {c₀ : ℝ} {c : Fin 2 → ℝ}
    {h : ℝ → ℝ} {L U : Fin 2 → ℝ} {z : EuclideanSpace ℝ (Fin q)}
    {β : EuclideanSpace ℝ (ParamIdx 2 q)} {θ : ℝ}
    (hh_cont : Continuous h) (hh_mono : StrictMono h)
    (hc0 : 0 < c 0) (hc1 : 0 < c 1)
    (hne : treatmentCoeff β 0 / c 0 ≠ treatmentCoeff β 1 / c 1)
    (hfeas : (feasibleSet h L U z β θ).Nonempty) :
    ∃! x : EuclideanSpace ℝ (Fin 2),
      IsOptimalIntervention (linearCost c₀ c) h L U z β θ x := by
  obtain ⟨xOpt, hxOpt_mem, hxOpt_min⟩ :=
    (isCompact_feasibleSet hh_cont L U z β θ).exists_isMinOn hfeas
      (continuous_linearCost c₀ c).continuousOn
  exact ⟨xOpt, ⟨hxOpt_mem, fun _ hy ↦ hxOpt_min hy⟩, fun _ hy ↦
    unique_optimalIntervention_linearCost_two hh_mono hc0 hc1 hne hy
      ⟨hxOpt_mem, fun _ hw ↦ hxOpt_min hw⟩⟩

/-- Closed-form two-component greedy optimal intervention when component `0` has strictly
higher positive cost efficiency than component `1` ($\beta_{10}/c_0 > \beta_{11}/c_1 > 0$).
If the lower corner $(L_0, L_1)$ already achieves the target mean outcome $\theta$, it returns
$(L_0, L_1)$; otherwise it increases component `0` from $L_0$ toward $U_0$ while holding
component `1` at $L_1$, and if needed fixes component `0` at $U_0$ and increases component `1`
from $L_1$ toward $U_1$. -/
noncomputable def greedyLinearOpt2D {q : ℕ} (h : ℝ → ℝ) (L U : Fin 2 → ℝ)
    (z : EuclideanSpace ℝ (Fin q)) (β : EuclideanSpace ℝ (ParamIdx 2 q)) (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  let xL : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 L
  if θ ≤ glmMean h xL z β then xL
  else
    let θt := Function.invFun h θ
    let base := intercept β + ⟪covariateCoeff β, z⟫_ℝ
    let β₁₀ := treatmentCoeff β 0
    let β₁₁ := treatmentCoeff β 1
    WithLp.toLp 2 ![
      min (U 0) (max (L 0) ((θt - base - β₁₁ * L 1) / β₁₀)),
      min (U 1) (max (L 1) ((θt - base - β₁₀ * U 0) / β₁₁))
    ]

private theorem inner_designVec_two {q : ℕ} (x : EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin q)) (β : EuclideanSpace ℝ (ParamIdx 2 q)) :
    ⟪designVec x z, β⟫_ℝ =
      intercept β + ⟪covariateCoeff β, z⟫_ℝ +
        treatmentCoeff β 0 * x 0 + treatmentCoeff β 1 * x 1 := by
  rw [inner_designVec]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
  ring

private theorem greedyLinearOpt2D_spec {q : ℕ} {c₀ : ℝ} {c : Fin 2 → ℝ}
    {h : ℝ → ℝ} {L U : Fin 2 → ℝ} {z : EuclideanSpace ℝ (Fin q)}
    {β : EuclideanSpace ℝ (ParamIdx 2 q)} {θ : ℝ}
    (hh_cont : Continuous h) (hh_mono : StrictMono h)
    (hc0 : 0 < c 0) (hc1 : 0 < c 1)
    (hpos1 : 0 < treatmentCoeff β 1 / c 1)
    (heff : treatmentCoeff β 1 / c 1 < treatmentCoeff β 0 / c 0)
    (hU : WithLp.toLp 2 U ∈ feasibleSet h L U z β θ) :
    IsOptimalIntervention (linearCost c₀ c) h L U z β θ (greedyLinearOpt2D h L U z β θ) ∧
      (glmMean h (WithLp.toLp 2 L) z β ≤ θ →
        glmMean h (greedyLinearOpt2D h L U z β θ) z β = θ) := by
  have hL0 : L 0 ≤ U 0 := (hU.1 0).1
  have hL1 : L 1 ≤ U 1 := (hU.1 1).1
  have hβ1 : 0 < treatmentCoeff β 1 := (div_pos_iff_of_pos_right hc1).mp hpos1
  have hβ0 : 0 < treatmentCoeff β 0 := (div_pos_iff_of_pos_right hc0).mp (hpos1.trans heff)
  let xL : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 L
  let xU : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 U
  by_cases hθL : θ ≤ glmMean h xL z β
  · have hgreedy : greedyLinearOpt2D h L U z β θ = xL := by simp [greedyLinearOpt2D, xL, hθL]
    rw [hgreedy]
    refine ⟨⟨⟨fun r ↦ ?_, hθL⟩, fun x hx ↦ ?_⟩, fun hle ↦ le_antisymm hle hθL⟩
    · fin_cases r
      · exact ⟨le_rfl, hL0⟩
      · exact ⟨le_rfl, hL1⟩
    · simp only [linearCost_apply, Fin.sum_univ_two, xL]
      nlinarith [(hx.1 0).1, (hx.1 1).1]
  · have hgreedy :
        greedyLinearOpt2D h L U z β θ =
        WithLp.toLp 2 ![
          min (U 0) (max (L 0) ((Function.invFun h θ - (intercept β + ⟪covariateCoeff β, z⟫_ℝ) -
            treatmentCoeff β 1 * L 1) / treatmentCoeff β 0)),
          min (U 1) (max (L 1) ((Function.invFun h θ - (intercept β + ⟪covariateCoeff β, z⟫_ℝ) -
            treatmentCoeff β 0 * U 0) / treatmentCoeff β 1))
        ] := by
      simp [greedyLinearOpt2D, xL, hθL]
    rw [hgreedy]
    set base := intercept β + ⟪covariateCoeff β, z⟫_ℝ
    set β₁₀ := treatmentCoeff β 0
    set β₁₁ := treatmentCoeff β 1
    set θt := Function.invFun h θ
    let xOpt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![
      min (U 0) (max (L 0) ((θt - base - β₁₁ * L 1) / β₁₀)),
      min (U 1) (max (L 1) ((θt - base - β₁₀ * U 0) / β₁₁))
    ]
    change IsOptimalIntervention (linearCost c₀ c) h L U z β θ xOpt ∧
      (glmMean h xL z β ≤ θ → glmMean h xOpt z β = θ)
    have hηL : ⟪designVec xL z, β⟫_ℝ = base + β₁₀ * L 0 + β₁₁ * L 1 := by
      simpa [base, β₁₀, β₁₁, xL] using inner_designVec_two xL z β
    have hηU : ⟪designVec xU z, β⟫_ℝ = base + β₁₀ * U 0 + β₁₁ * U 1 := by
      simpa [base, β₁₀, β₁₁, xU] using inner_designVec_two xU z β
    have hη_le : ⟪designVec xL z, β⟫_ℝ ≤ ⟪designVec xU z, β⟫_ℝ := by
      rw [hηL, hηU]; nlinarith
    obtain ⟨t, _, ht_eq⟩ := intermediate_value_Icc hη_le hh_cont.continuousOn
      ⟨(not_le.mp hθL).le, hU.2⟩
    have hθ_inv : h θt = θ := Function.invFun_eq ⟨t, ht_eq⟩
    have hηL_lt : base + β₁₀ * L 0 + β₁₁ * L 1 < θt := by
      rw [← hηL]; exact hh_mono.lt_iff_lt.mp (hθ_inv.symm ▸ not_le.mp hθL)
    have hθt_le_ηU : θt ≤ base + β₁₀ * U 0 + β₁₁ * U 1 := by
      rw [← hηU]; exact hh_mono.le_iff_le.mp (hθ_inv.symm ▸ hU.2)
    have hxOpt_box : xOpt ∈ boxSet L U := fun r ↦ by
      fin_cases r
      · change L 0 ≤ min (U 0) (max (L 0) ((θt - base - β₁₁ * L 1) / β₁₀)) ∧
          min (U 0) (max (L 0) ((θt - base - β₁₁ * L 1) / β₁₀)) ≤ U 0
        exact ⟨le_min hL0 (le_max_left _ _), min_le_left _ _⟩
      · change L 1 ≤ min (U 1) (max (L 1) ((θt - base - β₁₀ * U 0) / β₁₁)) ∧
          min (U 1) (max (L 1) ((θt - base - β₁₀ * U 0) / β₁₁)) ≤ U 1
        exact ⟨le_min hL1 (le_max_left _ _), min_le_left _ _⟩
    have hβ0_ne : β₁₀ ≠ 0 := hβ0.ne'
    have hβ1_ne : β₁₁ ≠ 0 := hβ1.ne'
    have hc0_ne : c 0 ≠ 0 := hc0.ne'
    have hc1_ne : c 1 ≠ 0 := hc1.ne'
    by_cases hmid : θt ≤ base + β₁₀ * U 0 + β₁₁ * L 1
    · have hx0 : xOpt 0 = (θt - base - β₁₁ * L 1) / β₁₀ := by
        have hlo : L 0 ≤ (θt - base - β₁₁ * L 1) / β₁₀ := (le_div_iff₀' hβ0).mpr (by linarith)
        have hhi : (θt - base - β₁₁ * L 1) / β₁₀ ≤ U 0 := (div_le_iff₀' hβ0).mpr (by linarith)
        simp [xOpt, max_eq_right hlo, min_eq_right hhi]
      have hx1 : xOpt 1 = L 1 := by
        have hle : (θt - base - β₁₀ * U 0) / β₁₁ ≤ L 1 := (div_le_iff₀' hβ1).mpr (by linarith)
        simp [xOpt, max_eq_left hle, min_eq_right hL1]
      have hxOpt_eta : ⟪designVec xOpt z, β⟫_ℝ = θt := by
        rw [inner_designVec_two]
        change base + β₁₀ * xOpt 0 + β₁₁ * xOpt 1 = θt
        rw [hx0, hx1]; field_simp; ring
      have hmean_eq : glmMean h xOpt z β = θ := by rw [glmMean_def, hxOpt_eta, hθ_inv]
      refine ⟨⟨⟨hxOpt_box, hmean_eq.ge⟩, fun x hx ↦ ?_⟩, fun _ ↦ hmean_eq⟩
      have hx_eta : θt ≤ base + β₁₀ * x 0 + β₁₁ * x 1 := by
        have h2 := hh_mono.le_iff_le.mp (hθ_inv.symm ▸ hx.2)
        simpa [base, β₁₀, β₁₁] using inner_designVec_two x z β ▸ h2
      have hlin_diff : 0 ≤ β₁₀ * (x 0 - xOpt 0) + β₁₁ * (x 1 - L 1) := by
        rw [hx0]
        have hmul : β₁₀ * ((θt - base - β₁₁ * L 1) / β₁₀) = θt - base - β₁₁ * L 1 :=
          mul_div_cancel₀ _ hβ0_ne
        linarith
      have hcost_id :
          (c 0 * x 0 + c 1 * x 1) - (c 0 * xOpt 0 + c 1 * xOpt 1) =
          (c 0 / β₁₀) * (β₁₀ * (x 0 - xOpt 0) + β₁₁ * (x 1 - L 1)) +
            (c 0 * c 1 / β₁₀) * (β₁₀ / c 0 - β₁₁ / c 1) * (x 1 - L 1) := by
        rw [hx1]; field_simp; ring
      have hterm1 : 0 ≤ (c 0 / β₁₀) * (β₁₀ * (x 0 - xOpt 0) + β₁₁ * (x 1 - L 1)) :=
        mul_nonneg (div_pos hc0 hβ0).le hlin_diff
      have hterm2 : 0 ≤ (c 0 * c 1 / β₁₀) * (β₁₀ / c 0 - β₁₁ / c 1) * (x 1 - L 1) :=
        mul_nonneg (mul_nonneg (div_pos (mul_pos hc0 hc1) hβ0).le (sub_pos.mpr heff).le)
          (sub_nonneg.mpr (hx.1 1).1)
      simp only [linearCost_apply, Fin.sum_univ_two]
      linarith
    · push Not at hmid
      have hx0 : xOpt 0 = U 0 := by
        have hgt : U 0 ≤ (θt - base - β₁₁ * L 1) / β₁₀ := (le_div_iff₀' hβ0).mpr (by linarith)
        simp [xOpt, max_eq_right (hL0.trans hgt), min_eq_left hgt]
      have hx1 : xOpt 1 = (θt - base - β₁₀ * U 0) / β₁₁ := by
        have hlo : L 1 ≤ (θt - base - β₁₀ * U 0) / β₁₁ := (le_div_iff₀' hβ1).mpr (by linarith)
        have hhi : (θt - base - β₁₀ * U 0) / β₁₁ ≤ U 1 := (div_le_iff₀' hβ1).mpr (by linarith)
        simp [xOpt, max_eq_right hlo, min_eq_right hhi]
      have hxOpt_eta : ⟪designVec xOpt z, β⟫_ℝ = θt := by
        rw [inner_designVec_two]
        change base + β₁₀ * xOpt 0 + β₁₁ * xOpt 1 = θt
        rw [hx0, hx1]; field_simp; ring
      have hmean_eq : glmMean h xOpt z β = θ := by rw [glmMean_def, hxOpt_eta, hθ_inv]
      refine ⟨⟨⟨hxOpt_box, hmean_eq.ge⟩, fun x hx ↦ ?_⟩, fun _ ↦ hmean_eq⟩
      have hx_eta : θt ≤ base + β₁₀ * x 0 + β₁₁ * x 1 := by
        have h2 := hh_mono.le_iff_le.mp (hθ_inv.symm ▸ hx.2)
        simpa [base, β₁₀, β₁₁] using inner_designVec_two x z β ▸ h2
      have hlin_diff : 0 ≤ β₁₀ * (x 0 - U 0) + β₁₁ * (x 1 - xOpt 1) := by
        rw [hx1]
        have hmul : β₁₁ * ((θt - base - β₁₀ * U 0) / β₁₁) = θt - base - β₁₀ * U 0 :=
          mul_div_cancel₀ _ hβ1_ne
        linarith
      have hcost_id :
          (c 0 * x 0 + c 1 * x 1) - (c 0 * xOpt 0 + c 1 * xOpt 1) =
          (c 1 / β₁₁) * (β₁₀ * (x 0 - U 0) + β₁₁ * (x 1 - xOpt 1)) +
            (c 0 * c 1 / β₁₁) * (β₁₀ / c 0 - β₁₁ / c 1) * (U 0 - x 0) := by
        rw [hx0]; field_simp; ring
      have hterm1 : 0 ≤ (c 1 / β₁₁) * (β₁₀ * (x 0 - U 0) + β₁₁ * (x 1 - xOpt 1)) :=
        mul_nonneg (div_pos hc1 hβ1).le hlin_diff
      have hterm2 : 0 ≤ (c 0 * c 1 / β₁₁) * (β₁₀ / c 0 - β₁₁ / c 1) * (U 0 - x 0) :=
        mul_nonneg (mul_nonneg (div_pos (mul_pos hc0 hc1) hβ1).le (sub_pos.mpr heff).le)
          (sub_nonneg.mpr (hx.1 0).2)
      simp only [linearCost_apply, Fin.sum_univ_two]
      linarith

/-- The closed-form two-component greedy solution `greedyLinearOpt2D` is optimal for the
linear cost function whenever $\beta_{10}/c_0 > \beta_{11}/c_1 > 0$ and the upper corner
$(U_0, U_1)$ is feasible. -/
theorem isOptimalIntervention_greedyLinearOpt2D {q : ℕ} {c₀ : ℝ} {c : Fin 2 → ℝ}
    {h : ℝ → ℝ} {L U : Fin 2 → ℝ} {z : EuclideanSpace ℝ (Fin q)}
    {β : EuclideanSpace ℝ (ParamIdx 2 q)} {θ : ℝ}
    (hh_cont : Continuous h) (hh_mono : StrictMono h)
    (hc0 : 0 < c 0) (hc1 : 0 < c 1)
    (hpos1 : 0 < treatmentCoeff β 1 / c 1)
    (heff : treatmentCoeff β 1 / c 1 < treatmentCoeff β 0 / c 0)
    (hU : WithLp.toLp 2 U ∈ feasibleSet h L U z β θ) :
    IsOptimalIntervention (linearCost c₀ c) h L U z β θ (greedyLinearOpt2D h L U z β θ) :=
  (greedyLinearOpt2D_spec hh_cont hh_mono hc0 hc1 hpos1 heff hU).1

/-- When the lower corner $(L_0, L_1)$ has mean outcome $\le \theta$ and the upper corner
$(U_0, U_1)$ is feasible, the mean-outcome constraint binds at `greedyLinearOpt2D`. -/
theorem glmMean_greedyLinearOpt2D_eq {q : ℕ} {c₀ : ℝ} {c : Fin 2 → ℝ}
    {h : ℝ → ℝ} {L U : Fin 2 → ℝ} {z : EuclideanSpace ℝ (Fin q)}
    {β : EuclideanSpace ℝ (ParamIdx 2 q)} {θ : ℝ}
    (hh_cont : Continuous h) (hh_mono : StrictMono h)
    (hc0 : 0 < c 0) (hc1 : 0 < c 1)
    (hpos1 : 0 < treatmentCoeff β 1 / c 1)
    (heff : treatmentCoeff β 1 / c 1 < treatmentCoeff β 0 / c 0)
    (hL : glmMean h (WithLp.toLp 2 L) z β ≤ θ)
    (hU : WithLp.toLp 2 U ∈ feasibleSet h L U z β θ) :
    glmMean h (greedyLinearOpt2D h L U z β θ) z β = θ :=
  (greedyLinearOpt2D_spec (c₀ := c₀) hh_cont hh_mono hc0 hc1 hpos1 heff hU).2 hL

/-- Any optimal solution to the two-component linear-cost optimization problem with
$\beta_{10}/c_0 > \beta_{11}/c_1 > 0$ and feasible upper corner coincides with
`greedyLinearOpt2D`. -/
theorem eq_greedyLinearOpt2D_of_isOptimalIntervention {q : ℕ} {c₀ : ℝ} {c : Fin 2 → ℝ}
    {h : ℝ → ℝ} {L U : Fin 2 → ℝ} {z : EuclideanSpace ℝ (Fin q)}
    {β : EuclideanSpace ℝ (ParamIdx 2 q)} {θ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hh_cont : Continuous h) (hh_mono : StrictMono h)
    (hc0 : 0 < c 0) (hc1 : 0 < c 1)
    (hpos1 : 0 < treatmentCoeff β 1 / c 1)
    (heff : treatmentCoeff β 1 / c 1 < treatmentCoeff β 0 / c 0)
    (hU : WithLp.toLp 2 U ∈ feasibleSet h L U z β θ)
    (hx : IsOptimalIntervention (linearCost c₀ c) h L U z β θ x) :
    x = greedyLinearOpt2D h L U z β θ :=
  unique_optimalIntervention_linearCost_two hh_mono hc0 hc1 heff.ne' hx
    (isOptimalIntervention_greedyLinearOpt2D hh_cont hh_mono hc0 hc1 hpos1 heff hU)

/-- Continuity of the closed-form two-component greedy optimal intervention
$\beta \mapsto \mathrm{greedyLinearOpt2D}\; h\; L\; U\; z\; \beta\; \theta$ at $\beta$ whenever
$h$ is continuous and strictly increasing, $L_0 \le U_0$, $L_1 \le U_1$, and both treatment
effects $\beta_{10}, \beta_{11}$ are strictly positive. -/
theorem continuousAt_greedyLinearOpt2D {q : ℕ} {h : ℝ → ℝ} {L U : Fin 2 → ℝ}
    (z : EuclideanSpace ℝ (Fin q)) (β : EuclideanSpace ℝ (ParamIdx 2 q)) (θ : ℝ)
    (hh_cont : Continuous h) (hh_mono : StrictMono h)
    (hLU0 : L 0 ≤ U 0) (hLU1 : L 1 ≤ U 1)
    (hβ0 : 0 < treatmentCoeff β 0) (hβ1 : 0 < treatmentCoeff β 1) :
    ContinuousAt (fun β' ↦ greedyLinearOpt2D h L U z β' θ) β := by
  let xL : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 L
  let θt := Function.invFun h θ
  let branch : EuclideanSpace ℝ (ParamIdx 2 q) → EuclideanSpace ℝ (Fin 2) := fun β' ↦
    let base := intercept β' + ⟪covariateCoeff β', z⟫_ℝ
    let β₁₀ := treatmentCoeff β' 0
    let β₁₁ := treatmentCoeff β' 1
    WithLp.toLp 2 ![
      min (U 0) (max (L 0) ((θt - base - β₁₁ * L 1) / β₁₀)),
      min (U 1) (max (L 1) ((θt - base - β₁₀ * U 0) / β₁₁))
    ]
  have hContInt : Continuous (fun β' : EuclideanSpace ℝ (ParamIdx 2 q) ↦ intercept β') :=
    PiLp.continuous_apply 2 (fun _ : ParamIdx 2 q ↦ ℝ) (Sum.inl ())
  have hContTrt0 :
      Continuous (fun β' : EuclideanSpace ℝ (ParamIdx 2 q) ↦ treatmentCoeff β' 0) :=
    PiLp.continuous_apply 2 (fun _ : ParamIdx 2 q ↦ ℝ) (Sum.inr (Sum.inl 0))
  have hContTrt1 :
      Continuous (fun β' : EuclideanSpace ℝ (ParamIdx 2 q) ↦ treatmentCoeff β' 1) :=
    PiLp.continuous_apply 2 (fun _ : ParamIdx 2 q ↦ ℝ) (Sum.inr (Sum.inl 1))
  have hContCov : Continuous (fun β' : EuclideanSpace ℝ (ParamIdx 2 q) ↦
      ⟪covariateCoeff β', z⟫_ℝ) := by
    refine Continuous.inner ?_ continuous_const
    exact PiLp.continuous_toLp 2 (fun _ : Fin q ↦ ℝ) |>.comp (continuous_pi_iff.mpr fun s ↦
      PiLp.continuous_apply 2 (fun _ : ParamIdx 2 q ↦ ℝ) (Sum.inr (Sum.inr s)))
  have hBranchCont : ContinuousAt branch β := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).continuousAt.comp ?_
    rw [continuousAt_pi]
    intro r
    fin_cases r
    · refine continuousAt_const.min (continuousAt_const.max ?_)
      exact (((continuousAt_const.sub (hContInt.continuousAt.add hContCov.continuousAt)).sub
        (hContTrt1.continuousAt.mul continuousAt_const))).div
        hContTrt0.continuousAt hβ0.ne'
    · refine continuousAt_const.min (continuousAt_const.max ?_)
      exact (((continuousAt_const.sub (hContInt.continuousAt.add hContCov.continuousAt)).sub
        (hContTrt0.continuousAt.mul continuousAt_const))).div
        hContTrt1.continuousAt hβ1.ne'
  have hMeanCont : Continuous (fun β' ↦ glmMean h xL z β') :=
    hh_cont.comp (continuous_const.inner continuous_id)
  rcases lt_trichotomy (glmMean h xL z β) θ with hlt | heq | hgt
  · have hev : ∀ᶠ β' in 𝓝 β, greedyLinearOpt2D h L U z β' θ = branch β' := by
      filter_upwards [(hMeanCont.continuousAt.eventually (gt_mem_nhds hlt))] with β' hβ'
      simp [greedyLinearOpt2D, xL, branch, θt, not_le_of_gt hβ']
    exact hBranchCont.congr_of_eventuallyEq hev
  · have hxU_ge : glmMean h xL z β ≤ glmMean h (WithLp.toLp 2 U) z β := by
      refine hh_mono.monotone ?_
      rw [inner_designVec_two, inner_designVec_two]
      nlinarith
    obtain ⟨t, _, ht_eq⟩ := intermediate_value_Icc
      (show ⟪designVec xL z, β⟫_ℝ ≤ ⟪designVec (WithLp.toLp 2 U) z, β⟫_ℝ from by
        rw [inner_designVec_two, inner_designVec_two]; nlinarith)
      hh_cont.continuousOn ⟨heq.le, heq ▸ hxU_ge⟩
    have hθ_inv : h θt = θ := Function.invFun_eq ⟨t, ht_eq⟩
    have hη_eq : ⟪designVec xL z, β⟫_ℝ = θt := hh_mono.injective (hθ_inv ▸ heq)
    have hBaseEq : intercept β + ⟪covariateCoeff β, z⟫_ℝ +
        treatmentCoeff β 0 * L 0 + treatmentCoeff β 1 * L 1 = θt := by
      simpa [xL] using (inner_designVec_two xL z β).symm.trans hη_eq
    have hBranchVal : branch β = xL := by
      ext r
      have h0 : (θt - (intercept β + ⟪covariateCoeff β, z⟫_ℝ) - treatmentCoeff β 1 * L 1) /
          treatmentCoeff β 0 = L 0 := by
        have hne0 : treatmentCoeff β 0 ≠ 0 := hβ0.ne'
        field_simp; linarith
      have h1 : (θt - (intercept β + ⟪covariateCoeff β, z⟫_ℝ) - treatmentCoeff β 0 * U 0) /
          treatmentCoeff β 1 ≤ L 1 := by
        rw [div_le_iff₀' hβ1]
        nlinarith
      fin_cases r
      · change min (U 0) (max (L 0) ((θt - (intercept β + ⟪covariateCoeff β, z⟫_ℝ) -
          treatmentCoeff β 1 * L 1) / treatmentCoeff β 0)) = L 0
        rw [h0, max_self, min_eq_right hLU0]
      · change min (U 1) (max (L 1) ((θt - (intercept β + ⟪covariateCoeff β, z⟫_ℝ) -
          treatmentCoeff β 0 * U 0) / treatmentCoeff β 1)) = L 1
        rw [max_eq_left h1, min_eq_right hLU1]
    have hGreedyVal : greedyLinearOpt2D h L U z β θ = xL := by
      simp [greedyLinearOpt2D, xL, heq]
    rw [ContinuousAt, hGreedyVal]
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    have hBT : Tendsto branch (𝓝 β) (𝓝 xL) := hBranchVal ▸ hBranchCont.tendsto
    obtain ⟨δ, hδ, hBall⟩ := Metric.tendsto_nhds_nhds.mp hBT ε hε
    refine ⟨δ, hδ, fun {β'} hβ' ↦ ?_⟩
    by_cases hle : θ ≤ glmMean h xL z β'
    · have hg : greedyLinearOpt2D h L U z β' θ = xL := by simp [greedyLinearOpt2D, xL, hle]
      rw [hg, dist_self]
      exact hε
    · have hg : greedyLinearOpt2D h L U z β' θ = branch β' := by
        simp [greedyLinearOpt2D, xL, branch, θt, hle]
      rw [hg]
      exact hBall hβ'
  · have hev : ∀ᶠ β' in 𝓝 β, greedyLinearOpt2D h L U z β' θ = xL := by
      filter_upwards [(hMeanCont.continuousAt.eventually (lt_mem_nhds hgt))] with β' hβ'
      simp [greedyLinearOpt2D, xL, hβ'.le]
    exact continuousAt_const.congr_of_eventuallyEq hev

/-- **Consistency in probability of the closed-form plug-in optimal intervention**: when
$\hat{\boldsymbol{\beta}}_n \xrightarrow{P} \boldsymbol{\beta}^*$, the plug-in estimator
$\hat{\boldsymbol{x}}^{opt}_n = \mathrm{greedyLinearOpt2D}\; h\; L\; U\; \boldsymbol{z}\;
\hat{\boldsymbol{\beta}}_n\; \theta$ converges in probability to
$\boldsymbol{x}^{opt} = \mathrm{greedyLinearOpt2D}\; h\; L\; U\; \boldsymbol{z}\;
\boldsymbol{\beta}^*\; \theta$. -/
theorem tendsto_measureReal_dist_ge_greedyLinearOpt2D
    {κ : Type*} {Ω : κ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {l : Filter κ}
    {q : ℕ} {h : ℝ → ℝ} {L U : Fin 2 → ℝ} (z : EuclideanSpace ℝ (Fin q))
    {βStar : EuclideanSpace ℝ (ParamIdx 2 q)} (θ : ℝ)
    (hh_cont : Continuous h) (hh_mono : StrictMono h)
    (hLU0 : L 0 ≤ U 0) (hLU1 : L 1 ≤ U 1)
    (hβ0 : 0 < treatmentCoeff βStar 0) (hβ1 : 0 < treatmentCoeff βStar 1)
    {βHat : ∀ n, Ω n → EuclideanSpace ℝ (ParamIdx 2 q)}
    (hβHat : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (βHat n ω) βStar}) l (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n).real
      {ω | ε ≤ dist (greedyLinearOpt2D h L U z (βHat n ω) θ)
        (greedyLinearOpt2D h L U z βStar θ)}) l (𝓝 0) := by
  have hCont := continuousAt_greedyLinearOpt2D z βStar θ hh_cont hh_mono hLU0 hLU1 hβ0 hβ1
  intro ε hε
  obtain ⟨δ, hδ, hMap⟩ := Metric.continuousAt_iff.mp hCont ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hβHat δ hδ)
    (fun _ ↦ measureReal_nonneg) fun n ↦ measureReal_mono ?_ (measure_ne_top (P n) _)
  intro ω hω
  by_contra hlt
  exact (not_le_of_gt (hMap (lt_of_not_ge hlt))) hω

private theorem inner_designVec_convex_comb {p q : ℕ} (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin p)) (z : EuclideanSpace ℝ (Fin q))
    (β : EuclideanSpace ℝ (ParamIdx p q)) :
    ⟪designVec ((1 - t) • x + t • y) z, β⟫_ℝ =
      (1 - t) * ⟪designVec x z, β⟫_ℝ + t * ⟪designVec y z, β⟫_ℝ := by
  rw [inner_designVec, inner_designVec, inner_designVec]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  have hsum : (∑ r : Fin p, ((1 - t) * x r + t * y r) * treatmentCoeff β r) =
      (1 - t) * (∑ r : Fin p, x r * treatmentCoeff β r) +
        t * (∑ r : Fin p, y r * treatmentCoeff β r) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  linarith

/-- **Consistency in probability of general constrained optimal interventions**: for any continuous
cost function `C` (including both linear and cubic costs), continuous strictly increasing inverse
link `h`, unique population optimizer `xOpt` at `βStar`, and Slater interior point `xStrict`,
any sequence of plug-in optimal interventions `xHat n ω` solving `IsOptimalIntervention C h L U z
(βHat n ω) θ` converges in probability to `xOpt` whenever `βHat n →_P βStar`. -/
theorem tendsto_measureReal_dist_ge_of_isOptimalIntervention
    {κ : Type*} {Ω : κ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {l : Filter κ}
    {p q : ℕ} {C : EuclideanSpace ℝ (Fin p) → ℝ} {h : ℝ → ℝ} {L U : Fin p → ℝ}
    (z : EuclideanSpace ℝ (Fin q)) {βStar : EuclideanSpace ℝ (ParamIdx p q)} {θ : ℝ}
    {xOpt : EuclideanSpace ℝ (Fin p)}
    (hC : Continuous C) (hh_cont : Continuous h) (hh_mono : StrictMono h)
    (hxOpt_feas : xOpt ∈ feasibleSet h L U z βStar θ)
    (hxOpt_uniq : ∀ x ∈ feasibleSet h L U z βStar θ, x ≠ xOpt → C xOpt < C x)
    (hSlater : ∃ xStrict ∈ boxSet L U, θ < glmMean h xStrict z βStar)
    {βHat : ∀ n, Ω n → EuclideanSpace ℝ (ParamIdx p q)}
    (hβHat : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (βHat n ω) βStar}) l (𝓝 0))
    {xHat : ∀ n, Ω n → EuclideanSpace ℝ (Fin p)}
    (hxHat : ∀ n ω, IsOptimalIntervention C h L U z (βHat n ω) θ (xHat n ω)) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ dist (xHat n ω) xOpt}) l (𝓝 0) := by
  intro ε hε
  obtain ⟨xStrict, hxStrict_box, hxStrict_gt⟩ := hSlater
  let Kε : Set (EuclideanSpace ℝ (Fin p)) := {x ∈ boxSet L U | ε ≤ dist x xOpt}
  have hKε_compact : IsCompact Kε :=
    (isCompact_boxSet L U).inter_right
      (isClosed_le continuous_const (continuous_id.dist continuous_const))
  rcases Kε.eq_empty_or_nonempty with hKε_empty | _
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hβHat 1 zero_lt_one)
      (fun _ ↦ measureReal_nonneg) fun n ↦ measureReal_mono (fun ω hω ↦ ?_)
      (measure_ne_top (P n) _)
    exfalso
    have hmem : xHat n ω ∈ Kε := ⟨(hxHat n ω).1.1, hω⟩
    rw [hKε_empty] at hmem
    exact hmem
  · let F₀ : Set (EuclideanSpace ℝ (Fin p)) := {x ∈ Kε | θ ≤ glmMean h x z βStar}
    have hF₀_compact : IsCompact F₀ :=
      hKε_compact.inter_right (isClosed_Ici.preimage (continuous_glmMean_left hh_cont z βStar))
    have hδC : ∃ δC > 0, ∀ x ∈ Kε, θ ≤ glmMean h x z βStar → C xOpt + δC ≤ C x := by
      rcases F₀.eq_empty_or_nonempty with hF₀_empty | hF₀_ne
      · refine ⟨1, zero_lt_one, fun x hxK hxMean ↦ ?_⟩
        exfalso
        have hmem : x ∈ F₀ := ⟨hxK, hxMean⟩
        rw [hF₀_empty] at hmem
        exact hmem
      · obtain ⟨xmin, hxmin_mem, hxmin_min⟩ := hF₀_compact.exists_isMinOn hF₀_ne hC.continuousOn
        have hxmin_ne : xmin ≠ xOpt := fun heq ↦ by
          have hdist : ε ≤ dist xmin xOpt := hxmin_mem.1.2
          rw [heq, dist_self] at hdist
          linarith
        have hlt : C xOpt < C xmin :=
          hxOpt_uniq xmin ⟨hxmin_mem.1.1, hxmin_mem.2⟩ hxmin_ne
        exact ⟨C xmin - C xOpt, sub_pos.mpr hlt, fun x hxK hxMean ↦ by
          have hle : C xmin ≤ C x := @hxmin_min x ⟨hxK, hxMean⟩
          linarith⟩
    obtain ⟨δC, hδC_pos, hGap⟩ := hδC
    obtain ⟨r, hr_pos, hrBall⟩ :=
      Metric.continuousAt_iff.mp hC.continuousAt (δC / 2) (half_pos hδC_pos)
    let t : ℝ := min (1 / 2 : ℝ) (r / (2 * (dist xStrict xOpt + 1)))
    have ht_pos : 0 < t := by positivity
    have ht_le : t ≤ 1 / 2 := min_le_left _ _
    have ht_sub_nn : 0 ≤ 1 - t := by linarith
    let xt : EuclideanSpace ℝ (Fin p) := (1 - t) • xOpt + t • xStrict
    have hxt_box : xt ∈ boxSet L U :=
      (convex_boxSet L U) hxOpt_feas.1 hxStrict_box ht_sub_nn ht_pos.le (by ring)
    have hxt_dist : dist xt xOpt < r := by
      have hsub : xt - xOpt = t • (xStrict - xOpt) := by
        ext i; simp [xt]; ring
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht_pos.le, ← dist_eq_norm]
      have hle_r : t ≤ r / (2 * (dist xStrict xOpt + 1)) := min_le_right _ _
      have hden_pos : 0 < 2 * (dist xStrict xOpt + 1) := by positivity
      calc t * dist xStrict xOpt
          ≤ (r / (2 * (dist xStrict xOpt + 1))) * dist xStrict xOpt :=
            mul_le_mul_of_nonneg_right hle_r dist_nonneg
        _ < (r / (2 * (dist xStrict xOpt + 1))) * (2 * (dist xStrict xOpt + 1)) :=
            mul_lt_mul_of_pos_left (by linarith [dist_nonneg (x := xStrict) (y := xOpt)])
              (div_pos hr_pos hden_pos)
        _ = r := div_mul_cancel₀ _ hden_pos.ne'
    have hCxt_lt : C xt < C xOpt + δC / 2 := by
      linarith [(abs_lt.mp (hrBall hxt_dist)).2]
    have hxt_gt : θ < glmMean h xt z βStar := by
      rw [glmMean_def, inner_designVec_convex_comb]
      rcases lt_or_ge ⟪designVec xOpt z, βStar⟫_ℝ ⟪designVec xStrict z, βStar⟫_ℝ with
          hOptLt | hStrictLe
      · have hη_lt : ⟪designVec xOpt z, βStar⟫_ℝ <
            (1 - t) * ⟪designVec xOpt z, βStar⟫_ℝ + t * ⟪designVec xStrict z, βStar⟫_ℝ := by
          nlinarith
        exact hxOpt_feas.2.trans_lt (hh_mono hη_lt)
      · have hη_le : ⟪designVec xStrict z, βStar⟫_ℝ ≤
            (1 - t) * ⟪designVec xOpt z, βStar⟫_ℝ + t * ⟪designVec xStrict z, βStar⟫_ℝ := by
          nlinarith
        exact hxStrict_gt.trans_le (hh_mono.monotone hη_le)
    let K₁ : Set (EuclideanSpace ℝ (Fin p)) := {x ∈ Kε | C x ≤ C xt}
    have hK₁_compact : IsCompact K₁ :=
      hKε_compact.inter_right (isClosed_Iic.preimage hC)
    have hK₁_mean_lt : ∀ x ∈ K₁, glmMean h x z βStar < θ := fun x hxK₁ ↦ by
      by_contra hnot
      push Not at hnot
      linarith [hGap x hxK₁.1 hnot, hxK₁.2, hCxt_lt]
    rcases K₁.eq_empty_or_nonempty with hK₁_empty | hK₁_ne
    · have hxt_cont : ContinuousAt (fun β ↦ glmMean h xt z β) βStar :=
        (hh_cont.comp (continuous_const.inner continuous_id)).continuousAt
      obtain ⟨δβ, hδβ_pos, hδβ_ball⟩ :=
        Metric.continuousAt_iff.mp hxt_cont (glmMean h xt z βStar - θ) (sub_pos.mpr hxt_gt)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hβHat δβ hδβ_pos)
        (fun _ ↦ measureReal_nonneg) fun n ↦ measureReal_mono (fun ω hω ↦ ?_)
        (measure_ne_top (P n) _)
      by_contra hβ_lt
      simp only [Set.mem_ofPred_eq, not_le] at hβ_lt
      have hdist_mean : dist (glmMean h xt z (βHat n ω)) (glmMean h xt z βStar) <
          glmMean h xt z βStar - θ := hδβ_ball hβ_lt
      rw [Real.dist_eq, abs_lt] at hdist_mean
      have hxt_feas : xt ∈ feasibleSet h L U z (βHat n ω) θ :=
        ⟨hxt_box, by linarith⟩
      have hxHat_K₁ : xHat n ω ∈ K₁ :=
        ⟨⟨(hxHat n ω).1.1, hω⟩, (hxHat n ω).2 xt hxt_feas⟩
      rw [hK₁_empty] at hxHat_K₁
      exact hxHat_K₁
    · obtain ⟨xmax, hxmax_mem, hxmax_max⟩ := hK₁_compact.exists_isMaxOn hK₁_ne
        (Continuous.continuousOn (f := fun x ↦ ⟪designVec x z, βStar⟫_ℝ)
          ((continuous_designVec_left z).inner continuous_const))
      have hxmax_mean_lt : glmMean h xmax z βStar < θ := hK₁_mean_lt xmax hxmax_mem
      have hη_lt : ⟪designVec xmax z, βStar⟫_ℝ < ⟪designVec xt z, βStar⟫_ℝ :=
        hh_mono.lt_iff_lt.mp (hxmax_mean_lt.trans hxt_gt)
      obtain ⟨θt, _, hθt⟩ :=
        intermediate_value_Icc hη_lt.le hh_cont.continuousOn ⟨hxmax_mean_lt.le, hxt_gt.le⟩
      have hxmax_lt : ⟪designVec xmax z, βStar⟫_ℝ < θt :=
        hh_mono.lt_iff_lt.mp (hθt.symm ▸ hxmax_mean_lt)
      have hηxt_gt : θt < ⟪designVec xt z, βStar⟫_ℝ :=
        hh_mono.lt_iff_lt.mp (hθt.symm ▸ hxt_gt)
      obtain ⟨M₀, hM₀⟩ := (isCompact_boxSet L U).bddAbove_image
        (continuous_designVec_left z).norm.continuousOn
      let Md : ℝ := max M₀ 1
      have hMd_pos : 0 < Md := by positivity
      have hDesignBdd : ∀ x ∈ boxSet L U, ‖designVec x z‖ ≤ Md := fun x hx ↦
        (hM₀ (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _)
      let δ1 : ℝ := (θt - ⟪designVec xmax z, βStar⟫_ℝ) / Md
      have hδ1_pos : 0 < δ1 := div_pos (sub_pos.mpr hxmax_lt) hMd_pos
      have hδ1_spec : ∀ β, dist β βStar < δ1 → ∀ x ∈ K₁, ⟪designVec x z, β⟫_ℝ < θt := by
        intro β hβ x hxK₁
        have hdiff : ⟪designVec x z, β⟫_ℝ - ⟪designVec x z, βStar⟫_ℝ =
            ⟪designVec x z, β - βStar⟫_ℝ := by
          rw [← inner_sub_right]
        have hcs : ⟪designVec x z, β - βStar⟫_ℝ ≤ ‖designVec x z‖ * dist β βStar := by
          rw [dist_eq_norm]
          exact (abs_real_inner_le_norm _ _).trans' (le_abs_self _)
        have hmul : ‖designVec x z‖ * dist β βStar < Md * δ1 :=
          mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (hDesignBdd x hxK₁.1.1) hβ
            dist_nonneg hMd_pos
        have hcancel : Md * δ1 = θt - ⟪designVec xmax z, βStar⟫_ℝ :=
          mul_div_cancel₀ _ hMd_pos.ne'
        have hle_max : ⟪designVec x z, βStar⟫_ℝ ≤ ⟪designVec xmax z, βStar⟫_ℝ :=
          hxmax_max hxK₁
        linarith
      let δ2 : ℝ := (⟪designVec xt z, βStar⟫_ℝ - θt) / Md
      have hδ2_pos : 0 < δ2 := div_pos (sub_pos.mpr hηxt_gt) hMd_pos
      let δβ : ℝ := min δ1 δ2
      have hδβ_pos : 0 < δβ := lt_min hδ1_pos hδ2_pos
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hβHat δβ hδβ_pos)
        (fun _ ↦ measureReal_nonneg) fun n ↦ measureReal_mono (fun ω hω ↦ ?_)
        (measure_ne_top (P n) _)
      by_contra hβ_lt
      simp only [Set.mem_ofPred_eq, not_le] at hβ_lt
      have hβ_δ1 : dist (βHat n ω) βStar < δ1 := hβ_lt.trans_le (min_le_left _ _)
      have hβ_δ2 : dist (βHat n ω) βStar < δ2 := hβ_lt.trans_le (min_le_right _ _)
      have hxt_feas : xt ∈ feasibleSet h L U z (βHat n ω) θ := by
        refine ⟨hxt_box, ?_⟩
        rw [glmMean_def, ← hθt]
        refine hh_mono.monotone ?_
        have hdiff : ⟪designVec xt z, βStar⟫_ℝ - ⟪designVec xt z, βHat n ω⟫_ℝ =
            ⟪designVec xt z, βStar - βHat n ω⟫_ℝ := by
          rw [← inner_sub_right]
        have hcs :
            ⟪designVec xt z, βStar - βHat n ω⟫_ℝ ≤ ‖designVec xt z‖ * dist (βHat n ω) βStar := by
          rw [dist_comm, dist_eq_norm]
          exact (abs_real_inner_le_norm _ _).trans' (le_abs_self _)
        have hmul : ‖designVec xt z‖ * dist (βHat n ω) βStar < Md * δ2 :=
          mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (hDesignBdd xt hxt_box) hβ_δ2
            dist_nonneg hMd_pos
        have hcancel : Md * δ2 = ⟪designVec xt z, βStar⟫_ℝ - θt :=
          mul_div_cancel₀ _ hMd_pos.ne'
        linarith
      have hxHat_K₁ : xHat n ω ∈ K₁ :=
        ⟨⟨(hxHat n ω).1.1, hω⟩, (hxHat n ω).2 xt hxt_feas⟩
      have hxHat_lt : ⟪designVec (xHat n ω) z, βHat n ω⟫_ℝ < θt :=
        hδ1_spec (βHat n ω) hβ_δ1 (xHat n ω) hxHat_K₁
      have hxHat_mean_lt : glmMean h (xHat n ω) z (βHat n ω) < θ := by
        rw [glmMean_def, ← hθt]
        exact hh_mono hxHat_lt
      exact (not_le_of_gt hxHat_mean_lt) (hxHat n ω).1.2

/-- **Uniform error bound from compact outcome and intervention domains**
(Assumption `\ref{glm_unif_bound_assu}`): when outcomes take values in a compact set `K_Y ⊆ ℝ`,
recommended interventions lie in `boxSet L U`, adherence maps `hAdh` are continuous, and `h` is
continuous, the GLM residuals `ε = Y - glmMean h (hAdh X) z βStar` are uniformly bounded in
absolute value. -/
theorem exists_abs_error_le_of_isCompact_outcomes
    {κ : Type*} {Ω : κ → Type*} {K p q : ℕ} {J : Fin K → ℕ}
    {N : κ → (k : Fin K) → Fin (J k) → ℕ}
    {h : ℝ → ℝ} (hh : Continuous h) {L U : Fin p → ℝ}
    {K_Y : Set ℝ} (hKY : IsCompact K_Y)
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (βStar : EuclideanSpace ℝ (ParamIdx p q))
    (hAdh : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hhAdh : ∀ k j, Continuous (hAdh k j))
    (X_rec : ∀ n (k : Fin K), Ω n → (Fin (J k) → EuclideanSpace ℝ (Fin p)))
    (hX_box : ∀ n k ω j, X_rec n k ω j ∈ boxSet L U)
    (Y : ∀ n (k : Fin K) (j : Fin (J k)), Fin (N n k j) → Ω n → ℝ)
    (hY_mem : ∀ n k j i ω, Y n k j i ω ∈ K_Y)
    (ε : ∀ n (k : Fin K) (j : Fin (J k)), Fin (N n k j) → Ω n → ℝ)
    (hY_eq : ∀ n k j i ω,
      Y n k j i ω = glmMean h (hAdh k j (X_rec n k ω j)) (z k j) βStar + ε n k j i ω) :
    ∃ C_err : ℝ, ∀ n k j i ω, |ε n k j i ω| ≤ C_err := by
  obtain ⟨C_Y, hCY⟩ := hKY.bddAbove_image continuous_abs.continuousOn
  have hCenterBdd : ∀ (k : Fin K) (j : Fin (J k)),
      ∃ M : ℝ, ∀ x ∈ boxSet L U, |glmMean h (hAdh k j x) (z k j) βStar| ≤ M := fun k j ↦ by
    obtain ⟨M, hM⟩ := (isCompact_boxSet L U).bddAbove_image
      (continuous_abs.comp ((continuous_glmMean_left hh (z k j) βStar).comp
        (hhAdh k j))).continuousOn
    exact ⟨M, fun x hx ↦ hM (Set.mem_image_of_mem _ hx)⟩
  choose M_kj hM_kj using hCenterBdd
  let M_max : ℝ := Finset.univ.fold max 0 fun kj : Σ k : Fin K, Fin (J k) ↦ |M_kj kj.1 kj.2|
  refine ⟨max C_Y 0 + M_max, fun n k j i ω ↦ ?_⟩
  have hε_eq : ε n k j i ω = Y n k j i ω - glmMean h (hAdh k j (X_rec n k ω j)) (z k j) βStar := by
    linarith [hY_eq n k j i ω]
  have hY_le : |Y n k j i ω| ≤ max C_Y 0 :=
    (hCY (Set.mem_image_of_mem _ (hY_mem n k j i ω))).trans (le_max_left _ _)
  have hMean_le : |glmMean h (hAdh k j (X_rec n k ω j)) (z k j) βStar| ≤ M_max := by
    calc |glmMean h (hAdh k j (X_rec n k ω j)) (z k j) βStar|
        ≤ M_kj k j := hM_kj k j _ (hX_box n k ω j)
      _ ≤ |M_kj k j| := le_abs_self _
      _ ≤ M_max := (Finset.le_fold_max |M_kj k j|).mpr
          (Or.inr ⟨⟨k, j⟩, Finset.mem_univ _, le_rfl⟩)
  rw [hε_eq]
  exact (abs_sub _ _).trans (add_le_add hY_le hMean_le)

end Papers.arxiv_2307_06552
