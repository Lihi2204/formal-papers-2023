module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salar Fattahi, Andres Gomez, "Solution Path
   of Time-varying Markov Random Fields with Discrete Regularization", arXiv:2307.13750,
   https://arxiv.org/abs/2307.13750. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Problem Formulation and Discrete-Regularized ProxGL Estimator

This module formalizes the exponential family parameterization, empirical moment parameters,
the discrete-regularized constrained optimization problem `(ProxGL)`, its coordinatewise
decoupling `(generaloptrepeated)`, and the sparsely-changing and smoothly-changing time-varying
Markov random field classes from Sections 2 and 4 of Salar Fattahi and Andrés Gómez,
*"Solution Path of Time-varying Markov Random Fields with Discrete Regularization"*
(`arXiv:2307.13750v1`).

## Main declarations

- `expFamilyDensity`, `meanParam`, `empiricalMean`, `backwardApproxBias`: exponential family
  densities, population and empirical sufficient-statistic moments, and backward-mapping
  approximation bias (Section 2).
- `temporalPenalty`, `absRegularizer`, `temporalRegularizer`, `proxGLObjective`,
  `IsProxGLFeasible`, `IsProxGLOptimal`: the `(ProxGL)` estimator and its box constraints
  (Section 4, Equation `generalopt1`).
- `coordProxGLObjective`, `IsCoordProxGLFeasible`, `IsCoordProxGLOptimal`,
  `proxGLObjective_eq_sum_coordProxGLObjective`, `isProxGLOptimal_iff_forall_coord`:
  exact decoupling of `(ProxGL)` into $p$ independent 1D coordinate subproblems
  (Equation `generaloptrepeated`).
- `IsSparselyChanging`, `isSparselyChanging_of_support_card_le`, `IsSmoothlyChanging`:
  sparsely-changing and smoothly-changing parameter classes (Definitions 1 and 2).

## Source correspondence

- Equation `exp` (`main_arXiv.tex:282`) -> `expFamilyDensity`
- Section 2.1 empirical moments (`main_arXiv.tex:310`) -> `meanParam`, `empiricalMean`
- Equation `generalopt1` (`main_arXiv.tex:362-367`) -> `proxGLObjective`, `IsProxGLFeasible`,
  `IsProxGLOptimal`
- Equation `generaloptrepeated` (`main_arXiv.tex:450-455`) -> `coordProxGLObjective`,
  `proxGLObjective_eq_sum_coordProxGLObjective`, `isProxGLOptimal_iff_forall_coord`
- Definition `assump:sparse` (`main_arXiv.tex:386-388`) -> `IsSparselyChanging`,
  `isSparselyChanging_of_support_card_le`
- Definition `assump:smooth` (`main_arXiv.tex:393-395`) -> `IsSmoothlyChanging`
-/

@[expose] public section

namespace Papers.arxiv_2307_13750

open MeasureTheory Set
open scoped BigOperators

/-! ### Section 2: Exponential family densities and moment parameters -/

section ExpFamily

variable {X ι : Type*}

/-- Exponential family density $\exp(\langle \theta, \phi(x)\rangle - A(\theta))$ with sufficient
statistic $\phi$ and log-partition function $A$. -/
noncomputable def expFamilyDensity [Fintype ι] (ϕ : X → ι → ℝ) (A : (ι → ℝ) → ℝ)
    (θ : ι → ℝ) (x : X) : ℝ :=
  Real.exp ((∑ i : ι, θ i * ϕ x i) - A θ)

lemma expFamilyDensity_def [Fintype ι] (ϕ : X → ι → ℝ) (A : (ι → ℝ) → ℝ) (θ : ι → ℝ) (x : X) :
    expFamilyDensity ϕ A θ x = Real.exp ((∑ i : ι, θ i * ϕ x i) - A θ) :=
  rfl

@[simp]
lemma expFamilyDensity_pos [Fintype ι] (ϕ : X → ι → ℝ) (A : (ι → ℝ) → ℝ) (θ : ι → ℝ) (x : X) :
    0 < expFamilyDensity ϕ A θ x :=
  Real.exp_pos _

lemma expFamilyDensity_nonneg [Fintype ι] (ϕ : X → ι → ℝ) (A : (ι → ℝ) → ℝ) (θ : ι → ℝ) (x : X) :
    0 ≤ expFamilyDensity ϕ A θ x :=
  (expFamilyDensity_pos ϕ A θ x).le

/-- Population mean (moment) parameter $\mu_i = \mathbb{E}[\phi_i(X)]$ of sufficient statistic
$\phi$ under measure $P$. -/
noncomputable def meanParam [MeasurableSpace X] (P : Measure X) (ϕ : X → ι → ℝ) : ι → ℝ :=
  fun i ↦ ∫ x, ϕ x i ∂P

lemma meanParam_def [MeasurableSpace X] (P : Measure X) (ϕ : X → ι → ℝ) :
    meanParam P ϕ = fun i ↦ ∫ x, ϕ x i ∂P :=
  rfl

@[simp]
lemma meanParam_apply [MeasurableSpace X] (P : Measure X) (ϕ : X → ι → ℝ) (i : ι) :
    meanParam P ϕ i = ∫ x, ϕ x i ∂P :=
  rfl

/-- Empirical mean parameter $\widehat{\mu}_i = N^{-1} \sum_{s=1}^N \phi_i(x^{(s)})$ computed from
$N$ observations. -/
noncomputable def empiricalMean (ϕ : X → ι → ℝ) {N : ℕ} (x : Fin N → X) : ι → ℝ :=
  fun i ↦ (N : ℝ)⁻¹ * ∑ s : Fin N, ϕ (x s) i

lemma empiricalMean_def (ϕ : X → ι → ℝ) {N : ℕ} (x : Fin N → X) :
    empiricalMean ϕ x = fun i ↦ (N : ℝ)⁻¹ * ∑ s : Fin N, ϕ (x s) i :=
  rfl

@[simp]
lemma empiricalMean_apply (ϕ : X → ι → ℝ) {N : ℕ} (x : Fin N → X) (i : ι) :
    empiricalMean ϕ x i = (N : ℝ)⁻¹ * ∑ s : Fin N, ϕ (x s) i :=
  rfl

/-- Approximation bias $\Delta_t = \|\theta^\star - \widetilde{F}^*(\mu^\star)\|_\infty$ of an
approximate backward mapping at the population mean parameter. -/
noncomputable def backwardApproxBias [Fintype ι] (θStar : ι → ℝ)
    (FStarTilde : (ι → ℝ) → (ι → ℝ)) (μStar : ι → ℝ) : ℝ :=
  ‖θStar - FStarTilde μStar‖

lemma backwardApproxBias_def [Fintype ι] (θStar : ι → ℝ)
    (FStarTilde : (ι → ℝ) → (ι → ℝ)) (μStar : ι → ℝ) :
    backwardApproxBias θStar FStarTilde μStar = ‖θStar - FStarTilde μStar‖ :=
  rfl

lemma backwardApproxBias_nonneg [Fintype ι] (θStar : ι → ℝ)
    (FStarTilde : (ι → ℝ) → (ι → ℝ)) (μStar : ι → ℝ) :
    0 ≤ backwardApproxBias θStar FStarTilde μStar :=
  norm_nonneg _

end ExpFamily

/-! ### Section 4: Discrete-regularized `(ProxGL)` formulation -/

/-- Scalar temporal regularizer penalty: $\mathbb{I}[x \ne 0]$ when $q = 0$, and $|x|^q$ when
$q \ne 0$. This avoids the $0^0 = 1$ convention of `Real.rpow` at $q = 0$. -/
noncomputable def temporalPenalty (q x : ℝ) : ℝ :=
  Set.indicator ({0} : Set ℝ) (fun _ ↦ Set.indicator ({0}ᶜ : Set ℝ) (fun _ ↦ (1 : ℝ)) x) q +
    Set.indicator ({0}ᶜ : Set ℝ) (fun r ↦ |x| ^ r) q

lemma temporalPenalty_def (q x : ℝ) :
    temporalPenalty q x =
      Set.indicator ({0} : Set ℝ) (fun _ ↦ Set.indicator ({0}ᶜ : Set ℝ) (fun _ ↦ (1 : ℝ)) x) q +
        Set.indicator ({0}ᶜ : Set ℝ) (fun r ↦ |x| ^ r) q :=
  rfl

lemma temporalPenalty_zero_left_zero : temporalPenalty 0 0 = 0 := by
  simp [temporalPenalty]

lemma temporalPenalty_zero_left_of_ne_zero {x : ℝ} (hx : x ≠ 0) : temporalPenalty 0 x = 1 := by
  simp [temporalPenalty, hx]

lemma temporalPenalty_of_ne_zero {q : ℝ} (hq : q ≠ 0) (x : ℝ) :
    temporalPenalty q x = |x| ^ q := by
  simp [temporalPenalty, hq]

lemma temporalPenalty_of_pos {q : ℝ} (hq : 0 < q) (x : ℝ) :
    temporalPenalty q x = |x| ^ q :=
  temporalPenalty_of_ne_zero hq.ne' x

@[simp]
lemma temporalPenalty_zero_right {q : ℝ} (hq : 0 ≤ q) : temporalPenalty q 0 = 0 := by
  rcases hq.eq_or_lt with rfl | hq_pos
  · simp [temporalPenalty]
  · simp [temporalPenalty_of_pos hq_pos, Real.zero_rpow hq_pos.ne']

@[simp]
lemma temporalPenalty_neg (q x : ℝ) : temporalPenalty q (-x) = temporalPenalty q x := by
  by_cases hq : q = 0
  · subst hq
    by_cases hx : x = 0
    · simp [hx]
    · rw [temporalPenalty_zero_left_of_ne_zero (neg_ne_zero.mpr hx),
        temporalPenalty_zero_left_of_ne_zero hx]
  · simp [temporalPenalty_of_ne_zero hq]

lemma temporalPenalty_nonneg {q : ℝ} (hq : 0 ≤ q) (x : ℝ) : 0 ≤ temporalPenalty q x := by
  rcases hq.eq_or_lt with rfl | hq_pos
  · by_cases hx : x = 0
    · simp [hx]
    · simp [temporalPenalty_zero_left_of_ne_zero hx]
  · rw [temporalPenalty_of_pos hq_pos]
    exact Real.rpow_nonneg (abs_nonneg x) q

/-- Sum of zero-exponent temporal penalties over a finite index type equals the $\ell_0$ support
cardinality. -/
lemma sum_temporalPenalty_zero_eq_ncard_support {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    (∑ i : ι, temporalPenalty 0 (v i)) = (Set.ncard (Function.support v) : ℝ) := by
  classical
  have hterm : ∀ i : ι, temporalPenalty 0 (v i) = if v i ≠ 0 then (1 : ℝ) else 0 := by
    intro i
    by_cases hi : v i = 0
    · simp [hi]
    · simp [hi, temporalPenalty_zero_left_of_ne_zero hi]
  simp_rw [hterm]
  rw [Finset.sum_boole]
  congr 1
  rw [← Set.ncard_coe_finset]
  congr 1
  ext i
  simp [Function.mem_support]

/-- Absolute $\ell_0$ regularizer $\sum_{t=0}^T \|\theta_t\|_0$ across time steps $t = 0, \dots, T$.
-/
noncomputable def absRegularizer {T : ℕ} {ι : Type*}
    (θ : Fin (T + 1) → ι → ℝ) : ℝ :=
  ∑ t : Fin (T + 1), (Set.ncard (Function.support (θ t)) : ℝ)

lemma absRegularizer_def {T : ℕ} {ι : Type*} (θ : Fin (T + 1) → ι → ℝ) :
    absRegularizer θ = ∑ t : Fin (T + 1), (Set.ncard (Function.support (θ t)) : ℝ) :=
  rfl

lemma absRegularizer_nonneg {T : ℕ} {ι : Type*} (θ : Fin (T + 1) → ι → ℝ) :
    0 ≤ absRegularizer θ :=
  Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- Temporal regularizer $\sum_{t=1}^T \|\theta_t - \theta_{t-1}\|_q^q$ (with $\ell_0$ count for
$q = 0$) across consecutive time differences. -/
noncomputable def temporalRegularizer {T : ℕ} {ι : Type*} [Fintype ι] (q : ℝ)
    (θ : Fin (T + 1) → ι → ℝ) : ℝ :=
  ∑ s : Fin T, ∑ i : ι, temporalPenalty q (θ s.succ i - θ s.castSucc i)

lemma temporalRegularizer_def {T : ℕ} {ι : Type*} [Fintype ι] (q : ℝ)
    (θ : Fin (T + 1) → ι → ℝ) :
    temporalRegularizer q θ =
      ∑ s : Fin T, ∑ i : ι, temporalPenalty q (θ s.succ i - θ s.castSucc i) :=
  rfl

lemma temporalRegularizer_zero_eq_sum_ncard_diff {T : ℕ} {ι : Type*} [Fintype ι]
    (θ : Fin (T + 1) → ι → ℝ) :
    temporalRegularizer 0 θ =
      ∑ s : Fin T, (Set.ncard (Function.support (θ s.succ - θ s.castSucc)) : ℝ) := by
  unfold temporalRegularizer
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  exact sum_temporalPenalty_zero_eq_ncard_support (θ s.succ - θ s.castSucc)

lemma temporalRegularizer_of_pos {T : ℕ} {ι : Type*} [Fintype ι] {q : ℝ} (hq : 0 < q)
    (θ : Fin (T + 1) → ι → ℝ) :
    temporalRegularizer q θ =
      ∑ s : Fin T, ∑ i : ι, |θ s.succ i - θ s.castSucc i| ^ q := by
  unfold temporalRegularizer
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  exact temporalPenalty_of_pos hq _

lemma temporalRegularizer_nonneg {T : ℕ} {ι : Type*} [Fintype ι] {q : ℝ} (hq : 0 ≤ q)
    (θ : Fin (T + 1) → ι → ℝ) :
    0 ≤ temporalRegularizer q θ :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ temporalPenalty_nonneg hq _

/-- Objective function $\gamma \sum_{t=0}^T \|\theta_t\|_0 +
(1 - \gamma) \sum_{t=1}^T \|\theta_t - \theta_{t-1}\|_q^q$ of `(ProxGL)`. -/
noncomputable def proxGLObjective {T : ℕ} {ι : Type*} [Fintype ι] (γ q : ℝ)
    (θ : Fin (T + 1) → ι → ℝ) : ℝ :=
  γ * absRegularizer θ + (1 - γ) * temporalRegularizer q θ

lemma proxGLObjective_def {T : ℕ} {ι : Type*} [Fintype ι] (γ q : ℝ)
    (θ : Fin (T + 1) → ι → ℝ) :
    proxGLObjective γ q θ = γ * absRegularizer θ + (1 - γ) * temporalRegularizer q θ :=
  rfl

/-- Single-coordinate objective $\gamma \sum_{t=0}^T \mathbb{I}[\theta_t \ne 0] +
(1 - \gamma) \sum_{t=1}^T |\theta_t - \theta_{t-1}|^q$ from `(generaloptrepeated)`. -/
noncomputable def coordProxGLObjective {T : ℕ} (γ q : ℝ) (θCoord : Fin (T + 1) → ℝ) : ℝ :=
  γ * (∑ t : Fin (T + 1), temporalPenalty 0 (θCoord t)) +
    (1 - γ) * (∑ s : Fin T, temporalPenalty q (θCoord s.succ - θCoord s.castSucc))

lemma coordProxGLObjective_def {T : ℕ} (γ q : ℝ) (θCoord : Fin (T + 1) → ℝ) :
    coordProxGLObjective γ q θCoord =
      γ * (∑ t : Fin (T + 1), temporalPenalty 0 (θCoord t)) +
        (1 - γ) * (∑ s : Fin T, temporalPenalty q (θCoord s.succ - θCoord s.castSucc)) :=
  rfl

/-- The `(ProxGL)` objective decomposes additively into independent 1D coordinate objectives. -/
theorem proxGLObjective_eq_sum_coordProxGLObjective {T : ℕ} {ι : Type*} [Fintype ι] (γ q : ℝ)
    (θ : Fin (T + 1) → ι → ℝ) :
    proxGLObjective γ q θ = ∑ i : ι, coordProxGLObjective γ q (fun t ↦ θ t i) := by
  unfold proxGLObjective absRegularizer temporalRegularizer coordProxGLObjective
  simp_rw [← sum_temporalPenalty_zero_eq_ncard_support]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  congr 2
  exact Finset.sum_comm

/-- Box feasibility $\|\theta_t - c_t\|_\infty \le \lambda_t$ for all $t = 0, \dots, T$ in
`(ProxGL)`. -/
def IsProxGLFeasible {T : ℕ} {ι : Type*} [Fintype ι]
    (center : Fin (T + 1) → ι → ℝ) (lam : Fin (T + 1) → ℝ)
    (θ : Fin (T + 1) → ι → ℝ) : Prop :=
  ∀ t : Fin (T + 1), ‖θ t - center t‖ ≤ lam t

@[simp]
lemma isProxGLFeasible_iff {T : ℕ} {ι : Type*} [Fintype ι]
    {center : Fin (T + 1) → ι → ℝ} {lam : Fin (T + 1) → ℝ}
    {θ : Fin (T + 1) → ι → ℝ} :
    IsProxGLFeasible center lam θ ↔ ∀ t : Fin (T + 1), ‖θ t - center t‖ ≤ lam t :=
  Iff.rfl

lemma IsProxGLFeasible.lam_nonneg {T : ℕ} {ι : Type*} [Fintype ι]
    {center : Fin (T + 1) → ι → ℝ} {lam : Fin (T + 1) → ℝ}
    {θ : Fin (T + 1) → ι → ℝ} (h : IsProxGLFeasible center lam θ) (t : Fin (T + 1)) :
    0 ≤ lam t :=
  (norm_nonneg _).trans (h t)

lemma IsProxGLFeasible.abs_sub_le {T : ℕ} {ι : Type*} [Fintype ι]
    {center : Fin (T + 1) → ι → ℝ} {lam : Fin (T + 1) → ℝ}
    {θ : Fin (T + 1) → ι → ℝ} (h : IsProxGLFeasible center lam θ)
    (t : Fin (T + 1)) (i : ι) :
    |θ t i - center t i| ≤ lam t :=
  (norm_le_pi_norm (θ t - center t) i).trans (h t)

/-- Coordinatewise characterization of `(ProxGL)` feasibility when $\lambda_t \ge 0$. -/
lemma isProxGLFeasible_iff_forall_coord {T : ℕ} {ι : Type*} [Fintype ι]
    {center : Fin (T + 1) → ι → ℝ} {lam : Fin (T + 1) → ℝ} (hlam : ∀ t, 0 ≤ lam t)
    {θ : Fin (T + 1) → ι → ℝ} :
    IsProxGLFeasible center lam θ ↔
      ∀ i : ι, ∀ t : Fin (T + 1), |θ t i - center t i| ≤ lam t := by
  constructor
  · intro h i t
    exact h.abs_sub_le t i
  · intro h t
    exact (pi_norm_le_iff_of_nonneg (hlam t)).mpr fun i ↦ h i t

/-- Global optimality of $\widehat{\theta}$ for `(ProxGL)`. -/
def IsProxGLOptimal {T : ℕ} {ι : Type*} [Fintype ι] (γ q : ℝ)
    (center : Fin (T + 1) → ι → ℝ) (lam : Fin (T + 1) → ℝ)
    (θHat : Fin (T + 1) → ι → ℝ) : Prop :=
  IsProxGLFeasible center lam θHat ∧
    ∀ θ : Fin (T + 1) → ι → ℝ, IsProxGLFeasible center lam θ →
      proxGLObjective γ q θHat ≤ proxGLObjective γ q θ

@[simp]
lemma isProxGLOptimal_iff {T : ℕ} {ι : Type*} [Fintype ι] {γ q : ℝ}
    {center : Fin (T + 1) → ι → ℝ} {lam : Fin (T + 1) → ℝ}
    {θHat : Fin (T + 1) → ι → ℝ} :
    IsProxGLOptimal γ q center lam θHat ↔
      IsProxGLFeasible center lam θHat ∧
        ∀ θ : Fin (T + 1) → ι → ℝ, IsProxGLFeasible center lam θ →
          proxGLObjective γ q θHat ≤ proxGLObjective γ q θ :=
  Iff.rfl

/-- Single-coordinate box feasibility $|\theta_t - c_t| \le \lambda_t$ for all $t = 0, \dots, T$. -/
def IsCoordProxGLFeasible {T : ℕ} (centerCoord lam : Fin (T + 1) → ℝ)
    (θCoord : Fin (T + 1) → ℝ) : Prop :=
  ∀ t : Fin (T + 1), |θCoord t - centerCoord t| ≤ lam t

@[simp]
lemma isCoordProxGLFeasible_iff {T : ℕ} {centerCoord lam θCoord : Fin (T + 1) → ℝ} :
    IsCoordProxGLFeasible centerCoord lam θCoord ↔
      ∀ t : Fin (T + 1), |θCoord t - centerCoord t| ≤ lam t :=
  Iff.rfl

/-- Single-coordinate optimality for the decoupled 1D `(ProxGL)` subproblem. -/
def IsCoordProxGLOptimal {T : ℕ} (γ q : ℝ) (centerCoord lam : Fin (T + 1) → ℝ)
    (θHatCoord : Fin (T + 1) → ℝ) : Prop :=
  IsCoordProxGLFeasible centerCoord lam θHatCoord ∧
    ∀ θCoord : Fin (T + 1) → ℝ, IsCoordProxGLFeasible centerCoord lam θCoord →
      coordProxGLObjective γ q θHatCoord ≤ coordProxGLObjective γ q θCoord

@[simp]
lemma isCoordProxGLOptimal_iff {T : ℕ} {γ q : ℝ} {centerCoord lam θHatCoord : Fin (T + 1) → ℝ} :
    IsCoordProxGLOptimal γ q centerCoord lam θHatCoord ↔
      IsCoordProxGLFeasible centerCoord lam θHatCoord ∧
        ∀ θCoord : Fin (T + 1) → ℝ, IsCoordProxGLFeasible centerCoord lam θCoord →
          coordProxGLObjective γ q θHatCoord ≤ coordProxGLObjective γ q θCoord :=
  Iff.rfl

/-- `(ProxGL)` optimality decouples into independent 1D coordinatewise optimality across all
$i \in \iota$. -/
theorem isProxGLOptimal_iff_forall_coord {T : ℕ} {ι : Type*} [Fintype ι] {γ q : ℝ}
    {center : Fin (T + 1) → ι → ℝ} {lam : Fin (T + 1) → ℝ} (hlam : ∀ t, 0 ≤ lam t)
    {θHat : Fin (T + 1) → ι → ℝ} :
    IsProxGLOptimal γ q center lam θHat ↔
      ∀ i : ι, IsCoordProxGLOptimal γ q (fun t ↦ center t i) lam (fun t ↦ θHat t i) := by
  classical
  constructor
  · rintro ⟨hfeas, hopt⟩ i
    refine ⟨fun t ↦ hfeas.abs_sub_le t i, fun θCoord hθCoord ↦ ?_⟩
    let θAlt : Fin (T + 1) → ι → ℝ := fun t j ↦ if j = i then θCoord t else θHat t j
    have hAltFeas : IsProxGLFeasible center lam θAlt := by
      rw [isProxGLFeasible_iff_forall_coord hlam]
      intro j t
      by_cases hji : j = i
      · subst hji
        simpa [θAlt] using hθCoord t
      · simpa [θAlt, hji] using hfeas.abs_sub_le t j
    have hineq := hopt θAlt hAltFeas
    rw [proxGLObjective_eq_sum_coordProxGLObjective,
      proxGLObjective_eq_sum_coordProxGLObjective] at hineq
    have hsplit_lhs := Finset.add_sum_erase Finset.univ
      (fun j ↦ coordProxGLObjective γ q (fun t ↦ θHat t j)) (Finset.mem_univ i)
    have hsplit_rhs := Finset.add_sum_erase Finset.univ
      (fun j ↦ coordProxGLObjective γ q (fun t ↦ θAlt t j)) (Finset.mem_univ i)
    have hrest :
        ∑ j ∈ Finset.univ.erase i, coordProxGLObjective γ q (fun t ↦ θAlt t j) =
          ∑ j ∈ Finset.univ.erase i, coordProxGLObjective γ q (fun t ↦ θHat t j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [θAlt, hji]
    have hi_eq : (fun t ↦ θAlt t i) = θCoord := by
      ext t
      simp [θAlt]
    linarith [hsplit_lhs, hsplit_rhs, hrest, hi_eq ▸ hsplit_rhs]
  · intro hcoord
    refine ⟨(isProxGLFeasible_iff_forall_coord hlam).mpr fun i t ↦ (hcoord i).1 t, fun θ hθ ↦ ?_⟩
    rw [proxGLObjective_eq_sum_coordProxGLObjective, proxGLObjective_eq_sum_coordProxGLObjective]
    exact Finset.sum_le_sum fun i _ ↦ (hcoord i).2 (fun t ↦ θ t i) fun t ↦ hθ.abs_sub_le t i

/-! ### Sparsely-changing and smoothly-changing MRF classes -/

/-- A time-varying MRF parameter trajectory $\theta^\star$ is sparsely-changing with parameter
$D_0 \ge 0$ if $\|\theta^\star_t - \theta^\star_{t-1}\|_0 \le D_0$ for all $t = 1, \dots, T$
(Definition 1). -/
def IsSparselyChanging {T : ℕ} {ι : Type*} (D₀ : ℝ)
    (θStar : Fin (T + 1) → ι → ℝ) : Prop :=
  0 ≤ D₀ ∧
    ∀ s : Fin T, (Set.ncard (Function.support (θStar s.succ - θStar s.castSucc)) : ℝ) ≤ D₀

@[simp]
lemma isSparselyChanging_iff {T : ℕ} {ι : Type*} {D₀ : ℝ}
    {θStar : Fin (T + 1) → ι → ℝ} :
    IsSparselyChanging D₀ θStar ↔
      0 ≤ D₀ ∧
        ∀ s : Fin T, (Set.ncard (Function.support (θStar s.succ - θStar s.castSucc)) : ℝ) ≤ D₀ :=
  Iff.rfl

/-- Time-varying MRFs whose individual parameters have at most $S_0$ nonzeros at every step are
automatically sparsely-changing with parameter $2 S_0$ (`main_arXiv.tex:390`). -/
theorem isSparselyChanging_of_support_card_le {T : ℕ} {ι : Type*} [Finite ι] {S₀ : ℝ}
    (hS₀ : 0 ≤ S₀) {θStar : Fin (T + 1) → ι → ℝ}
    (hθ : ∀ t : Fin (T + 1), (Set.ncard (Function.support (θStar t)) : ℝ) ≤ S₀) :
    IsSparselyChanging (2 * S₀) θStar := by
  refine ⟨by linarith, fun s ↦ ?_⟩
  have hsub : Function.support (θStar s.succ - θStar s.castSucc) ⊆
      Function.support (θStar s.succ) ∪ Function.support (θStar s.castSucc) := by
    intro i hi
    simp only [Function.mem_support, Pi.sub_apply, sub_ne_zero] at hi
    by_contra hmem
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hmem
    exact hi (hmem.1.trans hmem.2.symm)
  have hcard : Set.ncard (Function.support (θStar s.succ - θStar s.castSucc)) ≤
      Set.ncard (Function.support (θStar s.succ)) +
        Set.ncard (Function.support (θStar s.castSucc)) :=
    (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _)
  have hcast : (Set.ncard (Function.support (θStar s.succ - θStar s.castSucc)) : ℝ) ≤
      (Set.ncard (Function.support (θStar s.succ)) : ℝ) +
        (Set.ncard (Function.support (θStar s.castSucc)) : ℝ) := by
    exact_mod_cast hcard
  linarith [hθ s.succ, hθ s.castSucc]

/-- A time-varying MRF parameter trajectory $\theta^\star$ is smoothly-changing with parameters
$(q, D)$ if $\sum_{t=1}^T |\theta^\star_{t;i} - \theta^\star_{t-1;i}|^q \le D$ for every coordinate
$i$ (Definition 2). -/
def IsSmoothlyChanging {T : ℕ} {ι : Type*} (q D : ℝ) (θStar : Fin (T + 1) → ι → ℝ) : Prop :=
  0 ≤ D ∧ ∀ i : ι, (∑ s : Fin T, |θStar s.succ i - θStar s.castSucc i| ^ q) ≤ D

@[simp]
lemma isSmoothlyChanging_iff {T : ℕ} {ι : Type*} {q D : ℝ} {θStar : Fin (T + 1) → ι → ℝ} :
    IsSmoothlyChanging q D θStar ↔
      0 ≤ D ∧ ∀ i : ι, (∑ s : Fin T, |θStar s.succ i - θStar s.castSucc i| ^ q) ≤ D :=
  Iff.rfl

end Papers.arxiv_2307_13750
