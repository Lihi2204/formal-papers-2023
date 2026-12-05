module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andreas Schlaginhaufen and Maryam Kamgarpour, "Identifiability and Generalizability in Constrained
Inverse Reinforcement Learning", arXiv:2306.00629 (v1), https://arxiv.org/abs/2306.00629. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.LinearProgramming
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Constrained Markov Decision Processes and Occupancy Polytopes

Formalization of the finite-state, finite-action discounted Constrained Markov Decision Process
(CMDP) model, Bellman flow constraints, constrained occupancy polytopes, potential-shaping
subspace, and regularized RL solution maps from Sections 2 and 3.1 of Schlaginhaufen and
Kamgarpour, "Identifiability and Generalizability in Constrained Inverse Reinforcement Learning"
(`arXiv:2306.00629v1`).

## Main declarations

- `Papers.arxiv_2306_00629.toEuclid`, `Papers.arxiv_2306_00629.onesVec`,
  `Papers.arxiv_2306_00629.basisVec`, `Papers.arxiv_2306_00629.nonnegOrthant`,
  `Papers.arxiv_2306_00629.probSimplex`, `Papers.arxiv_2306_00629.stateSum`,
  `Papers.arxiv_2306_00629.condActionDist`: Euclidean embeddings, orthants, simplexes, and
  state-action marginals.
- `Papers.arxiv_2306_00629.flowCol`, `Papers.arxiv_2306_00629.bellmanFlowSet`,
  `Papers.arxiv_2306_00629.feasibleSet`, `Papers.arxiv_2306_00629.potentialShapingSubspace`:
  the Bellman occupancy polytope $\mathcal{M}$, constrained occupancy polytope $\mathcal{F}$, and
  potential-shaping subspace $\mathcal{U} = \mathrm{span}(\mathbf{E} - \gamma \mathbf{P})$.
- `Papers.arxiv_2306_00629.cmdpObj`, `Papers.arxiv_2306_00629.rlSet`,
  `Papers.arxiv_2306_00629.unconstrainedRLSet`,
  `Papers.arxiv_2306_00629.subsingleton_rlSet_of_strictConvexOn`,
  `Papers.arxiv_2306_00629.nonempty_rlSet_of_continuousOn`: the regularized occupancy objective
  $J(\boldsymbol{\mu}, \mathbf{r}) = \langle \mathbf{r}, \boldsymbol{\mu} \rangle -
  f(\boldsymbol{\mu})$ and the constrained and unconstrained RL solution maps
  $\mathsf{RL}_{\mathcal{F}}$ and $\mathsf{RL}_{\mathcal{M}}$.

## Source correspondence

- Section 2 (`\label{sec:background}`, `\eqref{eq:vector_convention}`): `toEuclid`, `onesVec`,
  `basisVec`, `nonnegOrthant`, `probSimplex`, `stateSum`, `condActionDist`.
- Section 3.1 (`\label{sec:convex_viewpoint}`, `\eqref{eq:bellman_flow}`, `\eqref{eq:cmdp_occ}`,
  `\eqref{eq:feasible_occ}`): `flowCol`, `bellmanFlowSet`, `feasibleSet`,
  `potentialShapingSubspace`, `cmdpObj`, `rlSet`, `unconstrainedRLSet`,
  `subsingleton_rlSet_of_strictConvexOn`, `nonempty_rlSet_of_continuousOn`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2306_00629

/-! ### Euclidean Coordinates, Orthants, and Probability Simplexes -/

section EuclideanHelpers

variable {ι S A : Type*}

/-- Embeds a real function `ι → ℝ` into `EuclideanSpace ℝ ι`. -/
def toEuclid (f : ι → ℝ) : EuclideanSpace ℝ ι := WithLp.toLp 2 f

/-- Definitional unfolding of `toEuclid`. -/
lemma toEuclid_def (f : ι → ℝ) : toEuclid f = WithLp.toLp 2 f := rfl

/-- Coordinate evaluation of `toEuclid f`. -/
@[simp, grind =] lemma toEuclid_apply (f : ι → ℝ) (i : ι) : toEuclid f i = f i := rfl

/-- Linearity of `toEuclid` under addition. -/
@[simp] lemma toEuclid_add (f g : ι → ℝ) : toEuclid (f + g) = toEuclid f + toEuclid g := rfl

/-- Linearity of `toEuclid` under scalar multiplication. -/
@[simp] lemma toEuclid_smul (c : ℝ) (f : ι → ℝ) : toEuclid (c • f) = c • toEuclid f := rfl

/-- All-ones vector $\mathbf{1}_\iota \in \mathbb{R}^\iota$. -/
def onesVec (ι : Type*) : EuclideanSpace ℝ ι := toEuclid (fun _ ↦ (1 : ℝ))

/-- Definitional unfolding of `onesVec`. -/
lemma onesVec_def : onesVec ι = toEuclid (fun _ ↦ (1 : ℝ)) := rfl

/-- Coordinate evaluation of `onesVec`. -/
@[simp, grind =] lemma onesVec_apply (i : ι) : onesVec ι i = 1 := rfl

/-- Standard unit basis vector $\mathbf{e}_i \in \mathbb{R}^\iota$. -/
def basisVec [DecidableEq ι] (i : ι) : EuclideanSpace ℝ ι :=
  toEuclid (fun j ↦ if j = i then 1 else 0)

/-- Definitional unfolding of `basisVec`. -/
lemma basisVec_def [DecidableEq ι] (i : ι) :
    basisVec i = toEuclid (fun j ↦ if j = i then 1 else 0) := rfl

/-- Coordinate evaluation of `basisVec`. -/
@[simp, grind =] lemma basisVec_apply [DecidableEq ι] (i j : ι) :
    basisVec i j = if j = i then 1 else 0 := rfl

/-- Euclidean norm of `basisVec i` is `1`. -/
@[simp] lemma norm_basisVec [Fintype ι] [DecidableEq ι] (i : ι) : ‖basisVec i‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp

/-- Inner product formula in `EuclideanSpace ℝ ι` as a finite sum. -/
lemma inner_euclid_eq_sum [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫_ℝ = ∑ i : ι, x i * y i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Inner product with `basisVec i` on the left extracts the `i`-th coordinate. -/
@[simp, grind =] lemma inner_basisVec_left [Fintype ι] [DecidableEq ι] (i : ι)
    (x : EuclideanSpace ℝ ι) : ⟪basisVec i, x⟫_ℝ = x i := by
  rw [inner_euclid_eq_sum]
  simp

/-- Inner product with `basisVec i` on the right extracts the `i`-th coordinate. -/
@[simp, grind =] lemma inner_basisVec_right [Fintype ι] [DecidableEq ι] (x : EuclideanSpace ℝ ι)
    (i : ι) : ⟪x, basisVec i⟫_ℝ = x i := by
  rw [real_inner_comm, inner_basisVec_left]

/-- Inner product with `onesVec ι` on the left sums all coordinates. -/
@[simp, grind =] lemma inner_onesVec_left [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ⟪onesVec ι, x⟫_ℝ = ∑ i : ι, x i := by
  simp [inner_euclid_eq_sum]

/-- Inner product with `onesVec ι` on the right sums all coordinates. -/
@[simp, grind =] lemma inner_onesVec_right [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ⟪x, onesVec ι⟫_ℝ = ∑ i : ι, x i := by
  simp [inner_euclid_eq_sum]

/-- Nonnegative orthant $\mathbb{R}_+^\iota \subseteq \mathbb{R}^\iota$. -/
def nonnegOrthant (ι : Type*) : Set (EuclideanSpace ℝ ι) := {x | ∀ i, 0 ≤ x i}

/-- Definitional unfolding of `nonnegOrthant`. -/
lemma nonnegOrthant_def : nonnegOrthant ι = {x : EuclideanSpace ℝ ι | ∀ i, 0 ≤ x i} := rfl

/-- Membership characterization of `nonnegOrthant`. -/
@[simp, grind =] lemma mem_nonnegOrthant_iff (x : EuclideanSpace ℝ ι) :
    x ∈ nonnegOrthant ι ↔ ∀ i, 0 ≤ x i := Iff.rfl

/-- Convexity of `nonnegOrthant`. -/
lemma convex_nonnegOrthant : Convex ℝ (nonnegOrthant ι) := fun _ hx _ hy _ _ ha hb _ i ↦
  add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- Closedness of `nonnegOrthant` in finite dimensions. -/
lemma isClosed_nonnegOrthant [Finite ι] : IsClosed (nonnegOrthant ι) := by
  cases nonempty_fintype ι
  have heq : nonnegOrthant ι = ⋂ i : ι, {x : EuclideanSpace ℝ ι | 0 ≤ x i} := by
    ext x; simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)

/-- Interior of `nonnegOrthant` in finite dimensions consists of strictly positive vectors. -/
lemma mem_interior_nonnegOrthant_iff [Finite ι] (x : EuclideanSpace ℝ ι) :
    x ∈ interior (nonnegOrthant ι) ↔ ∀ i, 0 < x i := by
  classical
  cases nonempty_fintype ι
  have heq : nonnegOrthant ι = ⋂ i : ι, {y : EuclideanSpace ℝ ι | 0 ≤ y i} := by
    ext y; simp
  rw [heq, interior_iInter_of_finite]
  simp only [mem_iInter]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 (h i))
    have hnorm : ‖(r / 2) • basisVec i‖ = r / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_basisVec, mul_one]
    have hpt : x - (r / 2) • basisVec i ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hnorm]
      linarith
    have hle : 0 ≤ (x - (r / 2) • basisVec i) i := hball hpt
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, basisVec_apply, ↓reduceIte,
      mul_one] at hle
    linarith
  · refine mem_interior.2 ⟨{y : EuclideanSpace ℝ ι | 0 < y i}, fun y (hy : 0 < y i) ↦ hy.le,
      isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i), h i⟩

/-- Probability simplex $\Delta_\iota = \{x \in \mathbb{R}_+^\iota : \sum_i x_i = 1\}$. -/
def probSimplex (ι : Type*) [Fintype ι] : Set (EuclideanSpace ℝ ι) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- Definitional unfolding of `probSimplex`. -/
lemma probSimplex_def [Fintype ι] :
    probSimplex ι = {x : EuclideanSpace ℝ ι | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} := rfl

/-- Membership characterization of `probSimplex`. -/
@[simp, grind =] lemma mem_probSimplex_iff [Fintype ι] (x : EuclideanSpace ℝ ι) :
    x ∈ probSimplex ι ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := Iff.rfl

/-- Every element of `probSimplex` lies in `nonnegOrthant`. -/
lemma probSimplex_subset_nonnegOrthant [Fintype ι] : probSimplex ι ⊆ nonnegOrthant ι :=
  fun _ hx ↦ hx.1

/-- Convexity of `probSimplex`. -/
lemma convex_probSimplex [Fintype ι] : Convex ℝ (probSimplex ι) := by
  refine fun x hx y hy a b ha hb hab ↦ ⟨fun i ↦ ?_, ?_⟩
  · exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2, hy.2, mul_one]
    exact hab

/-- Closedness of `probSimplex`. -/
lemma isClosed_probSimplex [Fintype ι] : IsClosed (probSimplex ι) := by
  have heq : probSimplex ι =
      nonnegOrthant ι ∩ {x : EuclideanSpace ℝ ι | ∑ i : ι, x i = 1} := by
    ext x; simp
  rw [heq]
  exact isClosed_nonnegOrthant.inter (isClosed_eq (by fun_prop) continuous_const)

/-- Compactness of `probSimplex`. -/
lemma isCompact_probSimplex [Fintype ι] : IsCompact (probSimplex ι) := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_probSimplex ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨1, fun x hx ↦ ?_⟩
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_one.2 ?_
  calc
    ∑ i : ι, ‖x i‖ ^ 2 = ∑ i : ι, x i * x i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_of_nonneg (hx.1 i), sq]
    _ ≤ ∑ i : ι, 1 * x i := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (hx.1 i)
      calc
        x i ≤ ∑ j : ι, x j := Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)
        _ = 1 := hx.2
    _ = 1 := by simp [hx.2]

/-- Marginal state occupancy $\nu(s) = \sum_{a \in \mathcal{A}} \mu(s, a)$. -/
def stateSum [Fintype A] (μ : EuclideanSpace ℝ (S × A)) (s : S) : ℝ := ∑ a : A, μ (s, a)

/-- Definitional unfolding of `stateSum`. -/
lemma stateSum_def [Fintype A] (μ : EuclideanSpace ℝ (S × A)) (s : S) :
    stateSum μ s = ∑ a : A, μ (s, a) := rfl

/-- Evaluation formula for `stateSum`. -/
@[simp, grind =] lemma stateSum_apply [Fintype A] (μ : EuclideanSpace ℝ (S × A)) (s : S) :
    stateSum μ s = ∑ a : A, μ (s, a) := rfl

/-- State slice $\boldsymbol{\mu}_s \in \mathbb{R}^{\mathcal{A}}$ at state `s`. -/
def stateSlice (μ : EuclideanSpace ℝ (S × A)) (s : S) : EuclideanSpace ℝ A :=
  toEuclid (fun a ↦ μ (s, a))

/-- Definitional unfolding of `stateSlice`. -/
lemma stateSlice_def (μ : EuclideanSpace ℝ (S × A)) (s : S) :
    stateSlice μ s = toEuclid (fun a ↦ μ (s, a)) := rfl

/-- Coordinate evaluation of `stateSlice`. -/
@[simp, grind =] lemma stateSlice_apply (μ : EuclideanSpace ℝ (S × A)) (s : S) (a : A) :
    stateSlice μ s a = μ (s, a) := rfl

/-- Conditional action distribution $\boldsymbol{\mu}_s / \nu(s) \in \mathbb{R}^{\mathcal{A}}$ at
state `s`. -/
def condActionDist [Fintype A] (μ : EuclideanSpace ℝ (S × A)) (s : S) : EuclideanSpace ℝ A :=
  (stateSum μ s)⁻¹ • stateSlice μ s

/-- Definitional unfolding of `condActionDist`. -/
lemma condActionDist_def [Fintype A] (μ : EuclideanSpace ℝ (S × A)) (s : S) :
    condActionDist μ s = (stateSum μ s)⁻¹ • stateSlice μ s := rfl

/-- Coordinate evaluation of `condActionDist`. -/
@[simp, grind =] lemma condActionDist_apply [Fintype A] (μ : EuclideanSpace ℝ (S × A)) (s : S)
    (a : A) : condActionDist μ s a = μ (s, a) / stateSum μ s := by
  simp [condActionDist, div_eq_inv_mul]

/-- At any visited state (`0 < stateSum μ s`) of a nonnegative vector, `condActionDist μ s` lies
in `probSimplex A`. -/
lemma condActionDist_mem_probSimplex [Fintype A] {μ : EuclideanSpace ℝ (S × A)}
    (hμ : ∀ sa, 0 ≤ μ sa) {s : S} (hs : 0 < stateSum μ s) :
    condActionDist μ s ∈ probSimplex A := by
  refine ⟨fun a ↦ ?_, ?_⟩
  · rw [condActionDist_apply]
    exact div_nonneg (hμ (s, a)) hs.le
  · simp_rw [condActionDist_apply, ← Finset.sum_div, ← stateSum_apply]
    exact div_self hs.ne'

/-- Reconstructs `stateSlice μ s` from `stateSum μ s` and `condActionDist μ s`. -/
lemma stateSum_smul_condActionDist [Fintype A] {μ : EuclideanSpace ℝ (S × A)} {s : S}
    (hs : 0 < stateSum μ s) : stateSum μ s • condActionDist μ s = stateSlice μ s := by
  ext a
  simp only [PiLp.smul_apply, smul_eq_mul, condActionDist_apply, stateSlice_apply]
  exact mul_div_cancel₀ _ hs.ne'

/-- Linearity of `stateSum` under convex combinations. -/
lemma stateSum_comb [Fintype A] (μ ν : EuclideanSpace ℝ (S × A)) (α β : ℝ) (s : S) :
    stateSum (α • μ + β • ν) s = α * stateSum μ s + β * stateSum ν s := by
  simp [stateSum, Finset.sum_add_distrib, Finset.mul_sum]

/-- Convex combination of `stateSlice` vectors in terms of `condActionDist`. -/
lemma stateSlice_comb_eq [Fintype A] {μ ν : EuclideanSpace ℝ (S × A)} {s : S}
    (hμ : 0 < stateSum μ s) (hν : 0 < stateSum ν s) (α β : ℝ) :
    stateSlice (α • μ + β • ν) s =
      (α * stateSum μ s) • condActionDist μ s + (β * stateSum ν s) • condActionDist ν s := by
  ext a
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, stateSlice_apply, condActionDist_apply]
  rw [mul_assoc, mul_div_cancel₀ _ hμ.ne', mul_assoc, mul_div_cancel₀ _ hν.ne']

end EuclideanHelpers

/-! ### Constrained Markov Decision Processes, Occupancy Polytopes, and RL Maps -/

section CMDPDefs

variable {S A K : Type*}

private lemma piLp_sum_apply {ι κ : Type*} [Fintype ι] (f : ι → EuclideanSpace ℝ κ) (x : κ) :
    (∑ i : ι, f i) x = ∑ i : ι, f i x := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, PiLp.add_apply, ih]

/-- Classical Kronecker delta $\delta_{x, y} \in \{0, 1\}$. -/
def kronDelta {α : Type*} (x y : α) : ℝ :=
  @ite ℝ (x = y) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `kronDelta`. -/
lemma kronDelta_def {α : Type*} (x y : α) :
    kronDelta x y = @ite ℝ (x = y) (Classical.propDecidable _) 1 0 := rfl

/-- Diagonal evaluation of `kronDelta`. -/
@[simp, grind =] lemma kronDelta_self {α : Type*} (x : α) : kronDelta x x = 1 := by
  rw [kronDelta_def, ite_eq_left rfl]

/-- Off-diagonal evaluation of `kronDelta`. -/
@[simp, grind =] lemma kronDelta_of_ne {α : Type*} {x y : α} (h : x ≠ y) : kronDelta x y = 0 := by
  rw [kronDelta_def, ite_eq_right h]

/-- Evaluates `kronDelta x y` using a `[DecidableEq α]` instance. -/
lemma kronDelta_eq {α : Type*} [DecidableEq α] (x y : α) :
    kronDelta x y = if x = y then 1 else 0 := by
  rw [kronDelta_def]
  split_ifs <;> rfl

/-- Column $(\mathbf{E} - \gamma \mathbf{P})_{\cdot, s'} \in \mathbb{R}^{\mathcal{S} \times
\mathcal{A}}$ for target state `s'`. -/
def flowCol (P : S → A → PMF S) (γ : ℝ) (s' : S) : EuclideanSpace ℝ (S × A) :=
  toEuclid (fun sa : S × A ↦ kronDelta sa.1 s' - γ * (P sa.1 sa.2 s').toReal)

/-- Definitional unfolding of `flowCol`. -/
lemma flowCol_def (P : S → A → PMF S) (γ : ℝ) (s' : S) :
    flowCol P γ s' =
      toEuclid (fun sa : S × A ↦ kronDelta sa.1 s' - γ * (P sa.1 sa.2 s').toReal) :=
  rfl

/-- Coordinate evaluation of `flowCol`. -/
@[simp, grind =] lemma flowCol_apply [DecidableEq S] (P : S → A → PMF S) (γ : ℝ) (s' : S)
    (sa : S × A) :
    flowCol P γ s' sa = (if sa.1 = s' then 1 else 0) - γ * (P sa.1 sa.2 s').toReal := by
  simp only [flowCol, toEuclid_apply, kronDelta_eq]

/-- Inner product of `flowCol P γ s'` with `μ` gives the Bellman flow balance at state `s'`. -/
lemma inner_flowCol_eq [Fintype S] [Fintype A] (P : S → A → PMF S) (γ : ℝ)
    (s' : S) (μ : EuclideanSpace ℝ (S × A)) :
    ⟪flowCol P γ s', μ⟫_ℝ =
      ∑ a : A, μ (s', a) - γ * ∑ s : S, ∑ a : A, μ (s, a) * (P s a s').toReal := by
  classical
  rw [inner_euclid_eq_sum, Fintype.sum_prod_type]
  have hsplit : ∀ s : S, ∑ a : A,
      ((if s = s' then (1 : ℝ) else 0) - γ * (P s a s').toReal) * μ (s, a) =
      (if s = s' then ∑ a : A, μ (s, a) else 0) -
        γ * ∑ a : A, μ (s, a) * (P s a s').toReal := fun s ↦ by
    by_cases hs : s = s'
    · subst hs
      simp only [↓reduceIte, sub_mul, one_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring
    · simp only [hs, ↓reduceIte, zero_sub, neg_mul, Finset.sum_neg_distrib, zero_sub,
        Finset.mul_sum, neg_inj]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring
  simp_rw [flowCol_apply, hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, ← Finset.mul_sum]

/-- Summing `flowCol P γ s'` over all `s' : S` yields `(1 - γ) • onesVec (S × A)`. -/
lemma sum_flowCol_eq [Fintype S] (P : S → A → PMF S) (γ : ℝ) :
    ∑ s' : S, flowCol P γ s' = (1 - γ) • onesVec (S × A) := by
  classical
  ext ⟨s, a⟩
  rw [piLp_sum_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply]
  simp only [flowCol_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]

/-- Linear subspace $\mathcal{U}^{\mathbf{P}} = \mathrm{span}(\mathbf{E} - \gamma \mathbf{P})
\subseteq \mathbb{R}^{\mathcal{S} \times \mathcal{A}}$ of potential-shaping reward
transformations. -/
def potentialShapingSubspace (P : S → A → PMF S) (γ : ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (S × A)) :=
  Submodule.span ℝ (Set.range (flowCol P γ))

/-- Definitional unfolding of `potentialShapingSubspace`. -/
lemma potentialShapingSubspace_def (P : S → A → PMF S) (γ : ℝ) :
    potentialShapingSubspace P γ = Submodule.span ℝ (Set.range (flowCol P γ)) := rfl

/-- Explicit potential-shaping characterization: $u \in \mathcal{U}^{\mathbf{P}}$ iff
$u = (\mathbf{E} - \gamma \mathbf{P})\boldsymbol{\eta}$ for some $\boldsymbol{\eta} :
\mathcal{S} \to \mathbb{R}$. -/
lemma mem_potentialShapingSubspace_iff [Fintype S] (P : S → A → PMF S) (γ : ℝ)
    (u : EuclideanSpace ℝ (S × A)) :
    u ∈ potentialShapingSubspace P γ ↔ ∃ η : S → ℝ, ∑ s' : S, η s' • flowCol P γ s' = u := by
  rw [potentialShapingSubspace, Submodule.mem_span_range_iff_exists_fun]

/-- Constant reward shifts lie in the potential-shaping subspace $\mathcal{U}^{\mathbf{P}}$
whenever $\gamma \neq 1$. -/
lemma onesVec_mem_potentialShapingSubspace [Finite S] (P : S → A → PMF S) {γ : ℝ} (hγ : γ ≠ 1) :
    onesVec (S × A) ∈ potentialShapingSubspace P γ := by
  cases nonempty_fintype S
  rw [mem_potentialShapingSubspace_iff]
  refine ⟨fun _ ↦ (1 - γ)⁻¹, ?_⟩
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.2 hγ.symm
  rw [← Finset.smul_sum, sum_flowCol_eq, smul_smul, inv_mul_cancel₀ h1γ, one_smul]

/-- Every constant multiple $c \cdot \mathbf{1}_{\mathcal{S} \times \mathcal{A}}$ lies in
$\mathcal{U}^{\mathbf{P}}$ for $\gamma \neq 1$. -/
lemma smul_onesVec_mem_potentialShapingSubspace [Finite S] (P : S → A → PMF S) {γ : ℝ}
    (hγ : γ ≠ 1) (c : ℝ) :
    c • onesVec (S × A) ∈ potentialShapingSubspace P γ :=
  Submodule.smul_mem _ c (onesVec_mem_potentialShapingSubspace P hγ)

/-- Bellman occupancy polytope $\mathcal{M} = \{\boldsymbol{\mu} \in \mathbb{R}_+^{nm} :
(\mathbf{E} - \gamma \mathbf{P})^\top \boldsymbol{\mu} = (1 - \gamma)\boldsymbol{\nu}_0\}$. -/
def bellmanFlowSet [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S)
    (γ : ℝ) : Set (EuclideanSpace ℝ (S × A)) :=
  {μ | (∀ sa, 0 ≤ μ sa) ∧ ∀ s', ⟪flowCol P γ s', μ⟫_ℝ = (1 - γ) * (ν₀ s').toReal}

/-- Definitional unfolding of `bellmanFlowSet`. -/
lemma bellmanFlowSet_def [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S)
    (γ : ℝ) :
    bellmanFlowSet P ν₀ γ =
      {μ : EuclideanSpace ℝ (S × A) |
        (∀ sa, 0 ≤ μ sa) ∧ ∀ s', ⟪flowCol P γ s', μ⟫_ℝ = (1 - γ) * (ν₀ s').toReal} :=
  rfl

/-- Membership characterization of `bellmanFlowSet`. -/
@[simp, grind =] lemma mem_bellmanFlowSet_iff [Fintype S] [Fintype A]
    (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ) (μ : EuclideanSpace ℝ (S × A)) :
    μ ∈ bellmanFlowSet P ν₀ γ ↔
      (∀ sa, 0 ≤ μ sa) ∧ ∀ s', ⟪flowCol P γ s', μ⟫_ℝ = (1 - γ) * (ν₀ s').toReal :=
  Iff.rfl

/-- Equivalence between `bellmanFlowSet` and `ProbabilityTheory.IsBellmanOccupancyFlow`. -/
lemma mem_bellmanFlowSet_iff_isBellmanOccupancyFlow [Fintype S] [Fintype A] (P : S → A → PMF S)
    (ν₀ : PMF S) (γ : ℝ) (μ : EuclideanSpace ℝ (S × A)) :
    μ ∈ bellmanFlowSet P ν₀ γ ↔
      IsBellmanOccupancyFlow P γ (fun s' ↦ (1 - γ) * (ν₀ s').toReal) (fun sa ↦ μ sa) := by
  simp [mem_bellmanFlowSet_iff, isBellmanOccupancyFlow_iff, inner_flowCol_eq]

/-- Every vector in `bellmanFlowSet` lies in `probSimplex (S × A)` when $\gamma < 1$. -/
lemma bellmanFlowSet_subset_probSimplex [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S)
    {γ : ℝ} (hγ₁ : γ < 1) :
    bellmanFlowSet P ν₀ γ ⊆ probSimplex (S × A) := by
  intro μ hμ
  refine ⟨hμ.1, ?_⟩
  have h1γ : 0 < 1 - γ := sub_pos.2 hγ₁
  have hsum : ∑ s' : S, ⟪flowCol P γ s', μ⟫_ℝ = ∑ s' : S, (1 - γ) * (ν₀ s').toReal :=
    Finset.sum_congr rfl fun s' _ ↦ hμ.2 s'
  rw [← sum_inner, sum_flowCol_eq, real_inner_smul_left, inner_onesVec_left,
    ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one] at hsum
  exact mul_left_cancel₀ h1γ.ne' (hsum.trans (mul_one _).symm)

/-- Convexity of `bellmanFlowSet`. -/
lemma convex_bellmanFlowSet [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ) :
    Convex ℝ (bellmanFlowSet P ν₀ γ) := by
  refine fun x hx y hy a b ha hb hab ↦ ⟨fun sa ↦ ?_, fun s' ↦ ?_⟩
  · exact add_nonneg (mul_nonneg ha (hx.1 sa)) (mul_nonneg hb (hy.1 sa))
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx.2 s', hy.2 s']
    calc
      a * ((1 - γ) * (ν₀ s').toReal) + b * ((1 - γ) * (ν₀ s').toReal)
        = (a + b) * ((1 - γ) * (ν₀ s').toReal) := by ring
      _ = (1 - γ) * (ν₀ s').toReal := by rw [hab, one_mul]

/-- Closedness of `bellmanFlowSet`. -/
lemma isClosed_bellmanFlowSet [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ) :
    IsClosed (bellmanFlowSet P ν₀ γ) := by
  have heq : bellmanFlowSet P ν₀ γ =
      nonnegOrthant (S × A) ∩
        ⋂ s' : S,
          {μ : EuclideanSpace ℝ (S × A) | ⟪flowCol P γ s', μ⟫_ℝ = (1 - γ) * (ν₀ s').toReal} := by
    ext μ; simp
  rw [heq]
  refine isClosed_nonnegOrthant.inter (isClosed_iInter fun s' ↦ ?_)
  exact isClosed_eq (continuous_const.inner continuous_id) continuous_const

/-- Compactness of `bellmanFlowSet` for $\gamma < 1$. -/
lemma isCompact_bellmanFlowSet [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S)
    {γ : ℝ} (hγ₁ : γ < 1) :
    IsCompact (bellmanFlowSet P ν₀ γ) :=
  isCompact_probSimplex.of_isClosed_subset (isClosed_bellmanFlowSet P ν₀ γ)
    (bellmanFlowSet_subset_probSimplex P ν₀ hγ₁)

/-- Orthogonality of any difference $\boldsymbol{\mu}_1 - \boldsymbol{\mu}_2$ in $\mathcal{M}$
to $\mathcal{U}^{\mathbf{P}}$. -/
lemma inner_sub_eq_zero_of_mem_potentialShapingSubspace [Fintype S] [Fintype A] (P : S → A → PMF S)
    (ν₀ : PMF S) (γ : ℝ) {μ₁ μ₂ : EuclideanSpace ℝ (S × A)} (h₁ : μ₁ ∈ bellmanFlowSet P ν₀ γ)
    (h₂ : μ₂ ∈ bellmanFlowSet P ν₀ γ) {u : EuclideanSpace ℝ (S × A)}
    (hu : u ∈ potentialShapingSubspace P γ) : ⟪u, μ₁ - μ₂⟫_ℝ = 0 := by
  obtain ⟨η, rfl⟩ := (mem_potentialShapingSubspace_iff P γ u).1 hu
  simp only [sum_inner, real_inner_smul_left, inner_sub_right, h₁.2, h₂.2, sub_self]

/-- Constrained occupancy polytope
$\mathcal{F} = \{\boldsymbol{\mu} \in \mathcal{M} : \mathbf{\Psi}^\top \boldsymbol{\mu} \le
\mathbf{b}\}$. -/
def feasibleSet [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) : Set (EuclideanSpace ℝ (S × A)) :=
  {μ ∈ bellmanFlowSet P ν₀ γ | ∀ k, ⟪Ψ k, μ⟫_ℝ ≤ b k}

/-- Definitional unfolding of `feasibleSet`. -/
lemma feasibleSet_def [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) :
    feasibleSet P ν₀ γ Ψ b = {μ ∈ bellmanFlowSet P ν₀ γ | ∀ k, ⟪Ψ k, μ⟫_ℝ ≤ b k} :=
  rfl

/-- Membership characterization of `feasibleSet`. -/
@[simp, grind =] lemma mem_feasibleSet_iff [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S)
    (γ : ℝ) (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) (μ : EuclideanSpace ℝ (S × A)) :
    μ ∈ feasibleSet P ν₀ γ Ψ b ↔ μ ∈ bellmanFlowSet P ν₀ γ ∧ ∀ k, ⟪Ψ k, μ⟫_ℝ ≤ b k :=
  Iff.rfl

/-- Inclusion $\mathcal{F} \subseteq \mathcal{M}$. -/
lemma feasibleSet_subset_bellmanFlowSet [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S)
    (γ : ℝ) (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) :
    feasibleSet P ν₀ γ Ψ b ⊆ bellmanFlowSet P ν₀ γ :=
  fun _ hμ ↦ hμ.1

/-- Inclusion $\mathcal{F} \subseteq \Delta_{\mathcal{S} \times \mathcal{A}}$ for $\gamma < 1$. -/
lemma feasibleSet_subset_probSimplex [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S)
    {γ : ℝ} (hγ₁ : γ < 1) (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) :
    feasibleSet P ν₀ γ Ψ b ⊆ probSimplex (S × A) :=
  (feasibleSet_subset_bellmanFlowSet P ν₀ γ Ψ b).trans
    (bellmanFlowSet_subset_probSimplex P ν₀ hγ₁)

/-- Unconstrained specialization $K = \mathrm{Empty}$ reduces `feasibleSet` to `bellmanFlowSet`. -/
@[simp] lemma feasibleSet_empty_eq_bellmanFlowSet [Fintype S] [Fintype A] (P : S → A → PMF S)
    (ν₀ : PMF S) (γ : ℝ) :
    feasibleSet P ν₀ γ (Empty.elim : Empty → EuclideanSpace ℝ (S × A)) Empty.elim =
      bellmanFlowSet P ν₀ γ := by
  ext μ
  simp

/-- Convexity of `feasibleSet`. -/
lemma convex_feasibleSet [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) :
    Convex ℝ (feasibleSet P ν₀ γ Ψ b) := by
  refine fun x hx y hy a b' ha hb hab ↦
    ⟨convex_bellmanFlowSet P ν₀ γ hx.1 hy.1 ha hb hab, fun k ↦ ?_⟩
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc
    a * ⟪Ψ k, x⟫_ℝ + b' * ⟪Ψ k, y⟫_ℝ
      ≤ a * b k + b' * b k :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.2 k) ha) (mul_le_mul_of_nonneg_left (hy.2 k) hb)
    _ = (a + b') * b k := by ring
    _ = b k := by rw [hab, one_mul]

/-- Closedness of `feasibleSet`. -/
lemma isClosed_feasibleSet [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) :
    IsClosed (feasibleSet P ν₀ γ Ψ b) := by
  have heq : feasibleSet P ν₀ γ Ψ b =
      bellmanFlowSet P ν₀ γ ∩ ⋂ k : K, {μ : EuclideanSpace ℝ (S × A) | ⟪Ψ k, μ⟫_ℝ ≤ b k} := by
    ext μ; simp
  rw [heq]
  exact (isClosed_bellmanFlowSet P ν₀ γ).inter
    (isClosed_iInter fun k ↦ isClosed_le (continuous_const.inner continuous_id) continuous_const)

/-- Compactness of `feasibleSet` for $\gamma < 1$. -/
lemma isCompact_feasibleSet [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ}
    (hγ₁ : γ < 1) (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) :
    IsCompact (feasibleSet P ν₀ γ Ψ b) :=
  isCompact_probSimplex.of_isClosed_subset (isClosed_feasibleSet P ν₀ γ Ψ b)
    (feasibleSet_subset_probSimplex P ν₀ hγ₁ Ψ b)

/-- Constrained RL objective $J(\boldsymbol{\mu}, \mathbf{r}) = \langle \mathbf{r},
\boldsymbol{\mu} \rangle - f(\boldsymbol{\mu})$. -/
def cmdpObj [Fintype S] [Fintype A] (f : EuclideanSpace ℝ (S × A) → ℝ)
    (μ r : EuclideanSpace ℝ (S × A)) : ℝ :=
  ⟪r, μ⟫_ℝ - f μ

/-- Definitional unfolding of `cmdpObj`. -/
lemma cmdpObj_def [Fintype S] [Fintype A] (f : EuclideanSpace ℝ (S × A) → ℝ)
    (μ r : EuclideanSpace ℝ (S × A)) : cmdpObj f μ r = ⟪r, μ⟫_ℝ - f μ := rfl

/-- Evaluation of `cmdpObj` as `⟪r, μ⟫_ℝ - f μ`. -/
@[simp, grind =] lemma cmdpObj_apply [Fintype S] [Fintype A] (f : EuclideanSpace ℝ (S × A) → ℝ)
    (μ r : EuclideanSpace ℝ (S × A)) : cmdpObj f μ r = ⟪r, μ⟫_ℝ - f μ := rfl

/-- Constrained RL solution map
$\mathsf{RL}_{\mathcal{F}}(\mathbf{r}) = \arg\max_{\boldsymbol{\mu} \in \mathcal{F}}
(\langle \mathbf{r}, \boldsymbol{\mu} \rangle - f(\boldsymbol{\mu}))$. -/
def rlSet [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) (f : EuclideanSpace ℝ (S × A) → ℝ)
    (r : EuclideanSpace ℝ (S × A)) : Set (EuclideanSpace ℝ (S × A)) :=
  {μ ∈ feasibleSet P ν₀ γ Ψ b | IsMaxOn (fun ν ↦ cmdpObj f ν r) (feasibleSet P ν₀ γ Ψ b) μ}

/-- Definitional unfolding of `rlSet`. -/
lemma rlSet_def [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) (f : EuclideanSpace ℝ (S × A) → ℝ)
    (r : EuclideanSpace ℝ (S × A)) :
    rlSet P ν₀ γ Ψ b f r =
      {μ ∈ feasibleSet P ν₀ γ Ψ b | IsMaxOn (fun ν ↦ cmdpObj f ν r) (feasibleSet P ν₀ γ Ψ b) μ} :=
  rfl

/-- Membership characterization of `rlSet`. -/
@[simp, grind =] lemma mem_rlSet_iff [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S)
    (γ : ℝ) (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) (f : EuclideanSpace ℝ (S × A) → ℝ)
    (r μ : EuclideanSpace ℝ (S × A)) :
    μ ∈ rlSet P ν₀ γ Ψ b f r ↔
      μ ∈ feasibleSet P ν₀ γ Ψ b ∧ ∀ ν ∈ feasibleSet P ν₀ γ Ψ b, cmdpObj f ν r ≤ cmdpObj f μ r :=
  Iff.rfl

/-- Unconstrained RL solution map
$\mathsf{RL}_{\mathcal{M}}(\mathbf{r}) = \arg\max_{\boldsymbol{\mu} \in \mathcal{M}}
(\langle \mathbf{r}, \boldsymbol{\mu} \rangle - f(\boldsymbol{\mu}))$. -/
def unconstrainedRLSet [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ)
    (f : EuclideanSpace ℝ (S × A) → ℝ) (r : EuclideanSpace ℝ (S × A)) :
    Set (EuclideanSpace ℝ (S × A)) :=
  rlSet P ν₀ γ (Empty.elim : Empty → EuclideanSpace ℝ (S × A)) Empty.elim f r

/-- Definitional unfolding of `unconstrainedRLSet`. -/
lemma unconstrainedRLSet_def [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ)
    (f : EuclideanSpace ℝ (S × A) → ℝ) (r : EuclideanSpace ℝ (S × A)) :
    unconstrainedRLSet P ν₀ γ f r =
      rlSet P ν₀ γ (Empty.elim : Empty → EuclideanSpace ℝ (S × A)) Empty.elim f r :=
  rfl

/-- Membership characterization of `unconstrainedRLSet`. -/
@[simp, grind =] lemma mem_unconstrainedRLSet_iff [Fintype S] [Fintype A] (P : S → A → PMF S)
    (ν₀ : PMF S) (γ : ℝ) (f : EuclideanSpace ℝ (S × A) → ℝ) (r μ : EuclideanSpace ℝ (S × A)) :
    μ ∈ unconstrainedRLSet P ν₀ γ f r ↔
      μ ∈ bellmanFlowSet P ν₀ γ ∧ ∀ ν ∈ bellmanFlowSet P ν₀ γ, cmdpObj f ν r ≤ cmdpObj f μ r := by
  simp [unconstrainedRLSet]

/-- When $f$ is strictly convex on $\mathcal{F}$, $\mathsf{RL}_{\mathcal{F}}(\mathbf{r})$ has at
most one element. -/
theorem subsingleton_rlSet_of_strictConvexOn [Fintype S] [Fintype A] (P : S → A → PMF S)
    (ν₀ : PMF S) (γ : ℝ) (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    {f : EuclideanSpace ℝ (S × A) → ℝ} (hf : StrictConvexOn ℝ (feasibleSet P ν₀ γ Ψ b) f)
    (r : EuclideanSpace ℝ (S × A)) :
    (rlSet P ν₀ γ Ψ b f r).Subsingleton := by
  intro μ₁ hμ₁ μ₂ hμ₂
  by_contra hne
  have hmid_mem : (1 / 2 : ℝ) • μ₁ + (1 / 2 : ℝ) • μ₂ ∈ feasibleSet P ν₀ γ Ψ b :=
    convex_feasibleSet P ν₀ γ Ψ b hμ₁.1 hμ₂.1 (by norm_num) (by norm_num) (by norm_num)
  have hsc : f ((1 / 2 : ℝ) • μ₁ + (1 / 2 : ℝ) • μ₂) <
      (1 / 2 : ℝ) * f μ₁ + (1 / 2 : ℝ) * f μ₂ :=
    hf.2 hμ₁.1 hμ₂.1 hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)
  have hle1 : cmdpObj f ((1 / 2 : ℝ) • μ₁ + (1 / 2 : ℝ) • μ₂) r ≤ cmdpObj f μ₁ r :=
    hμ₁.2 hmid_mem
  have hle2 : cmdpObj f ((1 / 2 : ℝ) • μ₁ + (1 / 2 : ℝ) • μ₂) r ≤ cmdpObj f μ₂ r :=
    hμ₂.2 hmid_mem
  simp only [cmdpObj_apply, inner_add_right, real_inner_smul_right] at hle1 hle2
  linarith

/-- Nonemptiness of $\mathsf{RL}_{\mathcal{F}}(\mathbf{r})$ whenever $\mathcal{F}$ is nonempty and
$f$ is continuous on $\mathcal{F}$ (with $\gamma < 1$). -/
theorem nonempty_rlSet_of_continuousOn [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S)
    {γ : ℝ} (hγ₁ : γ < 1) (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    {f : EuclideanSpace ℝ (S × A) → ℝ} (hf : ContinuousOn f (feasibleSet P ν₀ γ Ψ b))
    (hne : (feasibleSet P ν₀ γ Ψ b).Nonempty) (r : EuclideanSpace ℝ (S × A)) :
    (rlSet P ν₀ γ Ψ b f r).Nonempty := by
  have hcont : ContinuousOn (fun μ ↦ cmdpObj f μ r) (feasibleSet P ν₀ γ Ψ b) := by
    simp_rw [cmdpObj_def]
    exact (continuous_const.inner continuous_id).continuousOn.sub hf
  obtain ⟨μ, hμ, hmax⟩ := (isCompact_feasibleSet P ν₀ hγ₁ Ψ b).exists_isMaxOn hne hcont
  exact ⟨μ, hμ, hmax⟩

end CMDPDefs

end Papers.arxiv_2306_00629
end
