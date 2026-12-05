module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad S. Ramadan, Robert R. Bitmead, Ke
   Huang, "State estimation for control: an approach for output-feedback stochastic MPC",
   arXiv:2303.00873 (v1), https://arxiv.org/abs/2303.00873. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00873.CandidateState
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Finite-Sample Feasibility and Sample Complexity of the State Selection Algorithm

This module formalizes the finite-sample feasible candidate set $\mathbb{X}_0^{\alpha,M}$,
the unified constraint-event representation, Hoeffding's concentration inequality, and the
$\mathcal{O}(\log L)$ sample complexity bound from Section 4 of Ramadan, Bitmead, and Huang
(`arXiv:2303.00873v1`).

## Main declarations

- `Papers.«arxiv-2303.00873».sampleFeasibleCandidates`: empirical feasible candidate set
  $\mathbb{X}_0^{\alpha,M}$.
- `Papers.«arxiv-2303.00873».sampleEventFeasible`,
  `Papers.«arxiv-2303.00873».eventFeasibleCandidates`,
  `Papers.«arxiv-2303.00873».mpcConstraintEvent`: unified finite event-family formulation of
  empirical and probabilistic feasibility.
- `Papers.«arxiv-2303.00873».sampleCandidateState`,
  `Papers.«arxiv-2303.00873».sampleOptimalCandidacyCost`: empirical minimizer $x_0^{\star,M}$
  over $\mathbb{X}_0^{\alpha,M}$.
- `Papers.«arxiv-2303.00873».hoeffding_sum_ge_le`,
  `Papers.«arxiv-2303.00873».hoeffding_indicator_avg_ge_le`: Hoeffding's tail inequality for
  bounded independent random variables and $\{0,1\}$-valued indicator averages.
- `Papers.«arxiv-2303.00873».prob_sampleEventFeasible_not_subset_le`,
  `Papers.«arxiv-2303.00873».prob_sampleFeasibleCandidates_subset_of_log_bound`: finite-sample
  feasibility guarantee $\mathbb{P}(\mathbb{X}_0^{\alpha,M} \subseteq \mathbb{X}_0^\epsilon)
  \ge 1 - \delta$ whenever $M \ge \frac{1}{2(\epsilon-\alpha)^2}\log(L/\delta)$.
- `Papers.«arxiv-2303.00873».sampleCount_135_valid`: verification that $M = 135$ satisfies the
  sample bound for $L = 400$, $\epsilon = 0.3$, $\alpha = 0.1$, $\delta = 0.01$.

## Source correspondence

- `SE4MPC.tex`, `\label{section: ProblemFormulation}`:
  - Step 2f & Step 3 (lines 189–195): `sampleFeasibleCandidates`, `sampleCandidateState`.
- `SE4MPC.tex`, `\label{Section:NonlinearSystemsAlgorithm}`:
  - `\label{Constraints via sampling}` (lines 298–318): `sampleEventRate`,
    `sampleEventFeasible`, `eventFeasibleCandidates`, `mpcConstraintEvent`,
    `mem_sampleFeasibleCandidates_iff_eventFeasible`.
  - `\label{Hoeffdings}` (lines 333–339): `hoeffding_sum_ge_le`, `hoeffding_indicator_avg_ge_le`.
  - `\label{Theorem:NumberOfSamples}`, `\label{Equation:MlowerBound}` (lines 323–361):
    `prob_sampleEventFeasible_not_subset_le`, `prob_sampleFeasibleCandidates_subset_of_log_bound`.
  - Numerical parameter check (lines 221, 364, 597): `sampleCount_135_valid`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_00873

section SampleFeasibleSet

variable {X U W : Type*}

/-- Finite-sample feasible candidate particle set
$\mathbb{X}_0^{\alpha,M} = \{x'_0 \in \Xi \mid \forall k \le N, \hat{\lambda}_k(x'_0) \ge 1 - \alpha
\text{ and } \forall k < N, \hat{\beta}_k(x'_0) \ge 1 - \alpha\}$. -/
noncomputable def sampleFeasibleCandidates (M N : ℕ) (Xset : Set X) (Uset : Set U)
    (α : ℝ) (Ξ : Finset X) (f : X → U → W → X) (κ : X → U)
    (x₀'' : Fin M → X) (w' w'' : Fin M → ℕ → W) : Finset X := by
  classical
  exact Ξ.filter fun x₀' ↦
    (∀ k ∈ Finset.range (N + 1),
      1 - α ≤ sampleStateRate M Xset f κ x₀' x₀'' w' w'' k) ∧
    (∀ k ∈ Finset.range N,
      1 - α ≤ sampleInputRate M Uset f κ x₀' w' k)

/-- Membership characterization for `sampleFeasibleCandidates`. -/
@[simp]
lemma mem_sampleFeasibleCandidates_iff (M N : ℕ) (Xset : Set X) (Uset : Set U)
    (α : ℝ) (Ξ : Finset X) (f : X → U → W → X) (κ : X → U)
    (x₀'' : Fin M → X) (w' w'' : Fin M → ℕ → W) (x₀' : X) :
    x₀' ∈ sampleFeasibleCandidates M N Xset Uset α Ξ f κ x₀'' w' w'' ↔
      x₀' ∈ Ξ ∧
      (∀ k ∈ Finset.range (N + 1),
        1 - α ≤ sampleStateRate M Xset f κ x₀' x₀'' w' w'' k) ∧
      (∀ k ∈ Finset.range N,
        1 - α ≤ sampleInputRate M Uset f κ x₀' w' k) := by
  classical
  simp [sampleFeasibleCandidates]

/-- Empirical satisfaction rate $\frac{1}{M}\sum_{j=1}^M \mathbf{1}(G(x'_0, \Lambda^j))$
of a single event predicate $G$. -/
noncomputable def sampleEventRate {ΛSpace : Type*} (M : ℕ)
    (G : X → ΛSpace → Prop) (x₀' : X) (Λ : Fin M → ΛSpace) : ℝ := by
  classical
  exact ((Finset.univ.filter fun j : Fin M ↦ G x₀' (Λ j)).card : ℝ) / (M : ℝ)

/-- Definitional indicator-sum formula for `sampleEventRate`. -/
theorem sampleEventRate_def {ΛSpace : Type*} (M : ℕ)
    (G : X → ΛSpace → Prop) (x₀' : X) (Λ : Fin M → ΛSpace) :
    sampleEventRate M G x₀' Λ =
      (∑ j : Fin M, ({v | G x₀' v}).indicator (fun _ ↦ (1 : ℝ)) (Λ j)) / (M : ℝ) := by
  classical
  simp [sampleEventRate, Finset.sum_indicator_eq_sum_filter]

/-- Empirical feasible particle set $\bigcap_{i} \{x'_0 \in \Xi \mid
\frac{1}{M}\sum_{j=1}^M \mathbf{1}(G_i(x'_0, \Lambda^j)) \ge 1 - \alpha\}$ for a finite event
family $\{G_i\}_{i \in \iota}$. -/
noncomputable def sampleEventFeasible {ι ΛSpace : Type*} [Fintype ι] (M : ℕ)
    (α : ℝ) (Ξ : Finset X) (G : ι → X → ΛSpace → Prop) (Λ : Fin M → ΛSpace) : Finset X := by
  classical
  exact Ξ.filter fun x₀' ↦ ∀ i : ι, 1 - α ≤ sampleEventRate M (G i) x₀' Λ

/-- Membership characterization for `sampleEventFeasible`. -/
@[simp]
lemma mem_sampleEventFeasible_iff {ι ΛSpace : Type*} [Fintype ι] (M : ℕ)
    (α : ℝ) (Ξ : Finset X) (G : ι → X → ΛSpace → Prop) (Λ : Fin M → ΛSpace) (x₀' : X) :
    x₀' ∈ sampleEventFeasible M α Ξ G Λ ↔
      x₀' ∈ Ξ ∧ ∀ i : ι, 1 - α ≤ sampleEventRate M (G i) x₀' Λ := by
  classical
  simp [sampleEventFeasible]

/-- Probabilistic feasible particle set $\bigcap_{i} \{x'_0 \in \Xi \mid
\mathbb{P}(G_i(x'_0, \Lambda)) \ge 1 - \epsilon\}$ for a finite event family
$\{G_i\}_{i \in \iota}$. -/
noncomputable def eventFeasibleCandidates {Ω ι ΛSpace : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] (μ : Measure Ω) (ε : ℝ) (Ξ : Finset X)
    (G : ι → X → ΛSpace → Prop) (Λ₀ : Ω → ΛSpace) : Finset X := by
  classical
  exact Ξ.filter fun x₀' ↦ ∀ i : ι, 1 - ε ≤ μ.real {ω | G i x₀' (Λ₀ ω)}

/-- Membership characterization for `eventFeasibleCandidates`. -/
@[simp]
lemma mem_eventFeasibleCandidates_iff {Ω ι ΛSpace : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] (μ : Measure Ω) (ε : ℝ) (Ξ : Finset X)
    (G : ι → X → ΛSpace → Prop) (Λ₀ : Ω → ΛSpace) (x₀' : X) :
    x₀' ∈ eventFeasibleCandidates μ ε Ξ G Λ₀ ↔
      x₀' ∈ Ξ ∧ ∀ i : ι, 1 - ε ≤ μ.real {ω | G i x₀' (Λ₀ ω)} := by
  classical
  simp [eventFeasibleCandidates]

/-- Unified constraint event family $G_i(x'_0, \Lambda)$ on $\Lambda = (x''_0, W', W'')$,
combining open-loop-controlled state constraints $x''_k \in \mathbb{X}$ ($0 \le k \le N$) and
closed-loop input constraints $\kappa(x'_k) \in \mathbb{U}$ ($0 \le k < N$). -/
def mpcConstraintEvent (N : ℕ) (Xset : Set X) (Uset : Set U)
    (f : X → U → W → X) (κ : X → U) :
    Fin (N + 1) ⊕ Fin N → X → X × (ℕ → W) × (ℕ → W) → Prop
  | Sum.inl k => fun x₀' Λ ↦
      openLoopState f (fun t ↦ κ (closedLoopState f κ x₀' Λ.2.1 t)) Λ.1 Λ.2.2 k ∈ Xset
  | Sum.inr k => fun x₀' Λ ↦
      κ (closedLoopState f κ x₀' Λ.2.1 k) ∈ Uset

/-- Unconditional identification of `sampleStateRate` with `sampleEventRate` on `Sum.inl k`. -/
theorem sampleStateRate_eq_sampleEventRate (M N : ℕ) (Xset : Set X) (Uset : Set U)
    (f : X → U → W → X) (κ : X → U) (x₀' : X) (x₀'' : Fin M → X) (w' w'' : Fin M → ℕ → W)
    (k : Fin (N + 1)) :
    sampleStateRate M Xset f κ x₀' x₀'' w' w'' k =
      sampleEventRate M (mpcConstraintEvent N Xset Uset f κ (Sum.inl k)) x₀'
        (fun j ↦ (x₀'' j, w' j, w'' j)) := by
  rw [sampleStateRate_def, sampleEventRate_def]
  rfl

/-- Unconditional identification of `sampleInputRate` with `sampleEventRate` on `Sum.inr k`. -/
theorem sampleInputRate_eq_sampleEventRate (M N : ℕ) (Xset : Set X) (Uset : Set U)
    (f : X → U → W → X) (κ : X → U) (x₀' : X) (x₀'' : Fin M → X) (w' w'' : Fin M → ℕ → W)
    (k : Fin N) :
    sampleInputRate M Uset f κ x₀' w' k =
      sampleEventRate M (mpcConstraintEvent N Xset Uset f κ (Sum.inr k)) x₀'
        (fun j ↦ (x₀'' j, w' j, w'' j)) := by
  rw [sampleInputRate_def, sampleEventRate_def]
  rfl

/-- Equivalence between `sampleFeasibleCandidates` and `sampleEventFeasible` for
`mpcConstraintEvent`. -/
theorem mem_sampleFeasibleCandidates_iff_eventFeasible (M N : ℕ)
    (Xset : Set X) (Uset : Set U) (α : ℝ) (Ξ : Finset X)
    (f : X → U → W → X) (κ : X → U)
    (x₀'' : Fin M → X) (w' w'' : Fin M → ℕ → W) (x₀' : X) :
    x₀' ∈ sampleFeasibleCandidates M N Xset Uset α Ξ f κ x₀'' w' w'' ↔
      x₀' ∈ sampleEventFeasible M α Ξ (mpcConstraintEvent N Xset Uset f κ)
        (fun j ↦ (x₀'' j, w' j, w'' j)) := by
  simp only [mem_sampleFeasibleCandidates_iff, mem_sampleEventFeasible_iff, Sum.forall,
    Fin.forall_iff, Finset.mem_range]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · constructor
    · intro h i hi
      simpa only [← sampleStateRate_eq_sampleEventRate M N Xset Uset f κ x₀' x₀'' w' w'' ⟨i, hi⟩]
        using h i hi
    · intro h i hi
      simpa only [sampleStateRate_eq_sampleEventRate M N Xset Uset f κ x₀' x₀'' w' w'' ⟨i, hi⟩]
        using h i hi
  · constructor
    · intro h i hi
      simpa only [← sampleInputRate_eq_sampleEventRate M N Xset Uset f κ x₀' x₀'' w' w'' ⟨i, hi⟩]
        using h i hi
    · intro h i hi
      simpa only [sampleInputRate_eq_sampleEventRate M N Xset Uset f κ x₀' x₀'' w' w'' ⟨i, hi⟩]
        using h i hi

/-- Set equality between `feasibleCandidates` and `eventFeasibleCandidates` for
`mpcConstraintEvent`. -/
theorem feasibleCandidates_eq_eventFeasibleCandidates {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (N : ℕ) (Xset : Set X) (Uset : Set U) (ε : ℝ) (Ξ : Finset X)
    (f : X → U → W → X) (κ : X → U) (x₀'' : Ω → X) (w' w'' : Ω → ℕ → W) :
    feasibleCandidates μ N Xset Uset ε Ξ f κ x₀'' w' w'' =
      eventFeasibleCandidates μ ε Ξ (mpcConstraintEvent N Xset Uset f κ)
        (fun ω ↦ (x₀'' ω, w' ω, w'' ω)) := by
  ext x₀'
  simp only [mem_feasibleCandidates_iff, mem_eventFeasibleCandidates_iff, Sum.forall,
    Fin.forall_iff, Finset.mem_range]
  rfl

/-- Finite-sample candidate state $x_0^{\star,M} \in \arg\min_{x'_0 \in \mathbb{X}_0^{\alpha,M}}
J_c^M(x'_0)$ returned by the State Selection Algorithm when $\mathbb{X}_0^{\alpha,M}$
is nonempty. -/
noncomputable def sampleCandidateState (M N : ℕ) (ℓ : ℕ → X → U → ℝ)
    (Xset : Set X) (Uset : Set U) (α : ℝ) (Ξ : Finset X)
    (f : X → U → W → X) (κ : X → U)
    (x₀'' : Fin M → X) (w' w'' : Fin M → ℕ → W)
    (hne : (sampleFeasibleCandidates M N Xset Uset α Ξ f κ x₀'' w' w'').Nonempty) : X :=
  (Finset.exists_min_image
    (sampleFeasibleCandidates M N Xset Uset α Ξ f κ x₀'' w' w'')
    (fun x₀' ↦ sampleCandidacyCost M N ℓ f κ x₀' x₀'' w' w'') hne).choose

/-- Empirical optimal candidacy cost $J_c^M(x_0^{\star,M})$. -/
noncomputable def sampleOptimalCandidacyCost (M N : ℕ) (ℓ : ℕ → X → U → ℝ)
    (Xset : Set X) (Uset : Set U) (α : ℝ) (Ξ : Finset X)
    (f : X → U → W → X) (κ : X → U)
    (x₀'' : Fin M → X) (w' w'' : Fin M → ℕ → W)
    (hne : (sampleFeasibleCandidates M N Xset Uset α Ξ f κ x₀'' w' w'').Nonempty) : ℝ :=
  sampleCandidacyCost M N ℓ f κ
    (sampleCandidateState M N ℓ Xset Uset α Ξ f κ x₀'' w' w'' hne) x₀'' w' w''

/-- The empirical candidate state $x_0^{\star,M}$ belongs to $\mathbb{X}_0^{\alpha,M}$. -/
theorem sampleCandidateState_mem (M N : ℕ) (ℓ : ℕ → X → U → ℝ)
    (Xset : Set X) (Uset : Set U) (α : ℝ) (Ξ : Finset X)
    (f : X → U → W → X) (κ : X → U)
    (x₀'' : Fin M → X) (w' w'' : Fin M → ℕ → W)
    (hne : (sampleFeasibleCandidates M N Xset Uset α Ξ f κ x₀'' w' w'').Nonempty) :
    sampleCandidateState M N ℓ Xset Uset α Ξ f κ x₀'' w' w'' hne ∈
      sampleFeasibleCandidates M N Xset Uset α Ξ f κ x₀'' w' w'' :=
  (Finset.exists_min_image
    (sampleFeasibleCandidates M N Xset Uset α Ξ f κ x₀'' w' w'')
    (fun x₀' ↦ sampleCandidacyCost M N ℓ f κ x₀' x₀'' w' w'') hne).choose_spec.1

/-- Empirical optimality of $x_0^{\star,M}$: $J_c^M(x_0^{\star,M}) \le J_c^M(x'_0)$ for every
$x'_0 \in \mathbb{X}_0^{\alpha,M}$. -/
theorem sampleCandidacyCost_sampleCandidateState_le (M N : ℕ) (ℓ : ℕ → X → U → ℝ)
    (Xset : Set X) (Uset : Set U) (α : ℝ) (Ξ : Finset X)
    (f : X → U → W → X) (κ : X → U)
    (x₀'' : Fin M → X) (w' w'' : Fin M → ℕ → W)
    (hne : (sampleFeasibleCandidates M N Xset Uset α Ξ f κ x₀'' w' w'').Nonempty)
    {x₀' : X} (hx₀' : x₀' ∈ sampleFeasibleCandidates M N Xset Uset α Ξ f κ x₀'' w' w'') :
    sampleOptimalCandidacyCost M N ℓ Xset Uset α Ξ f κ x₀'' w' w'' hne ≤
      sampleCandidacyCost M N ℓ f κ x₀' x₀'' w' w'' :=
  (Finset.exists_min_image
    (sampleFeasibleCandidates M N Xset Uset α Ξ f κ x₀'' w' w'')
    (fun x₀' ↦ sampleCandidacyCost M N ℓ f κ x₀' x₀'' w' w'') hne).choose_spec.2 x₀' hx₀'

end SampleFeasibleSet

section HoeffdingBounds

/-- **Hoeffding's inequality**: for independent random variables
$\{Z_q\}_{q \in \iota}$ satisfying $Z_q \in [a_q, b_q]$ almost surely with $a_q \le b_q$ and
any $t \ge 0$,
$\mathbb{P}\left(\sum_q (Z_q - \mathbb{E}[Z_q]) \ge t |\iota|\right) \le
\exp\left(-\frac{2 |\iota|^2 t^2}{\sum_q (b_q - a_q)^2}\right)$. -/
theorem hoeffding_sum_ge_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
    {μ : Measure Ω} {Z : ι → Ω → ℝ} {a b : ι → ℝ} {t : ℝ}
    (hZ : ∀ q : ι, AEMeasurable (Z q) μ)
    (hindep : iIndepFun Z μ)
    (hab : ∀ q : ι, a q ≤ b q)
    (hbnd : ∀ q : ι, ∀ᵐ ω ∂μ, Z q ω ∈ Set.Icc (a q) (b q))
    (ht : 0 ≤ t) :
    μ.real {ω | t * (Fintype.card ι : ℝ) ≤ ∑ q : ι, (Z q ω - μ[Z q])} ≤
      Real.exp (-2 * (Fintype.card ι : ℝ) ^ 2 * t ^ 2 / ∑ q : ι, (b q - a q) ^ 2) := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  let c : ι → ℝ≥0 := fun q ↦ (‖b q - a q‖₊ / 2) ^ 2
  have hsubG : ∀ q ∈ (Finset.univ : Finset ι),
      HasSubgaussianMGF (fun ω ↦ Z q ω - μ[Z q]) (c q) μ := fun q _ ↦
    hasSubgaussianMGF_of_mem_Icc (hZ q) (hbnd q)
  have hindep' : iIndepFun (fun q ↦ (fun x ↦ x - μ[Z q]) ∘ Z q) μ :=
    hindep.comp (fun q x ↦ x - μ[Z q]) (fun _ ↦ by fun_prop)
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep' hsubG
    (ε := t * (Fintype.card ι : ℝ)) (by positivity)
  refine htail.trans_eq ?_
  congr 1
  have hsum_c : (2 * ((∑ q : ι, c q : ℝ≥0) : ℝ)) = (∑ q : ι, (b q - a q) ^ 2) / 2 := by
    have hterm : ∀ q : ι, (c q : ℝ) = (b q - a q) ^ 2 / 4 := by
      intro q
      have hnn : 0 ≤ b q - a q := sub_nonneg.mpr (hab q)
      simp only [c, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
        Real.norm_of_nonneg hnn]
      ring
    push_cast
    simp_rw [hterm, ← Finset.sum_div]
    ring
  rw [hsum_c]
  ring

/-- Division-free form of Hoeffding's inequality when $\sum_q (b_q - a_q)^2 > 0$. -/
theorem hoeffding_sum_ge_mul_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
    {μ : Measure Ω} {Z : ι → Ω → ℝ} {a b : ι → ℝ} {t : ℝ}
    (hZ : ∀ q : ι, AEMeasurable (Z q) μ)
    (hindep : iIndepFun Z μ)
    (hab : ∀ q : ι, a q ≤ b q)
    (hbnd : ∀ q : ι, ∀ᵐ ω ∂μ, Z q ω ∈ Set.Icc (a q) (b q))
    (ht : 0 ≤ t)
    (hpos : 0 < ∑ q : ι, (b q - a q) ^ 2) :
    (μ.real {ω | t * (Fintype.card ι : ℝ) ≤ ∑ q : ι, (Z q ω - μ[Z q])}) ^
        (∑ q : ι, (b q - a q) ^ 2) ≤
      Real.exp (-2 * (Fintype.card ι : ℝ) ^ 2 * t ^ 2) := by
  have hbase := hoeffding_sum_ge_le hZ hindep hab hbnd ht
  calc
    (μ.real {ω | t * (Fintype.card ι : ℝ) ≤ ∑ q : ι, (Z q ω - μ[Z q])}) ^
        (∑ q : ι, (b q - a q) ^ 2)
        ≤ (Real.exp (-2 * (Fintype.card ι : ℝ) ^ 2 * t ^ 2 / ∑ q : ι, (b q - a q) ^ 2)) ^
            (∑ q : ι, (b q - a q) ^ 2) :=
          Real.rpow_le_rpow measureReal_nonneg hbase hpos.le
    _ = Real.exp (-2 * (Fintype.card ι : ℝ) ^ 2 * t ^ 2) := by
          rw [← Real.exp_mul, div_mul_cancel₀ _ hpos.ne']

/-- Specialization of Hoeffding's inequality to independent $\{0,1\}$-valued indicator random
variables $Y_j = \mathbf{1}_{E_j}$ ($j = 1, \dots, M$) with $\mathbb{P}(E_j) \le 1 - \epsilon$
and $\alpha < \epsilon$:
$\mathbb{P}\left(\frac{1}{M}\sum_{j=1}^M Y_j \ge 1 - \alpha\right) \le
\exp(-2 M (\epsilon - \alpha)^2)$. -/
theorem hoeffding_indicator_avg_ge_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {M : ℕ} {E : Fin M → Set Ω} {α ε : ℝ}
    (hmeas : ∀ j : Fin M, MeasurableSet (E j))
    (hindep : iIndepFun (fun j : Fin M ↦ (E j).indicator (fun _ ↦ (1 : ℝ))) μ)
    (hM : 0 < M) (hαε : α < ε)
    (hprob : ∀ j : Fin M, μ.real (E j) ≤ 1 - ε) :
    μ.real {ω | 1 - α ≤ (∑ j : Fin M, (E j).indicator (fun _ ↦ (1 : ℝ)) ω) / (M : ℝ)} ≤
      Real.exp (-2 * (M : ℝ) * (ε - α) ^ 2) := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  let Y : Fin M → Ω → ℝ := fun j ↦ (E j).indicator (fun _ ↦ (1 : ℝ))
  have hY_meas : ∀ j : Fin M, AEMeasurable (Y j) μ := fun j ↦
    (measurable_const.indicator (hmeas j)).aemeasurable
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hexp : ∀ j : Fin M, μ[Y j] ≤ 1 - ε := by
    intro j
    have hint_eq : μ[Y j] = μ.real (E j) := integral_indicator_one (hmeas j)
    rw [hint_eq]
    exact hprob j
  have hsum_exp : ∑ j : Fin M, μ[Y j] ≤ (M : ℝ) * (1 - ε) := by
    calc
      ∑ j : Fin M, μ[Y j] ≤ ∑ _ : Fin M, (1 - ε) := Finset.sum_le_sum fun j _ ↦ hexp j
      _ = (M : ℝ) * (1 - ε) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsub :
      {ω | 1 - α ≤ (∑ j : Fin M, Y j ω) / (M : ℝ)} ⊆
        {ω | (ε - α) * (Fintype.card (Fin M) : ℝ) ≤ ∑ j : Fin M, (Y j ω - μ[Y j])} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Fintype.card_fin] at hω ⊢
    have h1 : (1 - α) * (M : ℝ) ≤ ∑ j : Fin M, Y j ω := (le_div_iff₀ hM_pos).mp hω
    rw [Finset.sum_sub_distrib]
    linarith
  have hhoeff := hoeffding_sum_ge_le (Z := Y) (a := fun _ ↦ 0) (b := fun _ ↦ 1) (t := ε - α)
    hY_meas hindep (fun _ ↦ zero_le_one)
    (fun j ↦ Filter.Eventually.of_forall fun ω ↦ by
      by_cases hω : ω ∈ E j <;> simp [Y, hω])
    (sub_nonneg.mpr hαε.le)
  refine (measureReal_mono hsub).trans (hhoeff.trans_eq ?_)
  simp only [Fintype.card_fin, sub_zero, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]
  congr 1
  field_simp [hM_pos.ne']

end HoeffdingBounds

section SampleComplexity

private lemma measurable_closedLoopState_proj {X U W : Type*}
    [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace W]
    {f : X → U → W → X} {κ : X → U}
    (hf : Measurable fun p : X × U × W ↦ f p.1 p.2.1 p.2.2) (hκ : Measurable κ)
    (x₀' : X) (k : ℕ) :
    Measurable fun Λ : X × (ℕ → W) × (ℕ → W) ↦ closedLoopState f κ x₀' Λ.2.1 k := by
  induction k with
  | zero =>
      simp only [closedLoopState_zero]
      exact measurable_const
  | succ k ih =>
      simp only [closedLoopState_succ]
      have hw : Measurable fun Λ : X × (ℕ → W) × (ℕ → W) ↦ Λ.2.1 k :=
        (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
      exact hf.comp (ih.prodMk ((hκ.comp ih).prodMk hw))

private lemma measurable_openLoopState_proj {X U W : Type*}
    [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace W]
    {f : X → U → W → X} {κ : X → U}
    (hf : Measurable fun p : X × U × W ↦ f p.1 p.2.1 p.2.2) (hκ : Measurable κ)
    (x₀' : X) (k : ℕ) :
    Measurable fun Λ : X × (ℕ → W) × (ℕ → W) ↦
      openLoopState f (fun t ↦ κ (closedLoopState f κ x₀' Λ.2.1 t)) Λ.1 Λ.2.2 k := by
  induction k with
  | zero =>
      simp only [openLoopState_zero]
      exact measurable_fst
  | succ k ih =>
      simp only [openLoopState_succ]
      have hu : Measurable fun Λ : X × (ℕ → W) × (ℕ → W) ↦
          κ (closedLoopState f κ x₀' Λ.2.1 k) :=
        hκ.comp (measurable_closedLoopState_proj hf hκ x₀' k)
      have hw : Measurable fun Λ : X × (ℕ → W) × (ℕ → W) ↦ Λ.2.2 k :=
        (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)
      exact hf.comp (ih.prodMk (hu.prodMk hw))

private lemma measurableSet_mpcConstraintEvent {X U W : Type*}
    [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace W]
    (N : ℕ) {Xset : Set X} {Uset : Set U}
    {f : X → U → W → X} {κ : X → U}
    (hf : Measurable fun p : X × U × W ↦ f p.1 p.2.1 p.2.2) (hκ : Measurable κ)
    (hXset : MeasurableSet Xset) (hUset : MeasurableSet Uset)
    (i : Fin (N + 1) ⊕ Fin N) (x₀' : X) :
    MeasurableSet {Λ : X × (ℕ → W) × (ℕ → W) | mpcConstraintEvent N Xset Uset f κ i x₀' Λ} := by
  cases i with
  | inl k => exact hXset.preimage (measurable_openLoopState_proj hf hκ x₀' k)
  | inr k => exact hUset.preimage (hκ.comp (measurable_closedLoopState_proj hf hκ x₀' k))

/-- Union-bound + Hoeffding failure estimate for finite-sample event feasibility:
$\mathbb{P}(\mathbb{X}_0^{\alpha,M} \not\subseteq \mathbb{X}_0^\epsilon) \le
|\Xi| \exp(-2 M (\epsilon - \alpha)^2)$. -/
theorem prob_sampleEventFeasible_not_subset_le
    {Ω ι X ΛSpace : Type*} {mΩ : MeasurableSpace Ω} {mΛ : MeasurableSpace ΛSpace}
    [Fintype ι] {μ : Measure Ω} {M : ℕ} {α ε : ℝ}
    (Ξ : Finset X) (G : ι → X → ΛSpace → Prop)
    (Λ : Fin M → Ω → ΛSpace) (Λ₀ : Ω → ΛSpace)
    (hM : 0 < M) (hαε : α < ε)
    (hΛ : ∀ j : Fin M, Measurable (Λ j)) (hΛ₀ : Measurable Λ₀)
    (hG : ∀ (i : ι) (x : X), MeasurableSet {v | G i x v})
    (hindep : iIndepFun Λ μ)
    (hident : ∀ j : Fin M, Measure.map (Λ j) μ = Measure.map Λ₀ μ) :
    μ.real {ω |
        ¬ (sampleEventFeasible M α Ξ G (fun j ↦ Λ j ω) ⊆
          eventFeasibleCandidates μ ε Ξ G Λ₀)} ≤
      (Ξ.card : ℝ) * Real.exp (-2 * (M : ℝ) * (ε - α) ^ 2) := by
  classical
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  let bad : Finset X := Ξ \ eventFeasibleCandidates μ ε Ξ G Λ₀
  have hcover :
      {ω | ¬ (sampleEventFeasible M α Ξ G (fun j ↦ Λ j ω) ⊆
          eventFeasibleCandidates μ ε Ξ G Λ₀)} ⊆
        ⋃ x ∈ bad, {ω | x ∈ sampleEventFeasible M α Ξ G (fun j ↦ Λ j ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Finset.not_subset] at hω
    obtain ⟨x, hx_samp, hx_not_prob⟩ := hω
    have hx_Ξ : x ∈ Ξ := ((mem_sampleEventFeasible_iff M α Ξ G _ x).mp hx_samp).1
    refine Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨?_, hx_samp⟩⟩
    exact Finset.mem_sdiff.mpr ⟨hx_Ξ, hx_not_prob⟩
  have hpoint : ∀ x ∈ bad,
      μ.real {ω | x ∈ sampleEventFeasible M α Ξ G (fun j ↦ Λ j ω)} ≤
        Real.exp (-2 * (M : ℝ) * (ε - α) ^ 2) := by
    intro x hx
    obtain ⟨hx_Ξ, hx_not⟩ := Finset.mem_sdiff.mp hx
    rw [mem_eventFeasibleCandidates_iff, not_and_or] at hx_not
    have hnot_all : ¬ ∀ i : ι, 1 - ε ≤ μ.real {ω | G i x (Λ₀ ω)} :=
      hx_not.resolve_left (not_not.mpr hx_Ξ)
    push Not at hnot_all
    obtain ⟨l, hl⟩ := hnot_all
    let S_l : Set ΛSpace := {v : ΛSpace | G l x v}
    let E : Fin M → Set Ω := fun j ↦ {ω | G l x (Λ j ω)}
    have hE_meas : ∀ j : Fin M, MeasurableSet (E j) := fun j ↦ (hG l x).preimage (hΛ j)
    have hE_indep :
        iIndepFun (fun j : Fin M ↦ (E j).indicator (fun _ ↦ (1 : ℝ))) μ := by
      let φ : ΛSpace → ℝ := S_l.indicator (fun _ ↦ (1 : ℝ))
      have hφ : Measurable φ := measurable_const.indicator (hG l x)
      have heq : (fun j : Fin M ↦ (E j).indicator (fun _ ↦ (1 : ℝ))) =
          (fun j : Fin M ↦ φ ∘ Λ j) := by
        funext j ω
        simp [E, φ, S_l, Set.indicator_apply]
      rw [heq]
      exact hindep.comp (fun _ ↦ φ) (fun _ ↦ hφ)
    have hE_prob : ∀ j : Fin M, μ.real (E j) ≤ 1 - ε := by
      intro j
      have hmap_j : μ.real (E j) = (Measure.map (Λ j) μ).real S_l := by
        simp only [Measure.real, E, S_l]
        rw [Measure.map_apply (hΛ j) (hG l x)]
        rfl
      have hmap_0 : (Measure.map Λ₀ μ).real S_l = μ.real {ω | G l x (Λ₀ ω)} := by
        simp only [Measure.real, S_l]
        rw [Measure.map_apply hΛ₀ (hG l x)]
        rfl
      rw [hmap_j, hident j, hmap_0]
      exact hl.le
    have hsub_x :
        {ω | x ∈ sampleEventFeasible M α Ξ G (fun j ↦ Λ j ω)} ⊆
          {ω | 1 - α ≤
            (∑ j : Fin M, (E j).indicator (fun _ ↦ (1 : ℝ)) ω) / (M : ℝ)} := by
      intro ω hω
      have hl_rate : 1 - α ≤ sampleEventRate M (G l) x (fun j ↦ Λ j ω) :=
        ((mem_sampleEventFeasible_iff M α Ξ G _ x).mp hω).2 l
      have hsum_eq :
          ∑ j : Fin M, (E j).indicator (fun _ ↦ (1 : ℝ)) ω =
            ((Finset.univ.filter fun j : Fin M ↦ G l x (Λ j ω)).card : ℝ) := by
        simp [E, Finset.sum_indicator_eq_sum_filter]
      simpa only [Set.mem_ofPred_eq, sampleEventRate, hsum_eq] using hl_rate
    exact (measureReal_mono hsub_x).trans
      (hoeffding_indicator_avg_ge_le hE_meas hE_indep hM hαε hE_prob)
  calc
    μ.real {ω | ¬ (sampleEventFeasible M α Ξ G (fun j ↦ Λ j ω) ⊆
          eventFeasibleCandidates μ ε Ξ G Λ₀)}
        ≤ μ.real (⋃ x ∈ bad, {ω | x ∈ sampleEventFeasible M α Ξ G (fun j ↦ Λ j ω)}) :=
          measureReal_mono hcover (measure_ne_top μ _)
    _ ≤ ∑ x ∈ bad, μ.real {ω | x ∈ sampleEventFeasible M α Ξ G (fun j ↦ Λ j ω)} :=
          measureReal_biUnion_finset_le bad _
    _ ≤ ∑ _ ∈ bad, Real.exp (-2 * (M : ℝ) * (ε - α) ^ 2) :=
          Finset.sum_le_sum hpoint
    _ = (bad.card : ℝ) * Real.exp (-2 * (M : ℝ) * (ε - α) ^ 2) := by
          simp
    _ ≤ (Ξ.card : ℝ) * Real.exp (-2 * (M : ℝ) * (ε - α) ^ 2) := by
          gcongr
          exact Finset.sdiff_subset

/-- Logarithmic sample complexity bound for a general finite event family: if
$M \ge \frac{1}{2(\epsilon - \alpha)^2}\log(|\Xi| / \delta)$, then
$\mathbb{P}(\mathbb{X}_0^{\alpha,M} \subseteq \mathbb{X}_0^\epsilon) \ge 1 - \delta$. -/
theorem prob_sampleEventFeasible_subset_of_log_bound
    {Ω ι X ΛSpace : Type*} {mΩ : MeasurableSpace Ω} {mΛ : MeasurableSpace ΛSpace}
    [Fintype ι] {μ : Measure Ω} {M : ℕ} {α ε δ : ℝ}
    (Ξ : Finset X) (G : ι → X → ΛSpace → Prop)
    (Λ : Fin M → Ω → ΛSpace) (Λ₀ : Ω → ΛSpace)
    (hM : 0 < M) (hδ0 : 0 < δ) (hαε : α < ε) (hΞ : 1 ≤ Ξ.card)
    (hbound : 1 / (2 * (ε - α) ^ 2) * Real.log ((Ξ.card : ℝ) / δ) ≤ (M : ℝ))
    (hΛ : ∀ j : Fin M, Measurable (Λ j)) (hΛ₀ : Measurable Λ₀)
    (hG : ∀ (i : ι) (x : X), MeasurableSet {v | G i x v})
    (hindep : iIndepFun Λ μ)
    (hident : ∀ j : Fin M, Measure.map (Λ j) μ = Measure.map Λ₀ μ) :
    1 - δ ≤
      μ.real {ω | sampleEventFeasible M α Ξ G (fun j ↦ Λ j ω) ⊆
        eventFeasibleCandidates μ ε Ξ G Λ₀} := by
  classical
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  let S : Set Ω := {ω | sampleEventFeasible M α Ξ G (fun j ↦ Λ j ω) ⊆
    eventFeasibleCandidates μ ε Ξ G Λ₀}
  have hS_meas : MeasurableSet S := by
    have heq : S =
        ⋂ x ∈ Ξ,
          ({ω | x ∈ sampleEventFeasible M α Ξ G (fun j ↦ Λ j ω)}ᶜ ∪
            {ω | x ∈ eventFeasibleCandidates μ ε Ξ G Λ₀}) := by
      ext ω
      simp only [S, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff,
        Finset.subset_iff, imp_iff_not_or]
      refine ⟨fun h x ↦ Or.inr (@h x), fun h x ↦ ?_⟩
      by_cases hxΞ : x ∈ Ξ
      · exact (h x).resolve_left (not_not.mpr hxΞ)
      · exact Or.inl fun hx ↦ hxΞ ((mem_sampleEventFeasible_iff M α Ξ G _ x).mp hx).1
    rw [heq]
    refine Finset.measurableSet_biInter Ξ fun x _ ↦ MeasurableSet.union ?_ (by simp)
    refine MeasurableSet.compl ?_
    have hxeq :
        {ω | x ∈ sampleEventFeasible M α Ξ G (fun j ↦ Λ j ω)} =
          {ω | x ∈ Ξ} ∩
            ⋂ i : ι, {ω | 1 - α ≤
              (∑ j : Fin M, ({ω' | G i x (Λ j ω')}).indicator (fun _ ↦ (1 : ℝ)) ω) /
                (M : ℝ)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        mem_sampleEventFeasible_iff]
      refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
      have hsum :
          ∑ j : Fin M, ({ω' | G i x (Λ j ω')}).indicator (fun _ ↦ (1 : ℝ)) ω =
            ((Finset.univ.filter fun j : Fin M ↦ G i x (Λ j ω)).card : ℝ) := by
        simp [Finset.sum_indicator_eq_sum_filter]
      simp [sampleEventRate, hsum]
    rw [hxeq]
    refine MeasurableSet.inter (by simp) (MeasurableSet.iInter fun i ↦ ?_)
    refine measurableSet_le measurable_const (Measurable.div_const ?_ _)
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.indicator ((hG i x).preimage (hΛ j))
  have hfail := prob_sampleEventFeasible_not_subset_le Ξ G Λ Λ₀ hM hαε hΛ hΛ₀ hG hindep hident
  have hΞ_pos : (0 : ℝ) < (Ξ.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < 2 * (ε - α) ^ 2 := by
    have : 0 < ε - α := sub_pos.mpr hαε
    positivity
  have hlog : Real.log ((Ξ.card : ℝ) / δ) ≤ 2 * (M : ℝ) * (ε - α) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hbound hden_pos.le
    have h2 : (2 * (ε - α) ^ 2) * (1 / (2 * (ε - α) ^ 2) * Real.log ((Ξ.card : ℝ) / δ)) =
        Real.log ((Ξ.card : ℝ) / δ) := by
      field_simp [hden_pos.ne']
    linarith
  have hexp_le : (Ξ.card : ℝ) * Real.exp (-2 * (M : ℝ) * (ε - α) ^ 2) ≤ δ := by
    have hexp1 : Real.exp (-2 * (M : ℝ) * (ε - α) ^ 2) ≤ Real.exp (-Real.log ((Ξ.card : ℝ) / δ)) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, Real.exp_log (div_pos hΞ_pos hδ0)] at hexp1
    calc
      (Ξ.card : ℝ) * Real.exp (-2 * (M : ℝ) * (ε - α) ^ 2)
          ≤ (Ξ.card : ℝ) * (((Ξ.card : ℝ) / δ)⁻¹) :=
            mul_le_mul_of_nonneg_left hexp1 hΞ_pos.le
      _ = δ := by field_simp [hΞ_pos.ne', hδ0.ne']
  have hadd : μ.real S + μ.real Sᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hS_meas, probReal_univ]
  have hsc : μ.real Sᶜ ≤ δ := hfail.trans hexp_le
  linarith

/-- **Sample complexity bound for finite-sample chance-constraint feasibility**:
for any reliability $\delta \in (0, 1)$, if the sample count $M$ satisfies
$M \ge \frac{1}{2(\epsilon - \alpha)^2} \log(L / \delta)$ where $L = |\Xi|$, then
$\mathbb{P}(\mathbb{X}_0^{\alpha,M} \subseteq \mathbb{X}_0^\epsilon) \ge 1 - \delta$. -/
theorem prob_sampleFeasibleCandidates_subset_of_log_bound
    {Ω X U W : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace W]
    {μ : Measure Ω} (M N : ℕ) (Xset : Set X) (Uset : Set U)
    (α ε δ : ℝ) (Ξ : Finset X) (f : X → U → W → X) (κ : X → U)
    (x₀'' : Fin M → Ω → X) (w' w'' : Fin M → Ω → ℕ → W)
    (x₀''₀ : Ω → X) (w'₀ w''₀ : Ω → ℕ → W)
    (hM : 0 < M) (hδ0 : 0 < δ) (hαε : α < ε) (hΞ : 1 ≤ Ξ.card)
    (hbound : 1 / (2 * (ε - α) ^ 2) * Real.log ((Ξ.card : ℝ) / δ) ≤ (M : ℝ))
    (hf : Measurable fun p : X × U × W ↦ f p.1 p.2.1 p.2.2) (hκ : Measurable κ)
    (hXset : MeasurableSet Xset) (hUset : MeasurableSet Uset)
    (hx₀'' : ∀ j : Fin M, Measurable (x₀'' j))
    (hw' : ∀ j : Fin M, Measurable (w' j))
    (hw'' : ∀ j : Fin M, Measurable (w'' j))
    (hx₀''₀ : Measurable x₀''₀) (hw'₀ : Measurable w'₀) (hw''₀ : Measurable w''₀)
    (hindep : iIndepFun (fun j : Fin M ↦ fun ω ↦ (x₀'' j ω, w' j ω, w'' j ω)) μ)
    (hident : ∀ j : Fin M,
      Measure.map (fun ω ↦ (x₀'' j ω, w' j ω, w'' j ω)) μ =
        Measure.map (fun ω ↦ (x₀''₀ ω, w'₀ ω, w''₀ ω)) μ) :
    1 - δ ≤
      μ.real {ω |
        sampleFeasibleCandidates M N Xset Uset α Ξ f κ
            (fun j ↦ x₀'' j ω) (fun j ↦ w' j ω) (fun j ↦ w'' j ω) ⊆
          feasibleCandidates μ N Xset Uset ε Ξ f κ x₀''₀ w'₀ w''₀} := by
  have hevent := prob_sampleEventFeasible_subset_of_log_bound Ξ
    (mpcConstraintEvent N Xset Uset f κ)
    (fun j ω ↦ (x₀'' j ω, w' j ω, w'' j ω))
    (fun ω ↦ (x₀''₀ ω, w'₀ ω, w''₀ ω))
    hM hδ0 hαε hΞ hbound
    (fun j ↦ (hx₀'' j).prodMk ((hw' j).prodMk (hw'' j)))
    (hx₀''₀.prodMk (hw'₀.prodMk hw''₀))
    (measurableSet_mpcConstraintEvent N hf hκ hXset hUset)
    hindep hident
  have hset_eq :
      {ω |
        sampleFeasibleCandidates M N Xset Uset α Ξ f κ
            (fun j ↦ x₀'' j ω) (fun j ↦ w' j ω) (fun j ↦ w'' j ω) ⊆
          feasibleCandidates μ N Xset Uset ε Ξ f κ x₀''₀ w'₀ w''₀} =
      {ω |
        sampleEventFeasible M α Ξ (mpcConstraintEvent N Xset Uset f κ)
            (fun j ↦ (x₀'' j ω, w' j ω, w'' j ω)) ⊆
          eventFeasibleCandidates μ ε Ξ (mpcConstraintEvent N Xset Uset f κ)
            (fun ω ↦ (x₀''₀ ω, w'₀ ω, w''₀ ω))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, feasibleCandidates_eq_eventFeasibleCandidates]
    refine ⟨fun h x hx ↦ h ?_, fun h x hx ↦ h ?_⟩
    · exact (mem_sampleFeasibleCandidates_iff_eventFeasible M N Xset Uset α Ξ f κ
        (fun j ↦ x₀'' j ω) (fun j ↦ w' j ω) (fun j ↦ w'' j ω) x).mpr hx
    · exact (mem_sampleFeasibleCandidates_iff_eventFeasible M N Xset Uset α Ξ f κ
        (fun j ↦ x₀'' j ω) (fun j ↦ w' j ω) (fun j ↦ w'' j ω) x).mp hx
  rwa [hset_eq]

/-- Concrete parameter check:
for $L = 400$ particles, chance-constraint tolerance $\epsilon = 0.3$, empirical margin
$\alpha = 0.1$, and reliability $\delta = 0.01$, $M = 135$ satisfies
$\frac{1}{2(\epsilon - \alpha)^2}\log(L / \delta) \le M$. -/
theorem sampleCount_135_valid :
    1 / (2 * ((0.3 : ℝ) - 0.1) ^ 2) * Real.log ((400 : ℝ) / 0.01) ≤ (135 : ℝ) := by
  have h1 : (51 / 50 : ℝ) ≤ Real.exp (1 / 50) := by
    linarith [Real.add_one_le_exp (1 / 50 : ℝ)]
  have h2 : (((51 / 50 : ℝ)) ^ 180) ^ 3 ≤ Real.exp (54 / 5) := by
    calc
      (((51 / 50 : ℝ)) ^ 180) ^ 3
          ≤ ((Real.exp (1 / 50)) ^ 180) ^ 3 := by gcongr
      _ = Real.exp ((3 : ℕ) * ((180 : ℕ) * (1 / 50 : ℝ))) := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      _ = Real.exp (54 / 5) := by norm_num
  have h3 : (40000 : ℝ) ≤ (((51 / 50 : ℝ)) ^ 180) ^ 3 := by norm_num
  have hlog : Real.log ((400 : ℝ) / 0.01) ≤ 54 / 5 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith
  linarith

end SampleComplexity

end Papers.arxiv_2303_00873
