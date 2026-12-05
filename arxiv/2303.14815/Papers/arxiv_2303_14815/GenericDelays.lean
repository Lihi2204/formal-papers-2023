module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Henrik Nevermann, Claudius Gros,
   "Mapping dynamical systems with distributed time delays to sets of ordinary differential
   equations", arXiv:2303.14815 (v2), https://arxiv.org/abs/2303.14815, DOI:
   https://doi.org/10.1088/1751-8121/acea06. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DistributedDelay.ErlangChain
public import PaperLib.Dynamics.DistributedDelay.ExponentialShapelet

/-!
# Generic Delay Distributions and Exponential Shapelet Conversion (`arXiv:2303.14815v2`)

Formalization of Section 4 of Nevermann and Gros, *Mapping dynamical systems with distributed time
delays to sets of ordinary differential equations* (`arXiv:2303.14815v2`), generalizing the Erlang
kernel series framework on real Banach spaces from a single discrete delay to finite mixtures of
$M$ discrete delays and to continuous delay distributions expanded in Bergé's exponential shapelet
basis on $L^2((0, \infty))$:

* **Finite mixtures of $M$ discrete delays**: defines the convex discrete multi-delay history
  functional `Papers.arxiv_2303_14815.discreteMultiDelayHistory` and the
  $(N_1, \dots, N_M)$-stage Erlang mixture kernel
  `Papers.arxiv_2303_14815.multiErlangMixtureKernel`, proves `Dynamics.IsTimeDelayKernel`
  closure and linearity of `Dynamics.distributedMemory`, constructs the coupled
  $(1 + \sum_{j = 1}^M N_j)$-component ODE chain (`Papers.arxiv_2303_14815.multiErlangChain`,
  `Papers.arxiv_2303_14815.multiKernelSeriesVectorField`,
  `Papers.arxiv_2303_14815.IsMultiKernelSeriesODESolution`), establishes the exact bidirectional
  Banach-space equivalence (`Papers.arxiv_2303_14815.isMultiKernelSeriesODESolution_iff`), and
  proves the joint multi-delay Dirac limit as $\min_j N_j \to \infty$
  (`Papers.arxiv_2303_14815.tendsto_distributedMemory_multiErlangMixtureKernel`).
* **Continuous delay distributions and exponential shapelet conversion**: recalls $L^2((0, \infty))$
  orthonormality, unconditional Hilbert-basis expansion, $L^2$ partial-sum convergence, and
  Parseval's identity for Bergé's exponential shapelets
  (`Papers.arxiv_2303_14815.exponentialShapelet_orthonormal`,
  `Papers.arxiv_2303_14815.hasSum_exponentialShapelet_expansion`,
  `Papers.arxiv_2303_14815.tendsto_lp_exponentialShapelet_expansion`,
  `Papers.arxiv_2303_14815.tsum_sq_exponentialShapelet_coeff`), defines the explicit binomial
  stage weights `Papers.arxiv_2303_14815.shapeletStageWeight`, proves the exact kernel
  superposition identity expressing any truncated exponential shapelet expansion as a linear
  combination of the elementary Erlang kernels $K_{m + 1}^{(N + 1, (N + 1)\beta)}$
  (`Papers.arxiv_2303_14815.sum_shapeletStageWeight_mul_erlangKernel`,
  `Papers.arxiv_2303_14815.exponentialShapeletPartialSum_eq_sum_erlangKernel`), formulates the
  truncated $(N + 2)$-component shapelet ODE system
  (`Papers.arxiv_2303_14815.shapeletTruncatedVectorField`,
  `Papers.arxiv_2303_14815.IsShapeletKernelODESolution`) with its exact bidirectional
  Banach-space equivalence (`Papers.arxiv_2303_14815.isShapeletKernelODESolution_iff`), proves
  $L^2((0, \infty))$ convergence of the finite-dimensional stage-weighted memory to
  $\int_0^\infty \kappa(\tau) x(t - \tau)\,\mathrm{d}\tau$ as $N \to \infty$
  (`Papers.arxiv_2303_14815.tendsto_shapeletStageMemory`), and computes the mode-$1$ coefficient
  of $\gamma_{1, 1/T}$ in closed form to prove uniqueness of the sparsity-optimal scale $\beta = T$
  (`Papers.arxiv_2303_14815.exponentialShapeletCoeff_gammaPDFReal_one_one`,
  `Papers.arxiv_2303_14815.exponentialShapeletCoeff_gammaPDFReal_one_one_eq_zero_iff`,
  `Papers.arxiv_2303_14815.forall_exponentialShapeletCoeff_gammaPDFReal_one_succ_eq_zero_iff`).
* **Joint non-vacuity witness**: exhibits a concrete two-delay mixture, a continuous
  square-integrable delay kernel, a smooth non-constant $L^2$ trajectory, and an autonomous
  oscillatory global ODE/DDE solution jointly satisfying all main-theorem hypotheses
  (`Papers.arxiv_2303_14815.genericDelays_nonvacuity_witness`).

## Main declarations

* **Finite discrete-delay mixtures**:
  `Papers.arxiv_2303_14815.discreteMultiDelayHistory`,
  `Papers.arxiv_2303_14815.discreteMultiDelayHistory_const`,
  `Papers.arxiv_2303_14815.multiErlangMixtureKernel`,
  `Papers.arxiv_2303_14815.isTimeDelayKernel_multiErlangMixtureKernel`,
  `Papers.arxiv_2303_14815.distributedMemory_multiErlangMixtureKernel`,
  `Papers.arxiv_2303_14815.card_multiKernelSeriesIndex`,
  `Papers.arxiv_2303_14815.multiErlangChain`,
  `Papers.arxiv_2303_14815.multiKernelSeriesVectorField`,
  `Papers.arxiv_2303_14815.IsMultiKernelSeriesODESolution`,
  `Papers.arxiv_2303_14815.isMultiKernelSeriesODESolution_iff`,
  `Papers.arxiv_2303_14815.tendsto_distributedMemory_multiErlangMixtureKernel`.
* **Continuous delay distributions and exponential shapelets**:
  `Papers.arxiv_2303_14815.exponentialShapelet_orthonormal`,
  `Papers.arxiv_2303_14815.hasSum_exponentialShapelet_expansion`,
  `Papers.arxiv_2303_14815.tendsto_lp_exponentialShapelet_expansion`,
  `Papers.arxiv_2303_14815.tsum_sq_exponentialShapelet_coeff`,
  `Papers.arxiv_2303_14815.shapeletStageWeight`,
  `Papers.arxiv_2303_14815.sum_shapeletStageWeight_mul_erlangKernel`,
  `Papers.arxiv_2303_14815.exponentialShapeletPartialSum_eq_sum_erlangKernel`,
  `Papers.arxiv_2303_14815.distributedMemory_exponentialShapeletPartialSum`,
  `Papers.arxiv_2303_14815.shapeletTruncatedVectorField`,
  `Papers.arxiv_2303_14815.IsShapeletKernelODESolution`,
  `Papers.arxiv_2303_14815.isShapeletKernelODESolution_iff`,
  `Papers.arxiv_2303_14815.tendsto_shapeletStageMemory`,
  `Papers.arxiv_2303_14815.exponentialShapeletCoeff_gammaPDFReal_one_one`,
  `Papers.arxiv_2303_14815.exponentialShapeletCoeff_gammaPDFReal_one_one_eq_zero_iff`,
  `Papers.arxiv_2303_14815.forall_exponentialShapeletCoeff_gammaPDFReal_one_succ_eq_zero_iff`,
  `Papers.arxiv_2303_14815.genericDelays_nonvacuity_witness`.

## Source correspondence

`paper.tex` (`arXiv:2303.14815v2`):
* `\label{sect:generic}` (Section 4, lines 999–1074): generic delay distributions overview.
* `\eqref{eq_history_M_discrete}` (lines 1009–1026):
  `Papers.arxiv_2303_14815.discreteMultiDelayHistory`,
  `Papers.arxiv_2303_14815.discreteMultiDelayHistory_const`,
  `Papers.arxiv_2303_14815.tendsto_distributedMemory_multiErlangMixtureKernel`.
* `\eqref{eq_kernel_M}` (lines 1027–1040):
  `Papers.arxiv_2303_14815.multiErlangMixtureKernel`,
  `Papers.arxiv_2303_14815.isTimeDelayKernel_multiErlangMixtureKernel`,
  `Papers.arxiv_2303_14815.distributedMemory_multiErlangMixtureKernel`,
  `Papers.arxiv_2303_14815.card_multiKernelSeriesIndex`,
  `Papers.arxiv_2303_14815.multiErlangChain`,
  `Papers.arxiv_2303_14815.multiKernelSeriesVectorField`,
  `Papers.arxiv_2303_14815.IsMultiKernelSeriesODESolution`,
  `Papers.arxiv_2303_14815.isMultiKernelSeriesODESolution_iff`.
* `\eqref{eq_history_M_continuous}` (lines 1041–1051): continuous delay history via
  `Dynamics.distributedMemory` and `Papers.arxiv_2303_14815.tendsto_shapeletStageMemory`.
* `\eqref{eq_kappa_expansion}` (lines 1052–1074):
  `Papers.arxiv_2303_14815.exponentialShapelet_orthonormal`,
  `Papers.arxiv_2303_14815.hasSum_exponentialShapelet_expansion`,
  `Papers.arxiv_2303_14815.tendsto_lp_exponentialShapelet_expansion`,
  `Papers.arxiv_2303_14815.tsum_sq_exponentialShapelet_coeff`,
  `Papers.arxiv_2303_14815.shapeletStageWeight`,
  `Papers.arxiv_2303_14815.sum_shapeletStageWeight_mul_erlangKernel`,
  `Papers.arxiv_2303_14815.exponentialShapeletPartialSum_eq_sum_erlangKernel`,
  `Papers.arxiv_2303_14815.distributedMemory_exponentialShapeletPartialSum`,
  `Papers.arxiv_2303_14815.shapeletTruncatedVectorField`,
  `Papers.arxiv_2303_14815.IsShapeletKernelODESolution`,
  `Papers.arxiv_2303_14815.isShapeletKernelODESolution_iff`,
  `Papers.arxiv_2303_14815.tendsto_shapeletStageMemory`,
  `Papers.arxiv_2303_14815.exponentialShapeletCoeff_gammaPDFReal_one_one`,
  `Papers.arxiv_2303_14815.exponentialShapeletCoeff_gammaPDFReal_one_one_eq_zero_iff`,
  `Papers.arxiv_2303_14815.forall_exponentialShapeletCoeff_gammaPDFReal_one_succ_eq_zero_iff`,
  `Papers.arxiv_2303_14815.genericDelays_nonvacuity_witness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_14815

open Dynamics Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### 1. Finite Mixtures of $M$ Discrete Time Delays -/

section DiscreteMultiDelay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Discrete multi-delay history functional $h(t) = \sum_{j = 1}^M \kappa_j\, x(t - T_j)$
evaluating a finite weighted combination of $M$ discrete past states of a Banach-space-valued
trajectory $x : \mathbb{R} \to E$. -/
noncomputable def discreteMultiDelayHistory {M : ℕ} (κ T : Fin M → ℝ) (x : ℝ → E) (t : ℝ) : E :=
  ∑ j : Fin M, κ j • x (t - T j)

theorem discreteMultiDelayHistory_def {M : ℕ} (κ T : Fin M → ℝ) (x : ℝ → E) (t : ℝ) :
    discreteMultiDelayHistory κ T x t = ∑ j : Fin M, κ j • x (t - T j) := by rfl

@[simp, grind =]
theorem discreteMultiDelayHistory_zero_left {M : ℕ} (T : Fin M → ℝ) (x : ℝ → E) (t : ℝ) :
    discreteMultiDelayHistory 0 T x t = 0 := by
  simp [discreteMultiDelayHistory_def]

@[simp, grind =]
theorem discreteMultiDelayHistory_zero_right {M : ℕ} (κ T : Fin M → ℝ) (t : ℝ) :
    discreteMultiDelayHistory κ T (0 : ℝ → E) t = 0 := by
  simp [discreteMultiDelayHistory_def]

/-- When the delay weights sum to $1$, `discreteMultiDelayHistory` preserves every constant
trajectory $t \mapsto c$. -/
theorem discreteMultiDelayHistory_const {M : ℕ} {κ : Fin M → ℝ} (hκ : ∑ j : Fin M, κ j = 1)
    (T : Fin M → ℝ) (c : E) (t : ℝ) :
    discreteMultiDelayHistory κ T (fun _ ↦ c) t = c := by
  rw [discreteMultiDelayHistory_def, ← Finset.sum_smul, hκ, one_smul]

/-- `discreteMultiDelayHistory` is additive in the trajectory argument. -/
@[simp]
theorem discreteMultiDelayHistory_add {M : ℕ} (κ T : Fin M → ℝ) (x y : ℝ → E) (t : ℝ) :
    discreteMultiDelayHistory κ T (x + y) t =
      discreteMultiDelayHistory κ T x t + discreteMultiDelayHistory κ T y t := by
  simp only [discreteMultiDelayHistory_def, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- `discreteMultiDelayHistory` commutes with real scalar multiplication of trajectories. -/
@[simp, grind =]
theorem discreteMultiDelayHistory_smul {M : ℕ} (κ T : Fin M → ℝ) (c : ℝ) (x : ℝ → E) (t : ℝ) :
    discreteMultiDelayHistory κ T (c • x) t = c • discreteMultiDelayHistory κ T x t := by
  simp only [discreteMultiDelayHistory_def, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

end DiscreteMultiDelay

section MultiErlangMixtureKernel

/-- Finite mixture $K(\tau) = \sum_{j = 1}^M \kappa_j\, K_{N_j}^{(N_j, T_j)}(\tau)$ of terminal
Erlang time-delay kernels of chain orders $N_j$ and mean delays $T_j$. -/
noncomputable def multiErlangMixtureKernel {M : ℕ} (κ T : Fin M → ℝ) (N : Fin M → ℕ)
    (τ : ℝ) : ℝ :=
  ∑ j : Fin M, κ j * erlangKernel (N j) (T j) (N j) τ

theorem multiErlangMixtureKernel_def {M : ℕ} (κ T : Fin M → ℝ) (N : Fin M → ℕ) (τ : ℝ) :
    multiErlangMixtureKernel κ T N τ =
      ∑ j : Fin M, κ j * erlangKernel (N j) (T j) (N j) τ := by rfl

@[simp, grind =]
theorem multiErlangMixtureKernel_of_neg {M : ℕ} (κ T : Fin M → ℝ) (N : Fin M → ℕ)
    {τ : ℝ} (hτ : τ < 0) :
    multiErlangMixtureKernel κ T N τ = 0 := by
  simp [multiErlangMixtureKernel_def, erlangKernel_of_neg hτ]

/-- Pointwise nonnegativity of `multiErlangMixtureKernel` when all weights $\kappa_j$ and delay
horizons $T_j$ are nonnegative. -/
theorem multiErlangMixtureKernel_nonneg {M : ℕ} {κ T : Fin M → ℝ} (N : Fin M → ℕ)
    (hκ : ∀ j, 0 ≤ κ j) (hT : ∀ j, 0 ≤ T j) (τ : ℝ) :
    0 ≤ multiErlangMixtureKernel κ T N τ := by
  rw [multiErlangMixtureKernel_def]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hκ j) (erlangKernel_nonneg (hT j) τ)

/-- Borel measurability of `multiErlangMixtureKernel`. -/
@[fun_prop]
theorem measurable_multiErlangMixtureKernel {M : ℕ} (κ T : Fin M → ℝ) (N : Fin M → ℕ) :
    Measurable (multiErlangMixtureKernel κ T N) := by
  rw [funext (multiErlangMixtureKernel_def _ _ _)]
  fun_prop

/-- Lebesgue integrability of `multiErlangMixtureKernel` on $(0, \infty)$ when $N_j \ge 1$ and
$T_j > 0$ for every $j$. -/
theorem integrableOn_multiErlangMixtureKernel_Ioi {M : ℕ} (κ : Fin M → ℝ) {T : Fin M → ℝ}
    {N : Fin M → ℕ} (hT : ∀ j, 0 < T j) (hN : ∀ j, 1 ≤ N j) :
    IntegrableOn (multiErlangMixtureKernel κ T N) (Set.Ioi (0 : ℝ)) MeasureTheory.volume := by
  rw [funext (multiErlangMixtureKernel_def _ _ _)]
  exact integrable_finsetSum Finset.univ fun j _ ↦
    (integrableOn_erlangKernel_Ioi (hN j) (hN j) (hT j)).const_mul (κ j)

/-- Convex mixtures $\sum_{j = 1}^M \kappa_j\, K_{N_j}^{(N_j, T_j)}$ with $\kappa_j \ge 0$,
$\sum_j \kappa_j = 1$, $T_j > 0$, and $N_j \ge 1$ are normalized Borel time-delay kernels. -/
theorem isTimeDelayKernel_multiErlangMixtureKernel {M : ℕ} {κ T : Fin M → ℝ} {N : Fin M → ℕ}
    (hκ_nonneg : ∀ j, 0 ≤ κ j) (hκ_sum : ∑ j : Fin M, κ j = 1)
    (hT : ∀ j, 0 < T j) (hN : ∀ j, 1 ≤ N j) :
    IsTimeDelayKernel (multiErlangMixtureKernel κ T N) where
  measurable := measurable_multiErlangMixtureKernel κ T N
  eq_zero_of_neg _ hτ := multiErlangMixtureKernel_of_neg κ T N hτ
  nonneg τ _ := multiErlangMixtureKernel_nonneg N hκ_nonneg (fun j ↦ (hT j).le) τ
  integrableOn_Ioi := integrableOn_multiErlangMixtureKernel_Ioi κ hT hN
  integral_Ioi_eq_one := by
    simp only [multiErlangMixtureKernel_def]
    rw [integral_finsetSum Finset.univ fun j _ ↦
      (integrableOn_erlangKernel_Ioi (hN j) (hN j) (hT j)).const_mul (κ j)]
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin M)),
        ∫ τ in Set.Ioi (0 : ℝ), κ j * erlangKernel (N j) (T j) (N j) τ = κ j := fun j _ ↦ by
      rw [integral_const_mul, integral_Ioi_erlangKernel (hN j) (hN j) (hT j), mul_one]
    rw [Finset.sum_congr rfl hterm, hκ_sum]

end MultiErlangMixtureKernel

section MultiKernelSeriesODE

/-- The state index type $\mathrm{Unit} \oplus \sum_{j : \mathrm{Fin}\,M} \mathrm{Fin}\,(N_j)$ of
the multi-delay kernel series system has cardinality $1 + \sum_{j = 1}^M N_j$, comprising the
primary variable together with $\sum_{j = 1}^M N_j$ auxiliary memory stages. -/
theorem card_multiKernelSeriesIndex {M : ℕ} (N : Fin M → ℕ) :
    Fintype.card (Unit ⊕ Σ j : Fin M, Fin (N j)) = 1 + ∑ j : Fin M, N j := by
  simp

private lemma finCases_castSucc_eq {E : Type*} {M : ℕ} {N : Fin M → ℕ}
    (y : (Unit ⊕ Σ j : Fin M, Fin (N j)) → ℝ → E) (j : Fin M) (i : Fin (N j)) (t : ℝ) :
    (Fin.cases (y (Sum.inl ())) (fun m ↦ y (Sum.inr ⟨j, m⟩)) : Fin (N j + 1) → ℝ → E)
        i.castSucc t =
      if _ : i.val = 0 then y (Sum.inl ()) t
      else y (Sum.inr ⟨j, ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩⟩) t := by
  rcases i with ⟨k, hk⟩
  cases k with
  | zero =>
    rw [dite_eq_left rfl]
    rfl
  | succ m =>
    rw [dite_eq_right (Nat.succ_ne_zero m)]
    rfl

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Linearity of `distributedMemory` across a finite terminal-Erlang mixture kernel on any
continuous past-bounded Banach-space trajectory $x : \mathbb{R} \to E$. -/
theorem distributedMemory_multiErlangMixtureKernel {M : ℕ} (κ : Fin M → ℝ) {T : Fin M → ℝ}
    {N : Fin M → ℕ} (hN : ∀ j, 1 ≤ N j) (hT : ∀ j, 0 < T j)
    {x : ℝ → E} (hx_cont : Continuous x) (hx_bdd : IsBoundedOnPast x) (t : ℝ) :
    distributedMemory (multiErlangMixtureKernel κ T N) x t =
      ∑ j : Fin M, κ j • distributedMemory (erlangKernel (N j) (T j) (N j)) x t := by
  rw [distributedMemory_def]
  have hcongr : (∫ τ in Set.Ioi (0 : ℝ), multiErlangMixtureKernel κ T N τ • x (t - τ)) =
      ∫ τ in Set.Ioi (0 : ℝ), ∑ j : Fin M,
        κ j • (erlangKernel (N j) (T j) (N j) τ • x (t - τ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    rw [multiErlangMixtureKernel_def, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_smul (κ j) _ _
  have hsum_int :
      (∫ τ in Set.Ioi (0 : ℝ), ∑ j : Fin M,
        κ j • (erlangKernel (N j) (T j) (N j) τ • x (t - τ))) =
      ∑ j : Fin M, ∫ τ in Set.Ioi (0 : ℝ),
        κ j • (erlangKernel (N j) (T j) (N j) τ • x (t - τ)) :=
    integral_finsetSum Finset.univ fun j _ ↦
      (integrableOn_erlangKernel_smul_sub (hN j) (hN j) (hT j) hx_cont hx_bdd t).smul (κ j)
  rw [hcongr, hsum_int]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_smul, distributedMemory_def]

/-- Coupled multi-delay Erlang memory chain packaging a primary trajectory $x : \mathbb{R} \to E$
at `Sum.inl ()` together with the $\sum_{j = 1}^M N_j$ intermediate Erlang memory stages
$\mathcal{M}_{K_{i + 1}^{(N_j, T_j)}} x$ at `Sum.inr ⟨j, i⟩`. -/
noncomputable def multiErlangChain {M : ℕ} (T : Fin M → ℝ) (N : Fin M → ℕ) (x : ℝ → E) :
    (Unit ⊕ Σ j : Fin M, Fin (N j)) → ℝ → E
  | Sum.inl _ => x
  | Sum.inr ⟨j, i⟩ => distributedMemory (erlangKernel (N j) (T j) (i.val + 1)) x

theorem multiErlangChain_def {M : ℕ} (T : Fin M → ℝ) (N : Fin M → ℕ) (x : ℝ → E)
    (idx : Unit ⊕ Σ j : Fin M, Fin (N j)) :
    multiErlangChain T N x idx =
      match idx with
      | Sum.inl _ => x
      | Sum.inr ⟨j, i⟩ => distributedMemory (erlangKernel (N j) (T j) (i.val + 1)) x := by rfl

@[simp, grind =]
theorem multiErlangChain_inl {M : ℕ} (T : Fin M → ℝ) (N : Fin M → ℕ) (x : ℝ → E) (u : Unit) :
    multiErlangChain T N x (Sum.inl u) = x := by rfl

@[simp, grind =]
theorem multiErlangChain_inr {M : ℕ} (T : Fin M → ℝ) (N : Fin M → ℕ) (x : ℝ → E)
    (j : Fin M) (i : Fin (N j)) :
    multiErlangChain T N x (Sum.inr ⟨j, i⟩) =
      distributedMemory (erlangKernel (N j) (T j) (i.val + 1)) x := by rfl

/-- Vector field on $((\mathrm{Unit} \oplus \sum_{j : \mathrm{Fin}\,M} \mathrm{Fin}\,(N_j)) \to E)$
governing the $(1 + \sum_{j = 1}^M N_j)$-component ODE system associated with $M$ Erlang kernel
series of lengths $N_j$ and weights $\kappa_j$. -/
noncomputable def multiKernelSeriesVectorField {M : ℕ} (κ T : Fin M → ℝ) (N : Fin M → ℕ)
    (F : ℝ → E → E → E) (t : ℝ) (y : (Unit ⊕ Σ j : Fin M, Fin (N j)) → E) :
    (Unit ⊕ Σ j : Fin M, Fin (N j)) → E
  | Sum.inl _ =>
      F t (y (Sum.inl ())) (∑ j : Fin M, κ j •
        (if h : 0 < N j then y (Sum.inr ⟨j, ⟨N j - 1, Nat.sub_lt h zero_lt_one⟩⟩) else 0))
  | Sum.inr ⟨j, i⟩ =>
      (T j / (N j : ℝ))⁻¹ •
        ((if _ : i.val = 0 then y (Sum.inl ())
          else y (Sum.inr ⟨j, ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩⟩)) -
          y (Sum.inr ⟨j, i⟩))

theorem multiKernelSeriesVectorField_def {M : ℕ} (κ T : Fin M → ℝ) (N : Fin M → ℕ)
    (F : ℝ → E → E → E) (t : ℝ) (y : (Unit ⊕ Σ j : Fin M, Fin (N j)) → E)
    (idx : Unit ⊕ Σ j : Fin M, Fin (N j)) :
    multiKernelSeriesVectorField κ T N F t y idx =
      match idx with
      | Sum.inl _ =>
          F t (y (Sum.inl ())) (∑ j : Fin M, κ j •
            (if h : 0 < N j then y (Sum.inr ⟨j, ⟨N j - 1, Nat.sub_lt h zero_lt_one⟩⟩) else 0))
      | Sum.inr ⟨j, i⟩ =>
          (T j / (N j : ℝ))⁻¹ •
            ((if _ : i.val = 0 then y (Sum.inl ())
              else y (Sum.inr ⟨j, ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩⟩)) -
              y (Sum.inr ⟨j, i⟩)) := by rfl

@[simp, grind =]
theorem multiKernelSeriesVectorField_inl {M : ℕ} (κ T : Fin M → ℝ) (N : Fin M → ℕ)
    (F : ℝ → E → E → E) (t : ℝ) (y : (Unit ⊕ Σ j : Fin M, Fin (N j)) → E) (u : Unit) :
    multiKernelSeriesVectorField κ T N F t y (Sum.inl u) =
      F t (y (Sum.inl ())) (∑ j : Fin M, κ j •
        (if h : 0 < N j then y (Sum.inr ⟨j, ⟨N j - 1, Nat.sub_lt h zero_lt_one⟩⟩) else 0)) := by
  rfl

/-- When $N_j \ge 1$ for every $j$, the primary component of `multiKernelSeriesVectorField` reads
off the terminal auxiliary stage $N_j - 1$ of each delay branch directly. -/
theorem multiKernelSeriesVectorField_inl_of_one_le {M : ℕ} (κ T : Fin M → ℝ) {N : Fin M → ℕ}
    (hN : ∀ j, 1 ≤ N j) (F : ℝ → E → E → E) (t : ℝ)
    (y : (Unit ⊕ Σ j : Fin M, Fin (N j)) → E) (u : Unit) :
    multiKernelSeriesVectorField κ T N F t y (Sum.inl u) =
      F t (y (Sum.inl ())) (∑ j : Fin M,
        κ j • y (Sum.inr ⟨j, ⟨N j - 1, Nat.sub_lt (hN j) zero_lt_one⟩⟩)) := by
  rw [multiKernelSeriesVectorField_inl]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [dite_eq_left (Nat.lt_of_lt_of_le zero_lt_one (hN j))]

@[simp, grind =]
theorem multiKernelSeriesVectorField_inr {M : ℕ} (κ T : Fin M → ℝ) (N : Fin M → ℕ)
    (F : ℝ → E → E → E) (t : ℝ) (y : (Unit ⊕ Σ j : Fin M, Fin (N j)) → E)
    (j : Fin M) (i : Fin (N j)) :
    multiKernelSeriesVectorField κ T N F t y (Sum.inr ⟨j, i⟩) =
      (T j / (N j : ℝ))⁻¹ •
        ((if _ : i.val = 0 then y (Sum.inl ())
          else y (Sum.inr ⟨j, ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩⟩)) -
          y (Sum.inr ⟨j, i⟩)) := by rfl

/-- Global classical solution predicate for the $(1 + \sum_{j = 1}^M N_j)$-component multi-delay
kernel series ODE system. -/
def IsMultiKernelSeriesODESolution {M : ℕ} (κ T : Fin M → ℝ) (N : Fin M → ℕ)
    (F : ℝ → E → E → E) (y : (Unit ⊕ Σ j : Fin M, Fin (N j)) → ℝ → E) : Prop :=
  ∀ idx t, HasDerivAt (y idx) (multiKernelSeriesVectorField κ T N F t (fun k ↦ y k t) idx) t

theorem isMultiKernelSeriesODESolution_def {M : ℕ} (κ T : Fin M → ℝ) (N : Fin M → ℕ)
    (F : ℝ → E → E → E) (y : (Unit ⊕ Σ j : Fin M, Fin (N j)) → ℝ → E) :
    IsMultiKernelSeriesODESolution κ T N F y =
      ∀ idx t, HasDerivAt (y idx)
        (multiKernelSeriesVectorField κ T N F t (fun k ↦ y k t) idx) t := by rfl

@[simp, grind =]
theorem isMultiKernelSeriesODESolution_iff_hasDerivAt {M : ℕ} {κ T : Fin M → ℝ} {N : Fin M → ℕ}
    {F : ℝ → E → E → E} {y : (Unit ⊕ Σ j : Fin M, Fin (N j)) → ℝ → E} :
    IsMultiKernelSeriesODESolution κ T N F y ↔
      ∀ idx t, HasDerivAt (y idx)
        (multiKernelSeriesVectorField κ T N F t (fun k ↦ y k t) idx) t := Iff.rfl

end NormedSpace

section CompleteSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Bidirectional multi-delay kernel-series ODE equivalence**: on a real Banach space $E$ with
$N_j \ge 1$, $T_j > 0$, and past-bounded components $y_{\mathrm{idx}}$, $y$ solves the
$(1 + \sum_{j = 1}^M N_j)$-component ODE system iff $y(\mathrm{inl}\,())$ solves the
distributed-delay DDE with kernel `multiErlangMixtureKernel κ T N` and
$y = \mathrm{multiErlangChain}\,T\,N\,(y(\mathrm{inl}\,()))$. -/
theorem isMultiKernelSeriesODESolution_iff {M : ℕ} {κ T : Fin M → ℝ} {N : Fin M → ℕ}
    (hN : ∀ j, 1 ≤ N j) (hT : ∀ j, 0 < T j) {F : ℝ → E → E → E}
    {y : (Unit ⊕ Σ j : Fin M, Fin (N j)) → ℝ → E}
    (hy_bdd : ∀ idx, IsBoundedOnPast (y idx)) :
    IsMultiKernelSeriesODESolution κ T N F y ↔
      (∀ t : ℝ, HasDerivAt (y (Sum.inl ()))
        (F t (y (Sum.inl ()) t)
          (distributedMemory (multiErlangMixtureKernel κ T N) (y (Sum.inl ())) t)) t) ∧
      y = multiErlangChain T N (y (Sum.inl ())) := by
  constructor
  · intro hsol
    have hy0_cont : Continuous (y (Sum.inl ())) :=
      Differentiable.continuous fun t ↦ (hsol (Sum.inl ()) t).differentiableAt
    have haux : ∀ (j : Fin M) (i : Fin (N j)) (t : ℝ),
        y (Sum.inr ⟨j, i⟩) t =
          distributedMemory (erlangKernel (N j) (T j) (i.val + 1)) (y (Sum.inl ())) t := by
      intro j
      let z : Fin (N j + 1) → ℝ → E := Fin.cases (y (Sum.inl ())) (fun m ↦ y (Sum.inr ⟨j, m⟩))
      have hz_bdd : ∀ k : Fin (N j + 1), IsBoundedOnPast (z k) :=
        Fin.cases (hy_bdd (Sum.inl ())) (fun m ↦ hy_bdd (Sum.inr ⟨j, m⟩))
      have hz_ode : ∀ m : Fin (N j), ∀ t : ℝ,
          HasDerivAt (z m.succ) ((T j / (N j : ℝ))⁻¹ • (z m.castSucc t - z m.succ t)) t := by
        intro m t
        simpa only [z, Fin.cases_succ, finCases_castSucc_eq y j m t,
          ← multiKernelSeriesVectorField_inr κ T N F t (fun k ↦ y k t) j m] using
          hsol (Sum.inr ⟨j, m⟩) t
      exact (forall_hasDerivAt_erlangChain_iff (hN j) (hT j) hy0_cont hz_bdd).mp hz_ode
    have hy_eq : y = multiErlangChain T N (y (Sum.inl ())) := by
      ext idx t
      rcases idx with ⟨⟩ | ⟨j, i⟩
      · rfl
      · exact haux j i t
    refine ⟨fun t ↦ ?_, hy_eq⟩
    have hprim := hsol (Sum.inl ()) t
    rw [multiKernelSeriesVectorField_inl_of_one_le κ T hN F t (fun k ↦ y k t) ()] at hprim
    have hmem : (∑ j : Fin M,
          κ j • y (Sum.inr ⟨j, ⟨N j - 1, Nat.sub_lt (hN j) zero_lt_one⟩⟩) t) =
        distributedMemory (multiErlangMixtureKernel κ T N) (y (Sum.inl ())) t := by
      rw [distributedMemory_multiErlangMixtureKernel κ hN hT hy0_cont (hy_bdd (Sum.inl ())) t]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [haux j ⟨N j - 1, Nat.sub_lt (hN j) zero_lt_one⟩ t]
      simp only [Nat.sub_add_cancel (hN j)]
    rwa [hmem] at hprim
  · rintro ⟨hprim, hy_eq⟩
    have hy0_cont : Continuous (y (Sum.inl ())) :=
      Differentiable.continuous fun t ↦ (hprim t).differentiableAt
    intro idx t
    rcases idx with u | ⟨j, i⟩
    · cases u
      rw [multiKernelSeriesVectorField_inl_of_one_le κ T hN F t (fun k ↦ y k t) ()]
      have hmem : (∑ j : Fin M,
            κ j • y (Sum.inr ⟨j, ⟨N j - 1, Nat.sub_lt (hN j) zero_lt_one⟩⟩) t) =
          distributedMemory (multiErlangMixtureKernel κ T N) (y (Sum.inl ())) t := by
        rw [distributedMemory_multiErlangMixtureKernel κ hN hT hy0_cont (hy_bdd (Sum.inl ())) t]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have heval := congr_fun (congr_fun hy_eq
          (Sum.inr ⟨j, ⟨N j - 1, Nat.sub_lt (hN j) zero_lt_one⟩⟩)) t
        rw [heval, multiErlangChain_inr]
        simp only [Nat.sub_add_cancel (hN j)]
      rw [hmem]
      exact hprim t
    · let z : Fin (N j + 1) → ℝ → E := Fin.cases (y (Sum.inl ())) (fun m ↦ y (Sum.inr ⟨j, m⟩))
      have hz_bdd : ∀ k : Fin (N j + 1), IsBoundedOnPast (z k) :=
        Fin.cases (hy_bdd (Sum.inl ())) (fun m ↦ hy_bdd (Sum.inr ⟨j, m⟩))
      have hz_rep : ∀ m : Fin (N j), ∀ s : ℝ,
          z m.succ s =
            distributedMemory (erlangKernel (N j) (T j) (m.val + 1)) (z 0) s := by
        intro m s
        simpa only [z, Fin.cases_zero, Fin.cases_succ, multiErlangChain_inr] using
          congr_fun (congr_fun hy_eq (Sum.inr ⟨j, m⟩)) s
      have hz_ode :=
        (forall_hasDerivAt_erlangChain_iff (hN j) (hT j) hy0_cont hz_bdd).mpr hz_rep i t
      simpa only [z, Fin.cases_succ, finCases_castSucc_eq y j i t,
        ← multiKernelSeriesVectorField_inr κ T N F t (fun k ↦ y k t) j i] using hz_ode

/-- **Multi-delay Dirac-delta limit**: as each branch order $N_{k, j} \to \infty$ with $T_j > 0$,
the distributed memory with kernel `multiErlangMixtureKernel κ T (Nseq k)` of any continuous
past-bounded Banach-space trajectory $x$ converges to `discreteMultiDelayHistory κ T x t`. -/
theorem tendsto_distributedMemory_multiErlangMixtureKernel {M : ℕ} (κ : Fin M → ℝ)
    {T : Fin M → ℝ} (hT : ∀ j, 0 < T j) {x : ℝ → E} (hx_cont : Continuous x)
    (hx_bdd : IsBoundedOnPast x) {Nseq : ℕ → Fin M → ℕ}
    (hNseq : ∀ j, Filter.Tendsto (fun k ↦ Nseq k j) Filter.atTop Filter.atTop) (t : ℝ) :
    Filter.Tendsto
      (fun k ↦ distributedMemory (multiErlangMixtureKernel κ T (Nseq k)) x t)
      Filter.atTop (nhds (discreteMultiDelayHistory κ T x t)) := by
  obtain ⟨C, _, hC⟩ := hx_bdd t
  have hx_meas : AEStronglyMeasurable (fun τ ↦ x (t - τ)) (volume.restrict (Set.Ioi 0)) :=
    (hx_cont.comp (continuous_const.sub continuous_id')).aestronglyMeasurable
  have hsum_lim : Filter.Tendsto
      (fun k : ℕ ↦ ∑ j : Fin M,
        κ j • distributedMemory (erlangKernel (Nseq k j) (T j) (Nseq k j)) x t)
      Filter.atTop (nhds (discreteMultiDelayHistory κ T x t)) := by
    rw [discreteMultiDelayHistory_def]
    refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    exact ((tendsto_distributedMemory_erlangKernel_self (hT j) hx_meas ⟨C, hC⟩
      hx_cont.continuousWithinAt).comp (hNseq j)).const_smul (κ j)
  have hev_one : ∀ᶠ k in Filter.atTop, ∀ j : Fin M, 1 ≤ Nseq k j :=
    Filter.eventually_all.mpr fun j ↦ (hNseq j).eventually (eventually_ge_atTop 1)
  refine hsum_lim.congr' ?_
  filter_upwards [hev_one] with k hk
  exact (distributedMemory_multiErlangMixtureKernel κ hk hT hx_cont hx_bdd t).symm

end CompleteSpace

end MultiKernelSeriesODE

/-! ### 2. Continuous Delay Distributions and Exponential Shapelet Conversion -/

section ShapeletSuperposition

/-- Pairwise $L^2((0, \infty))$ orthonormality of Bergé's exponential shapelets:
$\int_0^\infty \psi_i(t; \beta)\psi_j(t; \beta)\,\mathrm{d}t = \delta_{i j}$ for $\beta > 0$. -/
theorem exponentialShapelet_orthonormal {β : ℝ} (hβ : 0 < β) (i j : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), exponentialShapelet β i t * exponentialShapelet β j t =
      if i = j then 1 else 0 :=
  integral_Ioi_exponentialShapelet_mul hβ i j

/-- Unconditional $L^2((0, \infty))$ Hilbert-basis expansion
$\kappa = \sum_{n = 0}^\infty c_n(\kappa; \beta)\,\psi_n(\cdot; \beta)$ for
$\kappa \in L^2((0, \infty))$ and $\beta > 0$. -/
theorem hasSum_exponentialShapelet_expansion {β : ℝ} (hβ : 0 < β) {κ : ℝ → ℝ}
    (hκ : MemLp κ 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    HasSum (fun n : ℕ ↦ exponentialShapeletCoeff β κ n • exponentialShapeletHilbertBasis ℝ hβ n)
      (hκ.toLp κ) :=
  hasSum_exponentialShapelet hβ hκ

/-- Convergence in $L^2((0, \infty))$ of the truncated shapelet partial sums
$\kappa_N = \sum_{n = 0}^N c_n(\kappa; \beta)\,\psi_n(\cdot; \beta)$ to $\kappa$ as
$N \to \infty$. -/
theorem tendsto_lp_exponentialShapelet_expansion {β : ℝ} (hβ : 0 < β) {κ : ℝ → ℝ}
    (hκ : MemLp κ 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    Tendsto (fun N : ℕ ↦ (memLp_exponentialShapeletPartialSum_Ioi hβ κ N).toLp
      (exponentialShapeletPartialSum β κ N)) atTop (𝓝 (hκ.toLp κ)) :=
  tendsto_lp_exponentialShapeletPartialSum hβ hκ

/-- Parseval's identity for the exponential shapelet expansion:
$\sum_{n = 0}^\infty c_n(\kappa; \beta)^2 = \int_0^\infty \kappa(t)^2\,\mathrm{d}t$. -/
theorem tsum_sq_exponentialShapelet_coeff {β : ℝ} (hβ : 0 < β) {κ : ℝ → ℝ}
    (hκ : MemLp κ 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    (∑' n : ℕ, exponentialShapeletCoeff β κ n ^ 2) = ∫ t in Set.Ioi (0 : ℝ), κ t ^ 2 :=
  tsum_sq_exponentialShapeletCoeff hβ hκ

/-- Explicit binomial weight combining shapelet expansion coefficients $c_i$ ($m \le i \le N$) into
the coefficient of the $(m + 1)$-st Erlang stage $K_{m + 1}^{(N + 1, (N + 1)\beta)}$ of a
truncated exponential shapelet expansion at scale $\beta$. -/
noncomputable def shapeletStageWeight (β : ℝ) (c : ℕ → ℝ) (N : ℕ) (m : Fin (N + 1)) : ℝ :=
  ∑ i ∈ Finset.Icc m.val N,
    c i * ((-1 : ℝ) ^ i * Real.sqrt (2 * β) * ((i.choose m.val : ℝ) * (-2 : ℝ) ^ m.val))

theorem shapeletStageWeight_def (β : ℝ) (c : ℕ → ℝ) (N : ℕ) (m : Fin (N + 1)) :
    shapeletStageWeight β c N m =
      ∑ i ∈ Finset.Icc m.val N,
        c i * ((-1 : ℝ) ^ i * Real.sqrt (2 * β) * ((i.choose m.val : ℝ) * (-2 : ℝ) ^ m.val)) := by
  rfl

@[simp, grind =]
theorem shapeletStageWeight_zero_coeff (β : ℝ) (N : ℕ) (m : Fin (N + 1)) :
    shapeletStageWeight β 0 N m = 0 := by
  simp [shapeletStageWeight_def]

/-- **Shapelet-to-Erlang kernel superposition identity**: for $\beta > 0$ and any finite
coefficient sequence $c$, the partial sum $\sum_{i = 0}^N c_i\, \psi_i(\tau; \beta)$ equals the
`shapeletStageWeight`-weighted linear combination of the $N + 1$ Erlang stages
$K_{m + 1}^{(N + 1, (N + 1)\beta)}(\tau)$ of common step scale $\beta$. -/
theorem sum_shapeletStageWeight_mul_erlangKernel {β : ℝ} (hβ : 0 < β) (c : ℕ → ℝ)
    (N : ℕ) (τ : ℝ) :
    ∑ i ∈ Finset.range (N + 1), c i * exponentialShapelet β i τ =
      ∑ m : Fin (N + 1), shapeletStageWeight β c N m *
        erlangKernel (N + 1) ((N + 1 : ℝ) * β) (m.val + 1) τ := by
  let w : ℕ → ℕ → ℝ := fun i k ↦
    c i * ((-1 : ℝ) ^ i * Real.sqrt (2 * β) * ((i.choose k : ℝ) * (-2 : ℝ) ^ k))
  let K : ℕ → ℝ := fun k ↦ erlangKernel (N + 1) ((N + 1 : ℝ) * β) (k + 1) τ
  have hLHS : ∑ i ∈ Finset.range (N + 1), c i * exponentialShapelet β i τ =
      ∑ i ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        if k ≤ i then w i k * K k else 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [exponentialShapelet_eq_sum_erlangKernel hβ (M := N + 1) (Nat.le_add_left 1 N) i τ,
      Nat.cast_add, Nat.cast_one, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_filter]
    have hfilt : (Finset.range (N + 1)).filter (fun k ↦ k ≤ i) = Finset.range (i + 1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega
    rw [hfilt]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [w, K]; ring
  have hRHS : (∑ m : Fin (N + 1), shapeletStageWeight β c N m * K m.val) =
      ∑ k ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (N + 1),
        if k ≤ i then w i k * K k else 0 := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun k ↦ ∑ i ∈ Finset.range (N + 1), if k ≤ i then w i k * K k else 0) (N + 1)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [shapeletStageWeight_def, Finset.sum_mul, ← Finset.sum_filter]
    have hfilt : (Finset.range (N + 1)).filter (fun i ↦ m.val ≤ i) = Finset.Icc m.val N := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hfilt]
  rw [hLHS, Finset.sum_comm, ← hRHS]

/-- Pointwise decomposition of `exponentialShapeletPartialSum β κ N` into the $N + 1$ Erlang
stages $K_{m + 1}^{(N + 1, (N + 1)\beta)}$ for $\beta > 0$. -/
theorem exponentialShapeletPartialSum_eq_sum_erlangKernel {β : ℝ} (hβ : 0 < β) (κ : ℝ → ℝ)
    (N : ℕ) (τ : ℝ) :
    exponentialShapeletPartialSum β κ N τ =
      ∑ m : Fin (N + 1), shapeletStageWeight β (exponentialShapeletCoeff β κ) N m *
        erlangKernel (N + 1) ((N + 1 : ℝ) * β) (m.val + 1) τ := by
  rw [exponentialShapeletPartialSum_def,
    sum_shapeletStageWeight_mul_erlangKernel hβ (exponentialShapeletCoeff β κ) N τ]

end ShapeletSuperposition

section ShapeletKernelODE

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On any real normed space $E$, the distributed memory associated with
`exponentialShapeletPartialSum β κ N` of a continuous past-bounded trajectory $x$ decomposes into
the `shapeletStageWeight`-weighted sum of the Erlang stage memories
$\mathcal{M}_{K_{m + 1}^{(N + 1, (N + 1)\beta)}} x$. -/
theorem distributedMemory_exponentialShapeletPartialSum {β : ℝ} (hβ : 0 < β) (κ : ℝ → ℝ)
    (N : ℕ) {x : ℝ → E} (hx_cont : Continuous x) (hx_bdd : IsBoundedOnPast x) (t : ℝ) :
    distributedMemory (exponentialShapeletPartialSum β κ N) x t =
      ∑ m : Fin (N + 1), shapeletStageWeight β (exponentialShapeletCoeff β κ) N m •
        distributedMemory (erlangKernel (N + 1) ((N + 1 : ℝ) * β) (m.val + 1)) x t := by
  have hT_pos : 0 < (N + 1 : ℝ) * β := mul_pos (by positivity) hβ
  rw [distributedMemory_def]
  have hcongr : (∫ τ in Set.Ioi (0 : ℝ), exponentialShapeletPartialSum β κ N τ • x (t - τ)) =
      ∫ τ in Set.Ioi (0 : ℝ), ∑ m : Fin (N + 1),
        shapeletStageWeight β (exponentialShapeletCoeff β κ) N m •
          (erlangKernel (N + 1) ((N + 1 : ℝ) * β) (m.val + 1) τ • x (t - τ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    rw [exponentialShapeletPartialSum_eq_sum_erlangKernel hβ κ N τ, Finset.sum_smul]
    exact Finset.sum_congr rfl fun m _ ↦ mul_smul _ _ _
  rw [hcongr, integral_finsetSum Finset.univ fun m _ ↦
    (integrableOn_erlangKernel_smul_sub (Nat.succ_pos N) (Nat.succ_pos m.val) hT_pos
      hx_cont hx_bdd t).smul _]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [integral_smul, distributedMemory_def]

/-- Vector field on $(\mathrm{Fin}\,(N + 2) \to E)$ for the $(N + 2)$-component ODE system obtained
by converting an order-$N$ exponential shapelet kernel expansion at scale $\beta$ into an Erlang
linear chain of step relaxation time $\beta$. -/
noncomputable def shapeletTruncatedVectorField (β : ℝ) (c : ℕ → ℝ) (N : ℕ)
    (F : ℝ → E → E → E) (t : ℝ) (y : Fin (N + 2) → E) : Fin (N + 2) → E :=
  Fin.cases (F t (y 0) (∑ m : Fin (N + 1), shapeletStageWeight β c N m • y m.succ))
    (fun m ↦ β⁻¹ • (y m.castSucc - y m.succ))

theorem shapeletTruncatedVectorField_def (β : ℝ) (c : ℕ → ℝ) (N : ℕ)
    (F : ℝ → E → E → E) (t : ℝ) (y : Fin (N + 2) → E) :
    shapeletTruncatedVectorField β c N F t y =
      Fin.cases (F t (y 0) (∑ m : Fin (N + 1), shapeletStageWeight β c N m • y m.succ))
        (fun m ↦ β⁻¹ • (y m.castSucc - y m.succ)) := by rfl

@[simp, grind =]
theorem shapeletTruncatedVectorField_zero (β : ℝ) (c : ℕ → ℝ) (N : ℕ)
    (F : ℝ → E → E → E) (t : ℝ) (y : Fin (N + 2) → E) :
    shapeletTruncatedVectorField β c N F t y 0 =
      F t (y 0) (∑ m : Fin (N + 1), shapeletStageWeight β c N m • y m.succ) := by rfl

@[simp, grind =]
theorem shapeletTruncatedVectorField_succ (β : ℝ) (c : ℕ → ℝ) (N : ℕ)
    (F : ℝ → E → E → E) (t : ℝ) (y : Fin (N + 2) → E) (m : Fin (N + 1)) :
    shapeletTruncatedVectorField β c N F t y m.succ = β⁻¹ • (y m.castSucc - y m.succ) := by rfl

/-- Global classical solution predicate for the $(N + 2)$-component ODE system associated with an
order-$N$ exponential shapelet kernel expansion at scale $\beta$. -/
def IsShapeletKernelODESolution (β : ℝ) (c : ℕ → ℝ) (N : ℕ)
    (F : ℝ → E → E → E) (y : Fin (N + 2) → ℝ → E) : Prop :=
  ∀ j t, HasDerivAt (y j) (shapeletTruncatedVectorField β c N F t (fun k ↦ y k t) j) t

theorem isShapeletKernelODESolution_def (β : ℝ) (c : ℕ → ℝ) (N : ℕ)
    (F : ℝ → E → E → E) (y : Fin (N + 2) → ℝ → E) :
    IsShapeletKernelODESolution β c N F y =
      ∀ j t, HasDerivAt (y j) (shapeletTruncatedVectorField β c N F t (fun k ↦ y k t) j) t := by rfl

@[simp, grind =]
theorem isShapeletKernelODESolution_iff_hasDerivAt {β : ℝ} {c : ℕ → ℝ} {N : ℕ}
    {F : ℝ → E → E → E} {y : Fin (N + 2) → ℝ → E} :
    IsShapeletKernelODESolution β c N F y ↔
      ∀ j t, HasDerivAt (y j) (shapeletTruncatedVectorField β c N F t (fun k ↦ y k t) j) t :=
  Iff.rfl

end NormedSpace

section CompleteSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Bidirectional shapelet-to-ODE conversion theorem**: on a real Banach space $E$ with
$\beta > 0$ and past-bounded components $y_0, \dots, y_{N + 1}$, $y$ solves the $(N + 2)$-component
shapelet ODE system iff $y_0$ solves the distributed-delay DDE with truncated kernel
`exponentialShapeletPartialSum β κ N` and each auxiliary component $y_{m + 1}$ equals the Erlang
stage memory $\mathcal{M}_{K_{m + 1}^{(N + 1, (N + 1)\beta)}} y_0$. -/
theorem isShapeletKernelODESolution_iff {β : ℝ} (hβ : 0 < β) (κ : ℝ → ℝ) (N : ℕ)
    {F : ℝ → E → E → E} {y : Fin (N + 2) → ℝ → E}
    (hy_bdd : ∀ j : Fin (N + 2), IsBoundedOnPast (y j)) :
    IsShapeletKernelODESolution β (exponentialShapeletCoeff β κ) N F y ↔
      (∀ t : ℝ, HasDerivAt (y 0)
        (F t (y 0 t) (distributedMemory (exponentialShapeletPartialSum β κ N) (y 0) t)) t) ∧
      ∀ m : Fin (N + 1), ∀ t : ℝ,
        y m.succ t =
          distributedMemory (erlangKernel (N + 1) ((N + 1 : ℝ) * β) (m.val + 1)) (y 0) t := by
  have hN1_ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  have hT_pos : 0 < ((N + 1 : ℕ) : ℝ) * β := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos N)) hβ
  have hstep : (((N + 1 : ℕ) : ℝ) * β / ((N + 1 : ℕ) : ℝ))⁻¹ = β⁻¹ := by
    rw [mul_div_cancel_left₀ β hN1_ne]
  have hcast : ((N + 1 : ℕ) : ℝ) * β = (N + 1 : ℝ) * β := by rw [Nat.cast_add, Nat.cast_one]
  constructor
  · intro hsol
    have hy0_cont : Continuous (y 0) :=
      Differentiable.continuous fun t ↦ (hsol 0 t).differentiableAt
    have haux_ode : ∀ m : Fin (N + 1), ∀ t : ℝ,
        HasDerivAt (y m.succ)
          ((((N + 1 : ℕ) : ℝ) * β / ((N + 1 : ℕ) : ℝ))⁻¹ • (y m.castSucc t - y m.succ t)) t := by
      intro m t
      rw [hstep]
      exact hsol m.succ t
    have haux :=
      (forall_hasDerivAt_erlangChain_iff (Nat.succ_pos N) hT_pos hy0_cont hy_bdd).mp haux_ode
    simp_rw [hcast] at haux
    refine ⟨fun t ↦ ?_, haux⟩
    have h0 := hsol 0 t
    rw [shapeletTruncatedVectorField_zero] at h0
    have hmem : (∑ m : Fin (N + 1),
          shapeletStageWeight β (exponentialShapeletCoeff β κ) N m • y m.succ t) =
        distributedMemory (exponentialShapeletPartialSum β κ N) (y 0) t := by
      rw [distributedMemory_exponentialShapeletPartialSum hβ κ N hy0_cont (hy_bdd 0) t]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [haux m t]
    rwa [hmem] at h0
  · rintro ⟨hprim, haux⟩
    have hy0_cont : Continuous (y 0) :=
      Differentiable.continuous fun t ↦ (hprim t).differentiableAt
    have haux' : ∀ m : Fin (N + 1), ∀ t : ℝ,
        y m.succ t =
          distributedMemory (erlangKernel (N + 1) (((N + 1 : ℕ) : ℝ) * β) (m.val + 1)) (y 0) t := by
      simpa only [hcast] using haux
    have haux_ode :=
      (forall_hasDerivAt_erlangChain_iff (Nat.succ_pos N) hT_pos hy0_cont hy_bdd).mpr haux'
    intro j t
    refine Fin.cases ?_ (fun m ↦ ?_) j
    · rw [shapeletTruncatedVectorField_zero]
      have hmem : (∑ m : Fin (N + 1),
            shapeletStageWeight β (exponentialShapeletCoeff β κ) N m • y m.succ t) =
          distributedMemory (exponentialShapeletPartialSum β κ N) (y 0) t := by
        rw [distributedMemory_exponentialShapeletPartialSum hβ κ N hy0_cont (hy_bdd 0) t]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [haux m t]
      rw [hmem]
      exact hprim t
    · rw [shapeletTruncatedVectorField_succ, ← hstep]
      exact haux_ode m t

end CompleteSpace

end ShapeletKernelODE

/-! ### 3. Memory Convergence as $N \to \infty$ and Scale-Parameter Optimization -/

section ConvergenceAndOptimization

/-- **Exact finite-stage representation and $N \to \infty$ convergence of shapelet memory**: for
$\beta > 0$, a square-integrable kernel $\kappa \in L^2((0, \infty))$, and a continuous
past-bounded scalar trajectory $x : \mathbb{R} \to \mathbb{R}$ with
$\tau \mapsto x(t - \tau) \in L^2((0, \infty))$, the `shapeletStageWeight`-weighted linear
combination of the $N + 1$ Erlang stage memories equals
`distributedMemory (exponentialShapeletPartialSum β κ N) x t` for every $N$ and converges to
`distributedMemory κ x t` as $N \to \infty$. -/
theorem tendsto_shapeletStageMemory {β : ℝ} (hβ : 0 < β) {κ : ℝ → ℝ}
    (hκ : MemLp κ 2 (volume.restrict (Set.Ioi (0 : ℝ))))
    {x : ℝ → ℝ} (hx_cont : Continuous x) (hx_bdd : IsBoundedOnPast x) {t : ℝ}
    (hx_lp : MemLp (fun τ ↦ x (t - τ)) 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    (∀ N : ℕ, ∑ m : Fin (N + 1), shapeletStageWeight β (exponentialShapeletCoeff β κ) N m *
        distributedMemory (erlangKernel (N + 1) ((N + 1 : ℝ) * β) (m.val + 1)) x t =
      distributedMemory (exponentialShapeletPartialSum β κ N) x t) ∧
    Filter.Tendsto (fun N : ℕ ↦ ∑ m : Fin (N + 1),
        shapeletStageWeight β (exponentialShapeletCoeff β κ) N m *
          distributedMemory (erlangKernel (N + 1) ((N + 1 : ℝ) * β) (m.val + 1)) x t)
      Filter.atTop (nhds (distributedMemory κ x t)) := by
  have hrep : ∀ N : ℕ,
      ∑ m : Fin (N + 1), shapeletStageWeight β (exponentialShapeletCoeff β κ) N m *
          distributedMemory (erlangKernel (N + 1) ((N + 1 : ℝ) * β) (m.val + 1)) x t =
        distributedMemory (exponentialShapeletPartialSum β κ N) x t := fun N ↦ by
    simpa only [smul_eq_mul] using
      (distributedMemory_exponentialShapeletPartialSum hβ κ N hx_cont hx_bdd t).symm
  refine ⟨hrep, ?_⟩
  simp_rw [hrep, distributedMemory_def, smul_eq_mul]
  exact tendsto_integral_Ioi_exponentialShapeletPartialSum_mul hβ hκ hx_lp

/-- Closed-form mode-$1$ exponential shapelet coefficient of the exponential delay kernel
$\gamma_{1, 1/T}$ at an arbitrary positive scale $\beta > 0$:
$c_1(\gamma_{1, 1/T}; \beta) = \frac{\sqrt{2\beta}\, (T - \beta)}{(\beta + T)^2}$. -/
theorem exponentialShapeletCoeff_gammaPDFReal_one_one {β T : ℝ} (hβ : 0 < β) (hT : 0 < T) :
    exponentialShapeletCoeff β (ProbabilityTheory.gammaPDFReal 1 (1 / T)) 1 =
      Real.sqrt (2 * β) * (T - β) / (β + T) ^ 2 := by
  set S : ℝ := β * T / (β + T)
  have hsum_pos : 0 < β + T := add_pos hβ hT
  have hS_pos : 0 < S := div_pos (mul_pos hβ hT) hsum_pos
  have hβ_ne : β ≠ 0 := hβ.ne'
  have hT_ne : T ≠ 0 := hT.ne'
  have hS_ne : S ≠ 0 := hS_pos.ne'
  have hsum_ne : β + T ≠ 0 := hsum_pos.ne'
  rw [exponentialShapeletCoeff_def]
  have hcongr : (∫ t in Set.Ioi (0 : ℝ),
        exponentialShapelet β 1 t * ProbabilityTheory.gammaPDFReal 1 (1 / T) t) =
      ∫ t in Set.Ioi (0 : ℝ),
        (-(Real.sqrt (2 / β) * S / T)) * erlangKernel 1 S 1 t +
          (2 * Real.sqrt (2 / β) * S ^ 2 / (β * T)) * erlangKernel 1 S 2 t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 ≤ t := ht.out.le
    have hγ : ProbabilityTheory.gammaPDFReal 1 (1 / T) t = erlangKernel 1 T 1 t := by
      simpa only [Nat.cast_one] using (erlangKernel_eq_gammaPDFReal le_rfl le_rfl hT t).symm
    have herl2 : erlangKernel 1 S 2 t = 1 / S ^ 2 * t * Real.exp (-1 * t / S) := by
      rw [erlangKernel_of_nonneg ht0]; norm_num [Nat.factorial]
    rw [exponentialShapelet_one_index ht0, hγ, erlangKernel_one_of_nonneg ht0,
      erlangKernel_one_of_nonneg ht0, herl2]
    simp only [Nat.cast_one]
    have hexp_add : Real.exp (-t / β) * Real.exp (-1 * t / T) = Real.exp (-1 * t / S) := by
      rw [← Real.exp_add]; congr 1; dsimp only [S]; field_simp; ring
    calc
      -Real.sqrt (2 / β) * Real.exp (-t / β) * (1 - 2 * t / β) *
            (1 / T * Real.exp (-1 * t / T))
          = -Real.sqrt (2 / β) / T * (1 - 2 * t / β) *
              (Real.exp (-t / β) * Real.exp (-1 * t / T)) := by ring
      _ = -Real.sqrt (2 / β) / T * (1 - 2 * t / β) * Real.exp (-1 * t / S) := by rw [hexp_add]
      _ = -(Real.sqrt (2 / β) * S / T) * (1 / S * Real.exp (-1 * t / S)) +
            2 * Real.sqrt (2 / β) * S ^ 2 / (β * T) *
              (1 / S ^ 2 * t * Real.exp (-1 * t / S)) := by field_simp; ring
  rw [hcongr, integral_add
      ((integrableOn_erlangKernel_Ioi le_rfl le_rfl hS_pos).const_mul _)
      ((integrableOn_erlangKernel_Ioi le_rfl (by omega) hS_pos).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_Ioi_erlangKernel le_rfl le_rfl hS_pos,
    integral_Ioi_erlangKernel le_rfl (by omega) hS_pos, mul_one, mul_one]
  have hsqrt : Real.sqrt (2 * β) = Real.sqrt (2 / β) * β := by
    have hsq : 2 * β = 2 / β * β ^ 2 := by field_simp
    rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq hβ.le]
  rw [hsqrt]
  dsimp only [S]
  field_simp
  ring

/-- **Scale-parameter optimization characterization (mode $1$)**: for $\beta > 0$ and $T > 0$,
the mode-$1$ shapelet coefficient $c_1(\gamma_{1, 1/T}; \beta)$ vanishes if and only if the
shapelet scale matches the delay time ($\beta = T$). -/
theorem exponentialShapeletCoeff_gammaPDFReal_one_one_eq_zero_iff {β T : ℝ}
    (hβ : 0 < β) (hT : 0 < T) :
    exponentialShapeletCoeff β (ProbabilityTheory.gammaPDFReal 1 (1 / T)) 1 = 0 ↔ β = T := by
  rw [exponentialShapeletCoeff_gammaPDFReal_one_one hβ hT,
    div_eq_zero_iff, mul_eq_zero]
  have hsqrt_ne : Real.sqrt (2 * β) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hdenom_ne : (β + T) ^ 2 ≠ 0 := pow_ne_zero 2 (add_pos hβ hT).ne'
  constructor
  · rintro ((h | h) | h)
    · exact absurd h hsqrt_ne
    · linarith
    · exact absurd h hdenom_ne
  · rintro rfl
    exact Or.inl (Or.inr (sub_self β))

/-- **Global scale-parameter sparsity optimality**: for $\beta > 0$ and $T > 0$, all higher
exponential shapelet coefficients $c_{n + 1}(\gamma_{1, 1/T}; \beta)$ ($n \ge 0$) vanish
simultaneously if and only if $\beta = T$. -/
theorem forall_exponentialShapeletCoeff_gammaPDFReal_one_succ_eq_zero_iff {β T : ℝ}
    (hβ : 0 < β) (hT : 0 < T) :
    (∀ n : ℕ, exponentialShapeletCoeff β (ProbabilityTheory.gammaPDFReal 1 (1 / T)) (n + 1) = 0) ↔
      β = T := by
  constructor
  · intro hall
    exact (exponentialShapeletCoeff_gammaPDFReal_one_one_eq_zero_iff hβ hT).mp (hall 0)
  · rintro rfl n
    exact exponentialShapeletCoeff_gammaPDFReal_one_succ hT n

end ConvergenceAndOptimization

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuity

/-- **Joint intended-domain non-vacuity witness**: exhibits
1. a non-degenerate two-delay convex mixture ($\kappa = [1/3, 2/3]$, $T = [1, 2]$, $N = [2, 3]$,
   $6$ coupled state variables) satisfying `IsTimeDelayKernel` and converging along $N_{k, j} =
   k + N_j$ to `discreteMultiDelayHistory` on the smooth non-constant trajectory
   $x(s) = \mathrm{e}^{-|s|}$;
2. the continuous square-integrable delay kernel $\gamma_{1, 1}$ with mismatched shapelet scale
   $\beta = 2 \ne 1$ ($c_1 \ne 0$) whose finite-stage Erlang memory sum converges to
   $\mathcal{M}_{\gamma_{1, 1}} x(0) = 1 / 2$ as $N \to \infty$; and
3. an explicit non-constant oscillatory global solution
   $y(t) = (\sin t,\, \frac{1}{2}(\sin t - \cos t))$ of `IsShapeletKernelODESolution` for the
   autonomous feedback law $F(t, u, h) = u - 2 h$ with past-bounded components. -/
theorem genericDelays_nonvacuity_witness :
    let κ_disc : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let T_disc : Fin 2 → ℝ := ![1, 2]
    let N_disc : Fin 2 → ℕ := ![2, 3]
    let x_exp : ℝ → ℝ := fun s ↦ Real.exp (-|s|)
    let y_osc : Fin 2 → ℝ → ℝ :=
      Fin.cases Real.sin (fun _ t ↦ (Real.sin t - Real.cos t) / 2)
    IsTimeDelayKernel (multiErlangMixtureKernel κ_disc T_disc N_disc) ∧
      Fintype.card (Unit ⊕ Σ j : Fin 2, Fin (N_disc j)) = 6 ∧
      x_exp 0 ≠ x_exp 1 ∧
      Filter.Tendsto
        (fun k : ℕ ↦ distributedMemory
          (multiErlangMixtureKernel κ_disc T_disc (fun j ↦ k + N_disc j)) x_exp 0)
        Filter.atTop (nhds (discreteMultiDelayHistory κ_disc T_disc x_exp 0)) ∧
      exponentialShapeletCoeff 2 (ProbabilityTheory.gammaPDFReal 1 (1 / 1)) 1 ≠ 0 ∧
      Filter.Tendsto (fun N : ℕ ↦ ∑ m : Fin (N + 1),
          shapeletStageWeight 2 (exponentialShapeletCoeff 2 (ProbabilityTheory.gammaPDFReal 1 1))
            N m *
          distributedMemory (erlangKernel (N + 1) ((N + 1 : ℝ) * 2) (m.val + 1)) x_exp 0)
        Filter.atTop (nhds (1 / 2 : ℝ)) ∧
      (∀ j : Fin 2, IsBoundedOnPast (y_osc j)) ∧
      IsShapeletKernelODESolution 1
        (exponentialShapeletCoeff 1 (ProbabilityTheory.gammaPDFReal 1 1)) 0
        (fun _ u h ↦ u - 2 * h) y_osc := by
  intro κ_disc T_disc N_disc x_exp y_osc
  have hκ_nonneg : ∀ j : Fin 2, 0 ≤ κ_disc j := by
    intro j; fin_cases j <;> simp [κ_disc]; norm_num
  have hκ_sum : ∑ j : Fin 2, κ_disc j = 1 := by
    simp [Fin.sum_univ_two, κ_disc]; norm_num
  have hT_pos : ∀ j : Fin 2, 0 < T_disc j := by
    intro j; fin_cases j <;> simp [T_disc]
  have hN_one : ∀ j : Fin 2, 1 ≤ N_disc j := by
    intro j; fin_cases j <;> simp [N_disc]
  have hmix_tdk : IsTimeDelayKernel (multiErlangMixtureKernel κ_disc T_disc N_disc) :=
    isTimeDelayKernel_multiErlangMixtureKernel hκ_nonneg hκ_sum hT_pos hN_one
  have hcard : Fintype.card (Unit ⊕ Σ j : Fin 2, Fin (N_disc j)) = 6 := by
    rw [card_multiKernelSeriesIndex]
    simp [Fin.sum_univ_two, N_disc]
  have hx_nonconst : x_exp 0 ≠ x_exp 1 := by
    dsimp only [x_exp]
    rw [abs_zero, neg_zero, Real.exp_zero, abs_one]
    exact (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)).ne'
  have hx_cont : Continuous x_exp := by dsimp only [x_exp]; fun_prop
  have hx_bdd : IsBoundedOnPast x_exp :=
    IsBoundedOnPast.of_bounded ⟨1, fun s ↦ by
      dsimp only [x_exp]
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg s))⟩
  have hNseq_lim : ∀ j : Fin 2, Filter.Tendsto (fun k : ℕ ↦ k + N_disc j)
      Filter.atTop Filter.atTop :=
    fun j ↦ tendsto_add_atTop_nat (N_disc j)
  have hmix_lim :=
    tendsto_distributedMemory_multiErlangMixtureKernel κ_disc hT_pos hx_cont hx_bdd hNseq_lim 0
  have hc1_ne : exponentialShapeletCoeff 2 (ProbabilityTheory.gammaPDFReal 1 (1 / 1)) 1 ≠ 0 :=
    (exponentialShapeletCoeff_gammaPDFReal_one_one_eq_zero_iff two_pos one_pos).not.mpr
      (by norm_num)
  have h1_pos : (0 : ℝ) < 1 := one_pos
  have hγ_eq_erl : ProbabilityTheory.gammaPDFReal 1 1 = erlangKernel 1 1 1 := by
    ext τ
    simpa only [Nat.cast_one, div_one] using
      (erlangKernel_eq_gammaPDFReal le_rfl le_rfl h1_pos τ).symm
  have hγ_lp : MemLp (ProbabilityTheory.gammaPDFReal 1 1) 2 (volume.restrict (Set.Ioi 0)) := by
    simpa only [div_one] using memLp_gammaPDFReal_one_Ioi h1_pos
  have hx_ae : (fun τ : ℝ ↦ x_exp (0 - τ)) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      ProbabilityTheory.gammaPDFReal 1 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    dsimp only [x_exp]
    rw [zero_sub, abs_neg, abs_of_pos hτ, hγ_eq_erl, erlangKernel_one_of_nonneg hτ.le]
    ring_nf
  have hx_lp : MemLp (fun τ ↦ x_exp (0 - τ)) 2 (volume.restrict (Set.Ioi 0)) :=
    hγ_lp.ae_eq hx_ae.symm
  have hmem_half : distributedMemory (ProbabilityTheory.gammaPDFReal 1 1) x_exp 0 = 1 / 2 := by
    rw [distributedMemory_real_eq]
    have hsq : (∫ τ in Set.Ioi (0 : ℝ), x_exp (0 - τ) * ProbabilityTheory.gammaPDFReal 1 1 τ) =
        ∫ τ in Set.Ioi (0 : ℝ), ProbabilityTheory.gammaPDFReal 1 (1 / 1) τ ^ 2 :=
      integral_congr_ae (hx_ae.mono fun τ hτ ↦ by dsimp only at hτ ⊢; rw [hτ, div_one, sq])
    rw [hsq, integral_Ioi_sq_gammaPDFReal_one h1_pos, mul_one]
  have hshape_lim :=
    (tendsto_shapeletStageMemory two_pos hγ_lp hx_cont hx_bdd hx_lp).2
  rw [hmem_half] at hshape_lim
  have hy_bdd : ∀ j : Fin 2, IsBoundedOnPast (y_osc j) := by
    refine Fin.cases ?_ (fun _ ↦ ?_)
    · exact IsBoundedOnPast.of_bounded ⟨1, fun s ↦ by
        rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one s⟩
    · exact IsBoundedOnPast.of_bounded ⟨1, fun s ↦ by
        dsimp only [y_osc]
        simp only [Fin.cases_succ]
        rw [Real.norm_eq_abs, abs_div, Nat.abs_ofNat]
        have h1 := Real.abs_sin_le_one s
        have h2 := Real.abs_cos_le_one s
        have h3 := abs_sub (Real.sin s) (Real.cos s)
        linarith⟩
  have hw0 : shapeletStageWeight 1
      (exponentialShapeletCoeff 1 (ProbabilityTheory.gammaPDFReal 1 1)) 0 0 = 1 := by
    rw [shapeletStageWeight_def]
    simp only [Fin.val_zero, Finset.Icc_self, Finset.sum_singleton, pow_zero, Nat.choose_self,
      Nat.cast_one, mul_one, one_mul]
    have hc0 := exponentialShapeletCoeff_gammaPDFReal_one_zero h1_pos
    rw [div_one, mul_one] at hc0
    rw [hc0]
    have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp
  have hy_sol : IsShapeletKernelODESolution 1
      (exponentialShapeletCoeff 1 (ProbabilityTheory.gammaPDFReal 1 1)) 0
      (fun _ u h ↦ u - 2 * h) y_osc := by
    intro j t
    refine Fin.cases ?_ (fun m ↦ ?_) j
    · rw [shapeletTruncatedVectorField_zero, Fin.sum_univ_one, hw0, one_smul]
      dsimp only [y_osc]
      simp only [Fin.cases_zero, Fin.cases_succ]
      exact (Real.hasDerivAt_sin t).congr_deriv (by ring)
    · rw [Fin.eq_zero m, shapeletTruncatedVectorField_succ, inv_one, one_smul]
      dsimp only [y_osc]
      have hcast0 : (0 : Fin 1).castSucc = 0 := rfl
      rw [hcast0, Fin.cases_zero, Fin.cases_succ]
      exact (((Real.hasDerivAt_sin t).sub (Real.hasDerivAt_cos t)).div_const 2).congr_deriv
        (by ring)
  exact ⟨hmix_tdk, hcard, hx_nonconst, hmix_lim, hc1_ne, hshape_lim, hy_bdd, hy_sol⟩

end NonVacuity

end Papers.arxiv_2303_14815
