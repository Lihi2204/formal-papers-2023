module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clara Leparoux, Riccardo Bonalli, Bruno
   Hérissé, Frédéric Jean, "Statistical Linearization for Robust Motion Planning",
   arXiv:2303.01288 (v1), https://arxiv.org/abs/2303.01288. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01288.Formulation

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import Mathlib.Analysis.Matrix.PosDef

/-!
# Statistical Linearization, Quadratic Costs, Decoupling, and Affine-Linear Exactness

This module formalizes under standard Lean axioms the statistical linearization surrogate
problem, decoupling properties, quadratic cost decompositions, exactness for affine-linear
stochastic dynamics, and a two-dimensional multi-Brownian witness from Section 2
(`\label{se:robustMP}`) of `arXiv:2303.01288v1`:

1. **Statistical linearization & decoupling**:
   Covariance drift `statLinCovDrift` (symmetric when `P` is symmetric), trajectory predicate
   `IsStatLinTrajectory`, decoupling of the mean ODE (`IsStatLinTrajectory.isDetTrajectory`), and
   `L¹`-Lipschitz uniqueness / identification with deterministic trajectories
   (`IsStatLinTrajectory.eqOn_mean_of_ae_lipschitz`, `IsStatLinTrajectory.eqOn_detTrajectory`,
   Remark 1).
2. **Quadratic state costs & exact cost identities**:
   Non-homogeneous quadratic terminal and running cost predicates `IsQuadraticStateCost` and
   `IsQuadraticRunningCost` (Assumption `(H)`), expectation decomposition of deterministic cost
   `expected_detCost_eq_of_quadratic`, and stochastic robust cost identity
   `stochRobustCost_eq_of_quadratic`.
3. **Statistical linearization optimal control & affine-linear exactness**:
   Surrogate cost `statLinCost`, feasibility `IsStatLinFeasible`, optimality `IsStatLinOptimal`,
   exact trajectory and cost matching for affine-linear drift with state-independent dispersion
   (`isStatLinTrajectory_trueMean_trueCov_of_affine`, `stochRobustCost_eq_statLinCost_of_affine`),
   and a concrete witness `exists_affine_statLin_exact_fin_two` on `MultiWienerSpace (Fin 2)`.

## Main declarations

* `Papers.«arxiv-2303.01288».statLinCovDrift`, `Papers.«arxiv-2303.01288».IsStatLinTrajectory`,
  `Papers.«arxiv-2303.01288».IsQuadraticStateCost`,
  `Papers.«arxiv-2303.01288».IsQuadraticRunningCost`,
  `Papers.«arxiv-2303.01288».expected_detCost_eq_of_quadratic`,
  `Papers.«arxiv-2303.01288».stochRobustCost_eq_of_quadratic`,
  `Papers.«arxiv-2303.01288».statLinCost`, `Papers.«arxiv-2303.01288».IsStatLinFeasible`,
  `Papers.«arxiv-2303.01288».IsStatLinOptimal`,
  `Papers.«arxiv-2303.01288».isStatLinTrajectory_trueMean_trueCov_of_affine`,
  `Papers.«arxiv-2303.01288».stochRobustCost_eq_statLinCost_of_affine`,
  `Papers.«arxiv-2303.01288».exists_affine_statLin_exact_fin_two`

## Source correspondence

`arXiv:2303.01288v1`, Section 2 (`Introduction.tex`,
`\label{se:robustMP}`):
* Assumption `(H)`, Equations (90) & (94), Problem 3 (`\label{pb:stat_lin}`, `\label{eq:syslin}`),
  and Remark 1: `statLinCovDrift`, `IsStatLinTrajectory`, `IsStatLinTrajectory.isDetTrajectory`,
  `IsStatLinTrajectory.eqOn_mean_of_ae_lipschitz`, `IsStatLinTrajectory.eqOn_detTrajectory`,
  `IsQuadraticStateCost`, `IsQuadraticRunningCost`, `expected_detCost_eq_of_quadratic`,
  `stochRobustCost_eq_of_quadratic`, `statLinCost`, `IsStatLinFeasible`, `IsStatLinOptimal`,
  `isStatLinTrajectory_trueMean_trueCov_of_affine`, `stochRobustCost_eq_statLinCost_of_affine`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2303_01288

/-! ### 1. Private Measure and Matrix Integral Helpers -/

private lemma setIntegral_Ioc_coe_nnvolume {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, g (s : ℝ) ∂nnvolume = ∫ r in (0 : ℝ)..(t : ℝ), g r := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc 0 t := by
    ext s; simp [Set.mem_Ioc]
  rw [intervalIntegral.integral_of_le t.coe_nonneg, ← hpre,
    ← NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map g (Set.Ioc 0 (t : ℝ)),
    map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr fun r (hr : r ∈ Set.Ioc (0 : ℝ) (t : ℝ)) ↦ hr.1.le]

private lemma integrableOn_Icc_iff_integrable_timeMeasure {E : Type*}
    [NormedAddCommGroup E] {g : ℝ → E} (T : ℝ≥0) :
    IntegrableOn g (Set.Icc (0 : ℝ) (T : ℝ)) volume ↔
      Integrable (fun s : ℝ≥0 ↦ g (s : ℝ)) (timeMeasure T) := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (T : ℝ) = Set.Ioc 0 T := by
    ext s; simp [Set.mem_Ioc]
  have hmap : (nnvolume.map ((↑) : ℝ≥0 → ℝ)).restrict (Set.Ioc (0 : ℝ) (T : ℝ)) =
      volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)) := by
    rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr fun r (hr : r ∈ Set.Ioc (0 : ℝ) (T : ℝ)) ↦ hr.1.le]
  rw [IntegrableOn, ← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← hmap, ← IntegrableOn,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integrableOn_map_iff,
    IntegrableOn, hpre, ← timeMeasure_eq_nnvolume_restrict, Function.comp_def]

private def euclideanCoordCLM {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearEquiv.toContinuousLinearMap

private lemma euclideanCoordCLM_apply {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanCoordCLM i x = x.ofLp i := rfl

private lemma abs_ofLp_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x.ofLp i| ≤ ‖x‖ := by
  have hsq : (x.ofLp i) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [Real.norm_eq_abs, sq_abs] using
      Finset.single_le_sum (f := fun j : Fin n ↦ (x.ofLp j) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

private lemma integrable_euclidean_iff {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {n : ℕ} {f : α → EuclideanSpace ℝ (Fin n)} :
    Integrable f μ ↔ ∀ i : Fin n, Integrable (fun x ↦ (f x).ofLp i) μ := by
  constructor
  · intro hf i
    exact (euclideanCoordCLM i).integrable_comp hf
  · intro hf
    have hrew : f = fun x ↦ ∑ i : Fin n, (f x).ofLp i • EuclideanSpace.single i 1 := by
      ext x j
      simp [PiLp.ofLp_single, Pi.single_apply]
    rw [hrew]
    exact integrable_finsetSum Finset.univ fun i _ ↦ (hf i).smul_const _


private lemma abs_apply_le_l2_opNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    |M i j| ≤ ‖M‖ := by
  let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
  have hej : ‖ej‖ ≤ 1 := by
    rw [PiLp.norm_single]; norm_num
  have hmul : ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (M *ᵥ ej.ofLp)‖ ≤ ‖M‖ * ‖ej‖ :=
    M.l2_opNorm_mulVec ej
  have hcoord : |M i j| ≤ ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (M *ᵥ ej.ofLp)‖ := by
    have h1 := abs_ofLp_le_norm ((EuclideanSpace.equiv (Fin m) ℝ).symm (M *ᵥ ej.ofLp)) i
    simpa [ej, PiLp.ofLp_single, Matrix.mulVec_single_one] using h1
  exact hcoord.trans (hmul.trans (mul_le_of_le_one_right (norm_nonneg M) hej))

private def matrixEntryCLM {m n : ℕ} (i : Fin m) (j : Fin n) :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun M ↦ by
      change |M i j| ≤ 1 * ‖M‖
      rw [one_mul]
      exact abs_apply_le_l2_opNorm M i j)

private lemma matrixEntryCLM_apply {m n : ℕ} (i : Fin m) (j : Fin n)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    matrixEntryCLM i j M = M i j := rfl


private lemma integrable_matrix_iff {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {m n : ℕ} {F : α → Matrix (Fin m) (Fin n) ℝ} :
    Integrable F μ ↔ ∀ i : Fin m, ∀ j : Fin n, Integrable (fun x ↦ F x i j) μ := by
  constructor
  · intro hF i j
    exact (matrixEntryCLM i j).integrable_comp hF
  · intro hF
    have hrew : F = fun x ↦ ∑ i : Fin m, ∑ j : Fin n,
        F x i j • Matrix.single i j (1 : ℝ) := by
      ext x r c
      conv_lhs => rw [Matrix.matrix_eq_sum_single (F x)]
      simp
    rw [hrew]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hF i j).smul_const _

private lemma matrix_intervalIntegral_apply {m n : ℕ}
    {F : ℝ → Matrix (Fin m) (Fin n) ℝ} {a b : ℝ}
    (hF : IntervalIntegrable F volume a b) (i : Fin m) (j : Fin n) :
    (∫ s in a..b, F s) i j = ∫ s in a..b, F s i j := by
  simpa only [matrixEntryCLM_apply] using
    ((matrixEntryCLM i j).intervalIntegral_comp_comm hF).symm

/-! ### 5. Statistical Linearization, Decoupling, Quadratic Costs, and Affine-Linear Exactness -/

/-- Right-hand side of the statistical linearization covariance differential equation:
$D_x f(m, u) P + P D_x f(m, u)^\top + g(m, u) g(m, u)^\top$. -/
def statLinCovDrift {n k d : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ)
    (m : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin k)) : Matrix (Fin n) (Fin n) ℝ :=
  spatialJacobian f m u * P + P * (spatialJacobian f m u)ᵀ + g m u * (g m u)ᵀ

/-- Definitional unfolding of `statLinCovDrift`. -/
theorem statLinCovDrift_def {n k d : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ)
    (m : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin k)) :
    statLinCovDrift f g m P u =
      spatialJacobian f m u * P + P * (spatialJacobian f m u)ᵀ + g m u * (g m u)ᵀ := rfl

/-- Characterization of `statLinCovDrift`. -/
@[simp, grind =]
theorem statLinCovDrift_apply {n k d : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ)
    (m : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin k)) :
    statLinCovDrift f g m P u =
      spatialJacobian f m u * P + P * (spatialJacobian f m u)ᵀ + g m u * (g m u)ᵀ := rfl

/-- Symmetry of `statLinCovDrift f g m P u` whenever `P` is symmetric. -/
theorem isSymm_statLinCovDrift {n k d : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ)
    (m : EuclideanSpace ℝ (Fin n)) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    (u : EuclideanSpace ℝ (Fin k)) :
    (statLinCovDrift f g m P u).IsSymm := by
  rw [statLinCovDrift_def]
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hp : ∀ r c, P r c = P c r := fun r c ↦ (hP.apply r c).symm
  have h1 : (∑ x : Fin n, spatialJacobian f m u i x * P x j) +
      (∑ x : Fin n, P i x * spatialJacobian f m u j x) =
      (∑ x : Fin n, spatialJacobian f m u j x * P x i) +
      (∑ x : Fin n, P j x * spatialJacobian f m u i x) := by
    rw [add_comm (∑ x : Fin n, spatialJacobian f m u j x * P x i)]
    congr 1
    · exact Finset.sum_congr rfl fun x _ ↦ by rw [hp x j, mul_comm]
    · exact Finset.sum_congr rfl fun x _ ↦ by rw [hp i x, mul_comm]
  have h2 : ∑ x : Fin d, g m u i x * g m u j x = ∑ x : Fin d, g m u j x * g m u i x :=
    Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  linarith

/-- Statistical linearization trajectory predicate for `(m, P)` on `[0, tf]` starting from
`(m₀, P₀)` under open-loop control `u`:
$$\dot{m} = f(m, u), \quad
\dot{P} = D_x f(m, u) P + P D_x f(m, u)^\top + g(m, u) g(m, u)^\top.$$ -/
def IsStatLinTrajectory {n k d : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin k)) (tf : ℝ)
    (m₀ : EuclideanSpace ℝ (Fin n)) (P₀ : Matrix (Fin n) (Fin n) ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin n)) (P : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsDetTrajectory f u tf m₀ m ∧
    ContinuousOn P (Set.Icc 0 tf) ∧
    IntegrableOn (fun s ↦ statLinCovDrift f g (m s) (P s) (u s)) (Set.Icc 0 tf) volume ∧
    ∀ t ∈ Set.Icc 0 tf, P t = P₀ + ∫ s in (0 : ℝ)..t, statLinCovDrift f g (m s) (P s) (u s)

/-- Definitional unfolding of `IsStatLinTrajectory`. -/
theorem isStatLinTrajectory_def {n k d : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin k)) (tf : ℝ)
    (m₀ : EuclideanSpace ℝ (Fin n)) (P₀ : Matrix (Fin n) (Fin n) ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin n)) (P : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsStatLinTrajectory f g u tf m₀ P₀ m P =
      (IsDetTrajectory f u tf m₀ m ∧
        ContinuousOn P (Set.Icc 0 tf) ∧
        IntegrableOn (fun s ↦ statLinCovDrift f g (m s) (P s) (u s)) (Set.Icc 0 tf) volume ∧
        ∀ t ∈ Set.Icc 0 tf,
          P t = P₀ + ∫ s in (0 : ℝ)..t, statLinCovDrift f g (m s) (P s) (u s)) := rfl

/-- Characterization of `IsStatLinTrajectory`. -/
@[simp, grind =]
theorem isStatLinTrajectory_iff {n k d : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ}
    {m₀ : EuclideanSpace ℝ (Fin n)} {P₀ : Matrix (Fin n) (Fin n) ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin n)} {P : ℝ → Matrix (Fin n) (Fin n) ℝ} :
    IsStatLinTrajectory f g u tf m₀ P₀ m P ↔
      IsDetTrajectory f u tf m₀ m ∧
        ContinuousOn P (Set.Icc 0 tf) ∧
        IntegrableOn (fun s ↦ statLinCovDrift f g (m s) (P s) (u s)) (Set.Icc 0 tf) volume ∧
        ∀ t ∈ Set.Icc 0 tf,
          P t = P₀ + ∫ s in (0 : ℝ)..t, statLinCovDrift f g (m s) (P s) (u s) := Iff.rfl

/-- **Remark 1 (decoupling & correspondence with deterministic trajectories)**:
the mean trajectory `m` of any `IsStatLinTrajectory` solves the deterministic ODE
`IsDetTrajectory f u tf m₀ m`, completely decoupled from `P`, `P₀`, and `g`. -/
theorem IsStatLinTrajectory.isDetTrajectory {n k d : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ}
    {m₀ : EuclideanSpace ℝ (Fin n)} {P₀ : Matrix (Fin n) (Fin n) ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin n)} {P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (h : IsStatLinTrajectory f g u tf m₀ P₀ m P) :
    IsDetTrajectory f u tf m₀ m := h.1

/-- **Remark 1 (covariance-independence uniqueness of the mean trajectory)**:
for two statistical linearizations `(m₁, P₁)` and `(m₂, P₂)` with the same `(f, u, tf, m₀)` and
potentially different dispersions `g₁, g₂` and initial covariances `P₀₁, P₀₂`, if `f` satisfies an
`L¹` spatial Lipschitz condition along `u`, then `m₁ = m₂` on `[0, tf]`. -/
theorem IsStatLinTrajectory.eqOn_mean_of_ae_lipschitz {n k d₁ d₂ : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d₁) ℝ}
    {g₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d₂) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ} (htf : 0 ≤ tf)
    {m₀ : EuclideanSpace ℝ (Fin n)}
    {P₀₁ P₀₂ : Matrix (Fin n) (Fin n) ℝ}
    {m₁ m₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    {P₁ P₂ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (h₁ : IsStatLinTrajectory f g₁ u tf m₀ P₀₁ m₁ P₁)
    (h₂ : IsStatLinTrajectory f g₂ u tf m₀ P₀₂ m₂ P₂)
    {L : ℝ → ℝ} (hL_int : IntegrableOn L (Set.Icc 0 tf) volume)
    (hlip : ∀ᵐ s ∂volume.restrict (Set.Icc 0 tf),
      ‖f (m₁ s) (u s) - f (m₂ s) (u s)‖ ≤ L s * ‖m₁ s - m₂ s‖) :
    Set.EqOn m₁ m₂ (Set.Icc 0 tf) :=
  h₁.isDetTrajectory.eqOn_of_ae_lipschitz htf h₂.isDetTrajectory hL_int hlip

/-- **Remark 1 (identification with deterministic planned trajectory)**:
when `f` satisfies an `L¹` Lipschitz condition, the mean component `m` of any statistical
linearization trajectory starting at `m₀` coincides on `[0, tf]` with any deterministic trajectory
`x` starting at `m₀` under the same control `u`. -/
theorem IsStatLinTrajectory.eqOn_detTrajectory {n k d : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ} (htf : 0 ≤ tf)
    {m₀ : EuclideanSpace ℝ (Fin n)} {P₀ : Matrix (Fin n) (Fin n) ℝ}
    {m x : ℝ → EuclideanSpace ℝ (Fin n)} {P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hm : IsStatLinTrajectory f g u tf m₀ P₀ m P)
    (hx : IsDetTrajectory f u tf m₀ x)
    {L : ℝ → ℝ} (hL_int : IntegrableOn L (Set.Icc 0 tf) volume)
    (hlip : ∀ᵐ s ∂volume.restrict (Set.Icc 0 tf),
      ‖f (m s) (u s) - f (x s) (u s)‖ ≤ L s * ‖m s - x s‖) :
    Set.EqOn m x (Set.Icc 0 tf) :=
  hm.isDetTrajectory.eqOn_of_ae_lipschitz htf hx hL_int hlip

/-- Continuous covariance curve projection of `IsStatLinTrajectory`. -/
theorem IsStatLinTrajectory.continuousOn_cov {n k d : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ}
    {m₀ : EuclideanSpace ℝ (Fin n)} {P₀ : Matrix (Fin n) (Fin n) ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin n)} {P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (h : IsStatLinTrajectory f g u tf m₀ P₀ m P) :
    ContinuousOn P (Set.Icc 0 tf) := h.2.1

/-- Integral evolution equation for `P` from `IsStatLinTrajectory`. -/
theorem IsStatLinTrajectory.cov_eq {n k d : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ}
    {m₀ : EuclideanSpace ℝ (Fin n)} {P₀ : Matrix (Fin n) (Fin n) ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin n)} {P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (h : IsStatLinTrajectory f g u tf m₀ P₀ m P) {t : ℝ} (ht : t ∈ Set.Icc 0 tf) :
    P t = P₀ + ∫ s in (0 : ℝ)..t, statLinCovDrift f g (m s) (P s) (u s) := h.2.2.2 t ht

/-- Assumption `(H)` for the terminal state cost `ψ`: `ψ` is a non-homogeneous quadratic function
$\psi(x) = x^\top Q_\psi x + \langle b, x \rangle + c$ with symmetric quadratic matrix $Q_\psi$. -/
def IsQuadraticStateCost {n : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (Qψ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Qψ.IsSymm ∧ ∃ (b : EuclideanSpace ℝ (Fin n)) (c : ℝ),
    ∀ x : EuclideanSpace ℝ (Fin n), ψ x = x.ofLp ⬝ᵥ (Qψ *ᵥ x.ofLp) + inner ℝ b x + c

/-- Definitional unfolding of `IsQuadraticStateCost`. -/
theorem isQuadraticStateCost_def {n : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (Qψ : Matrix (Fin n) (Fin n) ℝ) :
    IsQuadraticStateCost ψ Qψ =
      (Qψ.IsSymm ∧ ∃ (b : EuclideanSpace ℝ (Fin n)) (c : ℝ),
        ∀ x : EuclideanSpace ℝ (Fin n),
          ψ x = x.ofLp ⬝ᵥ (Qψ *ᵥ x.ofLp) + inner ℝ b x + c) := rfl

/-- Characterization of `IsQuadraticStateCost`. -/
@[simp, grind =]
theorem isQuadraticStateCost_iff {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {Qψ : Matrix (Fin n) (Fin n) ℝ} :
    IsQuadraticStateCost ψ Qψ ↔
      Qψ.IsSymm ∧ ∃ (b : EuclideanSpace ℝ (Fin n)) (c : ℝ),
        ∀ x : EuclideanSpace ℝ (Fin n),
          ψ x = x.ofLp ⬝ᵥ (Qψ *ᵥ x.ofLp) + inner ℝ b x + c := Iff.rfl

/-- Assumption `(H)` for the running cost `L`: for every control `u`, $x \mapsto L(x, u)$ is a
non-homogeneous quadratic function $x^\top Q_L(u) x + \langle b_L(u), x \rangle + c_L(u)$ with
symmetric quadratic matrix $Q_L(u)$. -/
def IsQuadraticRunningCost {n k : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (QL : EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ u : EuclideanSpace ℝ (Fin k), (QL u).IsSymm) ∧
    ∃ (bL : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
      (cL : EuclideanSpace ℝ (Fin k) → ℝ),
      ∀ x u, L x u = x.ofLp ⬝ᵥ (QL u *ᵥ x.ofLp) + inner ℝ (bL u) x + cL u

/-- Definitional unfolding of `IsQuadraticRunningCost`. -/
theorem isQuadraticRunningCost_def {n k : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (QL : EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin n) ℝ) :
    IsQuadraticRunningCost L QL =
      ((∀ u : EuclideanSpace ℝ (Fin k), (QL u).IsSymm) ∧
        ∃ (bL : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
          (cL : EuclideanSpace ℝ (Fin k) → ℝ),
          ∀ x u, L x u = x.ofLp ⬝ᵥ (QL u *ᵥ x.ofLp) + inner ℝ (bL u) x + cL u) := rfl

/-- Characterization of `IsQuadraticRunningCost`. -/
@[simp, grind =]
theorem isQuadraticRunningCost_iff {n k : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {QL : EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin n) ℝ} :
    IsQuadraticRunningCost L QL ↔
      (∀ u : EuclideanSpace ℝ (Fin k), (QL u).IsSymm) ∧
        ∃ (bL : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
          (cL : EuclideanSpace ℝ (Fin k) → ℝ),
          ∀ x u, L x u = x.ofLp ⬝ᵥ (QL u *ᵥ x.ofLp) + inner ℝ (bL u) x + cL u := Iff.rfl

/-- Single-time quadratic expectation identity under `IsQuadraticStateCost`:
$\mathbb{E}_P[\psi(X)] = \psi(\mathbb{E}_P[X]) + \mathrm{tr}(Q_\psi \mathrm{Cov}_P(X))$
for $X \in L^2(P)$. -/
theorem integral_eq_of_isQuadraticStateCost {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {Qψ : Matrix (Fin n) (Fin n) ℝ}
    (hψ : IsQuadraticStateCost ψ Qψ)
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : MemLp X 2 P) :
    ∫ ω, ψ (X ω) ∂P = ψ (meanVec P X) + (Qψ * covMat P X).trace := by
  rcases hψ with ⟨_, b, c, hrepr⟩
  have hX_int : Integrable X P := hX.integrable one_le_two
  have hq_int : Integrable (fun ω ↦ (X ω).ofLp ⬝ᵥ (Qψ *ᵥ (X ω).ofLp)) P := by
    have hXc := ProbabilityTheory.memLp_two_euclidean_iff.mp hX
    have hrew : (fun ω ↦ (X ω).ofLp ⬝ᵥ (Qψ *ᵥ (X ω).ofLp)) =
        fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, Qψ i j * ((X ω).ofLp j * (X ω).ofLp i) := by
      ext ω; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrew]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ ((hXc j).integrable_mul (hXc i)).const_mul _
  have hb_int : Integrable (fun ω ↦ inner ℝ b (X ω)) P :=
    (innerSL ℝ b).integrable_comp hX_int
  have hb_eq : ∫ ω, inner ℝ b (X ω) ∂P = inner ℝ b (meanVec P X) := by
    change ∫ ω, (innerSL ℝ b) (X ω) ∂P = (innerSL ℝ b) (meanVec P X)
    rw [meanVec_eq_integral hX_int]
    exact (innerSL ℝ b).integral_comp_comm hX_int
  have hfn : (fun ω ↦ ψ (X ω)) =
      fun ω ↦ ((X ω).ofLp ⬝ᵥ (Qψ *ᵥ (X ω).ofLp) + inner ℝ b (X ω)) + c := by
    ext ω; exact hrepr (X ω)
  have hadd12 : ∫ ω, ((X ω).ofLp ⬝ᵥ (Qψ *ᵥ (X ω).ofLp) + inner ℝ b (X ω)) + c ∂P =
      (∫ ω, (X ω).ofLp ⬝ᵥ (Qψ *ᵥ (X ω).ofLp) + inner ℝ b (X ω) ∂P) + ∫ _ω, c ∂P :=
    integral_add (hq_int.add hb_int) (integrable_const c)
  have hadd1 : ∫ ω, (X ω).ofLp ⬝ᵥ (Qψ *ᵥ (X ω).ofLp) + inner ℝ b (X ω) ∂P =
      (∫ ω, (X ω).ofLp ⬝ᵥ (Qψ *ᵥ (X ω).ofLp) ∂P) + ∫ ω, inner ℝ b (X ω) ∂P :=
    integral_add hq_int hb_int
  change (∫ ω, ψ (X ω) ∂P) = ψ (meanVec P X) + (Qψ * covMat P X).trace
  rw [hfn, hadd12, hadd1, integral_dotProduct_mulVec_eq_meanVec_add_trace_covMat Qψ hX, hb_eq,
    integral_const, smul_eq_mul]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul, hrepr (meanVec P X)]
  ring

/-- **Equation (90)** (expected deterministic cost under Assumption `(H)`):
for any quadratic terminal cost $\psi$ with matrix $Q_\psi$, quadratic running cost $L$ with
matrix $Q_L(u)$, and $L^2$-stochastic process `X` on $[0, t_f]$ satisfying Fubini integrability of
`(t, ω) ↦ L (X t.toNNReal ω) (u t)` and interval integrability of the mean and covariance-trace
running terms,
$$\mathbb{E}_P[C(u)] = \psi(\bm{m}(t_f)) + \mathrm{tr}(Q_\psi \bm{P}(t_f))
+ \int_0^{t_f} \bigl(L(\bm{m}(t), u(t)) + \mathrm{tr}(Q_L(u(t))\bm{P}(t))\bigr)\,dt.$$ -/
theorem expected_detCost_eq_of_quadratic {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {Qψ : Matrix (Fin n) (Fin n) ℝ}
    (hψ : IsQuadraticStateCost ψ Qψ)
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {QL : EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin n) ℝ}
    (hL : IsQuadraticRunningCost L QL)
    {tf : ℝ} (htf : 0 ≤ tf)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hX_lp : ∀ t ∈ Set.Icc 0 tf, MemLp (X t.toNNReal) 2 P)
    {u : ℝ → EuclideanSpace ℝ (Fin k)}
    (hψ_int : Integrable (fun ω ↦ ψ (X tf.toNNReal ω)) P)
    (hL_prod : Integrable (Function.uncurry fun t ω ↦ L (X t.toNNReal ω) (u t))
      ((volume.restrict (Set.Ioc 0 tf)).prod P))
    (hLm_int : IntervalIntegrable (fun t ↦ L (trueMean P X t) (u t)) volume 0 tf)
    (hQL_int : IntervalIntegrable (fun t ↦ (QL (u t) * trueCov P X t).trace) volume 0 tf) :
    (∫ ω, detCost ψ L tf (fun t ↦ X t.toNNReal ω) u ∂P) =
      detCost ψ L tf (trueMean P X) u + (Qψ * trueCov P X tf).trace +
        ∫ t in (0 : ℝ)..tf, (QL (u t) * trueCov P X t).trace := by
  have hI_int : Integrable (fun ω ↦ ∫ t in (0 : ℝ)..tf, L (X t.toNNReal ω) (u t)) P := by
    have h1 := hL_prod.integral_prod_right
    refine h1.congr (.of_forall fun ω ↦ ?_)
    dsimp only [Function.uncurry_apply_pair]
    rw [intervalIntegral.integral_of_le htf]
  have hfub : (∫ ω, (∫ t in (0 : ℝ)..tf, L (X t.toNNReal ω) (u t)) ∂P) =
      ∫ t in (0 : ℝ)..tf, ∫ ω, L (X t.toNNReal ω) (u t) ∂P := by
    simp_rw [intervalIntegral.integral_of_le htf]
    exact (integral_prod_symm _ hL_prod).symm.trans (integral_prod _ hL_prod)
  have hψ_eq := integral_eq_of_isQuadraticStateCost hψ (hX_lp tf ⟨htf, le_rfl⟩)
  have hL_pt : ∀ t ∈ Set.Ioc 0 tf,
      (∫ ω, L (X t.toNNReal ω) (u t) ∂P) =
        L (trueMean P X t) (u t) + (QL (u t) * trueCov P X t).trace := by
    intro t ht
    rcases hL with ⟨hQL_symm, bL, cL, hL_repr⟩
    have hquad_t : IsQuadraticStateCost (fun x ↦ L x (u t)) (QL (u t)) :=
      ⟨hQL_symm (u t), bL (u t), cL (u t), fun x ↦ hL_repr x (u t)⟩
    exact integral_eq_of_isQuadraticStateCost hquad_t (hX_lp t ⟨ht.1.le, ht.2⟩)
  have ht_congr : (∫ t in (0 : ℝ)..tf, ∫ ω, L (X t.toNNReal ω) (u t) ∂P) =
      ∫ t in (0 : ℝ)..tf, (L (trueMean P X t) (u t) + (QL (u t) * trueCov P X t).trace) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [Set.uIoc_of_le htf] at ht
    exact hL_pt t ht
  rw [show (∫ ω, detCost ψ L tf (fun t ↦ X t.toNNReal ω) u ∂P) =
      (∫ ω, ψ (X tf.toNNReal ω) ∂P) + ∫ ω, (∫ t in (0 : ℝ)..tf, L (X t.toNNReal ω) (u t)) ∂P from
      integral_add hψ_int hI_int,
    hψ_eq, hfub, ht_congr, intervalIntegral.integral_add hLm_int hQL_int]
  simp only [detCost_apply, trueMean_def, trueCov_def]
  ring

/-- **Equation (94)** (exact stochastic robust cost identity under Assumption `(H)`):
with $Q_f = \bar{Q}_f + Q_\psi$ and $Q(u) = \bar{Q} + Q_L(u)$,
$$J(u) = \psi(\bm{m}(t_f)) + \mathrm{tr}(Q_f \bm{P}(t_f))
+ \int_0^{t_f} \bigl(L(\bm{m}(t), u(t)) + \mathrm{tr}(Q(u(t))\bm{P}(t))\bigr)\,dt.$$ -/
theorem stochRobustCost_eq_of_quadratic {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {Qψ : Matrix (Fin n) (Fin n) ℝ}
    (hψ : IsQuadraticStateCost ψ Qψ)
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {QL : EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin n) ℝ}
    (hL : IsQuadraticRunningCost L QL)
    (Qbarf Qbar : Matrix (Fin n) (Fin n) ℝ)
    {tf : ℝ} (htf : 0 ≤ tf)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hX_lp : ∀ t ∈ Set.Icc 0 tf, MemLp (X t.toNNReal) 2 P)
    {u : ℝ → EuclideanSpace ℝ (Fin k)}
    (hψ_int : Integrable (fun ω ↦ ψ (X tf.toNNReal ω)) P)
    (hL_prod : Integrable (Function.uncurry fun t ω ↦ L (X t.toNNReal ω) (u t))
      ((volume.restrict (Set.Ioc 0 tf)).prod P))
    (hLm_int : IntervalIntegrable (fun t ↦ L (trueMean P X t) (u t)) volume 0 tf)
    (hQL_int : IntervalIntegrable (fun t ↦ (QL (u t) * trueCov P X t).trace) volume 0 tf)
    (hQbar_int : IntervalIntegrable (fun t ↦ (Qbar * trueCov P X t).trace) volume 0 tf) :
    stochRobustCost P ψ L Qbarf Qbar tf X u =
      ψ (trueMean P X tf) + ((Qbarf + Qψ) * trueCov P X tf).trace +
        ∫ t in (0 : ℝ)..tf,
          (L (trueMean P X t) (u t) + ((Qbar + QL (u t)) * trueCov P X t).trace) := by
  have h90 := expected_detCost_eq_of_quadratic hψ hL htf hX_lp hψ_int hL_prod hLm_int hQL_int
  have htr_f : ((Qbarf + Qψ) * trueCov P X tf).trace =
      (Qbarf * trueCov P X tf).trace + (Qψ * trueCov P X tf).trace := by
    rw [Matrix.add_mul, Matrix.trace_add]
  have htr_L : (fun t ↦ L (trueMean P X t) (u t) + ((Qbar + QL (u t)) * trueCov P X t).trace) =
      fun t ↦ (L (trueMean P X t) (u t) + (QL (u t) * trueCov P X t).trace) +
        (Qbar * trueCov P X t).trace := by
    ext t
    rw [Matrix.add_mul, Matrix.trace_add]
    ring
  rw [stochRobustCost_apply, h90, detCost_apply, htr_f, htr_L,
    intervalIntegral.integral_add (hLm_int.add hQL_int) hQbar_int,
    intervalIntegral.integral_add hLm_int hQL_int]
  ring

/-- Statistical linearization surrogate cost functional
$J_{\mathit{lin}}(u) = \psi(m(t_f)) + \mathrm{tr}(Q_f P(t_f))
+ \int_0^{t_f} \bigl(L(m(t), u(t)) + \mathrm{tr}(Q(u(t)) P(t))\bigr)\,dt$. -/
def statLinCost {n k : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (Qf : Matrix (Fin n) (Fin n) ℝ) (Q : EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin n) ℝ)
    (tf : ℝ) (m : ℝ → EuclideanSpace ℝ (Fin n)) (P : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin k)) : ℝ :=
  ψ (m tf) + (Qf * P tf).trace +
    ∫ t in (0 : ℝ)..tf, (L (m t) (u t) + (Q (u t) * P t).trace)

/-- Definitional unfolding of `statLinCost`. -/
theorem statLinCost_def {n k : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (Qf : Matrix (Fin n) (Fin n) ℝ) (Q : EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin n) ℝ)
    (tf : ℝ) (m : ℝ → EuclideanSpace ℝ (Fin n)) (P : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin k)) :
    statLinCost ψ L Qf Q tf m P u =
      ψ (m tf) + (Qf * P tf).trace +
        ∫ t in (0 : ℝ)..tf, (L (m t) (u t) + (Q (u t) * P t).trace) := rfl

/-- Characterization of `statLinCost`. -/
@[simp, grind =]
theorem statLinCost_apply {n k : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (Qf : Matrix (Fin n) (Fin n) ℝ) (Q : EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin n) ℝ)
    (tf : ℝ) (m : ℝ → EuclideanSpace ℝ (Fin n)) (P : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin k)) :
    statLinCost ψ L Qf Q tf m P u =
      ψ (m tf) + (Qf * P tf).trace +
        ∫ t in (0 : ℝ)..tf, (L (m t) (u t) + (Q (u t) * P t).trace) := rfl

/-- Feasibility predicate for the statistical linearization robust motion planning problem:
`P₀.PosSemidef`, `u` is admissible in $L^2([0, t_f], \mathcal{U})$, `(m, P)` solves
`IsStatLinTrajectory` from `(m₀, P₀)`, `m tf ∈ S`, and the running integrand
$t \mapsto L(m(t), u(t)) + \mathrm{tr}(Q(u(t)) P(t))$ is integrable on `[0, tf]`. -/
def IsStatLinFeasible {n k d : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ)
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (Q : EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin n) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin k))) (S : Set (EuclideanSpace ℝ (Fin n))) (tf : ℝ)
    (m₀ : EuclideanSpace ℝ (Fin n)) (P₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin k)) (m : ℝ → EuclideanSpace ℝ (Fin n))
    (P : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  P₀.PosSemidef ∧ IsAdmissibleControl U tf u ∧ IsStatLinTrajectory f g u tf m₀ P₀ m P ∧
    m tf ∈ S ∧
    IntervalIntegrable (fun t ↦ L (m t) (u t) + (Q (u t) * P t).trace) volume 0 tf

/-- Definitional unfolding of `IsStatLinFeasible`. -/
theorem isStatLinFeasible_def {n k d : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ)
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (Q : EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin n) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin k))) (S : Set (EuclideanSpace ℝ (Fin n))) (tf : ℝ)
    (m₀ : EuclideanSpace ℝ (Fin n)) (P₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin k)) (m : ℝ → EuclideanSpace ℝ (Fin n))
    (P : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsStatLinFeasible f g L Q U S tf m₀ P₀ u m P =
      (P₀.PosSemidef ∧ IsAdmissibleControl U tf u ∧ IsStatLinTrajectory f g u tf m₀ P₀ m P ∧
        m tf ∈ S ∧
        IntervalIntegrable (fun t ↦ L (m t) (u t) + (Q (u t) * P t).trace) volume 0 tf) :=
  rfl

/-- Characterization of `IsStatLinFeasible`. -/
@[simp, grind =]
theorem isStatLinFeasible_iff {n k d : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {Q : EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin k))} {S : Set (EuclideanSpace ℝ (Fin n))} {tf : ℝ}
    {m₀ : EuclideanSpace ℝ (Fin n)} {P₀ : Matrix (Fin n) (Fin n) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {m : ℝ → EuclideanSpace ℝ (Fin n)}
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ} :
    IsStatLinFeasible f g L Q U S tf m₀ P₀ u m P ↔
      P₀.PosSemidef ∧ IsAdmissibleControl U tf u ∧ IsStatLinTrajectory f g u tf m₀ P₀ m P ∧
        m tf ∈ S ∧
        IntervalIntegrable (fun t ↦ L (m t) (u t) + (Q (u t) * P t).trace) volume 0 tf :=
  Iff.rfl

/-- Transport `IsStatLinFeasible` to any other running cost `(L₂, Q₂)` verified integrable on
`[0, tf]`. -/
theorem IsStatLinFeasible.mono_cost {n k d : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {L₁ L₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {Q₁ Q₂ : EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin k))} {S : Set (EuclideanSpace ℝ (Fin n))} {tf : ℝ}
    {m₀ : EuclideanSpace ℝ (Fin n)} {P₀ : Matrix (Fin n) (Fin n) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {m : ℝ → EuclideanSpace ℝ (Fin n)}
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (h : IsStatLinFeasible f g L₁ Q₁ U S tf m₀ P₀ u m P)
    (hint : IntervalIntegrable (fun t ↦ L₂ (m t) (u t) + (Q₂ (u t) * P t).trace) volume 0 tf) :
    IsStatLinFeasible f g L₂ Q₂ U S tf m₀ P₀ u m P :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hint⟩

/-- Optimality predicate for the statistical linearization robust motion planning problem:
`Qf` and `Q u` are positive semidefinite, `(u, m, P)` is `IsStatLinFeasible`, and it minimizes
`statLinCost ψ L Qf Q tf m P u` among all feasible triples `(u', m', P')`. -/
def IsStatLinOptimal {n k d : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (Qf : Matrix (Fin n) (Fin n) ℝ) (Q : EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin n) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin k))) (S : Set (EuclideanSpace ℝ (Fin n))) (tf : ℝ)
    (m₀ : EuclideanSpace ℝ (Fin n)) (P₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin k)) (m : ℝ → EuclideanSpace ℝ (Fin n))
    (P : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Qf.PosSemidef ∧ (∀ u₀, (Q u₀).PosSemidef) ∧
    IsStatLinFeasible f g L Q U S tf m₀ P₀ u m P ∧
    ∀ u' m' P', IsStatLinFeasible f g L Q U S tf m₀ P₀ u' m' P' →
      statLinCost ψ L Qf Q tf m P u ≤ statLinCost ψ L Qf Q tf m' P' u'

/-- Definitional unfolding of `IsStatLinOptimal`. -/
theorem isStatLinOptimal_def {n k d : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (Qf : Matrix (Fin n) (Fin n) ℝ) (Q : EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin n) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin k))) (S : Set (EuclideanSpace ℝ (Fin n))) (tf : ℝ)
    (m₀ : EuclideanSpace ℝ (Fin n)) (P₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin k)) (m : ℝ → EuclideanSpace ℝ (Fin n))
    (P : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsStatLinOptimal f g ψ L Qf Q U S tf m₀ P₀ u m P =
      (Qf.PosSemidef ∧ (∀ u₀, (Q u₀).PosSemidef) ∧
        IsStatLinFeasible f g L Q U S tf m₀ P₀ u m P ∧
        ∀ u' m' P', IsStatLinFeasible f g L Q U S tf m₀ P₀ u' m' P' →
          statLinCost ψ L Qf Q tf m P u ≤ statLinCost ψ L Qf Q tf m' P' u') := rfl

/-- Characterization of `IsStatLinOptimal`. -/
@[simp, grind =]
theorem isStatLinOptimal_iff {n k d : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {Qf : Matrix (Fin n) (Fin n) ℝ} {Q : EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin k))} {S : Set (EuclideanSpace ℝ (Fin n))} {tf : ℝ}
    {m₀ : EuclideanSpace ℝ (Fin n)} {P₀ : Matrix (Fin n) (Fin n) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {m : ℝ → EuclideanSpace ℝ (Fin n)}
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ} :
    IsStatLinOptimal f g ψ L Qf Q U S tf m₀ P₀ u m P ↔
      Qf.PosSemidef ∧ (∀ u₀, (Q u₀).PosSemidef) ∧
        IsStatLinFeasible f g L Q U S tf m₀ P₀ u m P ∧
        ∀ u' m' P', IsStatLinFeasible f g L Q U S tf m₀ P₀ u' m' P' →
          statLinCost ψ L Qf Q tf m P u ≤ statLinCost ψ L Qf Q tf m' P' u' := Iff.rfl

/-- **Exactness of statistical linearization for affine-linear state dynamics**:
for any affine-linear drift $f(x, u) = A(u) x + b(u)$ and state-independent dispersion
$g(x, u) = G(u)$ where $s \mapsto A(u(s))$ is $L^1([0, t_f])$-integrable, the true mean and
covariance `(trueMean P X, trueCov P X)` of any strong $L^2$ controlled SDE solution `X` driven
by cross-orthogonal Brownian motions satisfy `IsStatLinTrajectory` with initial condition
`(meanVec P x₀, covMat P x₀)`. -/
theorem isStatLinTrajectory_trueMean_trueCov_of_affine
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {n k d : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    (A : EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ}
    (hA_int : IntegrableOn (fun s ↦ A (u s)) (Set.Icc 0 tf) volume)
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsControlledSDESolution ℱ W P hW
      (fun x v ↦ WithLp.toLp 2 (A v *ᵥ x.ofLp) + b v) (fun _ v ↦ G v) u tf x₀ X) :
    IsStatLinTrajectory (fun x v ↦ WithLp.toLp 2 (A v *ᵥ x.ofLp) + b v) (fun _ v ↦ G v)
      u tf (meanVec P x₀) (covMat P x₀) (trueMean P X) (trueCov P X) := by
  let f := fun (x : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin k)) ↦
    WithLp.toLp 2 (A v *ᵥ x.ofLp) + b v
  let g := fun (_ : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin k)) ↦ G v
  have hm_cont : Continuous (trueMean P X) := hX.continuous_trueMean hW_cont
  have hP_cont : Continuous (trueCov P X) := hX.continuous_trueCov hW_cont hW_orth
  have hmean_eq : ∀ t ∈ Set.Icc 0 tf,
      trueMean P X t = meanVec P x₀ + ∫ s in (0 : ℝ)..t, f (trueMean P X s) (u s) := by
    intro t ht
    have hm := hX.trueMean_eq hW_cont ht
    have hpt : ∀ s ∈ Set.Icc (0 : ℝ) t,
        meanVec P (fun ω ↦ f (X s.toNNReal ω) (u s)) = f (trueMean P X s) (u s) := by
      intro s _
      have hX_lp : MemLp (X s.toNNReal) 2 P := hX.memLp s
      have hXc := ProbabilityTheory.memLp_two_euclidean_iff.mp hX_lp
      ext i
      have hsum_int : ∀ j : Fin n, Integrable (fun ω ↦ A (u s) i j * (X s.toNNReal ω).ofLp j) P :=
        fun j ↦ ((hXc j).integrable one_le_two).const_mul _
      simp only [f, ofLp_meanVec, WithLp.ofLp_add, Pi.add_apply, Matrix.mulVec, dotProduct]
      rw [integral_add (integrable_finsetSum Finset.univ fun j _ ↦ hsum_int j) (integrable_const _),
        integral_finsetSum Finset.univ fun j _ ↦ hsum_int j,
        integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    rw [hm]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with s hs
    rw [Set.uIoc_of_le ht.1] at hs
    exact hpt s ⟨hs.1.le, hs.2⟩
  have hf_int : IntegrableOn (fun s ↦ f (trueMean P X s) (u s)) (Set.Icc 0 tf) volume := by
    let T : ℝ≥0 := tf.toNNReal
    have hT_coe : (T : ℝ) = tf := Real.coe_toNNReal tf hX.tf_nonneg
    have htm_int : Integrable (fun s : ℝ≥0 ↦ meanVec P (fun ω ↦ clampedDrift f u tf X s ω))
        (timeMeasure T) := by
      refine integrable_euclidean_iff.mpr fun i ↦ ?_
      have hi_int :=
        (((hX.isVectorMultiItoProcess.coord i).brownianIntegrable_drift.memLp_timeMeasure
          T).integrable one_le_two).integral_prod_left
      simpa only [ofLp_meanVec, Function.uncurry_apply_pair] using hi_int
    have hcl_real : IntegrableOn
        (fun s ↦ meanVec P (fun ω ↦ clampedDrift f u tf X s.toNNReal ω))
        (Set.Icc 0 tf) volume := by
      have htm_coe : Integrable (fun s : ℝ≥0 ↦
          meanVec P (fun ω ↦ clampedDrift f u tf X (s : ℝ).toNNReal ω)) (timeMeasure T) := by
        simpa only [Real.toNNReal_coe] using htm_int
      have hsub := (integrableOn_Icc_iff_integrable_timeMeasure (g := fun s : ℝ ↦
          meanVec P (fun ω ↦ clampedDrift f u tf X s.toNNReal ω)) T).mpr htm_coe
      rwa [hT_coe] at hsub
    refine hcl_real.congr_fun (fun s hs ↦ ?_) measurableSet_Icc
    have hX_lp : MemLp (X s.toNNReal) 2 P := hX.memLp s
    have hXc := ProbabilityTheory.memLp_two_euclidean_iff.mp hX_lp
    ext i
    have hsum_int : ∀ j : Fin n, Integrable (fun ω ↦ A (u s) i j * (X s.toNNReal ω).ofLp j) P :=
      fun j ↦ ((hXc j).integrable one_le_two).const_mul _
    have hs_le : (s.toNNReal : ℝ) ≤ tf := by rw [Real.coe_toNNReal s hs.1]; exact hs.2
    have hcl_pt : ∀ ω, clampedDrift f u tf X s.toNNReal ω = f (X s.toNNReal ω) (u s) := fun ω ↦ by
      rw [clampedDrift_apply_of_le f u X hs_le ω, Real.coe_toNNReal s hs.1]
    simp_rw [hcl_pt]
    simp only [ofLp_meanVec, f, WithLp.ofLp_add, Pi.add_apply, Matrix.mulVec, dotProduct]
    rw [integral_add (integrable_finsetSum Finset.univ fun j _ ↦ hsum_int j) (integrable_const _),
      integral_finsetSum Finset.univ fun j _ ↦ hsum_int j,
      integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have hdet : IsDetTrajectory f u tf (meanVec P x₀) (trueMean P X) :=
    ⟨hm_cont.continuousOn, hf_int, hmean_eq⟩
  let T : ℝ≥0 := tf.toNNReal
  have hT_coe : (T : ℝ) = tf := Real.coe_toNNReal tf hX.tf_nonneg
  have hY_proc : IsVectorMultiItoProcess ℱ W P hW
      (fun t ω ↦ X t ω - meanVec P (X t)) (fun ω ↦ x₀ ω - meanVec P x₀)
      (fun s ω ↦ clampedDrift f u tf X s ω - meanVec P (fun ω' ↦ clampedDrift f u tf X s ω'))
      (clampedDispersion g u tf X) := by
    intro i
    have hi := hX.isVectorMultiItoProcess.coord i
    rw [isMultiItoProcess_iff]
    have hmean_drift_bi : BrownianIntegrable ℱ P
        (fun s _ ↦ (meanVec P (fun ω' ↦ clampedDrift f u tf X s ω')).ofLp i) := by
      have hm_meas : StronglyMeasurable[ℱ.predictable]
          (fun p : ℝ≥0 × Ω ↦ (meanVec P (fun ω' ↦ clampedDrift f u tf X p.1 ω')).ofLp i) := by
        have h1 : Measurable (fun s : ℝ≥0 ↦ ∫ ω', (clampedDrift f u tf X s ω').ofLp i ∂P) :=
          ((hi.brownianIntegrable_drift.isStronglyPredictable.mono
            ℱ.predictable_le_prod).integral_prod_right').measurable
        exact (h1.comp ℱ.measurable_fst_predictable).stronglyMeasurable
      refine ⟨hm_meas, fun U ↦ ?_⟩
      rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
      have hsq_u : Integrable (fun p : ℝ≥0 × Ω ↦ ((clampedDrift f u tf X p.1 p.2).ofLp i) ^ 2)
          ((timeMeasure U).prod P) :=
        (hi.brownianIntegrable_drift.memLp_timeMeasure U).integrable_sq
      have hm_u : MemLp (fun s : ℝ≥0 ↦ ∫ ω', (clampedDrift f u tf X s ω').ofLp i ∂P) 2
          (timeMeasure U) := by
        have hdom : Integrable (fun s : ℝ≥0 ↦ ∫ ω', ((clampedDrift f u tf X s ω').ofLp i) ^ 2 ∂P)
            (timeMeasure U) := hsq_u.integral_prod_left
        have hmeas_u : AEStronglyMeasurable
            (fun s : ℝ≥0 ↦ ∫ ω', (clampedDrift f u tf X s ω').ofLp i ∂P) (timeMeasure U) :=
          ((hi.brownianIntegrable_drift.isStronglyPredictable.mono
            ℱ.predictable_le_prod).integral_prod_right').aestronglyMeasurable
        refine (memLp_two_iff_integrable_sq hmeas_u).mpr (hdom.mono' (hmeas_u.pow 2) ?_)
        have hae_s : ∀ᵐ s ∂(timeMeasure U),
            MemLp (fun ω' ↦ (clampedDrift f u tf X s ω').ofLp i) 2 P := by
          filter_upwards [hsq_u.prod_right_ae,
            ((hi.brownianIntegrable_drift.memLp_timeMeasure U).integrable
              one_le_two).prod_right_ae] with s hs1 hs2
          exact (memLp_two_iff_integrable_sq hs2.aestronglyMeasurable).mpr hs1
        filter_upwards [hae_s] with s hs
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h22 : Real.HolderConjugate (2 : ℝ) 2 := ⟨by norm_num, by norm_num, by norm_num⟩
        have hs_r : MemLp (fun ω' ↦ (clampedDrift f u tf X s ω').ofLp i) (ENNReal.ofReal 2) P := by
          simpa only [ENNReal.ofReal_ofNat] using hs
        have h1_r : MemLp (fun _ : Ω ↦ (1 : ℝ)) (ENNReal.ofReal 2) P := by
          simpa only [ENNReal.ofReal_ofNat] using memLp_const (1 : ℝ)
        have hcs := integral_mul_norm_le_Lp_mul_Lq (p := 2) (q := 2) h22 hs_r h1_r
        have hcs1 : |∫ ω', (clampedDrift f u tf X s ω').ofLp i ∂P| ≤
            ∫ ω', ‖(clampedDrift f u tf X s ω').ofLp i‖ * ‖(1 : ℝ)‖ ∂P := by
          simpa only [norm_one, mul_one, Real.norm_eq_abs] using abs_integral_le_integral_abs
        have hsq_le : (∫ ω', (clampedDrift f u tf X s ω').ofLp i ∂P) ^ 2 ≤
            ∫ ω', ‖(clampedDrift f u tf X s ω').ofLp i‖ ^ (2 : ℝ) ∂P := by
          have hrhs_nn : 0 ≤ ∫ ω', ‖(clampedDrift f u tf X s ω').ofLp i‖ ^ (2 : ℝ) ∂P :=
            integral_nonneg fun _ ↦ by positivity
          have hle_sqrt : |∫ ω', (clampedDrift f u tf X s ω').ofLp i ∂P| ≤
              (∫ ω', ‖(clampedDrift f u tf X s ω').ofLp i‖ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) := by
            simpa only [norm_one, Real.one_rpow, integral_const, smul_eq_mul, Measure.real,
              measure_univ, ENNReal.toReal_one, one_mul, mul_one] using hcs1.trans hcs
          have hnrm : (∫ ω', (clampedDrift f u tf X s ω').ofLp i ∂P) ^ 2 ≤
              ((∫ ω', ‖(clampedDrift f u tf X s ω').ofLp i‖ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ))) ^ 2 :=
            sq_le_sq.mpr (hle_sqrt.trans (le_abs_self _))
          have hpow : ((∫ ω', ‖(clampedDrift f u tf X s ω').ofLp i‖ ^ (2 : ℝ) ∂P) ^
              (1 / (2 : ℝ))) ^ 2 =
              ∫ ω', ‖(clampedDrift f u tf X s ω').ofLp i‖ ^ (2 : ℝ) ∂P := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hrhs_nn]
            norm_num
          exact hnrm.trans_eq hpow
        simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hsq_le
      simpa only [Function.uncurry_def, ofLp_meanVec] using hm_u.comp_fst P
    have hmeanX_lp (s : ℝ≥0) : MemLp (fun ω ↦ (X s ω - meanVec P (X s)).ofLp i) 2 P :=
      (hi.memLp_X s).sub (memLp_const _)
    have hmeanX_pred : IsStronglyPredictable ℱ
        (fun s ω ↦ (X s ω - meanVec P (X s)).ofLp i) := by
      have hm_meas : Measurable (fun s : ℝ≥0 ↦ ∫ ω', (X s ω').ofLp i ∂P) :=
        ((hi.isStronglyPredictable_X.mono
          ℱ.predictable_le_prod).integral_prod_right').measurable
      exact hi.isStronglyPredictable_X.sub
        ((hm_meas.comp ℱ.measurable_fst_predictable).stronglyMeasurable)
    have hm_cont_i : Continuous (fun t : ℝ≥0 ↦ (meanVec P (X t)).ofLp i) := by
      have hfn : (fun t : ℝ≥0 ↦ (meanVec P (X t)).ofLp i) =
          fun t : ℝ≥0 ↦ euclideanCoordCLM i (trueMean P X (t : ℝ)) := by
        ext t; simp [euclideanCoordCLM_apply, trueMean_def, Real.toNNReal_coe]
      rw [hfn]
      exact (euclideanCoordCLM i).continuous.comp (hm_cont.comp NNReal.continuous_coe)
    refine ⟨hi.stronglyMeasurable_init.sub stronglyMeasurable_const,
      hi.memLp_init.sub (memLp_const _),
      hmeanX_pred,
      ?_,
      hmeanX_lp,
      hi.brownianIntegrable_drift.sub hmean_drift_bi,
      hi.brownianIntegrable_diff,
      fun s ↦ ?_⟩
    · filter_upwards [hi.ae_continuous_X] with ω hω
      exact hω.sub hm_cont_i
    · have hae := hi.ae_eq s
      have heq_m := hi.integral_eq hW_cont s
      have h_int_d : ∀ᵐ ω ∂P, IntegrableOn (fun v ↦ (clampedDrift f u tf X v ω).ofLp i)
          (Set.Ioc 0 s) nnvolume := by
        filter_upwards [((hi.brownianIntegrable_drift.memLp_timeMeasure s).integrable
          one_le_two).prod_left_ae] with ω hω
        simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict,
          Function.uncurry_apply_pair] using hω
      have h_int_m : IntegrableOn (fun v ↦ (meanVec P (fun ω' ↦ clampedDrift f u tf X v ω')).ofLp i)
          (Set.Ioc 0 s) nnvolume := by
        rw [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
        exact (((hi.brownianIntegrable_drift.memLp_timeMeasure s).integrable
          one_le_two).integral_prod_left)
      filter_upwards [hae, h_int_d] with ω hω hω_d
      change (X s ω).ofLp i - (meanVec P (X s)).ofLp i =
        ((x₀ ω).ofLp i - (meanVec P x₀).ofLp i) +
        (∫ v in Set.Ioc 0 s, (clampedDrift f u tf X v ω).ofLp i -
          (meanVec P (fun ω' ↦ clampedDrift f u tf X v ω')).ofLp i ∂nnvolume) +
        ∑ j, (hW j).itoIntegral (fun v ω' ↦ (clampedDispersion g u tf X j v ω').ofLp i) s ω
      have hω' : (X s ω).ofLp i = (x₀ ω).ofLp i +
          (∫ v in Set.Ioc 0 s, (clampedDrift f u tf X v ω).ofLp i ∂nnvolume) +
          ∑ j, (hW j).itoIntegral
            (fun v ω' ↦ (clampedDispersion g u tf X j v ω').ofLp i) s ω := hω
      have heq_m' : (meanVec P (X s)).ofLp i = (meanVec P x₀).ofLp i +
          ∫ v in Set.Ioc 0 s, (meanVec P (fun ω' ↦ clampedDrift f u tf X v ω')).ofLp i ∂nnvolume :=
        heq_m
      rw [hω', heq_m', integral_sub hω_d h_int_m]
      ring
  have hstat_int : IntegrableOn
      (fun s ↦ statLinCovDrift f g (trueMean P X s) (trueCov P X s) (u s))
      (Set.Icc 0 tf) volume := by
    refine integrable_matrix_iff.mpr fun r c ↦ ?_
    have hmat_prod (j : Fin d) : Integrable (fun p : ℝ≥0 × Ω ↦
        (clampedDispersion g u tf X j p.1 p.2).ofLp r *
        (clampedDispersion g u tf X j p.1 p.2).ofLp c) ((timeMeasure T).prod P) :=
      (((hX.isVectorMultiItoProcess.coord r).brownianIntegrable_diff j).memLp_timeMeasure
        T).integrable_mul
        (((hX.isVectorMultiItoProcess.coord c).brownianIntegrable_diff j).memLp_timeMeasure T)
    have hG_int (j : Fin d) : IntegrableOn (fun s : ℝ ↦ G (u s) r j * G (u s) c j)
        (Set.Icc 0 tf) volume := by
      have hm := (hmat_prod j).integral_prod_left
      have htm : Integrable (fun s : ℝ≥0 ↦
          if (s : ℝ) ≤ tf then G (u (s : ℝ)) r j * G (u (s : ℝ)) c j else 0)
          (timeMeasure T) := by
        refine hm.congr (.of_forall fun s ↦ ?_)
        by_cases hst : (s : ℝ) ≤ tf
        · simp only [clampedDispersion_apply_of_le g u X j hst, g, integral_const, smul_eq_mul,
            Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
          simp [hst]
        · simp [clampedDispersion_apply_of_gt g u X j (not_le.mp hst), hst]
      have hr := (integrableOn_Icc_iff_integrable_timeMeasure (g := fun s : ℝ ↦
          if s ≤ tf then G (u s) r j * G (u s) c j else 0) T).mpr (by
            simpa only [Real.toNNReal_coe] using htm)
      rw [hT_coe] at hr
      exact hr.congr_fun (fun s hs ↦ by simp [hs.2]) measurableSet_Icc
    have hG_sum : IntegrableOn (fun s : ℝ ↦ ∑ j : Fin d, G (u s) r j * G (u s) c j)
        (Set.Icc 0 tf) volume :=
      integrable_finsetSum Finset.univ fun j _ ↦ hG_int j
    have hA_int' (a b' : Fin n) : IntegrableOn (fun s : ℝ ↦ A (u s) a b') (Set.Icc 0 tf) volume :=
      (integrable_matrix_iff.mp hA_int) a b'
    have hAP_int : IntegrableOn
        (fun s : ℝ ↦ ∑ k' : Fin n, A (u s) r k' * trueCov P X s k' c) (Set.Icc 0 tf) volume :=
      integrable_finsetSum Finset.univ fun k' _ ↦
        (hA_int' r k').mul_continuousOn
          (((continuous_apply c).comp ((continuous_apply k').comp hP_cont)).continuousOn)
          isCompact_Icc
    have hPA_int : IntegrableOn
        (fun s : ℝ ↦ ∑ k' : Fin n, trueCov P X s r k' * A (u s) c k') (Set.Icc 0 tf) volume :=
      integrable_finsetSum Finset.univ fun k' _ ↦
        (hA_int' c k').continuousOn_mul
          (((continuous_apply k').comp ((continuous_apply r).comp hP_cont)).continuousOn)
          isCompact_Icc
    have hrew : (fun s : ℝ ↦ statLinCovDrift f g (trueMean P X s) (trueCov P X s) (u s) r c) =
        fun s ↦ ((∑ k' : Fin n, A (u s) r k' * trueCov P X s k' c) +
          ∑ k' : Fin n, trueCov P X s r k' * A (u s) c k') +
          ∑ j : Fin d, G (u s) r j * G (u s) c j := by
      ext s
      simp only [statLinCovDrift_apply, f, spatialJacobian_affine, Matrix.add_apply,
        Matrix.mul_apply, Matrix.transpose_apply, g]
    rw [hrew]
    exact (hAP_int.add hPA_int).add hG_sum
  have hcov_eq : ∀ t ∈ Set.Icc 0 tf,
      trueCov P X t = covMat P x₀ +
        ∫ s in (0 : ℝ)..t, statLinCovDrift f g (trueMean P X s) (trueCov P X s) (u s) := by
    intro t ht
    let U : ℝ≥0 := t.toNNReal
    have htU : (U : ℝ) = t := Real.coe_toNNReal t ht.1
    have hdrift_eq : ∀ s ≤ U, ∀ ω,
        (clampedDrift f u tf X s ω - meanVec P (fun ω' ↦ clampedDrift f u tf X s ω')) =
          WithLp.toLp 2 (A (u (s : ℝ)) *ᵥ (X s ω - meanVec P (X s)).ofLp) := by
      intro s hs ω
      have hs_tf : (s : ℝ) ≤ tf := (NNReal.coe_le_coe.mpr hs).trans (htU.symm ▸ ht.2)
      have hX_lp : MemLp (X s) 2 P := hX.isVectorMultiItoProcess.memLp s
      have hXc := ProbabilityTheory.memLp_two_euclidean_iff.mp hX_lp
      ext i
      have hsum_int : ∀ j : Fin n, Integrable (fun ω' ↦ A (u (s : ℝ)) i j * (X s ω').ofLp j) P :=
        fun j ↦ ((hXc j).integrable one_le_two).const_mul _
      simp only [WithLp.ofLp_sub, Pi.sub_apply, clampedDrift_apply_of_le f u X hs_tf, f,
        WithLp.ofLp_add, Pi.add_apply, ofLp_meanVec, Matrix.mulVec, dotProduct]
      rw [integral_add (integrable_finsetSum Finset.univ fun j _ ↦ hsum_int j) (integrable_const _),
        integral_finsetSum Finset.univ fun j _ ↦ hsum_int j,
        integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
      simp_rw [integral_const_mul, mul_sub]
      rw [Finset.sum_sub_distrib]
      ring
    have hii_cov : IntervalIntegrable
        (fun s ↦ statLinCovDrift f g (trueMean P X s) (trueCov P X s) (u s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hstat_int.mono_set (Set.Icc_subset_Icc_right ht.2))
    ext r c
    have hibp := hY_proc.vecCrossMoment_sub_apply hW_cont hW_orth hY_proc U r c
    have hpt_s : ∀ s ∈ Set.Ioc (0 : ℝ≥0) U,
        (ProbabilityTheory.vecCrossMoment P (fun ω ↦ X s ω - meanVec P (X s))
            (fun ω ↦ clampedDrift f u tf X s ω - meanVec P (fun ω' ↦ clampedDrift f u tf X s ω'))
            r c +
          ProbabilityTheory.vecCrossMoment P
            (fun ω ↦ clampedDrift f u tf X s ω - meanVec P (fun ω' ↦ clampedDrift f u tf X s ω'))
            (fun ω ↦ X s ω - meanVec P (X s)) r c +
          ∑ j : Fin d, ProbabilityTheory.vecCrossMoment P
            (clampedDispersion g u tf X j s) (clampedDispersion g u tf X j s) r c) =
        statLinCovDrift f g (trueMean P X (s : ℝ)) (trueCov P X (s : ℝ)) (u (s : ℝ)) r c := by
      intro s hs
      have hsU : s ≤ U := hs.2
      have hst : (s : ℝ) ≤ tf := (NNReal.coe_le_coe.mpr hsU).trans (htU.symm ▸ ht.2)
      have hY_lp : MemLp (fun ω ↦ X s ω - meanVec P (X s)) 2 P :=
        memLp_sub_meanVec (hX.isVectorMultiItoProcess.memLp s)
      have h1 : ProbabilityTheory.vecCrossMoment P (fun ω ↦ X s ω - meanVec P (X s))
          (fun ω ↦ clampedDrift f u tf X s ω - meanVec P (fun ω' ↦ clampedDrift f u tf X s ω')) =
          trueCov P X (s : ℝ) * (A (u (s : ℝ)))ᵀ := by
        have hrew : (fun ω ↦ clampedDrift f u tf X s ω -
            meanVec P (fun ω' ↦ clampedDrift f u tf X s ω')) =
            fun ω ↦ WithLp.toLp 2 (A (u (s : ℝ)) *ᵥ (X s ω - meanVec P (X s)).ofLp) :=
          funext (hdrift_eq s hsU)
        rw [hrew]
        have hm := ProbabilityTheory.vecCrossMoment_mulVec (1 : Matrix (Fin n) (Fin n) ℝ)
          (A (u (s : ℝ))) hY_lp hY_lp
        simpa only [Matrix.one_mulVec, WithLp.toLp_ofLp, Matrix.one_mul, trueCov_def,
          covMat_def, Real.toNNReal_coe] using hm
      have h2 : ProbabilityTheory.vecCrossMoment P
          (fun ω ↦ clampedDrift f u tf X s ω - meanVec P (fun ω' ↦ clampedDrift f u tf X s ω'))
          (fun ω ↦ X s ω - meanVec P (X s)) =
          A (u (s : ℝ)) * trueCov P X (s : ℝ) := by
        have hrew : (fun ω ↦ clampedDrift f u tf X s ω -
            meanVec P (fun ω' ↦ clampedDrift f u tf X s ω')) =
            fun ω ↦ WithLp.toLp 2 (A (u (s : ℝ)) *ᵥ (X s ω - meanVec P (X s)).ofLp) :=
          funext (hdrift_eq s hsU)
        rw [hrew]
        have hm := ProbabilityTheory.vecCrossMoment_mulVec (A (u (s : ℝ)))
          (1 : Matrix (Fin n) (Fin n) ℝ) hY_lp hY_lp
        simpa only [Matrix.one_mulVec, WithLp.toLp_ofLp, Matrix.transpose_one, Matrix.mul_one,
          trueCov_def, covMat_def, Real.toNNReal_coe] using hm
      have h3 (j : Fin d) : ProbabilityTheory.vecCrossMoment P
          (clampedDispersion g u tf X j s) (clampedDispersion g u tf X j s) r c =
          G (u (s : ℝ)) r j * G (u (s : ℝ)) c j := by
        simp only [ProbabilityTheory.vecCrossMoment_apply,
          clampedDispersion_apply_of_le g u X j hst, g, integral_const, smul_eq_mul, Measure.real,
          measure_univ, ENNReal.toReal_one, one_mul]
      have h1rc : ProbabilityTheory.vecCrossMoment P (fun ω ↦ X s ω - meanVec P (X s))
          (fun ω ↦ clampedDrift f u tf X s ω - meanVec P (fun ω' ↦ clampedDrift f u tf X s ω'))
          r c = (trueCov P X (s : ℝ) * (A (u (s : ℝ)))ᵀ) r c := congrArg (fun M ↦ M r c) h1
      have h2rc : ProbabilityTheory.vecCrossMoment P
          (fun ω ↦ clampedDrift f u tf X s ω - meanVec P (fun ω' ↦ clampedDrift f u tf X s ω'))
          (fun ω ↦ X s ω - meanVec P (X s)) r c =
          (A (u (s : ℝ)) * trueCov P X (s : ℝ)) r c := congrArg (fun M ↦ M r c) h2
      rw [h1rc, h2rc]
      simp_rw [h3]
      simp only [statLinCovDrift_apply, f, spatialJacobian_affine, Matrix.add_apply,
        Matrix.mul_apply, Matrix.transpose_apply, g]
      ring
    have hlhs : trueCov P X t r c =
        ProbabilityTheory.vecCrossMoment P (fun ω ↦ X U ω - meanVec P (X U))
          (fun ω ↦ X U ω - meanVec P (X U)) r c := rfl
    have hinit : covMat P x₀ r c =
        ProbabilityTheory.vecCrossMoment P (fun ω ↦ x₀ ω - meanVec P x₀)
          (fun ω ↦ x₀ ω - meanVec P x₀) r c := rfl
    rw [Matrix.add_apply, matrix_intervalIntegral_apply hii_cov r c, hlhs, hinit]
    have hibp' : ProbabilityTheory.vecCrossMoment P (fun ω ↦ X U ω - meanVec P (X U))
          (fun ω ↦ X U ω - meanVec P (X U)) r c =
        ProbabilityTheory.vecCrossMoment P (fun ω ↦ x₀ ω - meanVec P x₀)
          (fun ω ↦ x₀ ω - meanVec P x₀) r c +
        ∫ s in Set.Ioc 0 U,
          statLinCovDrift f g (trueMean P X (s : ℝ)) (trueCov P X (s : ℝ)) (u (s : ℝ)) r c
          ∂nnvolume := by
      have hcongr := setIntegral_congr_fun (μ := nnvolume) measurableSet_Ioc hpt_s
      linarith [hibp, hcongr]
    rw [hibp', setIntegral_Ioc_coe_nnvolume (fun s ↦
      statLinCovDrift f g (trueMean P X s) (trueCov P X s) (u s) r c) U, htU]
  exact ⟨hdet, hP_cont.continuousOn, hstat_int, hcov_eq⟩

/-- **Exact cost equality under affine-linear dynamics and Assumption `(H)`**:
for affine-linear state dynamics $f(x, u) = A(u) x + b(u)$ and state-independent dispersion
$g(x, u) = G(u)$ satisfying Assumption `(H)` (`IsQuadraticStateCost ψ Qψ` and
`IsQuadraticRunningCost L QL`), the stochastic robust cost of `(u, X)` equals the statistical
linearization cost of `(u, trueMean P X, trueCov P X)` with $Q_f = \bar{Q}_f + Q_\psi$ and
$Q(u) = \bar{Q} + Q_L(u)$, and `(trueMean P X, trueCov P X)` satisfies `IsStatLinTrajectory`. -/
theorem stochRobustCost_eq_statLinCost_of_affine
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {n k d : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    (A : EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {Qψ : Matrix (Fin n) (Fin n) ℝ}
    (hψ : IsQuadraticStateCost ψ Qψ)
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {QL : EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin n) ℝ}
    (hL : IsQuadraticRunningCost L QL)
    (Qbarf Qbar : Matrix (Fin n) (Fin n) ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ}
    (hA_int : IntegrableOn (fun s ↦ A (u s)) (Set.Icc 0 tf) volume)
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsControlledSDESolution ℱ W P hW
      (fun x v ↦ WithLp.toLp 2 (A v *ᵥ x.ofLp) + b v) (fun _ v ↦ G v) u tf x₀ X)
    (hψ_int : Integrable (fun ω ↦ ψ (X tf.toNNReal ω)) P)
    (hL_prod : Integrable (Function.uncurry fun t ω ↦ L (X t.toNNReal ω) (u t))
      ((volume.restrict (Set.Ioc 0 tf)).prod P))
    (hLm_int : IntervalIntegrable (fun t ↦ L (trueMean P X t) (u t)) volume 0 tf)
    (hQL_int : IntervalIntegrable (fun t ↦ (QL (u t) * trueCov P X t).trace) volume 0 tf)
    (hQbar_int : IntervalIntegrable (fun t ↦ (Qbar * trueCov P X t).trace) volume 0 tf) :
    IsStatLinTrajectory (fun x v ↦ WithLp.toLp 2 (A v *ᵥ x.ofLp) + b v) (fun _ v ↦ G v)
        u tf (meanVec P x₀) (covMat P x₀) (trueMean P X) (trueCov P X) ∧
      stochRobustCost P ψ L Qbarf Qbar tf X u =
        statLinCost ψ L (Qbarf + Qψ) (fun v ↦ Qbar + QL v) tf
          (trueMean P X) (trueCov P X) u := by
  refine ⟨isStatLinTrajectory_trueMean_trueCov_of_affine hW_cont hW_orth A b G hA_int hX, ?_⟩
  rw [stochRobustCost_eq_of_quadratic hψ hL Qbarf Qbar hX.tf_nonneg (fun t _ ↦ hX.memLp t)
    hψ_int hL_prod hLm_int hQL_int hQbar_int, statLinCost_apply]

/-! ### 6. Domain-Authentic Non-Vacuity Witness on `MultiWienerSpace (Fin 2)` -/

/-- **Non-vacuity witness**: on the canonical two-channel Wiener space `MultiWienerSpace (Fin 2)`
with state space `EuclideanSpace ℝ (Fin 2)` ($n = 2$, $k = 1$, $d = 2$), coupled affine dynamics
$dx_t = (A_0 x_t + u(t) e_1)\,dt + I_2\,dW_t$ with $A_0 = \begin{pmatrix} 0 & 1 \\ -1 & 0
\end{pmatrix}$ and deterministic initial condition $x^0 = (1, 0)^\top$, there exists a
non-trivial `IsControlledSDESolution` on $[0, 1]$ whose `(trueMean P X, trueCov P X)` satisfies
`IsStatLinTrajectory` and attains exact equality between `stochRobustCost` and `statLinCost` under
a quadratic cost with non-zero state matrix $Q_\psi = I_2$ and $Q_L = I_2$. -/
theorem exists_affine_statLin_exact_fin_two :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (W : Fin 2 → ℝ≥0 → Ω → ℝ) (hW : ∀ j : Fin 2, IsFilteredPreBrownianReal ℱ (W j) P)
      (A₀ : Matrix (Fin 2) (Fin 2) ℝ)
      (b : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))
      (G : Matrix (Fin 2) (Fin 2) ℝ)
      (u : ℝ → EuclideanSpace ℝ (Fin 1))
      (x₀ : Ω → EuclideanSpace ℝ (Fin 2)) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)),
      Nontrivial Ω ∧
      IsAdmissibleControl Set.univ 1 u ∧
      IsControlledSDESolution ℱ W P hW
        (fun x v ↦ WithLp.toLp 2 (A₀ *ᵥ x.ofLp) + b v) (fun _ _ ↦ G) u 1 x₀ X ∧
      IsStatLinTrajectory (fun x v ↦ WithLp.toLp 2 (A₀ *ᵥ x.ofLp) + b v) (fun _ _ ↦ G)
        u 1 (meanVec P x₀) (covMat P x₀) (trueMean P X) (trueCov P X) ∧
      stochRobustCost P (fun x ↦ x.ofLp ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x.ofLp))
          (fun x v ↦ x.ofLp ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x.ofLp) + ‖v‖ ^ 2)
          1 1 1 X u =
        statLinCost (fun x ↦ x.ofLp ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x.ofLp))
          (fun x v ↦ x.ofLp ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x.ofLp) + ‖v‖ ^ 2)
          2 (fun _ ↦ 2) 1 (trueMean P X) (trueCov P X) u := by
  let Ω := MultiWienerSpace (Fin 2)
  let P := multiWienerMeasure (Fin 2)
  let ℱ := multiWienerFiltration (Fin 2)
  let W := multiWienerCoord (κ := Fin 2)
  let hW := fun j : Fin 2 ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 2) j
  have hW_cont : ∀ j : Fin 2, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω) :=
    fun j ↦ .of_forall (continuous_multiWienerCoord j)
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
  let b : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
    fun v ↦ WithLp.toLp 2 ![0, v.ofLp 0]
  let G : Matrix (Fin 2) (Fin 2) ℝ := 1
  let u₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ u₀
  let x₀_vec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let x₀ : Ω → EuclideanSpace ℝ (Fin 2) := fun _ ↦ x₀_vec
  let A_t : ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ if (t : ℝ) ≤ 1 then A₀ else 0
  let b_t : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) :=
    fun t _ ↦ if (t : ℝ) ≤ 1 then b u₀ else 0
  let C_t : Fin 2 → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 0
  let σ_t : Fin 2 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) :=
    fun j t _ ↦ if (t : ℝ) ≤ 1 then WithLp.toLp 2 (fun i ↦ G i j) else 0
  have hA_meas : Measurable A_t :=
    measurable_const.ite (NNReal.continuous_coe.measurable measurableSet_Iic) measurable_const
  have hA_bdd : ∀ T : ℝ≥0, ∀ i j : Fin 2, BddAbove ((fun s ↦ |A_t s i j|) '' Set.Icc 0 T) :=
    fun _ i j ↦ ⟨|A₀ i j|, by
      rintro _ ⟨s, _, rfl⟩; dsimp only [A_t]; split_ifs <;> simp [abs_nonneg]⟩
  have hb_bi : ∀ i : Fin 2, BrownianIntegrable ℱ P (fun s ω ↦ (b_t s ω).ofLp i) := by
    intro i
    have hpred : IsStronglyPredictable ℱ (fun s (_ : Ω) ↦ (b_t s (fun _ _ ↦ 0)).ofLp i) := by
      have hm : Measurable (fun s : ℝ≥0 ↦ (b_t s (fun _ _ ↦ 0)).ofLp i) := by
        have heq : (fun s : ℝ≥0 ↦ (b_t s (fun _ _ ↦ 0)).ofLp i) =
            fun s : ℝ≥0 ↦ if (s : ℝ) ≤ 1 then (b u₀).ofLp i else 0 := by
          ext s; dsimp only [b_t]; split_ifs <;> simp
        rw [heq]
        exact measurable_const.ite (NNReal.continuous_coe.measurable measurableSet_Iic)
          measurable_const
      exact (hm.comp ℱ.measurable_fst_predictable).stronglyMeasurable
    refine ⟨hpred, fun T ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
    refine MemLp.of_bound (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
        |(b u₀).ofLp i| (.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry_def, b_t]
    split_ifs <;> simp [Real.norm_eq_abs, abs_nonneg]
  have hC_meas : ∀ j : Fin 2, Measurable (C_t j) := fun _ ↦ measurable_const
  have hC_bdd : ∀ T : ℝ≥0, ∀ j i k' : Fin 2,
      BddAbove ((fun s ↦ |C_t j s i k'|) '' Set.Icc 0 T) :=
    fun _ _ _ _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp [C_t]⟩
  have hσ_bi : ∀ j : Fin 2, ∀ i : Fin 2, BrownianIntegrable ℱ P (fun s ω ↦ (σ_t j s ω).ofLp i) := by
    intro j i
    have hpred : IsStronglyPredictable ℱ (fun s (_ : Ω) ↦ (σ_t j s (fun _ _ ↦ 0)).ofLp i) := by
      have hm : Measurable (fun s : ℝ≥0 ↦ (σ_t j s (fun _ _ ↦ 0)).ofLp i) := by
        have heq : (fun s : ℝ≥0 ↦ (σ_t j s (fun _ _ ↦ 0)).ofLp i) =
            fun s : ℝ≥0 ↦ if (s : ℝ) ≤ 1 then G i j else 0 := by
          ext s; dsimp only [σ_t]; split_ifs <;> simp
        rw [heq]
        exact measurable_const.ite (NNReal.continuous_coe.measurable measurableSet_Iic)
          measurable_const
      exact (hm.comp ℱ.measurable_fst_predictable).stronglyMeasurable
    refine ⟨hpred, fun T ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
    refine MemLp.of_bound (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
        |G i j| (.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry_def, σ_t]
    split_ifs <;> simp [Real.norm_eq_abs, abs_nonneg]
  let X := linearItoSDE ℱ W P hW A_t b_t C_t σ_t x₀
  have hlin : IsLinearItoSDESolution ℱ W P hW A_t b_t C_t σ_t x₀ X :=
    isLinearItoSDESolution_linearItoSDE hW hW_cont hA_meas hA_bdd hb_bi hC_meas hC_bdd hσ_bi
      stronglyMeasurable_const (memLp_const x₀_vec)
  have hX_sde : IsControlledSDESolution ℱ W P hW
      (fun x v ↦ WithLp.toLp 2 (A₀ *ᵥ x.ofLp) + b v) (fun _ _ ↦ G) u 1 x₀ X := by
    refine ⟨by norm_num, fun i ↦ ?_⟩
    have hi := hlin i
    convert hi using 1 <;> funext <;> simp only [clampedDrift_def, clampedDispersion_def, A_t,
      b_t, C_t, σ_t, u, Matrix.zero_mulVec, Pi.zero_apply, zero_add]; split_ifs <;> simp
  have hA_int : IntegrableOn (fun _ : ℝ ↦ A₀) (Set.Icc 0 1) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hψ : IsQuadraticStateCost
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x.ofLp))
      1 :=
    ⟨Matrix.PosSemidef.one.isHermitian.isSymm, 0, 0, fun x ↦ by simp⟩
  have hL : IsQuadraticRunningCost
      (fun (x : EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 1)) ↦
        x.ofLp ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x.ofLp) + ‖v‖ ^ 2)
      (fun _ ↦ 1) :=
    ⟨fun _ ↦ Matrix.PosSemidef.one.isHermitian.isSymm, fun _ ↦ 0, fun v ↦ ‖v‖ ^ 2,
      fun x v ↦ by simp⟩
  have hψ_int : Integrable
      (fun ω ↦ (X (1 : ℝ).toNNReal ω).ofLp ⬝ᵥ
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (X (1 : ℝ).toNNReal ω).ofLp)) P := by
    have hXc := ProbabilityTheory.memLp_two_euclidean_iff.mp (hX_sde.memLp 1)
    have hrew : (fun ω ↦ (X (1 : ℝ).toNNReal ω).ofLp ⬝ᵥ
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (X (1 : ℝ).toNNReal ω).ofLp)) =
        fun ω ↦ ∑ i : Fin 2, ((X (1 : ℝ).toNNReal ω).ofLp i) ^ 2 := by
      ext ω; simp [dotProduct, Matrix.one_mulVec, sq]
    rw [hrew]
    exact integrable_finsetSum Finset.univ fun i _ ↦ (hXc i).integrable_sq
  have hL_prod : Integrable
      (Function.uncurry fun t (ω : Ω) ↦
        (X t.toNNReal ω).ofLp ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (X t.toNNReal ω).ofLp) +
          ‖u t‖ ^ 2)
      ((volume.restrict (Set.Ioc 0 1)).prod P) := by
    let μ := (volume.restrict (Set.Ioc (0 : ℝ) 1)).prod P
    have hX_sq (i : Fin 2) : Integrable
        (Function.uncurry fun t (ω : Ω) ↦ ((X t.toNNReal ω).ofLp i) ^ 2) μ := by
      have hsq_nn : Integrable (fun p : ℝ≥0 × Ω ↦ ((X p.1 p.2).ofLp i) ^ 2)
          ((timeMeasure (1 : ℝ≥0)).prod P) :=
        ((hX_sde.isVectorMultiItoProcess.coord i).memLp_timeMeasure hW_cont 1).integrable_sq
      let emb : MeasurableEmbedding (fun p : ℝ≥0 × Ω ↦ ((p.1 : ℝ), p.2)) :=
        NNReal.isClosedEmbedding_coe.measurableEmbedding.prodMap MeasurableEmbedding.id
      have hmap_tm : (timeMeasure (1 : ℝ≥0)).map ((↑) : ℝ≥0 → ℝ) =
          volume.restrict (Set.Ioc (0 : ℝ) 1) := by
        have hsub : Set.Ioc (0 : ℝ) (1 : ℝ≥0) ⊆ Set.Ici (0 : ℝ) := fun r hr ↦ hr.1.le
        rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc,
          NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe,
          Measure.restrict_restrict measurableSet_Ici, Set.inter_eq_right.mpr hsub,
          NNReal.coe_one]
      have hmap_prod : ((timeMeasure (1 : ℝ≥0)).prod P).map
          (fun p : ℝ≥0 × Ω ↦ ((p.1 : ℝ), p.2)) = μ := by
        change ((timeMeasure (1 : ℝ≥0)).prod P).map (Prod.map ((↑) : ℝ≥0 → ℝ) id) = μ
        rw [← Measure.map_prod_map _ _ NNReal.continuous_coe.measurable measurable_id,
          hmap_tm, Measure.map_id]
      rw [← hmap_prod]
      refine emb.integrable_map_iff.mpr ?_
      simpa only [Function.comp_def, Function.uncurry_apply_pair, Real.toNNReal_coe] using hsq_nn
    have hrew : (Function.uncurry fun t (ω : Ω) ↦
        (X t.toNNReal ω).ofLp ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (X t.toNNReal ω).ofLp) +
          ‖u t‖ ^ 2) =
        fun p : ℝ × Ω ↦ (∑ i : Fin 2, ((X p.1.toNNReal p.2).ofLp i) ^ 2) + ‖u₀‖ ^ 2 := by
      ext ⟨t, ω⟩; simp [dotProduct, Matrix.one_mulVec, sq, u]
    rw [hrew]
    have hfin : IsFiniteMeasure μ := by infer_instance
    exact (integrable_finsetSum Finset.univ fun i _ ↦ hX_sq i).add (integrable_const _)
  have hm_cont := hX_sde.continuous_trueMean hW_cont
  have hP_cont := hX_sde.continuous_trueCov hW_cont isCrossOrthogonalBrownian_multiWienerCoord
  have hLm_int : IntervalIntegrable
      (fun t ↦ (trueMean P X t).ofLp ⬝ᵥ
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (trueMean P X t).ofLp) + ‖u t‖ ^ 2)
      volume 0 1 := by
    have hc : Continuous (fun t : ℝ ↦ (trueMean P X t).ofLp ⬝ᵥ
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (trueMean P X t).ofLp) + ‖u t‖ ^ 2) := by
      have h1 : Continuous (fun t : ℝ ↦
          ∑ i : Fin 2, ((trueMean P X t).ofLp i) ^ 2 + ‖u₀‖ ^ 2) := by
        refine (continuous_finsetSum Finset.univ fun i _ ↦ ?_).add continuous_const
        exact ((euclideanCoordCLM i).continuous.comp hm_cont).pow 2
      simpa only [dotProduct, Matrix.one_mulVec, sq, u] using h1
    exact hc.intervalIntegrable 0 1
  have hQL_int : IntervalIntegrable
      (fun t ↦ ((1 : Matrix (Fin 2) (Fin 2) ℝ) * trueCov P X t).trace) volume 0 1 := by
    have hc : Continuous (fun t : ℝ ↦ ((1 : Matrix (Fin 2) (Fin 2) ℝ) * trueCov P X t).trace) := by
      simp only [Matrix.one_mul, Matrix.trace, Matrix.diag_apply]
      exact continuous_finsetSum Finset.univ fun i _ ↦
        (continuous_apply i).comp ((continuous_apply i).comp hP_cont)
    exact hc.intervalIntegrable 0 1
  obtain ⟨hstat, hcost⟩ := stochRobustCost_eq_statLinCost_of_affine hW_cont
    isCrossOrthogonalBrownian_multiWienerCoord (fun _ ↦ A₀) b (fun _ ↦ G) hψ hL 1 1 hA_int
    hX_sde hψ_int hL_prod hLm_int hQL_int hQL_int
  have hcost' : stochRobustCost P
        (fun x ↦ x.ofLp ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x.ofLp))
        (fun x v ↦ x.ofLp ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x.ofLp) + ‖v‖ ^ 2)
        1 1 1 X u =
      statLinCost (fun x ↦ x.ofLp ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x.ofLp))
        (fun x v ↦ x.ofLp ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x.ofLp) + ‖v‖ ^ 2)
        2 (fun _ ↦ 2) 1 (trueMean P X) (trueCov P X) u := by
    simpa only [one_add_one_eq_two] using hcost
  refine ⟨Ω, inferInstance, P, inferInstance, ℱ, W, hW, A₀, b, G, u, x₀, X, ?_,
    isAdmissibleControl_const zero_le_one (Set.mem_univ u₀), hX_sde, hstat, hcost'⟩
  exact ⟨fun _ _ ↦ 0, fun _ _ ↦ ContinuousMap.const unitInterval 1,
    fun h ↦ zero_ne_one (congrArg (fun f : Ω ↦ f 0 0 0) h)⟩

end arxiv_2303_01288

end Papers




