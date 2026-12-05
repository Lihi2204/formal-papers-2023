module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Lu, Daniel M. Tartakovsky, "Learning
   Nonautonomous Systems via Dynamic Mode Decomposition", arXiv:2306.15618 (v1),
   https://arxiv.org/abs/2306.15618. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Topology.Algebra.Order.Floor
public import Papers.arxiv_2306_15618.ManifoldInterp
public import Papers.arxiv_2306_15618.ModifiedSystem
public import Papers.arxiv_2306_15618.OfflineDMD

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.ODE.Gronwall

/-!
# Section 4 Benchmark Dynamical Systems and Observables

Formalizes in Lean under standard Lean axioms the four numerical benchmark systems, three-point
Cartesian grids, and observable dictionaries for Hannah Lu and Daniel M. Tartakovsky, *Learning
Nonautonomous Systems via Dynamic Mode Decomposition* (`arXiv:2306.15618v1`).

## Main declarations

* `threePointNode`, `cartesianThreeGrid`, `card_cartesianThreeGridIndex`,
  `card_cartesianThreeGridSnapshots`, `card_scalarSource_trainingPairs`,
  `card_predatorPrey_trainingPairs`, `card_forcedOscillator_trainingPairs`,
  `card_heatEquation_trainingPairs`: three-point grids and snapshot-pair counts ($1458$, $243$,
  $2187$, $54675$).
* `scalarSourceField`, `quadraticPairBasis`, `scalarSourceExactCurve`, `scalarQuadDict`,
  `scalarAugmentedQuadDict`: linear scalar ODE, exact solution, Koopman invariance comparisons.
* `predatorPreyField`, `predatorPreyDict`, `predatorPrey_sum_hasDerivAt`: controlled
  Lotka–Volterra model, nine-monomial cubic dictionary, and population-sum identity.
* `forcedOscillatorField`, `existsUnique_forcedOscillator_modified`,
  `exists_forcedOscillator_local_affine_step`, `oscillatorAffineDict`: forced oscillator
  existence-uniqueness, affine step decomposition, and Koopman invariance.
* `heatGaussianSource`, `sawtoothAmplitude`, `dirichletLaplacian1D`, `semiDiscreteHeatField`,
  `inner_semiDiscreteHeatField_zero_nonpos`: 1D heat equation with Gaussian source and sawtooth
  amplitude, positive-semidefinite Dirichlet Laplacian, $L^2$ dissipation, and Carathéodory
  existence-uniqueness.

## Source correspondence

* `\label{sec:4}`,
  `\label{eq:4-4}`: see the declarations above for each benchmark model and its dictionary.

## Formalization Notes

None.
-/

@[expose] public section

open Function MeasureTheory Set
open scoped InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2306_15618

/-! ### 1. Shared Euclidean State-Space Helpers -/

private theorem norm_stateSpace_one (x : StateSpace 1) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]; simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
    Finset.sum_singleton, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
private theorem dist_stateSpace_one (x y : StateSpace 1) : dist x y = |x 0 - y 0| := by
  rw [dist_eq_norm, norm_stateSpace_one]; rfl
private theorem abs_apply_le_norm_stateSpace {nS : ℕ} (x : StateSpace nS) (i : Fin nS) :
    |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
private theorem norm_stateSpace_two_le_sum (v : StateSpace 2) : ‖v‖ ≤ |v 0| + |v 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hsq : ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 ≤ (|v 0| + |v 1|) ^ 2 := by
    simp only [Real.norm_eq_abs]
    nlinarith [sq_abs (v 0), sq_abs (v 1), abs_nonneg (v 0), abs_nonneg (v 1)]
  calc √(‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) ≤ √((|v 0| + |v 1|) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = |v 0| + |v 1| := Real.sqrt_sq (by positivity)
private noncomputable def stateSpaceOneCLM : ℝ →L[ℝ] StateSpace 1 :=
  LinearMap.toContinuousLinearMap
    (LinearMap.mk ⟨fun c ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ c), fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl)
private theorem stateSpaceOneCLM_apply (c : ℝ) :
    stateSpaceOneCLM c = WithLp.toLp 2 (fun _ : Fin 1 ↦ c) := rfl
private noncomputable def stateSpaceCoordCLM {nS : ℕ} (i : Fin nS) : StateSpace nS →L[ℝ] ℝ :=
  EuclideanSpace.proj i
private theorem hasDerivAt_stateSpace_coord {nS : ℕ} {S : ℝ → StateSpace nS} {v : StateSpace nS}
    {t : ℝ} (hS : HasDerivAt S v t) (i : Fin nS) : HasDerivAt (fun τ ↦ S τ i) (v i) t :=
  (stateSpaceCoordCLM i).hasFDerivAt.comp_hasDerivAt t hS
private theorem continuous_stateSpace_of_coord {nS : ℕ} {α : Type*} [TopologicalSpace α]
    {f : α → StateSpace nS} (hf : ∀ i, Continuous fun a ↦ f a i) : Continuous f :=
  (PiLp.continuous_toLp 2 (fun _ : Fin nS ↦ ℝ)).comp (continuous_pi hf)
private theorem continuous_stateSpace2 {α : Type*} [TopologicalSpace α] {f₀ f₁ : α → ℝ}
    (h₀ : Continuous f₀) (h₁ : Continuous f₁) :
    Continuous fun a ↦ (WithLp.toLp 2 ![f₀ a, f₁ a] : StateSpace 2) :=
  continuous_stateSpace_of_coord fun i ↦ by fin_cases i <;> assumption

/-! ### 2. Three-Point Cartesian Parameter Grids & Dataset Counts -/

/-- Three-point nodal grid $[a, (a + b) / 2, b]^\top$ on $[a, b]$. -/
noncomputable def threePointNode (a b : ℝ) : Fin 3 → ℝ := ![a, (a + b) / 2, b]
/-- Definitional unfolding of `threePointNode`. -/
theorem threePointNode_def (a b : ℝ) : threePointNode a b = ![a, (a + b) / 2, b] := rfl
/-- Left endpoint evaluation of `threePointNode`. -/
@[simp, grind =] theorem threePointNode_zero (a b : ℝ) : threePointNode a b 0 = a := rfl
/-- Midpoint evaluation of `threePointNode`. -/
@[simp, grind =] theorem threePointNode_one (a b : ℝ) : threePointNode a b 1 = (a + b) / 2 := rfl
/-- Right endpoint evaluation of `threePointNode`. -/
@[simp, grind =] theorem threePointNode_two (a b : ℝ) : threePointNode a b 2 = b := rfl
/-- Every node of `threePointNode a b` lies in $[a, b]$ whenever $a \le b$. -/
theorem threePointNode_mem_Icc {a b : ℝ} (hab : a ≤ b) (i : Fin 3) :
    threePointNode a b i ∈ Icc a b := by
  fin_cases i <;> dsimp [threePointNode] <;> constructor <;> linarith
/-- When $a < b$, `threePointNode a b` is strictly increasing. -/
theorem threePointNode_strictMono {a b : ℝ} (hab : a < b) : StrictMono (threePointNode a b) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [threePointNode] <;> linarith

/-- Cartesian three-point grid across $\prod_j [\mathrm{lo}_j, \mathrm{hi}_j]$. -/
noncomputable def cartesianThreeGrid {nPar : ℕ} (lo hi : Fin nPar → ℝ)
    (idx : Fin nPar → Fin 3) : Fin nPar → ℝ := fun j ↦ threePointNode (lo j) (hi j) (idx j)
/-- Definitional unfolding of `cartesianThreeGrid`. -/
theorem cartesianThreeGrid_def {nPar : ℕ} (lo hi : Fin nPar → ℝ) (idx : Fin nPar → Fin 3) :
    cartesianThreeGrid lo hi idx = fun j ↦ threePointNode (lo j) (hi j) (idx j) := rfl
/-- Coordinatewise evaluation of `cartesianThreeGrid`. -/
@[simp, grind =] theorem cartesianThreeGrid_apply {nPar : ℕ} (lo hi : Fin nPar → ℝ)
    (idx : Fin nPar → Fin 3) (j : Fin nPar) :
    cartesianThreeGrid lo hi idx j = threePointNode (lo j) (hi j) (idx j) := rfl
/-- Box containment for `cartesianThreeGrid lo hi` when $\mathrm{lo}_j \le \mathrm{hi}_j$. -/
theorem cartesianThreeGrid_mem_Icc {nPar : ℕ} {lo hi : Fin nPar → ℝ}
    (hle : ∀ j, lo j ≤ hi j) (idx : Fin nPar → Fin 3) (j : Fin nPar) :
    cartesianThreeGrid lo hi idx j ∈ Icc (lo j) (hi j) := threePointNode_mem_Icc (hle j) (idx j)
/-- Injectivity of `cartesianThreeGrid lo hi` when $\mathrm{lo}_j < \mathrm{hi}_j$ everywhere. -/
theorem cartesianThreeGrid_injective {nPar : ℕ} {lo hi : Fin nPar → ℝ}
    (hlt : ∀ j, lo j < hi j) : Function.Injective (cartesianThreeGrid lo hi) :=
  fun _ _ h ↦ funext fun j ↦ (threePointNode_strictMono (hlt j)).injective (congrFun h j)
/-- Parameter-grid cardinality $3^{N_{\mathrm{par}}}$. -/
theorem card_cartesianThreeGridIndex (nPar : ℕ) : Fintype.card (Fin nPar → Fin 3) = 3 ^ nPar := by
  simp [Fintype.card_fin]
/-- Snapshot-pair cardinality $3^{N_{\mathrm{par}}} N_{\mathrm{snap}}$. -/
theorem card_cartesianThreeGridSnapshots (nPar nSnap : ℕ) :
    Fintype.card ((Fin nPar → Fin 3) × Fin nSnap) = 3 ^ nPar * nSnap := by
  simp [Fintype.card_prod, Fintype.card_fin]

/-- Lower bound for $[-5, 5]^6$. -/
noncomputable def scalarSourceBoxLo : Fin 6 → ℝ := fun _ ↦ -5
/-- Upper bound for $[-5, 5]^6$. -/
noncomputable def scalarSourceBoxHi : Fin 6 → ℝ := fun _ ↦ 5
/-- Training-pair count ($2 \cdot 3^6 = 1458$) for the linear scalar benchmark. -/
theorem card_scalarSource_trainingPairs :
    Fintype.card ((Fin 6 → Fin 3) × Fin 2) = 1458 := by simp [Fintype.card_prod, Fintype.card_fin]
/-- Lower bound for $[0, 5]^3$. -/
noncomputable def predatorPreyBoxLo : Fin 3 → ℝ := fun _ ↦ 0
/-- Upper bound for $[0, 5]^3$. -/
noncomputable def predatorPreyBoxHi : Fin 3 → ℝ := fun _ ↦ 5
/-- Training-pair count ($9 \cdot 3^3 = 243$) for the predator–prey benchmark. -/
theorem card_predatorPrey_trainingPairs :
    Fintype.card ((Fin 3 → Fin 3) × Fin 9) = 243 := by simp [Fintype.card_prod, Fintype.card_fin]
/-- Lower bound for $[-1, 1]^6$. -/
noncomputable def forcedOscillatorBoxLo : Fin 6 → ℝ := fun _ ↦ -1
/-- Upper bound for $[-1, 1]^6$. -/
noncomputable def forcedOscillatorBoxHi : Fin 6 → ℝ := fun _ ↦ 1
/-- Training-pair count ($3 \cdot 3^6 = 2187$) for the forced oscillator benchmark. -/
theorem card_forcedOscillator_trainingPairs :
    Fintype.card ((Fin 6 → Fin 3) × Fin 3) = 2187 := by simp [Fintype.card_prod, Fintype.card_fin]
/-- Lower bound for $[0, 1]^5 \times [0, 3] \times [0.05, 0.5]$. -/
noncomputable def heatEquationBoxLo : Fin 7 → ℝ := ![0, 0, 0, 0, 0, 0, 1 / 20]
/-- Upper bound for $[0, 1]^5 \times [0, 3] \times [0.05, 0.5]$. -/
noncomputable def heatEquationBoxHi : Fin 7 → ℝ := ![1, 1, 1, 1, 1, 3, 1 / 2]
/-- Training-pair count ($25 \cdot 3^7 = 54675$) for the 1D heat equation benchmark. -/
theorem card_heatEquation_trainingPairs :
    Fintype.card ((Fin 7 → Fin 3) × Fin 25) = 54675 := by simp [Fintype.card_prod, Fintype.card_fin]

/-- Box containment and injectivity of all four concrete Cartesian parameter grids. -/
theorem benchmarkCartesianGrids_mem_and_injective :
    (∀ idx j, cartesianThreeGrid scalarSourceBoxLo scalarSourceBoxHi idx j ∈ Icc (-5) 5) ∧
    Function.Injective (cartesianThreeGrid scalarSourceBoxLo scalarSourceBoxHi) ∧
    (∀ idx j, cartesianThreeGrid predatorPreyBoxLo predatorPreyBoxHi idx j ∈ Icc 0 5) ∧
    Function.Injective (cartesianThreeGrid predatorPreyBoxLo predatorPreyBoxHi) ∧
    (∀ idx j,
      cartesianThreeGrid forcedOscillatorBoxLo forcedOscillatorBoxHi idx j ∈ Icc (-1) 1) ∧
    Function.Injective (cartesianThreeGrid forcedOscillatorBoxLo forcedOscillatorBoxHi) ∧
    (∀ idx j, cartesianThreeGrid heatEquationBoxLo heatEquationBoxHi idx j ∈
        Icc (heatEquationBoxLo j) (heatEquationBoxHi j)) ∧
    Function.Injective (cartesianThreeGrid heatEquationBoxLo heatEquationBoxHi) := by
  have h1 : ∀ j, scalarSourceBoxLo j < scalarSourceBoxHi j :=
    fun _ ↦ by norm_num [scalarSourceBoxLo, scalarSourceBoxHi]
  have h2 : ∀ j, predatorPreyBoxLo j < predatorPreyBoxHi j :=
    fun _ ↦ by norm_num [predatorPreyBoxLo, predatorPreyBoxHi]
  have h3 : ∀ j, forcedOscillatorBoxLo j < forcedOscillatorBoxHi j :=
    fun _ ↦ by norm_num [forcedOscillatorBoxLo, forcedOscillatorBoxHi]
  have h4 : ∀ j, heatEquationBoxLo j < heatEquationBoxHi j :=
    fun j ↦ by fin_cases j <;> simp [heatEquationBoxLo, heatEquationBoxHi]; norm_num
  exact ⟨fun idx j ↦ cartesianThreeGrid_mem_Icc (fun j ↦ (h1 j).le) idx j,
    cartesianThreeGrid_injective h1,
    fun idx j ↦ cartesianThreeGrid_mem_Icc (fun j ↦ (h2 j).le) idx j,
    cartesianThreeGrid_injective h2,
    fun idx j ↦ cartesianThreeGrid_mem_Icc (fun j ↦ (h3 j).le) idx j,
    cartesianThreeGrid_injective h3,
    fun idx j ↦ cartesianThreeGrid_mem_Icc (fun j ↦ (h4 j).le) idx j,
    cartesianThreeGrid_injective h4⟩

/-! ### 3. Linear Scalar Equation with Source -/

/-- Vector field $\Phi(S, (\alpha, \beta)) = -\alpha S + \beta$ on `StateSpace 1`. -/
noncomputable def scalarSourceField (S : StateSpace 1) (u : EuclideanSpace ℝ (Fin 2)) :
    StateSpace 1 := WithLp.toLp 2 fun _ ↦ -(u 0) * S 0 + u 1
/-- Definitional unfolding of `scalarSourceField`. -/
theorem scalarSourceField_def (S : StateSpace 1) (u : EuclideanSpace ℝ (Fin 2)) :
    scalarSourceField S u = WithLp.toLp 2 fun _ ↦ -(u 0) * S 0 + u 1 := rfl
/-- Coordinate evaluation of `scalarSourceField`. -/
@[simp, grind =] theorem scalarSourceField_apply (S : StateSpace 1)
    (u : EuclideanSpace ℝ (Fin 2)) : scalarSourceField S u 0 = -(u 0) * S 0 + u 1 := rfl
/-- Joint continuity of `scalarSourceField`. -/
theorem continuous_scalarSourceField : Continuous (uncurry scalarSourceField) :=
  continuous_stateSpace_of_coord fun _ ↦ by
    change Continuous fun q : StateSpace 1 × EuclideanSpace ℝ (Fin 2) ↦ -(q.2 0) * q.1 0 + q.2 1
    fun_prop

/-- State-Lipschitz bound for `scalarSourceField · u` whenever $|u_0| \le M$. -/
theorem lipschitzWith_scalarSourceField_of_abs_le {M : ℝ} {u : EuclideanSpace ℝ (Fin 2)}
    (hu : |u 0| ≤ M) : LipschitzWith M.toNNReal (fun S ↦ scalarSourceField S u) := by
  refine LipschitzWith.of_dist_le_mul fun S₁ S₂ ↦ ?_
  rw [dist_stateSpace_one, dist_stateSpace_one]; simp only [scalarSourceField_apply]
  rw [show -(u 0) * S₁ 0 + u 1 - (-(u 0) * S₂ 0 + u 1) = -(u 0) * (S₁ 0 - S₂ 0) by ring,
    abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_right (hu.trans (Real.le_coe_toNNReal M)) (abs_nonneg _)

/-- Six-element quadratic local basis on $\mathbb{R}^2$ for pairs $(\alpha, \beta)$. -/
noncomputable def quadraticPairBasis : Fin 6 → ℝ → EuclideanSpace ℝ (Fin 2) :=
  ![fun _ ↦ WithLp.toLp 2 ![1, 0], fun τ ↦ WithLp.toLp 2 ![τ, 0],
    fun τ ↦ WithLp.toLp 2 ![τ ^ 2, 0], fun _ ↦ WithLp.toLp 2 ![0, 1],
    fun τ ↦ WithLp.toLp 2 ![0, τ], fun τ ↦ WithLp.toLp 2 ![0, τ ^ 2]]
/-- Continuity of each `quadraticPairBasis` element on $\mathbb{R}$. -/
theorem continuous_quadraticPairBasis (j : Fin 6) : Continuous (quadraticPairBasis j) := by
  fin_cases j
  · exact continuous_stateSpace2 continuous_const continuous_const
  · exact continuous_stateSpace2 continuous_id continuous_const
  · exact continuous_stateSpace2 (continuous_pow 2) continuous_const
  · exact continuous_stateSpace2 continuous_const continuous_const
  · exact continuous_stateSpace2 continuous_const continuous_id
  · exact continuous_stateSpace2 continuous_const (continuous_pow 2)
/-- Continuity of `quadraticPairBasis` on $[0, \Delta t]$. -/
theorem continuousOn_quadraticPairBasis (dt : ℝ) (j : Fin 6) :
    ContinuousOn (quadraticPairBasis j) (Icc 0 dt) := (continuous_quadraticPairBasis j).continuousOn
/-- First coordinate of `localParamInput quadraticPairBasis p_k τ`. -/
theorem localParamInput_quadraticPairBasis_apply_zero (p_k : Fin 6 → ℝ) (τ : ℝ) :
    (localParamInput quadraticPairBasis p_k τ) 0 = p_k 0 + p_k 1 * τ + p_k 2 * τ ^ 2 := by
  rw [localParamInput_def]; simp [quadraticPairBasis, Fin.sum_univ_six]
/-- Second coordinate of `localParamInput quadraticPairBasis p_k τ`. -/
theorem localParamInput_quadraticPairBasis_apply_one (p_k : Fin 6 → ℝ) (τ : ℝ) :
    (localParamInput quadraticPairBasis p_k τ) 1 = p_k 3 + p_k 4 * τ + p_k 5 * τ ^ 2 := by
  rw [localParamInput_def]; simp [quadraticPairBasis, Fin.sum_univ_six]

/-- Test damping $\alpha(t) = \sin(4t) + 1$ for the linear scalar benchmark. -/
noncomputable def scalarTestAlpha (t : ℝ) : ℝ := Real.sin (4 * t) + 1
/-- Test source $\beta(t) = \cos(t^2 / 1000)$ for the linear scalar benchmark. -/
noncomputable def scalarTestBeta (t : ℝ) : ℝ := Real.cos (t ^ 2 / 1000)
/-- Combined vector-valued test input $(\alpha(t), \beta(t))$ for the linear scalar benchmark. -/
noncomputable def scalarTestInput (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![scalarTestAlpha t, scalarTestBeta t]
/-- Continuity of `scalarTestInput` on $\mathbb{R}$. -/
theorem continuous_scalarTestInput : Continuous scalarTestInput :=
  continuous_stateSpace2 (by unfold scalarTestAlpha; fun_prop) (by unfold scalarTestBeta; fun_prop)
/-- Pointwise bounds $0 \le \alpha(t) \le 2$ and $|\beta(t)| \le 1$ on `scalarTestInput`. -/
theorem scalarTestInput_bounds (t : ℝ) :
    0 ≤ scalarTestAlpha t ∧ scalarTestAlpha t ≤ 2 ∧ |scalarTestBeta t| ≤ 1 := by
  simp only [scalarTestAlpha, scalarTestBeta]
  exact ⟨by linarith [Real.neg_one_le_sin (4 * t)], by linarith [Real.sin_le_one (4 * t)],
    Real.abs_cos_le_one _⟩

/-- Explicit scalar integrating-factor variation-of-constants formula. -/
noncomputable def scalarSourceExactVal (α β : ℝ → ℝ) (S₀ t : ℝ) : ℝ :=
  Real.exp (-∫ τ in (0 : ℝ)..t, α τ) *
    (S₀ + ∫ s in (0 : ℝ)..t, Real.exp (∫ τ in (0 : ℝ)..s, α τ) * β s)
/-- State-space curve on `StateSpace 1` given by `scalarSourceExactVal`. -/
noncomputable def scalarSourceExactCurve (α β : ℝ → ℝ) (S₀ t : ℝ) : StateSpace 1 :=
  WithLp.toLp 2 fun _ ↦ scalarSourceExactVal α β S₀ t

/-- Exact classical derivative of `scalarSourceExactVal` for continuous $\alpha, \beta$. -/
theorem hasDerivAt_scalarSourceExactVal {α β : ℝ → ℝ} (hα : Continuous α) (hβ : Continuous β)
    (S₀ t : ℝ) :
    HasDerivAt (scalarSourceExactVal α β S₀) (-(α t) * scalarSourceExactVal α β S₀ t + β t) t := by
  let A : ℝ → ℝ := fun u ↦ ∫ τ in (0 : ℝ)..u, α τ
  have hA : ∀ u, HasDerivAt A (α u) u := fun u ↦ (hα.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hA_cont : Continuous A := continuous_iff_continuousAt.mpr fun u ↦ (hA u).continuousAt
  let f : ℝ → ℝ := fun s ↦ Real.exp (A s) * β s
  have hB : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, f s) (f t) t :=
    (((Real.continuous_exp.comp hA_cont).mul hβ).integral_hasStrictDerivAt 0 t).hasDerivAt
  refine ((hA t).neg.exp.mul (hB.const_add S₀)).congr_deriv ?_
  have hcancel : Real.exp (-A t) * Real.exp (A t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  change (Real.exp (-A t) * -(α t)) * (S₀ + ∫ s in (0 : ℝ)..t, f s) +
      Real.exp (-A t) * (Real.exp (A t) * β t) =
    -(α t) * (Real.exp (-A t) * (S₀ + ∫ s in (0 : ℝ)..t, f s)) + β t
  calc _ = -(α t) * (Real.exp (-A t) * (S₀ + ∫ s in (0 : ℝ)..t, f s)) +
          (Real.exp (-A t) * Real.exp (A t)) * β t := by ring
    _ = _ := by rw [hcancel, one_mul]

/-- Exact `HasDerivAt` of `scalarSourceExactCurve` with respect to `scalarSourceField`. -/
theorem hasDerivAt_scalarSourceExactCurve {α β : ℝ → ℝ} (hα : Continuous α) (hβ : Continuous β)
    (S₀ t : ℝ) : HasDerivAt (scalarSourceExactCurve α β S₀)
      (scalarSourceField (scalarSourceExactCurve α β S₀ t) (WithLp.toLp 2 ![α t, β t])) t := by
  have h1 := stateSpaceOneCLM.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_scalarSourceExactVal hα hβ S₀ t)
  have hfn : (⇑stateSpaceOneCLM ∘ scalarSourceExactVal α β S₀) =
      scalarSourceExactCurve α β S₀ := rfl
  have hpt : stateSpaceOneCLM (-(α t) * scalarSourceExactVal α β S₀ t + β t) =
      scalarSourceField (scalarSourceExactCurve α β S₀ t) (WithLp.toLp 2 ![α t, β t]) := by
    ext i; rw [Subsingleton.elim i 0]
    simp [stateSpaceOneCLM_apply, scalarSourceExactCurve, scalarSourceField_apply]
  rwa [hfn, hpt] at h1

/-- For continuous $\alpha, \beta : \mathbb{R} \to \mathbb{R}$, `scalarSourceExactCurve` solves
`IsNonautonomousODESolution` on $[0, T]$. -/
theorem isNonautonomousODESolution_scalarSourceExactCurve {α β : ℝ → ℝ} (hα : Continuous α)
    (hβ : Continuous β) (S₀ T : ℝ) :
    IsNonautonomousODESolution scalarSourceField (fun τ ↦ WithLp.toLp 2 ![α τ, β τ])
      (WithLp.toLp 2 ![S₀]) T (scalarSourceExactCurve α β S₀) := by
  have hinit : scalarSourceExactCurve α β S₀ 0 = WithLp.toLp 2 ![S₀] := by
    ext i; rw [Subsingleton.elim i 0]; simp [scalarSourceExactCurve, scalarSourceExactVal]
  have hS_cont : Continuous (scalarSourceExactCurve α β S₀) :=
    continuous_stateSpace_of_coord fun _ ↦ continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_scalarSourceExactVal hα hβ S₀ t).continuousAt
  exact isNonautonomousODESolution_of_hasDerivAt hinit
    (continuous_scalarSourceField.comp (hS_cont.prodMk (continuous_stateSpace2 hα hβ))).continuousOn
    fun t _ ↦ hasDerivAt_scalarSourceExactCurve hα hβ S₀ t

/-- Uniqueness of solutions to the linear scalar ODE on $[0, T]$ for continuous $\alpha, \beta$. -/
theorem eqOn_scalarSource_of_isNonautonomousODESolution {α β : ℝ → ℝ} (hα : Continuous α)
    (hβ : Continuous β) (S₀ T : ℝ) {S : ℝ → StateSpace 1}
    (hS : IsNonautonomousODESolution scalarSourceField (fun τ ↦ WithLp.toLp 2 ![α τ, β τ])
      (WithLp.toLp 2 ![S₀]) T S) : EqOn S (scalarSourceExactCurve α β S₀) (Icc 0 T) := by
  have hEx := isNonautonomousODESolution_scalarSourceExactCurve hα hβ S₀ T
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hα.continuousOn (s := Icc 0 T))
  let L : ℝ := max M 0; have hL : 0 ≤ L := le_max_right M 0
  have hφ : ContinuousOn (fun r ↦ ‖S r - scalarSourceExactCurve α β S₀ r‖) (Icc 0 T) :=
    (hS.continuousOn.sub hEx.continuousOn).norm
  have hgr : ∀ r ∈ Icc 0 T, ‖S r - scalarSourceExactCurve α β S₀ r‖ ≤
      0 + L * ∫ τ in (0 : ℝ)..r, ‖S τ - scalarSourceExactCurve α β S₀ τ‖ := fun r hr ↦ by
    rw [zero_add, hS.eq_add_intervalIntegral hr, hEx.eq_add_intervalIntegral hr,
      add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (hS.intervalIntegrable hr) (hEx.intervalIntegrable hr)]
    refine (intervalIntegral.norm_integral_le_of_norm_le hr.1 ?_
      (((hφ.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1).const_mul L)).trans_eq
      (intervalIntegral.integral_const_mul _ _)
    filter_upwards with τ hτ
    have hLip := lipschitzWith_scalarSourceField_of_abs_le (M := L)
      (u := WithLp.toLp 2 ![α τ, β τ])
      (by simpa [L] using (hM τ ⟨hτ.1.le, hτ.2.trans hr.2⟩).trans (le_max_left M 0))
    simpa [dist_eq_norm, Real.coe_toNNReal L hL] using
      hLip.dist_le_mul (S τ) (scalarSourceExactCurve α β S₀ τ)
  intro t ht
  have hle := TauCeti.le_mul_exp_of_le_add_mul_integral hφ hL hgr t ht
  rw [zero_mul] at hle; exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- Existence and uniqueness of the linear scalar test trajectory with initial state $S_0 = 2$ on
$[0, T]$ ($0 \le T$). -/
theorem existsUnique_scalarSource_test_solution {T : ℝ} (hT : 0 ≤ T) :
    ∃! S_ref : C(Icc 0 T, StateSpace 1),
      IsNonautonomousODESolution scalarSourceField scalarTestInput
        (WithLp.toLp 2 ![2]) T (IccExtend hT S_ref) := by
  have hα : Continuous scalarTestAlpha := by unfold scalarTestAlpha; fun_prop
  have hβ : Continuous scalarTestBeta := by unfold scalarTestBeta; fun_prop
  have hEx := isNonautonomousODESolution_scalarSourceExactCurve hα hβ 2 T
  have hEq : scalarTestInput = fun τ ↦ WithLp.toLp 2 ![scalarTestAlpha τ, scalarTestBeta τ] := rfl
  let y : C(Icc 0 T, StateSpace 1) :=
    ⟨(Icc 0 T).domRestrict (scalarSourceExactCurve scalarTestAlpha scalarTestBeta 2),
      hEx.continuousOn.domRestrict⟩
  have hy_eq : EqOn (IccExtend hT y) (scalarSourceExactCurve scalarTestAlpha scalarTestBeta 2)
      (Icc 0 T) := fun t ht ↦ by rw [IccExtend_of_mem hT y ht]; rfl
  refine ⟨y, ?_, fun y' hy' ↦ ContinuousMap.ext fun t ↦ ?_⟩
  · rw [hEq]; refine ⟨y.continuous.Icc_extend'.continuousOn,
      by rw [hy_eq (left_mem_Icc.mpr hT), hEx.initial], fun t ht ↦ ?_⟩
    have hae : (fun τ ↦ scalarSourceField (IccExtend hT y τ)
        (WithLp.toLp 2 ![scalarTestAlpha τ, scalarTestBeta τ])) =ᵐ[volume.restrict (uIoc 0 t)]
        (fun τ ↦ scalarSourceField (scalarSourceExactCurve scalarTestAlpha scalarTestBeta 2 τ)
          (WithLp.toLp 2 ![scalarTestAlpha τ, scalarTestBeta τ])) := by
      have hsub : uIoc (0 : ℝ) t ⊆ Icc 0 T := by
        rw [uIoc_of_le ht.1]; exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with τ hτ; rw [hy_eq (hsub hτ)]
    refine ⟨(hEx.intervalIntegrable ht).congr_ae hae.symm, ?_⟩
    rw [hy_eq ht, hEx.eq_add_intervalIntegral ht]
    exact congrArg _ (intervalIntegral.integral_congr_ae_restrict hae.symm)
  · have hcon := eqOn_scalarSource_of_isNonautonomousODESolution hα hβ 2 T (hEq ▸ hy') t.2
    have hy'_val := hy_eq t.2
    rw [IccExtend_of_mem hT y' t.2] at hcon; rw [IccExtend_of_mem hT y t.2] at hy'_val
    exact hcon.trans hy'_val.symm

/-- Discrete-time affine scalar step map $S \mapsto \mu S + \eta$ on `StateSpace 1`. -/
noncomputable def scalarAffineStep (μ η : ℝ) (S : StateSpace 1) (_ : Unit) : StateSpace 1 :=
  WithLp.toLp 2 fun _ ↦ μ * S 0 + η
/-- Definitional unfolding of `scalarAffineStep`. -/
theorem scalarAffineStep_def (μ η : ℝ) (S : StateSpace 1) :
    scalarAffineStep μ η S () = WithLp.toLp 2 fun _ ↦ μ * S 0 + η := rfl
/-- Coordinate evaluation of `scalarAffineStep`. -/
@[simp, grind =] theorem scalarAffineStep_apply (μ η : ℝ) (S : StateSpace 1) :
    scalarAffineStep μ η S () 0 = μ * S 0 + η := rfl

/-- The exact integrating-factor flow at $t = \Delta t$ equals `scalarAffineStep μ η`. -/
theorem scalarSourceExactCurve_eq_scalarAffineStep (α β : ℝ → ℝ) (S₀ : StateSpace 1) (dt : ℝ) :
    scalarSourceExactCurve α β (S₀ 0) dt =
      scalarAffineStep (Real.exp (-∫ τ in (0 : ℝ)..dt, α τ))
        (Real.exp (-∫ τ in (0 : ℝ)..dt, α τ) *
          ∫ s in (0 : ℝ)..dt, Real.exp (∫ τ in (0 : ℝ)..s, α τ) * β s) S₀ () := by
  ext i; rw [Subsingleton.elim i 0]
  simp only [scalarSourceExactCurve, scalarSourceExactVal, scalarAffineStep, PiLp.toLp_apply]; ring

/-- Two-observable quadratic dictionary $\mathbf{g}(S) = [S, S^2]^\top$ on `StateSpace 1`. -/
def scalarQuadDict : Fin 2 → StateSpace 1 → ℝ := ![fun S ↦ S 0, fun S ↦ (S 0) ^ 2]
/-- Left inverse reconstructing `StateSpace 1` from `scalarQuadDict`. -/
def scalarQuadInv (y : Fin 2 → ℝ) : StateSpace 1 := WithLp.toLp 2 fun _ ↦ y 0
/-- Exact left-inverse recovery `scalarQuadInv (evalObservables scalarQuadDict S) = S`. -/
@[simp, grind =] theorem scalarQuadInv_evalObservables (S : StateSpace 1) :
    scalarQuadInv (evalObservables scalarQuadDict S) = S := by
  ext i; rw [Subsingleton.elim i 0]; simp [scalarQuadInv, evalObservables_apply, scalarQuadDict]
/-- Linear independence of `scalarQuadDict` over $\mathbb{R}$. -/
theorem linearIndependent_scalarQuadDict : LinearIndependent ℝ scalarQuadDict := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have h1 := congrFun hc (WithLp.toLp 2 ![1]); have hm1 := congrFun hc (WithLp.toLp 2 ![-1])
  simp [Fin.sum_univ_two, scalarQuadDict] at h1 hm1; fin_cases i <;> (dsimp; linarith)

/-- In the homogeneous case ($\eta = 0$), `scalarQuadDict` advances linearly via
$\mathrm{diag}(\mu, \mu^2)$. -/
theorem scalarQuad_homogeneous_eval_step (μ : ℝ) (S : StateSpace 1) :
    evalObservables scalarQuadDict (scalarAffineStep μ 0 S ()) =
      Matrix.diagonal ![μ, μ ^ 2] *ᵥ evalObservables scalarQuadDict S := by
  ext i; fin_cases i <;>
    simp [evalObservables_apply, scalarQuadDict, scalarAffineStep_apply, Matrix.mulVec_diagonal]
  ring

/-- In the homogeneous case ($\eta = 0$), `scalarQuadDict` is Koopman-invariant. -/
theorem isKoopmanInvariantDict_scalarQuadDict_homogeneous (μ : ℝ) :
    IsKoopmanInvariantDict (scalarAffineStep μ 0) () scalarQuadDict :=
  (exists_koopmanMatrix_of_isKoopmanInvariantDict (scalarAffineStep μ 0) () scalarQuadDict).mpr
    ⟨Matrix.diagonal ![μ, μ ^ 2], scalarQuad_homogeneous_eval_step μ⟩

/-- In the inhomogeneous case ($\eta \ne 0$), `scalarQuadDict` is **not** Koopman-invariant under
`scalarAffineStep μ η`, explaining the nonzero surrogate residual in $[S, S^2]^\top$. -/
theorem not_isKoopmanInvariantDict_scalarQuadDict_of_ne_zero {μ η : ℝ} (hη : η ≠ 0) :
    ¬ IsKoopmanInvariantDict (scalarAffineStep μ η) () scalarQuadDict := by
  intro hdict
  obtain ⟨K, hK⟩ :=
    (exists_koopmanMatrix_of_isKoopmanInvariantDict (scalarAffineStep μ η) () scalarQuadDict).mp
      hdict
  exact hη <| by
    have hpt := congrFun (hK 0) 0
    simpa [evalObservables_apply, scalarQuadDict, scalarAffineStep_apply, Matrix.mulVec,
      dotProduct] using hpt

/-- Augmented three-observable polynomial dictionary $[1, S, S^2]^\top$ on `StateSpace 1`. -/
def scalarAugmentedQuadDict : Fin 3 → StateSpace 1 → ℝ :=
  ![fun _ ↦ 1, fun S ↦ S 0, fun S ↦ (S 0) ^ 2]
/-- Left inverse reconstructing `StateSpace 1` from `scalarAugmentedQuadDict`. -/
def scalarAugmentedQuadInv (y : Fin 3 → ℝ) : StateSpace 1 := WithLp.toLp 2 fun _ ↦ y 1
/-- Exact left-inverse recovery `scalarAugmentedQuadInv`. -/
@[simp, grind =] theorem scalarAugmentedQuadInv_evalObservables (S : StateSpace 1) :
    scalarAugmentedQuadInv (evalObservables scalarAugmentedQuadDict S) = S := by
  ext i; rw [Subsingleton.elim i 0]
  simp [scalarAugmentedQuadInv, evalObservables_apply, scalarAugmentedQuadDict]
/-- Linear independence of `scalarAugmentedQuadDict` over $\mathbb{R}$. -/
theorem linearIndependent_scalarAugmentedQuadDict :
    LinearIndependent ℝ scalarAugmentedQuadDict := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have h0 := congrFun hc (0 : StateSpace 1); have h1 := congrFun hc (WithLp.toLp 2 ![1])
  have hm1 := congrFun hc (WithLp.toLp 2 ![-1])
  simp [Fin.sum_univ_three, scalarAugmentedQuadDict] at h0 h1 hm1; fin_cases i <;> (dsimp; linarith)

/-- Exact $3 \times 3$ Koopman matrix for `scalarAugmentedQuadDict`. -/
def scalarAugmentedQuadMatrix (μ η : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![η, μ, 0], ![η ^ 2, 2 * μ * η, μ ^ 2]]
/-- Exact linear advancement of `scalarAugmentedQuadDict` for all $\mu, \eta \in \mathbb{R}$. -/
theorem scalarAugmentedQuad_eval_step (μ η : ℝ) (S : StateSpace 1) :
    evalObservables scalarAugmentedQuadDict (scalarAffineStep μ η S ()) =
      scalarAugmentedQuadMatrix μ η *ᵥ evalObservables scalarAugmentedQuadDict S := by
  ext i; fin_cases i <;>
    simp [evalObservables_apply, scalarAugmentedQuadDict, scalarAugmentedQuadMatrix,
      scalarAffineStep_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
/-- For all $\mu, \eta \in \mathbb{R}$, `scalarAugmentedQuadDict` is Koopman-invariant. -/
theorem isKoopmanInvariantDict_scalarAugmentedQuadDict (μ η : ℝ) :
    IsKoopmanInvariantDict (scalarAffineStep μ η) () scalarAugmentedQuadDict :=
  (exists_koopmanMatrix_of_isKoopmanInvariantDict
    (scalarAffineStep μ η) () scalarAugmentedQuadDict).mpr
    ⟨scalarAugmentedQuadMatrix μ η, scalarAugmentedQuad_eval_step μ η⟩

/-! ### 4. Predator–Prey Model with Control -/

/-- Controlled Lotka–Volterra predator–prey vector field on `StateSpace 2`. -/
noncomputable def predatorPreyField (S : StateSpace 2) (u : ℝ) : StateSpace 2 :=
  WithLp.toLp 2 ![S 0 - S 0 * S 1 + u, -S 1 + S 0 * S 1]
/-- Definitional unfolding of `predatorPreyField`. -/
theorem predatorPreyField_def (S : StateSpace 2) (u : ℝ) :
    predatorPreyField S u = WithLp.toLp 2 ![S 0 - S 0 * S 1 + u, -S 1 + S 0 * S 1] := rfl
/-- First coordinate of `predatorPreyField`. -/
@[simp, grind =] theorem predatorPreyField_apply_zero (S : StateSpace 2) (u : ℝ) :
    predatorPreyField S u 0 = S 0 - S 0 * S 1 + u := rfl
/-- Second coordinate of `predatorPreyField`. -/
@[simp, grind =] theorem predatorPreyField_apply_one (S : StateSpace 2) (u : ℝ) :
    predatorPreyField S u 1 = -S 1 + S 0 * S 1 := rfl
/-- Joint continuity of `predatorPreyField` in state and control. -/
theorem continuous_predatorPreyField : Continuous (uncurry predatorPreyField) :=
  continuous_stateSpace2
    (show Continuous fun q : StateSpace 2 × ℝ ↦ q.1 0 - q.1 0 * q.1 1 + q.2 by fun_prop)
    (show Continuous fun q : StateSpace 2 × ℝ ↦ -(q.1 1) + q.1 0 * q.1 1 by fun_prop)

/-- Local Lipschitz continuity of `predatorPreyField · u` on $\overline{B}(0, R)$. -/
theorem lipschitzOnWith_predatorPreyField (R u : ℝ) :
    LipschitzOnWith (2 + 4 * max R 0).toNNReal (fun S ↦ predatorPreyField S u)
      (Metric.closedBall 0 R) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro S₁ h₁ S₂ h₂
  rw [Metric.mem_closedBall, dist_zero_right] at h₁ h₂
  have ha₁ : |S₁ 0| ≤ max R 0 :=
    (abs_apply_le_norm_stateSpace S₁ 0).trans (h₁.trans (le_max_left R 0))
  have hb₂ : |S₂ 1| ≤ max R 0 :=
    (abs_apply_le_norm_stateSpace S₂ 1).trans (h₂.trans (le_max_left R 0))
  have hd0 : |S₁ 0 - S₂ 0| ≤ dist S₁ S₂ := by
    rw [dist_eq_norm]; exact abs_apply_le_norm_stateSpace (S₁ - S₂) 0
  have hd1 : |S₁ 1 - S₂ 1| ≤ dist S₁ S₂ := by
    rw [dist_eq_norm]; exact abs_apply_le_norm_stateSpace (S₁ - S₂) 1
  have hprod : |S₁ 0 * S₁ 1 - S₂ 0 * S₂ 1| ≤ 2 * max R 0 * dist S₁ S₂ := by
    rw [show S₁ 0 * S₁ 1 - S₂ 0 * S₂ 1 = S₁ 0 * (S₁ 1 - S₂ 1) + (S₁ 0 - S₂ 0) * S₂ 1 by ring]
    calc |S₁ 0 * (S₁ 1 - S₂ 1) + (S₁ 0 - S₂ 0) * S₂ 1|
        ≤ |S₁ 0| * |S₁ 1 - S₂ 1| + |S₁ 0 - S₂ 0| * |S₂ 1| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ max R 0 * dist S₁ S₂ + dist S₁ S₂ * max R 0 :=
          add_le_add (mul_le_mul ha₁ hd1 (abs_nonneg _) (le_trans (abs_nonneg _) ha₁))
            (mul_le_mul hd0 hb₂ (abs_nonneg _) dist_nonneg)
      _ = 2 * max R 0 * dist S₁ S₂ := by ring
  have hc0 : |(predatorPreyField S₁ u - predatorPreyField S₂ u) 0| ≤
      (1 + 2 * max R 0) * dist S₁ S₂ := by
    rw [PiLp.sub_apply, predatorPreyField_apply_zero, predatorPreyField_apply_zero,
      show (S₁ 0 - S₁ 0 * S₁ 1 + u) - (S₂ 0 - S₂ 0 * S₂ 1 + u) =
        (S₁ 0 - S₂ 0) - (S₁ 0 * S₁ 1 - S₂ 0 * S₂ 1) by ring]
    exact (abs_sub _ _).trans ((add_le_add hd0 hprod).trans_eq (by ring))
  have hc1 : |(predatorPreyField S₁ u - predatorPreyField S₂ u) 1| ≤
      (1 + 2 * max R 0) * dist S₁ S₂ := by
    rw [PiLp.sub_apply, predatorPreyField_apply_one, predatorPreyField_apply_one,
      show (-S₁ 1 + S₁ 0 * S₁ 1) - (-S₂ 1 + S₂ 0 * S₂ 1) =
        -(S₁ 1 - S₂ 1) + (S₁ 0 * S₁ 1 - S₂ 0 * S₂ 1) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; exact (add_le_add hd1 hprod).trans_eq (by ring))
  have hadd : |(predatorPreyField S₁ u - predatorPreyField S₂ u) 0| +
      |(predatorPreyField S₁ u - predatorPreyField S₂ u) 1| ≤
      (2 + 4 * max R 0) * dist S₁ S₂ := (add_le_add hc0 hc1).trans (le_of_eq (by ring))
  exact ((norm_stateSpace_two_le_sum _).trans hadd).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal (2 + 4 * max R 0)) dist_nonneg)

/-- Test control input $u(t) = \sin(t / 3) + \cos(t) + 2$ for the predator–prey benchmark. -/
noncomputable def predatorPreyTestControl (t : ℝ) : ℝ := Real.sin (t / 3) + Real.cos t + 2
/-- Continuity and range $[0, 4]$ of `predatorPreyTestControl`. -/
theorem predatorPreyTestControl_continuous_and_bounds :
    Continuous predatorPreyTestControl ∧ ∀ t, predatorPreyTestControl t ∈ Icc 0 4 := by
  refine ⟨by unfold predatorPreyTestControl; fun_prop, fun t ↦ ?_⟩
  simp only [predatorPreyTestControl]
  exact ⟨by linarith [Real.neg_one_le_sin (t / 3), Real.neg_one_le_cos t],
    by linarith [Real.sin_le_one (t / 3), Real.cos_le_one t]⟩

/-- Nine-monomial cubic observable dictionary on `StateSpace 2`. -/
def predatorPreyDict : Fin 9 → StateSpace 2 → ℝ :=
  ![fun S ↦ S 0, fun S ↦ S 1, fun S ↦ (S 0) ^ 2, fun S ↦ S 0 * S 1, fun S ↦ (S 1) ^ 2,
    fun S ↦ (S 0) ^ 3, fun S ↦ (S 0) ^ 2 * S 1, fun S ↦ S 0 * (S 1) ^ 2, fun S ↦ (S 1) ^ 3]
/-- Left inverse reconstructing `StateSpace 2` from `predatorPreyDict`. -/
def predatorPreyInv (y : Fin 9 → ℝ) : StateSpace 2 := WithLp.toLp 2 ![y 0, y 1]
/-- Exact left-inverse recovery `predatorPreyInv (evalObservables predatorPreyDict S) = S`. -/
@[simp, grind =] theorem predatorPreyInv_evalObservables (S : StateSpace 2) :
    predatorPreyInv (evalObservables predatorPreyDict S) = S := by
  ext i; fin_cases i <;> simp [predatorPreyInv, evalObservables_apply, predatorPreyDict]

/-- Linear independence of the nine-monomial cubic dictionary `predatorPreyDict`. -/
theorem linearIndependent_predatorPreyDict : LinearIndependent ℝ predatorPreyDict := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have heval (x y : ℝ) : c 0 * x + c 1 * y + c 2 * x ^ 2 + c 3 * x * y + c 4 * y ^ 2 +
      c 5 * x ^ 3 + c 6 * x ^ 2 * y + c 7 * x * y ^ 2 + c 8 * y ^ 3 = 0 := by
    have hpt := congrFun hc (WithLp.toLp 2 ![x, y])
    simp [Fin.sum_univ_succ, predatorPreyDict] at hpt; linarith
  have hx1 := heval 1 0; have hxm := heval (-1) 0; have hx2 := heval 2 0
  have hy1 := heval 0 1; have hym := heval 0 (-1); have hy2 := heval 0 2
  have h11 := heval 1 1; have hm1 := heval (-1) 1; have h1m := heval 1 (-1)
  intro i; fin_cases i <;> dsimp <;> linarith

/-- Total-population differential identity $\frac{\mathrm{d}}{\mathrm{d}t}(S_1 + S_2) =
S_1 - S_2 + u(t)$ along trajectories of `predatorPreyField`. -/
theorem predatorPrey_sum_hasDerivAt {S : ℝ → StateSpace 2} {u : ℝ → ℝ} {t : ℝ}
    (hS : HasDerivAt S (predatorPreyField (S t) (u t)) t) :
    HasDerivAt (fun τ ↦ S τ 0 + S τ 1) (S t 0 - S t 1 + u t) t := by
  refine ((hasDerivAt_stateSpace_coord hS 0).add (hasDerivAt_stateSpace_coord hS 1)).congr_deriv ?_
  simp only [predatorPreyField_apply_zero, predatorPreyField_apply_one]; ring

/-! ### 5. Forced Oscillator -/

/-- Vector field $\Phi(S, (\nu, f)) = (S_2, -\nu S_1 - S_2 + f)$ on `StateSpace 2`. -/
noncomputable def forcedOscillatorField (S : StateSpace 2) (u : EuclideanSpace ℝ (Fin 2)) :
    StateSpace 2 := WithLp.toLp 2 ![S 1, -(u 0) * S 0 - S 1 + u 1]
/-- Definitional unfolding of `forcedOscillatorField`. -/
theorem forcedOscillatorField_def (S : StateSpace 2) (u : EuclideanSpace ℝ (Fin 2)) :
    forcedOscillatorField S u = WithLp.toLp 2 ![S 1, -(u 0) * S 0 - S 1 + u 1] := rfl
/-- First coordinate of `forcedOscillatorField`. -/
@[simp, grind =] theorem forcedOscillatorField_apply_zero (S : StateSpace 2)
    (u : EuclideanSpace ℝ (Fin 2)) : forcedOscillatorField S u 0 = S 1 := rfl
/-- Second coordinate of `forcedOscillatorField`. -/
@[simp, grind =] theorem forcedOscillatorField_apply_one (S : StateSpace 2)
    (u : EuclideanSpace ℝ (Fin 2)) :
    forcedOscillatorField S u 1 = -(u 0) * S 0 - S 1 + u 1 := rfl
/-- Joint continuity of `forcedOscillatorField`. -/
theorem continuous_forcedOscillatorField : Continuous (uncurry forcedOscillatorField) :=
  continuous_stateSpace2
    (show Continuous fun q : StateSpace 2 × EuclideanSpace ℝ (Fin 2) ↦ q.1 1 by fun_prop)
    (show Continuous fun q : StateSpace 2 × EuclideanSpace ℝ (Fin 2) ↦
      -(q.2 0) * q.1 0 - q.1 1 + q.2 1 by fun_prop)

/-- State-Lipschitz bound $(2 + \max(M, 0))$ for `forcedOscillatorField · u` whenever
$|u_0| \le M$. -/
theorem lipschitzWith_forcedOscillatorField_of_abs_le {M : ℝ}
    {u : EuclideanSpace ℝ (Fin 2)} (hu : |u 0| ≤ M) :
    LipschitzWith (2 + max M 0).toNNReal (fun S ↦ forcedOscillatorField S u) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro S₁ S₂
  have hd0 : |S₁ 0 - S₂ 0| ≤ dist S₁ S₂ := by
    rw [dist_eq_norm]; exact abs_apply_le_norm_stateSpace (S₁ - S₂) 0
  have hd1 : |S₁ 1 - S₂ 1| ≤ dist S₁ S₂ := by
    rw [dist_eq_norm]; exact abs_apply_le_norm_stateSpace (S₁ - S₂) 1
  have h0 : |(forcedOscillatorField S₁ u - forcedOscillatorField S₂ u) 0| ≤ dist S₁ S₂ := by
    rw [PiLp.sub_apply, forcedOscillatorField_apply_zero, forcedOscillatorField_apply_zero]
    exact hd1
  have h1 : |(forcedOscillatorField S₁ u - forcedOscillatorField S₂ u) 1| ≤
      (1 + max M 0) * dist S₁ S₂ := by
    rw [PiLp.sub_apply, forcedOscillatorField_apply_one, forcedOscillatorField_apply_one,
      show -(u 0) * S₁ 0 - S₁ 1 + u 1 - (-(u 0) * S₂ 0 - S₂ 1 + u 1) =
        -(u 0 * (S₁ 0 - S₂ 0)) - (S₁ 1 - S₂ 1) by ring]
    have hM0 : |u 0| ≤ max M 0 := hu.trans (le_max_left M 0)
    calc |-(u 0 * (S₁ 0 - S₂ 0)) - (S₁ 1 - S₂ 1)|
        ≤ |u 0| * |S₁ 0 - S₂ 0| + |S₁ 1 - S₂ 1| :=
          (abs_sub _ _).trans_eq (by rw [abs_neg, abs_mul])
      _ ≤ max M 0 * dist S₁ S₂ + dist S₁ S₂ :=
          add_le_add (mul_le_mul hM0 hd0 (abs_nonneg _) (le_trans (abs_nonneg _) hM0)) hd1
      _ = (1 + max M 0) * dist S₁ S₂ := by ring
  have hadd : |(forcedOscillatorField S₁ u - forcedOscillatorField S₂ u) 0| +
      |(forcedOscillatorField S₁ u - forcedOscillatorField S₂ u) 1| ≤
      (2 + max M 0) * dist S₁ S₂ := (add_le_add h0 h1).trans (le_of_eq (by ring))
  exact ((norm_stateSpace_two_le_sum _).trans hadd).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal (2 + max M 0)) dist_nonneg)

/-- Damping-clamped auxiliary version of `forcedOscillatorField` clamping $u_0$ to $[-M, M]$. -/
noncomputable def forcedOscillatorClampedField (M : ℝ) (S : StateSpace 2)
    (u : EuclideanSpace ℝ (Fin 2)) : StateSpace 2 :=
  forcedOscillatorField S (WithLp.toLp 2 ![max (-M) (min M (u 0)), u 1])
/-- Joint continuity of `forcedOscillatorClampedField M`. -/
theorem continuous_forcedOscillatorClampedField (M : ℝ) :
    Continuous (uncurry (forcedOscillatorClampedField M)) :=
  continuous_forcedOscillatorField.comp <| continuous_fst.prodMk <| continuous_stateSpace2
    (show Continuous fun q : StateSpace 2 × EuclideanSpace ℝ (Fin 2) ↦
      max (-M) (min M (q.2 0)) by fun_prop)
    (show Continuous fun q : StateSpace 2 × EuclideanSpace ℝ (Fin 2) ↦ q.2 1 by fun_prop)
/-- Uniform global Lipschitz bound on `forcedOscillatorClampedField M` across all $u$. -/
theorem lipschitzWith_forcedOscillatorClampedField {M : ℝ} (hM : 0 ≤ M)
    (u : EuclideanSpace ℝ (Fin 2)) :
    LipschitzWith (2 + M).toNNReal (fun S ↦ forcedOscillatorClampedField M S u) := by
  have habs : |max (-M) (min M (u 0))| ≤ M :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have h := lipschitzWith_forcedOscillatorField_of_abs_le (M := M)
    (u := WithLp.toLp 2 ![max (-M) (min M (u 0)), u 1]) habs
  rwa [max_eq_left hM] at h
/-- Exact agreement between `forcedOscillatorClampedField M` and `forcedOscillatorField` when
$|u_0| \le M$. -/
theorem forcedOscillatorClampedField_eq_of_abs_le {M : ℝ} (S : StateSpace 2)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : |u 0| ≤ M) :
    forcedOscillatorClampedField M S u = forcedOscillatorField S u := by
  rw [abs_le] at hu
  have hu_eq : WithLp.toLp 2 ![max (-M) (min M (u 0)), u 1] = u := by
    ext i; fin_cases i
    · simp [min_eq_right hu.2, max_eq_right hu.1]
    · simp
  simp only [forcedOscillatorClampedField, hu_eq]

/-- Test coefficient $\nu(t) = \cos(t)$ for the forced oscillator benchmark. -/
noncomputable def oscillatorTestDamping (t : ℝ) : ℝ := Real.cos t
/-- Test forcing input $f(t) = t / 200$ for the forced oscillator benchmark. -/
noncomputable def oscillatorTestForcing (t : ℝ) : ℝ := t / 200
/-- Combined vector-valued test input $(\nu(t), f(t))$ for the forced oscillator benchmark. -/
noncomputable def oscillatorTestInput (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![oscillatorTestDamping t, oscillatorTestForcing t]
/-- Global continuity of `oscillatorTestInput`. -/
theorem continuous_oscillatorTestInput : Continuous oscillatorTestInput :=
  continuous_stateSpace2 (by unfold oscillatorTestDamping; fun_prop)
    (by unfold oscillatorTestForcing; fun_prop)
/-- Explicit bounds $|\nu(t)| \le 1$ and $|f(t)| \le \max(T, 0) / 200$ on $[0, T]$. -/
theorem oscillatorTestInput_bounds {T : ℝ} :
    (∀ t, |oscillatorTestDamping t| ≤ 1) ∧
      (∀ t ∈ Icc 0 T, |oscillatorTestForcing t| ≤ max T 0 / 200) :=
  ⟨fun t ↦ Real.abs_cos_le_one t, fun _ ht ↦ by
    rw [oscillatorTestForcing, abs_of_nonneg (div_nonneg ht.1 (by norm_num))]
    exact div_le_div_of_nonneg_right (ht.2.trans (le_max_left T 0)) (by norm_num)⟩

/-- Global existence and uniqueness on $[0, T]$ for the unclamped forced oscillator under any
bounded a.e. strongly measurable input $\Gamma : \mathbb{R} \to \mathbb{R}^2$. -/
theorem existsUnique_forcedOscillator_of_aestronglyMeasurable_bdd
    {Γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ} (hT : 0 ≤ T)
    (hΓ_meas : AEStronglyMeasurable Γ (volume.restrict (Icc 0 T)))
    (hΓ_bdd : ∃ M, ∀ t ∈ Icc 0 T, ‖Γ t‖ ≤ M) (S₀ : StateSpace 2) :
    (∃ S : ℝ → StateSpace 2, IsNonautonomousODESolution forcedOscillatorField Γ S₀ T S) ∧
      ∀ S₁ S₂ : ℝ → StateSpace 2,
        IsNonautonomousODESolution forcedOscillatorField Γ S₀ T S₁ →
        IsNonautonomousODESolution forcedOscillatorField Γ S₀ T S₂ → EqOn S₁ S₂ (Icc 0 T) := by
  obtain ⟨M₀, hM₀⟩ := hΓ_bdd; let M : ℝ := max M₀ 0; have hM : 0 ≤ M := le_max_right M₀ 0
  have hu0 : ∀ t ∈ Icc 0 T, |(Γ t) 0| ≤ M := fun t ht ↦
    (abs_apply_le_norm_stateSpace (Γ t) 0).trans ((hM₀ t ht).trans (le_max_left M₀ 0))
  have hcongr (S : ℝ → StateSpace 2) :
      IsNonautonomousODESolution forcedOscillatorField Γ S₀ T S ↔
        IsNonautonomousODESolution (forcedOscillatorClampedField M) Γ S₀ T S := by
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_
    have hsub : uIoc (0 : ℝ) t ⊆ Icc 0 T := by
      rw [uIoc_of_le ht.1]; exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have hae : (fun τ ↦ forcedOscillatorField (S τ) (Γ τ)) =ᵐ[volume.restrict (uIoc 0 t)]
        (fun τ ↦ forcedOscillatorClampedField M (S τ) (Γ τ)) := by
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with τ hτ
      exact (forcedOscillatorClampedField_eq_of_abs_le (S τ) (hu0 τ (hsub hτ))).symm
    rw [intervalIntegrable_congr_ae hae, intervalIntegral.integral_congr_ae_restrict hae]
  obtain ⟨S, hS⟩ := exists_isNonautonomousODESolution hT
    (continuous_forcedOscillatorClampedField M) (lipschitzWith_forcedOscillatorClampedField hM)
    hΓ_meas ⟨M, fun t ht ↦ (hM₀ t ht).trans (le_max_left M₀ 0)⟩ S₀
  refine ⟨⟨S, (hcongr S).mpr hS⟩, fun S₁ S₂ h₁ h₂ ↦
    eqOn_of_isNonautonomousODESolution (lipschitzWith_forcedOscillatorClampedField hM)
      ((hcongr S₁).mp h₁) ((hcongr S₂).mp h₂)⟩

/-- Existence and uniqueness on $[0, t_{N_T}]$ for the unclamped modified forced oscillator. -/
theorem existsUnique_forcedOscillator_modified {nT nPar : ℕ} {dt : ℝ} (hdt : 0 ≤ dt)
    {b : Fin nPar → ℝ → EuclideanSpace ℝ (Fin 2)} (hb : ∀ j, ContinuousOn (b j) (Icc 0 dt))
    (p : Fin nT → Fin nPar → ℝ) (S₀ : StateSpace 2) :
    (∃ S_tilde : ℝ → StateSpace 2,
      IsNonautonomousODESolution forcedOscillatorField (globalParamInput dt b p) S₀
        (timeGrid dt nT) S_tilde) ∧
      ∀ S₁ S₂ : ℝ → StateSpace 2,
        IsNonautonomousODESolution forcedOscillatorField (globalParamInput dt b p) S₀
          (timeGrid dt nT) S₁ →
        IsNonautonomousODESolution forcedOscillatorField (globalParamInput dt b p) S₀
          (timeGrid dt nT) S₂ →
        EqOn S₁ S₂ (Icc 0 (timeGrid dt nT)) :=
  existsUnique_forcedOscillator_of_aestronglyMeasurable_bdd (timeGrid_nonneg hdt nT)
    ((aestronglyMeasurable_globalParamInput hdt hb p volume).mono_measure Measure.restrict_le_self)
    (exists_norm_globalParamInput_le hdt hb p) S₀

/-- Global existence and uniqueness on $[0, T]$ for the forced oscillator test problem. -/
theorem existsUnique_forcedOscillator_test {T : ℝ} (hT : 0 ≤ T) (S₀ : StateSpace 2) :
    (∃ S : ℝ → StateSpace 2,
      IsNonautonomousODESolution forcedOscillatorField oscillatorTestInput S₀ T S) ∧
      ∀ S₁ S₂ : ℝ → StateSpace 2,
        IsNonautonomousODESolution forcedOscillatorField oscillatorTestInput S₀ T S₁ →
        IsNonautonomousODESolution forcedOscillatorField oscillatorTestInput S₀ T S₂ →
        EqOn S₁ S₂ (Icc 0 T) :=
  existsUnique_forcedOscillator_of_aestronglyMeasurable_bdd hT
    continuous_oscillatorTestInput.aestronglyMeasurable
    (isCompact_Icc.exists_bound_of_continuousOn continuous_oscillatorTestInput.continuousOn) S₀

/-- Discrete-time affine map $S \mapsto A S + b$ on `StateSpace 2`. -/
noncomputable def stateSpace2AffineStep (A : Matrix (Fin 2) (Fin 2) ℝ) (b : StateSpace 2)
    (S : StateSpace 2) (_ : Unit) : StateSpace 2 := WithLp.toLp 2 (A *ᵥ S.ofLp + b.ofLp)
/-- Definitional unfolding of `stateSpace2AffineStep`. -/
theorem stateSpace2AffineStep_def (A : Matrix (Fin 2) (Fin 2) ℝ) (b S : StateSpace 2) :
    stateSpace2AffineStep A b S () = WithLp.toLp 2 (A *ᵥ S.ofLp + b.ofLp) := rfl
/-- First coordinate of `stateSpace2AffineStep`. -/
@[simp, grind =] theorem stateSpace2AffineStep_apply_zero (A : Matrix (Fin 2) (Fin 2) ℝ)
    (b S : StateSpace 2) : stateSpace2AffineStep A b S () 0 = A 0 0 * S 0 + A 0 1 * S 1 + b 0 := by
  simp [stateSpace2AffineStep, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- Second coordinate of `stateSpace2AffineStep`. -/
@[simp, grind =] theorem stateSpace2AffineStep_apply_one (A : Matrix (Fin 2) (Fin 2) ℝ)
    (b S : StateSpace 2) : stateSpace2AffineStep A b S () 1 = A 1 0 * S 0 + A 1 1 * S 1 + b 1 := by
  simp [stateSpace2AffineStep, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Exact affine step decomposition of the forced oscillator local flow on $[0, \Delta t]$. -/
theorem exists_forcedOscillator_local_affine_step {dt : ℝ} (hdt : 0 ≤ dt)
    {Γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hΓ : ContinuousOn Γ (Icc 0 dt)) :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (v : StateSpace 2),
      ((∀ τ ∈ Icc 0 dt, (Γ τ) 1 = 0) → v = 0) ∧
      ∀ (x₀ : StateSpace 2) (S : ℝ → StateSpace 2),
        IsNonautonomousODESolution forcedOscillatorField Γ x₀ dt S →
        S dt = stateSpace2AffineStep A v x₀ () := by
  let Γ_hom : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ WithLp.toLp 2 ![(Γ τ) 0, 0]
  have hΓ_hom : ContinuousOn Γ_hom (Icc 0 dt) := by
    have hc0 : ContinuousOn (fun τ ↦ (Γ τ) 0) (Icc 0 dt) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousOn.comp hΓ (mapsTo_univ _ _)
    rw [show Γ_hom = fun τ ↦ (Γ τ) 0 • WithLp.toLp 2 ![1, 0] by
      ext τ i; fin_cases i <;> simp [Γ_hom]]
    exact hc0.smul continuousOn_const
  let e₀ : StateSpace 2 := WithLp.toLp 2 ![1, 0]; let e₁ : StateSpace 2 := WithLp.toLp 2 ![0, 1]
  have hΓ_meas : AEStronglyMeasurable Γ (volume.restrict (Icc 0 dt)) :=
    hΓ.aestronglyMeasurable measurableSet_Icc
  have hΓ_hom_meas : AEStronglyMeasurable Γ_hom (volume.restrict (Icc 0 dt)) :=
    hΓ_hom.aestronglyMeasurable measurableSet_Icc
  obtain ⟨⟨S₀, hS₀⟩, _⟩ := existsUnique_forcedOscillator_of_aestronglyMeasurable_bdd hdt
    hΓ_hom_meas (isCompact_Icc.exists_bound_of_continuousOn hΓ_hom) e₀
  obtain ⟨⟨S₁, hS₁⟩, _⟩ := existsUnique_forcedOscillator_of_aestronglyMeasurable_bdd hdt
    hΓ_hom_meas (isCompact_Icc.exists_bound_of_continuousOn hΓ_hom) e₁
  obtain ⟨⟨S_p, hS_p⟩, hUniq_p⟩ := existsUnique_forcedOscillator_of_aestronglyMeasurable_bdd hdt
    hΓ_meas (isCompact_Icc.exists_bound_of_continuousOn hΓ) 0
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![S₀ dt 0, S₁ dt 0], ![S₀ dt 1, S₁ dt 1]]
  refine ⟨A, S_p dt, fun hf0 ↦ hUniq_p S_p (fun _ ↦ 0) hS_p ⟨continuousOn_const, rfl, fun t ht ↦ ?_⟩
      ⟨hdt, le_rfl⟩, fun x₀ S hS ↦ ?_⟩
  · have hsub : uIoc (0 : ℝ) t ⊆ Icc 0 dt := by
      rw [uIoc_of_le ht.1]; exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have hae : (fun τ ↦ forcedOscillatorField 0 (Γ τ)) =ᵐ[volume.restrict (uIoc 0 t)] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with τ hτ
      ext i; fin_cases i <;> simp [hf0 τ (hsub hτ)]
    refine ⟨IntervalIntegrable.zero.congr_ae hae.symm, ?_⟩
    rw [intervalIntegral.integral_congr_ae_restrict hae]; simp
  · let S_comb : ℝ → StateSpace 2 := fun τ ↦ (x₀ 0) • S₀ τ + (x₀ 1) • S₁ τ + S_p τ
    have hcomb_lin (τ : ℝ) : forcedOscillatorField (S_comb τ) (Γ τ) =
        (x₀ 0) • forcedOscillatorField (S₀ τ) (Γ_hom τ) +
          (x₀ 1) • forcedOscillatorField (S₁ τ) (Γ_hom τ) +
          forcedOscillatorField (S_p τ) (Γ τ) := by
      ext i; fin_cases i <;> simp [S_comb, Γ_hom]; ring
    have hcomb_sol : IsNonautonomousODESolution forcedOscillatorField Γ x₀ dt S_comb := by
      refine ⟨((hS₀.continuousOn.const_smul (x₀ 0)).add
          (hS₁.continuousOn.const_smul (x₀ 1))).add hS_p.continuousOn, ?_, fun t ht ↦ ?_⟩
      · ext i; fin_cases i <;> simp [S_comb, hS₀.initial, hS₁.initial, hS_p.initial, e₀, e₁]
      · have hint₀ : IntervalIntegrable
            (fun τ ↦ (x₀ 0) • forcedOscillatorField (S₀ τ) (Γ_hom τ)) volume 0 t :=
          (hS₀.intervalIntegrable ht).smul (x₀ 0)
        have hint₁ : IntervalIntegrable
            (fun τ ↦ (x₀ 1) • forcedOscillatorField (S₁ τ) (Γ_hom τ)) volume 0 t :=
          (hS₁.intervalIntegrable ht).smul (x₀ 1)
        have hint_p := hS_p.intervalIntegrable ht
        refine ⟨((hint₀.add hint₁).add hint_p).congr fun τ _ ↦ (hcomb_lin τ).symm, ?_⟩
        have h_eq : ∫ τ in (0 : ℝ)..t, forcedOscillatorField (S_comb τ) (Γ τ) =
            (x₀ 0) • (∫ τ in (0 : ℝ)..t, forcedOscillatorField (S₀ τ) (Γ_hom τ)) +
              (x₀ 1) • (∫ τ in (0 : ℝ)..t, forcedOscillatorField (S₁ τ) (Γ_hom τ)) +
              ∫ τ in (0 : ℝ)..t, forcedOscillatorField (S_p τ) (Γ τ) := by
          rw [intervalIntegral.integral_congr fun τ _ ↦ hcomb_lin τ,
            intervalIntegral.integral_add (hint₀.add hint₁) hint_p,
            intervalIntegral.integral_add hint₀ hint₁,
            intervalIntegral.integral_smul, intervalIntegral.integral_smul]
        rw [h_eq, show S_comb t = (x₀ 0) • (e₀ + ∫ τ in (0 : ℝ)..t, forcedOscillatorField
            (S₀ τ) (Γ_hom τ)) + (x₀ 1) • (e₁ + ∫ τ in (0 : ℝ)..t, forcedOscillatorField
            (S₁ τ) (Γ_hom τ)) + (0 + ∫ τ in (0 : ℝ)..t, forcedOscillatorField (S_p τ) (Γ τ)) by
          dsimp only [S_comb]
          rw [hS₀.eq_add_intervalIntegral ht, hS₁.eq_add_intervalIntegral ht,
            hS_p.eq_add_intervalIntegral ht]]
        ext i; fin_cases i <;> simp [e₀, e₁] <;> ring
    obtain ⟨_, hUniq⟩ := existsUnique_forcedOscillator_of_aestronglyMeasurable_bdd hdt hΓ_meas
      (isCompact_Icc.exists_bound_of_continuousOn hΓ) x₀
    rw [hUniq S S_comb hS hcomb_sol ⟨hdt, le_rfl⟩]
    ext i; fin_cases i <;>
      simp [S_comb, A, stateSpace2AffineStep_apply_zero, stateSpace2AffineStep_apply_one,
        mul_comm, add_assoc]

/-- Affine state observable dictionary $\mathbf{g}(S) = [S_1, S_2, 1]^\top$ on `StateSpace 2`. -/
def oscillatorAffineDict : Fin 3 → StateSpace 2 → ℝ := ![fun S ↦ S 0, fun S ↦ S 1, fun _ ↦ 1]
/-- Definitional unfolding of `oscillatorAffineDict`. -/
theorem oscillatorAffineDict_def :
    oscillatorAffineDict = ![fun S ↦ S 0, fun S ↦ S 1, fun _ ↦ 1] := rfl
/-- Left inverse reconstructing `StateSpace 2` from `oscillatorAffineDict`. -/
def oscillatorAffineInv (y : Fin 3 → ℝ) : StateSpace 2 := WithLp.toLp 2 ![y 0, y 1]
/-- Exact left-inverse recovery for `oscillatorAffineDict`. -/
@[simp, grind =] theorem oscillatorAffineInv_evalObservables (S : StateSpace 2) :
    oscillatorAffineInv (evalObservables oscillatorAffineDict S) = S := by
  ext i; fin_cases i <;> simp [oscillatorAffineInv, evalObservables_apply, oscillatorAffineDict]
/-- Linear independence of `oscillatorAffineDict` over $\mathbb{R}$. -/
theorem linearIndependent_oscillatorAffineDict : LinearIndependent ℝ oscillatorAffineDict := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have h0 := congrFun hc (0 : StateSpace 2); have h1 := congrFun hc (WithLp.toLp 2 ![1, 0])
  have h2 := congrFun hc (WithLp.toLp 2 ![0, 1])
  simp [Fin.sum_univ_three, oscillatorAffineDict] at h0 h1 h2; fin_cases i <;> (dsimp; linarith)

/-- Exact $3 \times 3$ block Koopman matrix advancing `oscillatorAffineDict`. -/
def oscillatorAffineMatrix (A : Matrix (Fin 2) (Fin 2) ℝ) (b : StateSpace 2) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![A 0 0, A 0 1, b 0], ![A 1 0, A 1 1, b 1], ![0, 0, 1]]
/-- Definitional unfolding of `oscillatorAffineMatrix`. -/
theorem oscillatorAffineMatrix_def (A : Matrix (Fin 2) (Fin 2) ℝ) (b : StateSpace 2) :
    oscillatorAffineMatrix A b =
      Matrix.of ![![A 0 0, A 0 1, b 0], ![A 1 0, A 1 1, b 1], ![0, 0, 1]] := rfl
/-- Exact linear advancement and Koopman invariance of `oscillatorAffineDict`. -/
theorem isKoopmanInvariantDict_oscillatorAffineDict (A : Matrix (Fin 2) (Fin 2) ℝ)
    (b : StateSpace 2) :
    (∀ S, evalObservables oscillatorAffineDict (stateSpace2AffineStep A b S ()) =
      oscillatorAffineMatrix A b *ᵥ evalObservables oscillatorAffineDict S) ∧
    IsKoopmanInvariantDict (stateSpace2AffineStep A b) () oscillatorAffineDict := by
  have hstep : ∀ S, evalObservables oscillatorAffineDict (stateSpace2AffineStep A b S ()) =
      oscillatorAffineMatrix A b *ᵥ evalObservables oscillatorAffineDict S := fun S ↦ by
    ext i; fin_cases i <;>
      simp [evalObservables_apply, oscillatorAffineDict, oscillatorAffineMatrix,
        stateSpace2AffineStep_apply_zero, stateSpace2AffineStep_apply_one, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three]
  exact ⟨hstep, (exists_koopmanMatrix_of_isKoopmanInvariantDict
    (stateSpace2AffineStep A b) () oscillatorAffineDict).mpr ⟨oscillatorAffineMatrix A b, hstep⟩⟩

/-- Linear state dictionary $\mathbf{g}(S) = [S_1, S_2]^\top$ on `StateSpace 2`. -/
def oscillatorLinearDict : Fin 2 → StateSpace 2 → ℝ := ![fun S ↦ S 0, fun S ↦ S 1]
/-- Left inverse reconstructing `StateSpace 2` from `oscillatorLinearDict`. -/
def oscillatorLinearInv (y : Fin 2 → ℝ) : StateSpace 2 := WithLp.toLp 2 ![y 0, y 1]
/-- Exact left-inverse recovery for `oscillatorLinearDict`. -/
@[simp, grind =] theorem oscillatorLinearInv_evalObservables (S : StateSpace 2) :
    oscillatorLinearInv (evalObservables oscillatorLinearDict S) = S := by
  ext i; fin_cases i <;> simp [oscillatorLinearInv, evalObservables_apply, oscillatorLinearDict]
/-- Linear independence of `oscillatorLinearDict` over $\mathbb{R}$. -/
theorem linearIndependent_oscillatorLinearDict : LinearIndependent ℝ oscillatorLinearDict := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have h1 := congrFun hc (WithLp.toLp 2 ![1, 0]); have h2 := congrFun hc (WithLp.toLp 2 ![0, 1])
  simp [Fin.sum_univ_two, oscillatorLinearDict] at h1 h2; fin_cases i <;> (dsimp; linarith)

/-- Exact Koopman invariance of `oscillatorLinearDict` for homogeneous steps ($b = 0$). -/
theorem isKoopmanInvariantDict_oscillatorLinearDict (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ S, evalObservables oscillatorLinearDict (stateSpace2AffineStep A 0 S ()) =
      A *ᵥ evalObservables oscillatorLinearDict S) ∧
    IsKoopmanInvariantDict (stateSpace2AffineStep A 0) () oscillatorLinearDict := by
  have hstep : ∀ S, evalObservables oscillatorLinearDict (stateSpace2AffineStep A 0 S ()) =
      A *ᵥ evalObservables oscillatorLinearDict S := fun S ↦ by
    ext i; fin_cases i <;>
      simp [evalObservables_apply, oscillatorLinearDict, stateSpace2AffineStep_apply_zero,
        stateSpace2AffineStep_apply_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨hstep, (exists_koopmanMatrix_of_isKoopmanInvariantDict
    (stateSpace2AffineStep A 0) () oscillatorLinearDict).mpr ⟨A, hstep⟩⟩

/-! ### 6. 1D Heat Equation with Gaussian Source -/

/-- Spatially and temporally varying Gaussian heat source
$q(t, x) = \alpha(t) \exp\bigl(-(x - \mu)^2 / \sigma^2\bigr)$. -/
noncomputable def heatGaussianSource (α : ℝ → ℝ) (μ σ t x : ℝ) : ℝ :=
  α t * Real.exp (-((x - μ) ^ 2) / σ ^ 2)
/-- Definitional unfolding of `heatGaussianSource`. -/
theorem heatGaussianSource_def (α : ℝ → ℝ) (μ σ t x : ℝ) :
    heatGaussianSource α μ σ t x = α t * Real.exp (-((x - μ) ^ 2) / σ ^ 2) := rfl
/-- Nonnegativity of `heatGaussianSource` when $\alpha(t) \ge 0$. -/
theorem heatGaussianSource_nonneg {α : ℝ → ℝ} {μ σ t x : ℝ} (hα : 0 ≤ α t) :
    0 ≤ heatGaussianSource α μ σ t x := mul_nonneg hα (Real.exp_pos _).le
/-- Strict positivity of `heatGaussianSource` for $0 < \sigma$ and $0 < \alpha(t)$. -/
theorem heatGaussianSource_pos {α : ℝ → ℝ} {μ σ t x : ℝ} (_hσ : 0 < σ) (hα : 0 < α t) :
    0 < heatGaussianSource α μ σ t x := mul_pos hα (Real.exp_pos _)
/-- Pointwise bound $|q(t, x)| \le |\alpha(t)|$ for non-degenerate Gaussian width $0 < \sigma$. -/
theorem abs_heatGaussianSource_le {α : ℝ → ℝ} {μ σ t x : ℝ} (_hσ : 0 < σ) :
    |heatGaussianSource α μ σ t x| ≤ |α t| := by
  rw [heatGaussianSource_def, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (sq_nonneg _)))
/-- Discontinuous sawtooth test amplitude $\alpha(t) = t - \lfloor t \rfloor$. -/
noncomputable def sawtoothAmplitude (t : ℝ) : ℝ := t - ⌊t⌋
/-- Definitional unfolding of `sawtoothAmplitude`. -/
theorem sawtoothAmplitude_def (t : ℝ) : sawtoothAmplitude t = t - ⌊t⌋ := rfl
/-- Range $[0, 1)$ of `sawtoothAmplitude`. -/
theorem sawtoothAmplitude_mem_Ico (t : ℝ) : 0 ≤ sawtoothAmplitude t ∧ sawtoothAmplitude t < 1 :=
  ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
/-- Unit periodicity $\alpha(t + 1) = \alpha(t)$ of `sawtoothAmplitude`. -/
theorem sawtoothAmplitude_add_one (t : ℝ) : sawtoothAmplitude (t + 1) = sawtoothAmplitude t :=
  Int.fract_add_one t
/-- Almost-everywhere strong measurability of `sawtoothAmplitude` on $[0, T]$. -/
theorem aestronglyMeasurable_sawtoothAmplitude (T : ℝ) :
    AEStronglyMeasurable sawtoothAmplitude (volume.restrict (Icc 0 T)) :=
  measurable_fract.aestronglyMeasurable
/-- Uniform norm bound $\| \alpha(t) \| \le 1$ for `sawtoothAmplitude`. -/
theorem norm_sawtoothAmplitude_le_one (t : ℝ) : ‖sawtoothAmplitude t‖ ≤ 1 := by
  have h := sawtoothAmplitude_mem_Ico t; rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2.le
/-- Interior uniform spatial nodes $x_i = (i + 1) / (N_S + 1) \in (0, 1)$. -/
noncomputable def dirichletGrid (nS : ℕ) (i : Fin nS) : ℝ := ((i : ℝ) + 1) / ((nS : ℝ) + 1)
/-- Every node of `dirichletGrid nS` lies in $(0, 1)$. -/
theorem dirichletGrid_mem_Ioo (nS : ℕ) (i : Fin nS) : dirichletGrid nS i ∈ Ioo 0 1 := by
  have hden : (0 : ℝ) < (nS : ℝ) + 1 := by positivity
  have hi : (i : ℝ) + 1 ≤ nS := by exact_mod_cast i.isLt
  exact ⟨div_pos (by positivity) hden, (div_lt_one hden).mpr (by linarith)⟩
/-- Uniform $N_S$-node Dirichlet finite-difference Laplacian $L \in \mathbb{R}^{N_S \times N_S}$.
-/
noncomputable def dirichletLaplacian1D (nS : ℕ) (h : ℝ) : Matrix (Fin nS) (Fin nS) ℝ :=
  Matrix.of fun i j : Fin nS ↦ if i = j then 2 / h ^ 2
    else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then -(1 / h ^ 2) else 0
/-- Definitional unfolding of `dirichletLaplacian1D`. -/
theorem dirichletLaplacian1D_def (nS : ℕ) (h : ℝ) :
    dirichletLaplacian1D nS h = Matrix.of fun i j : Fin nS ↦ if i = j then 2 / h ^ 2
      else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then -(1 / h ^ 2) else 0 := rfl
/-- Symmetry of `dirichletLaplacian1D`. -/
theorem isSymm_dirichletLaplacian1D (nS : ℕ) (h : ℝ) : (dirichletLaplacian1D nS h).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, dirichletLaplacian1D, Matrix.of_apply]
  by_cases hij : i = j; · subst hij; simp
  · simp only [hij, Ne.symm hij, ↓reduceIte, or_comm]

/-- Discrete summation-by-parts identity for `dirichletLaplacian1D` on $N_S = n + 1$ nodes. -/
theorem dotProduct_dirichletLaplacian1D_eq (n : ℕ) (h : ℝ) (x : Fin (n + 1) → ℝ) :
    dotProduct x (dirichletLaplacian1D (n + 1) h *ᵥ x) =
      (x 0 ^ 2 + ∑ i : Fin n, (x i.succ - x i.castSucc) ^ 2 + x (Fin.last n) ^ 2) / h ^ 2 := by
  let L := dirichletLaplacian1D (n + 1) h
  have hL_split (i j : Fin (n + 1)) : x i * L i j * x j =
      (if i = j then (2 / h ^ 2) * (x i * x j) else 0) -
      (if (i : ℕ) + 1 = (j : ℕ) then (1 / h ^ 2) * (x i * x j) else 0) -
      (if (j : ℕ) + 1 = (i : ℕ) then (1 / h ^ 2) * (x i * x j) else 0) := by
    simp only [L, dirichletLaplacian1D, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp; ring
    · by_cases hup : (i : ℕ) + 1 = (j : ℕ)
      · have hdn : ¬ ((j : ℕ) + 1 = (i : ℕ)) := by omega
        simp [hij, hup, hdn]; ring
      · by_cases hdn : (j : ℕ) + 1 = (i : ℕ) <;> simp [hij, hup, hdn]; ring
  have hLHS : dotProduct x (L *ᵥ x) = (2 / h ^ 2) * ∑ i : Fin (n + 1), x i ^ 2 -
      (2 / h ^ 2) * ∑ i : Fin n, x i.castSucc * x i.succ := by
    have hdot : dotProduct x (L *ᵥ x) =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), x i * L i j * x j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hdot, hL_split, Finset.sum_sub_distrib]
    have hdiag : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        if i = j then (2 / h ^ 2) * (x i * x j) else 0) =
        (2 / h ^ 2) * ∑ i : Fin (n + 1), x i ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]
    have hup : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        if (i : ℕ) + 1 = (j : ℕ) then (1 / h ^ 2) * (x i * x j) else 0) =
        (1 / h ^ 2) * ∑ i : Fin n, x i.castSucc * x i.succ := by
      rw [Fin.sum_univ_castSucc, Finset.mul_sum]
      have hlast : (∑ j : Fin (n + 1), if ((Fin.last n : Fin (n + 1)) : ℕ) + 1 = (j : ℕ) then
          (1 / h ^ 2) * (x (Fin.last n) * x j) else 0) = 0 := Finset.sum_eq_zero fun j _ ↦ by
        split_ifs with hval
        · exfalso; simp only [Fin.val_last] at hval; omega
        · rfl
      rw [hlast, add_zero]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i.succ]; · simp [Fin.val_castSucc, Fin.val_succ]
      · intro j _ hj; split_ifs with hval
        · exfalso; apply hj; ext; simp only [Fin.val_castSucc, Fin.val_succ] at *; omega
        · rfl
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hdn : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        if (j : ℕ) + 1 = (i : ℕ) then (1 / h ^ 2) * (x i * x j) else 0) =
        (1 / h ^ 2) * ∑ i : Fin n, x i.castSucc * x i.succ := by
      rw [Finset.sum_comm]
      calc (∑ j : Fin (n + 1), ∑ i : Fin (n + 1),
            if (j : ℕ) + 1 = (i : ℕ) then (1 / h ^ 2) * (x i * x j) else 0)
          = ∑ j : Fin (n + 1), ∑ i : Fin (n + 1),
              if (j : ℕ) + 1 = (i : ℕ) then (1 / h ^ 2) * (x j * x i) else 0 :=
            Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
        _ = (1 / h ^ 2) * ∑ i : Fin n, x i.castSucc * x i.succ := hup
    rw [hdiag, hup, hdn]; ring
  have hRHS_num : x 0 ^ 2 + ∑ i : Fin n, (x i.succ - x i.castSucc) ^ 2 + x (Fin.last n) ^ 2 =
      2 * ∑ i : Fin (n + 1), x i ^ 2 - 2 * ∑ i : Fin n, x i.castSucc * x i.succ := by
    have hexp : ∑ i : Fin n, (x i.succ - x i.castSucc) ^ 2 = ∑ i : Fin n, x i.succ ^ 2 +
        ∑ i : Fin n, x i.castSucc ^ 2 - 2 * ∑ i : Fin n, x i.castSucc * x i.succ := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [show (∑ i : Fin n, 2 * x i.succ * x i.castSucc) =
          2 * ∑ i : Fin n, x i.castSucc * x i.succ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring]; ring
    have hs1 := (Fin.sum_univ_succ fun i : Fin (n + 1) ↦ x i ^ 2).symm
    have hs2 := (Fin.sum_univ_castSucc fun i : Fin (n + 1) ↦ x i ^ 2).symm
    linarith
  rw [hLHS, hRHS_num]; ring

/-- Positive semidefiniteness of `dirichletLaplacian1D`: $0 \le x^\top L x$ for all $N_S, h, x$. -/
theorem dotProduct_dirichletLaplacian1D_nonneg (nS : ℕ) (h : ℝ) (x : Fin nS → ℝ) :
    0 ≤ dotProduct x (dirichletLaplacian1D nS h *ᵥ x) := by
  cases nS with
  | zero => simp [dotProduct]
  | succ n => rw [dotProduct_dirichletLaplacian1D_eq]; positivity

/-- Spatial Gaussian profile vector on `gridX`. -/
noncomputable def heatSpatialProfile (nS : ℕ) (μ σ : ℝ) (gridX : Fin nS → ℝ) : StateSpace nS :=
  WithLp.toLp 2 fun i ↦ Real.exp (-((gridX i - μ) ^ 2) / σ ^ 2)
/-- Semi-discrete 1D heat equation vector field
$\Phi(\mathbf{S}, \alpha) = -L \mathbf{S} + \alpha \mathbf{q}_{\mu, \sigma}$. -/
noncomputable def semiDiscreteHeatField (nS : ℕ) (h μ σ : ℝ) (gridX : Fin nS → ℝ)
    (S : StateSpace nS) (α_val : ℝ) : StateSpace nS :=
  WithLp.toLp 2 (-(dirichletLaplacian1D nS h *ᵥ S.ofLp)) + α_val • heatSpatialProfile nS μ σ gridX
/-- Linear part $S \mapsto -L S$ of `semiDiscreteHeatField` as a continuous linear operator. -/
noncomputable def semiDiscreteHeatLinearOp (nS : ℕ) (h : ℝ) :
    StateSpace nS →L[ℝ] StateSpace nS :=
  LinearMap.toContinuousLinearMap
    { toFun := fun S ↦ WithLp.toLp 2 (-(dirichletLaplacian1D nS h *ᵥ S.ofLp))
      map_add' := fun S₁ S₂ ↦ by
        ext i; simp only [WithLp.ofLp_add, Matrix.mulVec_add, Pi.neg_apply, Pi.add_apply,
          PiLp.add_apply]; ring
      map_smul' := fun c S ↦ by
        ext i; simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, Pi.neg_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, PiLp.smul_apply]; ring }

/-- Joint continuity of `semiDiscreteHeatField`. -/
theorem continuous_semiDiscreteHeatField (nS : ℕ) (h μ σ : ℝ) (gridX : Fin nS → ℝ) :
    Continuous (uncurry (semiDiscreteHeatField nS h μ σ gridX)) := by
  change Continuous fun q : StateSpace nS × ℝ ↦
    semiDiscreteHeatLinearOp nS h q.1 + q.2 • heatSpatialProfile nS μ σ gridX
  exact ((semiDiscreteHeatLinearOp nS h).continuous.comp continuous_fst).add
    (continuous_snd.smul continuous_const)

/-- Uniform global Lipschitz continuity of `semiDiscreteHeatField` in the state variable. -/
theorem lipschitzWith_semiDiscreteHeatField (nS : ℕ) (h μ σ : ℝ) (gridX : Fin nS → ℝ)
    (α_val : ℝ) : LipschitzWith ‖semiDiscreteHeatLinearOp nS h‖₊
      (fun S ↦ semiDiscreteHeatField nS h μ σ gridX S α_val) := by
  refine LipschitzWith.of_dist_le_mul fun S₁ S₂ ↦ ?_
  change dist (semiDiscreteHeatLinearOp nS h S₁ + α_val • heatSpatialProfile nS μ σ gridX)
    (semiDiscreteHeatLinearOp nS h S₂ + α_val • heatSpatialProfile nS μ σ gridX) ≤ _
  rw [dist_add_right]; exact (semiDiscreteHeatLinearOp nS h).lipschitzWith.dist_le_mul S₁ S₂

/-- Homogeneous $L^2$ norm dissipation: $\langle \mathbf{S}, \Phi(\mathbf{S}, 0) \rangle \le 0$.
-/
theorem inner_semiDiscreteHeatField_zero_nonpos (nS : ℕ) (h μ σ : ℝ) (gridX : Fin nS → ℝ)
    (S : StateSpace nS) : inner ℝ S (semiDiscreteHeatField nS h μ σ gridX S 0) ≤ 0 := by
  have hinner : inner ℝ S (semiDiscreteHeatField nS h μ σ gridX S 0) =
      -dotProduct S.ofLp (dirichletLaplacian1D nS h *ᵥ S.ofLp) := by
    rw [PiLp.inner_apply]
    simp only [semiDiscreteHeatField, zero_smul, add_zero, RCLike.inner_apply, conj_trivial,
      PiLp.toLp_apply, Pi.neg_apply, dotProduct, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hinner]; exact neg_nonpos.mpr (dotProduct_dirichletLaplacian1D_nonneg nS h S.ofLp)

/-- Existence and uniqueness on $[0, T]$ ($0 \le T$) of the semi-discrete 1D heat equation solution
with $N_S = 20$, $h = 1 / 21$, $\mu = 1$, $\sigma = 0.5$, and sawtooth amplitude. -/
theorem existsUnique_semiDiscreteHeat_sawtooth {T : ℝ} (hT : 0 ≤ T) (S₀ : StateSpace 20) :
    let Φ := semiDiscreteHeatField 20 (1 / 21) 1 (1 / 2) (dirichletGrid 20)
    (∃ S : ℝ → StateSpace 20, IsNonautonomousODESolution Φ sawtoothAmplitude S₀ T S) ∧
      ∀ S₁ S₂ : ℝ → StateSpace 20,
        IsNonautonomousODESolution Φ sawtoothAmplitude S₀ T S₁ →
        IsNonautonomousODESolution Φ sawtoothAmplitude S₀ T S₂ → EqOn S₁ S₂ (Icc 0 T) := by
  intro Φ
  exact existsUnique_on_Icc_stateSpace hT
    (continuous_semiDiscreteHeatField 20 (1 / 21) 1 (1 / 2) (dirichletGrid 20))
    (lipschitzWith_semiDiscreteHeatField 20 (1 / 21) 1 (1 / 2) (dirichletGrid 20))
    (aestronglyMeasurable_sawtoothAmplitude T) ⟨1, fun t _ ↦ norm_sawtoothAmplitude_le_one t⟩ S₀

end Papers.arxiv_2306_15618
