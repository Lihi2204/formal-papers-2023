module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Yalçın Kaya, J. Lyle Noakes, Erchuan
   Zhang, "Multi-objective variational curves", arXiv:2306.15180 (v1),
   https://arxiv.org/abs/2306.15180. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15180.VariationalSetup
public import PaperLib.Optimization.Multiobjective.WeightedConstraint
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Immersion
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Chebyshev, Pascoletti--Serafini, and Weighted-Sum Scalarizations for Variational Curves

Formalizes Sections 2.1--2.2 (`\label{scalarization}` and `\label{sec:ess_weights}`, lines
197--294 of `main.tex`) of *Multi-objective Variational Curves*
(`arXiv:2306.15180v1`):

- **Pareto and weak Pareto sets and fronts (`(MOP)`)**: `curveParetoSet`, `curveParetoFront`,
  `curveWeakParetoSet`, `curveWeakParetoFront`, and subset inclusions.
- **Weighted Chebyshev `(MOP_w)`, utopia shift, and Pascoletti--Serafini `(SP_w)`**:
  `chebyshevCurveObj`, `utopiaChebyshevObj`, `IsPascolettiSerafiniFeasible`,
  `IsPascolettiSerafiniOptimal`, and `isPascolettiSerafiniOptimal_iff_isMinOn_utopiaChebyshevObj`.
- **Weighted-sum scalarization `(MOP_ws)`**: `weightedSumCurveObj`,
  `weightedSumCurveObj_eq_mul_cubicsInTension`, and
  `isMinOn_weightedSumCurveObj_iff_cubicsInTension`.
- **Chebyshev characterization (`\label{scalar_theorem}`)**:
  `isWeaklyEfficient_of_isMinOn_chebyshevCurveObj`,
  `isWeaklyEfficient_iff_exists_pos_chebyshevCurveObj`,
  `isWeaklyEfficient_iff_exists_utopiaChebyshevObj`, the round-sphere geodesic counterexample
  `exists_weaklyEfficient_not_isMinOn_chebyshevCurveObj_sphere`, and the positive $\mathbb{S}^2$
  witness `exists_utopiaChebyshev_and_pascolettiSerafini_witness_sphere`.
- **Ideal costs `(P_i)` and utopian objective values (Remark 1)**: `idealVelocityCost`,
  `idealAccelerationCost`, lower-boundedness `bddBelow_velocityEnergyObj_image` and
  `bddBelow_accelerationEnergyObj_image`, `idealVelocityCost_le`, `idealAccelerationCost_le`,
  `utopia_lt_velocityEnergyObj`, `utopia_lt_accelerationEnergyObj`, and
  `isWeaklyEfficient_iff_exists_utopiaChebyshevObj_of_ideal`.
- **Essential interval of weights `[w₀, w_f]` (`\eqref{w0wf}`, Figure 1)**:
  `essentialWeightLeft`, `essentialWeightRight`, ordering `0 < w₀ ≤ w_f < 1`, ray equations
  `essentialWeightLeft_ray_eq` and `essentialWeightRight_ray_eq`, endpoint saturation
  `isMinOn_utopiaChebyshevObj_of_le_w0` and `isMinOn_utopiaChebyshevObj_of_ge_wf`, converse
  endpoint saturation `accelerationEnergyObj_eq_of_isMinOn_utopiaChebyshevObj_of_le_w0` and
  `velocityEnergyObj_eq_of_isMinOn_utopiaChebyshevObj_of_ge_wf`, and unique-minimizer
  boundary-point saturation `biobjectiveCurveMap_eq_of_unique_min_acceleration_of_le_w0` and
  `biobjectiveCurveMap_eq_of_unique_min_velocity_of_ge_wf`.

## Formalization notes

Theorem 1 (`\label{scalar_theorem}`, `arXiv:2306.15180v1`, lines 212--214) states unshifted
Chebyshev necessity without strict positivity or a utopia shift. On the round unit sphere $S^2$
over $[0, 3\pi/2]$, a great-circle arc $x^*$ has $F_2(x^*) = 0 \le F_2(x)$ and is therefore
weakly Pareto efficient, yet perturbing toward the pole lowers $F_1$ while keeping $F_2 = O(s^2)$,
so $x^*$ minimizes the unshifted Chebyshev functional for no weight $w \in (0, 1)$
(`exists_weaklyEfficient_not_isMinOn_chebyshevCurveObj_sphere`).
-/

@[expose] public section

namespace Papers.arxiv_2306_15180

open Bundle CovariantDerivative Filter Manifold MeasureTheory Metric Multiobjective Set TauCeti
  TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

/-! ### Pareto and weak Pareto sets and fronts for `(MOP)` -/

section VariationalCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The Pareto set of `(MOP)` on `clampedCurveSet` for `biobjectiveCurveMap`. -/
def curveParetoSet (x₀ x₁ : M) (v₀ : TangentSpace I x₀) (v₁ : TangentSpace I x₁)
    (t₀ tf : ℝ) : Set (ℝ → M) :=
  paretoSet (clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) (biobjectiveCurveMap I t₀ tf)

/-- Defining equation for `curveParetoSet`. -/
theorem curveParetoSet_def (x₀ x₁ : M) (v₀ : TangentSpace I x₀) (v₁ : TangentSpace I x₁)
    (t₀ tf : ℝ) : curveParetoSet I x₀ x₁ v₀ v₁ t₀ tf =
      paretoSet (clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) (biobjectiveCurveMap I t₀ tf) := rfl

@[simp, grind =]
theorem mem_curveParetoSet_iff {x₀ x₁ : M} {v₀ : TangentSpace I x₀} {v₁ : TangentSpace I x₁}
    {t₀ tf : ℝ} {x : ℝ → M} : x ∈ curveParetoSet I x₀ x₁ v₀ v₁ t₀ tf ↔
      IsEfficient (clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) (biobjectiveCurveMap I t₀ tf) x := Iff.rfl

/-- The Pareto front of `(MOP)` on `clampedCurveSet` in `Fin 2 → ℝ`. -/
def curveParetoFront (x₀ x₁ : M) (v₀ : TangentSpace I x₀) (v₁ : TangentSpace I x₁)
    (t₀ tf : ℝ) : Set (Fin 2 → ℝ) :=
  paretoFront (clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) (biobjectiveCurveMap I t₀ tf)

/-- Defining equation for `curveParetoFront`. -/
theorem curveParetoFront_def (x₀ x₁ : M) (v₀ : TangentSpace I x₀) (v₁ : TangentSpace I x₁)
    (t₀ tf : ℝ) : curveParetoFront I x₀ x₁ v₀ v₁ t₀ tf =
      paretoFront (clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) (biobjectiveCurveMap I t₀ tf) := rfl

@[simp, grind =]
theorem mem_curveParetoFront_iff {x₀ x₁ : M} {v₀ : TangentSpace I x₀} {v₁ : TangentSpace I x₁}
    {t₀ tf : ℝ} {y : Fin 2 → ℝ} : y ∈ curveParetoFront I x₀ x₁ v₀ v₁ t₀ tf ↔
      ∃ x, IsEfficient (clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) (biobjectiveCurveMap I t₀ tf) x ∧
        biobjectiveCurveMap I t₀ tf x = y := mem_paretoFront_iff

/-- The weak Pareto set of `(MOP)` on `clampedCurveSet` for `biobjectiveCurveMap`. -/
def curveWeakParetoSet (x₀ x₁ : M) (v₀ : TangentSpace I x₀) (v₁ : TangentSpace I x₁)
    (t₀ tf : ℝ) : Set (ℝ → M) :=
  weakParetoSet (clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) (biobjectiveCurveMap I t₀ tf)

/-- Defining equation for `curveWeakParetoSet`. -/
theorem curveWeakParetoSet_def (x₀ x₁ : M) (v₀ : TangentSpace I x₀) (v₁ : TangentSpace I x₁)
    (t₀ tf : ℝ) : curveWeakParetoSet I x₀ x₁ v₀ v₁ t₀ tf =
      weakParetoSet (clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) (biobjectiveCurveMap I t₀ tf) := rfl

@[simp, grind =]
theorem mem_curveWeakParetoSet_iff {x₀ x₁ : M} {v₀ : TangentSpace I x₀} {v₁ : TangentSpace I x₁}
    {t₀ tf : ℝ} {x : ℝ → M} : x ∈ curveWeakParetoSet I x₀ x₁ v₀ v₁ t₀ tf ↔
      IsWeaklyEfficient (clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) (biobjectiveCurveMap I t₀ tf) x :=
  Iff.rfl

/-- The weak Pareto front of `(MOP)` on `clampedCurveSet` in `Fin 2 → ℝ`. -/
def curveWeakParetoFront (x₀ x₁ : M) (v₀ : TangentSpace I x₀) (v₁ : TangentSpace I x₁)
    (t₀ tf : ℝ) : Set (Fin 2 → ℝ) :=
  weakParetoFront (clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) (biobjectiveCurveMap I t₀ tf)

/-- Defining equation for `curveWeakParetoFront`. -/
theorem curveWeakParetoFront_def (x₀ x₁ : M) (v₀ : TangentSpace I x₀) (v₁ : TangentSpace I x₁)
    (t₀ tf : ℝ) : curveWeakParetoFront I x₀ x₁ v₀ v₁ t₀ tf =
      weakParetoFront (clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) (biobjectiveCurveMap I t₀ tf) := rfl

@[simp, grind =]
theorem mem_curveWeakParetoFront_iff {x₀ x₁ : M} {v₀ : TangentSpace I x₀}
    {v₁ : TangentSpace I x₁} {t₀ tf : ℝ} {y : Fin 2 → ℝ} :
    y ∈ curveWeakParetoFront I x₀ x₁ v₀ v₁ t₀ tf ↔
      ∃ x, IsWeaklyEfficient (clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf)
        (biobjectiveCurveMap I t₀ tf) x ∧ biobjectiveCurveMap I t₀ tf x = y :=
  mem_weakParetoFront_iff

/-- Every Pareto-efficient clamped curve is weakly Pareto efficient. -/
theorem curveParetoSet_subset_curveWeakParetoSet (x₀ x₁ : M) (v₀ : TangentSpace I x₀)
    (v₁ : TangentSpace I x₁) (t₀ tf : ℝ) :
    curveParetoSet I x₀ x₁ v₀ v₁ t₀ tf ⊆ curveWeakParetoSet I x₀ x₁ v₀ v₁ t₀ tf :=
  paretoSet_subset_weakParetoSet _ _

/-- The Pareto front of clamped curves is contained in the weak Pareto front. -/
theorem curveParetoFront_subset_curveWeakParetoFront (x₀ x₁ : M) (v₀ : TangentSpace I x₀)
    (v₁ : TangentSpace I x₁) (t₀ tf : ℝ) :
    curveParetoFront I x₀ x₁ v₀ v₁ t₀ tf ⊆ curveWeakParetoFront I x₀ x₁ v₀ v₁ t₀ tf :=
  paretoFront_subset_weakParetoFront _ _

/-! ### Weighted Chebyshev problem `(MOP_w)`, utopia shift, `(SP_w)`, and `(MOP_ws)` -/

/-- The weighted Chebyshev objective $\max\{w F_1(x), (1 - w) F_2(x)\}$ (`(MOP_w)`). -/
def chebyshevCurveObj (w : ℝ) (x : ℝ → M) (t₀ tf : ℝ) : ℝ :=
  max (w * velocityEnergyObj I x t₀ tf) ((1 - w) * accelerationEnergyObj I x t₀ tf)

/-- Defining equation for `chebyshevCurveObj`. -/
theorem chebyshevCurveObj_def (w : ℝ) (x : ℝ → M) (t₀ tf : ℝ) : chebyshevCurveObj I w x t₀ tf =
    max (w * velocityEnergyObj I x t₀ tf) ((1 - w) * accelerationEnergyObj I x t₀ tf) := rfl

/-- The utopia-shifted weighted Chebyshev objective
$\max\{w (F_1(x) - \beta_1), (1 - w) (F_2(x) - \beta_2)\}$. -/
def utopiaChebyshevObj (β₁ β₂ w : ℝ) (x : ℝ → M) (t₀ tf : ℝ) : ℝ :=
  max (w * (velocityEnergyObj I x t₀ tf - β₁)) ((1 - w) * (accelerationEnergyObj I x t₀ tf - β₂))

/-- Defining equation for `utopiaChebyshevObj`. -/
theorem utopiaChebyshevObj_def (β₁ β₂ w : ℝ) (x : ℝ → M) (t₀ tf : ℝ) :
    utopiaChebyshevObj I β₁ β₂ w x t₀ tf =
      max (w * (velocityEnergyObj I x t₀ tf - β₁))
        ((1 - w) * (accelerationEnergyObj I x t₀ tf - β₂)) := rfl

@[simp]
theorem utopiaChebyshevObj_zero_zero (w : ℝ) (x : ℝ → M) (t₀ tf : ℝ) :
    utopiaChebyshevObj I 0 0 w x t₀ tf = chebyshevCurveObj I w x t₀ tf := by
  simp [utopiaChebyshevObj_def, chebyshevCurveObj_def]

/-- When $\beta_1 \le F_1(x)$ and $\beta_2 \le F_2(x)$, `utopiaChebyshevObj` equals
`Multiobjective.chebyshevObj ![w, 1 - w] ![β₁, β₂] (biobjectiveCurveMap I t₀ tf) x`. -/
theorem utopiaChebyshevObj_eq_chebyshevObj {β₁ β₂ w t₀ tf : ℝ} {x : ℝ → M}
    (hβ₁ : β₁ ≤ velocityEnergyObj I x t₀ tf) (hβ₂ : β₂ ≤ accelerationEnergyObj I x t₀ tf) :
    utopiaChebyshevObj I β₁ β₂ w x t₀ tf =
      chebyshevObj ![w, 1 - w] ![β₁, β₂] (biobjectiveCurveMap I t₀ tf) x := by
  have hz : ∀ i : Fin 2, (![β₁, β₂] i) ≤ biobjectiveCurveMap I t₀ tf x i :=
    (Fin.forall_fin_two (p := fun i : Fin 2 ↦ ![β₁, β₂] i ≤ biobjectiveCurveMap I t₀ tf x i)).mpr
      ⟨hβ₁, hβ₂⟩
  rw [chebyshevObj_eq_sup'_sub hz, utopiaChebyshevObj_def]
  refine le_antisymm (max_le
      (Finset.le_sup' (fun i : Fin 2 ↦
        ![w, 1 - w] i * (biobjectiveCurveMap I t₀ tf x i - ![β₁, β₂] i)) (Finset.mem_univ 0))
      (Finset.le_sup' (fun i : Fin 2 ↦
        ![w, 1 - w] i * (biobjectiveCurveMap I t₀ tf x i - ![β₁, β₂] i)) (Finset.mem_univ 1)))
    (Finset.sup'_le _ _ fun i _ ↦ ?_)
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- When $t_0 \le t_f$, `chebyshevCurveObj` equals
`Multiobjective.chebyshevObj ![w, 1 - w] ![0, 0] (biobjectiveCurveMap I t₀ tf) x`. -/
theorem chebyshevCurveObj_eq_chebyshevObj {w t₀ tf : ℝ} {x : ℝ → M} (ht : t₀ ≤ tf) :
    chebyshevCurveObj I w x t₀ tf =
      chebyshevObj ![w, 1 - w] ![0, 0] (biobjectiveCurveMap I t₀ tf) x := by
  rw [← utopiaChebyshevObj_zero_zero]
  exact utopiaChebyshevObj_eq_chebyshevObj I
    (velocityEnergyObj_nonneg I x ht) (accelerationEnergyObj_nonneg I x ht)

/-- Nonnegativity of `utopiaChebyshevObj` when $w \ge 0$ and $\beta_i \le F_i(x)$. -/
theorem utopiaChebyshevObj_nonneg {β₁ β₂ w t₀ tf : ℝ} {x : ℝ → M}
    (hw0 : 0 ≤ w) (hβ₁ : β₁ ≤ velocityEnergyObj I x t₀ tf) :
    0 ≤ utopiaChebyshevObj I β₁ β₂ w x t₀ tf :=
  le_max_of_le_left (mul_nonneg hw0 (sub_nonneg.mpr hβ₁))

/-- Feasibility predicate for the smooth Pascoletti--Serafini problem `(SP_w)`:
$\alpha \ge 0$, $w(F_1(x) - \beta_1) \le \alpha$, and $(1 - w)(F_2(x) - \beta_2) \le \alpha$. -/
def IsPascolettiSerafiniFeasible (β₁ β₂ w t₀ tf : ℝ) (x : ℝ → M) (α : ℝ) : Prop :=
  0 ≤ α ∧ w * (velocityEnergyObj I x t₀ tf - β₁) ≤ α ∧
    (1 - w) * (accelerationEnergyObj I x t₀ tf - β₂) ≤ α

/-- Defining characterization of `IsPascolettiSerafiniFeasible`. -/
theorem isPascolettiSerafiniFeasible_def (β₁ β₂ w t₀ tf : ℝ) (x : ℝ → M) (α : ℝ) :
    IsPascolettiSerafiniFeasible I β₁ β₂ w t₀ tf x α ↔
      0 ≤ α ∧ w * (velocityEnergyObj I x t₀ tf - β₁) ≤ α ∧
        (1 - w) * (accelerationEnergyObj I x t₀ tf - β₂) ≤ α := Iff.rfl

@[simp, grind =]
theorem isPascolettiSerafiniFeasible_iff {β₁ β₂ w t₀ tf : ℝ} {x : ℝ → M} {α : ℝ} :
    IsPascolettiSerafiniFeasible I β₁ β₂ w t₀ tf x α ↔
      0 ≤ α ∧ utopiaChebyshevObj I β₁ β₂ w x t₀ tf ≤ α := by
  simp only [isPascolettiSerafiniFeasible_def, utopiaChebyshevObj_def, max_le_iff]

/-- Optimality predicate for `(SP_w)`: `(xStar, αStar)` is feasible in `clampedCurveSet × [0, ∞)`
and achieves the minimum value `αStar ≤ α` among all feasible pairs `(x, α)`. -/
def IsPascolettiSerafiniOptimal (x₀ x₁ : M) (v₀ : TangentSpace I x₀) (v₁ : TangentSpace I x₁)
    (β₁ β₂ w t₀ tf : ℝ) (xStar : ℝ → M) (αStar : ℝ) : Prop :=
  xStar ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf ∧
    IsPascolettiSerafiniFeasible I β₁ β₂ w t₀ tf xStar αStar ∧
    ∀ x α, x ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf →
      IsPascolettiSerafiniFeasible I β₁ β₂ w t₀ tf x α → αStar ≤ α

/-- Defining characterization of `IsPascolettiSerafiniOptimal`. -/
theorem isPascolettiSerafiniOptimal_def (x₀ x₁ : M) (v₀ : TangentSpace I x₀)
    (v₁ : TangentSpace I x₁) (β₁ β₂ w t₀ tf : ℝ) (xStar : ℝ → M) (αStar : ℝ) :
    IsPascolettiSerafiniOptimal I x₀ x₁ v₀ v₁ β₁ β₂ w t₀ tf xStar αStar ↔
      xStar ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf ∧
        IsPascolettiSerafiniFeasible I β₁ β₂ w t₀ tf xStar αStar ∧
        ∀ x α, x ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf →
          IsPascolettiSerafiniFeasible I β₁ β₂ w t₀ tf x α → αStar ≤ α := Iff.rfl

/-- Any minimizer `xStar` of `utopiaChebyshevObj` on `clampedCurveSet` solves `(SP_w)` with
`αStar = utopiaChebyshevObj I β₁ β₂ w xStar t₀ tf`. -/
theorem isPascolettiSerafiniOptimal_utopiaChebyshevObj {x₀ x₁ : M} {v₀ : TangentSpace I x₀}
    {v₁ : TangentSpace I x₁} {β₁ β₂ w t₀ tf : ℝ} {xStar : ℝ → M}
    (hw0 : 0 ≤ w) (hxStar : xStar ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf)
    (hβ : ∀ x ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf,
      β₁ ≤ velocityEnergyObj I x t₀ tf ∧ β₂ ≤ accelerationEnergyObj I x t₀ tf)
    (hmin : IsMinOn (fun x ↦ utopiaChebyshevObj I β₁ β₂ w x t₀ tf)
      (clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) xStar) :
    IsPascolettiSerafiniOptimal I x₀ x₁ v₀ v₁ β₁ β₂ w t₀ tf xStar
      (utopiaChebyshevObj I β₁ β₂ w xStar t₀ tf) := by
  refine ⟨hxStar, (isPascolettiSerafiniFeasible_iff I).mpr
    ⟨utopiaChebyshevObj_nonneg I hw0 (hβ xStar hxStar).1, le_rfl⟩, fun x α hx hfeas ↦ ?_⟩
  exact (hmin hx).trans ((isPascolettiSerafiniFeasible_iff I).mp hfeas).2

/-- **Equivalence of `(SP_w)` and utopia-shifted Chebyshev minimization**: for $w \ge 0$ and
$\beta_i \le F_i(x)$ on $\mathcal{X}$, `xStar ∈ \mathcal{X}` admits an optimal goal variable
$\alpha^* \ge 0$ for `(SP_w)` if and only if `xStar` minimizes `utopiaChebyshevObj` on
$\mathcal{X}$. -/
theorem isPascolettiSerafiniOptimal_iff_isMinOn_utopiaChebyshevObj {x₀ x₁ : M}
    {v₀ : TangentSpace I x₀} {v₁ : TangentSpace I x₁} {β₁ β₂ w t₀ tf : ℝ} {xStar : ℝ → M}
    (hw0 : 0 ≤ w) (hxStar : xStar ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf)
    (hβ : ∀ x ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf,
      β₁ ≤ velocityEnergyObj I x t₀ tf ∧ β₂ ≤ accelerationEnergyObj I x t₀ tf) :
    (∃ αStar, IsPascolettiSerafiniOptimal I x₀ x₁ v₀ v₁ β₁ β₂ w t₀ tf xStar αStar) ↔
      IsMinOn (fun x ↦ utopiaChebyshevObj I β₁ β₂ w x t₀ tf)
        (clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) xStar := by
  refine ⟨?_, fun hmin ↦ ⟨_, isPascolettiSerafiniOptimal_utopiaChebyshevObj I hw0 hxStar hβ hmin⟩⟩
  rintro ⟨αStar, -, hfeasStar, hopt⟩ x hx
  have hfeasX : IsPascolettiSerafiniFeasible I β₁ β₂ w t₀ tf x
      (utopiaChebyshevObj I β₁ β₂ w x t₀ tf) := (isPascolettiSerafiniFeasible_iff I).mpr
    ⟨utopiaChebyshevObj_nonneg I hw0 (hβ x hx).1, le_rfl⟩
  exact ((isPascolettiSerafiniFeasible_iff I).mp hfeasStar).2.trans (hopt x _ hx hfeasX)

/-- The weighted-sum scalarization objective $w F_1(x) + (1 - w) F_2(x)$ of `(MOP_ws)`. -/
def weightedSumCurveObj (w : ℝ) (x : ℝ → M) (t₀ tf : ℝ) : ℝ :=
  w * velocityEnergyObj I x t₀ tf + (1 - w) * accelerationEnergyObj I x t₀ tf

/-- Defining equation for `weightedSumCurveObj`. -/
theorem weightedSumCurveObj_def (w : ℝ) (x : ℝ → M) (t₀ tf : ℝ) : weightedSumCurveObj I w x t₀ tf =
    w * velocityEnergyObj I x t₀ tf + (1 - w) * accelerationEnergyObj I x t₀ tf := rfl

/-- Connection between `weightedSumCurveObj` and `Multiobjective.weightedObj`. -/
theorem weightedSumCurveObj_eq_weightedObj (w : ℝ) (x : ℝ → M) (t₀ tf : ℝ) :
    weightedSumCurveObj I w x t₀ tf = weightedObj ![w, 1 - w] (biobjectiveCurveMap I t₀ tf) x := by
  rw [weightedSumCurveObj_def, weightedObj_fin_two]; rfl

/-- For $w \ne 1$, `(MOP_ws)` equals $(1 - w)$ times `\eqref{CIT}` with $\tau = w / (1 - w)$. -/
theorem weightedSumCurveObj_eq_mul_cubicsInTension {w : ℝ} (hw : w ≠ 1) (x : ℝ → M) (t₀ tf : ℝ) :
    weightedSumCurveObj I w x t₀ tf =
      (1 - w) * cubicsInTensionFunctional I (w / (1 - w)) x t₀ tf := by
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
  rw [weightedSumCurveObj_def, cubicsInTensionFunctional_def, mul_add, ← mul_assoc,
    mul_div_cancel₀ w h1w]

/-- For $w < 1$, minimizing `(MOP_ws)` over `S` is equivalent to minimizing `\eqref{CIT}` with
$\tau = w / (1 - w)$ over `S`. -/
theorem isMinOn_weightedSumCurveObj_iff_cubicsInTension {w : ℝ} (hw : w < 1)
    (S : Set (ℝ → M)) (xStar : ℝ → M) (t₀ tf : ℝ) :
    IsMinOn (fun x ↦ weightedSumCurveObj I w x t₀ tf) S xStar ↔
      IsMinOn (fun x ↦ cubicsInTensionFunctional I (w / (1 - w)) x t₀ tf) S xStar := by
  simp only [isMinOn_iff, weightedSumCurveObj_eq_mul_cubicsInTension I hw.ne,
    mul_le_mul_iff_right₀ (sub_pos.mpr hw)]

/-! ### Chebyshev characterization of weak Pareto efficiency (`\label{scalar_theorem}`) -/

/-- **Sufficiency direction of Theorem 1 (`\label{scalar_theorem}`)**: any clamped curve `xStar`
minimizing `chebyshevCurveObj I w · t₀ tf` for some $w \in (0, 1)$ ($t_0 \le t_f$) is weakly
Pareto efficient for `(MOP)`. -/
theorem isWeaklyEfficient_of_isMinOn_chebyshevCurveObj {x₀ x₁ : M} {v₀ : TangentSpace I x₀}
    {v₁ : TangentSpace I x₁} {t₀ tf w : ℝ} {xStar : ℝ → M}
    (hxStar : xStar ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf)
    (hw0 : 0 < w) (hw1 : w < 1) (ht : t₀ ≤ tf)
    (hmin : IsMinOn (fun x ↦ chebyshevCurveObj I w x t₀ tf)
      (clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) xStar) :
    IsWeaklyEfficient (clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf)
      (biobjectiveCurveMap I t₀ tf) xStar := by
  refine Multiobjective.isWeaklyEfficient_of_isMinOn_chebyshevObj
    (w := ![w, 1 - w]) (zStar := ![0, 0]) hxStar
    ((Fin.forall_fin_two (p := fun i : Fin 2 ↦ 0 < ![w, 1 - w] i)).mpr ⟨hw0, sub_pos.mpr hw1⟩)
    (fun x _ ↦ (Fin.forall_fin_two
      (p := fun i : Fin 2 ↦ ![0, 0] i ≤ biobjectiveCurveMap I t₀ tf x i)).mpr
      ⟨velocityEnergyObj_nonneg I x ht, accelerationEnergyObj_nonneg I x ht⟩)
    fun x hx ↦ ?_
  simpa only [← chebyshevCurveObj_eq_chebyshevObj I ht] using hmin hx

/-- **Repaired Theorem 1 (`\label{scalar_theorem}`) under utopia shifting**: when
$\beta_1 < F_1(x)$ and $\beta_2 < F_2(x)$ on $\mathcal{X}$, `xStar` is weakly Pareto efficient
iff `xStar ∈ \mathcal{X}` minimizes `utopiaChebyshevObj` for some $w \in (0, 1)$. -/
theorem isWeaklyEfficient_iff_exists_utopiaChebyshevObj {x₀ x₁ : M} {v₀ : TangentSpace I x₀}
    {v₁ : TangentSpace I x₁} {β₁ β₂ t₀ tf : ℝ} {xStar : ℝ → M}
    (hβ : ∀ x ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf,
      β₁ < velocityEnergyObj I x t₀ tf ∧ β₂ < accelerationEnergyObj I x t₀ tf) :
    IsWeaklyEfficient (clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf)
      (biobjectiveCurveMap I t₀ tf) xStar ↔
    xStar ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf ∧
      ∃ w : ℝ, 0 < w ∧ w < 1 ∧
        IsMinOn (fun x ↦ utopiaChebyshevObj I β₁ β₂ w x t₀ tf)
          (clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) xStar := by
  constructor
  · intro hW
    have hxStar := hW.mem; obtain ⟨h1, h2⟩ := hβ xStar hxStar
    have hd1 : 0 < velocityEnergyObj I xStar t₀ tf - β₁ := sub_pos.mpr h1
    have hd2 : 0 < accelerationEnergyObj I xStar t₀ tf - β₂ := sub_pos.mpr h2
    let w : ℝ := (accelerationEnergyObj I xStar t₀ tf - β₂) /
      ((velocityEnergyObj I xStar t₀ tf - β₁) + (accelerationEnergyObj I xStar t₀ tf - β₂))
    have hw0 : 0 < w := div_pos hd2 (add_pos hd1 hd2)
    have hw1 : w < 1 := (div_lt_one (add_pos hd1 hd2)).mpr (lt_add_of_pos_left _ hd1)
    have h1w : 1 - w = (velocityEnergyObj I xStar t₀ tf - β₁) /
        ((velocityEnergyObj I xStar t₀ tf - β₁) + (accelerationEnergyObj I xStar t₀ tf - β₂)) := by
      dsimp only [w]; rw [one_sub_div (add_pos hd1 hd2).ne']; ring
    have heq : w * (velocityEnergyObj I xStar t₀ tf - β₁) =
        (1 - w) * (accelerationEnergyObj I xStar t₀ tf - β₂) := by
      dsimp only [w]; rw [h1w]; ring
    refine ⟨hxStar, w, hw0, hw1, isMinOn_iff.mpr fun x hx ↦ ?_⟩
    rw [utopiaChebyshevObj_def, heq, max_self]
    obtain ⟨i, hi⟩ := (isWeaklyEfficient_iff_exists_le.mp hW).2 x hx
    fin_cases i
    · have hle : velocityEnergyObj I xStar t₀ tf ≤ velocityEnergyObj I x t₀ tf := hi
      rw [← heq]
      exact le_max_of_le_left (mul_le_mul_of_nonneg_left (sub_le_sub_right hle β₁) hw0.le)
    · have hle : accelerationEnergyObj I xStar t₀ tf ≤ accelerationEnergyObj I x t₀ tf := hi
      exact le_max_of_le_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_right hle β₂) (sub_pos.mpr hw1).le)
  · rintro ⟨hxStar, w, hw0, hw1, hmin⟩
    refine Multiobjective.isWeaklyEfficient_of_isMinOn_chebyshevObj
      (w := ![w, 1 - w]) (zStar := ![β₁, β₂]) hxStar
      ((Fin.forall_fin_two (p := fun i : Fin 2 ↦ 0 < ![w, 1 - w] i)).mpr ⟨hw0, sub_pos.mpr hw1⟩)
      (fun x hx ↦ (Fin.forall_fin_two
        (p := fun i : Fin 2 ↦ ![β₁, β₂] i ≤ biobjectiveCurveMap I t₀ tf x i)).mpr
        ⟨(hβ x hx).1.le, (hβ x hx).2.le⟩)
      fun x hx ↦ ?_
    rw [Set.mem_ofPred_eq,
      ← utopiaChebyshevObj_eq_chebyshevObj I (hβ xStar hxStar).1.le (hβ xStar hxStar).2.le,
      ← utopiaChebyshevObj_eq_chebyshevObj I (hβ x hx).1.le (hβ x hx).2.le]
    exact hmin hx

/-- **Repaired Theorem 1 (`\label{scalar_theorem}`) under strict positivity**: when $F_1(x) > 0$
and $F_2(x) > 0$ on $\mathcal{X}$, `xStar` is weakly Pareto efficient iff `xStar ∈ \mathcal{X}`
minimizes `chebyshevCurveObj I w · t₀ tf` for some $w \in (0, 1)$. -/
theorem isWeaklyEfficient_iff_exists_pos_chebyshevCurveObj {x₀ x₁ : M} {v₀ : TangentSpace I x₀}
    {v₁ : TangentSpace I x₁} {t₀ tf : ℝ} {xStar : ℝ → M}
    (hpos : ∀ x ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf,
      0 < velocityEnergyObj I x t₀ tf ∧ 0 < accelerationEnergyObj I x t₀ tf) :
    IsWeaklyEfficient (clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf)
      (biobjectiveCurveMap I t₀ tf) xStar ↔
    xStar ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf ∧
      ∃ w : ℝ, 0 < w ∧ w < 1 ∧
        IsMinOn (fun x ↦ chebyshevCurveObj I w x t₀ tf)
          (clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) xStar := by
  simpa only [utopiaChebyshevObj_zero_zero] using
    isWeaklyEfficient_iff_exists_utopiaChebyshevObj I (β₁ := 0) (β₂ := 0) hpos

end VariationalCurves

/-! ### Ideal costs `(P_i)` and utopian objective values (Remark 1) -/

section VelocityIdealCost

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The ideal velocity cost $F_1^* = \inf_{x \in \mathcal{X}} F_1(x)$ of problem `(P_1)`. -/
def idealVelocityCost (x₀ x₁ : M) (v₀ : TangentSpace I x₀) (v₁ : TangentSpace I x₁)
    (t₀ tf : ℝ) : ℝ :=
  sInf ((fun x ↦ velocityEnergyObj I x t₀ tf) '' clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf)

/-- Defining equation for `idealVelocityCost`. -/
theorem idealVelocityCost_def (x₀ x₁ : M) (v₀ : TangentSpace I x₀) (v₁ : TangentSpace I x₁)
    (t₀ tf : ℝ) :
    idealVelocityCost I x₀ x₁ v₀ v₁ t₀ tf =
      sInf ((fun x ↦ velocityEnergyObj I x t₀ tf) '' clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) :=
  rfl

/-- Well-definedness of `(P_1)` (Remark 1): for $t_0 \le t_f$, the image of $F_1$ over
$\mathcal{X}$ is bounded below by $0$. -/
theorem bddBelow_velocityEnergyObj_image {x₀ x₁ : M} {v₀ : TangentSpace I x₀}
    {v₁ : TangentSpace I x₁} {t₀ tf : ℝ} (ht : t₀ ≤ tf) :
    BddBelow
      ((fun x ↦ velocityEnergyObj I x t₀ tf) '' clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) :=
  ⟨0, by rintro _ ⟨x, _, rfl⟩; exact velocityEnergyObj_nonneg I x ht⟩

/-- For $t_0 \le t_f$ and $x \in \mathcal{X}$, the ideal cost $F_1^*$ satisfies
$F_1^* \le F_1(x)$. -/
theorem idealVelocityCost_le {x₀ x₁ : M} {v₀ : TangentSpace I x₀} {v₁ : TangentSpace I x₁}
    {t₀ tf : ℝ} {x : ℝ → M} (ht : t₀ ≤ tf)
    (hx : x ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) :
    idealVelocityCost I x₀ x₁ v₀ v₁ t₀ tf ≤ velocityEnergyObj I x t₀ tf :=
  csInf_le (bddBelow_velocityEnergyObj_image I ht) ⟨x, hx, rfl⟩

/-- For $t_0 \le t_f$, $\varepsilon > 0$, and $x \in \mathcal{X}$, the utopian value
$\beta_1^* = F_1^* - \varepsilon$ satisfies $\beta_1^* < F_1(x)$. -/
theorem utopia_lt_velocityEnergyObj {x₀ x₁ : M} {v₀ : TangentSpace I x₀}
    {v₁ : TangentSpace I x₁} {t₀ tf ε : ℝ} {x : ℝ → M} (ht : t₀ ≤ tf) (hε : 0 < ε)
    (hx : x ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) :
    idealVelocityCost I x₀ x₁ v₀ v₁ t₀ tf - ε < velocityEnergyObj I x t₀ tf := by
  linarith [idealVelocityCost_le I ht hx]

end VelocityIdealCost

section AccelerationIdealCost

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The ideal acceleration cost $F_2^* = \inf_{x \in \mathcal{X}} F_2(x)$ of problem `(P_2)`. -/
def idealAccelerationCost (x₀ x₁ : M) (v₀ : TangentSpace I x₀) (v₁ : TangentSpace I x₁)
    (t₀ tf : ℝ) : ℝ :=
  sInf ((fun x ↦ accelerationEnergyObj I x t₀ tf) '' clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf)

/-- Defining equation for `idealAccelerationCost`. -/
theorem idealAccelerationCost_def (x₀ x₁ : M) (v₀ : TangentSpace I x₀)
    (v₁ : TangentSpace I x₁) (t₀ tf : ℝ) :
    idealAccelerationCost I x₀ x₁ v₀ v₁ t₀ tf =
      sInf ((fun x ↦ accelerationEnergyObj I x t₀ tf) ''
        clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) :=
  rfl

/-- Well-definedness of `(P_2)` (Remark 1): for $t_0 \le t_f$, the image of $F_2$ over
$\mathcal{X}$ is bounded below by $0$. -/
theorem bddBelow_accelerationEnergyObj_image {x₀ x₁ : M} {v₀ : TangentSpace I x₀}
    {v₁ : TangentSpace I x₁} {t₀ tf : ℝ} (ht : t₀ ≤ tf) :
    BddBelow
      ((fun x ↦ accelerationEnergyObj I x t₀ tf) '' clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) :=
  ⟨0, by rintro _ ⟨x, _, rfl⟩; exact accelerationEnergyObj_nonneg I x ht⟩

/-- For $t_0 \le t_f$ and $x \in \mathcal{X}$, the ideal cost $F_2^*$ satisfies
$F_2^* \le F_2(x)$. -/
theorem idealAccelerationCost_le {x₀ x₁ : M} {v₀ : TangentSpace I x₀}
    {v₁ : TangentSpace I x₁} {t₀ tf : ℝ} {x : ℝ → M} (ht : t₀ ≤ tf)
    (hx : x ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) :
    idealAccelerationCost I x₀ x₁ v₀ v₁ t₀ tf ≤ accelerationEnergyObj I x t₀ tf :=
  csInf_le (bddBelow_accelerationEnergyObj_image I ht) ⟨x, hx, rfl⟩

/-- For $t_0 \le t_f$, $\varepsilon > 0$, and $x \in \mathcal{X}$, the utopian value
$\beta_2^* = F_2^* - \varepsilon$ satisfies $\beta_2^* < F_2(x)$. -/
theorem utopia_lt_accelerationEnergyObj {x₀ x₁ : M} {v₀ : TangentSpace I x₀}
    {v₁ : TangentSpace I x₁} {t₀ tf ε : ℝ} {x : ℝ → M} (ht : t₀ ≤ tf) (hε : 0 < ε)
    (hx : x ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) :
    idealAccelerationCost I x₀ x₁ v₀ v₁ t₀ tf - ε < accelerationEnergyObj I x t₀ tf := by
  linarith [idealAccelerationCost_le I ht hx]

/-- **Chebyshev characterization with ideal-cost utopia vector**: for $t_0 \le t_f$ and any
$\varepsilon_1, \varepsilon_2 > 0$, setting $\beta_i^* = F_i^* - \varepsilon_i$, `xStar` is
weakly Pareto efficient for `(MOP)` iff `xStar ∈ \mathcal{X}` minimizes
`utopiaChebyshevObj I β₁* β₂* w · t₀ tf` over $\mathcal{X}$ for some $w \in (0, 1)$. -/
theorem isWeaklyEfficient_iff_exists_utopiaChebyshevObj_of_ideal
    {x₀ x₁ : M} {v₀ : TangentSpace I x₀} {v₁ : TangentSpace I x₁}
    {t₀ tf ε₁ ε₂ : ℝ} {xStar : ℝ → M} (ht : t₀ ≤ tf) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    IsWeaklyEfficient (clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf)
      (biobjectiveCurveMap I t₀ tf) xStar ↔
    xStar ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf ∧
      ∃ w : ℝ, 0 < w ∧ w < 1 ∧
        IsMinOn (fun x ↦ utopiaChebyshevObj I
            (idealVelocityCost I x₀ x₁ v₀ v₁ t₀ tf - ε₁)
            (idealAccelerationCost I x₀ x₁ v₀ v₁ t₀ tf - ε₂) w x t₀ tf)
          (clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) xStar :=
  isWeaklyEfficient_iff_exists_utopiaChebyshevObj I
    (fun _ hx ↦ ⟨utopia_lt_velocityEnergyObj I ht hε₁ hx,
      utopia_lt_accelerationEnergyObj I ht hε₂ hx⟩)

end AccelerationIdealCost

/-! #### Round-sphere counterexample to unshifted Chebyshev necessity -/

section SphereCounterexample

private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
private def sphereBump (t : ℝ) : ℝ := (Real.sin (2 * t / 3)) ^ 2
private def sphereBumpDeriv (t : ℝ) : ℝ :=
  (4 / 3) * Real.sin (2 * t / 3) * Real.cos (2 * t / 3)
private def sphereBumpSecondDeriv (t : ℝ) : ℝ :=
  (8 / 9) * ((Real.cos (2 * t / 3)) ^ 2 - (Real.sin (2 * t / 3)) ^ 2)

private lemma hasDerivAt_sin_div3 (k t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Real.sin (k * r / 3)) (Real.cos (k * t / 3) * (k / 3)) t := by
  simpa only [Function.comp_def, id_eq] using (((Real.hasDerivAt_sin (k * t / 3)).comp t
    (((hasDerivAt_id t).const_mul k).div_const 3)).congr_deriv (by ring))

private lemma hasDerivAt_cos_div3 (k t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Real.cos (k * r / 3)) (-Real.sin (k * t / 3) * (k / 3)) t := by
  simpa only [Function.comp_def, id_eq] using (((Real.hasDerivAt_cos (k * t / 3)).comp t
    (((hasDerivAt_id t).const_mul k).div_const 3)).congr_deriv (by ring))

private lemma hasDerivAt_sphereBump (t : ℝ) : HasDerivAt sphereBump (sphereBumpDeriv t) t :=
  ((hasDerivAt_sin_div3 2 t).pow 2).congr_deriv (by dsimp only [sphereBumpDeriv]; ring)

private lemma hasDerivAt_sphereBumpDeriv (t : ℝ) :
    HasDerivAt sphereBumpDeriv (sphereBumpSecondDeriv t) t :=
  (((hasDerivAt_sin_div3 2 t).const_mul (4 / 3)).mul (hasDerivAt_cos_div3 2 t)).congr_deriv
    (by dsimp only [sphereBumpSecondDeriv]; ring)

private lemma sphereBump_bounds (t : ℝ) :
    0 ≤ sphereBump t ∧ sphereBump t ≤ 1 ∧
      |sphereBumpDeriv t| ≤ 4 / 3 ∧ |sphereBumpSecondDeriv t| ≤ 2 := by
  have hs1 := abs_le.mp (Real.abs_sin_le_one (2 * t / 3))
  have hc1 := abs_le.mp (Real.abs_cos_le_one (2 * t / 3))
  refine ⟨sq_nonneg _, ?_, ?_, ?_⟩
  · dsimp only [sphereBump]; nlinarith
  · dsimp only [sphereBumpDeriv]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
    nlinarith [abs_nonneg (Real.sin (2 * t / 3)), abs_nonneg (Real.cos (2 * t / 3)),
      Real.abs_sin_le_one (2 * t / 3), Real.abs_cos_le_one (2 * t / 3)]
  · dsimp only [sphereBumpSecondDeriv]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8 / 9)]
    have hsub := abs_sub ((Real.cos (2 * t / 3)) ^ 2) ((Real.sin (2 * t / 3)) ^ 2)
    rw [abs_sq, abs_sq] at hsub; nlinarith

private lemma integral_sphereBumpDeriv_sq_sub_three_quarters_sq :
    (∫ t in (0 : ℝ)..(3 * Real.pi / 2),
      (sphereBumpDeriv t ^ 2 - (3 / 4) * sphereBump t ^ 2)) = -17 * Real.pi / 192 := by
  let H : ℝ → ℝ := fun t ↦
    (-17 / 288) * t + (9 / 32) * Real.sin (4 * t / 3) - (91 / 768) * Real.sin (8 * t / 3)
  have hH : ∀ t ∈ uIcc (0 : ℝ) (3 * Real.pi / 2),
      HasDerivAt H (sphereBumpDeriv t ^ 2 - (3 / 4) * sphereBump t ^ 2) t := fun t _ ↦ by
    refine (((hasDerivAt_id t).const_mul (-17 / 288)).add
      ((hasDerivAt_sin_div3 4 t).const_mul (9 / 32))).sub
      ((hasDerivAt_sin_div3 8 t).const_mul (91 / 768)) |>.congr_deriv ?_
    have hc4 : Real.cos (4 * t / 3) = 1 - 2 * Real.sin (2 * t / 3) ^ 2 := by
      rw [show 4 * t / 3 = 2 * (2 * t / 3) by ring, Real.cos_two_mul,
        Real.cos_sq' (2 * t / 3)]
      ring
    have hc8 : Real.cos (8 * t / 3) = 2 * Real.cos (4 * t / 3) ^ 2 - 1 := by
      rw [show 8 * t / 3 = 2 * (4 * t / 3) by ring, Real.cos_two_mul]
    dsimp only [sphereBumpDeriv, sphereBump]; rw [hc8, hc4, mul_pow, Real.cos_sq' (2 * t / 3)]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH
    (Continuous.intervalIntegrable (by unfold sphereBumpDeriv sphereBump; fun_prop) _ _)]
  dsimp only [H]
  have hsin4 : Real.sin (4 * (3 * Real.pi / 2) / 3) = 0 := by
    rw [show 4 * (3 * Real.pi / 2) / 3 = 2 * Real.pi by ring, Real.sin_two_pi]
  have hsin8 : Real.sin (8 * (3 * Real.pi / 2) / 3) = 0 := by
    rw [show 8 * (3 * Real.pi / 2) / 3 = 2 * (2 * Real.pi) by ring,
      Real.sin_two_mul, Real.sin_two_pi, mul_zero, zero_mul]
  rw [hsin4, hsin8]; simp only [mul_zero, zero_div, Real.sin_zero, add_zero, sub_zero]; ring

private def sphereBasisVec (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1
private lemma inner_sphereBasisVec (i j : Fin 3) :
    inner ℝ (sphereBasisVec i) (sphereBasisVec j) = if i = j then 1 else 0 := by
  simp [sphereBasisVec, EuclideanSpace.inner_single_left]
private lemma norm_sphereBasisVec (i : Fin 3) : ‖sphereBasisVec i‖ = 1 := by simp [sphereBasisVec]

private def spherePerturbVec (s t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Real.cos t • sphereBasisVec 0 + Real.sin t • sphereBasisVec 1 +
    (s * sphereBump t) • sphereBasisVec 2

private lemma norm_sq_comb_sphereBasisVec (c₀ c₁ c₂ : ℝ) :
    ‖c₀ • sphereBasisVec 0 + c₁ • sphereBasisVec 1 + c₂ • sphereBasisVec 2‖ ^ 2 =
      c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_sphereBasisVec, RCLike.conj_to_real]; norm_num; ring

private lemma norm_comb_sphereBasisVec_le (c₀ c₁ c₂ : ℝ) :
    ‖c₀ • sphereBasisVec 0 + c₁ • sphereBasisVec 1 + c₂ • sphereBasisVec 2‖ ≤
      |c₀| + |c₁| + |c₂| := by
  have h1 := norm_add_le (c₀ • sphereBasisVec 0 + c₁ • sphereBasisVec 1) (c₂ • sphereBasisVec 2)
  have h2 := norm_add_le (c₀ • sphereBasisVec 0) (c₁ • sphereBasisVec 1)
  simp only [norm_smul, norm_sphereBasisVec, Real.norm_eq_abs, mul_one] at h1 h2; linarith

private lemma spherePerturbRadius_pos (s t : ℝ) : 0 < Real.sqrt (1 + s ^ 2 * sphereBump t ^ 2) :=
  Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (s * sphereBump t)])

private def spherePerturb (s t : ℝ) : S2 :=
  ⟨(Real.sqrt (1 + s ^ 2 * sphereBump t ^ 2))⁻¹ • spherePerturbVec s t, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (spherePerturbRadius_pos s t)), inv_mul_eq_div]
    have hvec : ‖spherePerturbVec s t‖ ^ 2 = 1 + s ^ 2 * sphereBump t ^ 2 := by
      rw [spherePerturbVec, norm_sq_comb_sphereBasisVec]
      linear_combination Real.sin_sq_add_cos_sq t
    have hsq : (‖spherePerturbVec s t‖ / Real.sqrt (1 + s ^ 2 * sphereBump t ^ 2)) ^ 2 = 1 := by
      rw [div_pow, hvec, Real.sq_sqrt (by nlinarith [sq_nonneg (s * sphereBump t)])]
      exact div_self (by nlinarith [sq_nonneg (s * sphereBump t)])
    nlinarith [div_nonneg (norm_nonneg (spherePerturbVec s t)) (spherePerturbRadius_pos s t).le]⟩

private lemma contMDiff_spherePerturb (s : ℝ) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    ContMDiff 𝓘(ℝ) (𝓡 2) ω (spherePerturb s) := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have hb : ContDiff ℝ ω sphereBump :=
    ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id |>.div_const 3)).pow 2)
  have hu : ContDiff ℝ ω (spherePerturbVec s) :=
    ((Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)).add
      ((contDiff_const.mul hb).smul contDiff_const)
  have hrad : ContDiff ℝ ω (fun t : ℝ ↦ 1 + s ^ 2 * sphereBump t ^ 2) :=
    contDiff_const.add (contDiff_const.mul (hb.pow 2))
  exact ((hrad.sqrt fun t ↦ by nlinarith [sq_nonneg (s * sphereBump t)]).inv
    fun t ↦ (spherePerturbRadius_pos s t).ne').smul hu |>.contMDiff.codRestrict_sphere _

private lemma spherePerturb_zero_eq :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    spherePerturb 0 =
      sphereGreatCircle ⟨sphereBasisVec 0, mem_sphere_zero_iff_norm.mpr (norm_sphereBasisVec 0)⟩
        ⟨sphereBasisVec 1, mem_sphere_zero_iff_norm.mpr (norm_sphereBasisVec 1)⟩
        (by simp [inner_sphereBasisVec]) := by
  ext t i
  simp only [spherePerturb, spherePerturbVec, coe_sphereGreatCircle, sq, zero_mul, add_zero,
    Real.sqrt_one, inv_one, one_smul, zero_smul]

private lemma spherePerturb_deriv_data (s t : ℝ) :
    let g : ℝ → ℝ := fun r ↦ (Real.sqrt (1 + s ^ 2 * sphereBump r ^ 2))⁻¹
    let g1 : ℝ := -s ^ 2 * sphereBump t * sphereBumpDeriv t /
      (Real.sqrt (1 + s ^ 2 * sphereBump t ^ 2)) ^ 3
    let g2 : ℝ := (-s ^ 2 * (sphereBumpDeriv t ^ 2 + sphereBump t * sphereBumpSecondDeriv t) *
        (1 + s ^ 2 * sphereBump t ^ 2) + 3 * s ^ 4 * sphereBump t ^ 2 * sphereBumpDeriv t ^ 2) /
      (Real.sqrt (1 + s ^ 2 * sphereBump t ^ 2)) ^ 5
    let u1 : EuclideanSpace ℝ (Fin 3) := -Real.sin t • sphereBasisVec 0 +
      Real.cos t • sphereBasisVec 1 + (s * sphereBumpDeriv t) • sphereBasisVec 2
    let u2 : EuclideanSpace ℝ (Fin 3) := -Real.cos t • sphereBasisVec 0 +
      (-Real.sin t) • sphereBasisVec 1 + (s * sphereBumpSecondDeriv t) • sphereBasisVec 2
    HasDerivAt (fun r ↦ (spherePerturb s r : EuclideanSpace ℝ (Fin 3)))
      (g1 • spherePerturbVec s t + g t • u1) t ∧
    HasDerivAt (fun r ↦ (-s ^ 2 * sphereBump r * sphereBumpDeriv r /
        (Real.sqrt (1 + s ^ 2 * sphereBump r ^ 2)) ^ 3) • spherePerturbVec s r +
      (Real.sqrt (1 + s ^ 2 * sphereBump r ^ 2))⁻¹ • (-Real.sin r • sphereBasisVec 0 +
        Real.cos r • sphereBasisVec 1 + (s * sphereBumpDeriv r) • sphereBasisVec 2))
      (g2 • spherePerturbVec s t + (2 * g1) • u1 + g t • u2) t := by
  intro g g1 g2 u1 u2
  have hb := hasDerivAt_sphereBump t; have hb1 := hasDerivAt_sphereBumpDeriv t
  have hD : ∀ r : ℝ, 0 < 1 + s ^ 2 * sphereBump r ^ 2 := fun r ↦ by
    nlinarith [sq_nonneg (s * sphereBump r)]
  have hr := (spherePerturbRadius_pos s t).ne'
  have hsq : Real.sqrt (1 + s ^ 2 * sphereBump t ^ 2) ^ 2 = 1 + s ^ 2 * sphereBump t ^ 2 :=
    Real.sq_sqrt (hD t).le
  have hD_der : HasDerivAt (fun r ↦ 1 + s ^ 2 * sphereBump r ^ 2)
      (2 * s ^ 2 * sphereBump t * sphereBumpDeriv t) t := by
    simpa using ((hb.pow 2).const_mul (s ^ 2)).const_add 1 |>.congr_deriv (by ring)
  have hR_der : HasDerivAt (fun r ↦ Real.sqrt (1 + s ^ 2 * sphereBump r ^ 2))
      (s ^ 2 * sphereBump t * sphereBumpDeriv t / Real.sqrt (1 + s ^ 2 * sphereBump t ^ 2)) t := by
    refine (hD_der.sqrt (hD t).ne').congr_deriv ?_; field_simp [hr]
  have hg_der : HasDerivAt g g1 t := by
    refine (hR_der.inv hr).congr_deriv ?_; dsimp only [g1]; field_simp [hr]
  have hu_der : HasDerivAt (spherePerturbVec s) u1 t :=
    (((Real.hasDerivAt_cos t).smul_const (sphereBasisVec 0)).add
      ((Real.hasDerivAt_sin t).smul_const (sphereBasisVec 1))).add
      ((hb.const_mul s).smul_const (sphereBasisVec 2)) |>.congr_deriv (by simp [u1, neg_smul])
  have hu1_der : HasDerivAt (fun r ↦ -Real.sin r • sphereBasisVec 0 +
      Real.cos r • sphereBasisVec 1 + (s * sphereBumpDeriv r) • sphereBasisVec 2) u2 t :=
    ((((Real.hasDerivAt_sin t).neg).smul_const (sphereBasisVec 0)).add
      ((Real.hasDerivAt_cos t).smul_const (sphereBasisVec 1))).add
      ((hb1.const_mul s).smul_const (sphereBasisVec 2)) |>.congr_deriv (by simp [u2, neg_smul])
  have hnum_der : HasDerivAt (fun r ↦ -s ^ 2 * sphereBump r * sphereBumpDeriv r)
      (-s ^ 2 * (sphereBumpDeriv t ^ 2 + sphereBump t * sphereBumpSecondDeriv t)) t :=
    ((hb.const_mul (-s ^ 2)).mul hb1).congr_deriv (by ring)
  have hden_der : HasDerivAt (fun r ↦ (Real.sqrt (1 + s ^ 2 * sphereBump r ^ 2)) ^ 3)
      (3 * s ^ 2 * sphereBump t * sphereBumpDeriv t *
        Real.sqrt (1 + s ^ 2 * sphereBump t ^ 2)) t := by
    refine (hR_der.pow 3).congr_deriv ?_
    set R := Real.sqrt (1 + s ^ 2 * sphereBump t ^ 2); norm_num
    calc 3 * R ^ 2 * (s ^ 2 * sphereBump t * sphereBumpDeriv t / R)
        = 3 * s ^ 2 * sphereBump t * sphereBumpDeriv t * R * (R / R) := by ring
      _ = 3 * s ^ 2 * sphereBump t * sphereBumpDeriv t * R := by rw [div_self hr, mul_one]
  have hg1_der : HasDerivAt (fun r ↦ -s ^ 2 * sphereBump r * sphereBumpDeriv r /
      (Real.sqrt (1 + s ^ 2 * sphereBump r ^ 2)) ^ 3) g2 t := by
    refine (hnum_der.div hden_der (pow_ne_zero 3 hr)).congr_deriv ?_; dsimp only [g2]
    rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 3 hr)) (pow_ne_zero 5 hr)]
    set R := Real.sqrt (1 + s ^ 2 * sphereBump t ^ 2)
    calc (-s ^ 2 * (sphereBumpDeriv t ^ 2 + sphereBump t * sphereBumpSecondDeriv t) * R ^ 3 -
          -s ^ 2 * sphereBump t * sphereBumpDeriv t *
            (3 * s ^ 2 * sphereBump t * sphereBumpDeriv t * R)) * R ^ 5
        = (-s ^ 2 * (sphereBumpDeriv t ^ 2 + sphereBump t * sphereBumpSecondDeriv t) * R ^ 2 +
            3 * s ^ 4 * sphereBump t ^ 2 * sphereBumpDeriv t ^ 2) * (R ^ 3) ^ 2 := by ring
      _ = (-s ^ 2 * (sphereBumpDeriv t ^ 2 + sphereBump t * sphereBumpSecondDeriv t) *
            (1 + s ^ 2 * sphereBump t ^ 2) +
          3 * s ^ 4 * sphereBump t ^ 2 * sphereBumpDeriv t ^ 2) * (R ^ 3) ^ 2 := by rw [hsq]
  refine ⟨(hg_der.smul hu_der).congr_deriv (add_comm _ _),
    ((hg1_der.smul hu_der).add (hg_der.smul hu1_der)).congr_deriv ?_⟩
  dsimp only [g, g1]; module

private lemma norm_sq_curveVelocity_spherePerturb (s t : ℝ) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    ‖curveVelocity (𝓡 2) (spherePerturb s) t‖ ^ 2 =
      (1 + s ^ 2 * (sphereBump t ^ 2 + sphereBumpDeriv t ^ 2)) /
        (1 + s ^ 2 * sphereBump t ^ 2) ^ 2 := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  obtain ⟨hv, -⟩ := spherePerturb_deriv_data s t
  have hmv := (hasDerivAt_comp_curve ((contMDiff_coe_sphere (m := 1)).mdifferentiableAt (by simp))
    (hasMFDerivAt_curveVelocity
      ((contMDiff_spherePerturb s).mdifferentiable (by simp) t))).unique hv
  rw [norm_tangentSpace_sphere, hmv]
  set B := sphereBump t; set D := sphereBumpDeriv t
  set r := Real.sqrt (1 + s ^ 2 * B ^ 2); set g1 := -s ^ 2 * B * D / r ^ 3
  have hsplit : g1 • spherePerturbVec s t + r⁻¹ • (-Real.sin t • sphereBasisVec 0 +
      Real.cos t • sphereBasisVec 1 + (s * D) • sphereBasisVec 2) =
      (g1 * Real.cos t - r⁻¹ * Real.sin t) • sphereBasisVec 0 +
      (g1 * Real.sin t + r⁻¹ * Real.cos t) • sphereBasisVec 1 +
      (g1 * (s * B) + r⁻¹ * (s * D)) • sphereBasisVec 2 := by
    dsimp only [spherePerturbVec]; module
  rw [hsplit, norm_sq_comb_sphereBasisVec]
  have hD : 0 < 1 + s ^ 2 * B ^ 2 := by nlinarith [sq_nonneg (s * B)]
  have hr : r ≠ 0 := (spherePerturbRadius_pos s t).ne'
  have hsq : r ^ 2 = 1 + s ^ 2 * B ^ 2 := Real.sq_sqrt hD.le
  have htrig : (g1 * Real.cos t - r⁻¹ * Real.sin t) ^ 2 +
      (g1 * Real.sin t + r⁻¹ * Real.cos t) ^ 2 + (g1 * (s * B) + r⁻¹ * (s * D)) ^ 2 =
      g1 ^ 2 + (r⁻¹) ^ 2 + (g1 * (s * B) + r⁻¹ * (s * D)) ^ 2 := by
    linear_combination (g1 ^ 2 + (r⁻¹) ^ 2) * Real.sin_sq_add_cos_sq t
  rw [htrig]; dsimp only [g1]
  have h2 : (-s ^ 2 * B * D / r ^ 3) * (s * B) + r⁻¹ * (s * D) = s * D / r ^ 3 := by
    refine eq_div_of_mul_eq (pow_ne_zero 3 hr) ?_
    calc ((-s ^ 2 * B * D / r ^ 3) * (s * B) + r⁻¹ * (s * D)) * r ^ 3
        = (-s ^ 2 * B * D / r ^ 3 * r ^ 3) * (s * B) + (r⁻¹ * r) * r ^ 2 * (s * D) := by ring
      _ = -s ^ 2 * B * D * (s * B) + 1 * r ^ 2 * (s * D) := by
          rw [div_mul_cancel₀ _ (pow_ne_zero 3 hr), inv_mul_cancel₀ hr]
      _ = s * D := by linear_combination (s * D) * hsq
  have hr2 : (r⁻¹) ^ 2 = r ^ 4 / r ^ 6 := by
    refine eq_div_of_mul_eq (pow_ne_zero 6 hr) ?_
    calc (r⁻¹) ^ 2 * r ^ 6 = (r⁻¹ * r) ^ 2 * r ^ 4 := by ring
      _ = r ^ 4 := by rw [inv_mul_cancel₀ hr]; ring
  rw [h2, hr2]
  calc (-s ^ 2 * B * D / r ^ 3) ^ 2 + r ^ 4 / r ^ 6 + (s * D / r ^ 3) ^ 2
      = (s ^ 4 * B ^ 2 * D ^ 2 + r ^ 4 + s ^ 2 * D ^ 2) / r ^ 6 := by ring
    _ = (r ^ 2 * (1 + s ^ 2 * (B ^ 2 + D ^ 2))) / (r ^ 2) ^ 3 := by
        congr 1
        · linear_combination (r ^ 2 - s ^ 2 * D ^ 2) * hsq
        · ring
    _ = ((1 + s ^ 2 * B ^ 2) * (1 + s ^ 2 * (B ^ 2 + D ^ 2))) /
          ((1 + s ^ 2 * B ^ 2) * (1 + s ^ 2 * B ^ 2) ^ 2) := by rw [hsq]; ring
    _ = (1 + s ^ 2 * (B ^ 2 + D ^ 2)) / (1 + s ^ 2 * B ^ 2) ^ 2 := mul_div_mul_left _ _ hD.ne'

private lemma spherePerturb_g1_g2_abs {s : ℝ} (hs : |s| ≤ 1) (t : ℝ) :
    let r := Real.sqrt (1 + s ^ 2 * sphereBump t ^ 2)
    |-s ^ 2 * sphereBump t * sphereBumpDeriv t / r ^ 3| ≤ 2 * |s| ∧
    |(-s ^ 2 * (sphereBumpDeriv t ^ 2 + sphereBump t * sphereBumpSecondDeriv t) *
        (1 + s ^ 2 * sphereBump t ^ 2) + 3 * s ^ 4 * sphereBump t ^ 2 * sphereBumpDeriv t ^ 2) /
      r ^ 5| ≤ 14 * |s| := by
  intro r; obtain ⟨hb0, hb1, hbd, hbdd⟩ := sphereBump_bounds t
  have hr_ge : 1 ≤ r := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (s * sphereBump t)])
  have hr_pos : 0 < r := spherePerturbRadius_pos s t
  have hs2 : |s| ^ 2 ≤ 1 := by nlinarith [abs_nonneg s, hs]
  have h2_le : s ^ 2 ≤ |s| := by rw [← sq_abs]; nlinarith [abs_nonneg s, hs]
  have hs4_abs : |s| ^ 4 ≤ |s| := by
    have h4 : |s| ^ 4 ≤ |s| ^ 2 := by nlinarith [sq_nonneg (|s| ^ 2), sq_nonneg |s|, hs2]
    linarith [sq_abs s]
  refine ⟨?_, ?_⟩
  · rw [abs_div, abs_pow, abs_of_pos hr_pos]
    refine (div_le_self (abs_nonneg _) (one_le_pow₀ hr_ge)).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_pow, sq_abs, abs_of_nonneg hb0]
    have hprod : sphereBump t * |sphereBumpDeriv t| ≤ 2 := by
      nlinarith [hb0, hb1, abs_nonneg (sphereBumpDeriv t), hbd]
    nlinarith [abs_nonneg s, h2_le, hprod]
  · rw [abs_div, abs_pow, abs_of_pos hr_pos]
    refine (div_le_self (abs_nonneg _) (one_le_pow₀ hr_ge)).trans ?_
    have htri := abs_add_le (-s ^ 2 * (sphereBumpDeriv t ^ 2 +
        sphereBump t * sphereBumpSecondDeriv t) * (1 + s ^ 2 * sphereBump t ^ 2))
      (3 * s ^ 4 * sphereBump t ^ 2 * sphereBumpDeriv t ^ 2)
    have hmid : |sphereBumpDeriv t ^ 2 + sphereBump t * sphereBumpSecondDeriv t| ≤ 4 := by
      have h := abs_add_le (sphereBumpDeriv t ^ 2) (sphereBump t * sphereBumpSecondDeriv t)
      rw [abs_mul, abs_of_nonneg hb0, abs_pow] at h
      nlinarith [abs_nonneg (sphereBumpDeriv t), hbd, hb0, hb1,
        abs_nonneg (sphereBumpSecondDeriv t), hbdd]
    have h1D : 1 + s ^ 2 * sphereBump t ^ 2 ≤ 2 := by nlinarith [sq_nonneg s, hb0, hb1]
    have h1D_pos : 0 < 1 + s ^ 2 * sphereBump t ^ 2 := by nlinarith [sq_nonneg (s * sphereBump t)]
    have ht1 : |-s ^ 2 * (sphereBumpDeriv t ^ 2 + sphereBump t * sphereBumpSecondDeriv t) *
        (1 + s ^ 2 * sphereBump t ^ 2)| ≤ 8 * |s| := by
      rw [abs_mul, abs_mul, abs_neg, abs_pow, sq_abs, abs_of_pos h1D_pos]
      have hmid_prod : |sphereBumpDeriv t ^ 2 + sphereBump t * sphereBumpSecondDeriv t| *
          (1 + s ^ 2 * sphereBump t ^ 2) ≤ 8 := by
        nlinarith [abs_nonneg (sphereBumpDeriv t ^ 2 + sphereBump t * sphereBumpSecondDeriv t),
          hmid, h1D]
      nlinarith [abs_nonneg s, h2_le, hmid_prod]
    have ht2 : |3 * s ^ 4 * sphereBump t ^ 2 * sphereBumpDeriv t ^ 2| ≤ 6 * |s| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_pow, abs_pow, abs_pow, abs_of_nonneg hb0]
      have hbd2 : |sphereBumpDeriv t| ^ 2 ≤ 2 := by nlinarith [abs_nonneg (sphereBumpDeriv t), hbd]
      have hb2bd2 : sphereBump t ^ 2 * |sphereBumpDeriv t| ^ 2 ≤ 2 := by
        nlinarith [hb0, hb1, sq_nonneg (sphereBump t), sq_nonneg (|sphereBumpDeriv t|), hbd2]
      have := mul_le_mul (by linarith : 3 * |s| ^ 4 ≤ 3 * |s|) hb2bd2
        (by positivity) (by positivity)
      linarith
    linarith

private lemma norm_sq_acceleration_spherePerturb_le {s : ℝ} (hs : |s| ≤ 1) (t : ℝ) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    ‖acceleration (leviCivitaConnection (𝓡 2) S2) (spherePerturb s) t‖ ^ 2 ≤ 4900 * s ^ 2 := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  set γ := spherePerturb s; set cov := leviCivitaConnection (𝓡 2) S2
  obtain ⟨-, ha⟩ := spherePerturb_deriv_data s t
  have hγ_c2 : ContMDiff 𝓘(ℝ) (𝓡 2) 2 γ := (contMDiff_spherePerturb s).of_le (by simp)
  have hlift : ContMDiff 𝓘(ℝ) (𝓡 2).tangent 1
      (fun r ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (γ r) (curveVelocity (𝓡 2) γ r)) := by
    have hl := hγ_c2.contMDiffOn.contMDiffOn_curveVelocityLiftWithin (m := 1) (by norm_num)
      uniqueMDiffOn_univ
    rw [contMDiffOn_univ, curveVelocityLiftWithin_univ] at hl
    exact hl.congr fun r ↦ (curveVelocityLift_apply _ _).symm
  have hcoord := differentiableAt_sectionCoord γ (curveVelocity (𝓡 2) γ)
    (hlift.mdifferentiableAt (by simp) (x := t))
    (FiberBundle.mem_baseSet_trivializationAt _ _ (γ t))
  have hvel_eq : (fun r ↦ mvfderiv (𝓡 2) ((↑) : S2 → EuclideanSpace ℝ (Fin 3)) (γ r)
      (curveVelocity (𝓡 2) γ r)) =
      fun r ↦ (-s ^ 2 * sphereBump r * sphereBumpDeriv r /
        (Real.sqrt (1 + s ^ 2 * sphereBump r ^ 2)) ^ 3) • spherePerturbVec s r +
      (Real.sqrt (1 + s ^ 2 * sphereBump r ^ 2))⁻¹ • (-Real.sin r • sphereBasisVec 0 +
        Real.cos r • sphereBasisVec 1 + (s * sphereBumpDeriv r) • sphereBasisVec 2) :=
    funext fun r ↦ ((hasDerivAt_comp_curve ((contMDiff_coe_sphere (m := 1)).mdifferentiableAt
      (by simp)) (hasMFDerivAt_curveVelocity ((contMDiff_spherePerturb s).mdifferentiable
      (by simp) r)))).unique (spherePerturb_deriv_data s r).1
  rw [← hvel_eq] at ha
  set r := Real.sqrt (1 + s ^ 2 * sphereBump t ^ 2)
  set g1 := -s ^ 2 * sphereBump t * sphereBumpDeriv t / r ^ 3
  set g2 := (-s ^ 2 * (sphereBumpDeriv t ^ 2 + sphereBump t * sphereBumpSecondDeriv t) *
      (1 + s ^ 2 * sphereBump t ^ 2) + 3 * s ^ 4 * sphereBump t ^ 2 * sphereBumpDeriv t ^ 2) / r ^ 5
  set u1 := -Real.sin t • sphereBasisVec 0 + Real.cos t • sphereBasisVec 1 +
    (s * sphereBumpDeriv t) • sphereBasisVec 2
  set a := g2 • spherePerturbVec s t + (2 * g1) • u1 + r⁻¹ • (-Real.cos t • sphereBasisVec 0 +
    (-Real.sin t) • sphereBasisVec 1 + (s * sphereBumpSecondDeriv t) • sphereBasisVec 2)
  set w := acceleration cov γ t
  have hgauss : inner ℝ w w = inner ℝ (a + (γ t : EuclideanSpace ℝ (Fin 3)))
      (mvfderiv (𝓡 2) ((↑) : S2 → EuclideanSpace ℝ (Fin 3)) (γ t) w) := by
    have hg1 := (isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 2)).inner_alongCurve_eq_inner
      contMDiff_coe_sphere.contMDiffAt inner_tangentSpace_sphere
      (hγ_c2.mdifferentiableAt (by simp)) hcoord ha w
    rw [← acceleration_def] at hg1
    refine hg1.trans ?_
    rw [inner_add_left a (γ t : EuclideanSpace ℝ (Fin 3)),
      inner_coe_mvfderiv_subtypeVal_sphere, add_zero]
  obtain ⟨hb0, _, hbd, hbdd⟩ := sphereBump_bounds t
  obtain ⟨hg1_abs, hg2_abs⟩ := spherePerturb_g1_g2_abs hs t
  have hr_ge : 1 ≤ r := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (s * sphereBump t)])
  have hr_pos : 0 < r := spherePerturbRadius_pos s t
  have ha_plus : a + (γ t : EuclideanSpace ℝ (Fin 3)) = g2 • spherePerturbVec s t + (2 * g1) • u1 +
      (s * r⁻¹ * (sphereBump t + sphereBumpSecondDeriv t)) • sphereBasisVec 2 := by
    dsimp only [a, u1, γ, spherePerturb, spherePerturbVec, g1, g2, r]; module
  have hu0_norm : ‖spherePerturbVec s t‖ ≤ 3 :=
    (norm_comb_sphereBasisVec_le _ _ _).trans (by
      rw [abs_mul, abs_of_nonneg hb0]
      nlinarith [Real.abs_cos_le_one t, Real.abs_sin_le_one t, abs_le.mp hs])
  have hu1_norm : ‖u1‖ ≤ 4 :=
    (norm_comb_sphereBasisVec_le _ _ _).trans (by
      rw [abs_neg, abs_mul]
      nlinarith [Real.abs_cos_le_one t, Real.abs_sin_le_one t, hs, hbd,
        abs_nonneg s, abs_nonneg (sphereBumpDeriv t)])
  have haplus_norm : ‖a + (γ t : EuclideanSpace ℝ (Fin 3))‖ ≤ 70 * |s| := by
    have hg2u0 : |g2| * ‖spherePerturbVec s t‖ ≤ 14 * |s| * 3 :=
      mul_le_mul hg2_abs hu0_norm (norm_nonneg _) (by positivity)
    have hg1u1 : (2 * |g1|) * ‖u1‖ ≤ (2 * (2 * |s|)) * 4 :=
      mul_le_mul (by linarith) hu1_norm (norm_nonneg _) (by positivity)
    have hsum_b : |sphereBump t + sphereBumpSecondDeriv t| ≤ 3 :=
      (abs_add_le (sphereBump t) (sphereBumpSecondDeriv t)).trans
        (by rw [abs_of_nonneg hb0]; linarith)
    have h3 : |s| * r⁻¹ * |sphereBump t + sphereBumpSecondDeriv t| ≤ |s| * 1 * 3 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hr_ge) (abs_nonneg _))
        hsum_b (abs_nonneg _) (by positivity)
    calc ‖a + (γ t : EuclideanSpace ℝ (Fin 3))‖
        = ‖g2 • spherePerturbVec s t + (2 * g1) • u1 +
            (s * r⁻¹ * (sphereBump t + sphereBumpSecondDeriv t)) • sphereBasisVec 2‖ := by
          rw [ha_plus]
      _ ≤ ‖g2 • spherePerturbVec s t‖ + ‖(2 * g1) • u1‖ +
            ‖(s * r⁻¹ * (sphereBump t + sphereBumpSecondDeriv t)) • sphereBasisVec 2‖ := by
          linarith [norm_add_le (g2 • spherePerturbVec s t + (2 * g1) • u1)
            ((s * r⁻¹ * (sphereBump t + sphereBumpSecondDeriv t)) • sphereBasisVec 2),
            norm_add_le (g2 • spherePerturbVec s t) ((2 * g1) • u1)]
      _ = |g2| * ‖spherePerturbVec s t‖ + (2 * |g1|) * ‖u1‖ +
            |s| * r⁻¹ * |sphereBump t + sphereBumpSecondDeriv t| := by
          simp only [norm_smul, norm_sphereBasisVec, Real.norm_eq_abs, mul_one, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (inv_pos.mpr hr_pos)]
      _ ≤ 70 * |s| := by linarith [abs_nonneg s]
  have hw_le : ‖w‖ ≤ ‖a + (γ t : EuclideanSpace ℝ (Fin 3))‖ := by
    have hsq_le : ‖w‖ * ‖w‖ ≤ ‖a + (γ t : EuclideanSpace ℝ (Fin 3))‖ * ‖w‖ := by
      calc ‖w‖ * ‖w‖ = inner ℝ w w := (real_inner_self_eq_norm_mul_norm w).symm
        _ = inner ℝ (a + (γ t : EuclideanSpace ℝ (Fin 3)))
              (mvfderiv (𝓡 2) ((↑) : S2 → EuclideanSpace ℝ (Fin 3)) (γ t) w) := hgauss
        _ ≤ ‖a + (γ t : EuclideanSpace ℝ (Fin 3))‖ *
              ‖mvfderiv (𝓡 2) ((↑) : S2 → EuclideanSpace ℝ (Fin 3)) (γ t) w‖ :=
            real_inner_le_norm _ _
        _ = ‖a + (γ t : EuclideanSpace ℝ (Fin 3))‖ * ‖w‖ := by rw [norm_tangentSpace_sphere]
    rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hwpos
    · rw [← hw0]; exact norm_nonneg _
    · exact le_of_mul_le_mul_right hsq_le hwpos
  have hsq_bound : ‖w‖ ^ 2 ≤ (70 * |s|) ^ 2 := by nlinarith [norm_nonneg w, hw_le.trans haplus_norm]
  calc ‖w‖ ^ 2 ≤ (70 * |s|) ^ 2 := hsq_bound
    _ = 4900 * s ^ 2 := by rw [mul_pow, sq_abs]; norm_num

private lemma spherePerturb_mem_clampedCurveSet (s : ℝ) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    spherePerturb s ∈ clampedCurveSet (𝓡 2) (spherePerturb 0 0)
      (spherePerturb 0 (3 * Real.pi / 2)) (curveVelocity (𝓡 2) (spherePerturb 0) 0)
      (curveVelocity (𝓡 2) (spherePerturb 0) (3 * Real.pi / 2)) 0 (3 * Real.pi / 2) := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have hpt : ∀ r : ℝ, sphereBump r = 0 → sphereBumpDeriv r = 0 →
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (spherePerturb s r)
        (curveVelocity (𝓡 2) (spherePerturb s) r) =
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (spherePerturb 0 r)
        (curveVelocity (𝓡 2) (spherePerturb 0) r) := fun r hb0 hbd0 ↦ by
    have hp_eq : spherePerturb s r = spherePerturb 0 r := by
      ext i; simp [spherePerturb, spherePerturbVec, hb0]
    have hv1 := ((hasDerivAt_comp_curve ((contMDiff_coe_sphere (m := 1)).mdifferentiableAt
      (by simp)) (hasMFDerivAt_curveVelocity ((contMDiff_spherePerturb s).mdifferentiable
      (by simp) r)))).unique (spherePerturb_deriv_data s r).1
    have hv0 := ((hasDerivAt_comp_curve ((contMDiff_coe_sphere (m := 1)).mdifferentiableAt
      (by simp)) (hasMFDerivAt_curveVelocity ((contMDiff_spherePerturb 0).mdifferentiable
      (by simp) r)))).unique (spherePerturb_deriv_data 0 r).1
    have hv_eq : mvfderiv (𝓡 2) ((↑) : S2 → EuclideanSpace ℝ (Fin 3)) (spherePerturb s r)
        (curveVelocity (𝓡 2) (spherePerturb s) r) = mvfderiv (𝓡 2)
        ((↑) : S2 → EuclideanSpace ℝ (Fin 3)) (spherePerturb 0 r)
        (curveVelocity (𝓡 2) (spherePerturb 0) r) := by rw [hv1, hv0]; simp [hb0, hbd0]
    have hcast : ∀ {p q : S2} (hpq : p = q) (u : TangentSpace (𝓡 2) p) (v : TangentSpace (𝓡 2) q),
        mvfderiv (𝓡 2) ((↑) : S2 → EuclideanSpace ℝ (Fin 3)) p u =
          mvfderiv (𝓡 2) ((↑) : S2 → EuclideanSpace ℝ (Fin 3)) q v →
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) p u =
          TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) q v := by
      intro p q hpq u v huv; subst hpq
      exact congrArg (TotalSpace.mk' _ p) (injective_mvfderiv_subtypeVal_sphere p huv)
    exact hcast hp_eq _ _ hv_eq
  have h23 : 2 * (3 * Real.pi / 2) / 3 = Real.pi := by ring
  exact ⟨fun t _ ↦ ((contMDiff_spherePerturb s).of_le le_top).contMDiffAt,
    hpt 0 (by simp [sphereBump]) (by simp [sphereBumpDeriv]),
    hpt (3 * Real.pi / 2) (by simp [sphereBump, h23, Real.sin_pi])
      (by simp [sphereBumpDeriv, h23, Real.sin_pi])⟩

private lemma velocityEnergyObj_spherePerturb_lt {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 4) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    velocityEnergyObj (𝓡 2) (spherePerturb s) 0 (3 * Real.pi / 2) < 3 * Real.pi / 2 := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have htf : (0 : ℝ) < 3 * Real.pi / 2 := by linarith [Real.pi_pos]
  rw [velocityEnergyObj_eq_integral]
  have hpw : ∀ t : ℝ, ‖curveVelocity (𝓡 2) (spherePerturb s) t‖ ^ 2 ≤
      1 + s ^ 2 * (sphereBumpDeriv t ^ 2 - (3 / 4) * sphereBump t ^ 2) := fun t ↦ by
    rw [norm_sq_curveVelocity_spherePerturb]
    obtain ⟨hb0, hb1, _, _⟩ := sphereBump_bounds t
    set B := sphereBump t; set D := sphereBumpDeriv t
    have hden1 : 1 ≤ (1 + s ^ 2 * B ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (s * B), sq_nonneg (1 + s ^ 2 * B ^ 2)]
    have hden2 : (1 + s ^ 2 * B ^ 2) ^ 2 ≤ 4 / 3 := by
      have hB2 : B ^ 2 ≤ 1 := by nlinarith
      have hs2 : s ^ 2 ≤ 1 / 16 := by nlinarith
      have hSB_nn : 0 ≤ s ^ 2 * B ^ 2 := by positivity
      have hSB : s ^ 2 * B ^ 2 ≤ 1 / 16 := by nlinarith [sq_nonneg s, sq_nonneg B]
      nlinarith [sq_nonneg (s ^ 2 * B ^ 2)]
    have htermD : s ^ 2 * D ^ 2 / (1 + s ^ 2 * B ^ 2) ^ 2 ≤ s ^ 2 * D ^ 2 :=
      div_le_self (by positivity) hden1
    have htermB : (3 / 4) * (s ^ 2 * B ^ 2) ≤ s ^ 2 * B ^ 2 / (1 + s ^ 2 * B ^ 2) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (s * B)]
    have hsplit : (1 + s ^ 2 * (B ^ 2 + D ^ 2)) / (1 + s ^ 2 * B ^ 2) ^ 2 =
        1 + s ^ 2 * D ^ 2 / (1 + s ^ 2 * B ^ 2) ^ 2 -
          s ^ 2 * B ^ 2 / (1 + s ^ 2 * B ^ 2) ^ 2 -
          s ^ 4 * B ^ 4 / (1 + s ^ 2 * B ^ 2) ^ 2 := by
      have hne : (1 + s ^ 2 * B ^ 2) ^ 2 ≠ 0 := by positivity
      field_simp [hne]; ring
    have h4nn : 0 ≤ s ^ 4 * B ^ 4 / (1 + s ^ 2 * B ^ 2) ^ 2 := by positivity
    linarith
  have hint_l : IntervalIntegrable
      (fun t ↦ ‖curveVelocity (𝓡 2) (spherePerturb s) t‖ ^ 2) volume 0 (3 * Real.pi / 2) := by
    rw [show (fun t ↦ ‖curveVelocity (𝓡 2) (spherePerturb s) t‖ ^ 2) = fun t ↦
        (1 + s ^ 2 * (sphereBump t ^ 2 + sphereBumpDeriv t ^ 2)) /
          (1 + s ^ 2 * sphereBump t ^ 2) ^ 2 from funext (norm_sq_curveVelocity_spherePerturb s)]
    unfold sphereBump sphereBumpDeriv
    exact Continuous.intervalIntegrable
      (by fun_prop (disch := intro t; nlinarith [sq_nonneg (s * Real.sin (2 * t / 3) ^ 2)])) _ _
  have hint_diff : IntervalIntegrable
      (fun t ↦ sphereBumpDeriv t ^ 2 - (3 / 4) * sphereBump t ^ 2) volume 0 (3 * Real.pi / 2) :=
    Continuous.intervalIntegrable (by unfold sphereBumpDeriv sphereBump; fun_prop) _ _
  have hint_le := intervalIntegral.integral_mono_on htf.le hint_l
    ((intervalIntegrable_const (μ := volume)).add (hint_diff.const_mul (s ^ 2))) fun t _ ↦ hpw t
  rw [intervalIntegral.integral_add (intervalIntegrable_const (μ := volume))
    (hint_diff.const_mul (s ^ 2)), intervalIntegral.integral_const, smul_eq_mul, mul_one,
    sub_zero, intervalIntegral.integral_const_mul,
    integral_sphereBumpDeriv_sq_sub_three_quarters_sq] at hint_le
  nlinarith [sq_pos_of_pos hs0, Real.pi_pos]

private lemma accelerationEnergyObj_spherePerturb_le {s : ℝ} (hs : |s| ≤ 1) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    accelerationEnergyObj (𝓡 2) (spherePerturb s) 0 (3 * Real.pi / 2) ≤
      (7350 * Real.pi) * s ^ 2 := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have htf : (0 : ℝ) < 3 * Real.pi / 2 := by linarith [Real.pi_pos]
  rw [accelerationEnergyObj_eq_integral]
  have hγ_c3 : ContMDiff 𝓘(ℝ) (𝓡 2) 3 (spherePerturb s) :=
    (contMDiff_spherePerturb s).of_le (by simp)
  have hvel : ContMDiff 𝓘(ℝ) (𝓡 2).tangent 2
      (fun r ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (spherePerturb s r)
        (curveVelocity (𝓡 2) (spherePerturb s) r)) := by
    have hl := hγ_c3.contMDiffOn.contMDiffOn_curveVelocityLiftWithin (m := 2) (by norm_num)
      uniqueMDiffOn_univ
    rw [contMDiffOn_univ, curveVelocityLiftWithin_univ] at hl
    exact hl.congr fun r ↦ (curveVelocityLift_apply _ _).symm
  let _ : IsManifold (𝓡 2) ((1 : ℕ∞) + 1) S2 := IsManifold.of_le (n := ω) (by simp)
  let _ : IsManifold (𝓡 2) ((1 : ℕ∞) + 1 + 1) S2 := IsManifold.of_le (n := ω) (by simp)
  let _ : ContMDiffVectorBundle ((1 : ℕ∞) + 1) (EuclideanSpace ℝ (Fin 2))
      (TangentSpace (𝓡 2) : S2 → Type _) (𝓡 2) := TangentBundle.contMDiffVectorBundle
  have hc := CovariantDerivative.contMDiffOn_alongCurveWithin (n := 1)
    (leviCivitaConnection (𝓡 2) S2) (spherePerturb s) (curveVelocity (𝓡 2) (spherePerturb s))
    (fun p ↦ contMDiffCovariantDerivativeOn_leviCivitaConnection (m := ∞) (k := ∞)
      (trivializationAt _ (TangentSpace (𝓡 2)) p).open_baseSet (by simp) (by simp))
    uniqueDiffOn_univ hvel.contMDiffOn
  rw [contMDiffOn_univ] at hc
  have hacc := hc.congr fun r ↦ congrArg (TotalSpace.mk' _ (spherePerturb s r))
    ((acceleration_def _ _ r).trans (alongCurveWithin_univ _ _ _ r).symm)
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓡 2) (n := ω) (F := EuclideanSpace ℝ (Fin 2)) (V := fun p : S2 ↦ TangentSpace (𝓡 2) p)
  have hcont : Continuous (fun t ↦ ‖acceleration
      (leviCivitaConnection (𝓡 2) S2) (spherePerturb s) t‖ ^ 2) :=
    ((TauCeti.continuous_norm_bundle (EuclideanSpace ℝ (Fin 2))
      (fun p : S2 ↦ TangentSpace (𝓡 2) p)).comp hacc.continuous).pow 2
  have hle := intervalIntegral.integral_mono_on htf.le (hcont.intervalIntegrable _ _)
    (intervalIntegrable_const (μ := volume)) fun t _ ↦ norm_sq_acceleration_spherePerturb_le hs t
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle; linarith

/-- **Counterexample to unshifted Chebyshev necessity (Theorem 1, `\label{scalar_theorem}`)**:
on the round unit sphere $S^2$ over $[0, 3\pi/2]$, the great-circle geodesic $x^*$ from $e_0$ to
$-e_1$ has $F_2(x^*) = 0 \le F_2(x)$ and is therefore weakly Pareto efficient on $\mathcal{X}$,
yet for every $w \in (0, 1)$, perturbing toward the pole yields $x_s \in \mathcal{X}$ with
$\max\{w F_1(x_s), (1 - w) F_2(x_s)\} < \max\{w F_1(x^*), (1 - w) F_2(x^*)\}$. -/
theorem exists_weaklyEfficient_not_isMinOn_chebyshevCurveObj_sphere :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    ∃ (x₀ x₁ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (v₀ : TangentSpace (𝓡 2) x₀) (v₁ : TangentSpace (𝓡 2) x₁)
      (t₀ tf : ℝ) (xStar : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      t₀ < tf ∧
      IsWeaklyEfficient (clampedCurveSet (𝓡 2) x₀ x₁ v₀ v₁ t₀ tf)
        (biobjectiveCurveMap (𝓡 2) t₀ tf) xStar ∧
      ∀ w : ℝ, 0 < w → w < 1 →
        ¬ IsMinOn (fun x ↦ chebyshevCurveObj (𝓡 2) w x t₀ tf)
          (clampedCurveSet (𝓡 2) x₀ x₁ v₀ v₁ t₀ tf) xStar := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let e₀ : S2 := ⟨sphereBasisVec 0, mem_sphere_zero_iff_norm.mpr (norm_sphereBasisVec 0)⟩
  let e₁ : S2 := ⟨sphereBasisVec 1, mem_sphere_zero_iff_norm.mpr (norm_sphereBasisVec 1)⟩
  have he₀₁ : inner ℝ (e₀ : EuclideanSpace ℝ (Fin 3)) (e₁ : EuclideanSpace ℝ (Fin 3)) = 0 := by
    simp [e₀, e₁, inner_sphereBasisVec]
  let xStar := sphereGreatCircle e₀ e₁ he₀₁
  let tf : ℝ := 3 * Real.pi / 2
  have htf : (0 : ℝ) < tf := by dsimp only [tf]; linarith [Real.pi_pos]
  have hxStar_eq : xStar = spherePerturb 0 := by
    dsimp only [xStar, e₀, e₁]; exact spherePerturb_zero_eq.symm
  have hF2_star : accelerationEnergyObj (𝓡 2) xStar 0 tf = 0 := by
    refine accelerationEnergyObj_eq_zero_of_isGeodesicCurveOn (𝓡 2) ?_
    rw [uIoo_of_lt htf]
    exact (isGeodesicCurveOn_univ.mpr (isGeodesicCurve_sphereGreatCircle e₀ e₁ he₀₁)).mono
      (uniqueDiffOn_Ioo 0 tf) (subset_univ _)
  refine ⟨xStar 0, xStar tf, curveVelocity (𝓡 2) xStar 0, curveVelocity (𝓡 2) xStar tf,
    0, tf, xStar, htf, ?_, ?_⟩
  · refine isWeaklyEfficient_iff.mpr
      ⟨⟨fun t _ ↦ ((contMDiff_sphereGreatCircle e₀ e₁ he₀₁).of_le le_top).contMDiffAt, rfl, rfl⟩,
        fun x _ hdom ↦ ?_⟩
    have hF2_lt : accelerationEnergyObj (𝓡 2) x 0 tf < 0 := by simpa [hF2_star] using hdom 1
    linarith [accelerationEnergyObj_nonneg (𝓡 2) x htf.le]
  · intro w hw0 hw1 hmin
    have hF1_star : velocityEnergyObj (𝓡 2) xStar 0 tf = tf := by
      rw [velocityEnergyObj_eq_integral]
      have hcongr : (∫ t in (0 : ℝ)..tf, ‖curveVelocity (𝓡 2) xStar t‖ ^ 2) =
          ∫ _ in (0 : ℝ)..tf, (1 : ℝ) := intervalIntegral.integral_congr fun t _ ↦ by
        dsimp only [xStar]; rw [norm_curveVelocity_sphereGreatCircle]; norm_num
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    have hcheb_star : chebyshevCurveObj (𝓡 2) w xStar 0 tf = w * tf := by
      rw [chebyshevCurveObj_def, hF1_star, hF2_star, mul_zero]
      exact max_eq_left (mul_nonneg hw0.le htf.le)
    let C : ℝ := 7350 * Real.pi
    have hC : 0 < C := by dsimp only [C]; linarith [Real.pi_pos]
    let s : ℝ := min (1 / 4) (Real.sqrt (w * tf / (2 * (1 - w) * C + 1)))
    have hs_pos : 0 < s := lt_min (by norm_num)
      (Real.sqrt_pos.mpr (div_pos (mul_pos hw0 htf) (by nlinarith [sub_pos.mpr hw1])))
    have hs_le_quarter : s ≤ 1 / 4 := min_le_left _ _
    have hs_abs : |s| ≤ 1 := by rw [abs_of_pos hs_pos]; linarith
    have hs_sq_lt : s ^ 2 * ((1 - w) * C) < w * tf := by
      have hs2 : s ^ 2 ≤ w * tf / (2 * (1 - w) * C + 1) := by
        calc s ^ 2 ≤ (Real.sqrt (w * tf / (2 * (1 - w) * C + 1))) ^ 2 :=
              sq_le_sq.mpr (by rw [abs_of_pos hs_pos,
                abs_of_nonneg (Real.sqrt_nonneg _)]; exact min_le_right _ _)
          _ = w * tf / (2 * (1 - w) * C + 1) :=
              Real.sq_sqrt (div_nonneg (mul_nonneg hw0.le htf.le) (by nlinarith [sub_pos.mpr hw1]))
      have hden : 0 < 2 * (1 - w) * C + 1 := by nlinarith [sub_pos.mpr hw1]
      have hmul := mul_le_mul_of_nonneg_right hs2 (mul_nonneg (sub_pos.mpr hw1).le hC.le)
      have hlt : w * tf / (2 * (1 - w) * C + 1) * ((1 - w) * C) < w * tf := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; nlinarith [mul_pos hw0 htf, sub_pos.mpr hw1]
      linarith
    have hxs_mem : spherePerturb s ∈ clampedCurveSet (𝓡 2) (xStar 0) (xStar tf)
        (curveVelocity (𝓡 2) xStar 0) (curveVelocity (𝓡 2) xStar tf) 0 tf := by
      change spherePerturb s ∈ clampedCurveSet (𝓡 2) (xStar 0) (xStar (3 * Real.pi / 2))
        (curveVelocity (𝓡 2) xStar 0) (curveVelocity (𝓡 2) xStar (3 * Real.pi / 2))
        0 (3 * Real.pi / 2)
      rw [hxStar_eq]; exact spherePerturb_mem_clampedCurveSet s
    have hcheb_lt : chebyshevCurveObj (𝓡 2) w (spherePerturb s) 0 tf <
        chebyshevCurveObj (𝓡 2) w xStar 0 tf := by
      rw [hcheb_star, chebyshevCurveObj_def, max_lt_iff]
      refine ⟨mul_lt_mul_of_pos_left
        (velocityEnergyObj_spherePerturb_lt hs_pos hs_le_quarter) hw0, ?_⟩
      calc (1 - w) * accelerationEnergyObj (𝓡 2) (spherePerturb s) 0 tf ≤
            (1 - w) * (C * s ^ 2) :=
          mul_le_mul_of_nonneg_left (accelerationEnergyObj_spherePerturb_le hs_abs)
            (sub_pos.mpr hw1).le
        _ = s ^ 2 * ((1 - w) * C) := by ring
        _ < w * tf := hs_sq_lt
    exact not_lt_of_ge (hmin hxs_mem) hcheb_lt

/-- **Unconditional non-vacuity witness on $\mathbb{S}^2$**: on the round unit sphere
$\mathbb{S}^2$ over $[0, 3\pi/2]$, with utopian reference point $(\beta_1, \beta_2) = (-1, -1)$
strictly below $(F_1(x), F_2(x))$ for all $x \in \mathcal{X}$, the great-circle geodesic $x^*$
from $e_0$ to $-e_1$ is weakly Pareto efficient and simultaneously solves both the
utopia-shifted Chebyshev problem (`utopiaChebyshevObj`) and the Pascoletti--Serafini problem
(`IsPascolettiSerafiniOptimal`) for a strictly interior weight $w \in (0, 1)$. -/
theorem exists_utopiaChebyshev_and_pascolettiSerafini_witness_sphere :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    ∃ (x₀ x₁ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (v₀ : TangentSpace (𝓡 2) x₀) (v₁ : TangentSpace (𝓡 2) x₁)
      (t₀ tf : ℝ) (xStar : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (β₁ β₂ w αStar : ℝ),
      t₀ < tf ∧
      (0 < w ∧ w < 1) ∧
      (∀ x ∈ clampedCurveSet (𝓡 2) x₀ x₁ v₀ v₁ t₀ tf,
        β₁ < velocityEnergyObj (𝓡 2) x t₀ tf ∧
          β₂ < accelerationEnergyObj (𝓡 2) x t₀ tf) ∧
      IsWeaklyEfficient (clampedCurveSet (𝓡 2) x₀ x₁ v₀ v₁ t₀ tf)
        (biobjectiveCurveMap (𝓡 2) t₀ tf) xStar ∧
      IsMinOn (fun x ↦ utopiaChebyshevObj (𝓡 2) β₁ β₂ w x t₀ tf)
        (clampedCurveSet (𝓡 2) x₀ x₁ v₀ v₁ t₀ tf) xStar ∧
      IsPascolettiSerafiniOptimal (𝓡 2) x₀ x₁ v₀ v₁ β₁ β₂ w t₀ tf xStar αStar := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let e₀ : S2 := ⟨sphereBasisVec 0, mem_sphere_zero_iff_norm.mpr (norm_sphereBasisVec 0)⟩
  let e₁ : S2 := ⟨sphereBasisVec 1, mem_sphere_zero_iff_norm.mpr (norm_sphereBasisVec 1)⟩
  have he₀₁ : inner ℝ (e₀ : EuclideanSpace ℝ (Fin 3)) (e₁ : EuclideanSpace ℝ (Fin 3)) = 0 := by
    simp [e₀, e₁, inner_sphereBasisVec]
  let xStar := sphereGreatCircle e₀ e₁ he₀₁
  let tf : ℝ := 3 * Real.pi / 2
  have htf : (0 : ℝ) < tf := by dsimp only [tf]; linarith [Real.pi_pos]
  have hxStar_mem : xStar ∈ clampedCurveSet (𝓡 2) (xStar 0) (xStar tf)
      (curveVelocity (𝓡 2) xStar 0) (curveVelocity (𝓡 2) xStar tf) 0 tf :=
    ⟨fun t _ ↦ ((contMDiff_sphereGreatCircle e₀ e₁ he₀₁).of_le le_top).contMDiffAt, rfl, rfl⟩
  have hF2_star : accelerationEnergyObj (𝓡 2) xStar 0 tf = 0 := by
    refine accelerationEnergyObj_eq_zero_of_isGeodesicCurveOn (𝓡 2) ?_
    rw [uIoo_of_lt htf]
    exact (isGeodesicCurveOn_univ.mpr (isGeodesicCurve_sphereGreatCircle e₀ e₁ he₀₁)).mono
      (uniqueDiffOn_Ioo 0 tf) (subset_univ _)
  have hweak : IsWeaklyEfficient (clampedCurveSet (𝓡 2) (xStar 0) (xStar tf)
      (curveVelocity (𝓡 2) xStar 0) (curveVelocity (𝓡 2) xStar tf) 0 tf)
      (biobjectiveCurveMap (𝓡 2) 0 tf) xStar := by
    refine isWeaklyEfficient_iff.mpr ⟨hxStar_mem, fun x _ hdom ↦ ?_⟩
    have hF2_lt : accelerationEnergyObj (𝓡 2) x 0 tf < 0 := by simpa [hF2_star] using hdom 1
    linarith [accelerationEnergyObj_nonneg (𝓡 2) x htf.le]
  have hβ : ∀ x ∈ clampedCurveSet (𝓡 2) (xStar 0) (xStar tf)
      (curveVelocity (𝓡 2) xStar 0) (curveVelocity (𝓡 2) xStar tf) 0 tf,
      (-1 : ℝ) < velocityEnergyObj (𝓡 2) x 0 tf ∧
        (-1 : ℝ) < accelerationEnergyObj (𝓡 2) x 0 tf := fun x _ ↦
    ⟨by linarith [velocityEnergyObj_nonneg (𝓡 2) x htf.le],
     by linarith [accelerationEnergyObj_nonneg (𝓡 2) x htf.le]⟩
  obtain ⟨_, w, hw0, hw1, hmin⟩ :=
    (isWeaklyEfficient_iff_exists_utopiaChebyshevObj (𝓡 2) hβ).mp hweak
  have hPS := isPascolettiSerafiniOptimal_utopiaChebyshevObj (𝓡 2) hw0.le hxStar_mem
    (fun x hx ↦ ⟨(hβ x hx).1.le, (hβ x hx).2.le⟩) hmin
  exact ⟨xStar 0, xStar tf, curveVelocity (𝓡 2) xStar 0, curveVelocity (𝓡 2) xStar tf,
    0, tf, xStar, -1, -1, w, utopiaChebyshevObj (𝓡 2) (-1) (-1) w xStar 0 tf,
    htf, ⟨hw0, hw1⟩, hβ, hweak, hmin, hPS⟩

end SphereCounterexample

/-! ### Essential interval of weights `[w₀, w_f]` (`\eqref{w0wf}`) -/

section EssentialWeights

/-- Left endpoint $w_0 = (F_2^* - \beta_2) / ((\bar{F}_1 - \beta_1) + (F_2^* - \beta_2))$ of the
essential weight interval (`\eqref{w0wf}`). -/
def essentialWeightLeft (F₁Bar F₂Star β₁ β₂ : ℝ) : ℝ :=
  (F₂Star - β₂) / ((F₁Bar - β₁) + (F₂Star - β₂))

/-- Defining equation for `essentialWeightLeft`. -/
theorem essentialWeightLeft_def (F₁Bar F₂Star β₁ β₂ : ℝ) :
    essentialWeightLeft F₁Bar F₂Star β₁ β₂ =
      (F₂Star - β₂) / ((F₁Bar - β₁) + (F₂Star - β₂)) := rfl

/-- Right endpoint $w_f = (\bar{F}_2 - \beta_2) / ((F_1^* - \beta_1) + (\bar{F}_2 - \beta_2))$ of
the essential weight interval (`\eqref{w0wf}`). -/
def essentialWeightRight (F₁Star F₂Bar β₁ β₂ : ℝ) : ℝ :=
  (F₂Bar - β₂) / ((F₁Star - β₁) + (F₂Bar - β₂))

/-- Defining equation for `essentialWeightRight`. -/
theorem essentialWeightRight_def (F₁Star F₂Bar β₁ β₂ : ℝ) :
    essentialWeightRight F₁Star F₂Bar β₁ β₂ =
      (F₂Bar - β₂) / ((F₁Star - β₁) + (F₂Bar - β₂)) := rfl

/-- Positivity $w_0 > 0$ when $\beta_1 < \bar{F}_1$ and $\beta_2 < F_2^*$. -/
theorem essentialWeightLeft_pos {F₁Bar F₂Star β₁ β₂ : ℝ}
    (hβ₁ : β₁ < F₁Bar) (hβ₂ : β₂ < F₂Star) : 0 < essentialWeightLeft F₁Bar F₂Star β₁ β₂ :=
  div_pos (sub_pos.mpr hβ₂) (add_pos (sub_pos.mpr hβ₁) (sub_pos.mpr hβ₂))

/-- Upper bound $w_f < 1$ when $\beta_1 < F_1^*$ and $\beta_2 < \bar{F}_2$. -/
theorem essentialWeightRight_lt_one {F₁Star F₂Bar β₁ β₂ : ℝ}
    (hβ₁ : β₁ < F₁Star) (hβ₂ : β₂ < F₂Bar) : essentialWeightRight F₁Star F₂Bar β₁ β₂ < 1 :=
  (div_lt_one (add_pos (sub_pos.mpr hβ₁) (sub_pos.mpr hβ₂))).mpr
    (lt_add_of_pos_left _ (sub_pos.mpr hβ₁))

/-- Endpoint ordering $w_0 \le w_f$ when $F_1^* \le \bar{F}_1$ and $F_2^* \le \bar{F}_2$ lie
strictly above $(\beta_1, \beta_2)$. -/
theorem essentialWeightLeft_le_essentialWeightRight {F₁Star F₁Bar F₂Star F₂Bar β₁ β₂ : ℝ}
    (hβ₁ : β₁ < F₁Star) (hβ₂ : β₂ < F₂Star) (hF₁ : F₁Star ≤ F₁Bar) (hF₂ : F₂Star ≤ F₂Bar) :
    essentialWeightLeft F₁Bar F₂Star β₁ β₂ ≤ essentialWeightRight F₁Star F₂Bar β₁ β₂ := by
  dsimp only [essentialWeightLeft, essentialWeightRight]
  have ha₁ : 0 < F₁Star - β₁ := sub_pos.mpr hβ₁
  have hb₁ : 0 < F₁Bar - β₁ := sub_pos.mpr (hβ₁.trans_le hF₁)
  have ha₂ : 0 < F₂Star - β₂ := sub_pos.mpr hβ₂
  have hb₂ : 0 < F₂Bar - β₂ := sub_pos.mpr (hβ₂.trans_le hF₂)
  rw [div_le_div_iff₀ (add_pos hb₁ ha₂) (add_pos ha₁ hb₂)]; nlinarith

/-- Figure 1 ray equation at the left boundary point $(\bar{F}_1, F_2^*)$:
$w_0 (\bar{F}_1 - \beta_1) = (1 - w_0)(F_2^* - \beta_2)$. -/
theorem essentialWeightLeft_ray_eq {F₁Bar F₂Star β₁ β₂ : ℝ}
    (hβ₁ : β₁ < F₁Bar) (hβ₂ : β₂ < F₂Star) :
    essentialWeightLeft F₁Bar F₂Star β₁ β₂ * (F₁Bar - β₁) =
      (1 - essentialWeightLeft F₁Bar F₂Star β₁ β₂) * (F₂Star - β₂) := by
  have hden : (F₁Bar - β₁) + (F₂Star - β₂) ≠ 0 :=
    (add_pos (sub_pos.mpr hβ₁) (sub_pos.mpr hβ₂)).ne'
  rw [essentialWeightLeft_def]
  field_simp [hden]
  ring

/-- Figure 1 ray equation at the right boundary point $(F_1^*, \bar{F}_2)$:
$w_f (F_1^* - \beta_1) = (1 - w_f)(\bar{F}_2 - \beta_2)$. -/
theorem essentialWeightRight_ray_eq {F₁Star F₂Bar β₁ β₂ : ℝ}
    (hβ₁ : β₁ < F₁Star) (hβ₂ : β₂ < F₂Bar) :
    essentialWeightRight F₁Star F₂Bar β₁ β₂ * (F₁Star - β₁) =
      (1 - essentialWeightRight F₁Star F₂Bar β₁ β₂) * (F₂Bar - β₂) := by
  have hden : (F₁Star - β₁) + (F₂Bar - β₂) ≠ 0 :=
    (add_pos (sub_pos.mpr hβ₁) (sub_pos.mpr hβ₂)).ne'
  rw [essentialWeightRight_def]
  field_simp [hden]
  ring

section EndpointSaturation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

private lemma utopiaChebyshevObj_eq_of_le_w0 {β₁ β₂ w t₀ tf : ℝ} {x₂Bar : ℝ → M}
    (hβ₁ : β₁ < velocityEnergyObj I x₂Bar t₀ tf)
    (hβ₂ : β₂ < accelerationEnergyObj I x₂Bar t₀ tf)
    (hw : w ≤ essentialWeightLeft (velocityEnergyObj I x₂Bar t₀ tf)
      (accelerationEnergyObj I x₂Bar t₀ tf) β₁ β₂) :
    utopiaChebyshevObj I β₁ β₂ w x₂Bar t₀ tf =
      (1 - w) * (accelerationEnergyObj I x₂Bar t₀ tf - β₂) := by
  have hw₀_eq := essentialWeightLeft_ray_eq hβ₁ hβ₂
  have hle₁ := mul_le_mul_of_nonneg_right hw (sub_pos.mpr hβ₁).le
  have hle₂ := mul_le_mul_of_nonneg_right (sub_le_sub_left hw 1) (sub_pos.mpr hβ₂).le
  rw [utopiaChebyshevObj_def]
  exact max_eq_right (by linarith)

private lemma utopiaChebyshevObj_eq_of_ge_wf {β₁ β₂ w t₀ tf : ℝ} {x₁Bar : ℝ → M}
    (hβ₁ : β₁ < velocityEnergyObj I x₁Bar t₀ tf)
    (hβ₂ : β₂ < accelerationEnergyObj I x₁Bar t₀ tf)
    (hw : essentialWeightRight (velocityEnergyObj I x₁Bar t₀ tf)
      (accelerationEnergyObj I x₁Bar t₀ tf) β₁ β₂ ≤ w) :
    utopiaChebyshevObj I β₁ β₂ w x₁Bar t₀ tf =
      w * (velocityEnergyObj I x₁Bar t₀ tf - β₁) := by
  have hwf_eq := essentialWeightRight_ray_eq hβ₁ hβ₂
  have hle₁ := mul_le_mul_of_nonneg_right hw (sub_pos.mpr hβ₁).le
  have hle₂ := mul_le_mul_of_nonneg_right (sub_le_sub_left hw 1) (sub_pos.mpr hβ₂).le
  rw [utopiaChebyshevObj_def]
  exact max_eq_left (by linarith)

/-- **Left endpoint saturation**: if $\bar{x}_2 \in \mathcal{X}$ minimizes $F_2$ over
$\mathcal{X}$ with $\beta_1 < F_1(\bar{x}_2)$ and $\beta_2 < F_2(\bar{x}_2)$, then for every
$w \in [0, w_0]$, $\bar{x}_2$ minimizes `utopiaChebyshevObj I β₁ β₂ w · t₀ tf` over
$\mathcal{X}$. -/
theorem isMinOn_utopiaChebyshevObj_of_le_w0 {x₀ x₁ : M} {v₀ : TangentSpace I x₀}
    {v₁ : TangentSpace I x₁} {β₁ β₂ w t₀ tf : ℝ} {x₂Bar : ℝ → M}
    (hβ₁ : β₁ < velocityEnergyObj I x₂Bar t₀ tf)
    (hβ₂ : β₂ < accelerationEnergyObj I x₂Bar t₀ tf)
    (hmin₂ : IsMinOn (fun x ↦ accelerationEnergyObj I x t₀ tf)
      (clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) x₂Bar)
    (hw : w ≤ essentialWeightLeft (velocityEnergyObj I x₂Bar t₀ tf)
      (accelerationEnergyObj I x₂Bar t₀ tf) β₁ β₂) :
    IsMinOn (fun x ↦ utopiaChebyshevObj I β₁ β₂ w x t₀ tf)
      (clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) x₂Bar := by
  have h1w_pos : 0 < 1 - w := sub_pos.mpr (hw.trans_lt
    ((div_lt_one (add_pos (sub_pos.mpr hβ₁) (sub_pos.mpr hβ₂))).mpr
      (lt_add_of_pos_left _ (sub_pos.mpr hβ₁))))
  refine isMinOn_iff.mpr fun x hx ↦ ?_
  rw [utopiaChebyshevObj_eq_of_le_w0 I hβ₁ hβ₂ hw, utopiaChebyshevObj_def]
  exact le_max_of_le_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (hmin₂ hx) β₂) h1w_pos.le)

/-- **Right endpoint saturation**: if $\bar{x}_1 \in \mathcal{X}$ minimizes $F_1$ over
$\mathcal{X}$ with $\beta_1 < F_1(\bar{x}_1)$ and $\beta_2 < F_2(\bar{x}_1)$, then for every
$w \in [w_f, 1]$, $\bar{x}_1$ minimizes `utopiaChebyshevObj I β₁ β₂ w · t₀ tf` over
$\mathcal{X}$. -/
theorem isMinOn_utopiaChebyshevObj_of_ge_wf {x₀ x₁ : M} {v₀ : TangentSpace I x₀}
    {v₁ : TangentSpace I x₁} {β₁ β₂ w t₀ tf : ℝ} {x₁Bar : ℝ → M}
    (hβ₁ : β₁ < velocityEnergyObj I x₁Bar t₀ tf)
    (hβ₂ : β₂ < accelerationEnergyObj I x₁Bar t₀ tf)
    (hmin₁ : IsMinOn (fun x ↦ velocityEnergyObj I x t₀ tf)
      (clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) x₁Bar)
    (hw : essentialWeightRight (velocityEnergyObj I x₁Bar t₀ tf)
      (accelerationEnergyObj I x₁Bar t₀ tf) β₁ β₂ ≤ w) :
    IsMinOn (fun x ↦ utopiaChebyshevObj I β₁ β₂ w x t₀ tf)
      (clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) x₁Bar := by
  have hw_pos : 0 < w :=
    (div_pos (sub_pos.mpr hβ₂) (add_pos (sub_pos.mpr hβ₁) (sub_pos.mpr hβ₂))).trans_le hw
  refine isMinOn_iff.mpr fun x hx ↦ ?_
  rw [utopiaChebyshevObj_eq_of_ge_wf I hβ₁ hβ₂ hw, utopiaChebyshevObj_def]
  exact le_max_of_le_left
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (hmin₁ hx) β₁) hw_pos.le)

/-- **Converse left endpoint saturation**: if $\bar{x}_2 \in \mathcal{X}$ minimizes $F_2$ over
$\mathcal{X}$ with $\beta_1 < F_1(\bar{x}_2)$ and $\beta_2 < F_2(\bar{x}_2)$, then for every
$w \le w_0$, any minimizer $x \in \mathcal{X}$ of `utopiaChebyshevObj I β₁ β₂ w · t₀ tf`
over $\mathcal{X}$ achieves $F_2(x) = F_2(\bar{x}_2)$. -/
theorem accelerationEnergyObj_eq_of_isMinOn_utopiaChebyshevObj_of_le_w0
    {x₀ x₁ : M} {v₀ : TangentSpace I x₀} {v₁ : TangentSpace I x₁}
    {β₁ β₂ w t₀ tf : ℝ} {x₂Bar x : ℝ → M}
    (hx₂ : x₂Bar ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf)
    (hβ₁ : β₁ < velocityEnergyObj I x₂Bar t₀ tf)
    (hβ₂ : β₂ < accelerationEnergyObj I x₂Bar t₀ tf)
    (hmin₂ : IsMinOn (fun y ↦ accelerationEnergyObj I y t₀ tf)
      (clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) x₂Bar)
    (hw : w ≤ essentialWeightLeft (velocityEnergyObj I x₂Bar t₀ tf)
      (accelerationEnergyObj I x₂Bar t₀ tf) β₁ β₂)
    (hx : x ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf)
    (hmin : IsMinOn (fun y ↦ utopiaChebyshevObj I β₁ β₂ w y t₀ tf)
      (clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) x) :
    accelerationEnergyObj I x t₀ tf = accelerationEnergyObj I x₂Bar t₀ tf := by
  have h1w_pos : 0 < 1 - w := sub_pos.mpr (hw.trans_lt
    ((div_lt_one (add_pos (sub_pos.mpr hβ₁) (sub_pos.mpr hβ₂))).mpr
      (lt_add_of_pos_left _ (sub_pos.mpr hβ₁))))
  have hcheb : (1 - w) * (accelerationEnergyObj I x t₀ tf - β₂) ≤
      (1 - w) * (accelerationEnergyObj I x₂Bar t₀ tf - β₂) :=
    (le_max_right _ _).trans ((hmin hx₂).trans_eq (utopiaChebyshevObj_eq_of_le_w0 I hβ₁ hβ₂ hw))
  exact le_antisymm
    ((sub_le_sub_iff_right β₂).mp ((mul_le_mul_iff_right₀ h1w_pos).mp hcheb)) (hmin₂ hx)

/-- **Converse right endpoint saturation**: if $\bar{x}_1 \in \mathcal{X}$ minimizes $F_1$
over $\mathcal{X}$ with $\beta_1 < F_1(\bar{x}_1)$ and $\beta_2 < F_2(\bar{x}_1)$, then for
every $w \ge w_f$, any minimizer $x \in \mathcal{X}$ of
`utopiaChebyshevObj I β₁ β₂ w · t₀ tf` over $\mathcal{X}$ achieves
$F_1(x) = F_1(\bar{x}_1)$. -/
theorem velocityEnergyObj_eq_of_isMinOn_utopiaChebyshevObj_of_ge_wf
    {x₀ x₁ : M} {v₀ : TangentSpace I x₀} {v₁ : TangentSpace I x₁}
    {β₁ β₂ w t₀ tf : ℝ} {x₁Bar x : ℝ → M}
    (hx₁ : x₁Bar ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf)
    (hβ₁ : β₁ < velocityEnergyObj I x₁Bar t₀ tf)
    (hβ₂ : β₂ < accelerationEnergyObj I x₁Bar t₀ tf)
    (hmin₁ : IsMinOn (fun y ↦ velocityEnergyObj I y t₀ tf)
      (clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) x₁Bar)
    (hw : essentialWeightRight (velocityEnergyObj I x₁Bar t₀ tf)
      (accelerationEnergyObj I x₁Bar t₀ tf) β₁ β₂ ≤ w)
    (hx : x ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf)
    (hmin : IsMinOn (fun y ↦ utopiaChebyshevObj I β₁ β₂ w y t₀ tf)
      (clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) x) :
    velocityEnergyObj I x t₀ tf = velocityEnergyObj I x₁Bar t₀ tf := by
  have hw_pos : 0 < w :=
    (div_pos (sub_pos.mpr hβ₂) (add_pos (sub_pos.mpr hβ₁) (sub_pos.mpr hβ₂))).trans_le hw
  have hcheb : w * (velocityEnergyObj I x t₀ tf - β₁) ≤
      w * (velocityEnergyObj I x₁Bar t₀ tf - β₁) :=
    (le_max_left _ _).trans ((hmin hx₁).trans_eq (utopiaChebyshevObj_eq_of_ge_wf I hβ₁ hβ₂ hw))
  exact le_antisymm
    ((sub_le_sub_iff_right β₁).mp ((mul_le_mul_iff_right₀ hw_pos).mp hcheb)) (hmin₁ hx)

/-- Left boundary-point saturation: if $\bar{x}_2$ uniquely minimizes $F_2$ on $\mathcal{X}$,
then every Chebyshev minimizer for $w \le w_0$ maps to $(\bar{F}_1, F_2^*)$. -/
theorem biobjectiveCurveMap_eq_of_unique_min_acceleration_of_le_w0
    {x₀ x₁ : M} {v₀ : TangentSpace I x₀} {v₁ : TangentSpace I x₁}
    {β₁ β₂ w t₀ tf : ℝ} {x₂Bar x : ℝ → M}
    (hx₂ : x₂Bar ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf)
    (hβ₁ : β₁ < velocityEnergyObj I x₂Bar t₀ tf) (hβ₂ : β₂ < accelerationEnergyObj I x₂Bar t₀ tf)
    (huniq₂ : ∀ y ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf,
      accelerationEnergyObj I y t₀ tf ≤ accelerationEnergyObj I x₂Bar t₀ tf → y = x₂Bar)
    (hw : w ≤ essentialWeightLeft (velocityEnergyObj I x₂Bar t₀ tf)
      (accelerationEnergyObj I x₂Bar t₀ tf) β₁ β₂)
    (hx : x ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf)
    (hmin : IsMinOn (fun y ↦ utopiaChebyshevObj I β₁ β₂ w y t₀ tf)
      (clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) x) :
    biobjectiveCurveMap I t₀ tf x = biobjectiveCurveMap I t₀ tf x₂Bar :=
  congrArg (biobjectiveCurveMap I t₀ tf) (huniq₂ x hx
    (accelerationEnergyObj_eq_of_isMinOn_utopiaChebyshevObj_of_le_w0 I hx₂ hβ₁ hβ₂
      (fun y hy ↦ le_of_not_gt fun hlt ↦
        hlt.ne (congrArg (fun z ↦ accelerationEnergyObj I z t₀ tf) (huniq₂ y hy hlt.le)))
      hw hx hmin).le)

/-- Right boundary-point saturation: if $\bar{x}_1$ uniquely minimizes $F_1$ on $\mathcal{X}$,
then every Chebyshev minimizer for $w \ge w_f$ maps to $(F_1^*, \bar{F}_2)$. -/
theorem biobjectiveCurveMap_eq_of_unique_min_velocity_of_ge_wf
    {x₀ x₁ : M} {v₀ : TangentSpace I x₀} {v₁ : TangentSpace I x₁}
    {β₁ β₂ w t₀ tf : ℝ} {x₁Bar x : ℝ → M}
    (hx₁ : x₁Bar ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf)
    (hβ₁ : β₁ < velocityEnergyObj I x₁Bar t₀ tf) (hβ₂ : β₂ < accelerationEnergyObj I x₁Bar t₀ tf)
    (huniq₁ : ∀ y ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf,
      velocityEnergyObj I y t₀ tf ≤ velocityEnergyObj I x₁Bar t₀ tf → y = x₁Bar)
    (hw : essentialWeightRight (velocityEnergyObj I x₁Bar t₀ tf)
      (accelerationEnergyObj I x₁Bar t₀ tf) β₁ β₂ ≤ w)
    (hx : x ∈ clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf)
    (hmin : IsMinOn (fun y ↦ utopiaChebyshevObj I β₁ β₂ w y t₀ tf)
      (clampedCurveSet I x₀ x₁ v₀ v₁ t₀ tf) x) :
    biobjectiveCurveMap I t₀ tf x = biobjectiveCurveMap I t₀ tf x₁Bar :=
  congrArg (biobjectiveCurveMap I t₀ tf) (huniq₁ x hx
    (velocityEnergyObj_eq_of_isMinOn_utopiaChebyshevObj_of_ge_wf I hx₁ hβ₁ hβ₂
      (fun y hy ↦ le_of_not_gt fun hlt ↦
        hlt.ne (congrArg (fun z ↦ velocityEnergyObj I z t₀ tf) (huniq₁ y hy hlt.le)))
      hw hx hmin).le)

end EndpointSaturation

end EssentialWeights

end

end Papers.arxiv_2306_15180
