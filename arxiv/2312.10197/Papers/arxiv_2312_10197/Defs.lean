module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Elamvazhuthi, Matt Jacobs, "Optimal
   Transport of Linear Systems over Equilibrium Measures", arXiv:2312.10197 (v1),
   https://arxiv.org/abs/2312.10197v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import PaperLib.Optimization.Control.Controllability.Gramian
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import TauCeti.MeasureTheory.OptimalTransport.Monge
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Definitions and Preliminary Lemmas for Optimal Transport of LTI Systems over Equilibrium Measures

This module formalizes the foundational objects, assumptions, optimal control cost, and Monge
optimal transport formulation for linear time-invariant (LTI) systems over equilibrium measures
under standard Lean axioms:

1. **Euclidean matrix operators, equilibrium subspaces, and orthogonal projections**:
   continuous linear matrix operators `matApply`, the equilibrium subspace
   `equilibriumSubspace A = ker A`, orthogonal projections `projEquilibrium A` ($P_E$) and
   `projEquilibriumOrth A` ($P_E^\perp$), translation invariance of $P_E^\perp$ along equilibrium
   vectors, and stationarity of equilibrium vectors under the matrix exponential $e^{t A}$.
2. **Probability measures with finite second moment and equilibrium measures**:
   the finite-second-moment predicate `IsP2Measure` ($\mathcal{P}_2(\mathbb{R}^d)$), pushforward
   measures `pushforwardMeasure` ($T_\#\mu$), support characterization, the equilibrium measure
   predicate `IsEquilibriumMeasure` ($\mathcal{P}_2^{\mathrm{eq}}(\mathbb{R}^d)$), and mutual
   singularity with respect to Lebesgue measure whenever $A \ne 0$.
3. **Admissible LTI trajectories, Duhamel equivalence, controllability feasibility, and optimal
   control cost**:
   admissible trajectory-control pairs `IsAdmissiblePair` ($\dot\gamma = A\gamma + B u$ a.e. on
   $(0, 1)$ with $\gamma \in AC([0, 1]; \mathbb{R}^d)$ and $u \in L^2((0, 1]; \mathbb{R}^m)$),
   exact equivalence with the Duhamel variation-of-constants trajectory `duhamelTrajectory`,
   feasibility from Kalman controllability `exists_isAdmissiblePair_of_isControllable`,
   running-cost integral `trajectoryCost`, totalization-guarded point-to-point optimal control cost
   `optimalControlCost`, and optimal control pair predicate `IsOptimalControlPair`.
4. **Running cost regularity and convexity assumption**:
   `SatisfiesRunningCostAssumption` encoding quadratic control lower bound $L(\gamma, u) \ge
   \theta \|u\|_2^2$, uniform strong convexity in the control variable, and invariance under
   projection onto $E^\perp$, together with automatic global convexity, continuity on
   $\mathbb{R}^d \times \mathbb{R}^m$, and nonemptiness of the admissible finite-cost set under
   controllability.
5. **Real-valued Monge optimal transport formulation**:
   transport maps `IsTransportMap`, the Monge cost functional `mongeObjective`, optimal Monge maps
   `IsMongeOptimalMap`, and bridges to `TauCeti.IsMongeMinimizer` and
   `TauCeti.IsKantorovichOptimalTransportMap`.
6. **Two-dimensional double integrator benchmark**:
   state and input matrices `doubleIntegrator2DA` and `doubleIntegrator2DB` on $\mathbb{R}^4$ with
   $\mathbb{R}^2$ acceleration input, characterization of its zero-velocity equilibrium subspace
   $E_{\mathrm{di}}$, Kalman controllability, and verification of `SatisfiesRunningCostAssumption`
   for minimum-energy control cost $L(\gamma, u) = \|u\|_2^2$.

## Main declarations

- `Papers.arxiv_2312_10197.matApply`
- `Papers.arxiv_2312_10197.equilibriumSubspace`
- `Papers.arxiv_2312_10197.projEquilibrium`, `Papers.arxiv_2312_10197.projEquilibriumOrth`
- `Papers.arxiv_2312_10197.IsP2Measure`, `Papers.arxiv_2312_10197.pushforwardMeasure`,
  `Papers.arxiv_2312_10197.IsEquilibriumMeasure`,
  `Papers.arxiv_2312_10197.mutuallySingular_volume_of_isEquilibriumMeasure`
- `Papers.arxiv_2312_10197.IsAdmissiblePair`, `Papers.arxiv_2312_10197.duhamelTrajectory`,
  `Papers.arxiv_2312_10197.isAdmissiblePair_iff_duhamel`,
  `Papers.arxiv_2312_10197.exists_isAdmissiblePair_of_isControllable`
- `Papers.arxiv_2312_10197.trajectoryCost`, `Papers.arxiv_2312_10197.optimalControlCost`,
  `Papers.arxiv_2312_10197.IsOptimalControlPair`
- `Papers.arxiv_2312_10197.SatisfiesRunningCostAssumption`
- `Papers.arxiv_2312_10197.IsTransportMap`, `Papers.arxiv_2312_10197.mongeObjective`,
  `Papers.arxiv_2312_10197.IsMongeOptimalMap`
- `Papers.arxiv_2312_10197.doubleIntegrator2DA`, `Papers.arxiv_2312_10197.doubleIntegrator2DB`

## Source correspondence

Formalizes Section 2 (`\label{sec:bkg}`, lines 148–226) of
`autosam.tex` (`arXiv:2312.10197v1`):
- Lines 152–158, Eq. (1): `IsP2Measure`, `pushforwardMeasure`, `mem_measure_support_iff`.
- Lines 159–164, Eq.: `IsTransportMap`, `mongeObjective`, `IsMongeOptimalMap`.
- Lines 167–175, Eqs. (`\label{eq:occost}`–`\label{eq:edp}`): `IsAdmissiblePair`,
  `duhamelTrajectory`, `trajectoryCost`, `optimalControlCost`, `IsOptimalControlPair`,
  `exists_isAdmissiblePair_of_isControllable`.
- Lines 176–203: `doubleIntegrator2DA`, `doubleIntegrator2DB`,
  `mem_equilibriumSubspace_doubleIntegrator2DA_iff`, `isControllable_doubleIntegrator2D`,
  `satisfiesRunningCostAssumption_doubleIntegrator2D_minEnergy`.
- Lines 200–208: `equilibriumSubspace`, `projEquilibrium`, `projEquilibriumOrth`,
  `IsEquilibriumMeasure`, `mutuallySingular_volume_of_isEquilibriumMeasure`.
- Lines 209–225: `SatisfiesRunningCostAssumption`,
  `SatisfiesRunningCostAssumption.exists_quad_lower_bound`,
  `SatisfiesRunningCostAssumption.convexOn_univ`, `SatisfiesRunningCostAssumption.continuous`.

## Formalization Notes

None in the definitions formalized here (routine formalization adjustments: in Eq. (4) the display
writes $\gamma(t) A$ as a row-vector typo whereas the LTI dynamics Eq. (2) and Section 4 Eq. (21)
use the standard column-vector action $A \gamma(t) + B u(t)$, and in Assumption `\ref{asmp:asmp1}`
the header signature $L : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}^d$ is a typographical
slip for $L : \mathbb{R}^d \times \mathbb{R}^m \to \mathbb{R}$ as stated in line 167 and items 1–3).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2312_10197

/-! ### Euclidean matrix operators, equilibrium subspaces, and orthogonal projections -/

/-- Abbreviation for $d$-dimensional Euclidean space $\mathbb{R}^d$ equipped with the $\ell^2$
inner product norm. -/
abbrev EuclideanVec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Continuous linear map on Euclidean spaces induced by a real $d \times m$ matrix $M$. -/
noncomputable def matApply {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap

/-- Defining formula for `matApply` in terms of `Matrix.toEuclideanLin`. -/
theorem matApply_def {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℝ) :
    matApply M = (Matrix.toEuclideanLin M).toContinuousLinearMap := rfl

/-- Coordinate representation of `matApply M x` via matrix-vector multiplication. -/
@[simp, grind =]
theorem ofLp_matApply {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    (matApply M x).ofLp = M *ᵥ x.ofLp := rfl

/-- Action of `matApply M` on `WithLp.toLp 2 v`. -/
@[simp, grind =]
theorem matApply_toLp {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℝ) (v : Fin m → ℝ) :
    matApply M (WithLp.toLp 2 v) = WithLp.toLp 2 (M *ᵥ v) := rfl

/-- The zero matrix induces the zero continuous linear map. -/
@[simp]
theorem matApply_zero {d m : ℕ} :
    matApply (0 : Matrix (Fin d) (Fin m) ℝ) = 0 := by
  ext x i
  simp [matApply]

/-- Adjoint identity for `matApply`: $\langle M x, y \rangle = \langle x, M^\top y \rangle$. -/
theorem inner_matApply_left {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin d)) :
    ⟪matApply M x, y⟫ = ⟪x, matApply Mᵀ y⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ofLp_matApply]
  change y.ofLp ⬝ᵥ (M *ᵥ x.ofLp) = (Mᵀ *ᵥ y.ofLp) ⬝ᵥ x.ofLp
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- Equilibrium subspace $E = \{x \in \mathbb{R}^d \mid A x = 0\}$ of the LTI system matrix $A$. -/
noncomputable def equilibriumSubspace {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  LinearMap.ker (Matrix.toEuclideanLin A)

/-- Defining formula for `equilibriumSubspace`. -/
theorem equilibriumSubspace_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    equilibriumSubspace A = LinearMap.ker (Matrix.toEuclideanLin A) := rfl

/-- A state $x \in \mathbb{R}^d$ lies in `equilibriumSubspace A` iff $A x = 0$ in coordinates. -/
@[simp, grind =]
theorem mem_equilibriumSubspace_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ equilibriumSubspace A ↔ A *ᵥ x.ofLp = 0 := by
  rw [equilibriumSubspace_def, LinearMap.mem_ker]
  exact ⟨congrArg WithLp.ofLp, fun h ↦ WithLp.ofLp_injective 2 h⟩

/-- Characterization of `equilibriumSubspace A` via `matApply A x = 0`. -/
theorem mem_equilibriumSubspace_iff_matApply {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ equilibriumSubspace A ↔ matApply A x = 0 := by
  rw [mem_equilibriumSubspace_iff]
  exact ⟨fun h ↦ WithLp.ofLp_injective 2 h, congrArg WithLp.ofLp⟩

/-- Orthogonal projection $P_E : \mathbb{R}^d \to \mathbb{R}^d$ onto `equilibriumSubspace A`. -/
noncomputable def projEquilibrium {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (equilibriumSubspace A).starProjection

/-- Defining formula for `projEquilibrium`. -/
theorem projEquilibrium_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    projEquilibrium A = (equilibriumSubspace A).starProjection := rfl

/-- Orthogonal projection $P_E^\perp : \mathbb{R}^d \to \mathbb{R}^d$ onto the orthogonal
complement of `equilibriumSubspace A`. -/
noncomputable def projEquilibriumOrth {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (equilibriumSubspace A)ᗮ.starProjection

/-- Defining formula for `projEquilibriumOrth`. -/
theorem projEquilibriumOrth_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    projEquilibriumOrth A = (equilibriumSubspace A)ᗮ.starProjection := rfl

/-- Every projected vector `projEquilibrium A x` lies in `equilibriumSubspace A`. -/
theorem projEquilibrium_mem {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    projEquilibrium A x ∈ equilibriumSubspace A :=
  Submodule.starProjection_apply_mem (equilibriumSubspace A) x

/-- Every orthogonally projected vector `projEquilibriumOrth A x` lies in
`(equilibriumSubspace A)ᗮ`. -/
theorem projEquilibriumOrth_mem {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    projEquilibriumOrth A x ∈ (equilibriumSubspace A)ᗮ :=
  Submodule.starProjection_apply_mem (equilibriumSubspace A)ᗮ x

/-- Orthogonal decomposition $P_E x + P_E^\perp x = x$. -/
theorem projEquilibrium_add_projEquilibriumOrth {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    projEquilibrium A x + projEquilibriumOrth A x = x := by
  rw [projEquilibrium_def, projEquilibriumOrth_def, Submodule.starProjection_orthogonal_val,
    add_sub_cancel]

/-- The projection $P_E$ fixes every equilibrium point $x \in E$. -/
@[simp]
theorem projEquilibrium_eq_self_of_mem {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ equilibriumSubspace A) :
    projEquilibrium A x = x :=
  Submodule.starProjection_eq_self_iff.mpr hx

/-- The orthogonal projection $P_E^\perp$ annihilates every equilibrium point $x \in E$. -/
@[simp]
theorem projEquilibriumOrth_eq_zero_of_mem {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ equilibriumSubspace A) :
    projEquilibriumOrth A x = 0 := by
  rw [projEquilibriumOrth_def, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_eq_self_iff.mpr hx, sub_self]

/-- Translating a state $x$ by an equilibrium vector $e \in E$ leaves $P_E^\perp$ invariant. -/
theorem projEquilibriumOrth_add_of_mem {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (x : EuclideanSpace ℝ (Fin d)) {e : EuclideanSpace ℝ (Fin d)}
    (he : e ∈ equilibriumSubspace A) :
    projEquilibriumOrth A (x + e) = projEquilibriumOrth A x := by
  rw [map_add, projEquilibriumOrth_eq_zero_of_mem he, add_zero]

/-- Subtracting an equilibrium vector $e \in E$ from $x$ leaves $P_E^\perp$ invariant. -/
theorem projEquilibriumOrth_sub_of_mem {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (x : EuclideanSpace ℝ (Fin d)) {e : EuclideanSpace ℝ (Fin d)}
    (he : e ∈ equilibriumSubspace A) :
    projEquilibriumOrth A (x - e) = projEquilibriumOrth A x := by
  rw [map_sub, projEquilibriumOrth_eq_zero_of_mem he, sub_zero]

/-- Equilibrium points remain stationary under the matrix exponential flow $e^{t A}$. -/
theorem exp_smul_mulVec_of_mem_equilibriumSubspace {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ equilibriumSubspace A) (t : ℝ) :
    NormedSpace.exp (t • A) *ᵥ x.ofLp = x.ofLp := by
  have hAx : A *ᵥ x.ofLp = 0 := mem_equilibriumSubspace_iff.mp hx
  by_cases ht : 0 ≤ t
  · have hode := Matrix.eq_exp_smul_mulVec_of_hasDerivAt_zero (A := A) (x := fun _ ↦ x.ofLp)
      ht continuousOn_const
      (fun s _ ↦ (hasDerivAt_const s x.ofLp).congr_deriv hAx.symm) t ⟨ht, le_rfl⟩
    simpa using hode.symm
  · push Not at ht
    have hneg : (-A) *ᵥ x.ofLp = 0 := by rw [Matrix.neg_mulVec, hAx, neg_zero]
    have hode := Matrix.eq_exp_smul_mulVec_of_hasDerivAt_zero (A := -A) (x := fun _ ↦ x.ofLp)
      (neg_nonneg.mpr ht.le) continuousOn_const
      (fun s _ ↦ (hasDerivAt_const s x.ofLp).congr_deriv hneg.symm)
      (-t) ⟨neg_nonneg.mpr ht.le, le_rfl⟩
    simpa [smul_neg, neg_smul] using hode.symm

/-! ### Probability measures with finite second moment and equilibrium measures -/

/-- A Borel measure $\mu$ on $\mathbb{R}^d$ lies in $\mathcal{P}_2(\mathbb{R}^d)$ if it is a
probability measure with finite second moment. -/
def IsP2Measure {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 2 μ

/-- Defining conjunction for `IsP2Measure`. -/
theorem isP2Measure_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsP2Measure μ = (IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 2 μ) := rfl

/-- Characterization of `IsP2Measure` in terms of `IsProbabilityMeasure` and
`TauCeti.HasFiniteMoment 2`. -/
@[simp, grind =]
theorem isP2Measure_iff {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} :
    IsP2Measure μ ↔ IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 2 μ := Iff.rfl

/-- Equivalence between `IsP2Measure μ` and finiteness of the second-moment integral
$\int_{\mathbb{R}^d} \|x\|_2^2\,d\mu(x) < \infty$ for a probability measure $\mu$. -/
theorem isP2Measure_iff_integrable_norm_sq {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} :
    IsP2Measure μ ↔
      IsProbabilityMeasure μ ∧ Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) μ := by
  refine and_congr_right fun hprob ↦ ?_
  let _ : IsProbabilityMeasure μ := hprob
  rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := 0)
    measurable_edist_right.aestronglyMeasurable]
  have hcongr : MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ edist (0 : EuclideanSpace ℝ (Fin d)) y)
      2 μ ↔ MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ :=
    memLp_congr_eNorm measurable_edist_right.aestronglyMeasurable aestronglyMeasurable_id
      (.of_forall fun y ↦ by simp [eDist_eq_eNorm_sub])
  rw [hcongr, memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id]
  rfl

/-- Pushforward measure $T_\#\mu$ of $\mu$ along a map $T : X \to Y$. -/
noncomputable def pushforwardMeasure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (T : X → Y) (μ : Measure X) : Measure Y :=
  μ.map T

/-- Defining formula for `pushforwardMeasure`. -/
theorem pushforwardMeasure_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (T : X → Y) (μ : Measure X) :
    pushforwardMeasure T μ = μ.map T := rfl

/-- Evaluation of the pushforward measure $(T_\#\mu)(\Omega) = \mu(T^{-1}(\Omega))$ on measurable
sets $\Omega$ for measurable $T$. -/
@[simp, grind =]
theorem pushforwardMeasure_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {T : X → Y} (hT : Measurable T) (μ : Measure X) {Ω : Set Y} (hΩ : MeasurableSet Ω) :
    pushforwardMeasure T μ Ω = μ (T ⁻¹' Ω) :=
  Measure.map_apply hT hΩ

/-- Evaluation of the pushforward measure $(T_\#\mu)(\Omega) = \mu(T^{-1}(\Omega))$ for
$\mu$-almost everywhere measurable $T$. -/
theorem pushforwardMeasure_apply_of_aemeasurable {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {T : X → Y} {μ : Measure X} (hT : AEMeasurable T μ) {Ω : Set Y}
    (hΩ : MeasurableSet Ω) :
    pushforwardMeasure T μ Ω = μ (T ⁻¹' Ω) :=
  Measure.map_apply_of_aemeasurable hT hΩ

/-- Neighborhood characterization of the support of a measure: $x \in \mathrm{supp}\,\mu$ iff
every neighborhood $U$ of $x$ has strictly positive $\mu$-measure. -/
theorem mem_measure_support_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (x : X) :
    x ∈ μ.support ↔ ∀ U ∈ 𝓝 x, 0 < μ U :=
  Measure.mem_support_iff_forall x

/-- A measure $\mu$ on $\mathbb{R}^d$ is an equilibrium measure
($\mu \in \mathcal{P}_2^{\mathrm{eq}}(\mathbb{R}^d)$) for $A$ if
$\mu \in \mathcal{P}_2(\mathbb{R}^d)$ and $\mathrm{supp}\,\mu \subseteq E$. -/
def IsEquilibriumMeasure {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsP2Measure μ ∧ μ.support ⊆ (equilibriumSubspace A : Set (EuclideanSpace ℝ (Fin d)))

/-- Defining conjunction for `IsEquilibriumMeasure`. -/
theorem isEquilibriumMeasure_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsEquilibriumMeasure A μ =
      (IsP2Measure μ ∧ μ.support ⊆ (equilibriumSubspace A : Set (EuclideanSpace ℝ (Fin d)))) :=
  rfl

/-- Unfolding equivalence for `IsEquilibriumMeasure`. -/
@[simp, grind =]
theorem isEquilibriumMeasure_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} :
    IsEquilibriumMeasure A μ ↔
      IsP2Measure μ ∧ μ.support ⊆ (equilibriumSubspace A : Set (EuclideanSpace ℝ (Fin d))) :=
  Iff.rfl

/-- Almost every point under an equilibrium measure $\mu$ lies in `equilibriumSubspace A`. -/
theorem ae_mem_equilibriumSubspace_of_isEquilibriumMeasure {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsEquilibriumMeasure A μ) :
    ∀ᵐ x ∂μ, x ∈ equilibriumSubspace A := by
  filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
  exact hμ.2 hx

/-- Whenever $A \ne 0$, the equilibrium subspace $E = \ker A$ is a proper subspace of
$\mathbb{R}^d$, so every equilibrium measure $\mu \in \mathcal{P}_2^{\mathrm{eq}}(\mathbb{R}^d)$
is mutually singular with respect to Lebesgue measure `volume`. -/
theorem mutuallySingular_volume_of_isEquilibriumMeasure {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hA : A ≠ 0) (hμ : IsEquilibriumMeasure A μ) :
    μ ⟂ₘ (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hne_top : equilibriumSubspace A ≠ ⊤ := by
    intro htop
    apply hA
    apply Matrix.toEuclideanLin.injective
    rw [map_zero]
    ext x i
    have hx : x ∈ equilibriumSubspace A := htop ▸ Submodule.mem_top
    have hker : Matrix.toEuclideanLin A x = 0 := hx
    simp [hker]
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (equilibriumSubspace A : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
    Measure.addHaar_submodule volume (equilibriumSubspace A) hne_top
  have hcompl : μ (equilibriumSubspace A : Set (EuclideanSpace ℝ (Fin d)))ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hμ.2) Measure.measure_compl_support
  exact Measure.MutuallySingular.mk hcompl hvol (fun x _ ↦ by simp)

/-! ### LTI admissible trajectories, Duhamel formula, controllability, and optimal control cost -/

/-- A trajectory-control pair $(\gamma, u)$ is admissible between $x$ and $y$ on $[0, 1]$ for the
LTI system $(A, B)$ if $\gamma \in AC([0, 1]; \mathbb{R}^d)$, $u \in L^2((0, 1]; \mathbb{R}^m)$,
$\dot{\gamma}(t) = A \gamma(t) + B u(t)$ at almost every $t \in (0, 1)$, $\gamma(0) = x$, and
$\gamma(1) = y$. -/
def IsAdmissiblePair {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (γ : ℝ → EuclideanSpace ℝ (Fin d))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  AbsolutelyContinuousOnInterval γ 0 1 ∧
    MemLp u 2 (volume.restrict (Ioc 0 1)) ∧
    (∀ᵐ t, t ∈ Ioo 0 1 → HasDerivAt γ (matApply A (γ t) + matApply B (u t)) t) ∧
    γ 0 = x ∧ γ 1 = y

/-- Defining conjunction for `IsAdmissiblePair`. -/
theorem isAdmissiblePair_def {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ) (x y : EuclideanSpace ℝ (Fin d))
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsAdmissiblePair A B x y γ u =
      (AbsolutelyContinuousOnInterval γ 0 1 ∧
        MemLp u 2 (volume.restrict (Ioc 0 1)) ∧
        (∀ᵐ t, t ∈ Ioo 0 1 → HasDerivAt γ (matApply A (γ t) + matApply B (u t)) t) ∧
        γ 0 = x ∧ γ 1 = y) := rfl

/-- Unfolding equivalence for `IsAdmissiblePair`. -/
@[simp, grind =]
theorem isAdmissiblePair_iff {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {B : Matrix (Fin d) (Fin m) ℝ} {x y : EuclideanSpace ℝ (Fin d)}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {u : ℝ → EuclideanSpace ℝ (Fin m)} :
    IsAdmissiblePair A B x y γ u ↔
      AbsolutelyContinuousOnInterval γ 0 1 ∧
        MemLp u 2 (volume.restrict (Ioc 0 1)) ∧
        (∀ᵐ t, t ∈ Ioo 0 1 → HasDerivAt γ (matApply A (γ t) + matApply B (u t)) t) ∧
        γ 0 = x ∧ γ 1 = y := Iff.rfl

/-- Duhamel variation-of-constants state trajectory in $\mathbb{R}^d$ starting at $x$ at $t = 0$
under input $u$:
$\gamma(t) = e^{t A} x + \int_0^t e^{(t - s) A} B u(s)\,ds$. -/
noncomputable def duhamelTrajectory {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Matrix.linearVariationOfConstants A (fun s ↦ B *ᵥ (u s).ofLp) 0 x.ofLp t)

/-- Defining formula for `duhamelTrajectory`. -/
theorem duhamelTrajectory_def {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    duhamelTrajectory A B x u t =
      WithLp.toLp 2 (Matrix.linearVariationOfConstants A (fun s ↦ B *ᵥ (u s).ofLp) 0 x.ofLp t) :=
  rfl

/-- Coordinate expansion of `duhamelTrajectory` as an explicit matrix-exponential convolution. -/
theorem ofLp_duhamelTrajectory {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    (duhamelTrajectory A B x u t).ofLp =
      NormedSpace.exp (t • A) *ᵥ x.ofLp +
        ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ (u s).ofLp) := by
  simp [duhamelTrajectory, Matrix.linearVariationOfConstants_def]

/-- At initial time $t = 0$, `duhamelTrajectory A B x u 0 = x`. -/
@[simp, grind =]
theorem duhamelTrajectory_zero {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    duhamelTrajectory A B x u 0 = x := by
  ext i
  simp [duhamelTrajectory]

private lemma intervalIntegrable_bu_of_memLp {d m : ℕ} (B : Matrix (Fin d) (Fin m) ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : MemLp u 2 (volume.restrict (Ioc 0 1))) :
    IntervalIntegrable (fun s ↦ B *ᵥ (u s).ofLp) volume 0 1 := by
  have hu1 : IntegrableOn u (Ioc 0 1) volume := hu.integrable one_le_two
  have hu_int : IntervalIntegrable u volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hu1
  let φ : EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin d → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearMap.comp (matApply B)
  exact ⟨φ.integrable_comp hu_int.1, φ.integrable_comp hu_int.2⟩

/-- Forward variation-of-constants theorem: every admissible trajectory $\gamma$ coincides on
$[0, 1]$ with `duhamelTrajectory A B x u`. -/
theorem eq_duhamelTrajectory_of_isAdmissiblePair {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {B : Matrix (Fin d) (Fin m) ℝ} {x y : EuclideanSpace ℝ (Fin d)}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hadm : IsAdmissiblePair A B x y γ u) :
    ∀ t ∈ Icc (0 : ℝ) 1, γ t = duhamelTrajectory A B x u t := by
  rcases hadm with ⟨hγ_ac, hu_lp, hderiv, hγ0, _⟩
  have hf_int : IntervalIntegrable (fun s ↦ B *ᵥ (u s).ofLp) volume 0 1 :=
    intervalIntegrable_bu_of_memLp B hu_lp
  let ofLpCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearMap
  have hx_cont : ContinuousOn (fun s ↦ (γ s).ofLp) (Icc 0 1) := by
    have hcomp := ofLpCLM.continuous.comp_continuousOn hγ_ac.continuousOn
    rwa [uIcc_of_le (zero_le_one' ℝ)] at hcomp
  have hint_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      (γ t).ofLp = (γ 0).ofLp + ∫ s in (0 : ℝ)..t, (A *ᵥ (γ s).ofLp + B *ᵥ (u s).ofLp) := by
    intro t ht
    have hsub : uIcc 0 t ⊆ uIcc 0 1 :=
      uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le (zero_le_one' ℝ)])
    have hγt_ac : AbsolutelyContinuousOnInterval γ 0 t := hγ_ac.mono hsub
    have hVt : ∀ᵐ s, s ∈ uIoc 0 t → HasDerivAt γ (matApply A (γ s) + matApply B (u s)) s := by
      have ht_ne : ∀ᵐ s : ℝ, s ≠ t := by simp [ae_iff, measure_singleton]
      filter_upwards [hderiv, ht_ne] with s hs hs_ne hmem
      rw [uIoc_of_le ht.1] at hmem
      exact hs ⟨hmem.1, lt_of_le_of_ne hmem.2 hs_ne |>.trans_le ht.2⟩
    have hftc := hγt_ac.integral_eq_sub_of_ae_hasDerivAt hVt
    have hcomm := ofLpCLM.intervalIntegral_comp_comm
      (hγt_ac.intervalIntegrable_of_ae_hasDerivAt hVt)
    have hcoord : ∫ s in (0 : ℝ)..t, (A *ᵥ (γ s).ofLp + B *ᵥ (u s).ofLp) =
        (γ t).ofLp - (γ 0).ofLp := by
      calc
        ∫ s in (0 : ℝ)..t, (A *ᵥ (γ s).ofLp + B *ᵥ (u s).ofLp) =
            ∫ s in (0 : ℝ)..t, ofLpCLM (matApply A (γ s) + matApply B (u s)) := rfl
        _ = ofLpCLM (∫ s in (0 : ℝ)..t, (matApply A (γ s) + matApply B (u s))) := hcomm
        _ = (γ t).ofLp - (γ 0).ofLp := by rw [hftc, map_sub]; rfl
    rw [hcoord, add_sub_cancel]
  have hunique := Matrix.eq_linearVariationOfConstants_of_integralEq
    (A := A) (f := fun s ↦ B *ᵥ (u s).ofLp) (x := fun s ↦ (γ s).ofLp)
    zero_le_one hx_cont hf_int hint_eq
  intro t ht
  apply WithLp.ofLp_injective 2
  rw [hunique t ht, hγ0]
  rfl

/-- Explicit Duhamel coordinate formula along any admissible pair $(\gamma, u)$. -/
theorem duhamel_of_isAdmissiblePair {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {B : Matrix (Fin d) (Fin m) ℝ} {x y : EuclideanSpace ℝ (Fin d)}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hadm : IsAdmissiblePair A B x y γ u) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (γ t).ofLp =
      NormedSpace.exp (t • A) *ᵥ x.ofLp +
        ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ (u s).ofLp) := by
  rw [eq_duhamelTrajectory_of_isAdmissiblePair hadm t ht, ofLp_duhamelTrajectory]

/-- Endpoint Duhamel identity at $t = 1$ for an admissible pair steering $x$ to $y$:
$y = e^A x + \int_0^1 e^{(1 - s) A} B u(s)\,ds$. -/
theorem endpoint_eq_of_isAdmissiblePair {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {B : Matrix (Fin d) (Fin m) ℝ} {x y : EuclideanSpace ℝ (Fin d)}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hadm : IsAdmissiblePair A B x y γ u) :
    y.ofLp =
      NormedSpace.exp A *ᵥ x.ofLp +
        ∫ s in (0 : ℝ)..1, NormedSpace.exp ((1 - s) • A) *ᵥ (B *ᵥ (u s).ofLp) := by
  have h1 := duhamel_of_isAdmissiblePair hadm (right_mem_Icc.mpr zero_le_one)
  simpa [hadm.2.2.2.2, one_smul] using h1

/-- For $u \in L^2((0, 1]; \mathbb{R}^m)$, `duhamelTrajectory A B x u` is absolutely continuous on
$[0, 1]$. -/
theorem absolutelyContinuousOnInterval_duhamelTrajectory {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu : MemLp u 2 (volume.restrict (Ioc 0 1))) :
    AbsolutelyContinuousOnInterval (duhamelTrajectory A B x u) 0 1 := by
  set f : ℝ → Fin d → ℝ := fun s ↦ B *ᵥ (u s).ofLp
  have hf : IntervalIntegrable f volume 0 1 := intervalIntegrable_bu_of_memLp B hu
  set z : ℝ → Fin d → ℝ := Matrix.linearVariationOfConstants A f 0 x.ofLp
  have hz_cont : ContinuousOn z (Icc 0 1) :=
    Matrix.continuousOn_linearVariationOfConstants A x.ofLp zero_le_one hf
  have hAz_int : IntervalIntegrable (fun s ↦ A *ᵥ z s) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact A.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn hz_cont
  let toLpCLM : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearMap
  have hV_int : IntervalIntegrable (fun s ↦ toLpCLM (A *ᵥ z s + f s)) volume 0 1 :=
    ⟨toLpCLM.integrable_comp (hAz_int.add hf).1, toLpCLM.integrable_comp (hAz_int.add hf).2⟩
  have hbase : (0 : ℝ) ∈ uIcc (0 : ℝ) 1 := left_mem_uIcc
  have hprim_ac : AbsolutelyContinuousOnInterval
      (fun t ↦ x + ∫ s in (0 : ℝ)..t, toLpCLM (A *ᵥ z s + f s)) 0 1 :=
    ((LipschitzWith.const x).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hV_int.absolutelyContinuousOnInterval_intervalIntegral' hbase)
  refine hprim_ac.congr ?_
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  have hsub : uIcc 0 t ⊆ uIcc 0 1 :=
    uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le zero_le_one])
  have hcomm := toLpCLM.intervalIntegral_comp_comm ((hAz_int.add hf).mono_set hsub)
  have hz_eq : z t = x.ofLp + ∫ s in (0 : ℝ)..t, (A *ᵥ z s + f s) :=
    Matrix.integralEq_linearVariationOfConstants A x.ofLp zero_le_one hf t ht
  change x + ∫ s in (0 : ℝ)..t, toLpCLM (A *ᵥ z s + f s) = toLpCLM (z t)
  rw [hz_eq, map_add, ← hcomm]
  rfl

/-- For $u \in L^2((0, 1]; \mathbb{R}^m)$, `duhamelTrajectory A B x u` satisfies the LTI
differential equation $\dot\gamma(t) = A \gamma(t) + B u(t)$ at almost every $t \in (0, 1)$. -/
theorem ae_hasDerivAt_duhamelTrajectory {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d))
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : MemLp u 2 (volume.restrict (Ioc 0 1))) :
    ∀ᵐ t, t ∈ Ioo 0 1 →
      HasDerivAt (duhamelTrajectory A B x u)
        (matApply A (duhamelTrajectory A B x u t) + matApply B (u t)) t := by
  set f : ℝ → Fin d → ℝ := fun s ↦ B *ᵥ (u s).ofLp
  have hf : IntervalIntegrable f volume 0 1 := intervalIntegrable_bu_of_memLp B hu
  set z : ℝ → Fin d → ℝ := Matrix.linearVariationOfConstants A f 0 x.ofLp
  have hz_cont : ContinuousOn z (Icc 0 1) :=
    Matrix.continuousOn_linearVariationOfConstants A x.ofLp zero_le_one hf
  have hAz_int : IntervalIntegrable (fun s ↦ A *ᵥ z s) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact A.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn hz_cont
  let toLpCLM : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearMap
  have hV_int : IntervalIntegrable (fun s ↦ toLpCLM (A *ᵥ z s + f s)) volume 0 1 :=
    ⟨toLpCLM.integrable_comp (hAz_int.add hf).1, toLpCLM.integrable_comp (hAz_int.add hf).2⟩
  filter_upwards [hV_int.ae_hasDerivAt_integral] with t ht ht_mem
  have ht_uIcc : t ∈ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]
    exact Ioo_subset_Icc_self ht_mem
  have hd_prim : HasDerivAt (fun r ↦ x + ∫ s in (0 : ℝ)..r, toLpCLM (A *ᵥ z s + f s))
      (toLpCLM (A *ᵥ z t + f t)) t :=
    ((hasDerivAt_const t x).add (ht ht_uIcc 0 left_mem_uIcc)).congr_deriv (zero_add _)
  have heq_nhds : duhamelTrajectory A B x u =ᶠ[𝓝 t]
      fun r ↦ x + ∫ s in (0 : ℝ)..r, toLpCLM (A *ᵥ z s + f s) := by
    filter_upwards [Ioo_mem_nhds ht_mem.1 ht_mem.2] with r hr
    have hr_Icc : r ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hr
    have hsub : uIcc 0 r ⊆ uIcc 0 1 :=
      uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le zero_le_one])
    have hcomm := toLpCLM.intervalIntegral_comp_comm ((hAz_int.add hf).mono_set hsub)
    have hz_eq : z r = x.ofLp + ∫ s in (0 : ℝ)..r, (A *ᵥ z s + f s) :=
      Matrix.integralEq_linearVariationOfConstants A x.ofLp zero_le_one hf r hr_Icc
    change toLpCLM (z r) = x + ∫ s in (0 : ℝ)..r, toLpCLM (A *ᵥ z s + f s)
    rw [hz_eq, map_add, hcomm]
    rfl
  refine (hd_prim.congr_of_eventuallyEq heq_nhds).congr_deriv ?_
  ext i
  simp [toLpCLM, duhamelTrajectory, z, f]

/-- Converse variation-of-constants theorem: for any $u \in L^2((0, 1]; \mathbb{R}^m)$ whose
Duhamel trajectory reaches $y$ at $t = 1$, `(duhamelTrajectory A B x u, u)` is an admissible
pair. -/
theorem isAdmissiblePair_duhamelTrajectory {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ) (x y : EuclideanSpace ℝ (Fin d))
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu : MemLp u 2 (volume.restrict (Ioc 0 1)))
    (hy : duhamelTrajectory A B x u 1 = y) :
    IsAdmissiblePair A B x y (duhamelTrajectory A B x u) u :=
  ⟨absolutelyContinuousOnInterval_duhamelTrajectory A B x hu, hu,
    ae_hasDerivAt_duhamelTrajectory A B x hu, duhamelTrajectory_zero A B x u, hy⟩

/-- Full Duhamel characterization of `IsAdmissiblePair`: $(\gamma, u)$ is admissible between $x$
and $y$ iff $u \in L^2((0, 1]; \mathbb{R}^m)$, $\gamma$ coincides with `duhamelTrajectory A B x u`
on $[0, 1]$, and `duhamelTrajectory A B x u 1 = y`. -/
theorem isAdmissiblePair_iff_duhamel {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {B : Matrix (Fin d) (Fin m) ℝ} {x y : EuclideanSpace ℝ (Fin d)}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {u : ℝ → EuclideanSpace ℝ (Fin m)} :
    IsAdmissiblePair A B x y γ u ↔
      MemLp u 2 (volume.restrict (Ioc 0 1)) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, γ t = duhamelTrajectory A B x u t) ∧
        duhamelTrajectory A B x u 1 = y := by
  constructor
  · intro hadm
    have heq := eq_duhamelTrajectory_of_isAdmissiblePair hadm
    refine ⟨hadm.2.1, heq, ?_⟩
    rw [← heq 1 (right_mem_Icc.mpr zero_le_one), hadm.2.2.2.2]
  · rintro ⟨hu, heq, hy⟩
    have hadm_duh := isAdmissiblePair_duhamelTrajectory A B x y hu hy
    have hγ_ac : AbsolutelyContinuousOnInterval γ 0 1 := by
      refine hadm_duh.1.congr ?_
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      exact (heq t ht).symm
    have hγ_deriv : ∀ᵐ t, t ∈ Ioo 0 1 →
        HasDerivAt γ (matApply A (γ t) + matApply B (u t)) t := by
      filter_upwards [hadm_duh.2.2.1] with t ht ht_mem
      have hev : γ =ᶠ[𝓝 t] duhamelTrajectory A B x u := by
        filter_upwards [Ioo_mem_nhds ht_mem.1 ht_mem.2] with s hs
        exact heq s (Ioo_subset_Icc_self hs)
      rw [heq t (Ioo_subset_Icc_self ht_mem)]
      exact (ht ht_mem).congr_of_eventuallyEq hev
    exact ⟨hγ_ac, hu, hγ_deriv,
      (heq 0 (left_mem_Icc.mpr zero_le_one)).trans (duhamelTrajectory_zero A B x u),
      (heq 1 (right_mem_Icc.mpr zero_le_one)).trans hy⟩

/-- Continuous Gramian steering control on $[0, 1]$ transferring $x$ to $y$ for a controllable
system $(A, B)$:
$u(t) = B^\top e^{-t A^\top} W_c(A, B; 0, 1)^{-1} (e^{-A} y - x)$. -/
noncomputable def continuousGramianControl {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ) (x y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  let W := Matrix.weightedControllabilityGramian A B (fun _ ↦ 1) 0 1
  let η := W⁻¹ *ᵥ (NormedSpace.exp ((-1 : ℝ) • A) *ᵥ y.ofLp - x.ofLp)
  WithLp.toLp 2 (Bᵀ *ᵥ (NormedSpace.exp ((-t) • Aᵀ) *ᵥ η))

private lemma continuous_exp_neg_smul {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    Continuous fun t : ℝ ↦ NormedSpace.exp ((-t) • M) :=
  (continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_exp_smul_const M s).continuousAt).comp
    continuous_neg

/-- The Gramian steering control `continuousGramianControl A B x y` is continuous on
$\mathbb{R}$. -/
theorem continuous_continuousGramianControl {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    Continuous (continuousGramianControl A B x y) := by
  let W := Matrix.weightedControllabilityGramian A B (fun _ ↦ 1) 0 1
  let η := W⁻¹ *ᵥ (NormedSpace.exp ((-1 : ℝ) • A) *ᵥ y.ofLp - x.ofLp)
  let toLpCLM : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearMap
  have hexp_cont : Continuous fun t : ℝ ↦ NormedSpace.exp ((-t) • Aᵀ) *ᵥ η :=
    continuous_iff_continuousAt.mpr fun t ↦
      ((Matrix.hasDerivAt_exp_smul_mulVec Aᵀ η (-t)).scomp t (hasDerivAt_neg t)).continuousAt
  exact toLpCLM.continuous.comp (Bᵀ.mulVecLin.toContinuousLinearMap.continuous.comp hexp_cont)

/-- Under Kalman controllability of $(A, B)$, `continuousGramianControl A B x y` steers $x$ to $y$
along a continuous trajectory on $[0, 1]$. -/
theorem isAdmissiblePair_continuousGramianControl_of_isControllable {d m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) (x y : EuclideanSpace ℝ (Fin d)) :
    IsAdmissiblePair A B x y
      (duhamelTrajectory A B x (continuousGramianControl A B x y))
      (continuousGramianControl A B x y) := by
  set u := continuousGramianControl A B x y
  have hu_cont : Continuous u := continuous_continuousGramianControl A B x y
  have hu_lp : MemLp u 2 (volume.restrict (Ioc 0 1)) :=
    hu_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self 2
  refine isAdmissiblePair_duhamelTrajectory A B x y hu_lp ?_
  set W := Matrix.weightedControllabilityGramian A B (fun _ ↦ 1) 0 1
  have hW_unit : IsUnit W :=
    Matrix.isUnit_weightedControllabilityGramian_of_isControllable hctrl zero_lt_one
      continuousOn_const (fun _ _ ↦ zero_le_one) ⟨1 / 2, by norm_num, zero_lt_one⟩
  set δ := NormedSpace.exp ((-1 : ℝ) • A) *ᵥ y.ofLp - x.ofLp
  set η := W⁻¹ *ᵥ δ
  have hWη : W *ᵥ η = δ := by
    have hdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW_unit
    calc
      W *ᵥ η = (W * W⁻¹) *ᵥ δ := Matrix.mulVec_mulVec δ W W⁻¹
      _ = δ := by rw [Matrix.mul_nonsing_inv W hdet, Matrix.one_mulVec]
  let mulη : Matrix (Fin d) (Fin d) ℝ →L[ℝ] (Fin d → ℝ) :=
    (LinearMap.mk₂ ℝ (fun (M : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ) ↦ M *ᵥ w)
      (fun _ _ _ ↦ Matrix.add_mulVec _ _ _) (fun _ _ _ ↦ Matrix.smul_mulVec _ _ _)
      (fun _ _ _ ↦ Matrix.mulVec_add _ _ _) (fun _ _ _ ↦ Matrix.mulVec_smul _ _ _)).flip η
      |>.toContinuousLinearMap
  have hmat_cont : Continuous fun s : ℝ ↦
      NormedSpace.exp ((-s) • A) * B * Bᵀ * NormedSpace.exp ((-s) • Aᵀ) := by
    have hBB : Continuous fun s : ℝ ↦
        NormedSpace.exp ((-s) • A) * (B * Bᵀ) * NormedSpace.exp ((-s) • Aᵀ) :=
      ((continuous_exp_neg_smul A).mul (continuous_const (y := B * Bᵀ))).mul
        (continuous_exp_neg_smul Aᵀ)
    simpa only [Matrix.mul_assoc] using hBB
  have hgram_int : IntervalIntegrable
      (fun s : ℝ ↦ (1 : ℝ) • (NormedSpace.exp ((-s) • A) * B * Bᵀ * NormedSpace.exp ((-s) • Aᵀ)))
      volume 0 1 :=
    ((continuous_const (y := (1 : ℝ))).smul hmat_cont).intervalIntegrable 0 1
  have hWη_int : (∫ s in (0 : ℝ)..1,
      NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ (u s).ofLp)) = W *ᵥ η := by
    have hcomm := mulη.intervalIntegral_comp_comm hgram_int
    calc
      (∫ s in (0 : ℝ)..1, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ (u s).ofLp)) =
          ∫ s in (0 : ℝ)..1, mulη ((1 : ℝ) •
            (NormedSpace.exp ((-s) • A) * B * Bᵀ * NormedSpace.exp ((-s) • Aᵀ))) := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        change NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ (Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ η))) =
          ((1 : ℝ) • (NormedSpace.exp ((-s) • A) * B * Bᵀ * NormedSpace.exp ((-s) • Aᵀ))) *ᵥ η
        simp only [one_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = mulη W := hcomm
      _ = W *ᵥ η := rfl
  have hexp_sub : ∀ s : ℝ, NormedSpace.exp ((1 - s) • A) =
      NormedSpace.exp A * NormedSpace.exp ((-s) • A) := fun s ↦ by
    rw [sub_eq_add_neg, add_smul, one_smul]
    exact Matrix.exp_add_of_commute A ((-s) • A) ((Commute.refl A).smul_right (-s))
  have hexp_inv : NormedSpace.exp A * NormedSpace.exp ((-1 : ℝ) • A) = 1 := by
    have h := hexp_sub 1
    simpa [sub_self, zero_smul, NormedSpace.exp_zero] using h.symm
  have hg_int : IntervalIntegrable
      (fun s : ℝ ↦ NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ (u s).ofLp)) volume 0 1 := by
    have heq : (fun s : ℝ ↦ NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ (u s).ofLp)) =
        fun s : ℝ ↦ mulη (NormedSpace.exp ((-s) • A) * B * Bᵀ * NormedSpace.exp ((-s) • Aᵀ)) := by
      ext s i
      change (NormedSpace.exp ((-s) • A) *ᵥ
        (B *ᵥ (Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ η)))) i = _
      simp only [mulη, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rfl
    rw [heq]
    exact (mulη.continuous.comp hmat_cont).intervalIntegrable 0 1
  apply WithLp.ofLp_injective 2
  rw [ofLp_duhamelTrajectory, one_smul]
  have hpull : (∫ s in (0 : ℝ)..1, NormedSpace.exp ((1 - s) • A) *ᵥ (B *ᵥ (u s).ofLp)) =
      NormedSpace.exp A *ᵥ ∫ s in (0 : ℝ)..1, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ (u s).ofLp) := by
    have hcomm := (NormedSpace.exp A).mulVecLin.toContinuousLinearMap.intervalIntegral_comp_comm
      hg_int
    calc
      (∫ s in (0 : ℝ)..1, NormedSpace.exp ((1 - s) • A) *ᵥ (B *ᵥ (u s).ofLp)) =
          ∫ s in (0 : ℝ)..1, (NormedSpace.exp A).mulVecLin.toContinuousLinearMap
            (NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ (u s).ofLp)) := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        change NormedSpace.exp ((1 - s) • A) *ᵥ (B *ᵥ (u s).ofLp) =
          NormedSpace.exp A *ᵥ (NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ (u s).ofLp))
        rw [hexp_sub s]
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = NormedSpace.exp A *ᵥ
          ∫ s in (0 : ℝ)..1, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ (u s).ofLp) := hcomm
  rw [hpull, hWη_int, hWη, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hexp_inv, Matrix.one_mulVec,
    add_sub_cancel]

/-- Controllability guarantees feasibility of the LTI endpoint problem for every pair of states
$x, y \in \mathbb{R}^d$. -/
theorem exists_isAdmissiblePair_of_isControllable {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {B : Matrix (Fin d) (Fin m) ℝ} (hctrl : Matrix.IsControllable A B)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ∃ γ u, IsAdmissiblePair A B x y γ u :=
  ⟨_, _, isAdmissiblePair_continuousGramianControl_of_isControllable hctrl x y⟩

/-- Running-cost functional $\int_0^1 L(\gamma(t), u(t))\,dt$ integrated over $(0, 1]$. -/
noncomputable def trajectoryCost {d m : ℕ}
    (L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (u : ℝ → EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ t in Ioc (0 : ℝ) 1, L (γ t, u t)

/-- Defining integral formula for `trajectoryCost`. -/
theorem trajectoryCost_def {d m : ℕ}
    (L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    trajectoryCost L γ u = ∫ t in Ioc (0 : ℝ) 1, L (γ t, u t) := rfl

/-- Equivalent interval-integral representation $\int_0^1 L(\gamma(t), u(t))\,dt$ of
`trajectoryCost`. -/
theorem trajectoryCost_eq_intervalIntegral {d m : ℕ}
    (L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    trajectoryCost L γ u = ∫ t in (0 : ℝ)..1, L (γ t, u t) := by
  rw [trajectoryCost_def, intervalIntegral.integral_of_le zero_le_one]

/-- Point-to-point optimal control cost $c(x, y) = \inf_{(\gamma, u)} \int_0^1 L(\gamma(t), u(t))
\,dt$ over admissible pairs with integrable running cost (guarding against Bochner's `∫ = 0`
totalization on non-integrable $+∞$-cost controls). -/
noncomputable def optimalControlCost {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ)
    (L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf {J : ℝ | ∃ γ u, IsAdmissiblePair A B x y γ u ∧
    IntegrableOn (fun t ↦ L (γ t, u t)) (Ioc 0 1) volume ∧ trajectoryCost L γ u = J}

/-- Defining infimum formula for `optimalControlCost`. -/
theorem optimalControlCost_def {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ)
    (L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    optimalControlCost A B L x y =
      sInf {J : ℝ | ∃ γ u, IsAdmissiblePair A B x y γ u ∧
        IntegrableOn (fun t ↦ L (γ t, u t)) (Ioc 0 1) volume ∧ trajectoryCost L γ u = J} := rfl

/-- A pair $(\gamma, u)$ is an optimal control pair for $(A, B, L)$ between $x$ and $y$ if it is
admissible, has integrable running cost on $(0, 1]$, and achieves the minimum `trajectoryCost`
among all admissible pairs with integrable running cost. -/
def IsOptimalControlPair {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ)
    (L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d))
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (u : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  IsAdmissiblePair A B x y γ u ∧
    IntegrableOn (fun t ↦ L (γ t, u t)) (Ioc 0 1) volume ∧
    ∀ γ' u', IsAdmissiblePair A B x y γ' u' →
      IntegrableOn (fun t ↦ L (γ' t, u' t)) (Ioc 0 1) volume →
      trajectoryCost L γ u ≤ trajectoryCost L γ' u'

/-- Defining conjunction for `IsOptimalControlPair`. -/
theorem isOptimalControlPair_def {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ)
    (L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d))
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsOptimalControlPair A B L x y γ u =
      (IsAdmissiblePair A B x y γ u ∧
        IntegrableOn (fun t ↦ L (γ t, u t)) (Ioc 0 1) volume ∧
        ∀ γ' u', IsAdmissiblePair A B x y γ' u' →
          IntegrableOn (fun t ↦ L (γ' t, u' t)) (Ioc 0 1) volume →
          trajectoryCost L γ u ≤ trajectoryCost L γ' u') := rfl

/-- Unfolding equivalence for `IsOptimalControlPair`. -/
@[simp, grind =]
theorem isOptimalControlPair_iff {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {B : Matrix (Fin d) (Fin m) ℝ}
    {L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → ℝ}
    {x y : EuclideanSpace ℝ (Fin d)}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {u : ℝ → EuclideanSpace ℝ (Fin m)} :
    IsOptimalControlPair A B L x y γ u ↔
      IsAdmissiblePair A B x y γ u ∧
        IntegrableOn (fun t ↦ L (γ t, u t)) (Ioc 0 1) volume ∧
        ∀ γ' u', IsAdmissiblePair A B x y γ' u' →
          IntegrableOn (fun t ↦ L (γ' t, u' t)) (Ioc 0 1) volume →
          trajectoryCost L γ u ≤ trajectoryCost L γ' u' := Iff.rfl

/-- Every optimal control pair attains the infimum value `optimalControlCost A B L x y`. -/
theorem optimalControlCost_eq_of_isOptimalControlPair {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {B : Matrix (Fin d) (Fin m) ℝ}
    {L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → ℝ}
    {x y : EuclideanSpace ℝ (Fin d)}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hopt : IsOptimalControlPair A B L x y γ u) :
    optimalControlCost A B L x y = trajectoryCost L γ u := by
  rcases hopt with ⟨hadm, hint, hmin⟩
  have hleast : IsLeast {J : ℝ | ∃ γ' u', IsAdmissiblePair A B x y γ' u' ∧
      IntegrableOn (fun t ↦ L (γ' t, u' t)) (Ioc 0 1) volume ∧ trajectoryCost L γ' u' = J}
      (trajectoryCost L γ u) := by
    refine ⟨⟨γ, u, hadm, hint, rfl⟩, ?_⟩
    rintro J ⟨γ', u', hadm', hint', rfl⟩
    exact hmin γ' u' hadm' hint'
  exact hleast.csInf_eq

/-! ### Running cost regularity and convexity assumption -/

/-- Running cost assumption for LTI optimal transport over equilibrium measures:
1. Quadratic lower bound $L(\gamma, u) \ge \theta \|u\|_2^2$ for some $\theta \in \mathbb{R}$;
2. Joint convexity of $L$ with uniform strong convexity $\lambda > 0$ in the control variable $u$;
3. State dependence purely through the orthogonal complement $P_E^\perp \gamma$ of the equilibrium
   subspace. -/
def SatisfiesRunningCostAssumption {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  (∃ θ : ℝ, ∀ γ u, θ * ‖u‖ ^ 2 ≤ L (γ, u)) ∧
    (∃ lam : ℝ, 0 < lam ∧ ∀ (γ η : EuclideanSpace ℝ (Fin d))
      (u v : EuclideanSpace ℝ (Fin m)) (α : ℝ), α ∈ Ioo 0 1 →
      L (α • γ + (1 - α) • η, α • u + (1 - α) • v) ≤
        α * L (γ, u) + (1 - α) * L (η, v) - α * (1 - α) * lam / 2 * ‖u - v‖ ^ 2) ∧
    (∀ γ u, L (γ, u) = L (projEquilibriumOrth A γ, u))

/-- Defining conjunction for `SatisfiesRunningCostAssumption`. -/
theorem satisfiesRunningCostAssumption_def {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → ℝ) :
    SatisfiesRunningCostAssumption A L =
      ((∃ θ : ℝ, ∀ γ u, θ * ‖u‖ ^ 2 ≤ L (γ, u)) ∧
        (∃ lam : ℝ, 0 < lam ∧ ∀ (γ η : EuclideanSpace ℝ (Fin d))
          (u v : EuclideanSpace ℝ (Fin m)) (α : ℝ), α ∈ Ioo 0 1 →
          L (α • γ + (1 - α) • η, α • u + (1 - α) • v) ≤
            α * L (γ, u) + (1 - α) * L (η, v) - α * (1 - α) * lam / 2 * ‖u - v‖ ^ 2) ∧
        (∀ γ u, L (γ, u) = L (projEquilibriumOrth A γ, u))) := rfl

/-- Unfolding equivalence for `SatisfiesRunningCostAssumption`. -/
@[simp, grind =]
theorem satisfiesRunningCostAssumption_iff {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → ℝ} :
    SatisfiesRunningCostAssumption A L ↔
      (∃ θ : ℝ, ∀ γ u, θ * ‖u‖ ^ 2 ≤ L (γ, u)) ∧
        (∃ lam : ℝ, 0 < lam ∧ ∀ (γ η : EuclideanSpace ℝ (Fin d))
          (u v : EuclideanSpace ℝ (Fin m)) (α : ℝ), α ∈ Ioo 0 1 →
          L (α • γ + (1 - α) • η, α • u + (1 - α) • v) ≤
            α * L (γ, u) + (1 - α) * L (η, v) - α * (1 - α) * lam / 2 * ‖u - v‖ ^ 2) ∧
        (∀ γ u, L (γ, u) = L (projEquilibriumOrth A γ, u)) := Iff.rfl

/-- Lower bound $L(p) \ge \min(\theta, 0) \|p_2\|_2^2$ under `SatisfiesRunningCostAssumption`. -/
theorem SatisfiesRunningCostAssumption.exists_quad_lower_bound {d m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ}
    {L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → ℝ}
    (hL : SatisfiesRunningCostAssumption A L) :
    ∃ θ : ℝ, ∀ γ u, θ * ‖u‖ ^ 2 ≤ L (γ, u) :=
  hL.1

/-- Global convexity `ConvexOn ℝ univ L` of any running cost satisfying
`SatisfiesRunningCostAssumption`. -/
theorem SatisfiesRunningCostAssumption.convexOn_univ {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → ℝ}
    (hL : SatisfiesRunningCostAssumption A L) :
    ConvexOn ℝ univ L := by
  obtain ⟨_, ⟨lam, hlam, hsc⟩, _⟩ := hL
  refine ⟨convex_univ, ?_⟩
  rintro ⟨γ, u⟩ _ ⟨η, v⟩ _ α β hα hβ hαβ
  have hβ_eq : β = 1 - α := eq_sub_of_add_eq' hαβ
  subst hβ_eq
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · simp
  · rcases eq_or_lt_of_le hβ with hβ0 | hβ_pos
    · have hα1 : α = 1 := by linarith
      subst hα1
      simp
    · have hα_lt : α < 1 := by linarith
      have hineq := hsc γ η u v α ⟨hα_pos, hα_lt⟩
      have hterm_nonneg : 0 ≤ α * (1 - α) * lam / 2 * ‖u - v‖ ^ 2 := by positivity
      change L (α • γ + (1 - α) • η, α • u + (1 - α) • v) ≤ α * L (γ, u) + (1 - α) * L (η, v)
      linarith

/-- Continuity of $L$ on $\mathbb{R}^d \times \mathbb{R}^m$ follows automatically from finite
dimensionality and global convexity under `SatisfiesRunningCostAssumption`. -/
theorem SatisfiesRunningCostAssumption.continuous {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → ℝ}
    (hL : SatisfiesRunningCostAssumption A L) :
    Continuous L :=
  continuousOn_univ.mp (hL.convexOn_univ.continuousOn isOpen_univ)

/-- Under `SatisfiesRunningCostAssumption`, the admissible finite-cost set for
`optimalControlCost A B L x y` is nonempty whenever `(A, B)` is controllable. -/
theorem nonempty_optimalControlCost {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {B : Matrix (Fin d) (Fin m) ℝ}
    {L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → ℝ}
    (hctrl : Matrix.IsControllable A B) (hL : SatisfiesRunningCostAssumption A L)
    (x y : EuclideanSpace ℝ (Fin d)) :
    {J : ℝ | ∃ γ u, IsAdmissiblePair A B x y γ u ∧
      IntegrableOn (fun t ↦ L (γ t, u t)) (Ioc 0 1) volume ∧
      trajectoryCost L γ u = J}.Nonempty := by
  set u := continuousGramianControl A B x y
  set γ := duhamelTrajectory A B x u
  have hadm := isAdmissiblePair_continuousGramianControl_of_isControllable hctrl x y
  have hγ_cont : ContinuousOn γ (Icc 0 1) := by
    simpa [uIcc_of_le (zero_le_one' ℝ)] using hadm.1.continuousOn
  have hu_cont : ContinuousOn u (Icc 0 1) :=
    (continuous_continuousGramianControl A B x y).continuousOn
  have hL_cont : ContinuousOn (fun t ↦ L (γ t, u t)) (Icc 0 1) :=
    hL.continuous.comp_continuousOn (hγ_cont.prodMk hu_cont)
  have hint : IntegrableOn (fun t ↦ L (γ t, u t)) (Ioc 0 1) volume :=
    (hL_cont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  exact ⟨trajectoryCost L γ u, γ, u, hadm, hint, rfl⟩

/-- For any admissible pair with integrable running cost, `optimalControlCost` is bounded above by
its `trajectoryCost` whenever the admissible finite-cost set is bounded below. -/
theorem optimalControlCost_le_trajectoryCost {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {B : Matrix (Fin d) (Fin m) ℝ}
    {L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hbdd : BddBelow {J : ℝ | ∃ γ' u', IsAdmissiblePair A B x y γ' u' ∧
      IntegrableOn (fun t ↦ L (γ' t, u' t)) (Ioc 0 1) volume ∧ trajectoryCost L γ' u' = J})
    (hadm : IsAdmissiblePair A B x y γ u)
    (hint : IntegrableOn (fun t ↦ L (γ t, u t)) (Ioc 0 1) volume) :
    optimalControlCost A B L x y ≤ trajectoryCost L γ u :=
  csInf_le hbdd ⟨γ, u, hadm, hint, rfl⟩

/-! ### Real-valued Monge optimal transport formulation and Kantorovich bridge -/

/-- A map $T : X \to Y$ is a transport map pushing $\mu$ forward to $\nu$ ($T_\#\mu = \nu$) if $T$
is $\mu$-almost everywhere measurable and $\mu.\mathrm{map}\,T = \nu$. -/
def IsTransportMap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (T : X → Y) : Prop :=
  AEMeasurable T μ ∧ pushforwardMeasure T μ = ν

/-- Defining conjunction for `IsTransportMap`. -/
theorem isTransportMap_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (T : X → Y) :
    IsTransportMap μ ν T = (AEMeasurable T μ ∧ pushforwardMeasure T μ = ν) := rfl

/-- Unfolding equivalence for `IsTransportMap`. -/
@[simp, grind =]
theorem isTransportMap_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {T : X → Y} :
    IsTransportMap μ ν T ↔ AEMeasurable T μ ∧ pushforwardMeasure T μ = ν := Iff.rfl

/-- `IsTransportMap μ ν T` is equivalent to `ProbabilityTheory.HasLaw T ν μ`. -/
theorem isTransportMap_iff_hasLaw {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {T : X → Y} :
    IsTransportMap μ ν T ↔ HasLaw T ν μ :=
  ⟨fun ⟨hm, heq⟩ ↦ ⟨hm, heq⟩, fun h ↦ ⟨h.aemeasurable, h.map_eq⟩⟩

/-- Real-valued Monge objective $\int_X c(x, T(x))\,d\mu(x)$ of a map $T : X \to Y$. -/
noncomputable def mongeObjective {X Y : Type*} [MeasurableSpace X]
    (c : X × Y → ℝ) (μ : Measure X) (T : X → Y) : ℝ :=
  ∫ x, c (x, T x) ∂μ

/-- Defining integral formula for `mongeObjective`. -/
theorem mongeObjective_def {X Y : Type*} [MeasurableSpace X]
    (c : X × Y → ℝ) (μ : Measure X) (T : X → Y) :
    mongeObjective c μ T = ∫ x, c (x, T x) ∂μ := rfl

/-- `mongeObjective` is invariant under $\mu$-almost everywhere equality of maps. -/
theorem mongeObjective_congr {X Y : Type*} [MeasurableSpace X]
    (c : X × Y → ℝ) {μ : Measure X} {T S : X → Y} (h : T =ᵐ[μ] S) :
    mongeObjective c μ T = mongeObjective c μ S :=
  integral_congr_ae (h.mono fun x hx ↦ congrArg (fun y ↦ c (x, y)) hx)

/-- A map $T : X \to Y$ is a Monge optimal transport map from $\mu$ to $\nu$ for real-valued cost
$c$ if $T_\#\mu = \nu$, $x \mapsto c(x, T(x))$ is $\mu$-integrable, and $T$ minimizes
`mongeObjective c μ` among all transport maps with $\mu$-integrable cost. -/
def IsMongeOptimalMap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ) (μ : Measure X) (ν : Measure Y) (T : X → Y) : Prop :=
  IsTransportMap μ ν T ∧
    Integrable (fun x ↦ c (x, T x)) μ ∧
    ∀ S : X → Y, IsTransportMap μ ν S → Integrable (fun x ↦ c (x, S x)) μ →
      mongeObjective c μ T ≤ mongeObjective c μ S

/-- Defining conjunction for `IsMongeOptimalMap`. -/
theorem isMongeOptimalMap_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ) (μ : Measure X) (ν : Measure Y) (T : X → Y) :
    IsMongeOptimalMap c μ ν T =
      (IsTransportMap μ ν T ∧
        Integrable (fun x ↦ c (x, T x)) μ ∧
        ∀ S : X → Y, IsTransportMap μ ν S → Integrable (fun x ↦ c (x, S x)) μ →
          mongeObjective c μ T ≤ mongeObjective c μ S) := rfl

/-- Unfolding equivalence for `IsMongeOptimalMap`. -/
@[simp, grind =]
theorem isMongeOptimalMap_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ} {μ : Measure X} {ν : Measure Y} {T : X → Y} :
    IsMongeOptimalMap c μ ν T ↔
      IsTransportMap μ ν T ∧
        Integrable (fun x ↦ c (x, T x)) μ ∧
        ∀ S : X → Y, IsTransportMap μ ν S → Integrable (fun x ↦ c (x, S x)) μ →
          mongeObjective c μ T ≤ mongeObjective c μ S := Iff.rfl

/-- `IsMongeOptimalMap` is preserved under $\mu$-almost everywhere equality of maps. -/
theorem IsMongeOptimalMap.congr {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ} {μ : Measure X} {ν : Measure Y} {T S : X → Y}
    (hT : IsMongeOptimalMap c μ ν T) (hTS : S =ᵐ[μ] T) :
    IsMongeOptimalMap c μ ν S := by
  rcases hT with ⟨hlawT, hintT, hminT⟩
  have hlawS : IsTransportMap μ ν S :=
    isTransportMap_iff_hasLaw.mpr ((isTransportMap_iff_hasLaw.mp hlawT).congr hTS)
  have hintS : Integrable (fun x ↦ c (x, S x)) μ :=
    hintT.congr (hTS.symm.mono fun x hx ↦ congrArg (fun y ↦ c (x, y)) hx)
  refine ⟨hlawS, hintS, fun R hlawR hintR ↦ ?_⟩
  rw [mongeObjective_congr c hTS]
  exact hminT R hlawR hintR

/-- Bridge from `TauCeti.IsMongeMinimizer` (extended-nonnegative integral) to `IsMongeOptimalMap`
(real Bochner integral) for a nonnegative measurable cost $c \ge 0$ of finite Monge cost. -/
theorem isMongeOptimalMap_of_isMongeMinimizer {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {c : X × Y → ℝ} {μ : Measure X} {ν : Measure Y} {T : X → Y}
    (hc_nonneg : ∀ z, 0 ≤ c z) (hc_meas : Measurable c)
    (hmin : TauCeti.IsMongeMinimizer (fun z ↦ ENNReal.ofReal (c z)) μ ν T)
    (hfin : TauCeti.mongeCost (fun z ↦ ENNReal.ofReal (c z)) μ ν ≠ ⊤) :
    IsMongeOptimalMap c μ ν T := by
  have hT_law : IsTransportMap μ ν T := isTransportMap_iff_hasLaw.mpr hmin.toHasLaw
  have hT_meas : AEMeasurable (fun x ↦ c (x, T x)) μ :=
    hc_meas.comp_aemeasurable (aemeasurable_id.prodMk hmin.toHasLaw.aemeasurable)
  have hT_lint_lt : (∫⁻ x, ENNReal.ofReal (c (x, T x)) ∂μ) < ⊤ := by
    have hcost_eq : (∫⁻ x, ENNReal.ofReal (c (x, T x)) ∂μ) =
        TauCeti.transportMapCost (fun z ↦ ENNReal.ofReal (c z)) μ T :=
      (TauCeti.transportMapCost_def (c := fun z ↦ ENNReal.ofReal (c z)) (μ := μ) (T := T)).symm
    rw [hcost_eq, hmin.transportMapCost_eq]
    exact hfin.lt_top
  have hT_int : Integrable (fun x ↦ c (x, T x)) μ := by
    refine ⟨hT_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ hc_nonneg (x, T x))]
    exact hT_lint_lt
  refine ⟨hT_law, hT_int, fun S hS_law hS_int ↦ ?_⟩
  have hle_enn : TauCeti.transportMapCost (fun z ↦ ENNReal.ofReal (c z)) μ T ≤
      TauCeti.transportMapCost (fun z ↦ ENNReal.ofReal (c z)) μ S :=
    hmin.transportMapCost_le (isTransportMap_iff_hasLaw.mp hS_law)
  rw [TauCeti.transportMapCost_def, TauCeti.transportMapCost_def] at hle_enn
  change (∫⁻ x, ENNReal.ofReal (c (x, T x)) ∂μ) ≤
    ∫⁻ x, ENNReal.ofReal (c (x, S x)) ∂μ at hle_enn
  rw [← ofReal_integral_eq_lintegral_ofReal hT_int (ae_of_all _ fun x ↦ hc_nonneg (x, T x)),
    ← ofReal_integral_eq_lintegral_ofReal hS_int (ae_of_all _ fun x ↦ hc_nonneg (x, S x))]
      at hle_enn
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x ↦ hc_nonneg (x, S x))).mp hle_enn

/-- Bridge from `TauCeti.IsKantorovichOptimalTransportMap` to `IsMongeOptimalMap` for a
nonnegative measurable cost $c \ge 0$ of finite Kantorovich cost. -/
theorem isMongeOptimalMap_of_isKantorovichOptimalTransportMap {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {c : X × Y → ℝ} {μ : Measure X} {ν : Measure Y} {T : X → Y}
    (hc_nonneg : ∀ z, 0 ≤ c z) (hc_meas : Measurable c)
    (hopt : TauCeti.IsKantorovichOptimalTransportMap (fun z ↦ ENNReal.ofReal (c z)) μ ν T)
    (hfin : TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z)) μ ν ≠ ⊤) :
    IsMongeOptimalMap c μ ν T :=
  isMongeOptimalMap_of_isMongeMinimizer hc_nonneg hc_meas hopt.isMongeMinimizer
    (hopt.mongeCost_eq_transportCost.trans_ne hfin)

/-- Converse bridge: when $c \ge 0$ and a Kantorovich-optimal map $T$ of finite cost exists, every
`IsMongeOptimalMap c μ ν S` is also a `TauCeti.IsKantorovichOptimalTransportMap`, allowing a.e.
uniqueness of Kantorovich-optimal maps to transfer directly to `IsMongeOptimalMap`. -/
theorem isKantorovichOptimalTransportMap_of_isMongeOptimalMap {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {c : X × Y → ℝ} {μ : Measure X} {ν : Measure Y} {T S : X → Y}
    (hc_nonneg : ∀ z, 0 ≤ c z) (hc_meas : Measurable c)
    (hT : TauCeti.IsKantorovichOptimalTransportMap (fun z ↦ ENNReal.ofReal (c z)) μ ν T)
    (hfin : TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z)) μ ν ≠ ⊤)
    (hS : IsMongeOptimalMap c μ ν S) :
    TauCeti.IsKantorovichOptimalTransportMap (fun z ↦ ENNReal.ofReal (c z)) μ ν S := by
  have hT_monge : IsMongeOptimalMap c μ ν T :=
    isMongeOptimalMap_of_isKantorovichOptimalTransportMap hc_nonneg hc_meas hT hfin
  have hle : mongeObjective c μ S ≤ mongeObjective c μ T :=
    hS.2.2 T hT_monge.1 hT_monge.2.1
  have hge : mongeObjective c μ T ≤ mongeObjective c μ S :=
    hT_monge.2.2 S hS.1 hS.2.1
  have heq_real : mongeObjective c μ S = mongeObjective c μ T := le_antisymm hle hge
  refine ⟨isTransportMap_iff_hasLaw.mp hS.1, ?_⟩
  calc
    TauCeti.transportMapCost (fun z ↦ ENNReal.ofReal (c z)) μ S =
        ∫⁻ x, ENNReal.ofReal (c (x, S x)) ∂μ :=
        TauCeti.transportMapCost_def (c := fun z ↦ ENNReal.ofReal (c z)) (μ := μ) (T := S)
    _ = ENNReal.ofReal (mongeObjective c μ S) :=
        (ofReal_integral_eq_lintegral_ofReal hS.2.1
          (ae_of_all _ fun x ↦ hc_nonneg (x, S x))).symm
    _ = ENNReal.ofReal (mongeObjective c μ T) := by rw [heq_real]
    _ = ∫⁻ x, ENNReal.ofReal (c (x, T x)) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal hT_monge.2.1
          (ae_of_all _ fun x ↦ hc_nonneg (x, T x))
    _ = TauCeti.transportMapCost (fun z ↦ ENNReal.ofReal (c z)) μ T :=
        (TauCeti.transportMapCost_def (c := fun z ↦ ENNReal.ofReal (c z)) (μ := μ) (T := T)).symm
    _ = TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z)) μ ν := hT.transportMapCost_eq

/-! ### Two-dimensional double integrator benchmark -/

/-- State transition matrix of the two-dimensional double integrator on $\mathbb{R}^4$ with state
coordinates $(p_1, v_1, p_2, v_2)$:
$A_{\mathrm{di}} = \begin{pmatrix} 0 & 1 & 0 & 0 \\ 0 & 0 & 0 & 0 \\ 0 & 0 & 0 & 1 \\
0 & 0 & 0 & 0 \end{pmatrix}$. -/
def doubleIntegrator2DA : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then 1 else 0

/-- Defining entry formula for `doubleIntegrator2DA`. -/
theorem doubleIntegrator2DA_def :
    doubleIntegrator2DA =
      Matrix.of fun (i j : Fin 4) ↦
        if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then (1 : ℝ) else 0 := rfl

/-- Entrywise evaluation of `doubleIntegrator2DA`. -/
@[simp, grind =]
theorem doubleIntegrator2DA_apply (i j : Fin 4) :
    doubleIntegrator2DA i j = if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then 1 else 0 := rfl

/-- Acceleration input matrix of the two-dimensional double integrator on $\mathbb{R}^4 \times
\mathbb{R}^2$:
$B_{\mathrm{di}} = \begin{pmatrix} 0 & 0 \\ 1 & 0 \\ 0 & 0 \\ 0 & 1 \end{pmatrix}$. -/
def doubleIntegrator2DB : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if (i = 1 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then 1 else 0

/-- Defining entry formula for `doubleIntegrator2DB`. -/
theorem doubleIntegrator2DB_def :
    doubleIntegrator2DB =
      Matrix.of fun (i : Fin 4) (j : Fin 2) ↦
        if (i = 1 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then (1 : ℝ) else 0 := rfl

/-- Entrywise evaluation of `doubleIntegrator2DB`. -/
@[simp, grind =]
theorem doubleIntegrator2DB_apply (i : Fin 4) (j : Fin 2) :
    doubleIntegrator2DB i j = if (i = 1 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then 1 else 0 := rfl

/-- The two-dimensional double integrator transition matrix is nonzero. -/
theorem doubleIntegrator2DA_ne_zero : doubleIntegrator2DA ≠ 0 := by
  intro h
  have h01 : doubleIntegrator2DA 0 1 = 0 := by rw [h]; rfl
  norm_num at h01

/-- Zero-velocity characterization of the equilibrium subspace $E_{\mathrm{di}}$ of the
two-dimensional double integrator: $x \in E_{\mathrm{di}}$ iff $x_1 = 0$ and $x_3 = 0$, i.e.,
$x = (p_1, 0, p_2, 0)^\top$. -/
theorem mem_equilibriumSubspace_doubleIntegrator2DA_iff {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ equilibriumSubspace doubleIntegrator2DA ↔ x.ofLp 1 = 0 ∧ x.ofLp 3 = 0 := by
  rw [mem_equilibriumSubspace_iff, funext_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa [Matrix.mulVec, dotProduct] using h 0
    · simpa [Matrix.mulVec, dotProduct] using h 2
  · rintro ⟨h1, h3⟩ i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, h1, h3]

/-- The $2$-step discrete controllability Gramian of `(doubleIntegrator2DA, doubleIntegrator2DB)`
equals the $4 \times 4$ identity matrix. -/
theorem controllabilityGramian_doubleIntegrator2D_two :
    Matrix.controllabilityGramian doubleIntegrator2DA doubleIntegrator2DB 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.controllabilityGramian_def, Finset.sum_range_succ, Matrix.mul_apply,
      Fin.sum_univ_four]

/-- The two-dimensional double integrator `(doubleIntegrator2DA, doubleIntegrator2DB)` is
controllable over $\mathbb{R}$. -/
theorem isControllable_doubleIntegrator2D :
    Matrix.IsControllable doubleIntegrator2DA doubleIntegrator2DB := by
  rw [Matrix.isControllable_iff_exists_posDef_controllabilityGramian]
  refine ⟨2, ?_⟩
  rw [controllabilityGramian_doubleIntegrator2D_two]
  exact Matrix.PosDef.one

/-- The quadratic minimum-energy running cost $L(\gamma, u) = \|u\|_2^2$ satisfies
`SatisfiesRunningCostAssumption` for any system matrix $A$ (and in particular for
`doubleIntegrator2DA`). -/
theorem satisfiesRunningCostAssumption_norm_sq {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    SatisfiesRunningCostAssumption A
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦ ‖p.2‖ ^ 2) := by
  refine ⟨⟨1, fun _ u ↦ by simp⟩, ⟨2, zero_lt_two, ?_⟩, fun _ _ ↦ rfl⟩
  intro _ _ u v α hα
  have hid : ‖α • u + (1 - α) • v‖ ^ 2 =
      α * ‖u‖ ^ 2 + (1 - α) * ‖v‖ ^ 2 - α * (1 - α) * ‖u - v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hα.1.le,
      Real.norm_of_nonneg (sub_nonneg.mpr hα.2.le), real_inner_smul_left, real_inner_smul_right]
    ring
  change ‖α • u + (1 - α) • v‖ ^ 2 ≤
    α * ‖u‖ ^ 2 + (1 - α) * ‖v‖ ^ 2 - α * (1 - α) * 2 / 2 * ‖u - v‖ ^ 2
  linarith

/-- Specialization of `satisfiesRunningCostAssumption_norm_sq` to the two-dimensional double
integrator minimum-energy running cost. -/
theorem satisfiesRunningCostAssumption_doubleIntegrator2D_minEnergy :
    SatisfiesRunningCostAssumption doubleIntegrator2DA
      (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 2) ↦ ‖p.2‖ ^ 2) :=
  satisfiesRunningCostAssumption_norm_sq doubleIntegrator2DA

end Papers.arxiv_2312_10197
