module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Peregudin, Igor Furtat, "New
   Dualities in Linear Systems and Optimal Output Control under Bounded Disturbances",
   arXiv:2302.09413 (v2), https://arxiv.org/abs/2302.09413. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Analysis.Matrix.RayleighBound
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Linear System Reachability, Observability, Ellipsoids, and System Norms (`arXiv:2302.09413v2`)

Foundational definitions and basic API for Section 1.1 (Notation) and Section 2 (Analysis: Easily
Reachable and Hardly Observable Sets, Ellipsoidal Approximations, and System Norms) of Alexey
Peregudin and Igor Furtat, *New Dualities in Linear Systems and Optimal Output Control under
Bounded Disturbances* (`arXiv:2302.09413v2`, `main.tex`).

## Main declarations

- **Euclidean vector norm**: `Papers.arxiv_2302_09413.euclideanNorm`,
  `Papers.arxiv_2302_09413.euclideanNorm_def`,
  `Papers.arxiv_2302_09413.euclideanNorm_eq_norm_toLp`,
  `Papers.arxiv_2302_09413.euclideanNorm_nonneg`,
  `Papers.arxiv_2302_09413.euclideanNorm_sq`, `Papers.arxiv_2302_09413.euclideanNorm_zero`,
  `Papers.arxiv_2302_09413.euclideanNorm_neg`, `Papers.arxiv_2302_09413.euclideanNorm_smul`,
  `Papers.arxiv_2302_09413.euclideanNorm_add_le`,
  `Papers.arxiv_2302_09413.abs_dotProduct_le_mul_euclideanNorm`.
- **LTI systems and trajectories**: `Papers.arxiv_2302_09413.StrictProperLTI`,
  `Papers.arxiv_2302_09413.ProperLTI`, `Papers.arxiv_2302_09413.forcedState`,
  `Papers.arxiv_2302_09413.freeOutput`, `Papers.arxiv_2302_09413.toEuclideanSignal`,
  `Papers.arxiv_2302_09413.IsUnitLpSignal`.
- **Reachable, observable, and ellipsoidal sets**: `Papers.arxiv_2302_09413.reachableSet`,
  `Papers.arxiv_2302_09413.easilyReachableSet`, `Papers.arxiv_2302_09413.observableSet`,
  `Papers.arxiv_2302_09413.hardlyObservableSet`, `Papers.arxiv_2302_09413.outerEllipsoid`,
  `Papers.arxiv_2302_09413.innerEllipsoid`.
- **System gains**: `Papers.arxiv_2302_09413.gainInftyP`,
  `Papers.arxiv_2302_09413.gainQImpulse`, `Papers.arxiv_2302_09413.gainInftyPReal`,
  `Papers.arxiv_2302_09413.gainQImpulseReal`.
- **Matrix equations and inequalities**: `Papers.arxiv_2302_09413.IsAlphaReachabilityEq`,
  `Papers.arxiv_2302_09413.IsAlphaObservabilityEq`,
  `Papers.arxiv_2302_09413.IsL1ReachabilityIneq`,
  `Papers.arxiv_2302_09413.IsLinfObservabilityIneq`.
- **Largest eigenvalue**: `Papers.arxiv_2302_09413.maxEig`,
  `Papers.arxiv_2302_09413.maxEig_eq_eigenvalues₀`,
  `Papers.arxiv_2302_09413.dotProduct_mulVec_le_maxEig_mul_dotProduct`,
  `Papers.arxiv_2302_09413.maxEig_le_iff_posSemidef_smul_one_sub`,
  `Papers.arxiv_2302_09413.maxEig_nonneg_of_posSemidef`,
  `Papers.arxiv_2302_09413.maxEig_le_trace_of_posSemidef`.
- **Ellipsoidal system norms**: `Papers.arxiv_2302_09413.epsAlphaNormSq`,
  `Papers.arxiv_2302_09413.epsAlphaNorm`, `Papers.arxiv_2302_09413.starNormSq`,
  `Papers.arxiv_2302_09413.starNorm`, `Papers.arxiv_2302_09413.starPrimeNormSq`,
  `Papers.arxiv_2302_09413.starPrimeNorm`, `Papers.arxiv_2302_09413.epsNormSq`,
  `Papers.arxiv_2302_09413.epsNorm`, `Papers.arxiv_2302_09413.omegaNormSq`,
  `Papers.arxiv_2302_09413.omegaDualNormSq`, `Papers.arxiv_2302_09413.omegaNorm`,
  `Papers.arxiv_2302_09413.circNormSq`, `Papers.arxiv_2302_09413.circNorm`,
  `Papers.arxiv_2302_09413.circPrimeNormSq`, `Papers.arxiv_2302_09413.circPrimeNorm`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.09413v2`), Section 1.1 and
Section 2.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_09413

open MeasureTheory Set
open scoped ENNReal Matrix InnerProductSpace

/-! ### 1. Euclidean Vector Norm -/

section EuclideanNorm

variable {m : Type*} [Fintype m]

/-- The Euclidean norm $|v| = \sqrt{v^\top v}$ on $\mathbb{R}^m$. -/
def euclideanNorm (v : m → ℝ) : ℝ :=
  Real.sqrt (v ⬝ᵥ v)

/-- Definitional unfolding of `Papers.arxiv_2302_09413.euclideanNorm`. -/
theorem euclideanNorm_def (v : m → ℝ) : euclideanNorm v = Real.sqrt (v ⬝ᵥ v) := rfl

/-- `euclideanNorm v` agrees with the `EuclideanSpace ℝ m` norm `‖WithLp.toLp 2 v‖`. -/
theorem euclideanNorm_eq_norm_toLp (v : m → ℝ) :
    euclideanNorm v = ‖WithLp.toLp 2 v‖ := by
  rw [euclideanNorm_def, EuclideanSpace.norm_eq]
  congr 1
  simp only [dotProduct, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_congr rfl fun i _ ↦ (sq (v i)).symm

/-- `euclideanNorm v` is always nonnegative. -/
@[simp]
theorem euclideanNorm_nonneg (v : m → ℝ) : 0 ≤ euclideanNorm v :=
  Real.sqrt_nonneg _

/-- Squaring `euclideanNorm v` recovers the self dot product `v ⬝ᵥ v`. -/
@[simp, grind =]
theorem euclideanNorm_sq (v : m → ℝ) : (euclideanNorm v) ^ 2 = v ⬝ᵥ v :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))

/-- The Euclidean norm of the zero vector is `0`. -/
@[simp, grind =]
theorem euclideanNorm_zero : euclideanNorm (0 : m → ℝ) = 0 := by
  simp [euclideanNorm_def]

/-- The Euclidean norm is invariant under negation. -/
@[simp, grind =]
theorem euclideanNorm_neg (v : m → ℝ) : euclideanNorm (-v) = euclideanNorm v := by
  simp [euclideanNorm_def]

/-- Absolute homogeneity of `euclideanNorm`. -/
@[simp, grind =]
theorem euclideanNorm_smul (c : ℝ) (v : m → ℝ) :
    euclideanNorm (c • v) = |c| * euclideanNorm v := by
  rw [euclideanNorm_eq_norm_toLp, euclideanNorm_eq_norm_toLp, WithLp.toLp_smul, norm_smul,
    Real.norm_eq_abs]

/-- Triangle inequality for `euclideanNorm`. -/
theorem euclideanNorm_add_le (u v : m → ℝ) :
    euclideanNorm (u + v) ≤ euclideanNorm u + euclideanNorm v := by
  simpa only [euclideanNorm_eq_norm_toLp, WithLp.toLp_add] using
    norm_add_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)

/-- Cauchy–Schwarz inequality for `dotProduct` and `euclideanNorm`. -/
theorem abs_dotProduct_le_mul_euclideanNorm (u v : m → ℝ) :
    |u ⬝ᵥ v| ≤ euclideanNorm u * euclideanNorm v := by
  rw [euclideanNorm_eq_norm_toLp, euclideanNorm_eq_norm_toLp]
  have hinner : ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℝ = u ⬝ᵥ v := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [← hinner, ← Real.norm_eq_abs]
  exact norm_inner_le_norm (WithLp.toLp 2 u) (WithLp.toLp 2 v)

/-- Dot product upper bound `u ⬝ᵥ v ≤ euclideanNorm u * euclideanNorm v`. -/
theorem dotProduct_le_mul_euclideanNorm (u v : m → ℝ) :
    u ⬝ᵥ v ≤ euclideanNorm u * euclideanNorm v :=
  (le_abs_self _).trans (abs_dotProduct_le_mul_euclideanNorm u v)

/-- Vanishing characterization: `euclideanNorm v = 0 ↔ v = 0`. -/
@[simp, grind =]
theorem euclideanNorm_eq_zero_iff (v : m → ℝ) : euclideanNorm v = 0 ↔ v = 0 := by
  rw [euclideanNorm_eq_norm_toLp, norm_eq_zero]
  exact ⟨fun h ↦ by simpa using congrArg WithLp.ofLp h, fun h ↦ by simp [h]⟩

/-- Continuity of `euclideanNorm`. -/
theorem continuous_euclideanNorm : Continuous (euclideanNorm (m := m)) := by
  have h : (euclideanNorm (m := m)) = fun v ↦ ‖(WithLp.equiv 2 (m → ℝ)).symm v‖ := by
    funext v; exact euclideanNorm_eq_norm_toLp v
  rw [h]
  exact continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : m ↦ ℝ))

end EuclideanNorm

/-! ### 2. Strictly Proper LTI Systems, Forced State, and Free Output -/

/-- A continuous-time strictly proper linear time-invariant (LTI) system
$\dot{x} = A x + B u$, $y = C x$ with state space $\mathbb{R}^n$, input space $\mathbb{R}^m$,
and output space $\mathbb{R}^k$. -/
@[ext]
structure StrictProperLTI (n m k : Type*) where
  /-- State dynamics matrix $A \in \mathbb{R}^{n \times n}$. -/
  A : Matrix n n ℝ
  /-- Input matrix $B \in \mathbb{R}^{n \times m}$. -/
  B : Matrix n m ℝ
  /-- Output matrix $C \in \mathbb{R}^{k \times n}$. -/
  C : Matrix k n ℝ

/-- Proper continuous-time LTI system $\dot{x} = A x + B u$, $y = C x + D u$ with feedthrough
matrix $D$. -/
@[ext]
structure ProperLTI (n m k : Type*) where
  /-- State dynamics matrix $A \in \mathbb{R}^{n \times n}$. -/
  A : Matrix n n ℝ
  /-- Input matrix $B \in \mathbb{R}^{n \times m}$. -/
  B : Matrix n m ℝ
  /-- Output matrix $C \in \mathbb{R}^{k \times n}$. -/
  C : Matrix k n ℝ
  /-- Feedthrough matrix $D \in \mathbb{R}^{k \times m}$. -/
  D : Matrix k m ℝ

section ForcedState

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Forced state trajectory from zero initial state at horizon $T$:
$x(T) = \int_0^T e^{(T - s) A} B u(s)\,ds$. -/
def forcedState (A : Matrix n n ℝ) (B : Matrix n m ℝ) (u : ℝ → m → ℝ) (T : ℝ) : n → ℝ :=
  open scoped Matrix.Norms.L2Operator in
  ∫ s in (0 : ℝ)..T, NormedSpace.exp ((T - s) • A) *ᵥ (B *ᵥ u s)

/-- Definitional unfolding of `Papers.arxiv_2302_09413.forcedState`. -/
theorem forcedState_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (u : ℝ → m → ℝ) (T : ℝ) :
    forcedState A B u T =
      (open scoped Matrix.Norms.L2Operator in
        ∫ s in (0 : ℝ)..T, NormedSpace.exp ((T - s) • A) *ᵥ (B *ᵥ u s)) := rfl

/-- At time $T = 0$, the zero-initial-state forced state vanishes. -/
@[simp, grind =]
theorem forcedState_zero_time (A : Matrix n n ℝ) (B : Matrix n m ℝ) (u : ℝ → m → ℝ) :
    forcedState A B u 0 = 0 := by
  simp [forcedState_def]

/-- Under identically zero input, the forced state vanishes. -/
@[simp, grind =]
theorem forcedState_zero_input (A : Matrix n n ℝ) (B : Matrix n m ℝ) (T : ℝ) :
    forcedState A B 0 T = 0 := by
  simp [forcedState_def]

end ForcedState

section FreeOutput

variable {n k : Type*} [Fintype n] [DecidableEq n]

/-- Autonomous (unforced) output trajectory $y(t) = C e^{t A} x_0$ from initial state $x_0$. -/
def freeOutput (A : Matrix n n ℝ) (C : Matrix k n ℝ) (x₀ : n → ℝ) (t : ℝ) : k → ℝ :=
  open scoped Matrix.Norms.L2Operator in
  C *ᵥ (NormedSpace.exp (t • A) *ᵥ x₀)

/-- Definitional unfolding of `Papers.arxiv_2302_09413.freeOutput`. -/
theorem freeOutput_def (A : Matrix n n ℝ) (C : Matrix k n ℝ) (x₀ : n → ℝ) (t : ℝ) :
    freeOutput A C x₀ t =
      (open scoped Matrix.Norms.L2Operator in C *ᵥ (NormedSpace.exp (t • A) *ᵥ x₀)) := rfl

/-- At time $t = 0$, the free output equals $C x_0$. -/
@[simp, grind =]
theorem freeOutput_zero_time (A : Matrix n n ℝ) (C : Matrix k n ℝ) (x₀ : n → ℝ) :
    freeOutput A C x₀ 0 = C *ᵥ x₀ := by
  simp [freeOutput_def]

/-- From zero initial state, the free output is identically zero. -/
@[simp, grind =]
theorem freeOutput_zero_state (A : Matrix n n ℝ) (C : Matrix k n ℝ) (t : ℝ) :
    freeOutput A C 0 t = 0 := by
  simp [freeOutput_def]

/-- Scaling the initial state scales the free output linearly. -/
@[simp, grind =]
theorem freeOutput_smul_state (A : Matrix n n ℝ) (C : Matrix k n ℝ) (c : ℝ) (x₀ : n → ℝ) (t : ℝ) :
    freeOutput A C (c • x₀) t = c • freeOutput A C x₀ t := by
  simp [freeOutput_def, Matrix.mulVec_smul]

end FreeOutput

/-! ### 3. Signals, Easily Reachable / Hardly Observable Sets, and Ellipsoids -/

section Signals

variable {m : Type*}

/-- Coerce a vector-valued signal `u : ℝ → m → ℝ` into a `EuclideanSpace ℝ m`-valued signal so
that pointwise norms coincide with `euclideanNorm`. -/
def toEuclideanSignal (u : ℝ → m → ℝ) : ℝ → EuclideanSpace ℝ m :=
  fun t ↦ WithLp.toLp 2 (u t)

/-- Definitional unfolding of `Papers.arxiv_2302_09413.toEuclideanSignal`. -/
theorem toEuclideanSignal_def (u : ℝ → m → ℝ) :
    toEuclideanSignal u = fun t ↦ WithLp.toLp 2 (u t) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2302_09413.toEuclideanSignal`. -/
@[simp, grind =]
theorem toEuclideanSignal_apply (u : ℝ → m → ℝ) (t : ℝ) :
    toEuclideanSignal u t = WithLp.toLp 2 (u t) := rfl

/-- Scalar multiplication commutes with `toEuclideanSignal`. -/
theorem toEuclideanSignal_smul (c : ℝ) (u : ℝ → m → ℝ) :
    toEuclideanSignal (fun t ↦ c • u t) = c • toEuclideanSignal u := by
  funext t
  simp [toEuclideanSignal_apply, WithLp.toLp_smul]

/-- The pointwise norm of `toEuclideanSignal u` is `euclideanNorm (u t)`. -/
@[grind =]
theorem norm_toEuclideanSignal_apply [Fintype m] (u : ℝ → m → ℝ) (t : ℝ) :
    ‖toEuclideanSignal u t‖ = euclideanNorm (u t) :=
  (euclideanNorm_eq_norm_toLp (u t)).symm

/-- Admissible unit-ball $L^p([0, T])$ signal: measurable on $[0, T]$ with
`eLpNorm (toEuclideanSignal u) p (volume.restrict (Icc 0 T)) ≤ 1`. -/
def IsUnitLpSignal [Fintype m] (p : ℝ≥0∞) (u : ℝ → m → ℝ) (T : ℝ) : Prop :=
  AEStronglyMeasurable (toEuclideanSignal u) (volume.restrict (Icc 0 T)) ∧
    eLpNorm (toEuclideanSignal u) p (volume.restrict (Icc 0 T)) ≤ 1

/-- Definitional unfolding of `Papers.arxiv_2302_09413.IsUnitLpSignal`. -/
theorem isUnitLpSignal_def [Fintype m] (p : ℝ≥0∞) (u : ℝ → m → ℝ) (T : ℝ) :
    IsUnitLpSignal p u T =
      (AEStronglyMeasurable (toEuclideanSignal u) (volume.restrict (Icc 0 T)) ∧
        eLpNorm (toEuclideanSignal u) p (volume.restrict (Icc 0 T)) ≤ 1) := rfl

/-- Equivalence form of `Papers.arxiv_2302_09413.IsUnitLpSignal`. -/
@[grind =]
theorem isUnitLpSignal_iff [Fintype m] (p : ℝ≥0∞) (u : ℝ → m → ℝ) (T : ℝ) :
    IsUnitLpSignal p u T ↔
      AEStronglyMeasurable (toEuclideanSignal u) (volume.restrict (Icc 0 T)) ∧
        eLpNorm (toEuclideanSignal u) p (volume.restrict (Icc 0 T)) ≤ 1 := Iff.rfl

/-- The zero signal is a unit $L^p$ signal on any horizon $T$. -/
theorem isUnitLpSignal_zero [Fintype m] (p : ℝ≥0∞) (T : ℝ) :
    IsUnitLpSignal p (0 : ℝ → m → ℝ) T := by
  refine ⟨?_, ?_⟩
  · have h0 : toEuclideanSignal (0 : ℝ → m → ℝ) = 0 := by funext t; simp [toEuclideanSignal_apply]
    rw [h0]
    exact aestronglyMeasurable_const
  · have h0 : toEuclideanSignal (0 : ℝ → m → ℝ) = 0 := by funext t; simp [toEuclideanSignal_apply]
    rw [h0, eLpNorm_zero]
    exact zero_le_one

/-- Restricting a unit $L^p([0, T])$ signal to a shorter horizon $t \le T$ remains a unit
$L^p([0, t])$ signal. -/
theorem IsUnitLpSignal.mono_time [Fintype m] {p : ℝ≥0∞} {u : ℝ → m → ℝ} {t T : ℝ}
    (hu : IsUnitLpSignal p u T) (htT : t ≤ T) :
    IsUnitLpSignal p u t := by
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right htT
  have hmeas : volume.restrict (Icc (0 : ℝ) t) ≤ volume.restrict (Icc 0 T) :=
    Measure.restrict_mono hsub le_rfl
  exact ⟨hu.1.mono_measure hmeas, (eLpNorm_mono_measure _ hmeas).trans hu.2⟩

end Signals

section ReachableSets

variable {n m k : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- The finite-time reachable set $\mathcal{R}_p(T)$ under unit $L^p$ inputs. -/
def reachableSet (S : StrictProperLTI n m k) (p : ℝ≥0∞) (T : ℝ) : Set (n → ℝ) :=
  { x | ∃ u, IsUnitLpSignal p u T ∧ forcedState S.A S.B u T = x }

/-- Definitional unfolding of `Papers.arxiv_2302_09413.reachableSet`. -/
theorem reachableSet_def (S : StrictProperLTI n m k) (p : ℝ≥0∞) (T : ℝ) :
    reachableSet S p T = { x | ∃ u, IsUnitLpSignal p u T ∧ forcedState S.A S.B u T = x } := rfl

/-- Membership characterization for `Papers.arxiv_2302_09413.reachableSet`. -/
@[simp, grind =]
theorem mem_reachableSet_iff (S : StrictProperLTI n m k) (p : ℝ≥0∞) (T : ℝ) (x : n → ℝ) :
    x ∈ reachableSet S p T ↔ ∃ u, IsUnitLpSignal p u T ∧ forcedState S.A S.B u T = x := Iff.rfl

/-- Zero is reachable at every horizon $T$. -/
theorem zero_mem_reachableSet (S : StrictProperLTI n m k) (p : ℝ≥0∞) (T : ℝ) :
    (0 : n → ℝ) ∈ reachableSet S p T :=
  ⟨0, isUnitLpSignal_zero p T, forcedState_zero_input S.A S.B T⟩

/-- The easily reachable set $\mathcal{R}_p = \overline{\bigcup_{T \ge 0} \mathcal{R}_p(T)}$. -/
def easilyReachableSet (S : StrictProperLTI n m k) (p : ℝ≥0∞) : Set (n → ℝ) :=
  closure (⋃ (T : ℝ) (_ : 0 ≤ T), reachableSet S p T)

/-- Definitional unfolding of `Papers.arxiv_2302_09413.easilyReachableSet`. -/
theorem easilyReachableSet_def (S : StrictProperLTI n m k) (p : ℝ≥0∞) :
    easilyReachableSet S p = closure (⋃ (T : ℝ) (_ : 0 ≤ T), reachableSet S p T) := rfl

/-- Every finite-time reachable set at $T \ge 0$ is contained in `easilyReachableSet S p`. -/
theorem reachableSet_subset_easilyReachableSet (S : StrictProperLTI n m k) (p : ℝ≥0∞)
    {T : ℝ} (hT : 0 ≤ T) :
    reachableSet S p T ⊆ easilyReachableSet S p :=
  (subset_iUnion₂ (s := fun T (_ : 0 ≤ T) ↦ reachableSet S p T) T hT).trans subset_closure

end ReachableSets

section ObservableSets

variable {n m k : Type*} [Fintype n] [DecidableEq n] [Fintype k]

/-- The finite-time hardly observable set $\mathcal{O}_q(T)$: initial states whose free output
has $L^q([0, T])$ norm at most $1$. -/
def observableSet (S : StrictProperLTI n m k) (q : ℝ≥0∞) (T : ℝ) : Set (n → ℝ) :=
  { x₀ | eLpNorm (toEuclideanSignal (freeOutput S.A S.C x₀)) q (volume.restrict (Icc 0 T)) ≤ 1 }

/-- Definitional unfolding of `Papers.arxiv_2302_09413.observableSet`. -/
theorem observableSet_def (S : StrictProperLTI n m k) (q : ℝ≥0∞) (T : ℝ) :
    observableSet S q T =
      { x₀ | eLpNorm (toEuclideanSignal (freeOutput S.A S.C x₀)) q
        (volume.restrict (Icc 0 T)) ≤ 1 } := rfl

/-- Membership characterization for `Papers.arxiv_2302_09413.observableSet`. -/
@[simp, grind =]
theorem mem_observableSet_iff (S : StrictProperLTI n m k) (q : ℝ≥0∞) (T : ℝ) (x₀ : n → ℝ) :
    x₀ ∈ observableSet S q T ↔
      eLpNorm (toEuclideanSignal (freeOutput S.A S.C x₀)) q (volume.restrict (Icc 0 T)) ≤ 1 :=
  Iff.rfl

/-- The hardly observable set $\mathcal{O}_q = \bigcap_{T \ge 0} \mathcal{O}_q(T)$. -/
def hardlyObservableSet (S : StrictProperLTI n m k) (q : ℝ≥0∞) : Set (n → ℝ) :=
  ⋂ (T : ℝ) (_ : 0 ≤ T), observableSet S q T

/-- Definitional unfolding of `Papers.arxiv_2302_09413.hardlyObservableSet`. -/
theorem hardlyObservableSet_def (S : StrictProperLTI n m k) (q : ℝ≥0∞) :
    hardlyObservableSet S q = ⋂ (T : ℝ) (_ : 0 ≤ T), observableSet S q T := rfl

/-- Membership characterization for `Papers.arxiv_2302_09413.hardlyObservableSet`. -/
@[simp, grind =]
theorem mem_hardlyObservableSet_iff (S : StrictProperLTI n m k) (q : ℝ≥0∞) (x₀ : n → ℝ) :
    x₀ ∈ hardlyObservableSet S q ↔ ∀ T : ℝ, 0 ≤ T → x₀ ∈ observableSet S q T := by
  simp [hardlyObservableSet_def]

end ObservableSets

section Ellipsoids

variable {n : Type*} [Fintype n]

/-- Outer ellipsoid $\{ x \in \mathbb{R}^n \mid x^\top P^{-1} x \le 1 \}$. -/
def outerEllipsoid [DecidableEq n] (P : Matrix n n ℝ) : Set (n → ℝ) :=
  { x | x ⬝ᵥ (P⁻¹ *ᵥ x) ≤ 1 }

/-- Definitional unfolding of `Papers.arxiv_2302_09413.outerEllipsoid`. -/
theorem outerEllipsoid_def [DecidableEq n] (P : Matrix n n ℝ) :
    outerEllipsoid P = { x | x ⬝ᵥ (P⁻¹ *ᵥ x) ≤ 1 } := rfl

/-- Membership characterization for `Papers.arxiv_2302_09413.outerEllipsoid`. -/
@[simp, grind =]
theorem mem_outerEllipsoid_iff [DecidableEq n] (P : Matrix n n ℝ) (x : n → ℝ) :
    x ∈ outerEllipsoid P ↔ x ⬝ᵥ (P⁻¹ *ᵥ x) ≤ 1 := Iff.rfl

/-- Every `outerEllipsoid P` is a closed subset of $\mathbb{R}^n$. -/
theorem isClosed_outerEllipsoid [DecidableEq n] (P : Matrix n n ℝ) :
    IsClosed (outerEllipsoid P) := by
  have hcont : Continuous (fun x : n → ℝ ↦ x ⬝ᵥ (P⁻¹ *ᵥ x)) :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  exact isClosed_le hcont continuous_const

/-- Inner ellipsoid $\{ x \in \mathbb{R}^n \mid x^\top Q x \le 1 \}$. -/
def innerEllipsoid (Q : Matrix n n ℝ) : Set (n → ℝ) :=
  { x | x ⬝ᵥ (Q *ᵥ x) ≤ 1 }

/-- Definitional unfolding of `Papers.arxiv_2302_09413.innerEllipsoid`. -/
theorem innerEllipsoid_def (Q : Matrix n n ℝ) :
    innerEllipsoid Q = { x | x ⬝ᵥ (Q *ᵥ x) ≤ 1 } := rfl

/-- Membership characterization for `Papers.arxiv_2302_09413.innerEllipsoid`. -/
@[simp, grind =]
theorem mem_innerEllipsoid_iff (Q : Matrix n n ℝ) (x : n → ℝ) :
    x ∈ innerEllipsoid Q ↔ x ⬝ᵥ (Q *ᵥ x) ≤ 1 := Iff.rfl

/-- Every `innerEllipsoid Q` is a closed subset of $\mathbb{R}^n$. -/
theorem isClosed_innerEllipsoid (Q : Matrix n n ℝ) : IsClosed (innerEllipsoid Q) := by
  have hcont : Continuous (fun x : n → ℝ ↦ x ⬝ᵥ (Q *ᵥ x)) :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  exact isClosed_le hcont continuous_const

end Ellipsoids

/-! ### 4. System Gains -/

section SystemGains

variable {n m k : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype k]

/-- Extended-nonnegative $L^p$-to-$L^\infty$ system gain
$\|\mathcal{S}\|_{\infty, p} = \sup_{T \ge 0} \sup_{\|u\|_p \le 1} \|y\|_\infty$. -/
def gainInftyP (S : StrictProperLTI n m k) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (T : ℝ) (_ : 0 ≤ T) (u : ℝ → m → ℝ) (_ : IsUnitLpSignal p u T),
    eLpNorm (toEuclideanSignal (fun t ↦ S.C *ᵥ forcedState S.A S.B u t)) ⊤
      (volume.restrict (Icc 0 T))

/-- Definitional unfolding of `Papers.arxiv_2302_09413.gainInftyP`. -/
theorem gainInftyP_def (S : StrictProperLTI n m k) (p : ℝ≥0∞) :
    gainInftyP S p =
      ⨆ (T : ℝ) (_ : 0 ≤ T) (u : ℝ → m → ℝ) (_ : IsUnitLpSignal p u T),
        eLpNorm (toEuclideanSignal (fun t ↦ S.C *ᵥ forcedState S.A S.B u t)) ⊤
          (volume.restrict (Icc 0 T)) := rfl

/-- Extended-nonnegative impulse-to-$L^q$ system gain
$\|\mathcal{S}\|_{q, i} = \sup_{T \ge 0} \sup_{|u_0| \le 1} \|C e^{t A} B u_0\|_q$. -/
def gainQImpulse (S : StrictProperLTI n m k) (q : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (T : ℝ) (_ : 0 ≤ T) (u₀ : m → ℝ) (_ : euclideanNorm u₀ ≤ 1),
    eLpNorm (toEuclideanSignal (freeOutput S.A S.C (S.B *ᵥ u₀))) q
      (volume.restrict (Icc 0 T))

/-- Definitional unfolding of `Papers.arxiv_2302_09413.gainQImpulse`. -/
theorem gainQImpulse_def (S : StrictProperLTI n m k) (q : ℝ≥0∞) :
    gainQImpulse S q =
      ⨆ (T : ℝ) (_ : 0 ≤ T) (u₀ : m → ℝ) (_ : euclideanNorm u₀ ≤ 1),
        eLpNorm (toEuclideanSignal (freeOutput S.A S.C (S.B *ᵥ u₀))) q
          (volume.restrict (Icc 0 T)) := rfl

/-- Real-valued $L^p$-to-$L^\infty$ system gain `(gainInftyP S p).toReal`. -/
def gainInftyPReal (S : StrictProperLTI n m k) (p : ℝ≥0∞) : ℝ :=
  (gainInftyP S p).toReal

/-- Definitional unfolding of `Papers.arxiv_2302_09413.gainInftyPReal`. -/
theorem gainInftyPReal_def (S : StrictProperLTI n m k) (p : ℝ≥0∞) :
    gainInftyPReal S p = (gainInftyP S p).toReal := rfl

/-- `gainInftyPReal S p` is nonnegative. -/
@[simp]
theorem gainInftyPReal_nonneg (S : StrictProperLTI n m k) (p : ℝ≥0∞) :
    0 ≤ gainInftyPReal S p :=
  ENNReal.toReal_nonneg

/-- Real-valued impulse-to-$L^q$ system gain `(gainQImpulse S q).toReal`. -/
def gainQImpulseReal (S : StrictProperLTI n m k) (q : ℝ≥0∞) : ℝ :=
  (gainQImpulse S q).toReal

/-- Definitional unfolding of `Papers.arxiv_2302_09413.gainQImpulseReal`. -/
theorem gainQImpulseReal_def (S : StrictProperLTI n m k) (q : ℝ≥0∞) :
    gainQImpulseReal S q = (gainQImpulse S q).toReal := rfl

/-- `gainQImpulseReal S q` is nonnegative. -/
@[simp]
theorem gainQImpulseReal_nonneg (S : StrictProperLTI n m k) (q : ℝ≥0∞) :
    0 ≤ gainQImpulseReal S q :=
  ENNReal.toReal_nonneg

end SystemGains

/-! ### 5. Matrix Equations and Inequalities -/

section MatrixEquations

variable {n m k : Type*} [Fintype n] [Fintype m] [Fintype k]

/-- Invariant-ellipsoid ($\alpha$-reachability) Lyapunov equation:
$P \succ 0$ and $A P + P A^\top + \alpha P + \alpha^{-1} B B^\top = 0$. -/
def IsAlphaReachabilityEq (A : Matrix n n ℝ) (B : Matrix n m ℝ) (α : ℝ)
    (P : Matrix n n ℝ) : Prop :=
  P.PosDef ∧ A * P + P * Aᵀ + α • P + α⁻¹ • (B * Bᵀ) = 0

/-- Definitional unfolding of `Papers.arxiv_2302_09413.IsAlphaReachabilityEq`. -/
theorem isAlphaReachabilityEq_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (α : ℝ)
    (P : Matrix n n ℝ) :
    IsAlphaReachabilityEq A B α P =
      (P.PosDef ∧ A * P + P * Aᵀ + α • P + α⁻¹ • (B * Bᵀ) = 0) := rfl

/-- Equivalence form of `Papers.arxiv_2302_09413.IsAlphaReachabilityEq`. -/
@[grind =]
theorem isAlphaReachabilityEq_iff (A : Matrix n n ℝ) (B : Matrix n m ℝ) (α : ℝ)
    (P : Matrix n n ℝ) :
    IsAlphaReachabilityEq A B α P ↔
      P.PosDef ∧ A * P + P * Aᵀ + α • P + α⁻¹ • (B * Bᵀ) = 0 := Iff.rfl

/-- Dual $\alpha$-observability Lyapunov equation:
$Q \succ 0$ and $Q A + A^\top Q + \alpha Q + \alpha^{-1} C^\top C = 0$. -/
def IsAlphaObservabilityEq (A : Matrix n n ℝ) (C : Matrix k n ℝ) (α : ℝ)
    (Q : Matrix n n ℝ) : Prop :=
  Q.PosDef ∧ Q * A + Aᵀ * Q + α • Q + α⁻¹ • (Cᵀ * C) = 0

/-- Definitional unfolding of `Papers.arxiv_2302_09413.IsAlphaObservabilityEq`. -/
theorem isAlphaObservabilityEq_def (A : Matrix n n ℝ) (C : Matrix k n ℝ) (α : ℝ)
    (Q : Matrix n n ℝ) :
    IsAlphaObservabilityEq A C α Q =
      (Q.PosDef ∧ Q * A + Aᵀ * Q + α • Q + α⁻¹ • (Cᵀ * C) = 0) := rfl

/-- Equivalence form of `Papers.arxiv_2302_09413.IsAlphaObservabilityEq`. -/
@[grind =]
theorem isAlphaObservabilityEq_iff (A : Matrix n n ℝ) (C : Matrix k n ℝ) (α : ℝ)
    (Q : Matrix n n ℝ) :
    IsAlphaObservabilityEq A C α Q ↔
      Q.PosDef ∧ Q * A + Aᵀ * Q + α • Q + α⁻¹ • (Cᵀ * C) = 0 := Iff.rfl

/-- Transpose duality between `IsAlphaObservabilityEq` and `IsAlphaReachabilityEq`. -/
theorem isAlphaObservabilityEq_iff_reachability_transpose (A : Matrix n n ℝ) (C : Matrix k n ℝ)
    (α : ℝ) (Q : Matrix n n ℝ) :
    IsAlphaObservabilityEq A C α Q ↔ IsAlphaReachabilityEq Aᵀ Cᵀ α Q := by
  simp only [isAlphaObservabilityEq_iff, isAlphaReachabilityEq_iff, Matrix.transpose_transpose]
  refine and_congr_right fun _ ↦ ?_
  rw [add_comm (Q * A) (Aᵀ * Q)]

/-- $L^1$-reachability Lyapunov matrix inequality:
$P \succ 0$, $-(A P + P A^\top) \succ 0$, and $P - B B^\top \succeq 0$. -/
def IsL1ReachabilityIneq (A : Matrix n n ℝ) (B : Matrix n m ℝ) (P : Matrix n n ℝ) : Prop :=
  P.PosDef ∧ (-(A * P + P * Aᵀ)).PosDef ∧ (P - B * Bᵀ).PosSemidef

/-- Definitional unfolding of `Papers.arxiv_2302_09413.IsL1ReachabilityIneq`. -/
theorem isL1ReachabilityIneq_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (P : Matrix n n ℝ) :
    IsL1ReachabilityIneq A B P =
      (P.PosDef ∧ (-(A * P + P * Aᵀ)).PosDef ∧ (P - B * Bᵀ).PosSemidef) := rfl

/-- Equivalence form of `Papers.arxiv_2302_09413.IsL1ReachabilityIneq`. -/
@[grind =]
theorem isL1ReachabilityIneq_iff (A : Matrix n n ℝ) (B : Matrix n m ℝ) (P : Matrix n n ℝ) :
    IsL1ReachabilityIneq A B P ↔
      P.PosDef ∧ (-(A * P + P * Aᵀ)).PosDef ∧ (P - B * Bᵀ).PosSemidef := Iff.rfl

/-- $L^\infty$-observability Lyapunov matrix inequality:
$Q \succ 0$, $-(Q A + A^\top Q) \succ 0$, and $Q - C^\top C \succeq 0$. -/
def IsLinfObservabilityIneq (A : Matrix n n ℝ) (C : Matrix k n ℝ) (Q : Matrix n n ℝ) : Prop :=
  Q.PosDef ∧ (-(Q * A + Aᵀ * Q)).PosDef ∧ (Q - Cᵀ * C).PosSemidef

/-- Definitional unfolding of `Papers.arxiv_2302_09413.IsLinfObservabilityIneq`. -/
theorem isLinfObservabilityIneq_def (A : Matrix n n ℝ) (C : Matrix k n ℝ) (Q : Matrix n n ℝ) :
    IsLinfObservabilityIneq A C Q =
      (Q.PosDef ∧ (-(Q * A + Aᵀ * Q)).PosDef ∧ (Q - Cᵀ * C).PosSemidef) := rfl

/-- Equivalence form of `Papers.arxiv_2302_09413.IsLinfObservabilityIneq`. -/
@[grind =]
theorem isLinfObservabilityIneq_iff (A : Matrix n n ℝ) (C : Matrix k n ℝ) (Q : Matrix n n ℝ) :
    IsLinfObservabilityIneq A C Q ↔
      Q.PosDef ∧ (-(Q * A + Aᵀ * Q)).PosDef ∧ (Q - Cᵀ * C).PosSemidef := Iff.rfl

/-- Transpose duality between `IsLinfObservabilityIneq` and `IsL1ReachabilityIneq`. -/
theorem isLinfObservabilityIneq_iff_l1Reachability_transpose (A : Matrix n n ℝ) (C : Matrix k n ℝ)
    (Q : Matrix n n ℝ) :
    IsLinfObservabilityIneq A C Q ↔ IsL1ReachabilityIneq Aᵀ Cᵀ Q := by
  simp only [isLinfObservabilityIneq_iff, isL1ReachabilityIneq_iff, Matrix.transpose_transpose]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  rw [add_comm (Q * A) (Aᵀ * Q)]

end MatrixEquations

/-! ### 6. Largest Eigenvalue API -/

section MaxEig

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Largest eigenvalue $\lambda_{\max}(M)$ of a real symmetric matrix $M$, totalized to `0`
when `ι` is empty or `M` is not Hermitian. -/
def maxEig (M : Matrix ι ι ℝ) : ℝ := by
  classical
  exact if h : Nonempty ι ∧ M.IsHermitian then
    h.2.eigenvalues₀ ⟨0, Fintype.card_pos_iff.mpr h.1⟩
  else 0

/-- Definitional evaluation of `maxEig M` for a Hermitian matrix on a nonempty index type. -/
theorem maxEig_eq_eigenvalues₀ [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    maxEig M = hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  classical
  simp only [maxEig, hM, ‹Nonempty ι›, and_self, ↓reduceDIte]

/-- On an empty index type, `maxEig M = 0`. -/
theorem maxEig_of_isEmpty [IsEmpty ι] (M : Matrix ι ι ℝ) : maxEig M = 0 := by
  classical
  have hne : ¬ Nonempty ι := not_nonempty_iff.mpr ‹IsEmpty ι›
  simp [maxEig, hne]

/-- **Rayleigh quotient upper bound** for `maxEig` (valid on all finite types including empty):
for any real Hermitian matrix `M` and `v : ι → ℝ`, `v ⬝ᵥ (M *ᵥ v) ≤ maxEig M * (v ⬝ᵥ v)`. -/
theorem dotProduct_mulVec_le_maxEig_mul_dotProduct {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (v : ι → ℝ) :
    v ⬝ᵥ (M *ᵥ v) ≤ maxEig M * (v ⬝ᵥ v) := by
  by_cases hne : Nonempty ι
  · rw [maxEig_eq_eigenvalues₀ hM]
    let x : EuclideanSpace ℝ ι := WithLp.toLp 2 v
    have hquad : ⟪x, M.toEuclideanLin x⟫_ℝ = v ⬝ᵥ (M *ᵥ v) := by
      simp only [x, PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        RCLike.inner_apply, conj_trivial, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hnorm : ‖x‖ ^ 2 = v ⬝ᵥ v := by
      rw [← euclideanNorm_eq_norm_toLp, euclideanNorm_sq]
    have hray := hM.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq x
    rwa [hquad, hnorm] at hray
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    simp [dotProduct]

/-- For a positive-semidefinite matrix `M`, `0 ≤ maxEig M`. -/
theorem maxEig_nonneg_of_posSemidef {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    0 ≤ maxEig M := by
  by_cases hne : Nonempty ι
  · rw [maxEig_eq_eigenvalues₀ hM.isHermitian]
    exact Matrix.PosSemidef.eigenvalues₀_nonneg hM _
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    rw [maxEig_of_isEmpty]

/-- For a positive-semidefinite matrix `M`, `maxEig M ≤ M.trace`. -/
theorem maxEig_le_trace_of_posSemidef {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    maxEig M ≤ M.trace := by
  by_cases hne : Nonempty ι
  · rw [maxEig_eq_eigenvalues₀ hM.isHermitian]
    exact hM.eigenvalues₀_zero_le_trace
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    rw [maxEig_of_isEmpty, Matrix.trace]
    simp

/-- LMI characterization of `maxEig`: for `M.PosSemidef` and `0 ≤ lam`,
`maxEig M ≤ lam ↔ (lam • 1 - M).PosSemidef`. -/
theorem maxEig_le_iff_posSemidef_smul_one_sub {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    maxEig M ≤ lam ↔ (lam • (1 : Matrix ι ι ℝ) - M).PosSemidef := by
  have hH_sub : (lam • (1 : Matrix ι ι ℝ) - M).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, star_trivial, hM.isHermitian.eq]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro hle
    refine ⟨hH_sub, fun v ↦ ?_⟩
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
    exact (dotProduct_mulVec_le_maxEig_mul_dotProduct hM.isHermitian v).trans
      (mul_le_mul_of_nonneg_right hle (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)))
  · rintro ⟨-, hpsd⟩
    by_cases hne : Nonempty ι
    · rw [maxEig_eq_eigenvalues₀ hM.isHermitian]
      have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian
      set b := hT.eigenvectorBasis finrank_euclideanSpace
      let u : EuclideanSpace ℝ ι := b ⟨0, Fintype.card_pos⟩
      have hu_norm : ‖u‖ = 1 := b.orthonormal.1 ⟨0, Fintype.card_pos⟩
      have hu_eig : M.toEuclideanLin u =
          hM.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ • u :=
        hT.apply_eigenvectorBasis finrank_euclideanSpace ⟨0, Fintype.card_pos⟩
      have hdot : u.ofLp ⬝ᵥ u.ofLp = 1 := by
        have hsq : (euclideanNorm u.ofLp) ^ 2 = 1 := by
          rw [euclideanNorm_eq_norm_toLp]
          have h1 : ‖WithLp.toLp 2 u.ofLp‖ = 1 := hu_norm
          rw [h1, one_pow]
        rwa [euclideanNorm_sq] at hsq
      have hMv : M *ᵥ u.ofLp =
          hM.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ • u.ofLp := by
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrArg WithLp.ofLp hu_eig
      have hnn := hpsd u.ofLp
      rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, hMv, dotProduct_smul, smul_eq_mul,
        hdot, mul_one, mul_one, sub_nonneg] at hnn
      exact hnn
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      rwa [maxEig_of_isEmpty]

/-- Matrix quadratic form upper bound via `maxEig` on a Hermitian matrix `M`
expressed in `euclideanNorm`. -/
theorem dotProduct_mulVec_le_maxEig_mul_sq {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (v : ι → ℝ) :
    v ⬝ᵥ (M *ᵥ v) ≤ maxEig M * (euclideanNorm v) ^ 2 := by
  rw [euclideanNorm_sq]
  exact dotProduct_mulVec_le_maxEig_mul_dotProduct hM v

end MaxEig

/-! ### 7. System Norms (Section 2.3) -/

section SystemNorms

variable {n m k : Type*} [Fintype n] [Fintype m] [Fintype k]

/-- Squared $\varepsilon(\alpha)$-norm:
$\|\mathcal{S}\|_{\varepsilon(\alpha)}^2 = \mathrm{trace}(C P_\alpha C^\top)$ where $P_\alpha$ is
the infinite controllability Gramian of $(A + \frac{\alpha}{2} I, \alpha^{-1/2} B)$. -/
def epsAlphaNormSq [DecidableEq n] (S : StrictProperLTI n m k) (α : ℝ) : ℝ :=
  (S.C * Matrix.infiniteControllabilityGramian (S.A + (α / 2) • 1) ((Real.sqrt α)⁻¹ • S.B) *
    S.Cᵀ).trace

/-- Definitional unfolding of `Papers.arxiv_2302_09413.epsAlphaNormSq`. -/
theorem epsAlphaNormSq_def [DecidableEq n] (S : StrictProperLTI n m k) (α : ℝ) :
    epsAlphaNormSq S α =
      (S.C * Matrix.infiniteControllabilityGramian (S.A + (α / 2) • 1) ((Real.sqrt α)⁻¹ • S.B) *
        S.Cᵀ).trace := rfl

/-- The $\varepsilon(\alpha)$-norm $\|\mathcal{S}\|_{\varepsilon(\alpha)}$. -/
def epsAlphaNorm [DecidableEq n] (S : StrictProperLTI n m k) (α : ℝ) : ℝ :=
  Real.sqrt (epsAlphaNormSq S α)

/-- Definitional unfolding of `Papers.arxiv_2302_09413.epsAlphaNorm`. -/
theorem epsAlphaNorm_def [DecidableEq n] (S : StrictProperLTI n m k) (α : ℝ) :
    epsAlphaNorm S α = Real.sqrt (epsAlphaNormSq S α) := rfl

/-- Squared $\ast$-norm:
$\|\mathcal{S}\|_\ast^2 = \inf \{ \lambda_{\max}(C P_\alpha C^\top) \mid \alpha > 0,
  P_\alpha \text{ solves } \alpha\text{-reachability} \}$. -/
def starNormSq [DecidableEq k] (S : StrictProperLTI n m k) : ℝ :=
  sInf { r : ℝ | ∃ α > 0, ∃ P, IsAlphaReachabilityEq S.A S.B α P ∧
    r = maxEig (S.C * P * S.Cᵀ) }

/-- Definitional unfolding of `Papers.arxiv_2302_09413.starNormSq`. -/
theorem starNormSq_def [DecidableEq k] (S : StrictProperLTI n m k) :
    starNormSq S = sInf { r : ℝ | ∃ α > 0, ∃ P, IsAlphaReachabilityEq S.A S.B α P ∧
      r = maxEig (S.C * P * S.Cᵀ) } := rfl

/-- The $\ast$-norm $\|\mathcal{S}\|_\ast = \sqrt{\|\mathcal{S}\|_\ast^2}$. -/
def starNorm [DecidableEq k] (S : StrictProperLTI n m k) : ℝ :=
  Real.sqrt (starNormSq S)

/-- Definitional unfolding of `Papers.arxiv_2302_09413.starNorm`. -/
theorem starNorm_def [DecidableEq k] (S : StrictProperLTI n m k) :
    starNorm S = Real.sqrt (starNormSq S) := rfl

/-- Squared $\ast'$-norm:
$\|\mathcal{S}\|_{\ast'}^2 = \inf \{ \lambda_{\max}(B^\top Q_\alpha B) \mid \alpha > 0,
  Q_\alpha \text{ solves } \alpha\text{-observability} \}$. -/
def starPrimeNormSq [DecidableEq m] (S : StrictProperLTI n m k) : ℝ :=
  sInf { r : ℝ | ∃ α > 0, ∃ Q, IsAlphaObservabilityEq S.A S.C α Q ∧
    r = maxEig (S.Bᵀ * Q * S.B) }

/-- Definitional unfolding of `Papers.arxiv_2302_09413.starPrimeNormSq`. -/
theorem starPrimeNormSq_def [DecidableEq m] (S : StrictProperLTI n m k) :
    starPrimeNormSq S = sInf { r : ℝ | ∃ α > 0, ∃ Q, IsAlphaObservabilityEq S.A S.C α Q ∧
      r = maxEig (S.Bᵀ * Q * S.B) } := rfl

/-- The $\ast'$-norm $\|\mathcal{S}\|_{\ast'} = \sqrt{\|\mathcal{S}\|_{\ast'}^2}$. -/
def starPrimeNorm [DecidableEq m] (S : StrictProperLTI n m k) : ℝ :=
  Real.sqrt (starPrimeNormSq S)

/-- Definitional unfolding of `Papers.arxiv_2302_09413.starPrimeNorm`. -/
theorem starPrimeNorm_def [DecidableEq m] (S : StrictProperLTI n m k) :
    starPrimeNorm S = Real.sqrt (starPrimeNormSq S) := rfl

/-- Squared $\varepsilon$-norm:
$\|\mathcal{S}\|_\varepsilon^2 = \inf \{ \mathrm{trace}(C P_\alpha C^\top) \mid \alpha > 0,
  P_\alpha \text{ solves } \alpha\text{-reachability} \}$. -/
def epsNormSq (S : StrictProperLTI n m k) : ℝ :=
  sInf { r : ℝ | ∃ α > 0, ∃ P, IsAlphaReachabilityEq S.A S.B α P ∧
    r = (S.C * P * S.Cᵀ).trace }

/-- Definitional unfolding of `Papers.arxiv_2302_09413.epsNormSq`. -/
theorem epsNormSq_def (S : StrictProperLTI n m k) :
    epsNormSq S = sInf { r : ℝ | ∃ α > 0, ∃ P, IsAlphaReachabilityEq S.A S.B α P ∧
      r = (S.C * P * S.Cᵀ).trace } := rfl

/-- The $\varepsilon$-norm $\|\mathcal{S}\|_\varepsilon = \sqrt{\|\mathcal{S}\|_\varepsilon^2}$. -/
def epsNorm (S : StrictProperLTI n m k) : ℝ :=
  Real.sqrt (epsNormSq S)

/-- Definitional unfolding of `Papers.arxiv_2302_09413.epsNorm`. -/
theorem epsNorm_def (S : StrictProperLTI n m k) :
    epsNorm S = Real.sqrt (epsNormSq S) := rfl

/-- Squared $\omega$-norm (reachability formulation):
$\|\mathcal{S}\|_\omega^2 = \inf \{ \lambda_{\max}(C \tilde{P} C^\top) \mid
  \tilde{P} \text{ satisfies } L^1\text{-reachability} \}$. -/
def omegaNormSq [DecidableEq k] (S : StrictProperLTI n m k) : ℝ :=
  sInf { r : ℝ | ∃ P, IsL1ReachabilityIneq S.A S.B P ∧ r = maxEig (S.C * P * S.Cᵀ) }

/-- Definitional unfolding of `Papers.arxiv_2302_09413.omegaNormSq`. -/
theorem omegaNormSq_def [DecidableEq k] (S : StrictProperLTI n m k) :
    omegaNormSq S =
      sInf { r : ℝ | ∃ P, IsL1ReachabilityIneq S.A S.B P ∧ r = maxEig (S.C * P * S.Cᵀ) } := rfl

/-- Squared $\omega$-norm (dual observability formulation):
$\inf \{ \lambda_{\max}(B^\top \tilde{Q} B) \mid
  \tilde{Q} \text{ satisfies } L^\infty\text{-observability} \}$. -/
def omegaDualNormSq [DecidableEq m] (S : StrictProperLTI n m k) : ℝ :=
  sInf { r : ℝ | ∃ Q, IsLinfObservabilityIneq S.A S.C Q ∧ r = maxEig (S.Bᵀ * Q * S.B) }

/-- Definitional unfolding of `Papers.arxiv_2302_09413.omegaDualNormSq`. -/
theorem omegaDualNormSq_def [DecidableEq m] (S : StrictProperLTI n m k) :
    omegaDualNormSq S =
      sInf { r : ℝ | ∃ Q, IsLinfObservabilityIneq S.A S.C Q ∧ r = maxEig (S.Bᵀ * Q * S.B) } := rfl

/-- The $\omega$-norm $\|\mathcal{S}\|_\omega = \sqrt{\|\mathcal{S}\|_\omega^2}$. -/
def omegaNorm [DecidableEq k] (S : StrictProperLTI n m k) : ℝ :=
  Real.sqrt (omegaNormSq S)

/-- Definitional unfolding of `Papers.arxiv_2302_09413.omegaNorm`. -/
theorem omegaNorm_def [DecidableEq k] (S : StrictProperLTI n m k) :
    omegaNorm S = Real.sqrt (omegaNormSq S) := rfl

/-- Squared $\circ$-norm:
$\|\mathcal{S}\|_\circ^2 = \inf \{ \mathrm{trace}(C \tilde{P} C^\top) \mid
  \tilde{P} \text{ satisfies } L^1\text{-reachability} \}$. -/
def circNormSq (S : StrictProperLTI n m k) : ℝ :=
  sInf { r : ℝ | ∃ P, IsL1ReachabilityIneq S.A S.B P ∧ r = (S.C * P * S.Cᵀ).trace }

/-- Definitional unfolding of `Papers.arxiv_2302_09413.circNormSq`. -/
theorem circNormSq_def (S : StrictProperLTI n m k) :
    circNormSq S =
      sInf { r : ℝ | ∃ P, IsL1ReachabilityIneq S.A S.B P ∧ r = (S.C * P * S.Cᵀ).trace } := rfl

/-- The $\circ$-norm $\|\mathcal{S}\|_\circ = \sqrt{\|\mathcal{S}\|_\circ^2}$. -/
def circNorm (S : StrictProperLTI n m k) : ℝ :=
  Real.sqrt (circNormSq S)

/-- Definitional unfolding of `Papers.arxiv_2302_09413.circNorm`. -/
theorem circNorm_def (S : StrictProperLTI n m k) :
    circNorm S = Real.sqrt (circNormSq S) := rfl

/-- Squared $\circ'$-norm:
$\|\mathcal{S}\|_{\circ'}^2 = \inf \{ \mathrm{trace}(B^\top \tilde{Q} B) \mid
  \tilde{Q} \text{ satisfies } L^\infty\text{-observability} \}$. -/
def circPrimeNormSq (S : StrictProperLTI n m k) : ℝ :=
  sInf { r : ℝ | ∃ Q, IsLinfObservabilityIneq S.A S.C Q ∧ r = (S.Bᵀ * Q * S.B).trace }

/-- Definitional unfolding of `Papers.arxiv_2302_09413.circPrimeNormSq`. -/
theorem circPrimeNormSq_def (S : StrictProperLTI n m k) :
    circPrimeNormSq S =
      sInf { r : ℝ | ∃ Q, IsLinfObservabilityIneq S.A S.C Q ∧
        r = (S.Bᵀ * Q * S.B).trace } := rfl

/-- The $\circ'$-norm $\|\mathcal{S}\|_{\circ'} = \sqrt{\|\mathcal{S}\|_{\circ'}^2}$. -/
def circPrimeNorm (S : StrictProperLTI n m k) : ℝ :=
  Real.sqrt (circPrimeNormSq S)

/-- Definitional unfolding of `Papers.arxiv_2302_09413.circPrimeNorm`. -/
theorem circPrimeNorm_def (S : StrictProperLTI n m k) :
    circPrimeNorm S = Real.sqrt (circPrimeNormSq S) := rfl

end SystemNorms

end Papers.arxiv_2302_09413
