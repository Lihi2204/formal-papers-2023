module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John Cao, Muhammad Umar B. Niazi, Matthieu Barreau, and Karl Henrik Johansson, "Sensor Fault
Detection and Isolation in Autonomous Nonlinear Systems Using Neural Network-Based Observers",
arXiv:2304.08837 (v2), https://arxiv.org/abs/2304.08837. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Problem Formulation, NN-KKL Observer, and Residual Definitions

Core definitions and foundational lemmas for sensor fault detection and isolation (s-FDI) in
autonomous nonlinear systems using neural network-based Kazantzis-Kravaris/Luenberger (NN-KKL)
observers on Euclidean spaces `EuclideanSpace ℝ (Fin d)`.

## Main declarations

1. **System dynamics and sensor fault signals**:
   `Papers.arxiv_2304_08837.IsSystemTrajectory`, `Papers.arxiv_2304_08837.IsFaultIndicator`,
   `Papers.arxiv_2304_08837.IsFaultFreeAt`, `Papers.arxiv_2304_08837.IsFaultFree`,
   `Papers.arxiv_2304_08837.measuredOutput`, and
   `Papers.arxiv_2304_08837.measuredOutput_of_isFaultFreeAt`.
2. **Noise bounds and bounded noise effect**:
   `Papers.arxiv_2304_08837.IsEssBounded`, `Papers.arxiv_2304_08837.IsCoordEssBounded`,
   `Papers.arxiv_2304_08837.norm_le_sqrt_mul_of_forall_abs_le`, and
   `Papers.arxiv_2304_08837.HasBoundedNoiseEffect`.
3. **NN-KKL observer, uniform injectivity, and approximation errors**:
   `Papers.arxiv_2304_08837.IsObserverTrajectory`,
   `Papers.arxiv_2304_08837.IsUniformlyInjectiveOn`, `Papers.arxiv_2304_08837.approxError`,
   `Papers.arxiv_2304_08837.invApproxError`, `Papers.arxiv_2304_08837.approxErrorNorm`, and
   `Papers.arxiv_2304_08837.invApproxErrorNorm`.
4. **Residuals, differentiated residuals, and empirical thresholds**:
   `Papers.arxiv_2304_08837.sensorResidual`, `Papers.arxiv_2304_08837.diffResidual`,
   `Papers.arxiv_2304_08837.empiricalDiffThreshold`,
   `Papers.arxiv_2304_08837.testApproxErrorMax`, and
   `Papers.arxiv_2304_08837.testInvApproxErrorMax`.

## Source correspondence

- Paper: John Cao, M. Umar B. Niazi, Matthieu Barreau, and Karl Henrik Johansson,
  "Sensor Fault Detection and Isolation in Autonomous Nonlinear Systems Using Neural Network-Based
  Observers", `arXiv:2304.08837v2`.
- `\label{problem_formulation}`, `\label{system_output}`:
  `IsSystemTrajectory`, `IsFaultIndicator`, `IsFaultFreeAt`, `IsFaultFree`, `measuredOutput`.
- `\label{assume-1}`: `IsEssBounded`, `IsCoordEssBounded`, `HasBoundedNoiseEffect`.
- `\label{observer}`,
  `\label{eq:xi*}`: `IsObserverTrajectory`, `IsUniformlyInjectiveOn`, `approxError`,
  `invApproxError`, `approxErrorNorm`, `invApproxErrorNorm`.
- `\label{eq:residual-i}`, `\label{eq:empirical_threshold}` and test
  approximation-error maxima: `sensorResidual`, `diffResidual`, `empiricalDiffThreshold`,
  `testApproxErrorMax`, `testInvApproxErrorMax`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_08837

open Filter MeasureTheory Metric Set

/-! ## 1. System Dynamics and Sensor Fault Signals -/

section SystemAndFaults

/-- A trajectory `x` satisfies the disturbed autonomous nonlinear system
$\dot{x}(t) = f(x(t)) + w(t)$ for all $t \ge 0$. -/
def IsSystemTrajectory {nx : ℕ}
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (w x : ℝ → EuclideanSpace ℝ (Fin nx)) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt x (f (x t) + w t) t

theorem isSystemTrajectory_def {nx : ℕ}
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx))
    (w x : ℝ → EuclideanSpace ℝ (Fin nx)) :
    IsSystemTrajectory f w x = ∀ t, 0 ≤ t → HasDerivAt x (f (x t) + w t) t := by rfl

@[simp, grind =] theorem isSystemTrajectory_iff {nx : ℕ}
    {f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx)}
    {w x : ℝ → EuclideanSpace ℝ (Fin nx)} :
    IsSystemTrajectory f w x ↔ ∀ t, 0 ≤ t → HasDerivAt x (f (x t) + w t) t := by rfl

/-- A sensor failure indicator signal $\phi(t) \in \{0, 1\}^{n_y}$ modeling complete failure of
sensor `i` when $\phi_i(t) = 0$ and healthy operation when $\phi_i(t) = 1$. -/
def IsFaultIndicator {ny : ℕ} (φ : ℝ → Fin ny → ℝ) : Prop :=
  ∀ t i, φ t i = 0 ∨ φ t i = 1

theorem isFaultIndicator_def {ny : ℕ} (φ : ℝ → Fin ny → ℝ) :
    IsFaultIndicator φ = ∀ t i, φ t i = 0 ∨ φ t i = 1 := by rfl

@[simp, grind =] theorem isFaultIndicator_iff {ny : ℕ} {φ : ℝ → Fin ny → ℝ} :
    IsFaultIndicator φ ↔ ∀ t i, φ t i = 0 ∨ φ t i = 1 := by rfl

/-- All sensors are fault-free at time `t`: $\phi_i(t) = 1$ for every sensor `i` and
$\zeta(t) = 0$. -/
def IsFaultFreeAt {ny : ℕ} (φ : ℝ → Fin ny → ℝ)
    (ζ : ℝ → EuclideanSpace ℝ (Fin ny)) (t : ℝ) : Prop :=
  (∀ i, φ t i = 1) ∧ ζ t = 0

theorem isFaultFreeAt_def {ny : ℕ} (φ : ℝ → Fin ny → ℝ)
    (ζ : ℝ → EuclideanSpace ℝ (Fin ny)) (t : ℝ) :
    IsFaultFreeAt φ ζ t = ((∀ i, φ t i = 1) ∧ ζ t = 0) := by rfl

@[simp, grind =] theorem isFaultFreeAt_iff {ny : ℕ} {φ : ℝ → Fin ny → ℝ}
    {ζ : ℝ → EuclideanSpace ℝ (Fin ny)} {t : ℝ} :
    IsFaultFreeAt φ ζ t ↔ (∀ i, φ t i = 1) ∧ ζ t = 0 := by rfl

/-- All sensors are fault-free at every time `t`. -/
def IsFaultFree {ny : ℕ} (φ : ℝ → Fin ny → ℝ) (ζ : ℝ → EuclideanSpace ℝ (Fin ny)) : Prop :=
  ∀ t, IsFaultFreeAt φ ζ t

theorem isFaultFree_def {ny : ℕ} (φ : ℝ → Fin ny → ℝ) (ζ : ℝ → EuclideanSpace ℝ (Fin ny)) :
    IsFaultFree φ ζ = ∀ t, IsFaultFreeAt φ ζ t := by rfl

@[simp, grind =] theorem isFaultFree_iff {ny : ℕ} {φ : ℝ → Fin ny → ℝ}
    {ζ : ℝ → EuclideanSpace ℝ (Fin ny)} :
    IsFaultFree φ ζ ↔ ∀ t, (∀ i, φ t i = 1) ∧ ζ t = 0 := by rfl

/-- Measured output $y(t)$ with coordinate $y_i(t) = \phi_i(t)(h_i(x(t)) + v_i(t) + \zeta_i(t))$
combining sensor failure indicators $\phi$, measurement noise $v$, and degradation $\zeta$. -/
def measuredOutput {nx ny : ℕ}
    (h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
    (φ : ℝ → Fin ny → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin nx))
    (v ζ : ℝ → EuclideanSpace ℝ (Fin ny)) (t : ℝ) : EuclideanSpace ℝ (Fin ny) :=
  WithLp.toLp 2 (fun i ↦ φ t i * (h (x t) i + v t i + ζ t i))

theorem measuredOutput_def {nx ny : ℕ}
    (h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
    (φ : ℝ → Fin ny → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin nx))
    (v ζ : ℝ → EuclideanSpace ℝ (Fin ny)) (t : ℝ) :
    measuredOutput h φ x v ζ t =
      WithLp.toLp 2 (fun i ↦ φ t i * (h (x t) i + v t i + ζ t i)) := by rfl

@[simp, grind =] theorem measuredOutput_apply {nx ny : ℕ}
    (h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
    (φ : ℝ → Fin ny → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin nx))
    (v ζ : ℝ → EuclideanSpace ℝ (Fin ny)) (t : ℝ) (i : Fin ny) :
    measuredOutput h φ x v ζ t i = φ t i * (h (x t) i + v t i + ζ t i) := by rfl

/-- When all sensors are fault-free at time `t`, the measured output simplifies to
$h(x(t)) + v(t)$. -/
theorem measuredOutput_of_isFaultFreeAt {nx ny : ℕ}
    (h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
    (φ : ℝ → Fin ny → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin nx))
    (v ζ : ℝ → EuclideanSpace ℝ (Fin ny)) {t : ℝ} (hff : IsFaultFreeAt φ ζ t) :
    measuredOutput h φ x v ζ t = h (x t) + v t := by
  ext i
  simp [hff.1 i, hff.2]

end SystemAndFaults

/-! ## 2. Essential Boundedness and Bounded Noise Effect -/

section NoiseBounds

/-- Essential boundedness of a vector signal in $L^\infty(\mathbb{R}; \mathbb{R}^d)$ with respect
to Lebesgue measure: $\|u\|_{L^\infty} \le M$. -/
def IsEssBounded {d : ℕ} (u : ℝ → EuclideanSpace ℝ (Fin d)) (M : ℝ) : Prop :=
  eLpNorm u ⊤ volume ≤ ENNReal.ofReal M

theorem isEssBounded_def {d : ℕ} (u : ℝ → EuclideanSpace ℝ (Fin d)) (M : ℝ) :
    IsEssBounded u M = (eLpNorm u ⊤ volume ≤ ENNReal.ofReal M) := by rfl

@[simp, grind =] theorem isEssBounded_iff {d : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin d)} {M : ℝ} :
    IsEssBounded u M ↔ eLpNorm u ⊤ volume ≤ ENNReal.ofReal M := by rfl

/-- Coordinate-wise essential boundedness of a vector signal in $L^\infty(\mathbb{R})$ with respect
to Lebesgue measure: $\|v_i\|_{L^\infty} \le M$ for every coordinate `i`. -/
def IsCoordEssBounded {d : ℕ} (v : ℝ → EuclideanSpace ℝ (Fin d)) (M : ℝ) : Prop :=
  ∀ i : Fin d, eLpNorm (fun t ↦ v t i) ⊤ volume ≤ ENNReal.ofReal M

theorem isCoordEssBounded_def {d : ℕ} (v : ℝ → EuclideanSpace ℝ (Fin d)) (M : ℝ) :
    IsCoordEssBounded v M =
      ∀ i : Fin d, eLpNorm (fun t ↦ v t i) ⊤ volume ≤ ENNReal.ofReal M := by rfl

@[simp, grind =] theorem isCoordEssBounded_iff {d : ℕ}
    {v : ℝ → EuclideanSpace ℝ (Fin d)} {M : ℝ} :
    IsCoordEssBounded v M ↔
      ∀ i : Fin d, eLpNorm (fun t ↦ v t i) ⊤ volume ≤ ENNReal.ofReal M := by rfl

/-- An essentially bounded signal with nonnegative bound `M` satisfies $\|u(t)\| \le M$ almost
everywhere. -/
theorem IsEssBounded.ae_norm_le {d : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin d)} {M : ℝ}
    (hu : IsEssBounded u M) (hM : 0 ≤ M) :
    ∀ᵐ t ∂volume, ‖u t‖ ≤ M := by
  have hle : eLpNormEssSup u volume ≤ ENNReal.ofReal M :=
    eLpNormEssSup_le_eLpNorm_top.trans hu
  filter_upwards [ae_le_eLpNormEssSup (f := u) (μ := volume)] with t ht
  have h1 : ENNReal.ofReal ‖u t‖ ≤ ENNReal.ofReal M := by
    rw [ofReal_norm]
    exact ht.trans hle
  exact (ENNReal.ofReal_le_ofReal_iff hM).mp h1

/-- Essential boundedness of a Euclidean vector signal implies coordinate-wise essential
boundedness with the same bound. -/
theorem IsEssBounded.isCoordEssBounded {d : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin d)} {M : ℝ}
    (hu : IsEssBounded u M) : IsCoordEssBounded u M := by
  have hne : eLpNorm u ⊤ volume ≠ ⊤ :=
    (hu.trans_lt ENNReal.ofReal_lt_top).ne
  have hm : AEStronglyMeasurable u volume := aestronglyMeasurable_of_eLpNorm_ne_top hne
  intro i
  have hmi : AEStronglyMeasurable (fun t ↦ u t i) volume :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_aestronglyMeasurable hm
  exact (eLpNorm_mono hmi fun t ↦ PiLp.norm_apply_le (u t) i).trans hu

/-- A coordinate-wise essentially bounded signal with nonnegative bound `M` satisfies
$|v_i(t)| \le M$ almost everywhere for each coordinate `i`. -/
theorem IsCoordEssBounded.ae_abs_apply_le {d : ℕ} {v : ℝ → EuclideanSpace ℝ (Fin d)} {M : ℝ}
    (hv : IsCoordEssBounded v M) (hM : 0 ≤ M) :
    ∀ i : Fin d, ∀ᵐ t ∂volume, |v t i| ≤ M := by
  intro i
  have hle : eLpNormEssSup (fun t ↦ v t i) volume ≤ ENNReal.ofReal M :=
    eLpNormEssSup_le_eLpNorm_top.trans (hv i)
  filter_upwards [ae_le_eLpNormEssSup (f := fun t ↦ v t i) (μ := volume)] with t ht
  have h1 : ENNReal.ofReal |v t i| ≤ ENNReal.ofReal M := by
    rw [← Real.norm_eq_abs, ofReal_norm]
    exact ht.trans hle
  exact (ENNReal.ofReal_le_ofReal_iff hM).mp h1

/-- An a.e. strongly measurable signal bounded pointwise in norm by `M` is essentially bounded by
`M`. -/
theorem IsEssBounded.of_forall_norm_le {d : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin d)} {M : ℝ}
    (hu : AEStronglyMeasurable u volume) (hbound : ∀ t, ‖u t‖ ≤ M) :
    IsEssBounded u M := by
  rw [isEssBounded_def, eLpNorm_exponent_top hu]
  exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall hbound)

/-- A continuous signal that is essentially bounded by a nonnegative `M` satisfies $\|u(t)\| \le M$
at every time `t`. -/
theorem IsEssBounded.norm_le_of_continuous {d : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin d)} {M : ℝ}
    (hu : IsEssBounded u M) (hM : 0 ≤ M) (hcont : Continuous u) :
    ∀ t, ‖u t‖ ≤ M := by
  have hdense : Dense {t : ℝ | ‖u t‖ ≤ M} := Measure.dense_of_ae (hu.ae_norm_le hM)
  have hclosed : IsClosed {t : ℝ | ‖u t‖ ≤ M} := isClosed_le hcont.norm continuous_const
  have huniv : {t : ℝ | ‖u t‖ ≤ M} = univ := by
    rw [← hclosed.closure_eq, hdense.closure_eq]
  intro t
  have ht : t ∈ {t : ℝ | ‖u t‖ ≤ M} := huniv.symm ▸ mem_univ t
  exact ht

/-- The Euclidean norm of a vector in $\mathbb{R}^d$ whose coordinates have absolute value at most
`M ≥ 0` is bounded by $\sqrt{d} M$. -/
theorem norm_le_sqrt_mul_of_forall_abs_le {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} {M : ℝ}
    (hM : 0 ≤ M) (hv : ∀ i, |v i| ≤ M) :
    ‖v‖ ≤ Real.sqrt (d : ℝ) * M := by
  rw [EuclideanSpace.norm_eq]
  calc
    Real.sqrt (∑ i : Fin d, ‖v i‖ ^ 2)
        ≤ Real.sqrt (∑ _i : Fin d, M ^ 2) := by
          apply Real.sqrt_le_sqrt
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (v i), hv i]) (hv i)
    _ = Real.sqrt ((d : ℝ) * M ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ = Real.sqrt (d : ℝ) * Real.sqrt (M ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) (M ^ 2)
    _ = Real.sqrt (d : ℝ) * M := by rw [Real.sqrt_sq hM]

/-- A coordinate-wise essentially bounded signal in $\mathbb{R}^d$ with bound `M ≥ 0` satisfies
$\|v(t)\| \le \sqrt{d} M$ almost everywhere. -/
theorem IsCoordEssBounded.ae_norm_le_sqrt_mul {d : ℕ} {v : ℝ → EuclideanSpace ℝ (Fin d)} {M : ℝ}
    (hv : IsCoordEssBounded v M) (hM : 0 ≤ M) :
    ∀ᵐ t ∂volume, ‖v t‖ ≤ Real.sqrt (d : ℝ) * M := by
  have hall : ∀ᵐ t ∂volume, ∀ i : Fin d, |v t i| ≤ M :=
    ae_all_iff.mpr (hv.ae_abs_apply_le hM)
  exact hall.mono fun _ ht ↦ norm_le_sqrt_mul_of_forall_abs_le hM ht

/-- Bounded effect of process noise on state trajectories: $\psi$ is a class-$\mathcal{K}_\infty$
function and $\|x(t) - \bar{x}(t)\| \le \psi(\bar{w})$ for all $t \ge 0$. -/
def HasBoundedNoiseEffect {nx : ℕ} (x xBar : ℝ → EuclideanSpace ℝ (Fin nx))
    (ψ : ℝ → ℝ) (wBar : ℝ) : Prop :=
  ODE.IsClassKInf ψ ∧ ∀ t, 0 ≤ t → ‖x t - xBar t‖ ≤ ψ wBar

theorem hasBoundedNoiseEffect_def {nx : ℕ} (x xBar : ℝ → EuclideanSpace ℝ (Fin nx))
    (ψ : ℝ → ℝ) (wBar : ℝ) :
    HasBoundedNoiseEffect x xBar ψ wBar =
      (ODE.IsClassKInf ψ ∧ ∀ t, 0 ≤ t → ‖x t - xBar t‖ ≤ ψ wBar) := by rfl

@[simp, grind =] theorem hasBoundedNoiseEffect_iff {nx : ℕ}
    {x xBar : ℝ → EuclideanSpace ℝ (Fin nx)} {ψ : ℝ → ℝ} {wBar : ℝ} :
    HasBoundedNoiseEffect x xBar ψ wBar ↔
      ((ContinuousOn ψ (Ici 0) ∧ ψ 0 = 0 ∧ StrictMonoOn ψ (Ici 0)) ∧
        Tendsto ψ atTop atTop) ∧
      ∀ t, 0 ≤ t → ‖x t - xBar t‖ ≤ ψ wBar := by rfl

/-- Extract the class-$\mathcal{K}_\infty$ property from `HasBoundedNoiseEffect`. -/
theorem HasBoundedNoiseEffect.isClassKInf {nx : ℕ} {x xBar : ℝ → EuclideanSpace ℝ (Fin nx)}
    {ψ : ℝ → ℝ} {wBar : ℝ} (h : HasBoundedNoiseEffect x xBar ψ wBar) :
    ODE.IsClassKInf ψ := h.1

/-- Extract the pointwise trajectory deviation bound from `HasBoundedNoiseEffect`. -/
theorem HasBoundedNoiseEffect.norm_sub_le {nx : ℕ} {x xBar : ℝ → EuclideanSpace ℝ (Fin nx)}
    {ψ : ℝ → ℝ} {wBar : ℝ} (h : HasBoundedNoiseEffect x xBar ψ wBar) {t : ℝ} (ht : 0 ≤ t) :
    ‖x t - xBar t‖ ≤ ψ wBar := h.2 t ht

end NoiseBounds

/-! ## 3. NN-KKL Observer, Uniform Injectivity, and Approximation Errors -/

section ObserverAndTransformations

/-- An observer trajectory $\hat{z}$ satisfies the linear observer ODE
$\dot{\hat{z}}(t) = A \hat{z}(t) + B y(t)$ for all $t \ge 0$. -/
def IsObserverTrajectory {ny nz : ℕ}
    (A : Matrix (Fin nz) (Fin nz) ℝ) (B : Matrix (Fin nz) (Fin ny) ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin ny)) (zHat : ℝ → EuclideanSpace ℝ (Fin nz)) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt zHat (A.toEuclideanLin (zHat t) + B.toEuclideanLin (y t)) t

theorem isObserverTrajectory_def {ny nz : ℕ}
    (A : Matrix (Fin nz) (Fin nz) ℝ) (B : Matrix (Fin nz) (Fin ny) ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin ny)) (zHat : ℝ → EuclideanSpace ℝ (Fin nz)) :
    IsObserverTrajectory A B y zHat =
      ∀ t, 0 ≤ t → HasDerivAt zHat (A.toEuclideanLin (zHat t) + B.toEuclideanLin (y t)) t := by rfl

@[simp, grind =] theorem isObserverTrajectory_iff {ny nz : ℕ}
    {A : Matrix (Fin nz) (Fin nz) ℝ} {B : Matrix (Fin nz) (Fin ny) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin ny)} {zHat : ℝ → EuclideanSpace ℝ (Fin nz)} :
    IsObserverTrajectory A B y zHat ↔
      ∀ t, 0 ≤ t → HasDerivAt zHat (A.toEuclideanLin (zHat t) + B.toEuclideanLin (y t)) t := by rfl

/-- Uniform injectivity of a map `T` on a set `S` with class-$\mathcal{K}$ modulus `ρ`:
for all `x, y ∈ S`, $\|x - y\| \le \rho(\|T(x) - T(y)\|)$. -/
def IsUniformlyInjectiveOn {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (S : Set E) (T : E → F) (ρ : ℝ → ℝ) : Prop :=
  ODE.IsClassK ρ ∧ ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ ρ ‖T x - T y‖

theorem isUniformlyInjectiveOn_def {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] (S : Set E) (T : E → F) (ρ : ℝ → ℝ) :
    IsUniformlyInjectiveOn S T ρ =
      (ODE.IsClassK ρ ∧ ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ ρ ‖T x - T y‖) := by rfl

@[simp, grind =] theorem isUniformlyInjectiveOn_iff {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {S : Set E} {T : E → F} {ρ : ℝ → ℝ} :
    IsUniformlyInjectiveOn S T ρ ↔
      (ContinuousOn ρ (Ici 0) ∧ ρ 0 = 0 ∧ StrictMonoOn ρ (Ici 0)) ∧
      ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ ρ ‖T x - T y‖ := by rfl

/-- Extract the class-$\mathcal{K}$ property of the modulus from `IsUniformlyInjectiveOn`. -/
theorem IsUniformlyInjectiveOn.isClassK {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {S : Set E} {T : E → F} {ρ : ℝ → ℝ}
    (h : IsUniformlyInjectiveOn S T ρ) : ODE.IsClassK ρ := h.1

/-- Extract the pairwise distance estimate from `IsUniformlyInjectiveOn`. -/
theorem IsUniformlyInjectiveOn.norm_sub_le {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {S : Set E} {T : E → F} {ρ : ℝ → ℝ}
    (h : IsUniformlyInjectiveOn S T ρ) {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ‖x - y‖ ≤ ρ ‖T x - T y‖ := h.2 x hx y hy

/-- Uniform injectivity is preserved when restricting to a subset. -/
theorem IsUniformlyInjectiveOn.mono {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {S S' : Set E} {T : E → F} {ρ : ℝ → ℝ}
    (h : IsUniformlyInjectiveOn S T ρ) (hsub : S' ⊆ S) :
    IsUniformlyInjectiveOn S' T ρ :=
  ⟨h.1, fun x hx y hy ↦ h.2 x (hsub hx) y (hsub hy)⟩

/-- Every uniformly injective map on a subset of a normed group is injective on that subset. -/
theorem IsUniformlyInjectiveOn.injOn {E F : Type*} [NormedAddCommGroup E]
    [SeminormedAddCommGroup F] {S : Set E} {T : E → F} {ρ : ℝ → ℝ}
    (h : IsUniformlyInjectiveOn S T ρ) : Set.InjOn T S := by
  intro x hx y hy hxy
  have hle : ‖x - y‖ ≤ 0 := by
    calc
      ‖x - y‖ ≤ ρ ‖T x - T y‖ := h.2 x hx y hy
      _ = ρ 0 := by rw [hxy, sub_self, norm_zero]
      _ = 0 := h.1.map_zero
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))

/-- Forward transformation approximation error
$\xi(x) = \mathcal{T}(x) - \hat{\mathcal{T}}_\theta(x)$. -/
def approxError {nx nz : ℕ}
    (T THat : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nz))
    (x : EuclideanSpace ℝ (Fin nx)) : EuclideanSpace ℝ (Fin nz) :=
  T x - THat x

theorem approxError_def {nx nz : ℕ}
    (T THat : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nz))
    (x : EuclideanSpace ℝ (Fin nx)) :
    approxError T THat x = T x - THat x := by rfl

@[simp, grind =] theorem approxError_apply {nx nz : ℕ}
    (T THat : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nz))
    (x : EuclideanSpace ℝ (Fin nx)) (i : Fin nz) :
    approxError T THat x i = T x i - THat x i := by rfl

@[simp] theorem approxError_self {nx nz : ℕ}
    (T : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nz))
    (x : EuclideanSpace ℝ (Fin nx)) :
    approxError T T x = 0 := sub_self (T x)

/-- Inverse transformation approximation error
$\xi^*(z) = \mathcal{T}^*(z) - \hat{\mathcal{T}}^*_\eta(z)$. -/
def invApproxError {nx nz : ℕ}
    (TStar TStarHat : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin nx))
    (z : EuclideanSpace ℝ (Fin nz)) : EuclideanSpace ℝ (Fin nx) :=
  TStar z - TStarHat z

theorem invApproxError_def {nx nz : ℕ}
    (TStar TStarHat : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin nx))
    (z : EuclideanSpace ℝ (Fin nz)) :
    invApproxError TStar TStarHat z = TStar z - TStarHat z := by rfl

@[simp, grind =] theorem invApproxError_apply {nx nz : ℕ}
    (TStar TStarHat : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin nx))
    (z : EuclideanSpace ℝ (Fin nz)) (i : Fin nx) :
    invApproxError TStar TStarHat z i = TStar z i - TStarHat z i := by rfl

@[simp] theorem invApproxError_self {nx nz : ℕ}
    (TStar : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin nx))
    (z : EuclideanSpace ℝ (Fin nz)) :
    invApproxError TStar TStar z = 0 := sub_self (TStar z)

/-- Euclidean norm of the forward transformation approximation error
$\|\mathcal{T}(x) - \hat{\mathcal{T}}_\theta(x)\|$. -/
noncomputable def approxErrorNorm {nx nz : ℕ}
    (T THat : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nz))
    (x : EuclideanSpace ℝ (Fin nx)) : ℝ :=
  ‖T x - THat x‖

theorem approxErrorNorm_def {nx nz : ℕ}
    (T THat : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nz))
    (x : EuclideanSpace ℝ (Fin nx)) :
    approxErrorNorm T THat x = ‖T x - THat x‖ := by rfl

theorem approxErrorNorm_eq_norm {nx nz : ℕ}
    (T THat : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nz))
    (x : EuclideanSpace ℝ (Fin nx)) :
    approxErrorNorm T THat x = ‖approxError T THat x‖ := by rfl

theorem approxErrorNorm_nonneg {nx nz : ℕ}
    (T THat : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nz))
    (x : EuclideanSpace ℝ (Fin nx)) :
    0 ≤ approxErrorNorm T THat x := norm_nonneg _

@[simp] theorem approxErrorNorm_self {nx nz : ℕ}
    (T : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nz))
    (x : EuclideanSpace ℝ (Fin nx)) :
    approxErrorNorm T T x = 0 := by
  rw [approxErrorNorm_def, sub_self, norm_zero]

/-- Euclidean norm of the inverse transformation approximation error
$\|\mathcal{T}^*(z) - \hat{\mathcal{T}}^*_\eta(z)\|$. -/
noncomputable def invApproxErrorNorm {nx nz : ℕ}
    (TStar TStarHat : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin nx))
    (z : EuclideanSpace ℝ (Fin nz)) : ℝ :=
  ‖TStar z - TStarHat z‖

theorem invApproxErrorNorm_def {nx nz : ℕ}
    (TStar TStarHat : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin nx))
    (z : EuclideanSpace ℝ (Fin nz)) :
    invApproxErrorNorm TStar TStarHat z = ‖TStar z - TStarHat z‖ := by rfl

theorem invApproxErrorNorm_eq_norm {nx nz : ℕ}
    (TStar TStarHat : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin nx))
    (z : EuclideanSpace ℝ (Fin nz)) :
    invApproxErrorNorm TStar TStarHat z = ‖invApproxError TStar TStarHat z‖ := by rfl

theorem invApproxErrorNorm_nonneg {nx nz : ℕ}
    (TStar TStarHat : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin nx))
    (z : EuclideanSpace ℝ (Fin nz)) :
    0 ≤ invApproxErrorNorm TStar TStarHat z := norm_nonneg _

@[simp] theorem invApproxErrorNorm_self {nx nz : ℕ}
    (TStar : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin nx))
    (z : EuclideanSpace ℝ (Fin nz)) :
    invApproxErrorNorm TStar TStar z = 0 := by
  rw [invApproxErrorNorm_def, sub_self, norm_zero]

end ObserverAndTransformations

/-! ## 4. Residuals, Differentiated Residuals, and Empirical Thresholds -/

section ResidualsAndThresholds

/-- Residual $r_i(t) = |y_i(t) - \hat{y}_i(t)|$ for sensor `i` at time `t`. -/
def sensorResidual {ny : ℕ} (y yHat : ℝ → EuclideanSpace ℝ (Fin ny))
    (i : Fin ny) (t : ℝ) : ℝ :=
  |y t i - yHat t i|

theorem sensorResidual_def {ny : ℕ} (y yHat : ℝ → EuclideanSpace ℝ (Fin ny))
    (i : Fin ny) (t : ℝ) :
    sensorResidual y yHat i t = |y t i - yHat t i| := by rfl

/-- Sensor residuals are nonnegative. -/
theorem sensorResidual_nonneg {ny : ℕ} (y yHat : ℝ → EuclideanSpace ℝ (Fin ny))
    (i : Fin ny) (t : ℝ) :
    0 ≤ sensorResidual y yHat i t := abs_nonneg _

/-- Under fault-free conditions at time `t`, the sensor residual equals
$|h_i(x(t)) + v_i(t) - \hat{y}_i(t)|$. -/
theorem sensorResidual_eq_of_isFaultFreeAt {nx ny : ℕ}
    (h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
    (φ : ℝ → Fin ny → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin nx))
    (v ζ yHat : ℝ → EuclideanSpace ℝ (Fin ny)) (i : Fin ny) {t : ℝ}
    (hff : IsFaultFreeAt φ ζ t) :
    sensorResidual (measuredOutput h φ x v ζ) yHat i t = |h (x t) i + v t i - yHat t i| := by
  rw [sensorResidual_def, measuredOutput_of_isFaultFreeAt h φ x v ζ hff, PiLp.add_apply]

/-- Differentiated residual $|(r(t_{\mathrm{curr}}) - r(t_{\mathrm{prev}})) / \delta|$ for step
size `δ`. -/
noncomputable def diffResidual (r : ℝ → ℝ) (tCurr tPrev δ : ℝ) : ℝ :=
  |(r tCurr - r tPrev) / δ|

theorem diffResidual_def (r : ℝ → ℝ) (tCurr tPrev δ : ℝ) :
    diffResidual r tCurr tPrev δ = |(r tCurr - r tPrev) / δ| := by rfl

/-- Differentiated residuals are nonnegative. -/
theorem diffResidual_nonneg (r : ℝ → ℝ) (tCurr tPrev δ : ℝ) :
    0 ≤ diffResidual r tCurr tPrev δ := abs_nonneg _

/-- For positive step size `δ` and nonnegative residual values, the differentiated residual is
bounded by $(r(t_{\mathrm{curr}}) + r(t_{\mathrm{prev}})) / \delta$. -/
theorem diffResidual_le_add_div {r : ℝ → ℝ} {tCurr tPrev δ : ℝ}
    (hδ : 0 < δ) (h1 : 0 ≤ r tCurr) (h2 : 0 ≤ r tPrev) :
    diffResidual r tCurr tPrev δ ≤ (r tCurr + r tPrev) / δ := by
  rw [diffResidual_def, abs_div, abs_of_pos hδ]
  gcongr
  exact (abs_sub (r tCurr) (r tPrev)).trans (by rw [abs_of_nonneg h1, abs_of_nonneg h2])

/-- Empirical threshold $r_\Delta = \max_{i, j, k \in [c, T]} \tilde{r}_i^j(t_k)$ for
differentiated residuals over `ny` sensors, `p` test trajectories, and sample indices
$k \in \{c, \dots, T\}$. -/
def empiricalDiffThreshold {ny p : ℕ} (rDiff : Fin ny → Fin p → ℕ → ℝ)
    (c T : ℕ) (hny : 0 < ny) (hp : 0 < p) (hcT : c ≤ T) : ℝ :=
  (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.Icc c T)).sup'
    (Finset.Nonempty.product
      ⟨⟨0, hny⟩, Finset.mem_univ _⟩
      (Finset.Nonempty.product ⟨⟨0, hp⟩, Finset.mem_univ _⟩
        ⟨c, Finset.mem_Icc.mpr ⟨le_rfl, hcT⟩⟩))
    (fun idx : Fin ny × Fin p × ℕ ↦ rDiff idx.1 idx.2.1 idx.2.2)

theorem empiricalDiffThreshold_def {ny p : ℕ} (rDiff : Fin ny → Fin p → ℕ → ℝ)
    (c T : ℕ) (hny : 0 < ny) (hp : 0 < p) (hcT : c ≤ T) :
    empiricalDiffThreshold rDiff c T hny hp hcT =
      (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.Icc c T)).sup'
        (Finset.Nonempty.product
          ⟨⟨0, hny⟩, Finset.mem_univ _⟩
          (Finset.Nonempty.product ⟨⟨0, hp⟩, Finset.mem_univ _⟩
            ⟨c, Finset.mem_Icc.mpr ⟨le_rfl, hcT⟩⟩))
        (fun idx : Fin ny × Fin p × ℕ ↦ rDiff idx.1 idx.2.1 idx.2.2) := by rfl

/-- Every differentiated residual in the steady-state test window is bounded by the empirical
threshold `empiricalDiffThreshold`. -/
theorem le_empiricalDiffThreshold {ny p : ℕ} (rDiff : Fin ny → Fin p → ℕ → ℝ)
    {c T : ℕ} (hny : 0 < ny) (hp : 0 < p) (hcT : c ≤ T)
    (i : Fin ny) (j : Fin p) {k : ℕ} (hck : c ≤ k) (hkT : k ≤ T) :
    rDiff i j k ≤ empiricalDiffThreshold rDiff c T hny hp hcT := by
  rw [empiricalDiffThreshold_def]
  let f : Fin ny × Fin p × ℕ → ℝ := fun idx ↦ rDiff idx.1 idx.2.1 idx.2.2
  have hmem : (i, (j, k)) ∈ Finset.univ ×ˢ (Finset.univ ×ˢ Finset.Icc c T) :=
    Finset.mem_product.mpr ⟨Finset.mem_univ i,
      Finset.mem_product.mpr ⟨Finset.mem_univ j, Finset.mem_Icc.mpr ⟨hck, hkT⟩⟩⟩
  exact Finset.le_sup' f hmem

/-- Characterization of upper bounds on `empiricalDiffThreshold`. -/
theorem empiricalDiffThreshold_le_iff {ny p : ℕ} (rDiff : Fin ny → Fin p → ℕ → ℝ)
    {c T : ℕ} (hny : 0 < ny) (hp : 0 < p) (hcT : c ≤ T) {M : ℝ} :
    empiricalDiffThreshold rDiff c T hny hp hcT ≤ M ↔
      ∀ (i : Fin ny) (j : Fin p) (k : ℕ), c ≤ k → k ≤ T → rDiff i j k ≤ M := by
  rw [empiricalDiffThreshold_def, Finset.sup'_le_iff]
  constructor
  · intro h i j k hck hkT
    exact h (i, (j, k)) (Finset.mem_product.mpr ⟨Finset.mem_univ i,
      Finset.mem_product.mpr ⟨Finset.mem_univ j, Finset.mem_Icc.mpr ⟨hck, hkT⟩⟩⟩)
  · intro h idx hidx
    rcases Finset.mem_product.mp hidx with ⟨_, hjk⟩
    rcases Finset.mem_product.mp hjk with ⟨_, hk⟩
    rcases Finset.mem_Icc.mp hk with ⟨hck, hkT⟩
    exact h idx.1 idx.2.1 idx.2.2 hck hkT

/-- If all differentiated residuals in the steady-state test window are nonnegative, then the
empirical threshold is nonnegative. -/
theorem empiricalDiffThreshold_nonneg {ny p : ℕ} (rDiff : Fin ny → Fin p → ℕ → ℝ)
    {c T : ℕ} (hny : 0 < ny) (hp : 0 < p) (hcT : c ≤ T)
    (hnonneg : ∀ (i : Fin ny) (j : Fin p) (k : ℕ), c ≤ k → k ≤ T → 0 ≤ rDiff i j k) :
    0 ≤ empiricalDiffThreshold rDiff c T hny hp hcT :=
  (hnonneg ⟨0, hny⟩ ⟨0, hp⟩ c le_rfl hcT).trans
    (le_empiricalDiffThreshold rDiff hny hp hcT ⟨0, hny⟩ ⟨0, hp⟩ le_rfl hcT)

/-- Maximum forward approximation error
$\hat{\epsilon} = \max_{x \in \mathcal{X}_{\mathrm{test}}, z \in \mathcal{Z}_{\mathrm{test}}}
\|z - \hat{\mathcal{T}}_\theta(x)\|$ over finite nonempty test datasets. -/
noncomputable def testApproxErrorMax {nx nz : ℕ}
    (THat : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nz))
    (Xtest : Finset (EuclideanSpace ℝ (Fin nx)))
    (Ztest : Finset (EuclideanSpace ℝ (Fin nz)))
    (hX : Xtest.Nonempty) (hZ : Ztest.Nonempty) : ℝ :=
  (Xtest ×ˢ Ztest).sup' (hX.product hZ) (fun p ↦ ‖p.2 - THat p.1‖)

theorem testApproxErrorMax_def {nx nz : ℕ}
    (THat : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nz))
    (Xtest : Finset (EuclideanSpace ℝ (Fin nx)))
    (Ztest : Finset (EuclideanSpace ℝ (Fin nz)))
    (hX : Xtest.Nonempty) (hZ : Ztest.Nonempty) :
    testApproxErrorMax THat Xtest Ztest hX hZ =
      (Xtest ×ˢ Ztest).sup' (hX.product hZ) (fun p ↦ ‖p.2 - THat p.1‖) := by rfl

/-- Each test pair `(x, z)` has forward error bounded by `testApproxErrorMax`. -/
theorem le_testApproxErrorMax {nx nz : ℕ}
    (THat : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nz))
    {Xtest : Finset (EuclideanSpace ℝ (Fin nx))}
    {Ztest : Finset (EuclideanSpace ℝ (Fin nz))}
    (hX : Xtest.Nonempty) (hZ : Ztest.Nonempty)
    {x : EuclideanSpace ℝ (Fin nx)} {z : EuclideanSpace ℝ (Fin nz)}
    (hx : x ∈ Xtest) (hz : z ∈ Ztest) :
    ‖z - THat x‖ ≤ testApproxErrorMax THat Xtest Ztest hX hZ := by
  rw [testApproxErrorMax_def]
  have hle : ∀ p ∈ Xtest ×ˢ Ztest,
      ‖p.2 - THat p.1‖ ≤ testApproxErrorMax THat Xtest Ztest hX hZ :=
    (Finset.sup'_le_iff (hX.product hZ) (fun p ↦ ‖p.2 - THat p.1‖)).1
      (le_refl (testApproxErrorMax THat Xtest Ztest hX hZ))
  exact hle (x, z) (Finset.mem_product.mpr ⟨hx, hz⟩)

/-- `testApproxErrorMax` is nonnegative. -/
theorem testApproxErrorMax_nonneg {nx nz : ℕ}
    (THat : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nz))
    {Xtest : Finset (EuclideanSpace ℝ (Fin nx))}
    {Ztest : Finset (EuclideanSpace ℝ (Fin nz))}
    (hX : Xtest.Nonempty) (hZ : Ztest.Nonempty) :
    0 ≤ testApproxErrorMax THat Xtest Ztest hX hZ := by
  obtain ⟨x, hx⟩ := id hX
  obtain ⟨z, hz⟩ := id hZ
  exact (norm_nonneg _).trans (le_testApproxErrorMax THat hX hZ hx hz)

/-- Maximum inverse approximation error
$\hat{\epsilon}^* = \max_{x \in \mathcal{X}_{\mathrm{test}}, z \in \mathcal{Z}_{\mathrm{test}}}
\|x - \hat{\mathcal{T}}^*_\eta(z)\|$ over finite nonempty test datasets. -/
noncomputable def testInvApproxErrorMax {nx nz : ℕ}
    (TStarHat : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin nx))
    (Xtest : Finset (EuclideanSpace ℝ (Fin nx)))
    (Ztest : Finset (EuclideanSpace ℝ (Fin nz)))
    (hX : Xtest.Nonempty) (hZ : Ztest.Nonempty) : ℝ :=
  (Xtest ×ˢ Ztest).sup' (hX.product hZ) (fun p ↦ ‖p.1 - TStarHat p.2‖)

theorem testInvApproxErrorMax_def {nx nz : ℕ}
    (TStarHat : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin nx))
    (Xtest : Finset (EuclideanSpace ℝ (Fin nx)))
    (Ztest : Finset (EuclideanSpace ℝ (Fin nz)))
    (hX : Xtest.Nonempty) (hZ : Ztest.Nonempty) :
    testInvApproxErrorMax TStarHat Xtest Ztest hX hZ =
      (Xtest ×ˢ Ztest).sup' (hX.product hZ) (fun p ↦ ‖p.1 - TStarHat p.2‖) := by rfl

/-- Each test pair `(x, z)` has inverse error bounded by `testInvApproxErrorMax`. -/
theorem le_testInvApproxErrorMax {nx nz : ℕ}
    (TStarHat : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin nx))
    {Xtest : Finset (EuclideanSpace ℝ (Fin nx))}
    {Ztest : Finset (EuclideanSpace ℝ (Fin nz))}
    (hX : Xtest.Nonempty) (hZ : Ztest.Nonempty)
    {x : EuclideanSpace ℝ (Fin nx)} {z : EuclideanSpace ℝ (Fin nz)}
    (hx : x ∈ Xtest) (hz : z ∈ Ztest) :
    ‖x - TStarHat z‖ ≤ testInvApproxErrorMax TStarHat Xtest Ztest hX hZ := by
  rw [testInvApproxErrorMax_def]
  have hle : ∀ p ∈ Xtest ×ˢ Ztest,
      ‖p.1 - TStarHat p.2‖ ≤ testInvApproxErrorMax TStarHat Xtest Ztest hX hZ :=
    (Finset.sup'_le_iff (hX.product hZ) (fun p ↦ ‖p.1 - TStarHat p.2‖)).1
      (le_refl (testInvApproxErrorMax TStarHat Xtest Ztest hX hZ))
  exact hle (x, z) (Finset.mem_product.mpr ⟨hx, hz⟩)

/-- `testInvApproxErrorMax` is nonnegative. -/
theorem testInvApproxErrorMax_nonneg {nx nz : ℕ}
    (TStarHat : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin nx))
    {Xtest : Finset (EuclideanSpace ℝ (Fin nx))}
    {Ztest : Finset (EuclideanSpace ℝ (Fin nz))}
    (hX : Xtest.Nonempty) (hZ : Ztest.Nonempty) :
    0 ≤ testInvApproxErrorMax TStarHat Xtest Ztest hX hZ := by
  obtain ⟨x, hx⟩ := id hX
  obtain ⟨z, hz⟩ := id hZ
  exact (norm_nonneg _).trans (le_testInvApproxErrorMax TStarHat hX hZ hx hz)

end ResidualsAndThresholds

end Papers.arxiv_2304_08837
