module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Khanduri, Chengyin Li, Rafi Ibn
   Sultan, Yao Qiang, Joerg Kliewer, Dongxiao Zhu, "FedDRO: Federated Compositional Optimization
   for Distributionally Robust Learning", arXiv:2311.12652 (v1),
   https://arxiv.org/abs/2311.12652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12652.StochasticProcess
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Rademacher Stochastic Compositional Models

Constructs one-dimensional Euclidean calculus bridges, the non-Dirac uniform Rademacher probability
measure `rademacherMeasure` on `Bool`, a state-dependent two-client Rademacher compositional model
(`radNonDeg*`), and a state-independent additive-noise two-client Rademacher compositional model
(`radAdd*`) satisfying Assumptions 1–3 (`StochLipAssump`, `BoundedVarAssump`,
`BoundedHeteroAssump`) of arXiv:2311.12652v1 with strictly positive variance and client
heterogeneity under standard Lean axioms.

## Main declarations & source correspondence

* Sec. 3–4, Assumptions 1–3:
  - One-dimensional calculus and Rademacher measure: `vec1`, `rademacherMeasure`, `radSign`,
    `isProbabilityMeasure_rademacherMeasure`, `rademacherMeasure_ne_dirac`,
    `integrable_rademacherMeasure`, `integral_rademacherMeasure`, `integral_radSign_eq_zero`,
    `integral_radSign_sq_eq_one`.
  - State-dependent non-degenerate two-client model: `radNonDegH`, `radNonDegF`, `radNonDegG`,
    `radNonDegGradHStoch`, `radNonDegGStoch`, `radNonDegAdjJacGStoch`, `stochLipAssump_radNonDeg`,
    `boundedVarAssump_radNonDeg`, `boundedHeteroAssump_radNonDeg`,
    `fedCompositeObj_radNonDeg_nonneg`, `var_gradH_radNonDeg_pos`, `var_g_radNonDeg_pos`,
    `hetero_h_radNonDeg_pos`, `hetero_g_radNonDeg_pos`.
  - Additive-noise state-independent two-client model: `radAddGStoch`, `radAddAdjJacGStoch`,
    `radAddGStoch_sub_eq`, `stochLipAssump_radAdd`, `boundedVarAssump_radAdd`, `var_g_radAdd_pos`.
* Source discrepancies: None in this module.
-/

public section

open MeasureTheory
open scoped BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_2311_12652

local notation:max "ℝ^" n:max => EuclideanSpace ℝ (Fin n)

/-! ## Section 1: One-Dimensional Calculus Helpers and Rademacher Probability Measure -/

/-- Embedding of a real scalar into `EuclideanSpace ℝ (Fin 1)`. -/
def vec1 (u : ℝ) : ℝ^1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ u)

/-- Unfolding lemma for `vec1`. -/
theorem vec1_def (u : ℝ) : vec1 u = WithLp.toLp 2 (fun _ : Fin 1 ↦ u) := by rfl

/-- Coordinate evaluation of `vec1`. -/
@[simp] theorem vec1_apply (u : ℝ) (i : Fin 1) : vec1 u i = u := by rfl

/-- `vec1` maps $0$ to the zero vector. -/
@[simp] theorem vec1_zero : vec1 0 = 0 := by ext i; rfl

/-- Every vector in `ℝ^1` equals `vec1` applied to its $0$-th coordinate. -/
@[simp] theorem vec1_of_apply (x : ℝ^1) : vec1 (x 0) = x := by ext i; rw [Fin.eq_zero i]; rfl

/-- The Euclidean norm of `vec1 u` equals `|u|`. -/
@[simp] theorem norm_vec1 (u : ℝ) : ‖vec1 u‖ = |u| :=
  (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
    (by rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [sq])

/-- Distance in `ℝ^1` equals the absolute difference of $0$-th coordinates. -/
theorem norm_sub_fin1 (x₁ x₂ : ℝ^1) : ‖x₁ - x₂‖ = |x₁ 0 - x₂ 0| := by
  conv_lhs => rw [← vec1_of_apply (x₁ - x₂)]
  rw [norm_vec1]; rfl

/-- `vec1` preserves addition. -/
theorem vec1_add (a b : ℝ) : vec1 (a + b) = vec1 a + vec1 b := by ext i; rfl

/-- `vec1` preserves subtraction. -/
theorem vec1_sub (a b : ℝ) : vec1 (a - b) = vec1 a - vec1 b := by ext i; rfl

/-- Continuity of the $0$-th coordinate projection on `ℝ^1`. -/
theorem continuous_coord0 : Continuous (fun x : ℝ^1 ↦ x 0) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous

/-- Continuity of the scalar embedding `vec1`. -/
theorem continuous_vec1 : Continuous vec1 := by
  rw [show vec1 = fun u : ℝ ↦ u • vec1 1 from funext fun u ↦ by ext i; simp]
  exact continuous_id.smul continuous_const

/-- Difference of scalar multiples of the identity continuous linear map on `ℝ^1`. -/
theorem sub_smul_id_fin1 (a b : ℝ) :
    a • ContinuousLinearMap.id ℝ (ℝ^1) - b • ContinuousLinearMap.id ℝ (ℝ^1) =
      (a - b) • ContinuousLinearMap.id ℝ (ℝ^1) := by
  ext v i; simp; ring

/-- Operator norm of a scalar multiple of the identity map on `ℝ^1`. -/
theorem norm_smul_id_fin1 (a : ℝ) : ‖a • ContinuousLinearMap.id ℝ (ℝ^1)‖ = |a| := by
  have : Nontrivial (ℝ^1) :=
    ⟨⟨0, vec1 1, fun h ↦ by have := congrArg (fun v : ℝ^1 ↦ v 0) h; norm_num at this⟩⟩
  rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one]

private lemma hasFDerivAt_fin1_of_hasDerivAt {φ : ℝ → ℝ} {d : ℝ} (x : ℝ^1)
    (hφ : HasDerivAt φ d (x 0)) :
    HasFDerivAt (fun y : ℝ^1 ↦ φ (y 0)) (d • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x :=
  hφ.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt

/-- Euclidean gradient of a one-dimensional scalar function $y \mapsto \varphi(y_0)$. -/
theorem gradient_fin1_of_hasDerivAt {φ : ℝ → ℝ} {d : ℝ} (x : ℝ^1)
    (hφ : HasDerivAt φ d (x 0)) : gradient (fun y : ℝ^1 ↦ φ (y 0)) x = vec1 d := by
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [inner_gradient_left, (hasFDerivAt_fin1_of_hasDerivAt x hφ).fderiv]
  simp [PiLp.inner_apply, mul_comm]

private lemma hasFDerivAt_vec1_of_hasDerivAt {ψ : ℝ → ℝ} {c : ℝ} (x : ℝ^1)
    (hψ : HasDerivAt ψ c (x 0)) : HasFDerivAt (fun y : ℝ^1 ↦ vec1 (ψ (y 0)))
      (((ContinuousLinearMap.id ℝ ℝ).smulRight (vec1 1)).comp
        (c • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))) x := by
  convert ((ContinuousLinearMap.id ℝ ℝ).smulRight (vec1 1)).hasFDerivAt.comp x
    (hasFDerivAt_fin1_of_hasDerivAt x hψ) using 1; ext y i; simp

/-- Adjoint Jacobian of a one-dimensional vector function $y \mapsto \mathrm{vec1}(\psi(y_0))$. -/
theorem adjointJacobian_vec1_of_hasDerivAt {ψ : ℝ → ℝ} {c : ℝ} (x : ℝ^1)
    (hψ : HasDerivAt ψ c (x 0)) :
    adjointJacobian (fun y : ℝ^1 ↦ vec1 (ψ (y 0))) x = c • ContinuousLinearMap.id ℝ (ℝ^1) := by
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun u ↦ ?_
  rw [inner_adjointJacobian_left, (hasFDerivAt_vec1_of_hasDerivAt x hψ).fderiv]
  simp [PiLp.inner_apply, ContinuousLinearMap.smulRight_apply]; ring

/-- Adjoint Jacobian of scalar multiplication $z \mapsto c \cdot z$ on `ℝ^1`. -/
theorem adjointJacobian_smul_id (c : ℝ) (x : ℝ^1) :
    adjointJacobian (fun z : ℝ^1 ↦ c • z) x = c • ContinuousLinearMap.id ℝ (ℝ^1) := by
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun u ↦ ?_
  have hf : HasFDerivAt (fun z : ℝ^1 ↦ c • z) (c • ContinuousLinearMap.id ℝ (ℝ^1)) x :=
    (c • ContinuousLinearMap.id ℝ (ℝ^1)).hasFDerivAt
  rw [inner_adjointJacobian_left, hf.fderiv]; simp [PiLp.inner_apply]; ring

/-- Criterion for `IsLipschitzSmoothScalar` on `ℝ^1` from a Lipschitz scalar derivative. -/
theorem isLipschitzSmoothScalar_fin1 {φ φ' : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hd : ∀ t, HasDerivAt φ (φ' t) t) (hlip : ∀ t₁ t₂, |φ' t₁ - φ' t₂| ≤ L * |t₁ - t₂|) :
    IsLipschitzSmoothScalar (fun y : ℝ^1 ↦ φ (y 0)) L :=
  ⟨fun y ↦ (hasFDerivAt_fin1_of_hasDerivAt y (hd (y 0))).differentiableAt, hL, fun y₁ y₂ ↦ by
    rw [gradient_fin1_of_hasDerivAt y₁ (hd _), gradient_fin1_of_hasDerivAt y₂ (hd _), ← vec1_sub,
      norm_vec1, norm_sub_fin1]; exact hlip (y₁ 0) (y₂ 0)⟩

/-- Criterion for `IsLipschitzSmoothVec` on `ℝ^1` from a Lipschitz scalar derivative. -/
theorem isLipschitzSmoothVec_fin1 {ψ ψ' : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hd : ∀ t, HasDerivAt ψ (ψ' t) t) (hlip : ∀ t₁ t₂, |ψ' t₁ - ψ' t₂| ≤ L * |t₁ - t₂|) :
    IsLipschitzSmoothVec (fun y : ℝ^1 ↦ vec1 (ψ (y 0))) L :=
  ⟨fun y ↦ (hasFDerivAt_vec1_of_hasDerivAt y (hd (y 0))).differentiableAt, hL, fun y₁ y₂ ↦ by
    rw [adjointJacobian_vec1_of_hasDerivAt y₁ (hd _), adjointJacobian_vec1_of_hasDerivAt y₂ (hd _),
      sub_smul_id_fin1, norm_smul_id_fin1, norm_sub_fin1]; exact hlip (y₁ 0) (y₂ 0)⟩

/-- Criterion for `IsLipschitzFun` for scalar functions on `ℝ^1`. -/
theorem isLipschitzFun_fin1 {φ : ℝ → ℝ} {B : ℝ} (hB : 0 < B)
    (hlip : ∀ t₁ t₂, |φ t₁ - φ t₂| ≤ B * |t₁ - t₂|) : IsLipschitzFun (fun y : ℝ^1 ↦ φ (y 0)) B :=
  ⟨hB, fun y₁ y₂ ↦ by rw [Real.norm_eq_abs, norm_sub_fin1]; exact hlip (y₁ 0) (y₂ 0)⟩

/-- Orthogonal $L^2$ decomposition for independent sums on a product probability space when the
second summand has zero mean. -/
theorem integral_prod_add_sq {α β E : Type*} [instα : MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {u : α → E} {v : β → E}
    (hu : StronglyMeasurable u) (hv : StronglyMeasurable v)
    (hu2 : Integrable (fun a ↦ ‖u a‖ ^ 2) μ) (hv2 : Integrable (fun b ↦ ‖v b‖ ^ 2) ν)
    (hv0 : (∫ b, v b ∂ν) = 0) :
    (∫ q : α × β, ‖u q.1 + v q.2‖ ^ 2 ∂(μ.prod ν)) = (∫ a, ‖u a‖ ^ 2 ∂μ) + ∫ b, ‖v b‖ ^ 2 ∂ν := by
  have hint : Integrable (fun q : α × β ↦ inner ℝ (u q.1) (v q.2)) (μ.prod ν) :=
    integrable_inner_of_sq (hu.comp_measurable measurable_fst) (hv.comp_measurable measurable_snd)
      (hu2.comp_fst ν) (hv2.comp_snd μ)
  have hci : Integrable (fun q : α × β ↦ 2 * inner ℝ (u q.1) (v q.2)) (μ.prod ν) :=
    hint.const_mul 2
  have h1 : Integrable (fun q : α × β ↦ ‖u q.1‖ ^ 2 + 2 * inner ℝ (u q.1) (v q.2)) (μ.prod ν) :=
    (hu2.comp_fst ν).add hci
  have hcross : (∫ q : α × β, inner ℝ (u q.1) (v q.2) ∂(μ.prod ν)) = 0 := by
    rw [integral_prod _ hint]; exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun a ↦ by
      have hcomm := (innerSL ℝ (u a)).integral_comp_comm (integrable_of_norm_sq hv hv2)
      change (∫ b, innerSL ℝ (u a) (v b) ∂ν) = 0; rw [hcomm, hv0, map_zero])
  simp_rw [norm_add_sq_real]
  rw [integral_add h1 (hv2.comp_snd μ), integral_add (hu2.comp_fst ν) hci, integral_const_mul,
    hcross, mul_zero, add_zero, integral_fun_fst (μ := μ) (ν := ν) (fun a ↦ ‖u a‖ ^ 2),
    probReal_univ, one_smul, integral_fun_snd (μ := μ) (ν := ν) (fun b ↦ ‖v b‖ ^ 2),
    probReal_univ, one_smul]

/-- Uniform Rademacher probability measure $\frac{1}{2}\delta_{\mathrm{true}} +
\frac{1}{2}\delta_{\mathrm{false}}$ on `Bool`. -/
noncomputable def rademacherMeasure : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false

/-- Unfolding lemma for `rademacherMeasure`. -/
theorem rademacherMeasure_def : rademacherMeasure =
    (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false := by rfl

/-- Rademacher sign $\pm 1$ associated with a Boolean sample. -/
def radSign (b : Bool) : ℝ := if b then 1 else -1

/-- Unfolding lemma for `radSign`. -/
theorem radSign_def (b : Bool) : radSign b = if b then 1 else -1 := by rfl

/-- `radSign` at `true` equals $1$. -/
@[simp] theorem radSign_true : radSign true = 1 := by rfl

/-- `radSign` at `false` equals $-1$. -/
@[simp] theorem radSign_false : radSign false = -1 := by rfl

/-- The square of `radSign b` is identically $1$. -/
@[simp] theorem radSign_sq (b : Bool) : radSign b ^ 2 = 1 := by cases b <;> norm_num [radSign]

/-- The absolute value of `radSign b` is identically $1$. -/
@[simp] theorem abs_radSign (b : Bool) : |radSign b| = 1 := by cases b <;> norm_num [radSign]

/-- `rademacherMeasure` is a probability measure on `Bool`. -/
theorem isProbabilityMeasure_rademacherMeasure : IsProbabilityMeasure rademacherMeasure := by
  refine ⟨?_⟩; rw [rademacherMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
  simpa using ENNReal.add_halves 1

/-- `rademacherMeasure` is genuinely non-Dirac: it is distinct from every point mass on `Bool`. -/
theorem rademacherMeasure_ne_dirac (b : Bool) : rademacherMeasure ≠ Measure.dirac b := by
  intro h; have h1 := congrArg (fun μ : Measure Bool ↦ μ {true}) h
  rw [rademacherMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (MeasurableSet.singleton true),
    Measure.dirac_apply' _ (MeasurableSet.singleton true),
    Measure.dirac_apply' _ (MeasurableSet.singleton true)] at h1; cases b <;> simp at h1

/-- Every function on `Bool` into a normed group is integrable under `rademacherMeasure`. -/
theorem integrable_rademacherMeasure {E : Type*} [NormedAddCommGroup E] (φ : Bool → E) :
    Integrable φ rademacherMeasure := by
  have hlt : (1 / 2 : ENNReal) ≠ ⊤ := by simp
  rw [rademacherMeasure_def]; exact ((integrable_dirac (a := true) (by simp)).smul_measure
    hlt).add_measure ((integrable_dirac (a := false) (by simp)).smul_measure hlt)

/-- Closed-form Bochner expectation under `rademacherMeasure`. -/
theorem integral_rademacherMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (φ : Bool → E) :
    (∫ b, φ b ∂rademacherMeasure) = (1 / 2 : ℝ) • φ true + (1 / 2 : ℝ) • φ false := by
  have hm : ∀ b : Bool, rademacherMeasure.real {b} = 1 / 2 := fun b ↦ by
    rw [measureReal_def, rademacherMeasure_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (MeasurableSet.singleton b),
      Measure.dirac_apply' _ (MeasurableSet.singleton b)]; cases b <;> norm_num
  rw [integral_fintype (integrable_rademacherMeasure φ), Fintype.sum_bool, hm true, hm false]

/-- Closed-form real-valued expectation under `rademacherMeasure`. -/
theorem integral_rademacherMeasure_real (φ : Bool → ℝ) :
    (∫ b, φ b ∂rademacherMeasure) = (1 / 2) * φ true + (1 / 2) * φ false := by
  rw [integral_rademacherMeasure]; simp [smul_eq_mul]

/-- `radSign` has zero mean under `rademacherMeasure`. -/
@[simp] theorem integral_radSign_eq_zero : (∫ b, radSign b ∂rademacherMeasure) = 0 := by
  rw [integral_rademacherMeasure_real]; norm_num

/-- `radSign` has unit second moment under `rademacherMeasure`. -/
theorem integral_radSign_sq_eq_one : (∫ b, radSign b ^ 2 ∂rademacherMeasure) = 1 := by
  rw [integral_rademacherMeasure_real]; norm_num

/-! ## Section 2: State-Dependent Non-Degenerate Two-Client Rademacher Compositional Model -/

/-- Two-client local objectives $h_0(x) = 1 - \cos x_0 + \frac{1}{2}\sin x_0$,
$h_1(x) = 1 - \cos x_0 - \frac{1}{2}\sin x_0$. -/
noncomputable def radNonDegH (k : Fin 2) (x : ℝ^1) : ℝ :=
  1 - Real.cos (x 0) + (if k = 0 then (1 / 2 : ℝ) else -(1 / 2)) * Real.sin (x 0)

/-- Unfolding lemma for `radNonDegH`. -/
theorem radNonDegH_def (k : Fin 2) (x : ℝ^1) : radNonDegH k x =
    1 - Real.cos (x 0) + (if k = 0 then (1 / 2 : ℝ) else -(1 / 2)) * Real.sin (x 0) := by rfl

/-- Non-degenerate outer objective $f(y) = 1 - \cos y_0$. -/
noncomputable def radNonDegF (y : ℝ^1) : ℝ := 1 - Real.cos (y 0)

/-- Unfolding lemma for `radNonDegF`. -/
theorem radNonDegF_def (y : ℝ^1) : radNonDegF y = 1 - Real.cos (y 0) := by rfl

/-- Two-client inner mappings $g_0(x) = \frac{3}{4}\sin x_0$ and $g_1(x) = \frac{1}{4}\sin x_0$. -/
noncomputable def radNonDegG (k : Fin 2) (x : ℝ^1) : ℝ^1 :=
  vec1 ((if k = 0 then (3 / 4 : ℝ) else 1 / 4) * Real.sin (x 0))

/-- Unfolding lemma for `radNonDegG`. -/
theorem radNonDegG_def (k : Fin 2) (x : ℝ^1) :
    radNonDegG k x = vec1 ((if k = 0 then (3 / 4 : ℝ) else 1 / 4) * Real.sin (x 0)) := by rfl

/-- Rademacher stochastic gradient estimator for `radNonDegH`. -/
noncomputable def radNonDegGradHStoch (k : Fin 2) (x : ℝ^1) (b : Bool) : ℝ^1 :=
  gradient (radNonDegH k) x + vec1 ((1 / 2) * radSign b)

/-- Unfolding lemma for `radNonDegGradHStoch`. -/
theorem radNonDegGradHStoch_def (k : Fin 2) (x : ℝ^1) (b : Bool) :
    radNonDegGradHStoch k x b = gradient (radNonDegH k) x + vec1 ((1 / 2) * radSign b) := by rfl

/-- State-dependent Rademacher stochastic inner mapping estimator for `radNonDegG`. -/
noncomputable def radNonDegGStoch (k : Fin 2) (x : ℝ^1) (b : Bool) : ℝ^1 :=
  radNonDegG k x + vec1 ((1 / 4) * radSign b * (Real.sin (x 0) + 2))

/-- Unfolding lemma for `radNonDegGStoch`. -/
theorem radNonDegGStoch_def (k : Fin 2) (x : ℝ^1) (b : Bool) :
    radNonDegGStoch k x b =
      radNonDegG k x + vec1 ((1 / 4) * radSign b * (Real.sin (x 0) + 2)) := by rfl

/-- Exact samplewise adjoint Jacobian of `radNonDegGStoch`. -/
noncomputable def radNonDegAdjJacGStoch (k : Fin 2) (x : ℝ^1) (b : Bool) : ℝ^1 →L[ℝ] ℝ^1 :=
  (((if k = 0 then (3 / 4 : ℝ) else 1 / 4) + (1 / 4) * radSign b) * Real.cos (x 0)) •
    ContinuousLinearMap.id ℝ (ℝ^1)

/-- Unfolding lemma for `radNonDegAdjJacGStoch`. -/
theorem radNonDegAdjJacGStoch_def (k : Fin 2) (x : ℝ^1) (b : Bool) :
    radNonDegAdjJacGStoch k x b =
      (((if k = 0 then (3 / 4 : ℝ) else 1 / 4) + (1 / 4) * radSign b) * Real.cos (x 0)) •
        ContinuousLinearMap.id ℝ (ℝ^1) := by rfl

private lemma hasDerivAt_one_sub_cos (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 - Real.cos t) (Real.sin u) u := by
  convert (hasDerivAt_const u (1 : ℝ)).sub (Real.hasDerivAt_cos u) using 1; ring

private lemma hasDerivAt_radNonDegH_aux (s u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 - Real.cos t + s * Real.sin t) (Real.sin u + s * Real.cos u) u :=
  (hasDerivAt_one_sub_cos u).add ((Real.hasDerivAt_sin u).const_mul s)

private lemma gradient_radNonDegH (k : Fin 2) (x : ℝ^1) :
    gradient (radNonDegH k) x =
      vec1 (Real.sin (x 0) + (if k = 0 then (1 / 2 : ℝ) else -(1 / 2)) * Real.cos (x 0)) :=
  gradient_fin1_of_hasDerivAt x (hasDerivAt_radNonDegH_aux _ (x 0))

private lemma adjointJacobian_radNonDegG (k : Fin 2) (x : ℝ^1) :
    adjointJacobian (radNonDegG k) x =
      ((if k = 0 then (3 / 4 : ℝ) else 1 / 4) * Real.cos (x 0)) • ContinuousLinearMap.id ℝ (ℝ^1) :=
  adjointJacobian_vec1_of_hasDerivAt x ((Real.hasDerivAt_sin (x 0)).const_mul _)

/-- Lower-boundedness by $0$ of the federated composite objective on `radNonDeg*`. -/
theorem fedCompositeObj_radNonDeg_nonneg (x : ℝ^1) :
    0 ≤ fedCompositeObj radNonDegH radNonDegF radNonDegG x := by
  rw [fedCompositeObj_def, globalNonCompObj_def, radNonDegF_def, Fin.sum_univ_two]
  simp only [Fin.isValue, radNonDegH_def, ↓reduceIte, one_ne_zero]
  linarith [Real.cos_le_one (x 0), Real.cos_le_one ((globalInnerObj radNonDegG x) 0)]

/-- `radNonDegH` is not identically zero. -/
theorem radNonDegH_ne_zero : radNonDegH ≠ 0 := fun h ↦ by
  have := congrFun (congrFun h 0) (vec1 Real.pi); simp [radNonDegH_def] at this

/-- `radNonDegF` is not identically zero. -/
theorem radNonDegF_ne_zero : radNonDegF ≠ 0 := fun h ↦ by
  have := congrFun h (vec1 Real.pi); simp [radNonDegF_def] at this

/-- `radNonDegG` is not identically zero. -/
theorem radNonDegG_ne_zero : radNonDegG ≠ 0 := fun h ↦ by
  have := congrArg (fun v : ℝ^1 ↦ v 0) (congrFun (congrFun h 0) (vec1 (Real.pi / 2)))
  simp [radNonDegG_def] at this

/-- `StochLipAssump` holds on the state-dependent two-client Rademacher model. -/
theorem stochLipAssump_radNonDeg :
    StochLipAssump (fun _ : Fin 2 ↦ rademacherMeasure) radNonDegH radNonDegF radNonDegG
      radNonDegGStoch 1 2 1 1 1 := by
  refine ⟨isLipschitzSmoothScalar_fin1 zero_lt_one hasDerivAt_one_sub_cos fun t₁ t₂ ↦ by
      rw [one_mul]; exact Real.abs_sin_sub_sin_le t₁ t₂,
    fun k ↦ isLipschitzSmoothScalar_fin1 (by norm_num) (hasDerivAt_radNonDegH_aux _)
      fun t₁ t₂ ↦ ?_,
    fun k ↦ isLipschitzSmoothVec_fin1 zero_lt_one (fun t ↦ (Real.hasDerivAt_sin t).const_mul _)
      fun t₁ t₂ ↦ by
        rw [one_mul, ← mul_sub, abs_mul]
        have hc : |if k = 0 then (3 / 4 : ℝ) else 1 / 4| ≤ 1 := by split_ifs <;> norm_num
        nlinarith [Real.abs_cos_sub_cos_le t₁ t₂, abs_nonneg (Real.cos t₁ - Real.cos t₂)],
    isLipschitzFun_fin1 zero_lt_one fun t₁ t₂ ↦ by
      rw [one_mul, show 1 - Real.cos t₁ - (1 - Real.cos t₂) = Real.cos t₂ - Real.cos t₁ by ring,
        abs_sub_comm]; exact Real.abs_cos_sub_cos_le t₁ t₂,
    fun k ↦ ⟨zero_lt_one, fun _ _ ↦ integrable_rademacherMeasure _, fun x₁ x₂ ↦ ?_⟩⟩
  · set s : ℝ := if k = 0 then 1 / 2 else -(1 / 2)
    have hs : |s| = 1 / 2 := by dsimp [s]; split_ifs <;> norm_num
    calc |(Real.sin t₁ + s * Real.cos t₁) - (Real.sin t₂ + s * Real.cos t₂)|
        = |(Real.sin t₁ - Real.sin t₂) + s * (Real.cos t₁ - Real.cos t₂)| := by ring_nf
      _ ≤ |Real.sin t₁ - Real.sin t₂| + |s| * |Real.cos t₁ - Real.cos t₂| := by
        rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ 2 * |t₁ - t₂| := by
        rw [hs]; linarith [Real.abs_sin_sub_sin_le t₁ t₂, Real.abs_cos_sub_cos_le t₁ t₂,
          abs_nonneg (t₁ - t₂)]
  · have hpt : ∀ b : Bool, ‖radNonDegGStoch k x₁ b - radNonDegGStoch k x₂ b‖ ^ 2 ≤
        1 ^ 2 * ‖x₁ - x₂‖ ^ 2 := fun b ↦ by
      have hdiff : radNonDegGStoch k x₁ b - radNonDegGStoch k x₂ b =
          vec1 (((if k = 0 then (3 / 4 : ℝ) else 1 / 4) + (1 / 4) * radSign b) *
            (Real.sin (x₁ 0) - Real.sin (x₂ 0))) := by
        ext i; simp [radNonDegGStoch_def, radNonDegG_def]; split_ifs <;> ring
      rw [hdiff, norm_vec1, norm_sub_fin1, abs_mul]
      have hc : |(if k = 0 then (3 / 4 : ℝ) else 1 / 4) + (1 / 4) * radSign b| ≤ 1 := by
        fin_cases k <;> cases b <;> norm_num
      have hle := mul_le_mul hc (Real.abs_sin_sub_sin_le (x₁ 0) (x₂ 0)) (abs_nonneg _) zero_le_one
      exact (pow_le_pow_left₀ (by positivity) hle 2).trans_eq (by simp [sq_abs])
    rw [integral_rademacherMeasure_real]; linarith [hpt true, hpt false]

/-- `BoundedVarAssump` holds on the state-dependent two-client Rademacher model. -/
theorem boundedVarAssump_radNonDeg :
    BoundedVarAssump (fun _ : Fin 2 ↦ rademacherMeasure) (fun _ : Fin 2 ↦ rademacherMeasure)
      radNonDegH radNonDegG radNonDegGradHStoch radNonDegGStoch radNonDegAdjJacGStoch 1 1 := by
  have hsLip := stochLipAssump_radNonDeg
  refine
    { sigma_h_pos := zero_lt_one, sigma_g_pos := zero_lt_one
      joint_meas_grad_h := fun k ↦ stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
        (fun _ ↦ ((hsLip.smooth_h k).continuous_gradient).add continuous_const)
        fun _ ↦ StronglyMeasurable.of_discrete
      joint_meas_g := fun _ ↦ stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
        (fun _ ↦ by
          simp_rw [radNonDegGStoch_def, radNonDegG_def, ← vec1_add]
          exact continuous_vec1.comp ((continuous_const.mul (Real.continuous_sin.comp
            continuous_coord0)).add (continuous_const.mul
              ((Real.continuous_sin.comp continuous_coord0).add continuous_const))))
        fun _ ↦ StronglyMeasurable.of_discrete
      joint_meas_adjJac_g := fun _ ↦ stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
        (fun _ ↦ by
          simp_rw [radNonDegAdjJacGStoch_def]
          exact (continuous_const.mul (Real.continuous_cos.comp continuous_coord0)).smul
            continuous_const)
        fun _ ↦ StronglyMeasurable.of_discrete
      int_var_grad_h := fun _ _ ↦ integrable_rademacherMeasure _
      int_var_g := fun _ _ ↦ integrable_rademacherMeasure _
      int_var_adjJac_g := fun _ _ ↦ integrable_rademacherMeasure _
      unbiased_grad_h := fun _ _ ↦ by
        rw [integral_rademacherMeasure]; ext i; simp [radNonDegGradHStoch_def]; ring
      unbiased_g := fun _ _ ↦ by
        rw [integral_rademacherMeasure]; ext i; simp [radNonDegGStoch_def]; ring
      unbiased_adjJac_g := fun k x ↦ by
        rw [integral_rademacherMeasure, adjointJacobian_radNonDegG]
        ext v i; simp only [radNonDegAdjJacGStoch_def]; split_ifs <;> simp <;> ring
      unbiased_comp := fun k x v ↦ by
        rw [integral_rademacherMeasure, adjointJacobian_radNonDegG]
        ext i; simp only [radNonDegAdjJacGStoch_def]; split_ifs <;> simp <;> ring
      var_grad_h := fun _ _ ↦ by
        rw [integral_rademacherMeasure_real]; simp [radNonDegGradHStoch_def]; norm_num
      var_g := fun _ x ↦ by
        have hbd : (Real.sin (x 0) + 2) ^ 2 ≤ 9 := by
          nlinarith [Real.neg_one_le_sin (x 0), Real.sin_le_one (x 0)]
        rw [integral_rademacherMeasure_real]
        simp only [radNonDegGStoch_def, add_sub_cancel_left, norm_vec1, sq_abs, radSign_true,
          radSign_false]; nlinarith
      var_adjJac_g := fun k x ↦ by
        have hpt : ∀ b : Bool, ‖radNonDegAdjJacGStoch k x b -
            adjointJacobian (radNonDegG k) x‖ ^ 2 ≤ 1 / 16 := fun b ↦ by
          rw [radNonDegAdjJacGStoch_def, adjointJacobian_radNonDegG, sub_smul_id_fin1,
            norm_smul_id_fin1, sq_abs]
          have h1 : (((if k = 0 then (3 / 4 : ℝ) else 1 / 4) + (1 / 4) * radSign b) *
              Real.cos (x 0) - (if k = 0 then (3 / 4 : ℝ) else 1 / 4) * Real.cos (x 0)) ^ 2 =
              (1 / 16) * Real.cos (x 0) ^ 2 := by have := radSign_sq b; nlinarith
          nlinarith [Real.cos_sq_le_one (x 0)]
        rw [integral_rademacherMeasure_real]; linarith [hpt true, hpt false] }

/-- `BoundedHeteroAssump` holds on the non-degenerate two-client Rademacher model. -/
theorem boundedHeteroAssump_radNonDeg : BoundedHeteroAssump radNonDegH radNonDegG 1 1 := by
  have hsLip := stochLipAssump_radNonDeg
  refine ⟨zero_lt_one, zero_lt_one, fun k x ↦ ?_, fun k x ↦ ?_⟩
  · rw [gradient_globalNonCompObj radNonDegH x (fun m ↦ (hsLip.smooth_h m).1 x)]
    have hdiff : gradient (radNonDegH k) x - clientAverage (fun m ↦ gradient (radNonDegH m) x) =
        vec1 ((if k = 0 then (1 / 2 : ℝ) else -(1 / 2)) * Real.cos (x 0)) := by
      ext i; simp [gradient_radNonDegH, Fin.sum_univ_two]; split_ifs <;> ring
    rw [hdiff, norm_vec1, sq_abs]
    have hsq : ((if k = 0 then (1 / 2 : ℝ) else -(1 / 2)) * Real.cos (x 0)) ^ 2 =
        (1 / 4) * Real.cos (x 0) ^ 2 := by split_ifs <;> ring
    nlinarith [Real.cos_sq_le_one (x 0)]
  · rw [adjointJacobian_globalInnerObj radNonDegG x (fun m ↦ (hsLip.smooth_g m).1 x)]
    have hdiff : adjointJacobian (radNonDegG k) x -
        clientAverage (fun m ↦ adjointJacobian (radNonDegG m) x) =
        ((if k = 0 then (1 / 4 : ℝ) else -(1 / 4)) * Real.cos (x 0)) •
          ContinuousLinearMap.id ℝ (ℝ^1) := by
      ext v i; simp only [clientAverage_def, Fin.sum_univ_two, adjointJacobian_radNonDegG,
        Fin.isValue, ↓reduceIte, one_ne_zero]
      split_ifs <;> simp <;> ring
    rw [hdiff, norm_smul_id_fin1, sq_abs]
    have hsq : ((if k = 0 then (1 / 4 : ℝ) else -(1 / 4)) * Real.cos (x 0)) ^ 2 =
        (1 / 16) * Real.cos (x 0) ^ 2 := by split_ifs <;> ring
    nlinarith [Real.cos_sq_le_one (x 0)]

/-- Strictly positive gradient-estimator variance at every client and point for `radNonDeg*`. -/
theorem var_gradH_radNonDeg_pos (k : Fin 2) (x : ℝ^1) :
    0 < ∫ b, ‖radNonDegGradHStoch k x b - gradient (radNonDegH k) x‖ ^ 2 ∂rademacherMeasure := by
  rw [integral_rademacherMeasure_real]; simp [radNonDegGradHStoch_def]

/-- Strictly positive inner-mapping variance at every client and point for `radNonDeg*`. -/
theorem var_g_radNonDeg_pos (k : Fin 2) (x : ℝ^1) :
    0 < ∫ b, ‖radNonDegGStoch k x b - radNonDegG k x‖ ^ 2 ∂rademacherMeasure := by
  have hge : 1 ≤ (Real.sin (x 0) + 2) ^ 2 := by
    nlinarith [Real.neg_one_le_sin (x 0), sq_nonneg (Real.sin (x 0) + 1)]
  rw [integral_rademacherMeasure_real]
  simp only [radNonDegGStoch_def, add_sub_cancel_left, norm_vec1, sq_abs, radSign_true,
    radSign_false]; nlinarith

/-- Strictly positive client heterogeneity on $\nabla h_k$ for `radNonDegH`. -/
theorem hetero_h_radNonDeg_pos (k : Fin 2) :
    0 < ‖gradient (radNonDegH k) 0 - gradient (globalNonCompObj radNonDegH) 0‖ ^ 2 := by
  rw [gradient_globalNonCompObj radNonDegH 0 (fun m ↦ (stochLipAssump_radNonDeg.smooth_h m).1 0)]
  have hdiff : gradient (radNonDegH k) 0 - clientAverage (fun m ↦ gradient (radNonDegH m) 0) =
      vec1 (if k = 0 then (1 / 2 : ℝ) else -(1 / 2)) := by
    ext i; simp [gradient_radNonDegH, Fin.sum_univ_two]
  rw [hdiff, norm_vec1, sq_abs]; split_ifs <;> norm_num

/-- Strictly positive client heterogeneity on $(\mathrm{D}g_k)^\dagger$ for `radNonDegG`. -/
theorem hetero_g_radNonDeg_pos (k : Fin 2) :
    0 < ‖adjointJacobian (radNonDegG k) 0 - adjointJacobian (globalInnerObj radNonDegG) 0‖ ^ 2 := by
  rw [adjointJacobian_globalInnerObj radNonDegG 0
    (fun m ↦ (stochLipAssump_radNonDeg.smooth_g m).1 0)]
  have hdiff : adjointJacobian (radNonDegG k) 0 -
      clientAverage (fun m ↦ adjointJacobian (radNonDegG m) 0) =
      (if k = 0 then (1 / 4 : ℝ) else -(1 / 4)) • ContinuousLinearMap.id ℝ (ℝ^1) := by
    ext v i; simp only [clientAverage_def, Fin.sum_univ_two, adjointJacobian_radNonDegG,
      Fin.isValue, ↓reduceIte, one_ne_zero]
    split_ifs <;> simp <;> ring
  rw [hdiff, norm_smul_id_fin1, sq_abs]; split_ifs <;> norm_num

/-! ## Section 3: Additive-Noise State-Independent Two-Client Rademacher Model -/

/-- Additive-noise Rademacher stochastic inner mapping estimator
$g_k(x; b) = g_k(x) + \frac{1}{2}\mathrm{radSign}(b)$. -/
noncomputable def radAddGStoch (k : Fin 2) (x : ℝ^1) (b : Bool) : ℝ^1 :=
  radNonDegG k x + vec1 ((1 / 2) * radSign b)

/-- Unfolding lemma for `radAddGStoch`. -/
theorem radAddGStoch_def (k : Fin 2) (x : ℝ^1) (b : Bool) :
    radAddGStoch k x b = radNonDegG k x + vec1 ((1 / 2) * radSign b) := by rfl

/-- Samplewise adjoint Jacobian of `radAddGStoch` (deterministic since the additive noise is
state-independent). -/
noncomputable def radAddAdjJacGStoch (k : Fin 2) (x : ℝ^1) (_ : Bool) : ℝ^1 →L[ℝ] ℝ^1 :=
  adjointJacobian (radNonDegG k) x

/-- Unfolding lemma for `radAddAdjJacGStoch`. -/
theorem radAddAdjJacGStoch_def (k : Fin 2) (x : ℝ^1) (b : Bool) :
    radAddAdjJacGStoch k x b = adjointJacobian (radNonDegG k) x := by rfl

/-- The inner-mapping estimation noise of `radAddGStoch` is state-independent:
$g_k(x_1; b) - g_k(x_1) = g_k(x_2; b) - g_k(x_2)$. -/
theorem radAddGStoch_sub_eq (k : Fin 2) (x₁ x₂ : ℝ^1) (b : Bool) :
    radAddGStoch k x₁ b - radNonDegG k x₁ = radAddGStoch k x₂ b - radNonDegG k x₂ := by
  simp [radAddGStoch_def]

/-- `StochLipAssump` holds on the additive-noise two-client Rademacher model. -/
theorem stochLipAssump_radAdd :
    StochLipAssump (fun _ : Fin 2 ↦ rademacherMeasure) radNonDegH radNonDegF radNonDegG
      radAddGStoch 1 2 1 1 1 := by
  have hsLip := stochLipAssump_radNonDeg
  refine ⟨hsLip.smooth_f, hsLip.smooth_h, hsLip.smooth_g, hsLip.lip_f,
    fun k ↦ ⟨zero_lt_one, fun _ _ ↦ integrable_rademacherMeasure _, fun x₁ x₂ ↦ ?_⟩⟩
  have hpt : ∀ b : Bool, ‖radAddGStoch k x₁ b - radAddGStoch k x₂ b‖ ^ 2 ≤
      1 ^ 2 * ‖x₁ - x₂‖ ^ 2 := fun b ↦ by
    have hdiff : radAddGStoch k x₁ b - radAddGStoch k x₂ b =
        vec1 ((if k = 0 then (3 / 4 : ℝ) else 1 / 4) * (Real.sin (x₁ 0) - Real.sin (x₂ 0))) := by
      ext i; simp [radAddGStoch_def, radNonDegG_def]; split_ifs <;> ring
    rw [hdiff, norm_vec1, norm_sub_fin1, abs_mul]
    have hc : |if k = 0 then (3 / 4 : ℝ) else 1 / 4| ≤ 1 := by split_ifs <;> norm_num
    have hle := mul_le_mul hc (Real.abs_sin_sub_sin_le (x₁ 0) (x₂ 0)) (abs_nonneg _) zero_le_one
    exact (pow_le_pow_left₀ (by positivity) hle 2).trans_eq (by simp [sq_abs])
  rw [integral_rademacherMeasure_real]; linarith [hpt true, hpt false]

/-- `BoundedVarAssump` holds on the additive-noise two-client Rademacher model. -/
theorem boundedVarAssump_radAdd :
    BoundedVarAssump (fun _ : Fin 2 ↦ rademacherMeasure) (fun _ : Fin 2 ↦ rademacherMeasure)
      radNonDegH radNonDegG radNonDegGradHStoch radAddGStoch radAddAdjJacGStoch 1 1 := by
  have hsLip := stochLipAssump_radNonDeg
  have hVar := boundedVarAssump_radNonDeg
  refine
    { sigma_h_pos := zero_lt_one, sigma_g_pos := zero_lt_one
      joint_meas_grad_h := hVar.joint_meas_grad_h
      joint_meas_g := fun k ↦ stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
        (fun _ ↦ ((hsLip.smooth_g k).1.continuous).add continuous_const)
        fun _ ↦ StronglyMeasurable.of_discrete
      joint_meas_adjJac_g := fun _ ↦ stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
        (fun _ ↦ by
          simp_rw [radAddAdjJacGStoch_def, adjointJacobian_radNonDegG]
          exact (continuous_const.mul (Real.continuous_cos.comp continuous_coord0)).smul
            continuous_const)
        fun _ ↦ StronglyMeasurable.of_discrete
      int_var_grad_h := fun _ _ ↦ integrable_rademacherMeasure _
      int_var_g := fun _ _ ↦ integrable_rademacherMeasure _
      int_var_adjJac_g := fun _ _ ↦ integrable_rademacherMeasure _
      unbiased_grad_h := hVar.unbiased_grad_h
      unbiased_g := fun _ _ ↦ by
        rw [integral_rademacherMeasure]; ext i; simp [radAddGStoch_def]; ring
      unbiased_adjJac_g := fun _ _ ↦ by
        rw [integral_rademacherMeasure]; ext v i; simp [radAddAdjJacGStoch_def]; ring
      unbiased_comp := fun _ _ _ ↦ by
        rw [integral_rademacherMeasure]; ext i; simp [radAddAdjJacGStoch_def]; ring
      var_grad_h := hVar.var_grad_h
      var_g := fun _ _ ↦ by
        rw [integral_rademacherMeasure_real]; simp [radAddGStoch_def]; norm_num
      var_adjJac_g := fun _ _ ↦ by
        rw [integral_rademacherMeasure_real]; simp [radAddAdjJacGStoch_def] }

/-- Strictly positive inner-mapping variance at every client and point for `radAdd*`. -/
theorem var_g_radAdd_pos (k : Fin 2) (x : ℝ^1) :
    0 < ∫ b, ‖radAddGStoch k x b - radNonDegG k x‖ ^ 2 ∂rademacherMeasure := by
  rw [integral_rademacherMeasure_real]; simp [radAddGStoch_def]

end Papers.arxiv_2311_12652
