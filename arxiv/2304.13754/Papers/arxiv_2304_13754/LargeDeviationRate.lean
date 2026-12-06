module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Gutiérrez, Adrián Canella-Ortiz,
   Carlos Pérez-Espigares, "Finding the effective dynamics to make rare events typical in
   chaotic maps", arXiv:2304.13754 (v1), https://arxiv.org/abs/2304.13754v1, DOI:
   https://doi.org/10.1103/PhysRevLett.131.227201. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13754.FrobeniusPerron
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Joint State-Observable Laplace Recurrence, Partition Function, SCGF, and Rate Function

Formalizes the trajectory Laplace recurrence, dynamical partition function, scaled
cumulant-generating function (SCGF), and Legendre–Fenchel large-deviation rate function of
Ricardo Gutiérrez, Adrián Canella-Ortiz, and Carlos Pérez-Espigares, *Finding the effective
dynamics to make rare events typical in chaotic maps* (`arXiv:2304.13754v1`), under standard Lean
axioms:

1. **Joint state-observable Laplace recurrence**: Fixed-horizon joint state and partial average
   `jointStateAvg`, one-step transition `jointStep`, deterministic recurrence
   `jointStateAvg_succ`, one-step Laplace shift `laplace_jointStep`, and $k$-step tilted
   operator evolution `laplace_jointStateAvg` / `laplace_jointStateAvg_succ`.
2. **Dynamical partition function, SCGF spectral sandwich, and rate function**: Partition function
   `partitionFn` (with both `tiltedFPOp` iterate and pushforward `timeAvgObservable`
   representations), scaled cumulant-generating function `scgf`, zero-bias normalization
   `scgf_zero_of_integral_eq_one`, dominant right-eigenfunction asymptotic convergence
   `tendsto_scgf_of_rightEigenfunction`, and Fenchel–Legendre rate function `rateFunction` with
   biconjugate inversion `scgf_eq_legendre_rateFunction`, convexity, lower semicontinuity,
   Fenchel–Young bound, unique-zero characterization `rateFunction_eq_zero_iff`, Legendre-slope
   attainment `rateFunction_eq_of_hasDerivAt`, first-derivative sign `hasDerivAt_legendreRate`, and
   second-derivative curvature reciprocity `hasDerivAt_second_rateFunction`.

## Main declarations

* `Papers.arxiv_2304_13754.jointStateAvg`, `Papers.arxiv_2304_13754.jointStep`,
  `Papers.arxiv_2304_13754.jointStateAvg_succ`, `Papers.arxiv_2304_13754.laplace_jointStep`,
  `Papers.arxiv_2304_13754.laplace_jointStateAvg_succ`
* `Papers.arxiv_2304_13754.partitionFn`,
  `Papers.arxiv_2304_13754.partitionFn_eq_integral_map_timeAvgObservable`,
  `Papers.arxiv_2304_13754.scgf`, `Papers.arxiv_2304_13754.scgf_zero_of_integral_eq_one`,
  `Papers.arxiv_2304_13754.tendsto_scgf_of_rightEigenfunction`,
  `Papers.arxiv_2304_13754.rateFunction`,
  `Papers.arxiv_2304_13754.scgf_eq_legendre_rateFunction`,
  `Papers.arxiv_2304_13754.rateFunction_eq_of_hasDerivAt`,
  `Papers.arxiv_2304_13754.rateFunction_eq_zero_iff`,
  `Papers.arxiv_2304_13754.hasDerivAt_legendreRate`,
  `Papers.arxiv_2304_13754.hasDerivAt_second_rateFunction`

## Source correspondence

* SM §S1.2 `\label{twosteps}`, `\label{twosteps-22}`
  (lines 873–896): `jointStateAvg`, `jointStep`, `snd_jointStateAvg_self`, `jointStateAvg_succ`,
  `laplace_jointStep`, `laplace_jointStateAvg`, `laplace_jointStateAvg_succ`.
* Main text lines 60–73 and SM §S1.2 `\label{Lsrs}`, `\label{Lsls}` (lines 906–916):
  `partitionFn`, `partitionFn_eq_integral_iterate_tiltedFPOp`,
  `partitionFn_eq_integral_map_timeAvgObservable`, `scgf`, `scgf_zero_of_integral_eq_one`,
  `tendsto_scgf_of_rightEigenfunction`, `rateFunction`, `rateFunction_eq_iSup`,
  `scgf_eq_legendre_rateFunction`, `convex_epigraph_rateFunction`,
  `lowerSemicontinuous_rateFunction`, `le_add_rateFunction`, `rateFunction_nonneg_of_map_zero`,
  `rateFunction_eq_of_hasDerivAt`, `rateFunction_eq_zero_iff`, `hasDerivAt_legendreRate`,
  `hasDerivAt_second_rateFunction`.

## Formalization Notes

* Main text line 64 writes $I'(a) = s$ alongside $-\theta'(s) = a$ under the $-s$ tilting
  convention $I(a) = \sup_s (-s a - \theta(s))$; differentiating $-s(a)\,a - \theta(s(a))$ gives
  $I'(a) = -s(a)$ (`hasDerivAt_legendreRate`), consistent with $s_0 = -1 < 0$ at $a_2 > a_1$
  where $I$ is increasing ($I'(a_2) = -s_0 = +1 > 0$).
* In SM §S1.2 `\label{twosteps-22}` (line 893), the final integrand contains the dummy-variable
  slip $\tilde{\pi}_{N-1}(x, s)\,\delta(x - f(y))$ in place of
  $\tilde{\pi}_{N-1}(y, s)\,\delta(x - f(y))$, corrected in `laplace_jointStep` and
  `laplace_jointStateAvg_succ`.
-/

public section

namespace Papers.arxiv_2304_13754

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

/-! ### Section 1: Joint state-observable Laplace recurrence -/

/-- Joint state and fixed-horizon $N$-scaled partial trajectory sum
$(f^k(x_0), N^{-1} \sum_{j=0}^{k-1} g(f^j(x_0)))$ after $k$ steps. -/
noncomputable def jointStateAvg {X : Type*} (f : X → X) (g : X → ℝ) (N k : ℕ)
    (x₀ : X) : X × ℝ :=
  ((f^[k]) x₀, (N : ℝ)⁻¹ * ∑ j ∈ Finset.range k, g ((f^[j]) x₀))

/-- Unapplied definitional equation for `jointStateAvg`. -/
theorem jointStateAvg_def {X : Type*} (f : X → X) (g : X → ℝ) (N k : ℕ) :
    jointStateAvg f g N k =
      fun x₀ ↦ ((f^[k]) x₀, (N : ℝ)⁻¹ * ∑ j ∈ Finset.range k, g ((f^[j]) x₀)) := by rfl

/-- Pointwise evaluation of `jointStateAvg`. -/
theorem jointStateAvg_apply {X : Type*} (f : X → X) (g : X → ℝ) (N k : ℕ) (x₀ : X) :
    jointStateAvg f g N k x₀ =
      ((f^[k]) x₀, (N : ℝ)⁻¹ * ∑ j ∈ Finset.range k, g ((f^[j]) x₀)) := by rfl

/-- One-step deterministic transition $(x, a) \mapsto (f(x), a + N^{-1} g(x))$ on the joint
state-observable space $X \times \mathbb{R}$. -/
noncomputable def jointStep {X : Type*} (f : X → X) (g : X → ℝ) (N : ℕ) (p : X × ℝ) : X × ℝ :=
  (f p.1, p.2 + (N : ℝ)⁻¹ * g p.1)

/-- Unapplied definitional equation for `jointStep`. -/
theorem jointStep_def {X : Type*} (f : X → X) (g : X → ℝ) (N : ℕ) :
    jointStep f g N = fun p ↦ (f p.1, p.2 + (N : ℝ)⁻¹ * g p.1) := by rfl

/-- Pointwise evaluation of `jointStep`. -/
theorem jointStep_apply {X : Type*} (f : X → X) (g : X → ℝ) (N : ℕ) (p : X × ℝ) :
    jointStep f g N p = (f p.1, p.2 + (N : ℝ)⁻¹ * g p.1) := by rfl

/-- At step $k = N$, the second coordinate of `jointStateAvg` equals `timeAvgObservable`. -/
theorem snd_jointStateAvg_self {X : Type*} (f : X → X) (g : X → ℝ) (N : ℕ) (x₀ : X) :
    (jointStateAvg f g N N x₀).2 = timeAvgObservable f g N x₀ :=
  (timeAvgObservable_eq_sum f g N x₀).symm

/-- One-step recurrence of `jointStateAvg` via `jointStep`. -/
theorem jointStateAvg_succ {X : Type*} (f : X → X) (g : X → ℝ) (N k : ℕ) (x₀ : X) :
    jointStateAvg f g N (k + 1) x₀ = jointStep f g N (jointStateAvg f g N k x₀) := by
  simp only [jointStateAvg_apply, jointStep_apply, Function.iterate_succ_apply',
    Finset.sum_range_succ, mul_add]

/-- One-step Laplace transform identity along `jointStep` for $N \ne 0$, factoring out the
$e^{-s g(y)}$ weight on the pre-step state $y = q.1$. -/
theorem laplace_jointStep {X : Type*} [MeasurableSpace X] {f : X → X} (hf : Measurable f)
    {g β : X → ℝ} (hg : Measurable g) (hβ : Measurable β) (π : Measure (X × ℝ))
    {N : ℕ} (hN : N ≠ 0) (s : ℝ) :
    ∫ p, β p.1 * Real.exp (-s * (N : ℝ) * p.2) ∂(π.map (jointStep f g N)) =
      ∫ q, tiltedKoopmanOp f g s β q.1 * Real.exp (-s * (N : ℝ) * q.2) ∂π := by
  have hstep_meas : Measurable (jointStep f g N) :=
    (hf.comp measurable_fst).prodMk
      (measurable_snd.add (measurable_const.mul (hg.comp measurable_fst)))
  have hψ_meas : Measurable (fun p : X × ℝ ↦ β p.1 * Real.exp (-s * (N : ℝ) * p.2)) :=
    (hβ.comp measurable_fst).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd))
  rw [integral_map hstep_meas.aemeasurable hψ_meas.aestronglyMeasurable]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
  have hexp : -s * (N : ℝ) * (q.2 + (N : ℝ)⁻¹ * g q.1) = -s * g q.1 + -s * (N : ℝ) * q.2 := by
    field_simp [hN']; ring
  simp only [jointStep_apply, tiltedKoopmanOp_apply, hexp, Real.exp_add]; ring

/-- Laplace transform of the pushforward joint state-average distribution at step $k$ equals the
duality pairing with the $k$-th iterate of `tiltedFPOp`. -/
theorem laplace_jointStateAvg {X : Type*} [MeasurableSpace X] {f : X → X} {μ : Measure X}
    [IsFiniteMeasure μ] (hqmp : QuasiMeasurePreserving f μ μ) {g α₀ β : X → ℝ}
    (hg_meas : Measurable g) (hg_bdd : MemLp g ∞ μ)
    (hα₀_nn : ∀ᵐ x ∂μ, 0 ≤ α₀ x) (hα₀ : Integrable α₀ μ)
    (hβ_meas : Measurable β) (hβ_bdd : MemLp β ∞ μ)
    {N : ℕ} (hN : N ≠ 0) (s : ℝ) (k : ℕ) :
    ∫ p, β p.1 * Real.exp (-s * (N : ℝ) * p.2)
        ∂((μ.withDensity (fun x ↦ ENNReal.ofReal (α₀ x))).map (jointStateAvg f g N k)) =
      ∫ x, β x * (tiltedFPOp f μ g s)^[k] α₀ x ∂μ := by
  let f' : X → X := hqmp.aemeasurable.mk f
  have hf'_meas : Measurable f' := hqmp.aemeasurable.measurable_mk
  have hff' : f =ᵐ[μ] f' := hqmp.aemeasurable.ae_eq_mk
  have hqmp' : QuasiMeasurePreserving f' μ μ := hqmp.congr hff'
  have hiter : ∀ m : ℕ, (f^[m]) =ᵐ[μ] (f'^[m]) := fun m ↦ by
    induction m with
    | zero => exact Filter.EventuallyEq.rfl
    | succ m ih =>
      filter_upwards [hqmp.ae ih, hff'] with x hx₁ hx₂
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hx₁, hx₂]
  have hsum_ae : ∀ m : ℕ,
      (fun x ↦ ∑ j ∈ Finset.range m, g ((f^[j]) x)) =ᵐ[μ]
        fun x ↦ ∑ j ∈ Finset.range m, g ((f'^[j]) x) := fun m ↦ by
    induction m with
    | zero => exact Filter.EventuallyEq.rfl
    | succ m ih =>
      filter_upwards [ih, hiter m] with x hx hxm
      simp only [Finset.sum_range_succ, hx, hxm]
  have hjoint_ae : ∀ m : ℕ, jointStateAvg f g N m =ᵐ[μ] jointStateAvg f' g N m :=
    fun m ↦ by
      filter_upwards [hiter m, hsum_ae m] with x hxm hsm
      simp only [jointStateAvg_apply, hxm, hsm]
  have hlhs_eq :
      (μ.withDensity (fun x ↦ ENNReal.ofReal (α₀ x))).map (jointStateAvg f g N k) =
        (μ.withDensity (fun x ↦ ENNReal.ofReal (α₀ x))).map (jointStateAvg f' g N k) :=
    Measure.map_congr ((hjoint_ae k).filter_mono (withDensity_absolutelyContinuous μ _).ae_le)
  have hrhs_eq :
      ∫ x, β x * (tiltedFPOp f μ g s)^[k] α₀ x ∂μ =
        ∫ x, β x * (tiltedFPOp f' μ g s)^[k] α₀ x ∂μ := by
    rw [integral_mul_iterate_tiltedFPOp hqmp hg_bdd hα₀ hβ_bdd s k,
      integral_mul_iterate_tiltedFPOp hqmp' hg_bdd hα₀ hβ_bdd s k]
    refine integral_congr_ae ?_
    filter_upwards [hiter k, hsum_ae k] with x hxk hsk
    simp only [tiltedKoopmanOp_iterate, tiltedPathWeight_apply, hxk, hsk]
  rw [hlhs_eq, hrhs_eq]
  clear hlhs_eq hrhs_eq
  have hjoint_meas : ∀ m : ℕ, Measurable (jointStateAvg f' g N m) := fun m ↦
    (hf'_meas.iterate m).prodMk (measurable_const.mul
      (Finset.measurable_sum (Finset.range m) fun j _ ↦ hg_meas.comp (hf'_meas.iterate j)))
  induction k generalizing β with
  | zero =>
    have hψ_meas : Measurable (fun p : X × ℝ ↦ β p.1 * Real.exp (-s * (N : ℝ) * p.2)) :=
      (hβ_meas.comp measurable_fst).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd))
    rw [integral_map (hjoint_meas 0).aemeasurable hψ_meas.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul₀
        hα₀.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (hα₀_nn.mono fun x hx ↦ ?_)
    simp only [jointStateAvg_apply, Function.iterate_zero_apply, Finset.range_zero,
      Finset.sum_empty, mul_zero, Real.exp_zero, mul_one, smul_eq_mul, ENNReal.toReal_ofReal hx]
    ring
  | succ m ih =>
    have hcomp : jointStateAvg f' g N (m + 1) = jointStep f' g N ∘ jointStateAvg f' g N m :=
      funext (jointStateAvg_succ f' g N m)
    have hstep_meas : Measurable (jointStep f' g N) :=
      (hf'_meas.comp measurable_fst).prodMk
        (measurable_snd.add (measurable_const.mul (hg_meas.comp measurable_fst)))
    rw [hcomp, ← Measure.map_map hstep_meas (hjoint_meas m),
      laplace_jointStep hf'_meas hg_meas hβ_meas _ hN s]
    have htk_meas : Measurable (tiltedKoopmanOp f' g s β) := by
      rw [tiltedKoopmanOp_def]
      exact (Real.continuous_exp.measurable.comp (measurable_const.mul hg_meas)).mul
        (hβ_meas.comp hf'_meas)
    rw [ih htk_meas (memLp_top_tiltedKoopmanOp hqmp' hg_bdd hβ_bdd s),
      ← integral_mul_tiltedFPOp hqmp' hg_bdd
        (integrable_iterate_tiltedFPOp hqmp' hg_bdd hα₀ s m) hβ_bdd s]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      rw [Function.iterate_succ_apply'])

/-- Successor-step Laplace evolution identity relating the joint distribution at step $k + 1$ to
$(L_s)^{k + 1}[\alpha_0]$. -/
theorem laplace_jointStateAvg_succ {X : Type*} [MeasurableSpace X] {f : X → X} {μ : Measure X}
    [IsFiniteMeasure μ] (hqmp : QuasiMeasurePreserving f μ μ) {g α₀ β : X → ℝ}
    (hg_meas : Measurable g) (hg_bdd : MemLp g ∞ μ)
    (hα₀_nn : ∀ᵐ x ∂μ, 0 ≤ α₀ x) (hα₀ : Integrable α₀ μ)
    (hβ_meas : Measurable β) (hβ_bdd : MemLp β ∞ μ)
    {N : ℕ} (hN : N ≠ 0) (s : ℝ) (k : ℕ) :
    ∫ p, β p.1 * Real.exp (-s * (N : ℝ) * p.2)
        ∂((μ.withDensity (fun x ↦ ENNReal.ofReal (α₀ x))).map (jointStateAvg f g N (k + 1))) =
      ∫ x, β x * (tiltedFPOp f μ g s)^[k + 1] α₀ x ∂μ :=
  laplace_jointStateAvg hqmp hg_meas hg_bdd hα₀_nn hα₀ hβ_meas hβ_bdd hN s (k + 1)

/-! ### Section 2: Partition function, SCGF spectral sandwich, and rate function -/

/-- Dynamical partition (moment-generating) function
$Z_N(s) = \int_X e^{-s \sum_{k=0}^{N-1} g(f^k(x))} \alpha_0(x)\, d\mu(x)$. -/
noncomputable def partitionFn {X : Type*} [MeasurableSpace X] (f : X → X) (μ : Measure X)
    (g : X → ℝ) (α₀ : X → ℝ) (s : ℝ) (N : ℕ) : ℝ :=
  ∫ x, tiltedPathWeight f g s N x * α₀ x ∂μ

/-- Definitional equation for `partitionFn`. -/
theorem partitionFn_def {X : Type*} [MeasurableSpace X] (f : X → X) (μ : Measure X)
    (g : X → ℝ) (α₀ : X → ℝ) (s : ℝ) (N : ℕ) :
    partitionFn f μ g α₀ s N = ∫ x, tiltedPathWeight f g s N x * α₀ x ∂μ := by rfl

/-- Representation of `partitionFn` as the total integral of $(L_s)^N[\alpha_0]$. -/
theorem partitionFn_eq_integral_iterate_tiltedFPOp {X : Type*} [MeasurableSpace X]
    {f : X → X} {μ : Measure X} [IsFiniteMeasure μ] (hqmp : QuasiMeasurePreserving f μ μ)
    {g α₀ : X → ℝ} (hg : MemLp g ∞ μ) (hα₀ : Integrable α₀ μ) (s : ℝ) (N : ℕ) :
    partitionFn f μ g α₀ s N = ∫ x, (tiltedFPOp f μ g s)^[N] α₀ x ∂μ :=
  (integral_iterate_tiltedFPOp_eq hqmp hg hα₀ s N).symm

/-- Pushforward observable representation of the partition function:
$Z_N(s) = \int_{\mathbb{R}} e^{-s N a}\, dP_N(a)$, where $P_N$ is the distribution of
`timeAvgObservable f g N` under the initial measure $\alpha_0\, d\mu$ ($N \ne 0$). -/
theorem partitionFn_eq_integral_map_timeAvgObservable {X : Type*} [MeasurableSpace X]
    {f : X → X} {μ : Measure X} (hf : Measurable f) {g α₀ : X → ℝ} (hg : Measurable g)
    (hα₀_nn : ∀ᵐ x ∂μ, 0 ≤ α₀ x) (hα₀ : Integrable α₀ μ) {N : ℕ} (hN : N ≠ 0) (s : ℝ) :
    partitionFn f μ g α₀ s N =
      ∫ a, Real.exp (-s * (N : ℝ) * a)
        ∂((μ.withDensity (fun x ↦ ENNReal.ofReal (α₀ x))).map (timeAvgObservable f g N)) := by
  have ht_meas : Measurable (timeAvgObservable f g N) := by
    rw [funext (timeAvgObservable_eq_sum f g N)]
    exact measurable_const.mul
      (Finset.measurable_sum (Finset.range N) fun k _ ↦ hg.comp (hf.iterate k))
  have hexp_meas : Measurable (fun a : ℝ ↦ Real.exp (-s * (N : ℝ) * a)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)
  rw [integral_map ht_meas.aemeasurable hexp_meas.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀
      hα₀.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    partitionFn_def]
  refine integral_congr_ae (hα₀_nn.mono fun x hx ↦ ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal hx,
    ← tiltedPathWeight_eq_exp_timeAvgObservable f g s hN x]
  ring

/-- At horizon $N = 0$, the partition function equals $\int \alpha_0\, d\mu$. -/
@[simp] theorem partitionFn_zero {X : Type*} [MeasurableSpace X] (f : X → X) (μ : Measure X)
    (g α₀ : X → ℝ) (s : ℝ) :
    partitionFn f μ g α₀ s 0 = ∫ x, α₀ x ∂μ := by
  simp only [partitionFn_def, tiltedPathWeight_zero, one_mul]

/-- The scaled cumulant-generating function (SCGF)
$\theta(s) = \liminf_{N \to \infty} N^{-1} \log Z_N(s)$. -/
noncomputable def scgf {X : Type*} [MeasurableSpace X] (f : X → X) (μ : Measure X)
    (g : X → ℝ) (α₀ : X → ℝ) (s : ℝ) : ℝ :=
  Filter.liminf (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (partitionFn f μ g α₀ s N)) Filter.atTop

/-- Definitional equation for `scgf`. -/
theorem scgf_def {X : Type*} [MeasurableSpace X] (f : X → X) (μ : Measure X)
    (g : X → ℝ) (α₀ : X → ℝ) (s : ℝ) :
    scgf f μ g α₀ s =
      Filter.liminf (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (partitionFn f μ g α₀ s N))
        Filter.atTop := by rfl

/-- Zero-bias normalization $\theta(0) = 0$ of the SCGF whenever the initial density satisfies
$\int \alpha_0\, d\mu = 1$. -/
theorem scgf_zero_of_integral_eq_one {X : Type*} [MeasurableSpace X] {f : X → X}
    {μ : Measure X} {g α₀ : X → ℝ} (hα₀ : ∫ x, α₀ x ∂μ = 1) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (partitionFn f μ g α₀ 0 N)) atTop (𝓝 0) ∧
      scgf f μ g α₀ 0 = 0 := by
  have hpart : ∀ N : ℕ, partitionFn f μ g α₀ 0 N = 1 := fun N ↦ by
    simpa [partitionFn_def, tiltedPathWeight_apply] using hα₀
  have hzero : (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (partitionFn f μ g α₀ 0 N)) = fun _ ↦ 0 :=
    funext fun N ↦ by rw [hpart N, Real.log_one, mul_zero]
  rw [scgf_def, hzero]
  exact ⟨tendsto_const_nhds, tendsto_const_nhds.liminf_eq⟩

private lemma iterate_tiltedFPOp_rightEigenfunction {X : Type*} [MeasurableSpace X] {f : X → X}
    {μ : Measure X} [IsFiniteMeasure μ] (hqmp : QuasiMeasurePreserving f μ μ) {g r_s : X → ℝ}
    {s θ_s : ℝ} (hg : MemLp g ∞ μ) (hr_int : Integrable r_s μ)
    (hr_eig : tiltedFPOp f μ g s r_s =ᵐ[μ] Real.exp θ_s • r_s) (N : ℕ) :
    (tiltedFPOp f μ g s)^[N] r_s =ᵐ[μ] Real.exp ((N : ℝ) * θ_s) • r_s := by
  induction N with
  | zero => filter_upwards with x; simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hk_int := integrable_iterate_tiltedFPOp hqmp hg hr_int s k
    refine (tiltedFPOp_ae_eq_of_ae_eq hqmp hg hk_int ih s).trans
      ((tiltedFPOp_ae_smul hqmp hg hr_int s (Real.exp ((k : ℝ) * θ_s))).trans ?_)
    filter_upwards [hr_eig] with x hx
    simp only [Pi.smul_apply, smul_eq_mul] at hx ⊢
    rw [hx, ← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring

/-- Spectral sandwich theorem for the SCGF: when $r_s$ is a normalized right eigenfunction of
`tiltedFPOp f μ g s` with eigenvalue $e^{\theta_s}$ and the initial density $\alpha_0$ is
sandwiched a.e. between $c_1 r_s$ and $c_2 r_s$ with $c_1 > 0$, the finite-time scaled log
partition function $N^{-1} \log Z_N(s)$ converges to $\theta_s$ and `scgf f μ g α₀ s = θ_s`. -/
theorem tendsto_scgf_of_rightEigenfunction {X : Type*} [MeasurableSpace X] {f : X → X}
    {μ : Measure X} [IsFiniteMeasure μ] (hqmp : QuasiMeasurePreserving f μ μ)
    {g α₀ r_s : X → ℝ} {s θ_s c₁ c₂ : ℝ} (hg : MemLp g ∞ μ) (hα₀ : Integrable α₀ μ)
    (hr_norm : ∫ x, r_s x ∂μ = 1)
    (hr_eig : tiltedFPOp f μ g s r_s =ᵐ[μ] Real.exp θ_s • r_s)
    (hc₁_pos : 0 < c₁) (hc₁ : c₁ • r_s ≤ᵐ[μ] α₀) (hc₂ : α₀ ≤ᵐ[μ] c₂ • r_s) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (partitionFn f μ g α₀ s N)) atTop (𝓝 θ_s) ∧
      scgf f μ g α₀ s = θ_s := by
  have hr_int : Integrable r_s μ := by contrapose! hr_norm; simp [integral_undef hr_norm]
  have hpart_r : ∀ N : ℕ, partitionFn f μ g r_s s N = Real.exp ((N : ℝ) * θ_s) := fun N ↦ by
    rw [partitionFn_eq_integral_iterate_tiltedFPOp hqmp hg hr_int s N,
      integral_congr_ae (iterate_tiltedFPOp_rightEigenfunction hqmp hg hr_int hr_eig N)]
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, hr_norm, mul_one]
  have hw_memLp : ∀ N : ℕ, MemLp (tiltedPathWeight f g s N) ∞ μ := fun N ↦
    (memLp_top_iterate_tiltedKoopmanOp hqmp hg (memLp_top_const (1 : ℝ)) s N).ae_eq
      (Filter.Eventually.of_forall fun _ ↦ by simp only [tiltedKoopmanOp_iterate, mul_one])
  have hpart_bounds : ∀ N : ℕ,
      c₁ * Real.exp ((N : ℝ) * θ_s) ≤ partitionFn f μ g α₀ s N ∧
        partitionFn f μ g α₀ s N ≤ c₂ * Real.exp ((N : ℝ) * θ_s) := fun N ↦ by
    have hint_α : Integrable (fun x ↦ tiltedPathWeight f g s N x * α₀ x) μ :=
      memLp_one_iff_integrable.mp ((hw_memLp N).mul (memLp_one_iff_integrable.mpr hα₀))
    have hint_r : Integrable (fun x ↦ tiltedPathWeight f g s N x * r_s x) μ :=
      memLp_one_iff_integrable.mp ((hw_memLp N).mul (memLp_one_iff_integrable.mpr hr_int))
    have hlow : c₁ * partitionFn f μ g r_s s N ≤ partitionFn f μ g α₀ s N := by
      rw [partitionFn_def, partitionFn_def, ← integral_const_mul]
      refine integral_mono_ae (hint_r.const_mul c₁) hint_α (hc₁.mono fun x hx ↦ ?_)
      simp only [Pi.smul_apply, smul_eq_mul] at hx
      linarith [mul_le_mul_of_nonneg_left hx (tiltedPathWeight_pos f g s N x).le]
    have hhigh : partitionFn f μ g α₀ s N ≤ c₂ * partitionFn f μ g r_s s N := by
      rw [partitionFn_def, partitionFn_def, ← integral_const_mul]
      refine integral_mono_ae hint_α (hint_r.const_mul c₂) (hc₂.mono fun x hx ↦ ?_)
      simp only [Pi.smul_apply, smul_eq_mul] at hx
      linarith [mul_le_mul_of_nonneg_left hx (tiltedPathWeight_pos f g s N x).le]
    rw [hpart_r N] at hlow hhigh
    exact ⟨hlow, hhigh⟩
  have hc₂_pos : 0 < c₂ :=
    hc₁_pos.trans_le (by simpa using (hpart_bounds 0).1.trans (hpart_bounds 0).2)
  have hinv_tendsto : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlow_tend : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log c₁ + θ_s) atTop (𝓝 θ_s) := by
    simpa using (hinv_tendsto.mul_const (Real.log c₁)).add_const θ_s
  have hhigh_tend : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log c₂ + θ_s) atTop (𝓝 θ_s) := by
    simpa using (hinv_tendsto.mul_const (Real.log c₂)).add_const θ_s
  have htend : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (partitionFn f μ g α₀ s N))
      atTop (𝓝 θ_s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend hhigh_tend ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hexp_pos : 0 < Real.exp ((N : ℝ) * θ_s) := Real.exp_pos _
      have hlog := Real.log_le_log (mul_pos hc₁_pos hexp_pos) (hpart_bounds N).1
      rw [Real.log_mul hc₁_pos.ne' hexp_pos.ne', Real.log_exp] at hlog
      calc (N : ℝ)⁻¹ * Real.log c₁ + θ_s
          = (N : ℝ)⁻¹ * (Real.log c₁ + (N : ℝ) * θ_s) := by field_simp [hNpos.ne']
        _ ≤ (N : ℝ)⁻¹ * Real.log (partitionFn f μ g α₀ s N) :=
          mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hNpos.le)
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hexp_pos : 0 < Real.exp ((N : ℝ) * θ_s) := Real.exp_pos _
      have hlog := Real.log_le_log ((mul_pos hc₁_pos hexp_pos).trans_le (hpart_bounds N).1)
        (hpart_bounds N).2
      rw [Real.log_mul hc₂_pos.ne' hexp_pos.ne', Real.log_exp] at hlog
      calc (N : ℝ)⁻¹ * Real.log (partitionFn f μ g α₀ s N)
          ≤ (N : ℝ)⁻¹ * (Real.log c₂ + (N : ℝ) * θ_s) :=
          mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hNpos.le)
        _ = (N : ℝ)⁻¹ * Real.log c₂ + θ_s := by field_simp [hNpos.ne']
  exact ⟨htend, htend.liminf_eq⟩

/-- Large-deviation rate function $I(a) = \sup_{s \in \mathbb{R}} (-s a - \theta(s))$, defined as
the Legendre–Fenchel conjugate `TauCeti.fenchelConjugate` of $\theta$ evaluated at $-a$ under the
paper's $-s$ tilting sign convention. -/
noncomputable def rateFunction (θ : ℝ → ℝ) (a : ℝ) : EReal :=
  TauCeti.fenchelConjugate (innerₗ ℝ) (fun s : ℝ ↦ (θ s : EReal)) (-a)

/-- Definitional equation for `rateFunction`. -/
theorem rateFunction_def (θ : ℝ → ℝ) (a : ℝ) :
    rateFunction θ a = TauCeti.fenchelConjugate (innerₗ ℝ) (fun s : ℝ ↦ (θ s : EReal)) (-a) := by
  rfl

/-- Explicit supremum representation $I(a) = \sup_s (-s a - \theta(s))$ in `EReal`. -/
theorem rateFunction_eq_iSup (θ : ℝ → ℝ) (a : ℝ) :
    rateFunction θ a = ⨆ s : ℝ, ((-s * a - θ s : ℝ) : EReal) := by
  rw [rateFunction_def, TauCeti.fenchelConjugate_apply]
  refine iSup_congr fun s ↦ ?_
  rw [innerₗ_apply_apply, real_inner_eq_re_inner ℝ, RCLike.inner_apply, conj_trivial,
    RCLike.re_to_real, ← EReal.coe_sub]
  congr 1; ring

/-- Fenchel–Moreau biconjugate inversion: for any convex function $\theta : \mathbb{R} \to
\mathbb{R}$, $\theta$ is recovered from `rateFunction θ` via
$\theta(s) = \sup_{a \in \mathbb{R}} (-s a - I(a))$ in `EReal`. -/
theorem scgf_eq_legendre_rateFunction {θ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ θ) (s : ℝ) :
    ((θ s : ℝ) : EReal) = ⨆ a : ℝ, ((-s * a : ℝ) : EReal) - rateFunction θ a := by
  let f : ℝ → EReal := fun t ↦ (θ t : EReal)
  have hf_conv : Convex ℝ {p : ℝ × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    intro p hp q hq u v hu hv huv
    simp only [mem_ofPred_eq, f, EReal.coe_le_coe_iff, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hp hq ⊢
    have hle := hconv.2 trivial trivial hu hv huv (x := p.1) (y := q.1)
    simp only [smul_eq_mul] at hle
    linarith [mul_le_mul_of_nonneg_left hp hu, mul_le_mul_of_nonneg_left hq hv]
  have hf_lsc : LowerSemicontinuous f :=
    (EReal.continuous_coe_iff.mpr hconv.locallyLipschitz.continuous).lowerSemicontinuous
  have hf_bot : ∀ t : ℝ, f t ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hfm := congr_fun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    hf_conv hf_lsc hf_bot) s
  rw [TauCeti.fenchelConjugate_apply] at hfm
  dsimp only [f] at hfm
  rw [← hfm, ← (Equiv.neg ℝ).iSup_comp]
  refine iSup_congr fun a ↦ ?_
  have hinner : innerₗ ℝ ((Equiv.neg ℝ) a) s = -s * a := by
    rw [Equiv.neg_apply, innerₗ_apply_apply, real_inner_eq_re_inner ℝ, RCLike.inner_apply,
      conj_trivial, RCLike.re_to_real]
    ring
  rw [hinner, Equiv.neg_apply, ← rateFunction_def]

/-- Epigraph convexity of `rateFunction`. -/
theorem convex_epigraph_rateFunction (θ : ℝ → ℝ) :
    Convex ℝ {p : ℝ × ℝ | rateFunction θ p.1 ≤ (p.2 : EReal)} := by
  let L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := (-LinearMap.fst ℝ ℝ ℝ).prod (LinearMap.snd ℝ ℝ ℝ)
  have hpre : {p : ℝ × ℝ | rateFunction θ p.1 ≤ (p.2 : EReal)} =
      L ⁻¹' {q : ℝ × ℝ |
        TauCeti.fenchelConjugate (innerₗ ℝ) (fun s : ℝ ↦ (θ s : EReal)) q.1 ≤ (q.2 : EReal)} := by
    ext ⟨a, r⟩; simp [L, rateFunction_def]
  rw [hpre]
  exact (TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) _).linear_preimage L

/-- Lower semicontinuity of `rateFunction`. -/
theorem lowerSemicontinuous_rateFunction (θ : ℝ → ℝ) :
    LowerSemicontinuous (rateFunction θ) :=
  (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ (fun s : ℝ ↦ (θ s : EReal))).comp
    continuous_neg

/-- Fenchel–Young inequality $-s a \le \theta(s) + I(a)$ for all $s, a \in \mathbb{R}$. -/
theorem le_add_rateFunction (θ : ℝ → ℝ) (s a : ℝ) :
    ((-s * a : ℝ) : EReal) ≤ (θ s : EReal) + rateFunction θ a := by
  have hne_bot : TauCeti.fenchelConjugate (innerₗ ℝ) (fun t : ℝ ↦ (θ t : EReal)) (-a) ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ ℝ) (f := fun t : ℝ ↦ (θ t : EReal))
      (EReal.coe_ne_top (θ s)) (-a)
  have h := TauCeti.le_add_fenchelConjugate (innerₗ ℝ) (f := fun t : ℝ ↦ (θ t : EReal))
    (x := s) (y := -a) (EReal.coe_ne_bot _) hne_bot
  have hinner : innerₗ ℝ s (-a) = -s * a := by
    rw [innerₗ_apply_apply, real_inner_eq_re_inner ℝ, RCLike.inner_apply, conj_trivial,
      RCLike.re_to_real]; ring
  rwa [hinner, ← rateFunction_def] at h

/-- Nonnegativity of `rateFunction` whenever $\theta(0) = 0$. -/
theorem rateFunction_nonneg_of_map_zero {θ : ℝ → ℝ} (h0 : θ 0 = 0) (a : ℝ) :
    0 ≤ rateFunction θ a := by
  rw [rateFunction_eq_iSup]
  refine le_trans ?_ (le_iSup (fun s : ℝ ↦ ((-s * a - θ s : ℝ) : EReal)) 0)
  simp [h0]

/-- Legendre-slope attainment: if $\theta$ is convex on $\mathbb{R}$ and $-\theta'(s_0) = a$
(`HasDerivAt θ (-a) s₀`), then $I(a) = -s_0 a - \theta(s_0)$. -/
theorem rateFunction_eq_of_hasDerivAt {θ : ℝ → ℝ} {a s₀ : ℝ}
    (hconv : ConvexOn ℝ Set.univ θ) (hderiv : HasDerivAt θ (-a) s₀) :
    rateFunction θ a = ((-s₀ * a - θ s₀ : ℝ) : EReal) := by
  rw [rateFunction_eq_iSup]
  refine le_antisymm (iSup_le fun s ↦ EReal.coe_le_coe_iff.mpr ?_)
    (le_iSup (fun s : ℝ ↦ ((-s * a - θ s : ℝ) : EReal)) s₀)
  let φ : ℝ → ℝ := fun t ↦ θ (s₀ + t * (s - s₀))
  have hlin : HasDerivAt (fun t : ℝ ↦ s₀ + t * (s - s₀)) (s - s₀) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (s - s₀)).const_add s₀
  have hderiv' : HasDerivAt θ (-a) (s₀ + (0 : ℝ) * (s - s₀)) := by simpa using hderiv
  have hφ_deriv : HasDerivAt φ (-a * (s - s₀)) 0 := hderiv'.comp (0 : ℝ) hlin
  have hslope_tend : Tendsto (slope φ 0) (𝓝[>] (0 : ℝ)) (𝓝 (-a * (s - s₀))) :=
    (hasDerivAt_iff_tendsto_slope.mp hφ_deriv).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
  have hslope_bound : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope φ 0 t ≤ θ s - θ s₀ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hcomb : (1 - t) • s₀ + t • s = s₀ + t * (s - s₀) := by simp only [smul_eq_mul]; ring
    have hle := @hconv.2 s₀ trivial s trivial (1 - t) t
      (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [hcomb] at hle
    have hφt : φ t - φ 0 ≤ t * (θ s - θ s₀) := by
      simp only [φ, zero_mul, add_zero, smul_eq_mul] at hle ⊢; linarith
    rw [slope_def_field, sub_zero]
    exact (div_le_iff₀ ht.1).mpr (by linarith)
  linarith [le_of_tendsto hslope_tend hslope_bound]

/-- Unique-zero characterization of `rateFunction`: when $\theta$ is convex on $\mathbb{R}$ with
$\theta(0) = 0$ and $-\theta'(0) = m$, `rateFunction θ a` vanishes if and only if $a = m$
(and is strictly positive for every $a \ne m$). -/
theorem rateFunction_eq_zero_iff {θ : ℝ → ℝ} {m a : ℝ}
    (hconv : ConvexOn ℝ Set.univ θ) (h0 : θ 0 = 0) (hderiv : HasDerivAt θ (-m) 0) :
    rateFunction θ a = 0 ↔ a = m := by
  refine ⟨fun hrate ↦ ?_, fun ha ↦ ?_⟩
  · by_contra hne
    let ψ : ℝ → ℝ := fun s ↦ -s * a - θ s
    have hψ0 : ψ 0 = 0 := by simp [ψ, h0]
    have hψ_deriv : HasDerivAt ψ (m - a) 0 := by
      have h : HasDerivAt (fun s : ℝ ↦ -s * a - θ s) (m - a) 0 :=
        (((hasDerivAt_id (0 : ℝ)).neg.mul_const a).sub hderiv).congr_deriv (by ring)
      exact h
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos : 0 < m - a := sub_pos.mpr hlt
      have htend : Tendsto (slope ψ 0) (𝓝[>] (0 : ℝ)) (𝓝 (m - a)) :=
        (hasDerivAt_iff_tendsto_slope.mp hψ_deriv).mono_left
          (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
      obtain ⟨s, hs_slope, hs_gt⟩ :=
        ((htend.eventually (lt_mem_nhds hpos)).and self_mem_nhdsWithin).exists
      change 0 < s at hs_gt
      change 0 < slope ψ 0 s at hs_slope
      rw [slope_def_field, hψ0, sub_zero, sub_zero] at hs_slope
      have hψs : 0 < ψ s := (div_pos_iff_of_pos_right hs_gt).mp hs_slope
      have hle : ((ψ s : ℝ) : EReal) ≤ rateFunction θ a := by
        rw [rateFunction_eq_iSup]; exact le_iSup (fun t : ℝ ↦ ((ψ t : ℝ) : EReal)) s
      rw [hrate] at hle
      exact (EReal.coe_pos.mpr hψs).not_ge hle
    · have hneg : m - a < 0 := sub_neg.mpr hgt
      have htend : Tendsto (slope ψ 0) (𝓝[<] (0 : ℝ)) (𝓝 (m - a)) :=
        (hasDerivAt_iff_tendsto_slope.mp hψ_deriv).mono_left
          (nhdsWithin_mono 0 fun _ ht ↦ ne_of_lt ht)
      obtain ⟨s, hs_slope, hs_lt⟩ :=
        ((htend.eventually (gt_mem_nhds hneg)).and self_mem_nhdsWithin).exists
      change s < 0 at hs_lt
      change slope ψ 0 s < 0 at hs_slope
      rw [slope_def_field, hψ0, sub_zero, sub_zero] at hs_slope
      have hψs : 0 < ψ s := by
        have hmul := mul_pos_of_neg_of_neg hs_slope hs_lt
        rwa [div_mul_cancel₀ _ hs_lt.ne] at hmul
      have hle : ((ψ s : ℝ) : EReal) ≤ rateFunction θ a := by
        rw [rateFunction_eq_iSup]; exact le_iSup (fun t : ℝ ↦ ((ψ t : ℝ) : EReal)) s
      rw [hrate] at hle
      exact (EReal.coe_pos.mpr hψs).not_ge hle
  · rw [ha, rateFunction_eq_of_hasDerivAt hconv hderiv, h0]; simp

/-- Dual Legendre derivative identity: if $s(a)$ solves $-\theta'(s(a)) = a$ and $s$ is
differentiable at $a_0$, then the Legendre branch $a \mapsto -s(a)\,a - \theta(s(a))$ has
derivative $-s(a_0)$ at $a_0$. -/
theorem hasDerivAt_legendreRate {θ s : ℝ → ℝ} {a₀ s' : ℝ}
    (hθ : HasDerivAt θ (-a₀) (s a₀)) (hs : HasDerivAt s s' a₀) :
    HasDerivAt (fun a ↦ -s a * a - θ (s a)) (-s a₀) a₀ := by
  have h : HasDerivAt (((-s) * id) - (θ ∘ s)) ((-s' * a₀ + -s a₀ * 1) - (-a₀ * s')) a₀ :=
    (hs.neg.mul (hasDerivAt_id a₀)).sub (hθ.comp a₀ hs)
  have hfn : (((-s) * id) - (θ ∘ s) : ℝ → ℝ) = fun a ↦ -s a * a - θ (s a) :=
    funext fun _ ↦ by simp
  have hval : (-s' * a₀ + -s a₀ * 1) - (-a₀ * s') = -s a₀ := by ring
  rwa [hfn, hval] at h

/-- Second-order Legendre curvature reciprocity directly on `rateFunction θ`: if $\theta$ is convex
on $\mathbb{R}$, differentiable with derivative $\theta'$ near $s_0$, $\theta'$ has nonzero strict
derivative $\theta'' \ne 0$ at $s_0$, and $-\theta'(s_0) = a_0$, then the real rate function
$I(a) = (\mathrm{rateFunction}\,\theta\,a).\mathrm{toReal}$ has first derivative $-s_0$ at $a_0$,
second derivative $I''(a_0) = (\theta'')^{-1}$ at $a_0$, and Gaussian fluctuation variance
$(N I''(a_0))^{-1} = \theta'' / N$ for all $N \ne 0$. -/
theorem hasDerivAt_second_rateFunction {θ θ' : ℝ → ℝ} {s₀ a₀ θ'' : ℝ}
    (hconv : ConvexOn ℝ Set.univ θ) (hθ : ∀ᶠ s in 𝓝 s₀, HasDerivAt θ (θ' s) s)
    (hθ' : HasStrictDerivAt θ' θ'' s₀) (hθ''_ne : θ'' ≠ 0) (ha₀ : θ' s₀ = -a₀) :
    HasDerivAt (fun a ↦ (rateFunction θ a).toReal) (-s₀) a₀ ∧
      HasDerivAt (deriv (fun a ↦ (rateFunction θ a).toReal)) θ''⁻¹ a₀ ∧
      ∀ {N : ℕ}, N ≠ 0 → ((N : ℝ) * θ''⁻¹)⁻¹ = θ'' / (N : ℝ) := by
  let I : ℝ → ℝ := fun a ↦ (rateFunction θ a).toReal
  let hf := hθ'.hasStrictFDerivAt_equiv hθ''_ne
  let e := hf.toOpenPartialHomeomorph θ'
  let sMap : ℝ → ℝ := fun a ↦ e.symm (-a)
  have hθ'_mem : -a₀ ∈ e.target := ha₀ ▸ hf.image_mem_toOpenPartialHomeomorph_target
  have hsMap_a₀ : sMap a₀ = s₀ := by
    change e.symm (-a₀) = s₀
    rw [← ha₀, ← hf.toOpenPartialHomeomorph_coe]
    exact e.left_inv hf.mem_toOpenPartialHomeomorph_source
  have hsMap_contOn : ContinuousOn sMap ((- ·) ⁻¹' e.target) :=
    e.continuousOn_symm.comp continuous_neg.continuousOn (fun _ hx ↦ hx)
  have hU_open : IsOpen ((- ·) ⁻¹' e.target) := e.open_target.preimage continuous_neg
  have hU_mem : a₀ ∈ (- ·) ⁻¹' e.target := hθ'_mem
  have hsMap_contAt : ContinuousAt sMap a₀ :=
    hsMap_contOn.continuousAt (hU_open.mem_nhds hU_mem)
  have hθ_at_sMap : ∀ᶠ a in 𝓝 a₀, HasDerivAt θ (-a) (sMap a) := by
    filter_upwards [hsMap_contAt.eventually (hsMap_a₀.symm ▸ hθ), hU_open.mem_nhds hU_mem] with
      a hda haU
    have hright : θ' (sMap a) = -a := by
      have h1 : e (e.symm (-a)) = -a := e.right_inv haU
      rwa [congr_fun hf.toOpenPartialHomeomorph_coe (e.symm (-a))] at h1
    rwa [hright] at hda
  have hI_eq : ∀ᶠ a in 𝓝 a₀, I a = -sMap a * a - θ (sMap a) :=
    hθ_at_sMap.mono fun a ha ↦ by
      simp only [I, rateFunction_eq_of_hasDerivAt hconv ha, EReal.toReal_coe]
  have hFY : ∀ a s : ℝ, rateFunction θ a ≠ ⊤ → -s * a - θ s ≤ I a := by
    intro a s htop
    have hle := le_add_rateFunction θ s a
    have hbot : rateFunction θ a ≠ ⊥ := by
      rw [rateFunction_eq_iSup]
      exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _)
        (le_iSup (fun t : ℝ ↦ ((-t * a - θ t : ℝ) : EReal)) 0))
    have hcoe : (rateFunction θ a) = (I a : EReal) := (EReal.coe_toReal htop hbot).symm
    rw [hcoe, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    linarith
  have hI_deriv_near : ∀ᶠ a in 𝓝 a₀, HasDerivAt I (-sMap a) a := by
    filter_upwards [hθ_at_sMap.eventually_nhds, hI_eq.eventually_nhds,
      hU_open.mem_nhds hU_mem] with a hda hIa haU
    have ha_cont : ContinuousAt sMap a := hsMap_contOn.continuousAt (hU_open.mem_nhds haU)
    have hIa_self : I a = -sMap a * a - θ (sMap a) := hIa.self_of_nhds
    have htop : ∀ᶠ x in 𝓝 a, rateFunction θ x ≠ ⊤ :=
      hda.mono fun x hx ↦ by rw [rateFunction_eq_of_hasDerivAt hconv hx]; exact EReal.coe_ne_top _
    have hlo : ∀ᶠ x in 𝓝[>] a, -sMap a ≤ slope I a x := by
      filter_upwards [htop.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx_top hx_gt
      have hpos : 0 < x - a := sub_pos.mpr hx_gt
      rw [slope_def_field, le_div_iff₀ hpos]
      have h1 := hFY x (sMap a) hx_top
      linarith
    have hhi : ∀ᶠ x in 𝓝[>] a, slope I a x ≤ -sMap x := by
      filter_upwards [hIa.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx_eq hx_gt
      have hpos : 0 < x - a := sub_pos.mpr hx_gt
      rw [slope_def_field, div_le_iff₀ hpos]
      have h1 := hFY a (sMap x) (by
        rw [rateFunction_eq_of_hasDerivAt hconv hda.self_of_nhds]; exact EReal.coe_ne_top _)
      linarith
    have htend_right : Tendsto (slope I a) (𝓝[>] a) (𝓝 (-sMap a)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (ha_cont.neg.tendsto.mono_left nhdsWithin_le_nhds) hlo hhi
    have hloL : ∀ᶠ x in 𝓝[<] a, -sMap x ≤ slope I a x := by
      filter_upwards [hIa.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx_eq hx_lt
      have hneg : x - a < 0 := sub_neg.mpr hx_lt
      rw [slope_def_field, le_div_iff_of_neg hneg]
      have h1 := hFY a (sMap x) (by
        rw [rateFunction_eq_of_hasDerivAt hconv hda.self_of_nhds]; exact EReal.coe_ne_top _)
      linarith
    have hhiL : ∀ᶠ x in 𝓝[<] a, slope I a x ≤ -sMap a := by
      filter_upwards [htop.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx_top hx_lt
      have hneg : x - a < 0 := sub_neg.mpr hx_lt
      rw [slope_def_field, div_le_iff_of_neg hneg]
      have h1 := hFY x (sMap a) hx_top
      linarith
    have htend_left : Tendsto (slope I a) (𝓝[<] a) (𝓝 (-sMap a)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (ha_cont.neg.tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds hloL hhiL
    rw [hasDerivAt_iff_tendsto_slope, ← nhdsLT_sup_nhdsGT]
    exact tendsto_sup.mpr ⟨htend_left, htend_right⟩
  have hI_deriv_a₀ : HasDerivAt I (-s₀) a₀ := by
    simpa only [hsMap_a₀] using hI_deriv_near.self_of_nhds
  have hsMap_deriv : HasDerivAt sMap (-θ''⁻¹) a₀ := by
    have hinv : HasDerivAt e.symm θ''⁻¹ (-a₀) := by
      rw [← ha₀, ← hf.localInverse_def]
      exact (hθ'.to_localInverse hθ''_ne).hasDerivAt
    have hcomp := hinv.comp a₀ (hasDerivAt_id a₀).neg
    simpa [sMap, Function.comp_def] using hcomp
  have hneg_sMap : HasDerivAt (fun a ↦ -sMap a) θ''⁻¹ a₀ := by
    have h := hsMap_deriv.neg
    rw [neg_neg] at h
    exact h
  have hderiv_eq : deriv I =ᶠ[𝓝 a₀] fun a ↦ -sMap a :=
    hI_deriv_near.mono fun a ha ↦ ha.deriv
  refine ⟨hI_deriv_a₀, hneg_sMap.congr_of_eventuallyEq hderiv_eq, fun {N} _ ↦ ?_⟩
  rw [mul_inv_rev, inv_inv, div_eq_mul_inv, mul_comm]

end Papers.arxiv_2304_13754
