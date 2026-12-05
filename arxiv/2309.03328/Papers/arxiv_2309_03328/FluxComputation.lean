module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Humberto C. F. Lemos, Emmanuel Pereira,
   "Heat Current Properties of a Rotor Chain Type Model with Next-Nearest-Neighbor
   Interactions", arXiv:2309.03328 (v1), https://arxiv.org/abs/2309.03328. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03328.Model
public import Papers.arxiv_2309_03328.OrnsteinUhlenbeck
public import Papers.arxiv_2309_03328.OrnsteinUhlenbeckCovariance
public import Papers.arxiv_2309_03328.FluxStationaryLimit
import PaperLib.Probability.Distributions.GaussianTrigonometric
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Perturbative Boundary Flux `-⟨Ω; F_t⟩₀` and Two-Time Covariance Helpers

Formalization of the boundary contribution `-⟨Ω; F_t⟩₀` in Section 2 (Eqs. (27), (29)–(30))
of `arXiv:2309.03328v1` together with shared Gaussian, `MemLp`, and two-time covariance-bracket
infrastructure used for the `W₁`, `W₂`, and `W₃` Girsanov time-integral terms:

1. Shared two-time OU Gaussian moments, `MemLp` bounds, `stationaryLagCov`, and exact
   Stein–Wick trigonometric covariance brackets (`sinProdCovBracket`, `sinPairCovBracket`).
2. Exact finite-`t`, stationary `t → ∞`, and low-temperature `τ → 0⁺` boundary contribution
   `-⟨Ω; F_t⟩₀` (`bdryFluxFinite`, `bdryFluxStationary`, `fluxBoundaryLim`, Eqs. (27), (29)–(30)).
3. Exponential OU decay bounds and `τ → 0⁺` algebraic/analytic bounds for `sinProdCovBracket`
   used for `W₁`, `W₂`, and `W₃` (Eqs. (31)–(35)).
-/

namespace Papers.arxiv_2309_03328

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix

public section

noncomputable section

/-! ### 0. Shared Gaussian, `MemLp`, and Two-Time Covariance Helpers -/

section SharedHelpers

private def coordCLM {N : ℕ} (x : Fin N ⊕ Fin N) : PhaseSpace N →L[ℝ] ℝ :=
  ⟨⟨⟨fun v ↦ v.ofLp x, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
    (continuous_apply x).comp (PiLp.continuous_ofLp 2 fun _ : Fin N ⊕ Fin N ↦ ℝ)⟩

/-- `L²` membership of a finite sum of `L²` random variables. -/
theorem memLp_finset_sum_fn {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `L²` membership of each coordinate of the uncoupled Duhamel OU process started from `0`. -/
theorem memLp_ou_coord {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m M ζ T : Fin N → ℝ) {W : Fin N → ℝ≥0 → Ω → ℝ} (hW : ∀ j, IsBrownianReal (W j) P)
    (r : ℝ≥0) (x : Fin N ⊕ Fin N) :
    MemLp (fun ω ↦ (ouDuhamelProcess m M ζ T W 0 r ω).ofLp x) 2 P :=
  (memLp_two_euclidean_iff.mp (memLp_ouDuhamelProcess m M ζ T hW MemLp.zero r)) x

/-- `L²` membership of continuous observables with quadratic growth along `ouDuhamelProcess`. -/
theorem memLp_two_ou_of_bound {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m M ζ T : Fin N → ℝ) {W : Fin N → ℝ≥0 → Ω → ℝ} (hW : ∀ j, IsBrownianReal (W j) P)
    (hind : iIndepFun (fun j ω t ↦ W j t ω) P) {f : PhaseSpace N → ℝ} (hf_cont : Continuous f)
    (hf_bd : ∃ C : ℝ, ∀ v : PhaseSpace N, |f v| ≤ C * (1 + ∑ x, |v.ofLp x| ^ 2))
    (r : ℝ≥0) : MemLp (fun ω ↦ f (ouDuhamelProcess m M ζ T W 0 r ω)) 2 P := by
  have := hind.isProbabilityMeasure; obtain ⟨C, hC⟩ := hf_bd
  have hsq (x : Fin N ⊕ Fin N) :
      MemLp (fun ω ↦ |(ouDuhamelProcess m M ζ T W 0 r ω).ofLp x| ^ 2) 2 P := by
    have hG : HasGaussianLaw (fun ω ↦ (ouDuhamelProcess m M ζ T W 0 r ω).ofLp x) P :=
      (hasGaussianLaw_ouDuhamelProcess m M ζ T hW hind r).map_fun (coordCLM x)
    have h4 : Integrable (fun ω ↦ |(ouDuhamelProcess m M ζ T W 0 r ω).ofLp x| ^ 4) P := by
      simpa only [Real.rpow_ofNat, Real.norm_eq_abs, ENNReal.toReal_ofNat] using
        (hG.memLp (p := 4) (by simp)).integrable_norm_rpow (by norm_num) (by simp)
    refine (memLp_two_iff_integrable_sq_norm
      ((continuous_abs.pow 2).aestronglyMeasurable.comp_aemeasurable hG.aemeasurable)).mpr ?_
    exact h4.congr (.of_forall fun ω ↦ by
      dsimp only [Function.comp_apply, Pi.pow_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]; ring)
  exact (((memLp_const (1 : ℝ)).add (memLp_finset_sum_fn Finset.univ _ fun x _ ↦ hsq x)).const_mul
    C).mono' (hf_cont.aestronglyMeasurable.comp_aemeasurable
      (hasGaussianLaw_ouDuhamelProcess m M ζ T hW hind r).aemeasurable)
    (.of_forall fun ω ↦ (Real.norm_eq_abs _).symm ▸ hC _)

/-- Joint Gaussianity of finite-dimensional linear functionals of the two-time OU state
`(φ t, φ s)`. -/
theorem hasGaussianLaw_ou_lin {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (m M ζ T : Fin N → ℝ)
    {W : Fin N → ℝ≥0 → Ω → ℝ} (hW : ∀ j, IsBrownianReal (W j) P)
    (hind : iIndepFun (fun j ω t ↦ W j t ω) P) (t s : ℝ≥0)
    (L : PhaseSpace N × PhaseSpace N →ₗ[ℝ] E) :
    HasGaussianLaw (fun ω ↦ L (ouDuhamelProcess m M ζ T W 0 t ω,
      ouDuhamelProcess m M ζ T W 0 s ω)) P :=
  (hasGaussianLaw_ouDuhamelProcess_pair m M ζ T hW hind t s).map_fun
    ⟨L, L.continuous_of_finiteDimensional⟩

/-- `L²` membership of a linear momentum/position combination at time `t` times a bounded
trigonometric factor at time `s`. -/
theorem memLp_ou_lin2_mul_bounded {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m M ζ T : Fin N → ℝ) {W : Fin N → ℝ≥0 → Ω → ℝ} (hW : ∀ j, IsBrownianReal (W j) P)
    (hind : iIndepFun (fun j ω t ↦ W j t ω) P) (c₁ c₂ : ℝ) (t s : ℝ≥0)
    (x₁ x₂ y₁ y₂ : Fin N ⊕ Fin N) (κ : ℝ) {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_bd : ∀ z, |g z| ≤ 1) :
    MemLp (fun ω ↦ (c₁ * (ouDuhamelProcess m M ζ T W 0 t ω).ofLp x₁ +
          c₂ * (ouDuhamelProcess m M ζ T W 0 t ω).ofLp x₂) *
        g (κ * ((ouDuhamelProcess m M ζ T W 0 s ω).ofLp y₁ -
          (ouDuhamelProcess m M ζ T W 0 s ω).ofLp y₂))) 2 P := by
  have hm := ((memLp_ou_coord m M ζ T hW t x₁).const_mul c₁).add
    ((memLp_ou_coord m M ζ T hW t x₂).const_mul c₂)
  have hc : Continuous fun v : PhaseSpace N ↦ g (κ * (v.ofLp y₁ - v.ofLp y₂)) :=
    hg_cont.comp (continuous_const.mul ((coordCLM y₁).continuous.sub (coordCLM y₂).continuous))
  refine hm.mono (hm.aestronglyMeasurable.mul (hc.measurable.comp_aemeasurable
    (hasGaussianLaw_ouDuhamelProcess m M ζ T hW hind s).aemeasurable).aestronglyMeasurable)
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hg_bd _)

/-- Mean-zero property for two-term linear combinations of OU coordinates. -/
theorem integral_ou_lin2 {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (m M ζ T : Fin N → ℝ) {W : Fin N → ℝ≥0 → Ω → ℝ}
    (hW : ∀ j, IsBrownianReal (W j) P) (c₁ c₂ : ℝ) (r₁ r₂ : ℝ≥0) (x₁ x₂ : Fin N ⊕ Fin N) :
    ∫ ω, (c₁ * (ouDuhamelProcess m M ζ T W 0 r₁ ω).ofLp x₁ +
        c₂ * (ouDuhamelProcess m M ζ T W 0 r₂ ω).ofLp x₂) ∂P = 0 := by
  rw [integral_add ((memLp_ou_coord m M ζ T hW r₁ x₁).integrable one_le_two |>.const_mul c₁)
      ((memLp_ou_coord m M ζ T hW r₂ x₂).integrable one_le_two |>.const_mul c₂),
    integral_const_mul, integral_const_mul, integral_ouDuhamelProcess_coord_eq_zero m M ζ T hW,
    integral_ouDuhamelProcess_coord_eq_zero m M ζ T hW, mul_zero, mul_zero, add_zero]

/-- Bilinear two-time covariance formula for pairs of two-term linear combinations of OU
coordinates. -/
theorem cov_ou_lin2_lin2 {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m M ζ T : Fin N → ℝ) {W : Fin N → ℝ≥0 → Ω → ℝ} (hW : ∀ j, IsBrownianReal (W j) P)
    (hind : iIndepFun (fun j ω t ↦ W j t ω) P)
    (c₁ c₂ d₁ d₂ : ℝ) (r₁ r₂ s₁ s₂ : ℝ≥0) (x₁ x₂ y₁ y₂ : Fin N ⊕ Fin N) :
    cov[fun ω ↦ c₁ * (ouDuhamelProcess m M ζ T W 0 r₁ ω).ofLp x₁ +
          c₂ * (ouDuhamelProcess m M ζ T W 0 r₂ ω).ofLp x₂,
        fun ω ↦ d₁ * (ouDuhamelProcess m M ζ T W 0 s₁ ω).ofLp y₁ +
          d₂ * (ouDuhamelProcess m M ζ T W 0 s₂ ω).ofLp y₂; P] =
      c₁ * d₁ * ouTwoTimeCov m M ζ T r₁ s₁ x₁ y₁ + c₁ * d₂ * ouTwoTimeCov m M ζ T r₁ s₂ x₁ y₂ +
        c₂ * d₁ * ouTwoTimeCov m M ζ T r₂ s₁ x₂ y₁ +
        c₂ * d₂ * ouTwoTimeCov m M ζ T r₂ s₂ x₂ y₂ := by
  have := hind.isProbabilityMeasure
  have hx1 := (memLp_ou_coord m M ζ T hW r₁ x₁).const_mul c₁
  have hx2 := (memLp_ou_coord m M ζ T hW r₂ x₂).const_mul c₂
  have hy1 := (memLp_ou_coord m M ζ T hW s₁ y₁).const_mul d₁
  have hy2 := (memLp_ou_coord m M ζ T hW s₂ y₂).const_mul d₂
  change cov[_ + _, _ + _; P] = _
  rw [covariance_add_left hx1 hx2 (hy1.add hy2), covariance_add_right hx1 hy1 hy2,
    covariance_add_right hx2 hy1 hy2]
  simp only [covariance_const_mul_left, covariance_const_mul_right,
    covariance_ouDuhamelProcess_apply m M ζ T hW hind]; ring

/-- Quadratic variance formula for a two-term linear combination of OU coordinates. -/
theorem var_ou_lin2 {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m M ζ T : Fin N → ℝ) {W : Fin N → ℝ≥0 → Ω → ℝ} (hW : ∀ j, IsBrownianReal (W j) P)
    (hind : iIndepFun (fun j ω t ↦ W j t ω) P)
    (c₁ c₂ : ℝ) (r₁ r₂ : ℝ≥0) (x₁ x₂ : Fin N ⊕ Fin N) :
    Var[fun ω ↦ c₁ * (ouDuhamelProcess m M ζ T W 0 r₁ ω).ofLp x₁ +
          c₂ * (ouDuhamelProcess m M ζ T W 0 r₂ ω).ofLp x₂; P] =
      c₁ * c₁ * ouTwoTimeCov m M ζ T r₁ r₁ x₁ x₁ + c₁ * c₂ * ouTwoTimeCov m M ζ T r₁ r₂ x₁ x₂ +
        c₂ * c₁ * ouTwoTimeCov m M ζ T r₂ r₁ x₂ x₁ +
        c₂ * c₂ * ouTwoTimeCov m M ζ T r₂ r₂ x₂ x₂ := by
  have hx := ((memLp_ou_coord m M ζ T hW r₁ x₁).const_mul c₁).add
    ((memLp_ou_coord m M ζ T hW r₂ x₂).const_mul c₂)
  change Var[_ + _; P] = _
  rw [← covariance_self hx.aemeasurable]
  exact cov_ou_lin2_lin2 m M ζ T hW hind c₁ c₂ c₁ c₂ r₁ r₂ r₁ r₂ x₁ x₂ x₁ x₂

private lemma pos_coord_abs_le_one_add_sq {N : ℕ} (v : PhaseSpace N) (x : Fin N ⊕ Fin N) :
    |v.ofLp x| ≤ 1 + ∑ y : Fin N ⊕ Fin N, |v.ofLp y| ^ 2 :=
  (by nlinarith [sq_nonneg (|v.ofLp x| - 1), abs_nonneg (v.ofLp x)] :
    |v.ofLp x| ≤ 1 + |v.ofLp x| ^ 2).trans (add_le_add le_rfl (Finset.single_le_sum
    (fun y _ ↦ sq_nonneg |v.ofLp y|) (Finset.mem_univ x)))

/-- Quadratic phase-space growth bound for `bulkObservableOmega`. -/
theorem abs_bulkObservableOmega_le {N : ℕ} (m : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (α : Fin N) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v : PhaseSpace N,
      |bulkObservableOmega m lam κ α v| ≤ C * (1 + ∑ x : Fin N ⊕ Fin N, |v.ofLp x| ^ 2) := by
  refine ⟨(1 / 2 : ℝ) * ∑ β ∈ Finset.univ.filter (α < ·), |lam α β * κ| * (|m α|⁻¹ + |m β|⁻¹),
    by positivity, fun v ↦ ?_⟩
  rw [bulkObservableOmega_apply, rightHeatFlux_apply, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun β _ ↦ ?_
  rw [abs_mul, show (1 / 2 : ℝ) * (|lam α β * κ| * (|m α|⁻¹ + |m β|⁻¹)) *
      (1 + ∑ x, |v.ofLp x| ^ 2) = (1 / 2 : ℝ) * (|lam α β * κ| *
      ((|m α|⁻¹ + |m β|⁻¹) * (1 + ∑ x, |v.ofLp x| ^ 2))) by ring]
  refine mul_le_mul_of_nonneg_left (mul_le_mul (abs_pairForce_le lam κ α β _) ?_
    (abs_nonneg _) (abs_nonneg _)) (by norm_num)
  have ha := pos_coord_abs_le_one_add_sq v (Sum.inr α)
  have hb := pos_coord_abs_le_one_add_sq v (Sum.inr β)
  calc |momCoord v α / m α + momCoord v β / m β|
      ≤ |v.ofLp (Sum.inr α)| * |m α|⁻¹ + |v.ofLp (Sum.inr β)| * |m β|⁻¹ := by
        simpa [div_eq_mul_inv, abs_mul] using abs_add_le (momCoord v α / m α) (momCoord v β / m β)
    _ ≤ (1 + ∑ x, |v.ofLp x| ^ 2) * |m α|⁻¹ + (1 + ∑ x, |v.ofLp x| ^ 2) * |m β|⁻¹ := by gcongr
    _ = _ := by ring

/-- Continuity of the bulk heat-flux observable `bulkObservableOmega` on `PhaseSpace N`. -/
theorem continuous_bulkObservableOmega {N : ℕ} (m : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (α : Fin N) : Continuous (bulkObservableOmega m lam κ α) := by
  simp_rw [bulkObservableOmega_def, rightHeatFlux_apply, pairForce_apply, posCoord_apply,
    momCoord_apply]
  refine continuous_const.mul (continuous_finsetSum _ fun β _ ↦ ((continuous_const.mul
    (Real.continuous_sin.comp (continuous_const.mul ((coordCLM (Sum.inl α)).continuous.sub
      (coordCLM (Sum.inl β)).continuous)))).mul
    (((coordCLM (Sum.inr α)).continuous.div_const (m α)).add
      ((coordCLM (Sum.inr β)).continuous.div_const (m β)))))

/-- Stationary two-time OU covariance matrix `lim_{t → ∞} cov[φ(t), φ(t - u)] = e^{-u A} C`. -/
def stationaryLagCov {N : ℕ} (m M ζ T : Fin N → ℝ) (u : ℝ) (x y : Fin N ⊕ Fin N) : ℝ :=
  (NormedSpace.exp (-u • driftMatrix m M ζ) * stationaryCov m M T) x y

theorem stationaryLagCov_def {N : ℕ} : (@stationaryLagCov N) = fun m M ζ T u x y ↦
    (NormedSpace.exp (-u • driftMatrix m M ζ) * stationaryCov m M T) x y := by rfl

@[simp] theorem stationaryLagCov_apply {N : ℕ} (m M ζ T : Fin N → ℝ) (u : ℝ)
    (x y : Fin N ⊕ Fin N) : stationaryLagCov m M ζ T u x y =
    (NormedSpace.exp (-u • driftMatrix m M ζ) * stationaryCov m M T) x y := by rfl

/-- Linear scaling of `stationaryLagCov` in temperature scaling `T ↦ τ • T`. -/
theorem stationaryLagCov_smul_T {N : ℕ} (m M ζ T : Fin N → ℝ) (τ u : ℝ)
    (x y : Fin N ⊕ Fin N) :
    stationaryLagCov m M ζ (τ • T) u x y = τ * stationaryLagCov m M ζ T u x y := by
  simp only [stationaryLagCov_apply, stationaryCov_smul_T, Matrix.mul_smul, Matrix.smul_apply,
    smul_eq_mul]

/-- Decoupling of `stationaryLagCov` between distinct chain sites. -/
theorem stationaryLagCov_diff_site_eq_zero {N : ℕ} (m M ζ T : Fin N → ℝ) (u : ℝ)
    {x y : Fin N ⊕ Fin N} (hxy : Sum.elim id id x ≠ Sum.elim id id y) :
    stationaryLagCov m M ζ T u x y = 0 := by
  rw [stationaryLagCov_apply, exp_neg_driftMatrix_mul_stationaryCov_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h hxy]

/-- Continuity of `u ↦ stationaryLagCov m M ζ T u x y`. -/
theorem continuous_stationaryLagCov {N : ℕ} (m M ζ T : Fin N → ℝ) (x y : Fin N ⊕ Fin N) :
    Continuous fun u : ℝ ↦ stationaryLagCov m M ζ T u x y := by
  simp_rw [stationaryLagCov_apply]
  exact (continuous_apply y).comp ((continuous_apply x).comp
    (((Matrix.continuous_exp_smul _).comp continuous_neg).matrix_mul continuous_const))

/-- Gaussian Stein–Wick covariance bracket `cov[U sin X, V sin Y]` for centered `(U, V, X, Y)`. -/
def sinProdCovBracket (cUV cUX cUY cVX cVY vX vY cXY : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ((cUV - (cUX - cUY) * (cVX - cVY)) * Real.exp (-(vX - 2 * cXY + vY) / 2) -
      (cUV - (cUX + cUY) * (cVX + cVY)) * Real.exp (-(vX + 2 * cXY + vY) / 2)) -
    (cUX * Real.exp (-vX / 2)) * (cVY * Real.exp (-vY / 2))

theorem sinProdCovBracket_def : sinProdCovBracket = fun cUV cUX cUY cVX cVY vX vY cXY ↦
    (1 / 2 : ℝ) *
      ((cUV - (cUX - cUY) * (cVX - cVY)) * Real.exp (-(vX - 2 * cXY + vY) / 2) -
        (cUV - (cUX + cUY) * (cVX + cVY)) * Real.exp (-(vX + 2 * cXY + vY) / 2)) -
      (cUX * Real.exp (-vX / 2)) * (cVY * Real.exp (-vY / 2)) := by rfl

@[simp] theorem sinProdCovBracket_apply (cUV cUX cUY cVX cVY vX vY cXY : ℝ) :
    sinProdCovBracket cUV cUX cUY cVX cVY vX vY cXY = (1 / 2 : ℝ) *
      ((cUV - (cUX - cUY) * (cVX - cVY)) * Real.exp (-(vX - 2 * cXY + vY) / 2) -
        (cUV - (cUX + cUY) * (cVX + cVY)) * Real.exp (-(vX + 2 * cXY + vY) / 2)) -
      (cUX * Real.exp (-vX / 2)) * (cVY * Real.exp (-vY / 2)) := by rfl

/-- Limit preservation for `sinProdCovBracket` under pointwise convergence of covariance inputs. -/
theorem tendsto_sinProdCovBracket {α : Type*} {l : Filter α}
    {fUV fUX fUY fVX fVY gX gY fXY : α → ℝ} {cUV cUX cUY cVX cVY vX vY cXY : ℝ}
    (hUV : Tendsto fUV l (𝓝 cUV)) (hUX : Tendsto fUX l (𝓝 cUX))
    (hUY : Tendsto fUY l (𝓝 cUY)) (hVX : Tendsto fVX l (𝓝 cVX))
    (hVY : Tendsto fVY l (𝓝 cVY)) (hgX : Tendsto gX l (𝓝 vX))
    (hgY : Tendsto gY l (𝓝 vY)) (hXY : Tendsto fXY l (𝓝 cXY)) :
    Tendsto (fun t ↦ sinProdCovBracket (fUV t) (fUX t) (fUY t) (fVX t) (fVY t)
      (gX t) (gY t) (fXY t)) l (𝓝 (sinProdCovBracket cUV cUX cUY cVX cVY vX vY cXY)) := by
  simp_rw [sinProdCovBracket_apply]
  have hexp {f : α → ℝ} {b : ℝ} (hf : Tendsto f l (𝓝 b)) :=
    Real.continuous_exp.continuousAt.tendsto.comp hf
  exact ((((hUV.sub ((hUX.sub hUY).mul (hVX.sub hVY))).mul
    (hexp (((hgX.sub (hXY.const_mul 2)).add hgY).neg.div_const 2))).sub
      ((hUV.sub ((hUX.add hUY).mul (hVX.add hVY))).mul
        (hexp (((hgX.add (hXY.const_mul 2)).add hgY).neg.div_const 2)))).const_mul _).sub
    ((hUX.mul (hexp (hgX.neg.div_const 2))).mul (hVY.mul (hexp (hgY.neg.div_const 2))))

/-- Uniform absolute bound on `sinProdCovBracket` when `X`, `Y`, `X ± Y` have nonnegative
variances. -/
theorem abs_sinProdCovBracket_le {cUV cUX cUY cVX cVY vX vY cXY : ℝ}
    (hvX : 0 ≤ vX) (hvY : 0 ≤ vY) (hm : 0 ≤ vX - 2 * cXY + vY) (hp : 0 ≤ vX + 2 * cXY + vY) :
    |sinProdCovBracket cUV cUX cUY cVX cVY vX vY cXY| ≤
      |cUV| * |cXY| + (|cUX| + |cUY|) * (|cVX| + |cVY|) + |cUX| * |cVY| := by
  let aMin := (vX - 2 * cXY + vY) / 2; let aPlus := (vX + 2 * cXY + vY) / 2
  have haMin : 0 ≤ aMin := by dsimp [aMin]; linarith
  have haPlus : 0 ≤ aPlus := by dsimp [aPlus]; linarith
  have heMin : Real.exp (-aMin) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hePlus : Real.exp (-aPlus) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hdiff : |Real.exp (-aMin) - Real.exp (-aPlus)| ≤ 2 * |cXY| :=
    (abs_exp_neg_sub_exp_neg_le haMin haPlus).trans_eq <| by
      rw [show aMin - aPlus = -(2 * cXY) by dsimp [aMin, aPlus]; ring, abs_neg, abs_mul,
        abs_of_pos (by norm_num)]
  have h1 : |(1 / 2 : ℝ) * cUV * (Real.exp (-aMin) - Real.exp (-aPlus))| ≤ |cUV| * |cXY| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_eq (by ring)
  have hprod (a b e : ℝ) (he : e ≤ 1) (hep : 0 < e) :
      |(1 / 2 : ℝ) * a * b * e| ≤ (1 / 2 : ℝ) * |a| * |b| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_pos hep]
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (mul_one _)
  have hab (x y : ℝ) : |x - y| ≤ |x| + |y| := by
    rw [sub_eq_add_neg]; exact (abs_add_le x (-y)).trans_eq (by rw [abs_neg])
  have h2 : |(1 / 2 : ℝ) * (cUX - cUY) * (cVX - cVY) * Real.exp (-aMin)| ≤
      (1 / 2 : ℝ) * (|cUX| + |cUY|) * (|cVX| + |cVY|) := by
    refine (hprod (cUX - cUY) (cVX - cVY) (Real.exp (-aMin)) heMin (Real.exp_pos _)).trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hab cUX cUY) (hab cVX cVY)
      (abs_nonneg _) (by positivity)) (by norm_num)
  have h3 : |(1 / 2 : ℝ) * (cUX + cUY) * (cVX + cVY) * Real.exp (-aPlus)| ≤
      (1 / 2 : ℝ) * (|cUX| + |cUY|) * (|cVX| + |cVY|) := by
    refine (hprod (cUX + cUY) (cVX + cVY) (Real.exp (-aPlus)) hePlus (Real.exp_pos _)).trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (abs_add_le cUX cUY) (abs_add_le cVX cVY)
      (abs_nonneg _) (by positivity)) (by norm_num)
  have h4 : |(cUX * Real.exp (-(vX / 2))) * (cVY * Real.exp (-(vY / 2)))| ≤ |cUX| * |cVY| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    calc _ ≤ |cUX| * 1 * (|cVY| * 1) := by
          gcongr <;> exact Real.exp_le_one_iff.mpr (by linarith)
      _ = _ := by ring
  let t1 := (1 / 2 : ℝ) * cUV * (Real.exp (-aMin) - Real.exp (-aPlus))
  let t2 := (1 / 2 : ℝ) * (cUX - cUY) * (cVX - cVY) * Real.exp (-aMin)
  let t3 := (1 / 2 : ℝ) * (cUX + cUY) * (cVX + cVY) * Real.exp (-aPlus)
  let t4 := (cUX * Real.exp (-(vX / 2))) * (cVY * Real.exp (-(vY / 2)))
  rw [show sinProdCovBracket cUV cUX cUY cVX cVY vX vY cXY = t1 - t2 + t3 - t4 by
    simp only [sinProdCovBracket_apply, neg_div, t1, t2, t3, t4, aMin, aPlus]; ring]
  linarith [abs_sub (t1 - t2 + t3) t4, abs_add_le (t1 - t2) t3, abs_sub t1 t2]

/-- Two-time Gaussian covariance bracket `cov[U(t) sin X(t), V(s) sin Y(s)]` for bulk observable
`Ω_α` at time `t` and a site-pair sine factor `v_{xV}(s) sin(κ(q_j(s) - q_l(s)))` at time `s`. -/
def sinPairCovBracket {N : ℕ} (m : Fin N → ℝ) (κ : ℝ)
    (Ctt Css Cts : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (α β j l : Fin N) (xV : Fin N ⊕ Fin N) : ℝ :=
  sinProdCovBracket (Cts (Sum.inr α) xV / m α + Cts (Sum.inr β) xV / m β)
    (κ * ((Ctt (Sum.inr α) (Sum.inl α) - Ctt (Sum.inr α) (Sum.inl β)) / m α +
      (Ctt (Sum.inr β) (Sum.inl α) - Ctt (Sum.inr β) (Sum.inl β)) / m β))
    (κ * ((Cts (Sum.inr α) (Sum.inl j) - Cts (Sum.inr α) (Sum.inl l)) / m α +
      (Cts (Sum.inr β) (Sum.inl j) - Cts (Sum.inr β) (Sum.inl l)) / m β))
    (κ * (Cts (Sum.inl α) xV - Cts (Sum.inl β) xV)) (κ * (Css xV (Sum.inl j) - Css xV (Sum.inl l)))
    (κ ^ 2 * (Ctt (Sum.inl α) (Sum.inl α) - 2 * Ctt (Sum.inl α) (Sum.inl β) +
      Ctt (Sum.inl β) (Sum.inl β)))
    (κ ^ 2 * (Css (Sum.inl j) (Sum.inl j) - 2 * Css (Sum.inl j) (Sum.inl l) +
      Css (Sum.inl l) (Sum.inl l)))
    (κ ^ 2 * (Cts (Sum.inl α) (Sum.inl j) - Cts (Sum.inl α) (Sum.inl l) -
      Cts (Sum.inl β) (Sum.inl j) + Cts (Sum.inl β) (Sum.inl l)))

theorem sinPairCovBracket_def {N : ℕ} :
    (@sinPairCovBracket N) = fun m κ Ctt Css Cts α β j l xV ↦
      sinProdCovBracket (Cts (Sum.inr α) xV / m α + Cts (Sum.inr β) xV / m β)
        (κ * ((Ctt (Sum.inr α) (Sum.inl α) - Ctt (Sum.inr α) (Sum.inl β)) / m α +
          (Ctt (Sum.inr β) (Sum.inl α) - Ctt (Sum.inr β) (Sum.inl β)) / m β))
        (κ * ((Cts (Sum.inr α) (Sum.inl j) - Cts (Sum.inr α) (Sum.inl l)) / m α +
          (Cts (Sum.inr β) (Sum.inl j) - Cts (Sum.inr β) (Sum.inl l)) / m β))
        (κ * (Cts (Sum.inl α) xV - Cts (Sum.inl β) xV))
        (κ * (Css xV (Sum.inl j) - Css xV (Sum.inl l)))
        (κ ^ 2 * (Ctt (Sum.inl α) (Sum.inl α) - 2 * Ctt (Sum.inl α) (Sum.inl β) +
          Ctt (Sum.inl β) (Sum.inl β)))
        (κ ^ 2 * (Css (Sum.inl j) (Sum.inl j) - 2 * Css (Sum.inl j) (Sum.inl l) +
          Css (Sum.inl l) (Sum.inl l)))
        (κ ^ 2 * (Cts (Sum.inl α) (Sum.inl j) - Cts (Sum.inl α) (Sum.inl l) -
          Cts (Sum.inl β) (Sum.inl j) + Cts (Sum.inl β) (Sum.inl l))) := by rfl

@[simp] theorem sinPairCovBracket_apply {N : ℕ} (m : Fin N → ℝ) (κ : ℝ)
    (Ctt Css Cts : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (α β j l : Fin N) (xV : Fin N ⊕ Fin N) :
    sinPairCovBracket m κ Ctt Css Cts α β j l xV =
      sinProdCovBracket (Cts (Sum.inr α) xV / m α + Cts (Sum.inr β) xV / m β)
        (κ * ((Ctt (Sum.inr α) (Sum.inl α) - Ctt (Sum.inr α) (Sum.inl β)) / m α +
          (Ctt (Sum.inr β) (Sum.inl α) - Ctt (Sum.inr β) (Sum.inl β)) / m β))
        (κ * ((Cts (Sum.inr α) (Sum.inl j) - Cts (Sum.inr α) (Sum.inl l)) / m α +
          (Cts (Sum.inr β) (Sum.inl j) - Cts (Sum.inr β) (Sum.inl l)) / m β))
        (κ * (Cts (Sum.inl α) xV - Cts (Sum.inl β) xV))
        (κ * (Css xV (Sum.inl j) - Css xV (Sum.inl l)))
        (κ ^ 2 * (Ctt (Sum.inl α) (Sum.inl α) - 2 * Ctt (Sum.inl α) (Sum.inl β) +
          Ctt (Sum.inl β) (Sum.inl β)))
        (κ ^ 2 * (Css (Sum.inl j) (Sum.inl j) - 2 * Css (Sum.inl j) (Sum.inl l) +
          Css (Sum.inl l) (Sum.inl l)))
        (κ ^ 2 * (Cts (Sum.inl α) (Sum.inl j) - Cts (Sum.inl α) (Sum.inl l) -
          Cts (Sum.inl β) (Sum.inl j) + Cts (Sum.inl β) (Sum.inl l))) := by rfl

/-- Limit preservation for `sinPairCovBracket` under entrywise matrix convergence. -/
theorem tendsto_sinPairCovBracket {N : ℕ} {γ : Type*} {flt : Filter γ}
    (m : Fin N → ℝ) (κ : ℝ) {Ftt Fss Fts : γ → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    {Ctt Css Cts : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    (htt : ∀ x y, Tendsto (fun t ↦ Ftt t x y) flt (𝓝 (Ctt x y)))
    (hss : ∀ x y, Tendsto (fun t ↦ Fss t x y) flt (𝓝 (Css x y)))
    (hts : ∀ x y, Tendsto (fun t ↦ Fts t x y) flt (𝓝 (Cts x y)))
    (α β j l : Fin N) (xV : Fin N ⊕ Fin N) :
    Tendsto (fun t ↦ sinPairCovBracket m κ (Ftt t) (Fss t) (Fts t) α β j l xV) flt
      (𝓝 (sinPairCovBracket m κ Ctt Css Cts α β j l xV)) := by
  simp_rw [sinPairCovBracket_apply]
  exact tendsto_sinProdCovBracket (((hts _ _).div_const _).add ((hts _ _).div_const _))
    (((((htt _ _).sub (htt _ _)).div_const _).add
      (((htt _ _).sub (htt _ _)).div_const _)).const_mul κ)
    (((((hts _ _).sub (hts _ _)).div_const _).add
      (((hts _ _).sub (hts _ _)).div_const _)).const_mul κ)
    (((hts _ _).sub (hts _ _)).const_mul κ) (((hss _ _).sub (hss _ _)).const_mul κ)
    ((((htt _ _).sub ((htt _ _).const_mul 2)).add (htt _ _)).const_mul (κ ^ 2))
    ((((hss _ _).sub ((hss _ _).const_mul 2)).add (hss _ _)).const_mul (κ ^ 2))
    (((((hts _ _).sub (hts _ _)).sub (hts _ _)).add (hts _ _)).const_mul (κ ^ 2))

/-- Exact two-time Gaussian covariance `cov[(p_α/m_α + p_β/m_β) sin(κ(q_α-q_β)), v sin(κ(q_j-q_l))]`
expressed via `sinPairCovBracket`. -/
theorem cov_sin_pair_twoTime {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m M ζ T : Fin N → ℝ) {W : Fin N → ℝ≥0 → Ω → ℝ} (hW : ∀ j, IsBrownianReal (W j) P)
    (hind : iIndepFun (fun j ω t ↦ W j t ω) P) (κ : ℝ) (t s : ℝ≥0)
    (α β j l : Fin N) (xV : Fin N ⊕ Fin N) :
    let φ := ouDuhamelProcess m M ζ T W 0
    cov[fun ω ↦ ((φ t ω).ofLp (Sum.inr α) / m α + (φ t ω).ofLp (Sum.inr β) / m β) *
          Real.sin (κ * ((φ t ω).ofLp (Sum.inl α) - (φ t ω).ofLp (Sum.inl β))),
        fun ω ↦ (φ s ω).ofLp xV *
          Real.sin (κ * ((φ s ω).ofLp (Sum.inl j) - (φ s ω).ofLp (Sum.inl l))); P] =
      sinPairCovBracket m κ (ouSameTimeCov m M ζ T t) (ouSameTimeCov m M ζ T s)
        (ouTwoTimeCov m M ζ T t s) α β j l xV := by
  have := hind.isProbabilityMeasure; intro φ
  let U : Ω → ℝ := fun ω ↦ (m α)⁻¹ * (φ t ω).ofLp (Sum.inr α) + (m β)⁻¹ * (φ t ω).ofLp (Sum.inr β)
  let V : Ω → ℝ := fun ω ↦ 1 * (φ s ω).ofLp xV + 0 * (φ s ω).ofLp xV
  let X : Ω → ℝ := fun ω ↦ κ * ((φ t ω).ofLp (Sum.inl α) - (φ t ω).ofLp (Sum.inl β))
  let Y : Ω → ℝ := fun ω ↦ κ * ((φ s ω).ofLp (Sum.inl j) - (φ s ω).ofLp (Sum.inl l))
  let L4 : PhaseSpace N × PhaseSpace N →ₗ[ℝ] (ℝ × ℝ) × (ℝ × ℝ) :=
    { toFun := fun p ↦ (((m α)⁻¹ * p.1.ofLp (Sum.inr α) + (m β)⁻¹ * p.1.ofLp (Sum.inr β),
          1 * p.2.ofLp xV + 0 * p.2.ofLp xV),
        (κ * (p.1.ofLp (Sum.inl α) - p.1.ofLp (Sum.inl β)),
          κ * (p.2.ofLp (Sum.inl j) - p.2.ofLp (Sum.inl l))))
      map_add' := fun a b ↦ by ext <;> simp <;> ring
      map_smul' := fun r a ↦ by ext <;> simp <;> ring }
  have hUVXY : HasGaussianLaw (fun ω ↦ ((U ω, V ω), (X ω, Y ω))) P :=
    hasGaussianLaw_ou_lin m M ζ T hW hind t s L4
  have hX_eq : X = fun ω ↦ κ * (φ t ω).ofLp (Sum.inl α) + (-κ) * (φ t ω).ofLp (Sum.inl β) := by
    ext ω; simp only [X]; ring
  have hY_eq : Y = fun ω ↦ κ * (φ s ω).ofLp (Sum.inl j) + (-κ) * (φ s ω).ofLp (Sum.inl l) := by
    ext ω; simp only [Y]; ring
  have hUm : ∫ ω, U ω ∂P = 0 := integral_ou_lin2 m M ζ T hW _ _ t t _ _
  have hVm : ∫ ω, V ω ∂P = 0 := integral_ou_lin2 m M ζ T hW _ _ s s _ _
  have hXm : ∫ ω, X ω ∂P = 0 := by rw [hX_eq]; exact integral_ou_lin2 m M ζ T hW _ _ t t _ _
  have hYm : ∫ ω, Y ω ∂P = 0 := by rw [hY_eq]; exact integral_ou_lin2 m M ζ T hW _ _ s s _ _
  have hUSX : MemLp (fun ω ↦ U ω * Real.sin (X ω)) 2 P :=
    memLp_ou_lin2_mul_bounded m M ζ T hW hind (m α)⁻¹ (m β)⁻¹ t t
      (Sum.inr α) (Sum.inr β) (Sum.inl α) (Sum.inl β) κ Real.continuous_sin Real.abs_sin_le_one
  have hVSY : MemLp (fun ω ↦ V ω * Real.sin (Y ω)) 2 P :=
    memLp_ou_lin2_mul_bounded m M ζ T hW hind 1 0 s s xV xV
      (Sum.inl j) (Sum.inl l) κ Real.continuous_sin Real.abs_sin_le_one
  let p1 := ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)
  let p2 := ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)
  have hUX : HasGaussianLaw (fun ω ↦ (U ω, X ω)) P :=
    hUVXY.map_fun (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp p1).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp p2))
  have hVY : HasGaussianLaw (fun ω ↦ (V ω, Y ω)) P :=
    hUVXY.map_fun (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp p1).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp p2))
  have hL : (fun ω ↦ ((φ t ω).ofLp (Sum.inr α) / m α + (φ t ω).ofLp (Sum.inr β) / m β) *
      Real.sin (κ * ((φ t ω).ofLp (Sum.inl α) - (φ t ω).ofLp (Sum.inl β)))) =
      fun ω ↦ U ω * Real.sin (X ω) := by ext ω; simp only [U, X, div_eq_mul_inv]; ring
  have hR : (fun ω ↦ (φ s ω).ofLp xV *
      Real.sin (κ * ((φ s ω).ofLp (Sum.inl j) - (φ s ω).ofLp (Sum.inl l)))) =
      fun ω ↦ V ω * Real.sin (Y ω) := by ext ω; simp only [V, Y, one_mul, zero_mul, add_zero]
  have hmul : (fun ω ↦ U ω * Real.sin (X ω)) * (fun ω ↦ V ω * Real.sin (Y ω)) =
      fun ω ↦ U ω * V ω * Real.sin (X ω) * Real.sin (Y ω) := by
    ext ω; simp only [Pi.mul_apply]; ring
  rw [hL, hR, covariance_eq_sub hUSX hVSY, hmul,
    integral_mul_mul_sin_mul_sin_of_hasGaussianLaw_cov hUVXY hUm hVm hXm hYm,
    integral_mul_sin_of_hasGaussianLaw hUX hUm hXm,
    integral_mul_sin_of_hasGaussianLaw hVY hVm hYm,
    sinPairCovBracket_apply, sinProdCovBracket_apply]
  have hUV_c : cov[U, V; P] = ouTwoTimeCov m M ζ T t s (Sum.inr α) xV / m α +
      ouTwoTimeCov m M ζ T t s (Sum.inr β) xV / m β := by
    rw [cov_ou_lin2_lin2 m M ζ T hW hind]; simp only [div_eq_mul_inv]; ring
  have hUX_c : cov[U, X; P] = κ * ((ouSameTimeCov m M ζ T t (Sum.inr α) (Sum.inl α) -
        ouSameTimeCov m M ζ T t (Sum.inr α) (Sum.inl β)) / m α +
      (ouSameTimeCov m M ζ T t (Sum.inr β) (Sum.inl α) -
        ouSameTimeCov m M ζ T t (Sum.inr β) (Sum.inl β)) / m β) := by
    rw [hX_eq, cov_ou_lin2_lin2 m M ζ T hW hind, ouTwoTimeCov_self]
    simp only [div_eq_mul_inv]; ring
  have hUY_c : cov[U, Y; P] = κ * ((ouTwoTimeCov m M ζ T t s (Sum.inr α) (Sum.inl j) -
        ouTwoTimeCov m M ζ T t s (Sum.inr α) (Sum.inl l)) / m α +
      (ouTwoTimeCov m M ζ T t s (Sum.inr β) (Sum.inl j) -
        ouTwoTimeCov m M ζ T t s (Sum.inr β) (Sum.inl l)) / m β) := by
    rw [hY_eq, cov_ou_lin2_lin2 m M ζ T hW hind]; simp only [div_eq_mul_inv]; ring
  have hVX_c : cov[V, X; P] = κ * (ouTwoTimeCov m M ζ T t s (Sum.inl α) xV -
      ouTwoTimeCov m M ζ T t s (Sum.inl β) xV) := by
    rw [covariance_comm, hX_eq, cov_ou_lin2_lin2 m M ζ T hW hind]; ring
  have hVY_c : cov[V, Y; P] = κ * (ouSameTimeCov m M ζ T s xV (Sum.inl j) -
      ouSameTimeCov m M ζ T s xV (Sum.inl l)) := by
    rw [hY_eq, cov_ou_lin2_lin2 m M ζ T hW hind, ouTwoTimeCov_self]; ring
  have hvX_c : Var[X; P] = κ ^ 2 * (ouSameTimeCov m M ζ T t (Sum.inl α) (Sum.inl α) -
      2 * ouSameTimeCov m M ζ T t (Sum.inl α) (Sum.inl β) +
      ouSameTimeCov m M ζ T t (Sum.inl β) (Sum.inl β)) := by
    rw [hX_eq, var_ou_lin2 m M ζ T hW hind, ouTwoTimeCov_self,
      ← (isSymm_ouSameTimeCov m M ζ T t).apply (Sum.inl β) (Sum.inl α)]; ring
  have hvY_c : Var[Y; P] = κ ^ 2 * (ouSameTimeCov m M ζ T s (Sum.inl j) (Sum.inl j) -
      2 * ouSameTimeCov m M ζ T s (Sum.inl j) (Sum.inl l) +
      ouSameTimeCov m M ζ T s (Sum.inl l) (Sum.inl l)) := by
    rw [hY_eq, var_ou_lin2 m M ζ T hW hind, ouTwoTimeCov_self,
      ← (isSymm_ouSameTimeCov m M ζ T s).apply (Sum.inl l) (Sum.inl j)]; ring
  have hXY_c : cov[X, Y; P] = κ ^ 2 * (ouTwoTimeCov m M ζ T t s (Sum.inl α) (Sum.inl j) -
      ouTwoTimeCov m M ζ T t s (Sum.inl α) (Sum.inl l) -
      ouTwoTimeCov m M ζ T t s (Sum.inl β) (Sum.inl j) +
      ouTwoTimeCov m M ζ T t s (Sum.inl β) (Sum.inl l)) := by
    rw [hX_eq, hY_eq, cov_ou_lin2_lin2 m M ζ T hW hind]; ring
  rw [hUV_c, hUX_c, hUY_c, hVX_c, hVY_c, hvX_c, hvY_c, hXY_c]

private lemma quad_sq_le_quartic {N : ℕ} (v : PhaseSpace N) :
    (1 + ∑ x : Fin N ⊕ Fin N, |v.ofLp x| ^ 2) ^ 2 ≤
      2 * (1 + ((Fintype.card (Fin N ⊕ Fin N) : ℝ) + 1) *
        ∑ x : Fin N ⊕ Fin N, |v.ofLp x| ^ 4) := by
  have hcs0 : (∑ x : Fin N ⊕ Fin N, |v.ofLp x| ^ 2) ^ 2 ≤
      (Fintype.card (Fin N ⊕ Fin N) : ℝ) * ∑ x : Fin N ⊕ Fin N, (|v.ofLp x| ^ 2) ^ 2 := by
    simpa only [Finset.card_univ] using sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset (Fin N ⊕ Fin N))) (f := fun x ↦ |v.ofLp x| ^ 2)
  have hcs : (∑ x : Fin N ⊕ Fin N, |v.ofLp x| ^ 2) ^ 2 ≤
      (Fintype.card (Fin N ⊕ Fin N) : ℝ) * ∑ x : Fin N ⊕ Fin N, |v.ofLp x| ^ 4 :=
    hcs0.trans_eq (congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring))
  have h2ab : (1 + ∑ x : Fin N ⊕ Fin N, |v.ofLp x| ^ 2) ^ 2 ≤
      2 * (1 ^ 2 + (∑ x : Fin N ⊕ Fin N, |v.ofLp x| ^ 2) ^ 2) := by
    nlinarith [sq_nonneg (1 - ∑ x : Fin N ⊕ Fin N, |v.ofLp x| ^ 2)]
  have hsum_nn : 0 ≤ ∑ x : Fin N ⊕ Fin N, |v.ofLp x| ^ 4 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  nlinarith

private lemma quad_mul_quad_le_quartic {N : ℕ} (C₁ C₂ : ℝ) (hC1 : 0 ≤ C₁) (hC2 : 0 ≤ C₂)
    (u v : PhaseSpace N) :
    (C₁ * (1 + ∑ x, |u.ofLp x| ^ 2)) * (C₂ * (1 + ∑ x, |v.ofLp x| ^ 2)) ≤
      (C₁ * C₂ * (2 * ((Fintype.card (Fin N ⊕ Fin N) : ℝ) + 1) + 2)) *
        (1 + ∑ x, |u.ofLp x| ^ 4 + ∑ x, |v.ofLp x| ^ 4) := by
  let K : ℝ := (Fintype.card (Fin N ⊕ Fin N) : ℝ) + 1
  have h12 : (1 + ∑ x, |u.ofLp x| ^ 2) * (1 + ∑ x, |v.ofLp x| ^ 2) ≤
      (1 / 2 : ℝ) * ((1 + ∑ x, |u.ofLp x| ^ 2) ^ 2 + (1 + ∑ x, |v.ofLp x| ^ 2) ^ 2) := by
    nlinarith [sq_nonneg ((1 + ∑ x, |u.ofLp x| ^ 2) - (1 + ∑ x, |v.ofLp x| ^ 2))]
  have hK1 : 1 ≤ K := by
    dsimp [K]; linarith [(Nat.cast_nonneg _ : 0 ≤ (Fintype.card (Fin N ⊕ Fin N) : ℝ))]
  have hu4 : 0 ≤ ∑ x : Fin N ⊕ Fin N, |u.ofLp x| ^ 4 := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hv4 : 0 ≤ ∑ x : Fin N ⊕ Fin N, |v.ofLp x| ^ 4 := Finset.sum_nonneg fun _ _ ↦ by positivity
  calc (C₁ * (1 + ∑ x, |u.ofLp x| ^ 2)) * (C₂ * (1 + ∑ x, |v.ofLp x| ^ 2))
      = (C₁ * C₂) * ((1 + ∑ x, |u.ofLp x| ^ 2) * (1 + ∑ x, |v.ofLp x| ^ 2)) := by ring
    _ ≤ (C₁ * C₂) * ((1 / 2 : ℝ) * ((1 + ∑ x, |u.ofLp x| ^ 2) ^ 2 +
          (1 + ∑ x, |v.ofLp x| ^ 2) ^ 2)) := mul_le_mul_of_nonneg_left h12 (mul_nonneg hC1 hC2)
    _ ≤ (C₁ * C₂) * ((1 / 2 : ℝ) * (2 * (1 + K * ∑ x, |u.ofLp x| ^ 4) +
          2 * (1 + K * ∑ x, |v.ofLp x| ^ 4))) := by
        gcongr; exacts [quad_sq_le_quartic u, quad_sq_le_quartic v]
    _ ≤ (C₁ * C₂ * (2 * K + 2)) * (1 + ∑ x, |u.ofLp x| ^ 4 + ∑ x, |v.ofLp x| ^ 4) := by
        rw [mul_assoc (C₁ * C₂)]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg hC1 hC2)

/-- Product-measure integrability on `(0, t] × Ω` for products of quadratically bounded
continuous observables evaluated along `ouDuhamelProcess`. -/
theorem integrable_ou_quad_prod {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m M ζ T : Fin N → ℝ) {W : Fin N → ℝ≥0 → Ω → ℝ} (hW : ∀ j, IsBrownianReal (W j) P)
    (hind : iIndepFun (fun j ω t ↦ W j t ω) P) (t : ℝ≥0) {F₁ F₂ : PhaseSpace N → ℝ}
    (hF1_cont : Continuous F₁) (hF2_cont : Continuous F₂)
    (hF1_bd : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ v : PhaseSpace N,
      |F₁ v| ≤ C₁ * (1 + ∑ x : Fin N ⊕ Fin N, |v.ofLp x| ^ 2))
    (hF2_bd : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ v : PhaseSpace N,
      |F₂ v| ≤ C₂ * (1 + ∑ x : Fin N ⊕ Fin N, |v.ofLp x| ^ 2)) :
    Integrable (fun q : ℝ × Ω ↦
        F₁ (ouDuhamelProcess m M ζ T W 0 t q.2) *
          F₂ (ouDuhamelProcess m M ζ T W 0 q.1.toNNReal q.2))
      ((volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))).prod P) := by
  obtain ⟨C₁, hC1, hbd1⟩ := hF1_bd; obtain ⟨C₂, hC2, hbd2⟩ := hF2_bd
  refine integrable_ouDuhamelProcess_prod_of_bound m M ζ T hW hind t (F := fun u v ↦ F₁ u * F₂ v)
    ((hF1_cont.comp continuous_fst).mul (hF2_cont.comp continuous_snd))
    ⟨C₁ * C₂ * (2 * ((Fintype.card (Fin N ⊕ Fin N) : ℝ) + 1) + 2), fun u v ↦ by
      rw [abs_mul]
      exact (mul_le_mul (hbd1 u) (hbd2 v) (abs_nonneg _) (by positivity)).trans
        (quad_mul_quad_le_quartic C₁ C₂ hC1 hC2 u v)⟩

/-- Product-measure square-integrability on `(0, t] × Ω` for a quadratically bounded
continuous observable evaluated along `ouDuhamelProcess`. -/
theorem integrable_ou_sq_of_quad_bound {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m M ζ T : Fin N → ℝ) {W : Fin N → ℝ≥0 → Ω → ℝ} (hW : ∀ j, IsBrownianReal (W j) P)
    (hind : iIndepFun (fun j ω t ↦ W j t ω) P) (t : ℝ≥0) {F : PhaseSpace N → ℝ}
    (hF_cont : Continuous F) (hF_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ v : PhaseSpace N,
      |F v| ≤ C * (1 + ∑ x : Fin N ⊕ Fin N, |v.ofLp x| ^ 2)) :
    Integrable (fun q : ℝ × Ω ↦ (F (ouDuhamelProcess m M ζ T W 0 q.1.toNNReal q.2)) ^ 2)
      ((volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))).prod P) := by
  obtain ⟨C, hC, hbd⟩ := hF_bd
  refine integrable_ouDuhamelProcess_prod_of_bound m M ζ T hW hind t (F := fun _ v ↦ F v ^ 2)
    (hF_cont.pow 2 |>.comp continuous_snd)
    ⟨C * C * (2 * ((Fintype.card (Fin N ⊕ Fin N) : ℝ) + 1) + 2), fun u v ↦ by
      have hu4 : 0 ≤ ∑ x : Fin N ⊕ Fin N, |u.ofLp x| ^ 4 :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hv4 : 0 ≤ ∑ x : Fin N ⊕ Fin N, |v.ofLp x| ^ 4 :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hK : 0 ≤ (Fintype.card (Fin N ⊕ Fin N) : ℝ) := Nat.cast_nonneg _
      have hpoly : 2 * (1 + ((Fintype.card (Fin N ⊕ Fin N) : ℝ) + 1) * ∑ x, |v.ofLp x| ^ 4) ≤
          (2 * ((Fintype.card (Fin N ⊕ Fin N) : ℝ) + 1) + 2) *
            (1 + ∑ x, |u.ofLp x| ^ 4 + ∑ x, |v.ofLp x| ^ 4) := by
        nlinarith
      calc |F v ^ 2| = |F v| ^ 2 := by rw [abs_pow]
        _ ≤ (C * (1 + ∑ x, |v.ofLp x| ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hbd v) 2
        _ = (C * C) * (1 + ∑ x, |v.ofLp x| ^ 2) ^ 2 := by ring
        _ ≤ (C * C) * (2 * (1 + ((Fintype.card (Fin N ⊕ Fin N) : ℝ) + 1) *
              ∑ x, |v.ofLp x| ^ 4)) :=
            mul_le_mul_of_nonneg_left (quad_sq_le_quartic v) (mul_nonneg hC hC)
        _ ≤ (C * C * (2 * ((Fintype.card (Fin N ⊕ Fin N) : ℝ) + 1) + 2)) *
              (1 + ∑ x, |u.ofLp x| ^ 4 + ∑ x, |v.ofLp x| ^ 4) := by
            rw [mul_assoc (C * C)]; exact mul_le_mul_of_nonneg_left hpoly (mul_nonneg hC hC)⟩

end SharedHelpers

/-! ### 1. Boundary Contribution `-⟨Ω; F_t⟩₀` (Eqs. (27), (29)–(30)) -/

section BoundaryContribution

/-- Exact finite-`t` covariance `⟨Ω(φ(t)); F(φ(t))⟩₀` expressed via `ouSameTimeCov`. -/
def bdryFluxFinite {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (α : Fin N) (t : ℝ≥0) : ℝ :=
  let C := ouSameTimeCov m M ζ T t
  ∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
    (lam α β * lam j l * κ ^ 2 / (4 * ζ j * m j * T j)) *
      sinPairCovBracket m κ C C C α β j l (Sum.inr j)

theorem bdryFluxFinite_def {N : ℕ} : (@bdryFluxFinite N) = fun m M ζ T lam κ α t ↦
    let C := ouSameTimeCov m M ζ T t
    ∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
      (lam α β * lam j l * κ ^ 2 / (4 * ζ j * m j * T j)) *
        sinPairCovBracket m κ C C C α β j l (Sum.inr j) := by rfl

@[simp] theorem bdryFluxFinite_apply {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (α : Fin N) (t : ℝ≥0) : bdryFluxFinite m M ζ T lam κ α t =
    let C := ouSameTimeCov m M ζ T t
    ∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
      (lam α β * lam j l * κ ^ 2 / (4 * ζ j * m j * T j)) *
        sinPairCovBracket m κ C C C α β j l (Sum.inr j) := by rfl

/-- **Exact finite-`t` boundary covariance (Eq. (27))**:
`cov[Ω(φ(t)), F(φ(t)); P] = bdryFluxFinite m M ζ T lam κ α t`. -/
theorem covariance_bulkObservableOmega_girsanovBoundaryF_eq {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (m M ζ T : Fin N → ℝ) {W : Fin N → ℝ≥0 → Ω → ℝ}
    (hW : ∀ j, IsBrownianReal (W j) P) (hind : iIndepFun (fun j ω t ↦ W j t ω) P)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (α : Fin N) (t : ℝ≥0) :
    cov[fun ω ↦ bulkObservableOmega m lam κ α (ouDuhamelProcess m M ζ T W 0 t ω),
        fun ω ↦ girsanovBoundaryF m ζ T lam κ (ouDuhamelProcess m M ζ T W 0 t ω); P] =
      bdryFluxFinite m M ζ T lam κ α t := by
  have := hind.isProbabilityMeasure; let φ := ouDuhamelProcess m M ζ T W 0
  have hOm : (fun ω ↦ bulkObservableOmega m lam κ α (φ t ω)) = fun ω ↦
      ∑ β ∈ Finset.univ.filter (α < ·), (lam α β * κ / 2) *
        (((m α)⁻¹ * (φ t ω).ofLp (Sum.inr α) + (m β)⁻¹ * (φ t ω).ofLp (Sum.inr β)) *
          Real.sin (κ * ((φ t ω).ofLp (Sum.inl α) - (φ t ω).ofLp (Sum.inl β)))) := by
    ext ω; simp only [bulkObservableOmega_apply, rightHeatFlux_apply, pairForce_apply,
      posCoord_apply, momCoord_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ ↦ by ring
  have hF : (fun ω ↦ girsanovBoundaryF m ζ T lam κ (φ t ω)) = fun ω ↦
      ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j, (lam j l * κ / (2 * ζ j * m j * T j)) *
        ((1 * (φ t ω).ofLp (Sum.inr j) + 0 * (φ t ω).ofLp (Sum.inr j)) *
          Real.sin (κ * ((φ t ω).ofLp (Sum.inl j) - (φ t ω).ofLp (Sum.inl l)))) := by
    ext ω; simp only [girsanovBoundaryF_apply, pairForce_apply, posCoord_apply, momCoord_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hMem_Om (β : Fin N) := (memLp_ou_lin2_mul_bounded m M ζ T hW hind (m α)⁻¹ (m β)⁻¹ t t
    (Sum.inr α) (Sum.inr β) (Sum.inl α) (Sum.inl β) κ Real.continuous_sin
    Real.abs_sin_le_one).const_mul (lam α β * κ / 2)
  have hMem_F (j l : Fin N) := (memLp_ou_lin2_mul_bounded m M ζ T hW hind 1 0 t t
    (Sum.inr j) (Sum.inr j) (Sum.inl j) (Sum.inl l) κ Real.continuous_sin
    Real.abs_sin_le_one).const_mul (lam j l * κ / (2 * ζ j * m j * T j))
  rw [hOm, hF, covariance_fun_sum_fun_sum' (fun β _ ↦ hMem_Om β)
    (fun j _ ↦ memLp_finset_sum_fn _ _ fun l _ ↦ hMem_F j l), bdryFluxFinite_apply]
  refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covariance_fun_sum_right' (fun l _ ↦ hMem_F j l) (hMem_Om β)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]
  have h1 : (fun ω ↦ ((m α)⁻¹ * (φ t ω).ofLp (Sum.inr α) + (m β)⁻¹ * (φ t ω).ofLp (Sum.inr β)) *
      Real.sin (κ * ((φ t ω).ofLp (Sum.inl α) - (φ t ω).ofLp (Sum.inl β)))) =
      fun ω ↦ ((φ t ω).ofLp (Sum.inr α) / m α + (φ t ω).ofLp (Sum.inr β) / m β) *
        Real.sin (κ * ((φ t ω).ofLp (Sum.inl α) - (φ t ω).ofLp (Sum.inl β))) := by ext ω; ring
  have h2 : (fun ω ↦ (1 * (φ t ω).ofLp (Sum.inr j) + 0 * (φ t ω).ofLp (Sum.inr j)) *
      Real.sin (κ * ((φ t ω).ofLp (Sum.inl j) - (φ t ω).ofLp (Sum.inl l)))) =
      fun ω ↦ (φ t ω).ofLp (Sum.inr j) *
        Real.sin (κ * ((φ t ω).ofLp (Sum.inl j) - (φ t ω).ofLp (Sum.inl l))) := by ext ω; ring
  rw [h1, h2, cov_sin_pair_twoTime m M ζ T hW hind κ t t α β j l (Sum.inr j), ouTwoTimeCov_self]
  ring

/-- Stationary `t → ∞` limit of `-⟨Ω(φ(t)); F(φ(t))⟩₀` (Eq. (29), `\label{eq:Ftdone}`,
corrected with `κ²` scaling). -/
def bdryFluxStationary {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (α : Fin N) : ℝ :=
  ∑ β ∈ Finset.univ.filter (α < ·), ∑ l ∈ Finset.univ.erase α,
    (lam α β * lam α l * κ ^ 2 / (8 * ζ α * m α)) *
      (Real.exp (-κ ^ 2 * (4 * (T α / M α) + T β / M β + T l / M l +
          (if l = β then 2 * (T β / M β) else 0)) / 2) -
        Real.exp (-κ ^ 2 * (T β / M β + T l / M l -
          (if l = β then 2 * (T β / M β) else 0)) / 2)) +
  ∑ β ∈ Finset.univ.filter (α < ·), ∑ l ∈ Finset.univ.erase β,
    (lam α β * lam β l * κ ^ 2 / (8 * ζ β * m β)) *
      (Real.exp (-κ ^ 2 * (T α / M α + T l / M l -
          (if l = α then 2 * (T α / M α) else 0)) / 2) -
        Real.exp (-κ ^ 2 * (4 * (T β / M β) + T α / M α + T l / M l +
          (if l = α then 2 * (T α / M α) else 0)) / 2))

theorem bdryFluxStationary_def {N : ℕ} : (@bdryFluxStationary N) = fun m M ζ T lam κ α ↦
    ∑ β ∈ Finset.univ.filter (α < ·), ∑ l ∈ Finset.univ.erase α,
      (lam α β * lam α l * κ ^ 2 / (8 * ζ α * m α)) *
        (Real.exp (-κ ^ 2 * (4 * (T α / M α) + T β / M β + T l / M l +
            (if l = β then 2 * (T β / M β) else 0)) / 2) -
          Real.exp (-κ ^ 2 * (T β / M β + T l / M l -
            (if l = β then 2 * (T β / M β) else 0)) / 2)) +
    ∑ β ∈ Finset.univ.filter (α < ·), ∑ l ∈ Finset.univ.erase β,
      (lam α β * lam β l * κ ^ 2 / (8 * ζ β * m β)) *
        (Real.exp (-κ ^ 2 * (T α / M α + T l / M l -
            (if l = α then 2 * (T α / M α) else 0)) / 2) -
          Real.exp (-κ ^ 2 * (4 * (T β / M β) + T α / M α + T l / M l +
            (if l = α then 2 * (T α / M α) else 0)) / 2)) := by rfl

@[simp] theorem bdryFluxStationary_apply {N : ℕ} (m M ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (α : Fin N) : bdryFluxStationary m M ζ T lam κ α =
    ∑ β ∈ Finset.univ.filter (α < ·), ∑ l ∈ Finset.univ.erase α,
      (lam α β * lam α l * κ ^ 2 / (8 * ζ α * m α)) *
        (Real.exp (-κ ^ 2 * (4 * (T α / M α) + T β / M β + T l / M l +
            (if l = β then 2 * (T β / M β) else 0)) / 2) -
          Real.exp (-κ ^ 2 * (T β / M β + T l / M l -
            (if l = β then 2 * (T β / M β) else 0)) / 2)) +
    ∑ β ∈ Finset.univ.filter (α < ·), ∑ l ∈ Finset.univ.erase β,
      (lam α β * lam β l * κ ^ 2 / (8 * ζ β * m β)) *
        (Real.exp (-κ ^ 2 * (T α / M α + T l / M l -
            (if l = α then 2 * (T α / M α) else 0)) / 2) -
          Real.exp (-κ ^ 2 * (4 * (T β / M β) + T α / M α + T l / M l +
            (if l = α then 2 * (T α / M α) else 0)) / 2)) := by rfl

/-- **Stationary `t → ∞` limit of `-⟨Ω(φ(t)); F(φ(t))⟩₀` (Eq. (29) corrected)**. -/
theorem tendsto_neg_covariance_bulkObservableOmega_girsanovBoundaryF {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {m M ζ T : Fin N → ℝ}
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j) (hT : ∀ j, 0 < T j)
    {W : Fin N → ℝ≥0 → Ω → ℝ} (hW : ∀ j, IsBrownianReal (W j) P)
    (hind : iIndepFun (fun j ω t ↦ W j t ω) P) (lam : Fin N → Fin N → ℝ) (κ : ℝ) (α : Fin N) :
    Tendsto (fun t : ℝ≥0 ↦ -cov[fun ω ↦ bulkObservableOmega m lam κ α
        (ouDuhamelProcess m M ζ T W 0 t ω),
        fun ω ↦ girsanovBoundaryF m ζ T lam κ (ouDuhamelProcess m M ζ T W 0 t ω); P])
      atTop (𝓝 (bdryFluxStationary m M ζ T lam κ α)) := by
  simp_rw [covariance_bulkObservableOmega_girsanovBoundaryF_eq m M ζ T hW hind lam κ α,
    bdryFluxFinite_apply]
  have hc (x y : Fin N ⊕ Fin N) : Tendsto (fun t : ℝ≥0 ↦ ouSameTimeCov m M ζ T t x y) atTop
      (𝓝 (stationaryCov m M T x y)) :=
    (continuous_apply_apply x y).continuousAt.tendsto.comp
      (tendsto_ouSameTimeCov_atTop hm hM hζ fun j ↦ (hT j).le)
  let C := stationaryCov m M T
  let limSum : ℝ := -∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
    (lam α β * lam j l * κ ^ 2 / (4 * ζ j * m j * T j)) *
      sinPairCovBracket m κ C C C α β j l (Sum.inr j)
  have htend : Tendsto (fun t : ℝ≥0 ↦ -let C' := ouSameTimeCov m M ζ T t
      ∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
        (lam α β * lam j l * κ ^ 2 / (4 * ζ j * m j * T j)) *
          sinPairCovBracket m κ C' C' C' α β j l (Sum.inr j)) atTop (𝓝 limSum) :=
    Tendsto.neg (tendsto_finsetSum _ fun β _ ↦ tendsto_finsetSum _ fun j _ ↦
      tendsto_finsetSum _ fun l _ ↦
        (tendsto_sinPairCovBracket m κ hc hc hc α β j l (Sum.inr j)).const_mul _)
  suffices h_eq : limSum = bdryFluxStationary m M ζ T lam κ α by rwa [← h_eq]
  have hC0 (a b : Fin N) : C (Sum.inr a) (Sum.inl b) = 0 := by simp [C, stationaryCov_apply]
  have hC0' (a b : Fin N) : C (Sum.inl a) (Sum.inr b) = 0 := by simp [C, stationaryCov_apply]
  have hCqq (a b : Fin N) : C (Sum.inl a) (Sum.inl b) = if a = b then T a / M a else 0 := by
    by_cases hab : a = b <;> simp [C, stationaryCov_apply, hab]
  have hCpp (a b : Fin N) : C (Sum.inr a) (Sum.inr b) = if a = b then m a * T a else 0 := by
    by_cases hab : a = b <;> simp [C, stationaryCov_apply, hab]
  dsimp only [limSum]
  rw [← Finset.sum_neg_distrib, bdryFluxStationary_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  have hαβ : α ≠ β := ne_of_lt (Finset.mem_filter.mp hβ).2
  let g : Fin N → ℝ := fun j ↦ -∑ l ∈ Finset.univ.erase j,
    (lam α β * lam j l * κ ^ 2 / (4 * ζ j * m j * T j)) *
      sinPairCovBracket m κ C C C α β j l (Sum.inr j)
  rw [← Finset.sum_neg_distrib]; change ∑ j : Fin N, g j = _
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ α),
    ← Finset.add_sum_erase (Finset.univ.erase α) g
      (Finset.mem_erase.mpr ⟨hαβ.symm, Finset.mem_univ β⟩),
    Finset.sum_eq_zero (fun j hj ↦ neg_eq_zero.mpr (Finset.sum_eq_zero fun l _ ↦ by
      have hjα : α ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1.symm
      have hjβ : β ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp [sinPairCovBracket_apply, sinProdCovBracket_apply, hC0, hC0', hCpp, hjα,
        hjβ])), add_zero]
  have hmatch {A B C e₁ e₂ f₁ f₂ : ℝ} (hc : A * (1 / 2 * B) = C) (h1 : e₁ = f₂) (h2 : e₂ = f₁) :
      -(A * (1 / 2 * (B * Real.exp e₁ - B * Real.exp e₂))) =
        C * (Real.exp f₁ - Real.exp f₂) := by rw [h1, h2, ← hc]; ring
  dsimp only [g]; congr 1
  · rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlα : α ≠ l := (Finset.mem_erase.mp hl).1.symm
    simp only [sinPairCovBracket_apply, sinProdCovBracket_apply, hC0, hC0', hCqq, hCpp,
      hαβ, hαβ.symm, hlα, ↓reduceIte, mul_zero, zero_mul, sub_zero, add_zero]
    by_cases hlβ : l = β
    · subst hlβ; simp only [↓reduceIte]
      exact hmatch (by field_simp [(hm α).ne', (hT α).ne', (hζ α).ne']; ring) (by ring) (by ring)
    · have hβl : β ≠ l := fun h ↦ hlβ h.symm; simp only [hlβ, hβl, ↓reduceIte]
      exact hmatch (by field_simp [(hm α).ne', (hT α).ne', (hζ α).ne']; ring) (by ring) (by ring)
  · rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlβ : β ≠ l := (Finset.mem_erase.mp hl).1.symm
    simp only [sinPairCovBracket_apply, sinProdCovBracket_apply, hC0, hC0', hCqq, hCpp,
      hαβ, hlβ, ↓reduceIte, mul_zero, zero_mul, sub_zero, add_zero]
    by_cases hlα : l = α
    · subst hlα; simp only [↓reduceIte]
      exact hmatch (by field_simp [(hm β).ne', (hT β).ne', (hζ β).ne']; ring) (by ring) (by ring)
    · have hαl : α ≠ l := fun h ↦ hlα h.symm; simp only [hlα, hαl, ↓reduceIte]
      exact hmatch (by field_simp [(hm β).ne', (hT β).ne', (hζ β).ne']; ring) (by ring) (by ring)

/-- Low-temperature `τ → 0⁺` limit of the scaled boundary contribution
`τ⁻¹ * (-⟨Ω; F_t⟩₀)` (Eq. (30), `\label{eq:FtTpeq}`, corrected with `κ⁴` scaling). -/
def fluxBoundaryLim {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (α : Fin N) : ℝ :=
  ∑ β ∈ Finset.univ.filter (α < ·), (lam α β * κ ^ 4 / 4) * (T α / M α + T β / M β) *
    (lam β α / (ζ β * m β) - lam α β / (ζ α * m α)) +
  ∑ β ∈ Finset.univ.filter (α < ·), ∑ l ∈ (Finset.univ.erase α).erase β,
    (lam α β * κ ^ 4 / 4) *
      (lam β l / (ζ β * m β) * (T β / M β) - lam α l / (ζ α * m α) * (T α / M α))

theorem fluxBoundaryLim_def {N : ℕ} : (@fluxBoundaryLim N) = fun m M ζ T lam κ α ↦
    ∑ β ∈ Finset.univ.filter (α < ·), (lam α β * κ ^ 4 / 4) * (T α / M α + T β / M β) *
      (lam β α / (ζ β * m β) - lam α β / (ζ α * m α)) +
    ∑ β ∈ Finset.univ.filter (α < ·), ∑ l ∈ (Finset.univ.erase α).erase β,
      (lam α β * κ ^ 4 / 4) *
        (lam β l / (ζ β * m β) * (T β / M β) - lam α l / (ζ α * m α) * (T α / M α)) := by rfl

@[simp] theorem fluxBoundaryLim_apply {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (α : Fin N) : fluxBoundaryLim m M ζ T lam κ α =
    ∑ β ∈ Finset.univ.filter (α < ·), (lam α β * κ ^ 4 / 4) * (T α / M α + T β / M β) *
      (lam β α / (ζ β * m β) - lam α β / (ζ α * m α)) +
    ∑ β ∈ Finset.univ.filter (α < ·), ∑ l ∈ (Finset.univ.erase α).erase β,
      (lam α β * κ ^ 4 / 4) *
        (lam β l / (ζ β * m β) * (T β / M β) - lam α l / (ζ α * m α) * (T α / M α)) := by rfl

/-- Simplified `fluxBoundaryLim` formula when the coupling matrix `lam` is symmetric. -/
theorem fluxBoundaryLim_eq_of_symm {N : ℕ} (m M ζ T : Fin N → ℝ)
    {lam : Fin N → Fin N → ℝ} (hlam : ∀ j l, lam j l = lam l j) (κ : ℝ) (α : Fin N) :
    fluxBoundaryLim m M ζ T lam κ α =
      ∑ β ∈ Finset.univ.filter (α < ·), (lam α β ^ 2 * κ ^ 4 / 4) * (T α / M α + T β / M β) *
        (1 / (ζ β * m β) - 1 / (ζ α * m α)) +
      ∑ β ∈ Finset.univ.filter (α < ·), ∑ l ∈ (Finset.univ.erase α).erase β,
        (lam α β * κ ^ 4 / 4) *
          (lam β l / (ζ β * m β) * (T β / M β) - lam α l / (ζ α * m α) * (T α / M α)) := by
  rw [fluxBoundaryLim_apply]; congr 1; refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [hlam β α]; ring

/-- **Low-temperature limit of `-⟨Ω; F_t⟩₀` (Eq. (30) corrected)**: as `τ → 0⁺`,
`τ⁻¹ * bdryFluxStationary m M ζ (τ • T) lam κ α → fluxBoundaryLim m M ζ T lam κ α`. -/
theorem tendsto_inv_mul_bdryFluxStationary_smul {N : ℕ} {m M ζ : Fin N → ℝ} (T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (α : Fin N) :
    Tendsto (fun τ : ℝ ↦ τ⁻¹ * bdryFluxStationary m M ζ (τ • T) lam κ α)
      (𝓝[>] 0) (𝓝 (fluxBoundaryLim m M ζ T lam κ α)) := by
  let a₁ (β l : Fin N) := κ ^ 2 * (4 * (T α / M α) + T β / M β + T l / M l +
    (if l = β then 2 * (T β / M β) else 0)) / 2
  let a₂ (β l : Fin N) := κ ^ 2 * (T β / M β + T l / M l -
    (if l = β then 2 * (T β / M β) else 0)) / 2
  let b₁ (β l : Fin N) := κ ^ 2 * (T α / M α + T l / M l -
    (if l = α then 2 * (T α / M α) else 0)) / 2
  let b₂ (β l : Fin N) := κ ^ 2 * (4 * (T β / M β) + T α / M α + T l / M l +
    (if l = α then 2 * (T α / M α) else 0)) / 2
  have heq (τ : ℝ) : τ⁻¹ * bdryFluxStationary m M ζ (τ • T) lam κ α =
      (∑ β ∈ Finset.univ.filter (α < ·), ∑ l ∈ Finset.univ.erase α,
        (lam α β * lam α l * κ ^ 2 / (8 * ζ α * m α)) *
          (τ⁻¹ * (Real.exp (-τ * a₁ β l) - Real.exp (-τ * a₂ β l)))) +
      (∑ β ∈ Finset.univ.filter (α < ·), ∑ l ∈ Finset.univ.erase β,
        (lam α β * lam β l * κ ^ 2 / (8 * ζ β * m β)) *
          (τ⁻¹ * (Real.exp (-τ * b₁ β l) - Real.exp (-τ * b₂ β l)))) := by
    simp only [bdryFluxStationary_apply, mul_add, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    congr 1 <;> refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_ <;>
      (rw [← mul_assoc, mul_comm τ⁻¹ _, mul_assoc]; dsimp only [a₁, a₂, b₁, b₂]
       congr 1; congr 1; congr 1 <;> (congr 1; split_ifs <;> ring))
  simp_rw [heq]
  let limA := ∑ β ∈ Finset.univ.filter (α < ·), ∑ l ∈ Finset.univ.erase α,
    (lam α β * lam α l * κ ^ 2 / (8 * ζ α * m α)) * (a₂ β l - a₁ β l)
  let limB := ∑ β ∈ Finset.univ.filter (α < ·), ∑ l ∈ Finset.univ.erase β,
    (lam α β * lam β l * κ ^ 2 / (8 * ζ β * m β)) * (b₂ β l - b₁ β l)
  have htA : Tendsto (fun τ : ℝ ↦ ∑ β ∈ Finset.univ.filter (α < ·), ∑ l ∈ Finset.univ.erase α,
      (lam α β * lam α l * κ ^ 2 / (8 * ζ α * m α)) *
        (τ⁻¹ * (Real.exp (-τ * a₁ β l) - Real.exp (-τ * a₂ β l)))) (𝓝[>] 0) (𝓝 limA) :=
    tendsto_finsetSum _ fun β _ ↦ tendsto_finsetSum _ fun l _ ↦
      (tendsto_inv_mul_exp_neg_sub_exp_neg _ _).const_mul _
  have htB : Tendsto (fun τ : ℝ ↦ ∑ β ∈ Finset.univ.filter (α < ·), ∑ l ∈ Finset.univ.erase β,
      (lam α β * lam β l * κ ^ 2 / (8 * ζ β * m β)) *
        (τ⁻¹ * (Real.exp (-τ * b₁ β l) - Real.exp (-τ * b₂ β l)))) (𝓝[>] 0) (𝓝 limB) :=
    tendsto_finsetSum _ fun β _ ↦ tendsto_finsetSum _ fun l _ ↦
      (tendsto_inv_mul_exp_neg_sub_exp_neg _ _).const_mul _
  have hlim_eq : limA + limB = fluxBoundaryLim m M ζ T lam κ α := by
    have her (β : Fin N) : (Finset.univ.erase β).erase α = (Finset.univ.erase α).erase β := by
      ext l; simp only [Finset.mem_erase]; tauto
    have hsplitA : limA =
        (∑ β ∈ Finset.univ.filter (α < ·), -(lam α β ^ 2 * κ ^ 4 / 4) *
          (T α / M α + T β / M β) / (ζ α * m α)) +
        (∑ β ∈ Finset.univ.filter (α < ·), ∑ l ∈ (Finset.univ.erase α).erase β,
          -(lam α β * lam α l * κ ^ 4 / 4) * (T α / M α) / (ζ α * m α)) := by
      dsimp only [limA, a₁, a₂]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      rw [← Finset.add_sum_erase (Finset.univ.erase α) _
        (Finset.mem_erase.mpr ⟨ne_of_gt (Finset.mem_filter.mp hβ).2, Finset.mem_univ β⟩)]
      exact congrArg₂ (· + ·) (by simp only [↓reduceIte]; ring)
        (Finset.sum_congr rfl fun l hl ↦ by
          simp only [(Finset.mem_erase.mp hl).1, ↓reduceIte]; ring)
    have hsplitB : limB =
        (∑ β ∈ Finset.univ.filter (α < ·), (lam α β * lam β α * κ ^ 4 / 4) *
          (T α / M α + T β / M β) / (ζ β * m β)) +
        (∑ β ∈ Finset.univ.filter (α < ·), ∑ l ∈ (Finset.univ.erase α).erase β,
          (lam α β * lam β l * κ ^ 4 / 4) * (T β / M β) / (ζ β * m β)) := by
      dsimp only [limB, b₁, b₂]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      rw [← Finset.add_sum_erase (Finset.univ.erase β) _
        (Finset.mem_erase.mpr ⟨ne_of_lt (Finset.mem_filter.mp hβ).2, Finset.mem_univ α⟩), her β]
      exact congrArg₂ (· + ·) (by simp only [↓reduceIte]; ring) (Finset.sum_congr rfl fun l hl ↦ by
        simp only [(Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1, ↓reduceIte]; ring)
    rw [hsplitA, hsplitB, fluxBoundaryLim_apply, add_add_add_comm, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun β _ ↦ by ring)
      (Finset.sum_congr rfl fun β _ ↦ ?_)
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  simpa only [hlim_eq] using htA.add htB

end BoundaryContribution

/-! ### 2. Girsanov Time-Integral Contributions `W₁`, `W₂`, and `W₃` (Eqs. (30)–(33)) -/

section TimeIntegralBounds

/-- Positivity of two-time position-difference variances `vX`, `vY`, and `vX ± 2 cXY + vY` for the
uncoupled Ornstein–Uhlenbeck process. -/
theorem ou_pair_sin_cov_nonneg {N : ℕ} (m M ζ T : Fin N → ℝ) (t s : ℝ≥0)
    (α β j l : Fin N) :
    let Ctt := ouSameTimeCov m M ζ T t
    let Css := ouSameTimeCov m M ζ T s
    let Cts := ouTwoTimeCov m M ζ T t s
    let vX := Ctt (Sum.inl α) (Sum.inl α) - 2 * Ctt (Sum.inl α) (Sum.inl β) +
      Ctt (Sum.inl β) (Sum.inl β)
    let vY := Css (Sum.inl j) (Sum.inl j) - 2 * Css (Sum.inl j) (Sum.inl l) +
      Css (Sum.inl l) (Sum.inl l)
    let cXY := Cts (Sum.inl α) (Sum.inl j) - Cts (Sum.inl α) (Sum.inl l) -
      Cts (Sum.inl β) (Sum.inl j) + Cts (Sum.inl β) (Sum.inl l)
    0 ≤ vX ∧ 0 ≤ vY ∧ 0 ≤ vX - 2 * cXY + vY ∧ 0 ≤ vX + 2 * cXY + vY := by
  let P := multiWienerMeasure (Fin N)
  let W := fun k : Fin N ↦ multiWienerCoord k
  have hB : ∀ k, IsBrownianReal (W k) P := fun k ↦
    ⟨(isFilteredPreBrownianReal_multiWienerCoord k).toIsPreBrownianReal,
      .of_forall (continuous_multiWienerCoord k)⟩
  have hind : iIndepFun (fun (k : Fin N) (ω : MultiWienerSpace (Fin N)) r ↦ W k r ω) P := by
    dsimp only [P, W]
    rw [multiWienerMeasure_def]
    exact iIndepFun_pi fun k ↦ (measurable_pi_iff.mpr fun r ↦
      measurable_gluedWienerProcess r).aemeasurable
  let φ := ouDuhamelProcess m M ζ T W 0
  let X : MultiWienerSpace (Fin N) → ℝ := fun ω ↦
    1 * (φ t ω).ofLp (Sum.inl α) + (-1) * (φ t ω).ofLp (Sum.inl β)
  let Y : MultiWienerSpace (Fin N) → ℝ := fun ω ↦
    1 * (φ s ω).ofLp (Sum.inl j) + (-1) * (φ s ω).ofLp (Sum.inl l)
  have hX_lp : MemLp X 2 P :=
    ((memLp_ou_coord m M ζ T hB t (Sum.inl α)).const_mul 1).add
      ((memLp_ou_coord m M ζ T hB t (Sum.inl β)).const_mul (-1))
  have hY_lp : MemLp Y 2 P :=
    ((memLp_ou_coord m M ζ T hB s (Sum.inl j)).const_mul 1).add
      ((memLp_ou_coord m M ζ T hB s (Sum.inl l)).const_mul (-1))
  have hvX : Var[X; P] = ouSameTimeCov m M ζ T t (Sum.inl α) (Sum.inl α) -
      2 * ouSameTimeCov m M ζ T t (Sum.inl α) (Sum.inl β) +
      ouSameTimeCov m M ζ T t (Sum.inl β) (Sum.inl β) := by
    rw [var_ou_lin2 m M ζ T hB hind, ouTwoTimeCov_self,
      ← (isSymm_ouSameTimeCov m M ζ T t).apply (Sum.inl β) (Sum.inl α)]; ring
  have hvY : Var[Y; P] = ouSameTimeCov m M ζ T s (Sum.inl j) (Sum.inl j) -
      2 * ouSameTimeCov m M ζ T s (Sum.inl j) (Sum.inl l) +
      ouSameTimeCov m M ζ T s (Sum.inl l) (Sum.inl l) := by
    rw [var_ou_lin2 m M ζ T hB hind, ouTwoTimeCov_self,
      ← (isSymm_ouSameTimeCov m M ζ T s).apply (Sum.inl l) (Sum.inl j)]; ring
  have hcXY : cov[X, Y; P] = ouTwoTimeCov m M ζ T t s (Sum.inl α) (Sum.inl j) -
      ouTwoTimeCov m M ζ T t s (Sum.inl α) (Sum.inl l) -
      ouTwoTimeCov m M ζ T t s (Sum.inl β) (Sum.inl j) +
      ouTwoTimeCov m M ζ T t s (Sum.inl β) (Sum.inl l) := by
    rw [cov_ou_lin2_lin2 m M ζ T hB hind]; ring
  have hv_sub : Var[X - Y; P] = Var[X; P] - 2 * cov[X, Y; P] + Var[Y; P] :=
    variance_sub hX_lp hY_lp
  have hv_add : Var[X + Y; P] = Var[X; P] + 2 * cov[X, Y; P] + Var[Y; P] :=
    variance_add hX_lp hY_lp
  exact ⟨hvX ▸ variance_nonneg X P, hvY ▸ variance_nonneg Y P,
    hvX ▸ hvY ▸ hcXY ▸ hv_sub ▸ variance_nonneg (X - Y) P,
    hvX ▸ hvY ▸ hcXY ▸ hv_add ▸ variance_nonneg (X + Y) P⟩

/-- Nonnegativity of stationary two-time position-difference variances `vX`, `vY`, and
`vX ± 2 cXY + vY` for positive parameters and nonnegative temperatures. -/
theorem stationary_pair_sin_cov_nonneg {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j) (hT : ∀ j, 0 ≤ T j)
    {u : ℝ} (hu : 0 ≤ u) (α β j l : Fin N) :
    let C := stationaryCov m M T
    let L := stationaryLagCov m M ζ T u
    let vX := C (Sum.inl α) (Sum.inl α) - 2 * C (Sum.inl α) (Sum.inl β) +
      C (Sum.inl β) (Sum.inl β)
    let vY := C (Sum.inl j) (Sum.inl j) - 2 * C (Sum.inl j) (Sum.inl l) +
      C (Sum.inl l) (Sum.inl l)
    let cXY := L (Sum.inl α) (Sum.inl j) - L (Sum.inl α) (Sum.inl l) -
      L (Sum.inl β) (Sum.inl j) + L (Sum.inl β) (Sum.inl l)
    0 ≤ vX ∧ 0 ≤ vY ∧ 0 ≤ vX - 2 * cXY + vY ∧ 0 ≤ vX + 2 * cXY + vY := by
  have hc (x y : Fin N ⊕ Fin N) : Tendsto (fun n : ℕ ↦ ouSameTimeCov m M ζ T (n : ℝ≥0) x y)
      atTop (𝓝 (stationaryCov m M T x y)) :=
    ((continuous_apply_apply x y).continuousAt.tendsto.comp
      (tendsto_ouSameTimeCov_atTop hm hM hζ hT)).comp
      (NNReal.tendsto_coe_atTop.mp (tendsto_natCast_atTop_atTop.congr fun n ↦ by simp))
  have hc_u (x y : Fin N ⊕ Fin N) : Tendsto (fun n : ℕ ↦
      ouSameTimeCov m M ζ T ((n : ℝ≥0) + u.toNNReal) x y) atTop (𝓝 (stationaryCov m M T x y)) :=
    ((continuous_apply_apply x y).continuousAt.tendsto.comp
      (tendsto_ouSameTimeCov_atTop hm hM hζ hT)).comp
      (NNReal.tendsto_coe_atTop.mp (by simpa using
        (tendsto_atTop_add_const_right (f := (Nat.cast : ℕ → ℝ)) atTop (u.toNNReal : ℝ)
          tendsto_natCast_atTop_atTop)))
  have hlag (x y : Fin N ⊕ Fin N) : Tendsto (fun n : ℕ ↦
      ouTwoTimeCov m M ζ T ((n : ℝ≥0) + u.toNNReal) (n : ℝ≥0) x y) atTop
      (𝓝 (stationaryLagCov m M ζ T u x y)) := by
    have heq (n : ℕ) : ouTwoTimeCov m M ζ T ((n : ℝ≥0) + u.toNNReal) (n : ℝ≥0) x y =
        (NormedSpace.exp (-u • driftMatrix m M ζ) * ouSameTimeCov m M ζ T (n : ℝ≥0)) x y := by
      rw [ouTwoTimeCov_apply, ite_eq_left (le_add_of_nonneg_right zero_le)]
      simp [Real.coe_toNNReal u hu]
    simp_rw [heq, stationaryLagCov_apply]
    exact (continuous_apply y).continuousAt.tendsto.comp
      ((continuous_apply x).continuousAt.tendsto.comp
        ((continuous_const.matrix_mul continuous_id).continuousAt.tendsto.comp
          ((tendsto_ouSameTimeCov_atTop hm hM hζ hT).comp
            (NNReal.tendsto_coe_atTop.mp (tendsto_natCast_atTop_atTop.congr fun n ↦ by simp)))))
  have h_pt (n : ℕ) := ou_pair_sin_cov_nonneg m M ζ T ((n : ℝ≥0) + u.toNNReal) (n : ℝ≥0) α β j l
  refine ⟨ge_of_tendsto (((hc_u _ _).sub ((hc_u _ _).const_mul 2)).add (hc_u _ _))
      (.of_forall fun n ↦ (h_pt n).1),
    ge_of_tendsto (((hc _ _).sub ((hc _ _).const_mul 2)).add (hc _ _))
      (.of_forall fun n ↦ (h_pt n).2.1), ?_, ?_⟩
  · refine ge_of_tendsto (((((hc_u _ _).sub ((hc_u _ _).const_mul 2)).add (hc_u _ _)).sub
      (((((hlag _ _).sub (hlag _ _)).sub (hlag _ _)).add (hlag _ _)).const_mul 2)).add
      (((hc _ _).sub ((hc _ _).const_mul 2)).add (hc _ _))) (.of_forall fun n ↦ (h_pt n).2.2.1)
  · refine ge_of_tendsto (((((hc_u _ _).sub ((hc_u _ _).const_mul 2)).add (hc_u _ _)).add
      (((((hlag _ _).sub (hlag _ _)).sub (hlag _ _)).add (hlag _ _)).const_mul 2)).add
      (((hc _ _).sub ((hc _ _).const_mul 2)).add (hc _ _))) (.of_forall fun n ↦ (h_pt n).2.2.2)

/-- Uniform exponential decay bounds for two-time OU covariances, same-time OU covariances,
stationary lag covariances, and off-diagonal same-time momentum-position covariances. -/
theorem exists_ou_decay_bounds {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j) (hT : ∀ j, 0 ≤ T j) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      (∀ t s : ℝ≥0, s ≤ t → ∀ x y : Fin N ⊕ Fin N,
        |ouTwoTimeCov m M ζ T t s x y| ≤ K * Real.exp (-δ * ((t : ℝ) - (s : ℝ)))) ∧
      (∀ s : ℝ≥0, ∀ x y : Fin N ⊕ Fin N, |ouSameTimeCov m M ζ T s x y| ≤ K) ∧
      (∀ u : ℝ, 0 ≤ u → ∀ x y : Fin N ⊕ Fin N,
        |stationaryLagCov m M ζ T u x y| ≤ K * Real.exp (-δ * u)) ∧
      (∀ t : ℝ≥0, ∀ a b : Fin N,
        |ouSameTimeCov m M ζ T t (Sum.inr a) (Sum.inl b)| ≤ K * Real.exp (-δ * (2 * (t : ℝ)))) := by
  obtain ⟨K₁, δ₁, hK1, hδ1, hbd_two, hbd_same, hbd_lag⟩ :=
    exists_ouTwoTimeCov_uniform_bound hm hM hζ hT
  obtain ⟨K₂, δ₂, hK2, hδ2, hbd_asym⟩ := exists_ouTwoTimeCov_asymptotic_bound hm hM hζ hT
  let K := max K₁ K₂; let δ := min δ₁ δ₂
  refine ⟨K, δ, lt_of_lt_of_le hK1 (le_max_left _ _), lt_min hδ1 hδ2, ?_,
    fun s x y ↦ (hbd_same s x y).trans (le_max_left _ _),
    fun u hu x y ↦ (hbd_lag u hu x y).trans (mul_le_mul (le_max_left _ _)
      (Real.exp_le_exp.mpr (by nlinarith [min_le_left δ₁ δ₂]))
      (Real.exp_pos _).le (lt_of_lt_of_le hK1 (le_max_left _ _)).le),
    fun t a b ↦ ?_⟩
  · intro t s hst x y
    have h_sub : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
    exact (hbd_two t s hst x y).trans (mul_le_mul (le_max_left _ _)
      (Real.exp_le_exp.mpr (by nlinarith [min_le_left δ₁ δ₂, h_sub]))
      (Real.exp_pos _).le (lt_of_lt_of_le hK1 (le_max_left _ _)).le)
  have h0 := (hbd_asym t t (Sum.inr a) (Sum.inl b)).1 le_rfl
  rw [ouTwoTimeCov_self, sub_self, neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul,
    show stationaryCov m M T (Sum.inr a) (Sum.inl b) = 0 by simp [stationaryCov_apply], sub_zero]
    at h0
  exact h0.trans (mul_le_mul (le_max_right _ _)
    (Real.exp_le_exp.mpr (by nlinarith [min_le_right δ₁ δ₂, t.coe_nonneg]))
    (Real.exp_pos _).le (lt_of_lt_of_le hK1 (le_max_left _ _)).le)

/-- Exact rescaled form of `τ⁻¹ ^ 2 * sinProdCovBracket` when `cUX = 0` and all covariance inputs
scale linearly by `τ ≠ 0`. -/
theorem inv_sq_mul_sinProdCovBracket_zero_cUX_eq {τ : ℝ} (hτ : τ ≠ 0)
    (cUV cUY cVX cVY vX vY cXY : ℝ) :
    τ⁻¹ ^ 2 * sinProdCovBracket (τ * cUV) 0 (τ * cUY) (τ * cVX) (τ * cVY)
        (τ * vX) (τ * vY) (τ * cXY) =
      (1 / 2 : ℝ) * cUV * (τ⁻¹ * (Real.exp (-τ * ((vX - 2 * cXY + vY) / 2)) -
          Real.exp (-τ * ((vX + 2 * cXY + vY) / 2)))) +
        (1 / 2 : ℝ) * cUY * cVX * (Real.exp (-τ * ((vX - 2 * cXY + vY) / 2)) +
          Real.exp (-τ * ((vX + 2 * cXY + vY) / 2))) +
        (1 / 2 : ℝ) * cUY * cVY * (Real.exp (-τ * ((vX + 2 * cXY + vY) / 2)) -
          Real.exp (-τ * ((vX - 2 * cXY + vY) / 2))) := by
  simp only [sinProdCovBracket_apply, zero_mul, zero_sub, zero_add]
  have h1 : -(τ * vX - 2 * (τ * cXY) + τ * vY) / 2 = -τ * ((vX - 2 * cXY + vY) / 2) := by ring
  have h2 : -(τ * vX + 2 * (τ * cXY) + τ * vY) / 2 = -τ * ((vX + 2 * cXY + vY) / 2) := by ring
  rw [h1, h2]
  field_simp [hτ]; ring

/-- Uniform `τ`-independent bound on `τ⁻¹ ^ 2 * sinProdCovBracket` when `cUX = 0` and `τ > 0`. -/
theorem abs_inv_sq_mul_sinProdCovBracket_zero_cUX_le {τ : ℝ} (hτ : 0 < τ)
    {cUV cUY cVX cVY vX vY cXY : ℝ}
    (hm : 0 ≤ vX - 2 * cXY + vY) (hp : 0 ≤ vX + 2 * cXY + vY) :
    |τ⁻¹ ^ 2 * sinProdCovBracket (τ * cUV) 0 (τ * cUY) (τ * cVX) (τ * cVY)
        (τ * vX) (τ * vY) (τ * cXY)| ≤
      |cUV| * |cXY| + |cUY| * |cVX| + |cUY| * |cVY| := by
  rw [inv_sq_mul_sinProdCovBracket_zero_cUX_eq hτ.ne']
  let aMin := (vX - 2 * cXY + vY) / 2; let aPlus := (vX + 2 * cXY + vY) / 2
  have haMin : 0 ≤ aMin := by dsimp [aMin]; linarith
  have haPlus : 0 ≤ aPlus := by dsimp [aPlus]; linarith
  have heMin : Real.exp (-τ * aMin) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hePlus : Real.exp (-τ * aPlus) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hdiff : |τ⁻¹ * (Real.exp (-τ * aMin) - Real.exp (-τ * aPlus))| ≤ 2 * |cXY| := by
    have hd := abs_exp_neg_sub_exp_neg_le (mul_nonneg hτ.le haMin) (mul_nonneg hτ.le haPlus)
    rw [show -τ * aMin = -(τ * aMin) by ring, show -τ * aPlus = -(τ * aPlus) by ring,
      abs_mul, abs_of_pos (inv_pos.mpr hτ)]
    calc τ⁻¹ * |Real.exp (-(τ * aMin)) - Real.exp (-(τ * aPlus))|
        ≤ τ⁻¹ * |τ * aMin - τ * aPlus| := mul_le_mul_of_nonneg_left hd (inv_pos.mpr hτ).le
      _ = τ⁻¹ * (τ * (2 * |cXY|)) := by
          rw [show τ * aMin - τ * aPlus = τ * -(2 * cXY) by dsimp [aMin, aPlus]; ring,
            abs_mul, abs_of_pos hτ, abs_neg, abs_mul, abs_of_pos (by norm_num)]
      _ = 2 * |cXY| := by field_simp [hτ.ne']
  have ht1 : |(1 / 2 : ℝ) * cUV * (τ⁻¹ * (Real.exp (-τ * aMin) - Real.exp (-τ * aPlus)))| ≤
      |cUV| * |cXY| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_eq (by ring)
  have ht2 : |(1 / 2 : ℝ) * cUY * cVX * (Real.exp (-τ * aMin) + Real.exp (-τ * aPlus))| ≤
      |cUY| * |cVX| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hsum : |Real.exp (-τ * aMin) + Real.exp (-τ * aPlus)| ≤ 2 :=
      (abs_add_le _ _).trans (by
        rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]; linarith)
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
  have ht3 : |(1 / 2 : ℝ) * cUY * cVY * (Real.exp (-τ * aPlus) - Real.exp (-τ * aMin))| ≤
      |cUY| * |cVY| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hsub : |Real.exp (-τ * aPlus) - Real.exp (-τ * aMin)| ≤ 2 := by
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans (by
        rw [abs_neg, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]; linarith)
    exact (mul_le_mul_of_nonneg_left hsub (by positivity)).trans_eq (by ring)
  linarith [abs_add_le ((1 / 2 : ℝ) * cUV * (τ⁻¹ * (Real.exp (-τ * aMin) - Real.exp (-τ * aPlus))) +
      (1 / 2 : ℝ) * cUY * cVX * (Real.exp (-τ * aMin) + Real.exp (-τ * aPlus)))
      ((1 / 2 : ℝ) * cUY * cVY * (Real.exp (-τ * aPlus) - Real.exp (-τ * aMin))),
    abs_add_le ((1 / 2 : ℝ) * cUV * (τ⁻¹ * (Real.exp (-τ * aMin) - Real.exp (-τ * aPlus))))
      ((1 / 2 : ℝ) * cUY * cVX * (Real.exp (-τ * aMin) + Real.exp (-τ * aPlus)))]

end TimeIntegralBounds

end

end

end Papers.arxiv_2309_03328

