module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Burroni, Justin Domke, Daniel
   Sheldon, "Sample Average Approximation for Black-Box VI", arXiv:2304.06803 (v2),
   https://arxiv.org/abs/2304.06803v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.ControlVariate
public import PaperLib.Probability.StochasticApproximation.RobbinsMonro
public import PaperLib.Probability.StochasticApproximation.StepSize
public import Papers.arxiv_2304_06803.Defs
public import Papers.arxiv_2304_06803.ELBOAndSAA

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Moments.Variance

/-!
# Stochastic Gradient Estimators, Robbins–Monro Schedules, and Variance Reduction

Formalizes stochastic gradient ascent updates, minibatch unbiasedness and variance reduction,
Robbins–Monro step-size schedules, pathwise (reparameterization) gradient theorem, score-function
estimator, Sticking-the-Landing (STL) estimator, and control-variate variance reduction from
`background.tex` (and secant curvature positivity from
`methods.tex`) for *Sample Average Approximation for Black-Box VI*
(`arXiv:2304.06803v2`), under standard Lean axioms.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_06803

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace Topology

private def dualSymmCLM (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : StrongDual ℝ H →L[ℝ] H where
  toFun := (InnerProductSpace.toDual ℝ H).symm
  map_add' := map_add _
  map_smul' r x := map_smul _ r x
  cont := (InnerProductSpace.toDual ℝ H).symm.continuous

private lemma integrable_ball_fderiv {α H E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup H] [NormedAddCommGroup E] {F' : H → α → E} {bound : α → ℝ}
    {θ₀ : H} {r : ℝ} (hr : 0 < r) (hm : AEStronglyMeasurable (F' θ₀) μ)
    (hb : ∀ᵐ a ∂μ, ∀ θ ∈ Metric.ball θ₀ r, ‖F' θ a‖ ≤ bound a) (hbi : Integrable bound μ) :
    Integrable (F' θ₀) μ :=
  hbi.mono' hm (by filter_upwards [hb] with a ha; exact ha θ₀ (Metric.mem_ball_self hr))

section SGDAscentAndMinibatch

variable {Θ Z E Ω H ι : Type*}

/-- Empirical minibatch gradient estimate $|\iota|^{-1} \sum_{i \in \iota} g_\theta(z_i)$. -/
def batchGradientEstimate [Fintype ι] [AddCommMonoid H] [Module ℝ H] (g : Θ → Z → H) (θ : Θ)
    (z : ι → Z) : H := (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, g θ (z i)
theorem batchGradientEstimate_def [Fintype ι] [AddCommMonoid H] [Module ℝ H] (g : Θ → Z → H)
    (θ : Θ) (z : ι → Z) : batchGradientEstimate g θ z =
      (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, g θ (z i) := by unfold batchGradientEstimate; rfl
@[simp, grind =] theorem batchGradientEstimate_apply [Fintype ι] [AddCommMonoid H] [Module ℝ H]
    (g : Θ → Z → H) (θ : Θ) (z : ι → Z) : batchGradientEstimate g θ z =
      (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, g θ (z i) := by unfold batchGradientEstimate; rfl

/-- One stochastic gradient ascent step $\theta + \gamma \bar{g}_\theta(z)$ (`eq:sgd-step`). -/
def sgdAscentStep [Fintype ι] [AddCommGroup H] [Module ℝ H] (g : H → Z → H) (γ : ℝ) (θ : H)
    (z : ι → Z) : H := θ + γ • batchGradientEstimate g θ z
theorem sgdAscentStep_def [Fintype ι] [AddCommGroup H] [Module ℝ H] (g : H → Z → H) (γ : ℝ)
    (θ : H) (z : ι → Z) : sgdAscentStep g γ θ z = θ + γ • batchGradientEstimate g θ z := by
  unfold sgdAscentStep; rfl
@[simp, grind =] theorem sgdAscentStep_apply [Fintype ι] [AddCommGroup H] [Module ℝ H]
    (g : H → Z → H) (γ : ℝ) (θ : H) (z : ι → Z) :
    sgdAscentStep g γ θ z = θ + γ • batchGradientEstimate g θ z := by unfold sgdAscentStep; rfl

/-- Recursive stochastic gradient ascent trajectory starting from `θ₀`. -/
def sgdAscentIter [Fintype ι] [AddCommGroup H] [Module ℝ H] (g : H → Z → H) (γ : ℕ → ℝ)
    (z : ℕ → ι → Z) (θ₀ : H) : ℕ → H
  | 0 => θ₀
  | t + 1 => sgdAscentStep g (γ t) (sgdAscentIter g γ z θ₀ t) (z t)
@[simp, grind =] theorem sgdAscentIter_zero [Fintype ι] [AddCommGroup H] [Module ℝ H]
    (g : H → Z → H) (γ : ℕ → ℝ) (z : ℕ → ι → Z) (θ₀ : H) :
    sgdAscentIter g γ z θ₀ 0 = θ₀ := by unfold sgdAscentIter; rfl
@[simp, grind =] theorem sgdAscentIter_succ [Fintype ι] [AddCommGroup H] [Module ℝ H]
    (g : H → Z → H) (γ : ℕ → ℝ) (z : ℕ → ι → Z) (θ₀ : H) (t : ℕ) : sgdAscentIter g γ z θ₀ (t + 1) =
      sgdAscentStep g (γ t) (sgdAscentIter g γ z θ₀ t) (z t) := by rw [sgdAscentIter]

/-- Telescoping representation of the stochastic gradient ascent trajectory. -/
theorem sgdAscentIter_eq_add_sum [Fintype ι] [AddCommGroup H] [Module ℝ H] (g : H → Z → H)
    (γ : ℕ → ℝ) (z : ℕ → ι → Z) (θ₀ : H) (T : ℕ) : sgdAscentIter g γ z θ₀ T = θ₀ +
      ∑ t ∈ Finset.range T, γ t • batchGradientEstimate g (sgdAscentIter g γ z θ₀ t) (z t) := by
  induction T with | zero => simp | succ t ih =>
    rw [sgdAscentIter_succ, sgdAscentStep_apply, Finset.sum_range_succ, ← add_assoc, ← ih]

/-- One reparameterized stochastic gradient ascent step using noise samples `ε`. -/
def reparamSgdAscentStep [Fintype ι] [AddCommGroup H] [Module ℝ H] (g : H → Z → H)
    (reparam : H → E → Z) (γ : ℝ) (θ : H) (ε : ι → E) : H :=
  sgdAscentStep g γ θ (fun i ↦ reparam θ (ε i))
theorem reparamSgdAscentStep_def [Fintype ι] [AddCommGroup H] [Module ℝ H] (g : H → Z → H)
    (reparam : H → E → Z) (γ : ℝ) (θ : H) (ε : ι → E) : reparamSgdAscentStep g reparam γ θ ε =
      sgdAscentStep g γ θ (fun i ↦ reparam θ (ε i)) := by unfold reparamSgdAscentStep; rfl
@[simp, grind =] theorem reparamSgdAscentStep_apply [Fintype ι] [AddCommGroup H] [Module ℝ H]
    (g : H → Z → H) (reparam : H → E → Z) (γ : ℝ) (θ : H) (ε : ι → E) :
    reparamSgdAscentStep g reparam γ θ ε =
      θ + γ • batchGradientEstimate g θ (fun i ↦ reparam θ (ε i)) := by
  simp only [reparamSgdAscentStep_def, sgdAscentStep_apply]

/-- Recursive reparameterized stochastic gradient ascent trajectory (`background.tex:33`). -/
def reparamSgdAscentIter [Fintype ι] [AddCommGroup H] [Module ℝ H] (g : H → Z → H)
    (reparam : H → E → Z) (γ : ℕ → ℝ) (ε : ℕ → ι → E) (θ₀ : H) : ℕ → H
  | 0 => θ₀
  | t + 1 => reparamSgdAscentStep g reparam (γ t) (reparamSgdAscentIter g reparam γ ε θ₀ t) (ε t)
@[simp, grind =] theorem reparamSgdAscentIter_zero [Fintype ι] [AddCommGroup H] [Module ℝ H]
    (g : H → Z → H) (reparam : H → E → Z) (γ : ℕ → ℝ) (ε : ℕ → ι → E) (θ₀ : H) :
    reparamSgdAscentIter g reparam γ ε θ₀ 0 = θ₀ := by unfold reparamSgdAscentIter; rfl
@[simp, grind =] theorem reparamSgdAscentIter_succ [Fintype ι] [AddCommGroup H] [Module ℝ H]
    (g : H → Z → H) (reparam : H → E → Z) (γ : ℕ → ℝ) (ε : ℕ → ι → E) (θ₀ : H) (t : ℕ) :
    reparamSgdAscentIter g reparam γ ε θ₀ (t + 1) =
      reparamSgdAscentStep g reparam (γ t) (reparamSgdAscentIter g reparam γ ε θ₀ t) (ε t) := by
  rw [reparamSgdAscentIter]

/-- **Secant curvature positivity for L-BFGS on strong Wolfe ascent** (`methods.tex:24-31`). -/
theorem secant_curvature_pos_of_satisfiesStrongWolfeAscent [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {θ r : H} {c₁ c₂ γ : ℝ}
    (hsw : SatisfiesStrongWolfeAscent f θ r c₁ c₂ γ) (hc₂ : c₂ < 1) (hasc : 0 < ⟪∇ f θ, r⟫_ℝ) :
    (1 - c₂) * γ * ⟪∇ f θ, r⟫_ℝ ≤ ⟪(-∇ f (θ + γ • r)) - (-∇ f θ), γ • r⟫_ℝ ∧
      0 < ⟪(-∇ f (θ + γ • r)) - (-∇ f θ), γ • r⟫_ℝ := by
  rcases (satisfiesStrongWolfeAscent_iff f θ r c₁ c₂ γ).mp hsw with ⟨hγ, _, hcurv⟩
  rw [abs_of_pos hasc] at hcurv
  have hle : ⟪∇ f (θ + γ • r), r⟫_ℝ ≤ c₂ * ⟪∇ f θ, r⟫_ℝ := le_trans (le_abs_self _) hcurv
  have hsec : ⟪(-∇ f (θ + γ • r)) - (-∇ f θ), γ • r⟫_ℝ =
      γ * (⟪∇ f θ, r⟫_ℝ - ⟪∇ f (θ + γ • r), r⟫_ℝ) := by
    rw [inner_smul_right, inner_sub_left, inner_neg_left, inner_neg_left]; ring
  have hbound : (1 - c₂) * γ * ⟪∇ f θ, r⟫_ℝ ≤ ⟪(-∇ f (θ + γ • r)) - (-∇ f θ), γ • r⟫_ℝ := by
    rw [hsec]; calc (1 - c₂) * γ * ⟪∇ f θ, r⟫_ℝ = γ * ((1 - c₂) * ⟪∇ f θ, r⟫_ℝ) := by ring
      _ ≤ γ * (⟪∇ f θ, r⟫_ℝ - ⟪∇ f (θ + γ • r), r⟫_ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith) hγ.le
  exact ⟨hbound, lt_of_lt_of_le (mul_pos (mul_pos (sub_pos.mpr hc₂) hγ) hasc) hbound⟩

/-- **Unbiasedness of the minibatch gradient estimate** in any real Banach space `H`. -/
theorem integral_batchGradientEstimate_eq [MeasurableSpace Z] [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] [NormedAddCommGroup H] [NormedSpace ℝ H] {P : Measure Ω}
    {q : Θ → Measure Z} {g : Θ → Z → H} {Z_rv : ι → Ω → Z} {θ : Θ}
    (hZ_meas : ∀ i : ι, AEMeasurable (Z_rv i) P) (hZ_law : ∀ i : ι, P.map (Z_rv i) = q θ)
    (hg_int : Integrable (g θ) (q θ)) :
    ∫ ω, batchGradientEstimate g θ (fun i ↦ Z_rv i ω) ∂P = ∫ z, g θ z ∂(q θ) := by
  have hint : ∀ i, Integrable (fun ω ↦ g θ (Z_rv i ω)) P := fun i ↦
    (by rwa [hZ_law i] : Integrable (g θ) (P.map (Z_rv i))).comp_aemeasurable (hZ_meas i)
  have hmean : ∀ i, ∫ ω, g θ (Z_rv i ω) ∂P = ∫ z, g θ z ∂(q θ) := fun i ↦ by
    rw [← integral_map (hZ_meas i) (by rw [hZ_law i]; exact hg_int.aestronglyMeasurable), hZ_law i]
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [batchGradientEstimate_apply]; rw [integral_smul,
    integral_finsetSum Finset.univ fun i _ ↦ hint i]
  simp_rw [hmean]; rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hcard, one_smul]

/-- **Unbiasedness of a single SGD ascent step**: `𝔼[θ + γ ḡ_θ(Z)] = θ + γ ∇ L(θ)`. -/
theorem integral_sgdAscentStep_eq [MeasurableSpace Z] [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {P : Measure Ω}
    [IsProbabilityMeasure P] {q : H → Measure Z} {p : Z → ℝ} {qDens : H → Z → ℝ} {g : H → Z → H}
    {Z_rv : ι → Ω → Z} {γ : ℝ} {θ : H} (hZ_meas : ∀ i : ι, AEMeasurable (Z_rv i) P)
    (hZ_law : ∀ i : ι, P.map (Z_rv i) = q θ) (hg_int : Integrable (g θ) (q θ))
    (hunbiased : ∫ z, g θ z ∂(q θ) = ∇ (elbo q p qDens) θ) :
    ∫ ω, sgdAscentStep g γ θ (fun i ↦ Z_rv i ω) ∂P = θ + γ • ∇ (elbo q p qDens) θ := by
  have hint : ∀ i, Integrable (fun ω ↦ g θ (Z_rv i ω)) P := fun i ↦
    (by rwa [hZ_law i] : Integrable (g θ) (P.map (Z_rv i))).comp_aemeasurable (hZ_meas i)
  have hbatch_int : Integrable (fun ω ↦ batchGradientEstimate g θ (fun i ↦ Z_rv i ω)) P := by
    simp only [batchGradientEstimate_apply]
    exact (integrable_finsetSum Finset.univ fun i _ ↦ hint i).smul _
  simpa only [sgdAscentStep_apply, Pi.add_apply, Pi.smul_apply, integral_const, probReal_univ,
    one_smul, integral_smul, integral_batchGradientEstimate_eq hZ_meas hZ_law hg_int, hunbiased]
    using integral_add (integrable_const θ) (hbatch_int.smul γ)

/-- **Directional $O(1/n)$ variance reduction for minibatch gradient estimates**. -/
theorem variance_batchGradientEstimate_directional_eq [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : Measure Ω} {g : Θ → Z → H}
    {Z_rv : ι → Ω → Z} {θ : Θ} {u : H} {σSq : ℝ}
    (hL2 : ∀ i : ι, MemLp (fun ω ↦ ⟪u, g θ (Z_rv i ω)⟫_ℝ) 2 P)
    (hindep : Pairwise fun i j ↦
      (fun ω ↦ ⟪u, g θ (Z_rv i ω)⟫_ℝ) ⟂ᵢ[P] (fun ω ↦ ⟪u, g θ (Z_rv j ω)⟫_ℝ))
    (hvar : ∀ i : ι, variance (fun ω ↦ ⟪u, g θ (Z_rv i ω)⟫_ℝ) P = σSq) :
    variance (fun ω ↦ ⟪u, batchGradientEstimate g θ (fun i ↦ Z_rv i ω)⟫_ℝ) P =
      σSq / Fintype.card ι := by
  rw [show (fun ω ↦ ⟪u, batchGradientEstimate g θ (fun i ↦ Z_rv i ω)⟫_ℝ) =
      fun ω ↦ saaIndexedObjective (fun (_ : Unit) z ↦ ⟪u, g θ z⟫_ℝ) (fun i ↦ Z_rv i ω) () by
    ext ω; simp only [batchGradientEstimate_apply, saaIndexedObjective_apply, inner_smul_right,
      inner_sum]]
  exact variance_saaIndexedObjective_eq hL2 hindep hvar

/-- **$O(1/n)$ total $L^2$ MSE reduction in `EuclideanSpace ℝ (Fin d)`**. -/
theorem integral_norm_sq_batchGradientEstimate_sub_eq [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {g : Θ → Z → EuclideanSpace ℝ (Fin d)}
    {Z_rv : ι → Ω → Z} {θ : Θ} {μ : EuclideanSpace ℝ (Fin d)} {σSq : ℝ}
    (hL2 : ∀ i : ι, MemLp (fun ω ↦ g θ (Z_rv i ω)) 2 P)
    (hindep : Pairwise fun i j ↦ (fun ω ↦ g θ (Z_rv i ω)) ⟂ᵢ[P] (fun ω ↦ g θ (Z_rv j ω)))
    (hmean : ∀ i : ι, ∫ ω, g θ (Z_rv i ω) ∂P = μ)
    (hvar : ∀ i : ι, ∫ ω, ‖g θ (Z_rv i ω) - μ‖ ^ 2 ∂P = σSq) :
    ∫ ω, ‖batchGradientEstimate g θ (fun i ↦ Z_rv i ω) - μ‖ ^ 2 ∂P = σSq / Fintype.card ι := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let c : ℝ := (Fintype.card ι : ℝ)⁻¹
  let proj : Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj
  let Y : ι → Fin d → Ω → ℝ := fun i k ω ↦ (g θ (Z_rv i ω) - μ) k
  have hY_memLp : ∀ i k, MemLp (Y i k) 2 P := fun i k ↦ by
    have hsub := (hL2 i).sub (memLp_const μ)
    have hmeas := (proj k).continuous.aestronglyMeasurable.comp_aemeasurable hsub.aemeasurable
    exact hsub.norm.mono' hmeas (ae_of_all P fun ω ↦ by
      simpa [Y, Real.norm_eq_abs] using PiLp.norm_apply_le (g θ (Z_rv i ω) - μ) k)
  have hY_indep : ∀ k : Fin d, Pairwise fun i j ↦ Y i k ⟂ᵢ[P] Y j k := fun k i j hij ↦
    (hindep hij).comp ((proj k).continuous.measurable.comp (measurable_id.sub measurable_const))
      ((proj k).continuous.measurable.comp (measurable_id.sub measurable_const))
  have hY_mean : ∀ i k, ∫ ω, Y i k ω ∂P = 0 := fun i k ↦ by
    have hc := (proj k).integral_comp_comm
      (((hL2 i).integrable one_le_two).sub (integrable_const μ))
    change ∫ ω, Y i k ω ∂P = (∫ ω, g θ (Z_rv i ω) - μ ∂P) k at hc
    rw [hc, integral_sub ((hL2 i).integrable one_le_two) (integrable_const μ),
      integral_const, probReal_univ, one_smul, hmean i, sub_self, PiLp.zero_apply]
  have hdiff : ∀ ω, batchGradientEstimate g θ (fun i ↦ Z_rv i ω) - μ =
      ∑ i : ι, c • (g θ (Z_rv i ω) - μ) := fun ω ↦ by
    simp only [batchGradientEstimate_apply, c, smul_sub, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, ← Finset.smul_sum]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hcard, one_smul]
  have hcoord : ∀ k ω, (batchGradientEstimate g θ (fun i ↦ Z_rv i ω) - μ) k =
    ∑ i : ι, c * Y i k ω :=
    fun k ω ↦ by simpa [Y, proj, map_sum, map_smul, smul_eq_mul] using congr_arg (proj k) (hdiff ω)
  have hc_memLp : ∀ k, MemLp (fun ω ↦ ∑ i : ι, c * Y i k ω) 2 P := fun k ↦ by
    have h := memLp_finsetSum' (Finset.univ : Finset ι) fun i _ ↦ (hY_memLp i k).const_mul c
    rwa [show (∑ i : ι, fun ω ↦ c * Y i k ω) = fun ω ↦ ∑ i : ι, c * Y i k ω by
      ext ω; simp only [Finset.sum_apply]] at h
  have hc_mean : ∀ k, ∫ ω, (∑ i : ι, c * Y i k ω) ∂P = 0 := fun k ↦ by
    rw [integral_finsetSum Finset.univ fun i _ ↦ ((hY_memLp i k).const_mul c).integrable one_le_two]
    simp only [integral_const_mul, hY_mean, mul_zero, Finset.sum_const_zero]
  have hcoord_sq : ∀ k, ∫ ω, ((batchGradientEstimate g θ (fun i ↦ Z_rv i ω) - μ) k) ^ 2 ∂P =
      ∑ i : ι, c ^ 2 * ∫ ω, (Y i k ω) ^ 2 ∂P := fun k ↦ by
    simp_rw [hcoord k]
    have hv := TauCeti.Probability.variance_weighted_coordinate_sum (fun _ : ι ↦ c)
      (fun i ↦ hY_memLp i k) (hY_indep k)
    rw [variance_eq_sub (hc_memLp k)] at hv
    simp_rw [Pi.pow_apply, hc_mean k, zero_pow two_ne_zero, sub_zero] at hv
    have hvi : ∀ i, variance (Y i k) P = ∫ ω, (Y i k ω) ^ 2 ∂P := fun i ↦ by
      rw [variance_eq_sub (hY_memLp i k)]; simp_rw [Pi.pow_apply, hY_mean i k, zero_pow two_ne_zero,
        sub_zero]
    simpa only [hvi] using hv
  have hLHS : ∫ ω, ‖batchGradientEstimate g θ (fun i ↦ Z_rv i ω) - μ‖ ^ 2 ∂P =
      ∑ k : Fin d, ∫ ω, ((batchGradientEstimate g θ (fun i ↦ Z_rv i ω) - μ) k) ^ 2 ∂P := by
    have hnorm : (fun ω ↦ ‖batchGradientEstimate g θ (fun i ↦ Z_rv i ω) - μ‖ ^ 2) =
        fun ω ↦ ∑ k : Fin d, ((batchGradientEstimate g θ (fun i ↦ Z_rv i ω) - μ) k) ^ 2 := by
      ext ω; rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
    rw [hnorm, integral_finsetSum Finset.univ fun k _ ↦ by
      simpa only [hcoord k] using (hc_memLp k).integrable_sq]
  have hRHS : ∑ k : Fin d, (∑ i : ι, c ^ 2 * ∫ ω, (Y i k ω) ^ 2 ∂P) = σSq / Fintype.card ι := by
    rw [Finset.sum_comm]
    have hin : ∀ i, ∑ k : Fin d, c ^ 2 * ∫ ω, (Y i k ω) ^ 2 ∂P = c ^ 2 * σSq := fun i ↦ by
      rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ fun k _ ↦ (hY_memLp i k).integrable_sq,
        show (fun ω ↦ ∑ k : Fin d, (Y i k ω) ^ 2) = fun ω ↦ ‖g θ (Z_rv i ω) - μ‖ ^ 2 by
          ext ω; rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]; rfl, hvar i]
    simp_rw [hin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c]; field_simp [hcard]
  rw [hLHS, Finset.sum_congr rfl fun k _ ↦ hcoord_sq k, hRHS]

end SGDAscentAndMinibatch

section RobbinsMonroSchedules

/-- **Robbins–Monro step-size characterization** (`background.tex:36`). -/
theorem robbinsMonro_iff_sum_diverge_and_sq_summable {γ : ℕ → ℝ} (hγ : ∀ t, 0 < γ t) :
    IsRobbinsMonroStepSize γ ↔ Tendsto (stepClock γ) atTop atTop ∧ Summable (fun t ↦ γ t ^ 2) := by
  rw [isRobbinsMonroStepSize_iff, tendsto_stepClock_atTop_iff_not_summable fun t ↦ (hγ t).le]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun t ↦ (hγ t).le, h⟩⟩

/-- **Polynomial Robbins–Monro schedule** `γ_t = c / (t + t₀) ^ p` for `p ∈ (1 / 2, 1]`. -/
theorem robbinsMonro_polySchedule {c t₀ p : ℝ} (hc : 0 < c) (ht₀ : 0 < t₀)
    (hp1 : 1 / 2 < p) (hp2 : p ≤ 1) :
    (∀ t, 0 < polyStepSize c t₀ p t) ∧ IsRobbinsMonroStepSize (polyStepSize c t₀ p) ∧
      Tendsto (stepClock (polyStepSize c t₀ p)) atTop atTop ∧
      Summable (fun t ↦ polyStepSize c t₀ p t ^ 2) ∧
      Tendsto (polyStepSize c t₀ p) atTop (𝓝 0) := by
  have hrm := (isRobbinsMonroStepSize_polyStepSize_iff hc ht₀).mpr ⟨hp1, hp2⟩
  exact ⟨polyStepSize_pos hc ht₀, hrm, hrm.tendsto_stepClock_atTop, hrm.summable_sq,
    hrm.tendsto_zero⟩

/-- **SGD ascent trajectory as a Robbins–Monro iteration** with drift `-∇ f` and noise
`∇ f θ_k - ḡ_{θ_k}(z_k)`. -/
theorem sgdAscentIter_eq_robbinsMonroIter {Z H ι : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → ℝ) (g : H → Z → H) (γ : ℕ → ℝ)
    (z : ℕ → ι → Z) (θ₀ : H) (t : ℕ) : sgdAscentIter g γ z θ₀ t = robbinsMonroIter
      (fun θ ↦ -∇ f θ) γ (fun k ↦ ∇ f (sgdAscentIter g γ z θ₀ k) -
        batchGradientEstimate g (sgdAscentIter g γ z θ₀ k) (z k)) θ₀ t := by
  induction t with | zero => simp | succ k ih =>
    rw [sgdAscentIter_succ, sgdAscentStep_apply, robbinsMonroIter_succ, ← ih]
    simp only [sub_eq_add_neg, neg_add_cancel_left, smul_neg, neg_neg]

end RobbinsMonroSchedules

section ReparameterizationGradient

variable {Z E H : Type*} [MeasurableSpace Z] [MeasurableSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Pathwise (reparameterization) Fréchet derivative of the ELBO** (`eq:elbo-reparam`). -/
theorem hasFDerivAt_elbo_reparam {q : H → Measure Z} {qBase : Measure E} {p : Z → ℝ}
    {qDens : H → Z → ℝ} {reparam : H → E → Z} {F' : H → E → H →L[ℝ] ℝ} {bound : E → ℝ}
    {θ₀ : H} {r : ℝ} (hr : 0 < r) (hq : ∀ θ ∈ Metric.ball θ₀ r, q θ = qBase.map (reparam θ))
    (hrep : ∀ θ ∈ Metric.ball θ₀ r, AEMeasurable (reparam θ) qBase) (hsm : ∀ θ ∈ Metric.ball θ₀ r,
      AEStronglyMeasurable (fun z ↦ Real.log (p z) - Real.log (qDens θ z)) (q θ))
    (hF_int : Integrable (fun ε ↦ logWeight p qDens reparam θ₀ ε) qBase)
    (hF'_meas : AEStronglyMeasurable (F' θ₀) qBase)
    (h_bound : ∀ᵐ ε ∂qBase, ∀ θ ∈ Metric.ball θ₀ r, ‖F' θ ε‖ ≤ bound ε)
    (h_bound_int : Integrable bound qBase) (h_diff : ∀ᵐ ε ∂qBase, ∀ θ ∈ Metric.ball θ₀ r,
      HasFDerivAt (fun η ↦ logWeight p qDens reparam η ε) (F' θ ε) θ) :
    HasFDerivAt (elbo q p qDens) (∫ ε, F' θ₀ ε ∂qBase) θ₀ := by
  have hball : Metric.ball θ₀ r ∈ 𝓝 θ₀ := Metric.ball_mem_nhds θ₀ hr
  have hF_meas : ∀ᶠ θ in 𝓝 θ₀,
      AEStronglyMeasurable (fun ε ↦ logWeight p qDens reparam θ ε) qBase := by
    filter_upwards [hball] with θ hθ
    rw [show (fun ε ↦ logWeight p qDens reparam θ ε) =
        (fun z ↦ Real.log (p z) - Real.log (qDens θ z)) ∘ reparam θ by
      ext ε; simp only [Function.comp_apply, logWeight_apply]]
    exact (hq θ hθ ▸ hsm θ hθ).comp_aemeasurable (hrep θ hθ)
  have helbo : elbo q p qDens =ᶠ[𝓝 θ₀] fun θ ↦ ∫ ε, logWeight p qDens reparam θ ε ∂qBase := by
    filter_upwards [hball] with θ hθ
    exact elbo_eq_integral_logWeight_reparam (hq θ hθ) (hrep θ hθ) (hsm θ hθ)
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le hball hF_meas hF_int hF'_meas h_bound
    h_bound_int h_diff).congr_of_eventuallyEq helbo

/-- **Pathwise (reparameterization) gradient representation of the ELBO**. -/
theorem hasGradientAt_elbo_reparam [CompleteSpace H] {q : H → Measure Z} {qBase : Measure E}
    {p : Z → ℝ} {qDens : H → Z → ℝ} {reparam : H → E → Z} {F' : H → E → H →L[ℝ] ℝ}
    {bound : E → ℝ} {θ₀ : H} {r : ℝ} (hr : 0 < r)
    (hq : ∀ θ ∈ Metric.ball θ₀ r, q θ = qBase.map (reparam θ))
    (hrep : ∀ θ ∈ Metric.ball θ₀ r, AEMeasurable (reparam θ) qBase) (hsm : ∀ θ ∈ Metric.ball θ₀ r,
      AEStronglyMeasurable (fun z ↦ Real.log (p z) - Real.log (qDens θ z)) (q θ))
    (hF_int : Integrable (fun ε ↦ logWeight p qDens reparam θ₀ ε) qBase)
    (hF'_meas : AEStronglyMeasurable (F' θ₀) qBase)
    (h_bound : ∀ᵐ ε ∂qBase, ∀ θ ∈ Metric.ball θ₀ r, ‖F' θ ε‖ ≤ bound ε)
    (h_bound_int : Integrable bound qBase) (h_diff : ∀ᵐ ε ∂qBase, ∀ θ ∈ Metric.ball θ₀ r,
      HasFDerivAt (fun η ↦ logWeight p qDens reparam η ε) (F' θ ε) θ) :
    HasGradientAt (elbo q p qDens)
      (∫ ε, gradient (fun θ ↦ logWeight p qDens reparam θ ε) θ₀ ∂qBase) θ₀ := by
  have hgrad_fd := hasFDerivAt_iff_hasGradientAt.mp
    (hasFDerivAt_elbo_reparam hr hq hrep hsm hF_int hF'_meas h_bound h_bound_int h_diff)
  have hF'_int := integrable_ball_fderiv hr hF'_meas h_bound h_bound_int
  have hdual_eq : (InnerProductSpace.toDual ℝ H).symm (∫ ε, F' θ₀ ε ∂qBase) =
      ∫ ε, gradient (fun θ ↦ logWeight p qDens reparam θ ε) θ₀ ∂qBase := by
    change dualSymmCLM H (∫ ε, F' θ₀ ε ∂qBase) = _
    rw [← (dualSymmCLM H).integral_comp_comm hF'_int, integral_congr_ae (by
      filter_upwards [h_diff] with ε hε
      exact (hasFDerivAt_iff_hasGradientAt.mp (hε θ₀ (Metric.mem_ball_self hr))).gradient.symm)]
  rwa [← hdual_eq]

/-- **Pathwise (reparameterization) gradient formula** (`eq:elbo-reparam`). -/
theorem gradient_elbo_reparam_eq [CompleteSpace H] {q : H → Measure Z} {qBase : Measure E}
    {p : Z → ℝ} {qDens : H → Z → ℝ} {reparam : H → E → Z} {F' : H → E → H →L[ℝ] ℝ}
    {bound : E → ℝ} {θ₀ : H} {r : ℝ} (hr : 0 < r)
    (hq : ∀ θ ∈ Metric.ball θ₀ r, q θ = qBase.map (reparam θ))
    (hrep : ∀ θ ∈ Metric.ball θ₀ r, AEMeasurable (reparam θ) qBase) (hsm : ∀ θ ∈ Metric.ball θ₀ r,
      AEStronglyMeasurable (fun z ↦ Real.log (p z) - Real.log (qDens θ z)) (q θ))
    (hF_int : Integrable (fun ε ↦ logWeight p qDens reparam θ₀ ε) qBase)
    (hF'_meas : AEStronglyMeasurable (F' θ₀) qBase)
    (h_bound : ∀ᵐ ε ∂qBase, ∀ θ ∈ Metric.ball θ₀ r, ‖F' θ ε‖ ≤ bound ε)
    (h_bound_int : Integrable bound qBase) (h_diff : ∀ᵐ ε ∂qBase, ∀ θ ∈ Metric.ball θ₀ r,
      HasFDerivAt (fun η ↦ logWeight p qDens reparam η ε) (F' θ ε) θ) :
    gradient (elbo q p qDens) θ₀ =
      ∫ ε, gradient (fun θ ↦ logWeight p qDens reparam θ ε) θ₀ ∂qBase :=
  (hasGradientAt_elbo_reparam hr hq hrep hsm hF_int hF'_meas h_bound h_bound_int h_diff).gradient

end ReparameterizationGradient

section ScoreFunctionEstimator

variable {Z H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The score function $\nabla_\theta \ln q_\theta(z)$ (`background.tex:24`). -/
def scoreFunction (qDens : H → Z → ℝ) (θ : H) (z : Z) : H :=
  gradient (fun η ↦ Real.log (qDens η z)) θ
theorem scoreFunction_def (qDens : H → Z → ℝ) (θ : H) (z : Z) :
    scoreFunction qDens θ z = gradient (fun η ↦ Real.log (qDens η z)) θ := by
  unfold scoreFunction; rfl
@[simp, grind =] theorem scoreFunction_apply (qDens : H → Z → ℝ) (θ : H) (z : Z) :
    scoreFunction qDens θ z = gradient (fun η ↦ Real.log (qDens η z)) θ := by
  unfold scoreFunction; rfl

/-- The REINFORCE / score-function ELBO gradient estimator (`background.tex:24`). -/
def scoreFunctionEstimator (p : Z → ℝ) (qDens : H → Z → ℝ) (θ : H) (z : Z) : H :=
  (Real.log (p z) - Real.log (qDens θ z)) • scoreFunction qDens θ z
theorem scoreFunctionEstimator_def (p : Z → ℝ) (qDens : H → Z → ℝ) (θ : H) (z : Z) :
    scoreFunctionEstimator p qDens θ z =
      (Real.log (p z) - Real.log (qDens θ z)) • scoreFunction qDens θ z := by
  unfold scoreFunctionEstimator; rfl
@[simp, grind =] theorem scoreFunctionEstimator_apply (p : Z → ℝ) (qDens : H → Z → ℝ) (θ : H)
    (z : Z) : scoreFunctionEstimator p qDens θ z =
      (Real.log (p z) - Real.log (qDens θ z)) • scoreFunction qDens θ z := by
  unfold scoreFunctionEstimator; rfl

private lemma integral_qDens_fderiv_eq_zero [MeasurableSpace Z] {ν : Measure Z}
    {qDens : H → Z → ℝ} {qDens' : H → Z → H →L[ℝ] ℝ} {bound : Z → ℝ} {θ₀ : H} {r : ℝ}
    (hr : 0 < r) (hq_meas : ∀ η ∈ Metric.ball θ₀ r, Measurable (qDens η))
    (hq_norm : ∀ η ∈ Metric.ball θ₀ r, ∫ z, qDens η z ∂ν = 1) (hq_int : Integrable (qDens θ₀) ν)
    (hq'_meas : AEStronglyMeasurable (qDens' θ₀) ν)
    (hq_bound : ∀ᵐ z ∂ν, ∀ η ∈ Metric.ball θ₀ r, ‖qDens' η z‖ ≤ bound z)
    (hq_bound_int : Integrable bound ν)
    (hq_diff : ∀ᵐ z ∂ν, ∀ η ∈ Metric.ball θ₀ r, HasFDerivAt (fun ξ ↦ qDens ξ z) (qDens' η z) η) :
    ∫ z, dualSymmCLM H (qDens' θ₀ z) ∂ν = 0 := by
  have hball : Metric.ball θ₀ r ∈ 𝓝 θ₀ := Metric.ball_mem_nhds θ₀ hr
  have hF_meas : ∀ᶠ η in 𝓝 θ₀, AEStronglyMeasurable (qDens η) ν := by
    filter_upwards [hball] with η hη; exact (hq_meas η hη).aestronglyMeasurable
  have hconst : (fun η ↦ ∫ z, qDens η z ∂ν) =ᶠ[𝓝 θ₀] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hball] with η hη; exact hq_norm η hη
  have hint_zero : ∫ z, qDens' θ₀ z ∂ν = 0 :=
    (hasFDerivAt_integral_of_dominated_of_fderiv_le hball hF_meas hq_int hq'_meas hq_bound
      hq_bound_int hq_diff).unique ((hasFDerivAt_const (1 : ℝ) θ₀).congr_of_eventuallyEq hconst)
  rw [(dualSymmCLM H).integral_comp_comm (integrable_ball_fderiv hr hq'_meas hq_bound hq_bound_int),
    hint_zero, map_zero]

private lemma qDens_smul_scoreFunction_ae_eq [MeasurableSpace Z] {ν : Measure Z}
    {qDens : H → Z → ℝ} {qDens' : H → Z → H →L[ℝ] ℝ} {θ₀ : H} {r : ℝ} (hr : 0 < r)
    (hq_pos : ∀ z, 0 < qDens θ₀ z)
    (hq_diff : ∀ᵐ z ∂ν, ∀ η ∈ Metric.ball θ₀ r, HasFDerivAt (fun ξ ↦ qDens ξ z) (qDens' η z) η) :
    (fun z ↦ qDens θ₀ z • scoreFunction qDens θ₀ z) =ᵐ[ν]
      fun z ↦ dualSymmCLM H (qDens' θ₀ z) := by
  filter_upwards [hq_diff] with z hz
  have hlog : HasGradientAt (fun η ↦ Real.log (qDens η z))
      ((qDens θ₀ z)⁻¹ • (InnerProductSpace.toDual ℝ H).symm (qDens' θ₀ z)) θ₀ :=
    (Real.hasDerivAt_log (hq_pos z).ne').comp_hasGradientAt (g := fun ξ ↦ qDens ξ z)
      (hasFDerivAt_iff_hasGradientAt.mp (hz θ₀ (Metric.mem_ball_self hr)))
  rw [scoreFunction_apply, hlog.gradient, smul_smul, mul_inv_cancel₀ (hq_pos z).ne', one_smul]; rfl

/-- **Zero expectation of the score function**:
$\mathbb{E}_{Z \sim q_{\theta_0}}[\nabla_\theta \ln q_{\theta_0}(Z)] = 0$. -/
theorem integral_scoreFunction_eq_zero [MeasurableSpace Z] {ν : Measure Z} {q : H → Measure Z}
    {qDens : H → Z → ℝ} {qDens' : H → Z → H →L[ℝ] ℝ} {bound : Z → ℝ} {θ₀ : H} {r : ℝ}
    (hr : 0 < r)
    (hq_eq : ∀ η ∈ Metric.ball θ₀ r, q η = ν.withDensity fun z ↦ ENNReal.ofReal (qDens η z))
    (hq_meas : ∀ η ∈ Metric.ball θ₀ r, Measurable (qDens η)) (hq_pos : ∀ z, 0 < qDens θ₀ z)
    (hq_norm : ∀ η ∈ Metric.ball θ₀ r, ∫ z, qDens η z ∂ν = 1) (hq_int : Integrable (qDens θ₀) ν)
    (hq'_meas : AEStronglyMeasurable (qDens' θ₀) ν)
    (hq_bound : ∀ᵐ z ∂ν, ∀ η ∈ Metric.ball θ₀ r, ‖qDens' η z‖ ≤ bound z)
    (hq_bound_int : Integrable bound ν)
    (hq_diff : ∀ᵐ z ∂ν, ∀ η ∈ Metric.ball θ₀ r, HasFDerivAt (fun ξ ↦ qDens ξ z) (qDens' η z) η) :
    ∫ z, scoreFunction qDens θ₀ z ∂(q θ₀) = 0 := by
  have hθ₀ : θ₀ ∈ Metric.ball θ₀ r := Metric.mem_ball_self hr
  rw [hq_eq θ₀ hθ₀, integral_withDensity_eq_integral_toReal_smul (hq_meas θ₀ hθ₀).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), integral_congr_ae (by
    filter_upwards [qDens_smul_scoreFunction_ae_eq hr hq_pos hq_diff] with z hz
    rw [ENNReal.toReal_ofReal (hq_pos z).le, hz])]
  exact integral_qDens_fderiv_eq_zero hr hq_meas hq_norm hq_int hq'_meas hq_bound
    hq_bound_int hq_diff

/-- **Unbiasedness of the score-function gradient estimator**. -/
theorem integral_scoreFunctionEstimator_eq_gradient_elbo [MeasurableSpace Z] {ν : Measure Z}
    {q : H → Measure Z} {p : Z → ℝ} {qDens : H → Z → ℝ} {qDens' F' : H → Z → H →L[ℝ] ℝ}
    {qBound FBound : Z → ℝ} {θ₀ : H} {r : ℝ} (hr : 0 < r)
    (hq_eq : ∀ η ∈ Metric.ball θ₀ r, q η = ν.withDensity fun z ↦ ENNReal.ofReal (qDens η z))
    (hq_meas : ∀ η ∈ Metric.ball θ₀ r, Measurable (qDens η))
    (hq_nonneg : ∀ η ∈ Metric.ball θ₀ r, ∀ z, 0 ≤ qDens η z) (hq_pos : ∀ z, 0 < qDens θ₀ z)
    (hq_norm : ∀ η ∈ Metric.ball θ₀ r, ∫ z, qDens η z ∂ν = 1) (hq_int : Integrable (qDens θ₀) ν)
    (hq'_meas : AEStronglyMeasurable (qDens' θ₀) ν)
    (hq_bound : ∀ᵐ z ∂ν, ∀ η ∈ Metric.ball θ₀ r, ‖qDens' η z‖ ≤ qBound z)
    (hq_bound_int : Integrable qBound ν)
    (hq_diff : ∀ᵐ z ∂ν, ∀ η ∈ Metric.ball θ₀ r, HasFDerivAt (fun ξ ↦ qDens ξ z) (qDens' η z) η)
    (hF_meas : ∀ᶠ η in 𝓝 θ₀, AEStronglyMeasurable
      (fun z ↦ qDens η z * (Real.log (p z) - Real.log (qDens η z))) ν)
    (hF_int : Integrable (fun z ↦ qDens θ₀ z * (Real.log (p z) - Real.log (qDens θ₀ z))) ν)
    (hF'_meas : AEStronglyMeasurable (F' θ₀) ν)
    (hF_bound : ∀ᵐ z ∂ν, ∀ η ∈ Metric.ball θ₀ r, ‖F' η z‖ ≤ FBound z)
    (hF_bound_int : Integrable FBound ν) (hF_diff : ∀ᵐ z ∂ν, ∀ η ∈ Metric.ball θ₀ r,
      HasFDerivAt (fun ξ ↦ qDens ξ z * (Real.log (p z) - Real.log (qDens ξ z))) (F' η z) η) :
    ∫ z, scoreFunctionEstimator p qDens θ₀ z ∂(q θ₀) = gradient (elbo q p qDens) θ₀ := by
  have hθ₀ : θ₀ ∈ Metric.ball θ₀ r := Metric.mem_ball_self hr
  have hball : Metric.ball θ₀ r ∈ 𝓝 θ₀ := Metric.ball_mem_nhds θ₀ hr
  have helbo_eq : elbo q p qDens =ᶠ[𝓝 θ₀]
      fun η ↦ ∫ z, qDens η z * (Real.log (p z) - Real.log (qDens η z)) ∂ν := by
    filter_upwards [hball] with η hη
    rw [elbo_apply, hq_eq η hη, integral_withDensity_eq_integral_toReal_smul
      (hq_meas η hη).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (hq_nonneg η hη z), smul_eq_mul]
  have helbo_grad := hasFDerivAt_iff_hasGradientAt.mp
    ((hasFDerivAt_integral_of_dominated_of_fderiv_le hball hF_meas hF_int hF'_meas hF_bound
      hF_bound_int hF_diff).congr_of_eventuallyEq helbo_eq)
  have hF'_int := integrable_ball_fderiv hr hF'_meas hF_bound hF_bound_int
  have hL_F' : (InnerProductSpace.toDual ℝ H).symm (∫ z, F' θ₀ z ∂ν) =
      ∫ z, dualSymmCLM H (F' θ₀ z) ∂ν := by
    change dualSymmCLM H (∫ z, F' θ₀ z ∂ν) =
      _; exact ((dualSymmCLM H).integral_comp_comm hF'_int).symm
  have hq'_int : Integrable (fun z ↦ dualSymmCLM H (qDens' θ₀ z)) ν :=
    (dualSymmCLM H).integrable_comp (integrable_ball_fderiv hr hq'_meas hq_bound hq_bound_int)
  have hae_F' : (fun z ↦ dualSymmCLM H (F' θ₀ z)) =ᵐ[ν] fun z ↦
      (Real.log (p z) - Real.log (qDens θ₀ z)) • dualSymmCLM H (qDens' θ₀ z) -
        dualSymmCLM H (qDens' θ₀ z) := by
    filter_upwards [hq_diff, hF_diff] with z hqz hFz
    have hq0 := hqz θ₀ hθ₀
    have hlog0 : HasFDerivAt (fun ξ ↦ Real.log (p z) - Real.log (qDens ξ z))
        (-((qDens θ₀ z)⁻¹ • qDens' θ₀ z)) θ₀ := by
      simpa only [Function.comp_def] using ((Real.hasDerivAt_log (hq_pos z).ne').comp_hasFDerivAt
        (f := fun ξ ↦ qDens ξ z) θ₀ hq0).const_sub (Real.log (p z))
    rw [(hFz θ₀ hθ₀).unique (hq0.mul hlog0)]
    simp only [map_add, map_smul, map_neg, smul_neg, smul_smul, mul_inv_cancel₀ (hq_pos z).ne',
      one_smul, add_comm, sub_eq_add_neg]
  have hA_int : Integrable
      (fun z ↦ (Real.log (p z) - Real.log (qDens θ₀ z)) • dualSymmCLM H (qDens' θ₀ z)) ν := by
    refine ((dualSymmCLM H).integrable_comp hF'_int |>.add hq'_int).congr ?_
    filter_upwards [hae_F'] with z hz; dsimp only [Pi.add_apply]; rw [hz, sub_add_cancel]
  rw [helbo_grad.gradient, hL_F', integral_congr_ae hae_F', integral_sub hA_int hq'_int,
    integral_qDens_fderiv_eq_zero hr hq_meas hq_norm hq_int hq'_meas hq_bound hq_bound_int hq_diff,
    sub_zero, hq_eq θ₀ hθ₀, integral_withDensity_eq_integral_toReal_smul
      (hq_meas θ₀ hθ₀).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [qDens_smul_scoreFunction_ae_eq hr hq_pos hq_diff] with z hz
  rw [ENNReal.toReal_ofReal (hq_pos z).le, scoreFunctionEstimator_apply, smul_comm, ← hz]

end ScoreFunctionEstimator

section StickingTheLanding

section STLLogWeight

variable {Θ Z E : Type*}

/-- Sticking-the-Landing (STL) frozen-density log-weight (`background.tex:44`). -/
def stlLogWeight (p : Z → ℝ) (qDens : Θ → Z → ℝ) (reparam : Θ → E → Z) (θ φ : Θ) (ε : E) : ℝ :=
  Real.log (p (reparam φ ε)) - Real.log (qDens θ (reparam φ ε))
theorem stlLogWeight_def (p : Z → ℝ) (qDens : Θ → Z → ℝ) (reparam : Θ → E → Z) (θ φ : Θ)
    (ε : E) : stlLogWeight p qDens reparam θ φ ε =
      Real.log (p (reparam φ ε)) - Real.log (qDens θ (reparam φ ε)) := by unfold stlLogWeight; rfl
@[simp, grind =] theorem stlLogWeight_apply (p : Z → ℝ) (qDens : Θ → Z → ℝ) (reparam : Θ → E → Z)
    (θ φ : Θ) (ε : E) : stlLogWeight p qDens reparam θ φ ε =
      Real.log (p (reparam φ ε)) - Real.log (qDens θ (reparam φ ε)) := by unfold stlLogWeight; rfl
@[grind =] theorem stlLogWeight_self (p : Z → ℝ) (qDens : Θ → Z → ℝ) (reparam : Θ → E → Z)
    (θ : Θ) (ε : E) : stlLogWeight p qDens reparam θ θ ε = logWeight p qDens reparam θ ε := by
  simp only [stlLogWeight_apply, logWeight_apply]

end STLLogWeight

variable {Z E H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Sticking-the-Landing (STL) gradient estimator (`background.tex:44`). -/
def stlGradientEstimator (p : Z → ℝ) (qDens : H → Z → ℝ) (reparam : H → E → Z) (θ : H)
    (ε : E) : H := gradient (fun φ ↦ stlLogWeight p qDens reparam θ φ ε) θ
theorem stlGradientEstimator_def (p : Z → ℝ) (qDens : H → Z → ℝ) (reparam : H → E → Z) (θ : H)
    (ε : E) : stlGradientEstimator p qDens reparam θ ε =
      gradient (fun φ ↦ stlLogWeight p qDens reparam θ φ ε) θ := by
  unfold stlGradientEstimator; rfl
@[simp, grind =] theorem stlGradientEstimator_apply (p : Z → ℝ) (qDens : H → Z → ℝ)
    (reparam : H → E → Z) (θ : H) (ε : E) : stlGradientEstimator p qDens reparam θ ε =
      gradient (fun φ ↦ stlLogWeight p qDens reparam θ φ ε) θ := by
  unfold stlGradientEstimator; rfl

/-- **Exact pointwise decomposition** relating the reparameterization gradient, the STL
gradient estimator, and the score function. -/
theorem gradient_logWeight_eq_stlGradientEstimator_sub_scoreFunction {p : Z → ℝ}
    {qDens : H → Z → ℝ} {reparam : H → E → Z} {θ : H} {ε : E}
    (hp : DifferentiableAt ℝ (fun φ ↦ Real.log (p (reparam φ ε))) θ)
    (hq : DifferentiableAt ℝ (fun u : H × H ↦ Real.log (qDens u.1 (reparam u.2 ε))) (θ, θ)) :
    gradient (fun φ ↦ logWeight p qDens reparam φ ε) θ =
      stlGradientEstimator p qDens reparam θ ε - scoreFunction qDens θ (reparam θ ε) := by
  let G : H × H → ℝ := fun u ↦ Real.log (qDens u.1 (reparam u.2 ε))
  have hG := hq.hasFDerivAt
  have hq_diag : HasFDerivAt (fun φ ↦ Real.log (qDens φ (reparam φ ε)))
      ((fderiv ℝ G (θ, θ)).comp ((ContinuousLinearMap.id ℝ H).prod (ContinuousLinearMap.id ℝ H)))
      θ := HasFDerivAt.comp (f := fun φ : H ↦ (φ, φ)) θ hG
        ((hasFDerivAt_id θ).prodMk (hasFDerivAt_id θ))
  have hq_left : HasFDerivAt (fun η ↦ Real.log (qDens η (reparam θ ε)))
      ((fderiv ℝ G (θ, θ)).comp ((ContinuousLinearMap.id ℝ H).prod 0)) θ := HasFDerivAt.comp
    (f := fun η : H ↦ (η, θ)) θ hG ((hasFDerivAt_id θ).prodMk (hasFDerivAt_const θ θ))
  have hq_right : HasFDerivAt (fun φ ↦ Real.log (qDens θ (reparam φ ε)))
      ((fderiv ℝ G (θ, θ)).comp ((0 : H →L[ℝ] H).prod (ContinuousLinearMap.id ℝ H))) θ :=
    HasFDerivAt.comp (f := fun φ : H ↦ (θ, φ)) θ hG
      ((hasFDerivAt_const θ θ).prodMk (hasFDerivAt_id θ))
  have hadd : (fderiv ℝ G (θ, θ)).comp
      ((ContinuousLinearMap.id ℝ H).prod (ContinuousLinearMap.id ℝ H)) =
      (fderiv ℝ G (θ, θ)).comp ((ContinuousLinearMap.id ℝ H).prod 0) +
        (fderiv ℝ G (θ, θ)).comp ((0 : H →L[ℝ] H).prod (ContinuousLinearMap.id ℝ H)) := by
    ext v; simp [← map_add]
  have hq_diag' : HasFDerivAt (fun φ ↦ Real.log (qDens φ (reparam φ ε)))
      (fderiv ℝ (fun η ↦ Real.log (qDens η (reparam θ ε))) θ +
        fderiv ℝ (fun φ ↦ Real.log (qDens θ (reparam φ ε))) θ) θ := by
    rw [hq_left.fderiv, hq_right.fderiv, ← hadd]; exact hq_diag
  have hlogW_fd : HasFDerivAt (fun φ ↦ logWeight p qDens reparam φ ε)
      (fderiv ℝ (fun φ ↦ Real.log (p (reparam φ ε))) θ -
        (fderiv ℝ (fun η ↦ Real.log (qDens η (reparam θ ε))) θ +
          fderiv ℝ (fun φ ↦ Real.log (qDens θ (reparam φ ε))) θ)) θ := by
    rw [show (fun φ ↦ logWeight p qDens reparam φ ε) = (fun φ ↦ Real.log (p (reparam φ ε))) -
        fun φ ↦ Real.log (qDens φ (reparam φ ε)) by ext φ; simp only [Pi.sub_apply,
          logWeight_apply]]
    exact hp.hasFDerivAt.sub hq_diag'
  have hstl_fd : HasFDerivAt (fun φ ↦ stlLogWeight p qDens reparam θ φ ε)
      (fderiv ℝ (fun φ ↦ Real.log (p (reparam φ ε))) θ -
        fderiv ℝ (fun φ ↦ Real.log (qDens θ (reparam φ ε))) θ) θ := by
    rw [show (fun φ ↦ stlLogWeight p qDens reparam θ φ ε) = (fun φ ↦ Real.log (p (reparam φ ε))) -
        fun φ ↦ Real.log (qDens θ (reparam φ ε)) by
      ext φ; simp only [Pi.sub_apply, stlLogWeight_apply]]
    exact hp.hasFDerivAt.sub (hq_right.fderiv ▸ hq_right)
  rw [(hasFDerivAt_iff_hasGradientAt.mp hlogW_fd).gradient, stlGradientEstimator_apply,
    (hasFDerivAt_iff_hasGradientAt.mp hstl_fd).gradient, scoreFunction_apply,
    (hasFDerivAt_iff_hasGradientAt.mp (hq_left.fderiv ▸ hq_left)).gradient,
    show fderiv ℝ (fun φ ↦ Real.log (p (reparam φ ε))) θ -
        (fderiv ℝ (fun η ↦ Real.log (qDens η (reparam θ ε))) θ +
          fderiv ℝ (fun φ ↦ Real.log (qDens θ (reparam φ ε))) θ) =
      (fderiv ℝ (fun φ ↦ Real.log (p (reparam φ ε))) θ -
        fderiv ℝ (fun φ ↦ Real.log (qDens θ (reparam φ ε))) θ) -
        fderiv ℝ (fun η ↦ Real.log (qDens η (reparam θ ε))) θ by abel, map_sub]

/-- **Unbiasedness of the Sticking-the-Landing (STL) gradient estimator** (`background.tex:44`). -/
theorem integral_stlGradientEstimator_eq_gradient_elbo [MeasurableSpace Z] [MeasurableSpace E]
    {ν : Measure Z} {q : H → Measure Z} {qBase : Measure E} {p : Z → ℝ} {qDens : H → Z → ℝ}
    {reparam : H → E → Z} {qDens' : H → Z → H →L[ℝ] ℝ} {F' : H → E → H →L[ℝ] ℝ}
    {qBound : Z → ℝ} {FBoundE : E → ℝ} {θ₀ : H} {r : ℝ} (hr : 0 < r)
    (hq_map : ∀ θ ∈ Metric.ball θ₀ r, q θ = qBase.map (reparam θ))
    (hrep : ∀ θ ∈ Metric.ball θ₀ r, AEMeasurable (reparam θ) qBase) (hsm : ∀ θ ∈ Metric.ball θ₀ r,
      AEStronglyMeasurable (fun z ↦ Real.log (p z) - Real.log (qDens θ z)) (q θ))
    (hF_int : Integrable (fun ε ↦ logWeight p qDens reparam θ₀ ε) qBase)
    (hF'_meas : AEStronglyMeasurable (F' θ₀) qBase)
    (h_bound : ∀ᵐ ε ∂qBase, ∀ θ ∈ Metric.ball θ₀ r, ‖F' θ ε‖ ≤ FBoundE ε)
    (h_bound_int : Integrable FBoundE qBase) (h_diff : ∀ᵐ ε ∂qBase, ∀ θ ∈ Metric.ball θ₀ r,
      HasFDerivAt (fun η ↦ logWeight p qDens reparam η ε) (F' θ ε) θ)
    (hq_eq : ∀ η ∈ Metric.ball θ₀ r, q η = ν.withDensity fun z ↦ ENNReal.ofReal (qDens η z))
    (hq_meas : ∀ η ∈ Metric.ball θ₀ r, Measurable (qDens η)) (hq_pos : ∀ z, 0 < qDens θ₀ z)
    (hq_norm : ∀ η ∈ Metric.ball θ₀ r, ∫ z, qDens η z ∂ν = 1) (hq_int : Integrable (qDens θ₀) ν)
    (hq'_meas : AEStronglyMeasurable (qDens' θ₀) ν)
    (hq_bound : ∀ᵐ z ∂ν, ∀ η ∈ Metric.ball θ₀ r, ‖qDens' η z‖ ≤ qBound z)
    (hq_bound_int : Integrable qBound ν)
    (hq_diff : ∀ᵐ z ∂ν, ∀ η ∈ Metric.ball θ₀ r, HasFDerivAt (fun ξ ↦ qDens ξ z) (qDens' η z) η)
    (hp_diff : ∀ᵐ ε ∂qBase, DifferentiableAt ℝ (fun φ ↦ Real.log (p (reparam φ ε))) θ₀)
    (hq_joint_diff : ∀ᵐ ε ∂qBase,
      DifferentiableAt ℝ (fun u : H × H ↦ Real.log (qDens u.1 (reparam u.2 ε))) (θ₀, θ₀)) :
    ∫ ε, stlGradientEstimator p qDens reparam θ₀ ε ∂qBase = gradient (elbo q p qDens) θ₀ := by
  have hθ₀ : θ₀ ∈ Metric.ball θ₀ r := Metric.mem_ball_self hr
  have hgrad_logW_int : Integrable
      (fun ε ↦ gradient (fun φ ↦ logWeight p qDens reparam φ ε) θ₀) qBase :=
    ((dualSymmCLM H).integrable_comp (integrable_ball_fderiv hr hF'_meas h_bound h_bound_int)).congr
      (by filter_upwards [h_diff] with ε hε
          exact (hasFDerivAt_iff_hasGradientAt.mp (hε θ₀ hθ₀)).gradient.symm)
  have hq'_int : Integrable (fun z ↦ dualSymmCLM H (qDens' θ₀ z)) ν :=
    (dualSymmCLM H).integrable_comp (integrable_ball_fderiv hr hq'_meas hq_bound hq_bound_int)
  have hscore_q_int : Integrable (scoreFunction qDens θ₀) (q θ₀) := by
    rw [hq_eq θ₀ hθ₀, integrable_withDensity_iff_integrable_smul'
      (hq_meas θ₀ hθ₀).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hq'_int.congr (by
      filter_upwards [qDens_smul_scoreFunction_ae_eq hr hq_pos hq_diff] with z hz
      rw [ENNReal.toReal_ofReal (hq_pos z).le, hz])
  have hscore_base_int : Integrable (fun ε ↦ scoreFunction qDens θ₀ (reparam θ₀ ε)) qBase := by
    have hi : Integrable (scoreFunction qDens θ₀) (qBase.map (reparam θ₀)) := by
      rwa [← hq_map θ₀ hθ₀]
    exact (integrable_map_measure hi.aestronglyMeasurable (hrep θ₀ hθ₀)).mp hi
  have hstl_ae : (fun ε ↦ stlGradientEstimator p qDens reparam θ₀ ε) =ᵐ[qBase]
      fun ε ↦ gradient (fun φ ↦ logWeight p qDens reparam φ ε) θ₀ +
        scoreFunction qDens θ₀ (reparam θ₀ ε) := by
    filter_upwards [hp_diff, hq_joint_diff] with ε hpε hqε
    rw [gradient_logWeight_eq_stlGradientEstimator_sub_scoreFunction hpε hqε, sub_add_cancel]
  have hscore_mean : ∫ ε, scoreFunction qDens θ₀ (reparam θ₀ ε) ∂qBase = 0 := by
    rw [← integral_map (hrep θ₀ hθ₀)
      (by rw [← hq_map θ₀ hθ₀]; exact hscore_q_int.aestronglyMeasurable), ← hq_map θ₀ hθ₀]
    exact integral_scoreFunction_eq_zero hr hq_eq hq_meas hq_pos hq_norm hq_int hq'_meas hq_bound
      hq_bound_int hq_diff
  rw [integral_congr_ae hstl_ae, integral_add hgrad_logW_int hscore_base_int, hscore_mean,
    add_zero]
  exact (gradient_elbo_reparam_eq hr hq_map hrep hsm hF_int hF'_meas h_bound
    h_bound_int h_diff).symm

/-- **Zero-variance property of STL at the exact posterior** (`background.tex:44`). -/
theorem stlGradientEstimator_eq_zero_of_exactPosterior {p : Z → ℝ} {qDens : H → Z → ℝ}
    {reparam : H → E → Z} {θ : H}
    (hexact : ∃ c : ℝ, ∀ z, Real.log (p z) - Real.log (qDens θ z) = c) (ε : E) :
    stlGradientEstimator p qDens reparam θ ε = 0 := by
  rcases hexact with ⟨c, hc⟩
  rw [stlGradientEstimator_apply,
    show (fun φ ↦ stlLogWeight p qDens reparam θ φ ε) = fun _ ↦ c by ext φ; exact hc (reparam φ ε)]
  exact (hasGradientAt_const θ c).gradient

/-- **Zero mean and zero directional variance of STL at the exact posterior**. -/
theorem variance_stlGradientEstimator_eq_zero_of_exactPosterior [MeasurableSpace E]
    {qBase : Measure E} {p : Z → ℝ} {qDens : H → Z → ℝ} {reparam : H → E → Z} {θ u : H}
    (hexact : ∃ c : ℝ, ∀ z, Real.log (p z) - Real.log (qDens θ z) = c) :
    (∫ ε, stlGradientEstimator p qDens reparam θ ε ∂qBase = 0) ∧
      variance (fun ε ↦ ⟪u, stlGradientEstimator p qDens reparam θ ε⟫_ℝ) qBase = 0 := by
  have hzero : (fun ε ↦ stlGradientEstimator p qDens reparam θ ε) = 0 := by
    ext ε; exact stlGradientEstimator_eq_zero_of_exactPosterior hexact ε
  have hinner : (fun ε ↦ ⟪u, stlGradientEstimator p qDens reparam θ ε⟫_ℝ) = 0 := by
    ext ε; change ⟪u, stlGradientEstimator p qDens reparam θ ε⟫_ℝ = 0
    rw [stlGradientEstimator_eq_zero_of_exactPosterior hexact ε, inner_zero_right]
  exact ⟨by rw [hzero]; simp, by rw [hinner, variance_zero]⟩

end StickingTheLanding

section ClosedFormEntropyEstimator
variable {Z E H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Closed-form-entropy ELBO gradient estimator (`background.tex:44`). -/
def closedFormEntropyEstimator (p : Z → ℝ) (reparam : H → E → Z) (ent : H → ℝ) (θ : H)
    (ε : E) : H := gradient (fun φ ↦ Real.log (p (reparam φ ε)) + ent φ) θ
theorem closedFormEntropyEstimator_def (p : Z → ℝ) (reparam : H → E → Z) (ent : H → ℝ)
    (θ : H) (ε : E) : closedFormEntropyEstimator p reparam ent θ ε = gradient
      (fun φ ↦ Real.log (p (reparam φ ε)) + ent φ) θ := by unfold closedFormEntropyEstimator; rfl
@[simp, grind =] theorem closedFormEntropyEstimator_apply (p : Z → ℝ) (reparam : H → E → Z)
    (ent : H → ℝ) (θ : H) (ε : E) : closedFormEntropyEstimator p reparam ent θ ε = gradient
      (fun φ ↦ Real.log (p (reparam φ ε)) + ent φ) θ := by unfold closedFormEntropyEstimator; rfl

/-- **Unbiasedness of the closed-form-entropy ELBO gradient estimator** (`background.tex:44-45`). -/
theorem integral_closedFormEntropyEstimator_eq_gradient_elbo [MeasurableSpace Z]
    [MeasurableSpace E] {q : H → Measure Z} {qBase : Measure E} [IsProbabilityMeasure qBase]
    {p : Z → ℝ} {qDens : H → Z → ℝ} {reparam : H → E → Z} {ent : H → ℝ}
    {F' : H → E → H →L[ℝ] ℝ} {bound : E → ℝ} {θ₀ : H} {r : ℝ}
    (hr : 0 < r) (hq : ∀ θ ∈ Metric.ball θ₀ r, q θ = qBase.map (reparam θ))
    (hrep : ∀ θ ∈ Metric.ball θ₀ r, AEMeasurable (reparam θ) qBase) (hsm : ∀ θ ∈ Metric.ball θ₀ r,
      AEStronglyMeasurable (fun z ↦ Real.log (p z) - Real.log (qDens θ z)) (q θ))
    (hq_sm : ∀ θ ∈ Metric.ball θ₀ r, AEStronglyMeasurable (fun z ↦ Real.log (qDens θ z)) (q θ))
    (hp_int : ∀ θ ∈ Metric.ball θ₀ r, Integrable (fun ε ↦ Real.log (p (reparam θ ε))) qBase)
    (hq_int : ∀ θ ∈ Metric.ball θ₀ r, Integrable (fun ε ↦ Real.log (qDens θ (reparam θ ε))) qBase)
    (hent_eq : ∀ θ ∈ Metric.ball θ₀ r, ent θ = -∫ z, Real.log (qDens θ z) ∂(q θ))
    (hent_diff : DifferentiableAt ℝ ent θ₀) (hF'_meas : AEStronglyMeasurable (F' θ₀) qBase)
    (h_bound : ∀ᵐ ε ∂qBase, ∀ θ ∈ Metric.ball θ₀ r, ‖F' θ ε‖ ≤ bound ε)
    (h_bound_int : Integrable bound qBase) (h_diff : ∀ᵐ ε ∂qBase, ∀ θ ∈ Metric.ball θ₀ r,
      HasFDerivAt (fun η ↦ Real.log (p (reparam η ε))) (F' θ ε) θ) :
    ∫ ε, closedFormEntropyEstimator p reparam ent θ₀ ε ∂qBase = gradient (elbo q p qDens) θ₀ := by
  have hθ₀ : θ₀ ∈ Metric.ball θ₀ r := Metric.mem_ball_self hr
  have hball : Metric.ball θ₀ r ∈ 𝓝 θ₀ := Metric.ball_mem_nhds θ₀ hr
  have hG {φ : H → ℝ} {f' : H →L[ℝ] ℝ} (h : HasFDerivAt φ f' θ₀) :
      gradient φ θ₀ = dualSymmCLM H f' := (hasFDerivAt_iff_hasGradientAt.mp h).gradient
  have hF'_int := integrable_ball_fderiv hr hF'_meas h_bound h_bound_int
  have hgrad_ae : (fun ε ↦ dualSymmCLM H (F' θ₀ ε)) =ᵐ[qBase]
      fun ε ↦ gradient (fun φ ↦ Real.log (p (reparam φ ε))) θ₀ := by
    filter_upwards [h_diff] with ε hε; exact (hG (hε θ₀ hθ₀)).symm
  have helbo_fd : HasFDerivAt (elbo q p qDens) _ θ₀ :=
    ((hasFDerivAt_integral_of_dominated_of_fderiv_le hball
        (by filter_upwards [hball] with θ hθ; exact (hp_int θ hθ).aestronglyMeasurable)
        (hp_int θ₀ hθ₀) hF'_meas h_bound h_bound_int h_diff).add
      hent_diff.hasFDerivAt).congr_of_eventuallyEq (by
    filter_upwards [hball] with θ hθ; dsimp only [Pi.add_apply]
    rw [elbo_eq_integral_log_joint_add_entropy_reparam (hq θ hθ) (hrep θ hθ) (hp_int θ hθ)
      (hq_int θ hθ) (hsm θ hθ), hent_eq θ hθ, hq θ hθ,
      integral_map (hrep θ hθ) (by rw [← hq θ hθ]; exact hq_sm θ hθ)])
  have hae : (fun ε ↦ closedFormEntropyEstimator p reparam ent θ₀ ε) =ᵐ[qBase]
      fun ε ↦ gradient (fun φ ↦ Real.log (p (reparam φ ε))) θ₀ + gradient ent θ₀ := by
    filter_upwards [h_diff] with ε hε; rw [closedFormEntropyEstimator_apply]
    exact (hG ((hε θ₀ hθ₀).add hent_diff.hasFDerivAt)).trans
      (by rw [map_add, ← hG (hε θ₀ hθ₀), ← hG hent_diff.hasFDerivAt])
  rw [hG helbo_fd, map_add, show dualSymmCLM H (∫ ε, F' θ₀ ε ∂qBase) =
      ∫ ε, gradient (fun φ ↦ Real.log (p (reparam φ ε))) θ₀ ∂qBase by
      rw [← (dualSymmCLM H).integral_comp_comm hF'_int, integral_congr_ae hgrad_ae],
    ← hG hent_diff.hasFDerivAt, integral_congr_ae hae,
    integral_add (((dualSymmCLM H).integrable_comp hF'_int).congr hgrad_ae) (integrable_const _),
    integral_const, probReal_univ, one_smul]
end ClosedFormEntropyEstimator

section ControlVariates
variable {Ω H : Type*}

/-- Control-variate gradient estimator $g(\omega) - \alpha h(\omega)$ (`background.tex:46`). -/
def controlVariateGradient [AddCommGroup H] [Module ℝ H] (g h : Ω → H) (α : ℝ) (ω : Ω) : H :=
    g ω - α • h ω
theorem controlVariateGradient_def [AddCommGroup H] [Module ℝ H] (g h : Ω → H) (α : ℝ) (ω : Ω) :
    controlVariateGradient g h α ω = g ω - α • h ω := by unfold controlVariateGradient; rfl
@[simp, grind =] theorem controlVariateGradient_apply [AddCommGroup H] [Module ℝ H]
    (g h : Ω → H) (α : ℝ) (ω : Ω) : controlVariateGradient g h α ω = g ω - α • h ω := by
  unfold controlVariateGradient; rfl

/-- **Unbiasedness preservation for control variates**. -/
theorem integral_controlVariateGradient_eq [MeasurableSpace Ω] [NormedAddCommGroup H]
    [NormedSpace ℝ H] {P : Measure Ω} {g h : Ω → H} (α : ℝ)
    (hg : Integrable g P) (hh : Integrable h P) (hh0 : ∫ ω, h ω ∂P = 0) :
    ∫ ω, controlVariateGradient g h α ω ∂P = ∫ ω, g ω ∂P := by
  simpa only [Pi.sub_apply, Pi.smul_apply, controlVariateGradient_apply, integral_smul, hh0,
    smul_zero, sub_zero] using integral_sub hg (hh.smul α)

/-- **Strict directional variance reduction via optimal control variate** (`background.tex:46`). -/
theorem variance_controlVariateGradient_optimal_lt [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {P : Measure Ω} [IsProbabilityMeasure P] {g h : Ω → H} {u : H}
    (hg : MemLp (fun ω ↦ ⟪u, g ω⟫_ℝ) 2 P) (hh : MemLp (fun ω ↦ ⟪u, h ω⟫_ℝ) 2 P)
    (hcov : cov[fun ω ↦ ⟪u, g ω⟫_ℝ, fun ω ↦ ⟪u, h ω⟫_ℝ; P] ≠ 0) :
    let αStar := optimalMixWeight (fun ω ↦ ⟪u, g ω - h ω⟫_ℝ) (fun ω ↦ ⟪u, g ω⟫_ℝ) P
    variance (fun ω ↦ ⟪u, controlVariateGradient g h αStar ω⟫_ℝ) P <
      variance (fun ω ↦ ⟪u, g ω⟫_ℝ) P := by
  intro αStar; let X : Ω → ℝ := fun ω ↦ ⟪u, g ω - h ω⟫_ℝ; let Y : Ω → ℝ := fun ω ↦ ⟪u, g ω⟫_ℝ
  have hX_eq : X = fun ω ↦ ⟪u, g ω⟫_ℝ - ⟪u, h ω⟫_ℝ := by ext ω; exact inner_sub_right u (g ω) (h ω)
  have hX : MemLp X 2 P := by rw [hX_eq]; exact hg.sub hh
  have hne : cov[X, Y; P] ≠ variance Y P := by
    rw [hX_eq, covariance_fun_sub_left hg hh hg, covariance_self hg.aemeasurable,
      covariance_comm (μ := P) (X := fun ω ↦ ⟪u, h ω⟫_ℝ)]
    intro heq; exact hcov (by linarith)
  have hmix_eq : (fun ω ↦ ⟪u, controlVariateGradient g h αStar ω⟫_ℝ) =
      fun ω ↦ affineMix (optimalMixWeight X Y P) (X ω) (Y ω) := by
    ext ω; rw [controlVariateGradient_apply, affineMix_def]
    dsimp only [X, Y]; rw [inner_sub_right, inner_smul_right, inner_sub_right]; ring
  rw [hmix_eq]; exact variance_affineMix_optimalMixWeight_lt_right hX hg hne

end ControlVariates

end Papers.arxiv_2304_06803
