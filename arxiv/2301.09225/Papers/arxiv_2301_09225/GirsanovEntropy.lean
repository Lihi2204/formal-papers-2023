module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max-Olivier Hongler, Daniele Rinaldo,
   "Skew-Normal Diffusions", arXiv:2301.09225 (v4), https://arxiv.org/abs/2301.09225. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.DoobTransform
public import PaperLib.Probability.Distributions.ExtendedSkewNormal
public import PaperLib.Probability.StochasticCalculus.Girsanov
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import Papers.arxiv_2301_09225.TimeVaryingSkew

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.StochasticExpSDE
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.Probability.Process.StochasticInterval
import TauCeti.Probability.Process.TimeMeasure

/-!
# Itô-Process Calculus, Girsanov Relative-Entropy Bound, and Proposition 1 Weak Dirac Limit

Provides the continuous-time stochastic-calculus bridge machinery used for Proposition 1
(Section 2), Dai Pra optimality, Section 4.3 superposition (Eq. (35)), the autonomous
Lamperti-transform extension, and the stationarity-reversing Ornstein–Uhlenbeck bridges of
Max-Olivier Hongler and Daniele Rinaldo, *Skew-Normal Diffusions* (`arXiv:2301.09225 (v4)`,
dated 2025-11-19), verified under standard Lean axioms:

- **Weak Dirac initial-condition limit for Proposition 1**: `tendsto_integral_timeVarTPD_nhdsGT`.
- **Deterministic-factor Itô-process calculus**: `integral_nnvolume_Ioc_eq_intervalIntegral`,
  `integrableOn_nnvolume_Ioc_of_continuous`, `isItoProcess_det_contDiff`,
  `isItoProcess_const_mul`, `isItoProcess_det_mul`, `eq_stochasticExp_of_log_isItoProcess`,
  `isStronglyPredictable_girsanovDrift`.
- **General Girsanov relative-entropy upper bound**:
  `klDiv_girsanovMeasure_le_half_lintegral_quadVar` and
  `klDiv_girsanovMeasure_le_half_integral_quadVar`, proved via 1D Itô's formula on $z \mapsto
  z \log z$, energy-hitting localization, Fatou's lemma, and Tonelli's theorem.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real InformationTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2301_09225

/-! ### Weak Dirac $t \to 0^+$ initial-condition limit for Proposition 1 -/

section WeakDiracProp1

/-- Weak Dirac initial-condition limit $\lim_{t \to 0^+} Q^\pm(\cdot, t \mid x_0, 0) =
\delta_{x_0}$ for Proposition 1's transition density `timeVarTPD` against every bounded
continuous test function $f : \mathbb{R} \to \mathbb{R}$. -/
theorem tendsto_integral_timeVarTPD_nhdsGT {sgn T : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hT : 0 < T) (x₀ : ℝ) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_bdd : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    Tendsto (fun t : ℝ ↦ ∫ x : ℝ, timeVarTPD sgn T x₀ t x * f x) (𝓝[>] 0) (𝓝 (f x₀)) := by
  have hω : Tendsto (fun t : ℝ ↦ √t) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have hω_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < √t :=
    eventually_nhdsWithin_of_forall fun _ ht ↦ Real.sqrt_pos.mpr ht
  have hlim := tendsto_integral_extendedSkewNormalPDF_mul (ξ := fun _ ↦ x₀) (ω := fun t ↦ √t)
    (α := fun t ↦ sgn * √(t / (T - t))) (τ := fun _ ↦ sgn * x₀ / √T)
    tendsto_const_nhds hω hω_pos
    ⟨sgn * x₀ / √T, Eventually.of_forall fun _ ↦ le_rfl⟩ hf_cont hf_bdd
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hT] with t ht
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [timeVarTPD_eq_extendedSkewNormalPDF hsgn ht.1 ht.2 x])

end WeakDiracProp1

/-! ### Deterministic-factor Itô calculus and general Girsanov relative-entropy bound -/

section ItoAndGirsanovEntropy

/-- Integral over `Ioc 0 t` with respect to `TauCeti.nnvolume` equals the real interval integral
over `0..t`. -/
theorem integral_nnvolume_Ioc_eq_intervalIntegral (f : ℝ → ℝ) (t : ℝ≥0) :
    ∫ s in Ioc 0 t, f (s : ℝ) ∂nnvolume = ∫ r in (0 : ℝ)..(t : ℝ), f r := by
  have hmap_eq : (timeMeasure t).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioc (0 : ℝ) (t : ℝ)) := by
    ext A hA
    rw [Measure.map_apply NNReal.continuous_coe.measurable hA,
      timeMeasure_apply t (NNReal.continuous_coe.measurable hA), Measure.restrict_apply hA]
    congr 1; ext x
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
    refine ⟨fun ⟨s, ⟨hxs, hs1, hs2⟩, hse⟩ ↦ ?_, fun ⟨hxA, hx1, hx2⟩ ↦ ?_⟩
    · subst hse; exact ⟨hxs, NNReal.coe_pos.mpr hs1, NNReal.coe_le_coe.mpr hs2⟩
    · refine ⟨x.toNNReal, ⟨by rwa [Real.coe_toNNReal x hx1.le],
        Real.toNNReal_pos.mpr hx1, Real.toNNReal_le_iff_le_coe.mpr hx2⟩,
        Real.coe_toNNReal x hx1.le⟩
  have hmap := NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map
    (μ := timeMeasure t) (g := f)
  rw [hmap_eq, ← intervalIntegral.integral_of_le t.coe_nonneg] at hmap
  rw [timeMeasure_def, ← nnvolume_def] at hmap
  exact hmap.symm

/-- Any continuous function `f : ℝ≥0 → ℝ` is `nnvolume`-integrable on `Ioc 0 T`. -/
theorem integrableOn_nnvolume_Ioc_of_continuous {f : ℝ≥0 → ℝ} (hf : Continuous f) (T : ℝ≥0) :
    IntegrableOn f (Ioc 0 T) nnvolume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hf.continuousOn
  have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact hC s ⟨zero_le, hs.2⟩

/-- A deterministic $C^1$ function $t \mapsto g(t)$ is an `IsItoProcess` with drift $g'$ and zero
diffusion. -/
theorem isItoProcess_det_contDiff {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    IsItoProcess ℱ W P (fun t _ ↦ g (t : ℝ)) (fun t _ ↦ deriv g (t : ℝ)) 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hg_cont : Continuous (fun t : ℝ≥0 ↦ g (t : ℝ)) := hg.continuous.comp NNReal.continuous_coe
  have hg'_cont : Continuous (fun t : ℝ≥0 ↦ deriv g (t : ℝ)) :=
    (hg.continuous_deriv le_rfl).comp NNReal.continuous_coe
  have hpred_g : IsStronglyPredictable ℱ (fun (t : ℝ≥0) (_ : Ω) ↦ g (t : ℝ)) :=
    (show StronglyAdapted ℱ (fun (t : ℝ≥0) (_ : Ω) ↦ g (t : ℝ)) from
      fun _ ↦ stronglyMeasurable_const).isStronglyPredictable_of_continuous (fun _ ↦ hg_cont)
  have hpred_g' : IsStronglyPredictable ℱ (fun (t : ℝ≥0) (_ : Ω) ↦ deriv g (t : ℝ)) :=
    (show StronglyAdapted ℱ (fun (t : ℝ≥0) (_ : Ω) ↦ deriv g (t : ℝ)) from
      fun _ ↦ stronglyMeasurable_const).isStronglyPredictable_of_continuous (fun _ ↦ hg'_cont)
  refine ⟨hW, hc, hpred_g, .of_forall fun _ ↦ hg_cont, hpred_g',
    .of_forall fun _ T ↦ integrableOn_nnvolume_Ioc_of_continuous hg'_cont T,
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [hW.localItoIntegral_zero_indist hc] with ω h0 t
  have hftc : ∫ r in (0 : ℝ)..(t : ℝ), deriv g r = g (t : ℝ) - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ (hg.differentiable one_ne_zero r).hasDerivAt)
      ((hg.continuous_deriv le_rfl).intervalIntegrable 0 (t : ℝ))
  rw [integral_nnvolume_Ioc_eq_intervalIntegral, hftc, h0 t, NNReal.coe_zero]
  simp only [Pi.zero_apply]
  ring

/-- Scalar multiplication of an `IsItoProcess` by a real constant `c`. -/
theorem isItoProcess_const_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X μ σ : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hX : IsItoProcess ℱ W P X μ σ) (c : ℝ) :
    IsItoProcess ℱ W P (fun t ω ↦ c * X t ω) (fun t ω ↦ c * μ t ω) (fun t ω ↦ c * σ t ω) := by
  have hcomp := hX.comp_contDiff (F := fun x : ℝ ↦ c * x) (contDiff_const.mul contDiff_id)
  have hd1 : deriv (fun x : ℝ ↦ c * x) = fun _ ↦ c := funext fun x ↦ by simp
  have hd2 : deriv (deriv (fun x : ℝ ↦ c * x)) = fun _ ↦ (0 : ℝ) := by
    rw [hd1]; ext _; simp
  have hμ : (fun t ω ↦ deriv (fun x : ℝ ↦ c * x) (X t ω) * μ t ω +
      (1 / 2) * deriv (deriv (fun x : ℝ ↦ c * x)) (X t ω) * (σ t ω) ^ 2) =
      fun t ω ↦ c * μ t ω := by ext t ω; rw [hd2, hd1]; ring
  have hσ : (fun t ω ↦ deriv (fun x : ℝ ↦ c * x) (X t ω) * σ t ω) =
      fun t ω ↦ c * σ t ω := by ext t ω; rw [hd1]
  rwa [hμ, hσ] at hcomp

/-- Product rule for a deterministic $C^1$ factor $g(t)$ multiplying an `IsItoProcess` $X_t$,
derived via polarization on $(g + X)^2 - (g - X)^2$. -/
theorem isItoProcess_det_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W X μ σ : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hX : IsItoProcess ℱ W P X μ σ)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    IsItoProcess ℱ W P (fun t ω ↦ g (t : ℝ) * X t ω)
      (fun t ω ↦ deriv g (t : ℝ) * X t ω + g (t : ℝ) * μ t ω)
      (fun t ω ↦ g (t : ℝ) * σ t ω) := by
  let G : ℝ≥0 → Ω → ℝ := fun t _ ↦ g (t : ℝ)
  let G' : ℝ≥0 → Ω → ℝ := fun t _ ↦ deriv g (t : ℝ)
  have hG : IsItoProcess ℱ W P G G' 0 :=
    isItoProcess_det_contDiff hX.isFilteredPreBrownian hX.ae_continuous_W hg
  have hnegX := isItoProcess_const_mul hX (-1)
  have hsum := hG.add hX
  have hdiff := hG.add hnegX
  have hsq_cd : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2) := (contDiff_id (𝕜 := ℝ) (E := ℝ)).pow 2
  have hd1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x ↦ 2 * x := funext fun x ↦ by
    simp [pow_one, mul_comm]
  have hd2 : deriv (deriv (fun x : ℝ ↦ x ^ 2)) = fun _ ↦ (2 : ℝ) := by
    rw [hd1]; ext _; simp
  have h1 := isItoProcess_const_mul (hsum.comp_contDiff hsq_cd) (1 / 4)
  have h2 := isItoProcess_const_mul (hdiff.comp_contDiff hsq_cd) (-(1 / 4))
  have hpol := h1.add h2
  have hproc : (fun (t : ℝ≥0) ω ↦ (1 / 4 : ℝ) * (G + X) t ω ^ 2) +
      (fun (t : ℝ≥0) ω ↦ -(1 / 4 : ℝ) * (G + fun t ω ↦ -1 * X t ω) t ω ^ 2) =
      fun (t : ℝ≥0) ω ↦ g (t : ℝ) * X t ω := by
    ext t ω; simp only [Pi.add_apply, G]; ring
  have hdrift : (fun (t : ℝ≥0) ω ↦ (1 / 4 : ℝ) * (deriv (fun x : ℝ ↦ x ^ 2) ((G + X) t ω) *
        (G' + μ) t ω + (1 / 2) * deriv (deriv (fun x : ℝ ↦ x ^ 2)) ((G + X) t ω) *
        ((0 : ℝ≥0 → Ω → ℝ) + σ) t ω ^ 2)) +
      (fun (t : ℝ≥0) ω ↦ -(1 / 4 : ℝ) * (deriv (fun x : ℝ ↦ x ^ 2)
        ((G + fun t ω ↦ -1 * X t ω) t ω) * (G' + fun t ω ↦ -1 * μ t ω) t ω +
        (1 / 2) * deriv (deriv (fun x : ℝ ↦ x ^ 2)) ((G + fun t ω ↦ -1 * X t ω) t ω) *
        ((0 : ℝ≥0 → Ω → ℝ) + fun t ω ↦ -1 * σ t ω) t ω ^ 2)) =
      fun (t : ℝ≥0) ω ↦ deriv g (t : ℝ) * X t ω + g (t : ℝ) * μ t ω := by
    ext t ω; simp only [Pi.add_apply, Pi.zero_apply, hd2]; simp only [hd1, G, G']; ring
  have hvol : (fun (t : ℝ≥0) ω ↦ (1 / 4 : ℝ) * (deriv (fun x : ℝ ↦ x ^ 2) ((G + X) t ω) *
        ((0 : ℝ≥0 → Ω → ℝ) + σ) t ω)) +
      (fun (t : ℝ≥0) ω ↦ -(1 / 4 : ℝ) * (deriv (fun x : ℝ ↦ x ^ 2)
        ((G + fun t ω ↦ -1 * X t ω) t ω) *
        ((0 : ℝ≥0 → Ω → ℝ) + fun t ω ↦ -1 * σ t ω) t ω)) =
      fun (t : ℝ≥0) ω ↦ g (t : ℝ) * σ t ω := by
    ext t ω; simp only [Pi.add_apply, Pi.zero_apply, hd1, G]; ring
  rwa [hproc, hdrift, hvol] at hpol

/-- If a log-process `L` satisfies `IsItoProcess ℱ W P L (-(1/2) H^2) H` with `L 0 =ᵐ[P] 0`,
then `exp ∘ L` is `P`-indistinguishable from the Doléans–Dade stochastic exponential
`hW.stochasticExp H`. -/
theorem eq_stochasticExp_of_log_isItoProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W L H : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hL : IsItoProcess ℱ W P L (fun t ω ↦ -(1 / 2) * (H t ω) ^ 2) H)
    (hL0 : L 0 =ᵐ[P] 0) :
    (fun t ω ↦ Real.exp (L t ω)) ≡ᵐ[P] hL.isFilteredPreBrownian.stochasticExp H := by
  filter_upwards [hL.eq_indist, hL0] with ω hω h0 t
  rw [hω t, h0, Pi.zero_apply, zero_add, integral_const_mul,
    hL.isFilteredPreBrownian.stochasticExp_apply, itoQuadVar_apply]
  congr 1; ring

/-- Strong predictability of `girsanovDrift W H T₀` when `W` and `H` are strongly predictable. -/
theorem isStronglyPredictable_girsanovDrift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ} (hW_pred : IsStronglyPredictable ℱ W)
    (hH_pred : IsStronglyPredictable ℱ H) (T₀ : ℝ≥0) :
    IsStronglyPredictable ℱ (girsanovDrift W H T₀) := by
  have hcut : IsStronglyPredictable ℱ (fun (s : ℝ≥0) ω ↦ if s ≤ T₀ then H s ω else 0) := by
    simpa only [WithTop.coe_le_coe] using
      MeasureTheory.IsStronglyPredictable.ite_le hH_pred (isStoppingTime_const ℱ T₀)
  have hint := isStronglyPredictable_integral_Ioc hcut
  have heq : girsanovDrift W H T₀ =
      fun t ω ↦ W t ω - ∫ s in Ioc 0 t, (if s ≤ T₀ then H s ω else 0) ∂nnvolume := by
    ext t ω
    rw [girsanovDrift_apply]
    congr 1
    have hfun : (fun s : ℝ≥0 ↦ if s ≤ T₀ then H s ω else 0) =
        (Iic T₀).indicator (fun s ↦ H s ω) := by
      ext s; simp [Set.indicator_apply]
    rw [hfun, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic]
  rw [heq]
  exact hW_pred.sub hint

private lemma nonneg_mul_log_add_exp_neg_one {z : ℝ} (hz : 0 < z) :
    0 ≤ z * Real.log z + Real.exp (-1) := by
  have h1 := Real.add_one_le_exp (-1 - Real.log z)
  rw [Real.exp_sub, Real.exp_log hz] at h1
  have h2 : (-Real.log z) * z ≤ Real.exp (-1) / z * z :=
    mul_le_mul_of_nonneg_right (by linarith) hz.le
  rw [div_mul_cancel₀ _ hz.ne'] at h2
  linarith

private lemma lintegral_mul_of_martingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℝ≥0 → Ω → ℝ} {T₀ s : ℝ≥0} (hs : s ≤ T₀)
    (hZ_mart : Martingale (fun t ↦ Z (min t T₀)) ℱ P)
    (hZ_nn : ∀ t ω, 0 ≤ Z t ω) {f : Ω → ℝ} (hf_sm : StronglyMeasurable[ℱ s] f)
    (hf_nn : ∀ ω, 0 ≤ f ω) :
    ∫⁻ ω, ENNReal.ofReal (Z s ω * f ω) ∂P = ∫⁻ ω, ENNReal.ofReal (Z T₀ ω * f ω) ∂P := by
  let fn (n : ℕ) (ω : Ω) : ℝ := min (n : ℝ) (f ω)
  have hfn_sm (n : ℕ) : StronglyMeasurable[ℱ s] (fn n) :=
    (measurable_const.min hf_sm.measurable).stronglyMeasurable
  have hfn_nn (n : ℕ) (ω : Ω) : 0 ≤ fn n ω := le_min (Nat.cast_nonneg n) (hf_nn ω)
  have hfn_le (n : ℕ) (ω : Ω) : |fn n ω| ≤ n := by
    rw [abs_of_nonneg (hfn_nn n ω)]; exact min_le_left _ _
  have hZ_int : ∀ u, Integrable (Z (min u T₀)) P := fun u ↦ hZ_mart.integrable u
  have hZT_int : Integrable (Z T₀) P := by simpa only [min_self] using hZ_int T₀
  have hZs_int : Integrable (Z s) P := by simpa only [min_eq_left hs] using hZ_int s
  have hcond : P[Z T₀ | ℱ s] =ᵐ[P] Z s := by
    simpa only [min_self, min_eq_left hs] using hZ_mart.condExp_ae_eq hs
  have hint_eq (n : ℕ) : ∫ ω, Z s ω * fn n ω ∂P = ∫ ω, Z T₀ ω * fn n ω ∂P := by
    have hmul_T : Integrable (fn n * Z T₀) P :=
      (hZT_int.norm.const_mul (n : ℝ)).mono'
        (((hfn_sm n).mono (ℱ.le s)).aestronglyMeasurable.mul hZT_int.aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ by
          rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hfn_le n ω) (abs_nonneg _))
    have hpull := condExp_mul_of_stronglyMeasurable_left (hfn_sm n) hmul_T hZT_int
    calc ∫ ω, Z s ω * fn n ω ∂P
        = ∫ ω, fn n ω * Z s ω ∂P := integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
      _ = ∫ ω, P[fn n * Z T₀ | ℱ s] ω ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [hpull, hcond] with ω hp hc
          rw [hp, Pi.mul_apply, hc]
      _ = ∫ ω, (fn n * Z T₀) ω ∂P := integral_condExp (ℱ.le s)
      _ = ∫ ω, Z T₀ ω * fn n ω ∂P := integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
  have hli_eq (n : ℕ) :
      ∫⁻ ω, ENNReal.ofReal (Z s ω * fn n ω) ∂P = ∫⁻ ω, ENNReal.ofReal (Z T₀ ω * fn n ω) ∂P := by
    have hmul_s : Integrable (fun ω ↦ Z s ω * fn n ω) P :=
      (hZs_int.norm.const_mul (n : ℝ)).mono'
        (hZs_int.aestronglyMeasurable.mul ((hfn_sm n).mono (ℱ.le s)).aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hfn_le n ω) (abs_nonneg _))
    have hmul_T : Integrable (fun ω ↦ Z T₀ ω * fn n ω) P :=
      (hZT_int.norm.const_mul (n : ℝ)).mono'
        (hZT_int.aestronglyMeasurable.mul ((hfn_sm n).mono (ℱ.le s)).aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hfn_le n ω) (abs_nonneg _))
    rw [← ofReal_integral_eq_lintegral_ofReal hmul_s
          (ae_of_all _ fun ω ↦ mul_nonneg (hZ_nn s ω) (hfn_nn n ω)),
      ← ofReal_integral_eq_lintegral_ofReal hmul_T
          (ae_of_all _ fun ω ↦ mul_nonneg (hZ_nn T₀ ω) (hfn_nn n ω)),
      hint_eq n]
  have hsup (u : ℝ≥0) (hu : u ≤ T₀) :
      ∫⁻ ω, ENNReal.ofReal (Z u ω * f ω) ∂P =
        ⨆ n : ℕ, ∫⁻ ω, ENNReal.ofReal (Z u ω * fn n ω) ∂P := by
    have hZu_m : Measurable (Z u) := by
      have := (hZ_mart.stronglyAdapted u).mono (ℱ.le u)
      simpa only [min_eq_left hu] using this.measurable
    have hmono : Monotone fun n : ℕ ↦ fun ω ↦ ENNReal.ofReal (Z u ω * fn n ω) := fun i j hij ω ↦
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (min_le_min_right (f ω) (Nat.cast_le.mpr hij)) (hZ_nn u ω))
    have hpt : (fun ω ↦ ENNReal.ofReal (Z u ω * f ω)) =
        fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (Z u ω * fn n ω) := by
      ext ω
      refine le_antisymm ?_ (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (hZ_nn u ω)))
      obtain ⟨n, hn⟩ := exists_nat_ge (f ω)
      exact le_iSup_of_le n (by simp [fn, min_eq_right hn])
    rw [hpt]
    exact lintegral_iSup (f := fun n ω ↦ ENNReal.ofReal (Z u ω * fn n ω))
      (fun n ↦ (hZu_m.mul (((hfn_sm n).mono (ℱ.le s)).measurable)).ennreal_ofReal) hmono
  rw [hsup s hs, hsup T₀ le_rfl]
  exact iSup_congr hli_eq

/-- **General Girsanov relative-entropy upper bound (`ℝ≥0∞` form)**: for any locally
Brownian-integrable drift `u` whose Doléans–Dade exponential `Z = hW.stochasticExp u` is a
martingale on `[0, T₀]`, the tilted measure `Q = girsanovMeasure P Z T₀` satisfies
$D_{\mathrm{KL}}(Q \parallel P) \le \frac{1}{2} \int \mathrm{itoQuadVar}(u)_{T_0}\,\mathrm{d}Q$.
Proved via 1D Itô's formula on $z \mapsto z \log z$, energy-hitting localization, Fatou's lemma,
and Tonelli's theorem. -/
theorem klDiv_girsanovMeasure_le_half_lintegral_quadVar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W u : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hu : LocallyBrownianIntegrable ℱ P u) {T₀ : ℝ≥0}
    (hZ_mart : Martingale (fun t ↦ hW.stochasticExp u (min t T₀)) ℱ P) :
    klDiv (girsanovMeasure P (hW.stochasticExp u) T₀) P ≤
      ENNReal.ofReal (1 / 2) *
        ∫⁻ ω, ENNReal.ofReal (itoQuadVar u T₀ ω)
          ∂(girsanovMeasure P (hW.stochasticExp u) T₀) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Z : ℝ≥0 → Ω → ℝ := hW.stochasticExp u
  let Q : Measure Ω := girsanovMeasure P Z T₀
  obtain ⟨hQ_prob, hQP, -, -⟩ := hW.isFilteredPreBrownianReal_girsanovDrift hc hu hZ_mart
  have hZ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Z t ω) := hW.ae_continuous_stochasticExp hc hu
  have hZ_pred : IsStronglyPredictable ℱ Z :=
    hW.isStronglyPredictable_stochasticExp hu.isStronglyPredictable
  have hZu_loc : LocallyBrownianIntegrable ℱ P (fun t ω ↦ Z t ω * u t ω) :=
    hW.locallyBrownianIntegrable_stochasticExp_mul hc hu
  have hZ_ito : IsItoProcess ℱ W P Z 0 (fun t ω ↦ Z t ω * u t ω) := by
    refine ⟨hW, hc, hZ_pred, hZ_cont, stronglyMeasurable_const,
      .of_forall fun _ _ ↦ integrableOn_zero, hZu_loc, ?_⟩
    filter_upwards [hW.stochasticExp_eq_one_add_localItoIntegral_indist hc hu,
      hW.stochasticExp_zero_time_ae_eq hc hu] with ω hsde h0 t
    simp only [Pi.zero_apply, integral_zero, add_zero]
    change hW.stochasticExp u t ω =
      hW.stochasticExp u 0 ω + hW.localItoIntegral (fun t ω ↦ Z t ω * u t ω) t ω
    rw [h0, Pi.one_apply]
    exact hsde t
  let Φ : ℝ → ℝ := fun z ↦ z * Real.log z
  have hΦ_cd : ContDiffOn ℝ 2 Φ (Ioi 0) :=
    contDiffOn_id.mul (Real.contDiffOn_log.mono fun _ hx ↦ ne_of_gt hx)
  have hΦ_meas : Measurable Φ := measurable_id.mul Real.measurable_log
  have hΦ_d1 : ∀ z ∈ Ioi (0 : ℝ), deriv Φ z = Real.log z + 1 := fun z hz ↦ by
    have hd : HasDerivAt Φ (1 * Real.log z + z * z⁻¹) z :=
      (hasDerivAt_id z).mul (Real.hasDerivAt_log hz.ne')
    rw [hd.deriv, one_mul, mul_inv_cancel₀ hz.ne']
  have hΦ_d2 : ∀ z ∈ Ioi (0 : ℝ), deriv (deriv Φ) z = z⁻¹ := fun z hz ↦ by
    have heq : deriv Φ =ᶠ[𝓝 z] fun y ↦ Real.log y + 1 :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioi 0, isOpen_Ioi.mem_nhds hz, hΦ_d1⟩
    rw [heq.deriv_eq]
    simp [hz.ne']
  have hΦZ_ito := hZ_ito.comp_contDiffOn isOpen_Ioi hΦ_cd hΦ_meas
    (.of_forall fun ω t ↦ hW.stochasticExp_pos u t ω)
  let K : ℝ≥0 → Ω → ℝ := fun t ω ↦ deriv Φ (Z t ω) * (Z t ω * u t ω)
  have hK_loc : LocallyBrownianIntegrable ℱ P K := hΦZ_ito.locallyBrownianIntegrable_diff
  let G : ℝ≥0 → Ω → ℝ := fun t ω ↦ √(Z t ω) * u t ω
  have hG_loc : LocallyBrownianIntegrable ℱ P G := by
    have hG_pred : IsStronglyPredictable ℱ G :=
      (Real.continuous_sqrt.comp_stronglyMeasurable hZ_pred).mul hu.isStronglyPredictable
    refine ⟨hG_pred, ?_⟩
    filter_upwards [hZ_cont, hu.ae_memLp] with ω hcZ hmu T
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T)
      (Real.continuous_sqrt.comp hcZ).continuousOn
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    have hmu' : MemLp (fun s ↦ u s ω) 2 (nnvolume.restrict (Ioc 0 T)) := by
      simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hmu T
    refine (hmu'.const_mul (max C 0)).mono
      (((hG_pred.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right C 0)]
    have hCs : |√(Z s ω)| ≤ max C 0 :=
      (show |√(Z s ω)| ≤ C by
        simpa only [Real.norm_eq_abs, Function.comp_apply] using hC s ⟨zero_le, hs.2⟩).trans
        (le_max_left C 0)
    exact mul_le_mul_of_nonneg_right hCs (abs_nonneg _)
  obtain ⟨τ₁, hτ₁_loc, -, -, hτ₁_bi⟩ := hK_loc.exists_isLocalizingSequence_brownianIntegrable
  obtain ⟨τ₂, hτ₂_loc, -, -, hτ₂_bi⟩ := hG_loc.exists_isLocalizingSequence_brownianIntegrable
  let σ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ τ₁ n ω ⊓ τ₂ n ω
  have hσ_loc : IsLocalizingSequence ℱ σ P := hτ₁_loc.min hτ₂_loc
  have hσ_K (n : ℕ) : BrownianIntegrable ℱ P
      (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ σ n ω then K t ω else 0) := by
    have hsub := (hτ₁_bi n).ite_le (hτ₂_loc.isStoppingTime n)
    refine hsub.congr (MeasureTheory.IsStronglyPredictable.ite_le hK_loc.isStronglyPredictable
      (hσ_loc.isStoppingTime n)) fun _ ↦ .of_forall fun ⟨s, ω⟩ ↦ ?_
    change (if (s : WithTop ℝ≥0) ≤ τ₂ n ω then
        (if (s : WithTop ℝ≥0) ≤ τ₁ n ω then K s ω else 0) else 0) =
      if (s : WithTop ℝ≥0) ≤ τ₁ n ω ⊓ τ₂ n ω then K s ω else 0
    rw [if_congr le_inf_iff rfl rfl]
    split_ifs <;> tauto
  have hσ_G (n : ℕ) : BrownianIntegrable ℱ P
      (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ σ n ω then G t ω else 0) := by
    have hsub := (hτ₂_bi n).ite_le (hτ₁_loc.isStoppingTime n)
    refine hsub.congr (MeasureTheory.IsStronglyPredictable.ite_le hG_loc.isStronglyPredictable
      (hσ_loc.isStoppingTime n)) fun _ ↦ .of_forall fun ⟨s, ω⟩ ↦ ?_
    change (if (s : WithTop ℝ≥0) ≤ τ₁ n ω then
        (if (s : WithTop ℝ≥0) ≤ τ₂ n ω then G s ω else 0) else 0) =
      if (s : WithTop ℝ≥0) ≤ τ₁ n ω ⊓ τ₂ n ω then G s ω else 0
    rw [if_congr le_inf_iff rfl rfl]
    split_ifs <;> tauto
  have hstep_le (n : ℕ) :
      ∫⁻ ω, ENNReal.ofReal (stoppedProcess (fun t ω ↦ Φ (Z t ω)) (σ n) T₀ ω + Real.exp (-1)) ∂P ≤
        ENNReal.ofReal (Real.exp (-1)) + ENNReal.ofReal (1 / 2) *
          ∫⁻ ω, ∫⁻ s in Ioc 0 T₀, ENNReal.ofReal (Z s ω * (u s ω) ^ 2) ∂nnvolume ∂P := by
    have hstop := hΦZ_ito.stoppedProcess (hσ_loc.isStoppingTime n)
    have hK_eq := hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hK_loc
      (hσ_loc.isStoppingTime n) (hσ_K n)
    have hK_ite := hW.localItoIntegral_ite_le_indist hc hK_loc (hσ_loc.isStoppingTime n)
    have hA_int : Integrable (fun ω ↦ ∫ s in Ioc 0 T₀, (if (s : WithTop ℝ≥0) ≤ σ n ω then
        (1 / 2 : ℝ) * Z s ω * (u s ω) ^ 2 else 0) ∂nnvolume) P := by
      have hGsq := ((hσ_G n).memLp_timeMeasure T₀).integrable_sq.integral_prod_right
      refine (hGsq.const_mul (1 / 2)).congr (.of_forall fun ω ↦ ?_)
      simp only [timeMeasure_def, ← nnvolume_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      by_cases hs : (s : WithTop ℝ≥0) ≤ σ n ω
      · have hZnn : 0 ≤ Z s ω := (hW.stochasticExp_pos u s ω).le
        simp only [Function.uncurry_apply_pair, hs, ↓reduceIte, G, mul_pow, Real.sq_sqrt hZnn]; ring
      · simp only [Function.uncurry_apply_pair, hs, ↓reduceIte]; ring
    have hM_int : Integrable (hW.itoIntegral
        (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ σ n ω then K t ω else 0) T₀) P :=
      (hW.memLp_itoIntegral hc (hσ_K n) T₀).integrable one_le_two
    have hM_zero : ∫ ω, hW.itoIntegral
        (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ σ n ω then K t ω else 0) T₀ ω ∂P = 0 :=
      hW.integral_itoIntegral_eq_zero hc (hσ_K n) T₀
    have hae_eq : (fun ω ↦ stoppedProcess (fun t ω ↦ Φ (Z t ω)) (σ n) T₀ ω) =ᵐ[P]
        fun ω ↦ (∫ s in Ioc 0 T₀, (if (s : WithTop ℝ≥0) ≤ σ n ω then
            (1 / 2 : ℝ) * Z s ω * (u s ω) ^ 2 else 0) ∂nnvolume) +
          hW.itoIntegral (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ σ n ω then K t ω else 0) T₀ ω := by
      filter_upwards [hstop.eq_indist, hK_eq, hK_ite, hW.stochasticExp_zero_time_ae_eq hc hu]
        with ω hω hk1 hk2 h0
      have h1 := hω T₀
      have h0' : stoppedProcess (fun t ω ↦ Φ (Z t ω)) (σ n) 0 ω = 0 := by
        rw [stoppedProcess_eq_of_le
          (show ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ σ n ω from WithTop.coe_zero (α := ℝ≥0) ▸ bot_le)]
        change Φ (hW.stochasticExp u 0 ω) = 0
        rw [h0]; simp [Φ]
      rw [h0', zero_add, hk2 T₀, hk1 T₀] at h1
      rw [h1]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      by_cases hs : (s : WithTop ℝ≥0) ≤ σ n ω
      · simp only [hs, ↓reduceIte, Pi.zero_apply, mul_zero, zero_add]
        have hpos : Z s ω ∈ Ioi (0 : ℝ) := hW.stochasticExp_pos u s ω
        rw [hΦ_d2 (Z s ω) hpos]
        field_simp [(hW.stochasticExp_pos u s ω).ne']
      · rw [ite_eq_right hs, ite_eq_right hs]
    have hLHS_int : Integrable
        (fun ω ↦ stoppedProcess (fun t ω ↦ Φ (Z t ω)) (σ n) T₀ ω + Real.exp (-1)) P :=
      ((hA_int.add hM_int).congr hae_eq.symm).add (integrable_const _)
    have hLHS_nn : ∀ ω, 0 ≤ stoppedProcess (fun t ω ↦ Φ (Z t ω)) (σ n) T₀ ω + Real.exp (-1) := by
      intro ω
      by_cases hle : (T₀ : WithTop ℝ≥0) ≤ σ n ω
      · rw [stoppedProcess_eq_of_le hle]
        exact nonneg_mul_log_add_exp_neg_one (hW.stochasticExp_pos u T₀ ω)
      · rw [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le]
        exact nonneg_mul_log_add_exp_neg_one (hW.stochasticExp_pos u (σ n ω).untopA ω)
    have hA_nn : ∀ ω, 0 ≤ ∫ s in Ioc 0 T₀, (if (s : WithTop ℝ≥0) ≤ σ n ω then
        (1 / 2 : ℝ) * Z s ω * (u s ω) ^ 2 else 0) ∂nnvolume := fun ω ↦ integral_nonneg fun s ↦ by
      split_ifs
      · exact mul_nonneg (mul_nonneg (by positivity) (hW.stochasticExp_pos u s ω).le) (sq_nonneg _)
      · exact le_rfl
    rw [← ofReal_integral_eq_lintegral_ofReal hLHS_int (.of_forall hLHS_nn),
      integral_add ((hA_int.add hM_int).congr hae_eq.symm) (integrable_const _),
      integral_congr_ae hae_eq, integral_add hA_int hM_int, hM_zero, add_zero, integral_const,
      probReal_univ, smul_eq_mul, one_mul, add_comm,
      ENNReal.ofReal_add (Real.exp_pos _).le (integral_nonneg hA_nn)]
    gcongr
    rw [ofReal_integral_eq_lintegral_ofReal hA_int (.of_forall hA_nn),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ((hG_loc.ite_le (hσ_loc.isStoppingTime n)).ae_integrableOn_sq.mono
      fun ω hsq ↦ ?_)
    have h_int_ω : IntegrableOn (fun (s : ℝ≥0) ↦ if (s : WithTop ℝ≥0) ≤ σ n ω then
        (1 / 2 : ℝ) * Z s ω * (u s ω) ^ 2 else 0) (Ioc 0 T₀) nnvolume := by
      refine IntegrableOn.congr_fun ((hsq T₀).const_mul (1 / 2)) (fun s _ ↦ ?_) measurableSet_Ioc
      by_cases hs : (s : WithTop ℝ≥0) ≤ σ n ω
      · have hZnn : 0 ≤ Z s ω := (hW.stochasticExp_pos u s ω).le
        simp only [hs, ↓reduceIte, G, mul_pow, Real.sq_sqrt hZnn]; ring
      · simp only [hs, ↓reduceIte]; ring
    rw [ofReal_integral_eq_lintegral_ofReal h_int_ω (.of_forall fun s ↦ by
      dsimp only
      split_ifs
      · exact mul_nonneg (mul_nonneg (by positivity) (hW.stochasticExp_pos u s ω).le) (sq_nonneg _)
      · exact le_rfl), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioc fun s _ ↦ ?_
    by_cases hs : (s : WithTop ℝ≥0) ≤ σ n ω
    · rw [ite_eq_left hs, mul_assoc, ENNReal.ofReal_mul (by positivity)]
    · rw [ite_eq_right hs, ENNReal.ofReal_zero]; exact bot_le
  have hfatou :
      ∫⁻ ω, ENNReal.ofReal (Φ (Z T₀ ω) + Real.exp (-1)) ∂P ≤
        ENNReal.ofReal (Real.exp (-1)) + ENNReal.ofReal (1 / 2) *
          ∫⁻ ω, ∫⁻ s in Ioc 0 T₀, ENNReal.ofReal (Z s ω * (u s ω) ^ 2) ∂nnvolume ∂P := by
    have hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ENNReal.ofReal
        (stoppedProcess (fun t ω ↦ Φ (Z t ω)) (σ n) T₀ ω + Real.exp (-1))) atTop
        (𝓝 (ENNReal.ofReal (Φ (Z T₀ ω) + Real.exp (-1)))) := by
      filter_upwards [hσ_loc.tendsto_top] with ω htop
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top T₀))] with n hn
      rw [stoppedProcess_eq_of_le hn.le]
    have haesm (n : ℕ) : AEMeasurable (fun ω ↦ ENNReal.ofReal
        (stoppedProcess (fun t ω ↦ Φ (Z t ω)) (σ n) T₀ ω + Real.exp (-1))) P :=
      ((((hΦZ_ito.stoppedProcess (hσ_loc.isStoppingTime n)).stronglyAdapted_X T₀).mono
        (ℱ.le T₀)).measurable.add_const _).ennreal_ofReal.aemeasurable
    calc ∫⁻ ω, ENNReal.ofReal (Φ (Z T₀ ω) + Real.exp (-1)) ∂P
        = ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal
            (stoppedProcess (fun t ω ↦ Φ (Z t ω)) (σ n) T₀ ω + Real.exp (-1))) atTop ∂P :=
          lintegral_congr_ae (hlim.mono fun _ hω ↦ hω.liminf_eq.symm)
      _ ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal
            (stoppedProcess (fun t ω ↦ Φ (Z t ω)) (σ n) T₀ ω + Real.exp (-1)) ∂P) atTop :=
          lintegral_liminf_le' haesm
      _ ≤ liminf (fun _ : ℕ ↦ ENNReal.ofReal (Real.exp (-1)) + ENNReal.ofReal (1 / 2) *
            ∫⁻ ω, ∫⁻ s in Ioc 0 T₀, ENNReal.ofReal (Z s ω * (u s ω) ^ 2) ∂nnvolume ∂P) atTop :=
          liminf_le_liminf (.of_forall hstep_le)
      _ = ENNReal.ofReal (Real.exp (-1)) + ENNReal.ofReal (1 / 2) *
            ∫⁻ ω, ∫⁻ s in Ioc 0 T₀, ENNReal.ofReal (Z s ω * (u s ω) ^ 2) ∂nnvolume ∂P :=
          liminf_const _
  have htonelli :
      (∫⁻ ω, ∫⁻ s in Ioc 0 T₀, ENNReal.ofReal (Z s ω * (u s ω) ^ 2) ∂nnvolume ∂P) =
        ∫⁻ ω, ENNReal.ofReal (itoQuadVar u T₀ ω) ∂Q := by
    have hF_meas : Measurable (fun p : ℝ≥0 × Ω ↦ ENNReal.ofReal (Z p.1 p.2 * (u p.1 p.2) ^ 2)) :=
      (((hZ_pred.mono ℱ.predictable_le_prod).measurable).mul
        (((hu.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable).pow_const
          2)).ennreal_ofReal
    have hZT_meas : Measurable (Z T₀) :=
      ((hZ_pred.stronglyAdapted T₀).mono (ℱ.le T₀)).measurable
    have hF2_meas : Measurable (fun p : ℝ≥0 × Ω ↦ ENNReal.ofReal (Z T₀ p.2 * (u p.1 p.2) ^ 2)) :=
      ((hZT_meas.comp measurable_snd).mul
        (((hu.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable).pow_const
          2)).ennreal_ofReal
    have h1 := lintegral_prod_symm (μ := nnvolume.restrict (Ioc 0 T₀)) (ν := P)
      (fun p : ℝ≥0 × Ω ↦ ENNReal.ofReal (Z p.1 p.2 * (u p.1 p.2) ^ 2)) hF_meas.aemeasurable
    have h2 := lintegral_prod_symm (μ := nnvolume.restrict (Ioc 0 T₀)) (ν := P)
      (fun p : ℝ≥0 × Ω ↦ ENNReal.ofReal (Z T₀ p.2 * (u p.1 p.2) ^ 2)) hF2_meas.aemeasurable
    have hswap : (∫⁻ s in Ioc 0 T₀, ∫⁻ ω, ENNReal.ofReal (Z s ω * (u s ω) ^ 2) ∂P ∂nnvolume) =
        ∫⁻ s in Ioc 0 T₀, ∫⁻ ω, ENNReal.ofReal (Z T₀ ω * (u s ω) ^ 2) ∂P ∂nnvolume :=
      setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦
        lintegral_mul_of_martingale hs.2 hZ_mart (fun t ω ↦ (hW.stochasticExp_pos u t ω).le)
          ((hu.isStronglyPredictable.stronglyAdapted s).pow 2) (fun ω ↦ sq_nonneg (u s ω))
    have hQ_eq : (∫⁻ ω, ∫⁻ s in Ioc 0 T₀, ENNReal.ofReal (Z T₀ ω * (u s ω) ^ 2) ∂nnvolume ∂P) =
        ∫⁻ ω, ENNReal.ofReal (itoQuadVar u T₀ ω) ∂Q := by
      have hqv_meas : Measurable (fun ω ↦ ENNReal.ofReal (itoQuadVar u T₀ ω)) :=
        (((isStronglyPredictable_itoQuadVar hu.isStronglyPredictable).stronglyAdapted T₀).mono
          (ℱ.le T₀)).measurable.ennreal_ofReal
      dsimp only [Q]
      rw [girsanovMeasure_def,
        lintegral_withDensity_eq_lintegral_mul P hZT_meas.ennreal_ofReal hqv_meas]
      refine lintegral_congr_ae (hu.ae_integrableOn_sq.mono fun ω hsq ↦ ?_)
      have hZnn : 0 ≤ Z T₀ ω := (hW.stochasticExp_pos u T₀ ω).le
      simp_rw [ENNReal.ofReal_mul hZnn]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      dsimp only
      rw [itoQuadVar_apply, ← ofReal_integral_eq_lintegral_ofReal (hsq T₀)
        (.of_forall fun _ ↦ sq_nonneg _)]
    calc ∫⁻ ω, ∫⁻ s in Ioc 0 T₀, ENNReal.ofReal (Z s ω * (u s ω) ^ 2) ∂nnvolume ∂P
        = ∫⁻ p, ENNReal.ofReal (Z p.1 p.2 * (u p.1 p.2) ^ 2)
            ∂((nnvolume.restrict (Ioc 0 T₀)).prod P) := h1.symm
      _ = ∫⁻ s in Ioc 0 T₀, ∫⁻ ω, ENNReal.ofReal (Z s ω * (u s ω) ^ 2) ∂P ∂nnvolume :=
          lintegral_prod _ hF_meas.aemeasurable
      _ = ∫⁻ s in Ioc 0 T₀, ∫⁻ ω, ENNReal.ofReal (Z T₀ ω * (u s ω) ^ 2) ∂P ∂nnvolume := hswap
      _ = ∫⁻ p, ENNReal.ofReal (Z T₀ p.2 * (u p.1 p.2) ^ 2)
            ∂((nnvolume.restrict (Ioc 0 T₀)).prod P) :=
          (lintegral_prod _ hF2_meas.aemeasurable).symm
      _ = ∫⁻ ω, ∫⁻ s in Ioc 0 T₀, ENNReal.ofReal (Z T₀ ω * (u s ω) ^ 2) ∂nnvolume ∂P := h2
      _ = ∫⁻ ω, ENNReal.ofReal (itoQuadVar u T₀ ω) ∂Q := hQ_eq
  rw [htonelli] at hfatou
  by_cases htop : ∫⁻ ω, ENNReal.ofReal (itoQuadVar u T₀ ω) ∂Q = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
  · have hlt : ∫⁻ ω, ENNReal.ofReal (Φ (Z T₀ ω) + Real.exp (-1)) ∂P < ⊤ :=
      hfatou.trans_lt (ENNReal.add_lt_top.mpr
        ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (lt_top_iff_ne_top.mpr htop)⟩)
    have hZT_meas : Measurable (Z T₀) :=
      ((hZ_pred.stronglyAdapted T₀).mono (ℱ.le T₀)).measurable
    have hZT_int : Integrable (Z T₀) P := by simpa only [min_self] using hZ_mart.integrable T₀
    have hZT_one : ∫ ω, Z T₀ ω ∂P = 1 := by
      have h1 := hZ_mart.setIntegral_eq (zero_le (a := T₀)) MeasurableSet.univ
      simp only [setIntegral_univ, min_self, min_eq_left (zero_le (a := T₀))] at h1
      change ∫ ω, hW.stochasticExp u T₀ ω ∂P = 1
      rw [← h1, integral_congr_ae (hW.stochasticExp_zero_time_ae_eq hc hu)]
      simp [probReal_univ]
    have hΦ_add_int : Integrable (fun ω ↦ Φ (Z T₀ ω) + Real.exp (-1)) P := by
      refine ⟨((hΦ_meas.comp hZT_meas).add measurable_const).aestronglyMeasurable, ?_⟩
      rwa [hasFiniteIntegral_iff_ofReal (.of_forall fun ω ↦
        nonneg_mul_log_add_exp_neg_one (hW.stochasticExp_pos u T₀ ω))]
    have hΦ_int : Integrable (fun ω ↦ Φ (Z T₀ ω)) P :=
      (hΦ_add_int.sub (integrable_const (Real.exp (-1)))).congr (.of_forall fun ω ↦ by
        simp only [Pi.sub_apply, add_sub_cancel_right])
    have hrn : (fun ω ↦ (Q.rnDeriv P ω).toReal) =ᵐ[P] Z T₀ := by
      dsimp only [Q]; rw [girsanovMeasure_def]
      filter_upwards [Measure.rnDeriv_withDensity₀ P hZT_meas.ennreal_ofReal.aemeasurable]
        with ω hω
      rw [hω, ENNReal.toReal_ofReal (hW.stochasticExp_pos u T₀ ω).le]
    have hkl_rn : (fun ω ↦ klFun (Q.rnDeriv P ω).toReal) =ᵐ[P] fun ω ↦ klFun (Z T₀ ω) :=
      hrn.mono fun _ hω ↦ congrArg klFun hω
    have hkl_eq : (fun ω ↦ klFun (Z T₀ ω)) = fun ω ↦ Φ (Z T₀ ω) + 1 - Z T₀ ω := by
      ext ω; rw [klFun_apply]
    have hkl_int : Integrable (fun ω ↦ klFun (Z T₀ ω)) P := by
      rw [hkl_eq]; exact (hΦ_int.add (integrable_const 1)).sub hZT_int
    have hllr_int : Integrable (llr Q P) Q :=
      (integrable_klFun_rnDeriv_iff hQP).mp (hkl_int.congr hkl_rn.symm)
    have hint_kl : ∫ ω, klFun (Z T₀ ω) ∂P = ∫ ω, Φ (Z T₀ ω) ∂P := by
      rw [hkl_eq]
      have hsub := integral_sub (hΦ_int.add (integrable_const (1 : ℝ))) hZT_int
      have hadd := integral_add hΦ_int (integrable_const (1 : ℝ))
      dsimp only [Pi.sub_apply, Pi.add_apply] at hsub hadd
      rw [hsub, hadd, integral_const, probReal_univ, smul_eq_mul, one_mul, hZT_one,
        add_sub_cancel_right]
    have hint_Φ_nn : 0 ≤ ∫ ω, Φ (Z T₀ ω) ∂P := by
      rw [← hint_kl]
      exact integral_nonneg fun ω ↦ klFun_nonneg (hW.stochasticExp_pos u T₀ ω).le
    have hkl_val : klDiv Q P = ENNReal.ofReal (∫ ω, Φ (Z T₀ ω) ∂P) := by
      rw [klDiv_eq_integral_klFun, ite_eq_left ⟨hQP, hllr_int⟩, integral_congr_ae hkl_rn, hint_kl]
    rw [← ofReal_integral_eq_lintegral_ofReal hΦ_add_int (.of_forall fun ω ↦
        nonneg_mul_log_add_exp_neg_one (hW.stochasticExp_pos u T₀ ω)),
      integral_add hΦ_int (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
      one_mul, ENNReal.ofReal_add hint_Φ_nn (Real.exp_pos _).le,
      add_comm (ENNReal.ofReal (Real.exp (-1)))] at hfatou
    rw [hkl_val]
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hfatou

/-- **General Girsanov relative-entropy upper bound (finite-energy real-integral form)**: if the
control `u` has finite expected quadratic energy $\mathbb{E}_Q[\int_0^{T_0} u_s^2\,\mathrm{d}s] <
\infty$, then $D_{\mathrm{KL}}(Q \parallel P) < \infty$ and
$D_{\mathrm{KL}}(Q \parallel P) \le \mathrm{ofReal}(\frac{1}{2}\mathbb{E}_Q[\int_0^{T_0} u_s^2\,
\mathrm{d}s])$. -/
theorem klDiv_girsanovMeasure_le_half_integral_quadVar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W u : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hu : LocallyBrownianIntegrable ℱ P u) {T₀ : ℝ≥0}
    (hZ_mart : Martingale (fun t ↦ hW.stochasticExp u (min t T₀)) ℱ P)
    (hE_int : Integrable (itoQuadVar u T₀) (girsanovMeasure P (hW.stochasticExp u) T₀)) :
    klDiv (girsanovMeasure P (hW.stochasticExp u) T₀) P ≠ ⊤ ∧
      klDiv (girsanovMeasure P (hW.stochasticExp u) T₀) P ≤
        ENNReal.ofReal ((1 / 2) * ∫ ω, itoQuadVar u T₀ ω
          ∂(girsanovMeasure P (hW.stochasticExp u) T₀)) := by
  have hle := klDiv_girsanovMeasure_le_half_lintegral_quadVar hW hc hu hZ_mart
  have hqv_nn : ∀ ω, 0 ≤ itoQuadVar u T₀ ω := fun ω ↦ by
    rw [itoQuadVar_apply]; exact integral_nonneg fun _ ↦ sq_nonneg _
  rw [← ofReal_integral_eq_lintegral_ofReal hE_int (.of_forall hqv_nn),
    ← ENNReal.ofReal_mul (by positivity)] at hle
  exact ⟨(hle.trans_lt ENNReal.ofReal_lt_top).ne, hle⟩

end ItoAndGirsanovEntropy

end Papers.arxiv_2301_09225

end
