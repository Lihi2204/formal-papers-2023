module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parikshit Hegde, Gustavo de Veciana, Aryan
   Mokhtari, "Network Adaptive Federated Learning: Congestion and Lossy Compression",
   arXiv:2301.04430 (v1), https://arxiv.org/abs/2301.04430. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Compression.Unbiased
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2301_04430.Model
public import Papers.arxiv_2301_04430.NACFLAndQSGD

import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration

/-!
# FedCOM-V Assumptions, Single-Round Product Dynamics, and Round Variance / Drift Lemmas

Standing optimization assumptions, concrete QSGD compressor-family compatibility, explicit
product-measure single-round FedCOM-V updates, square-integrability, and the client martingale
variance, local-drift, and server compressed-aggregation bounds of `arXiv:2301.04430v1` under
standard Lean axioms.

## Main declarations

- **Standing optimization assumptions and QSGD compatibility**: `SmoothLowerBoundedAssump`,
  `UnbiasedBoundedVarSGOracle`, `AdaptiveCompressorFamily`,
  `stronglyMeasurable_uncurry_qsgdQuantizer`, `adaptiveQsgdBits`, `adaptiveQsgdQuantizer`,
  `adaptiveCompressorFamily_adaptiveQsgdQuantizer`.
- **FedCOM-V single-round product dynamics and `L^2` regularity**: `fedcomRoundMeasure`,
  `fedcomLocalStep`, `fedcomLocalModel`, `fedcomTrueStepGrad`, `fedcomStochStepGrad`,
  `fedcomClientPreComp`, `fedcomClientTrueSum`, `fedcomClientComp`, `fedcomServerUncomp`,
  `fedcomServerTrue`, `fedcomServerComp`, `fedcomNextModel`,
  `sub_fedcomLocalModel_eq_smul_sum`, `div_sub_fedcomLocalModel_last_eq_clientPreComp`,
  `stronglyMeasurable_and_memLp_fedcomLocalModel`,
  `stronglyMeasurable_and_memLp_fedcomStochStepGrad`,
  `stronglyMeasurable_and_memLp_fedcomServerComp_prod`,
  `stronglyMeasurable_and_memLp_fedcomNextModel_prod`,
  `stronglyMeasurable_and_memLp_fedcomServerComp`,
  `stronglyMeasurable_and_memLp_fedcomNextModel`.
- **Client variance, local-drift, and server aggregation lemmas**:
  `fedcom_client_stoch_sub_true_sq_le`, `fedcom_local_drift_sq_le`, `fedcom_serverComp_norm_sq_le`,
  `fedcom_neg_inner_grad_serverComp_le`.
- **Measure-theoretic integration helpers**: `integral_comp_measurePreserving`,
  `integral_inner_const_left`.

## Source correspondence

- `sec:flaq`, `algo:fedcom`, `ass:L-smooth`, `ass:sg_variance`, `ass:quantization`,
  `eq:avg_norm_variance` (`main.tex` L1014–1061): `SmoothLowerBoundedAssump`,
  `UnbiasedBoundedVarSGOracle`, `AdaptiveCompressorFamily`, `fedcomRoundMeasure`,
  `fedcomLocalModel`, `fedcomClientPreComp`, `fedcomClientComp`, `fedcomServerComp`,
  `fedcomNextModel`.
- `app:fedcom_proof`, `lm:var_g_n`, `lm:fedcom_1`, `lm:fedcom_2`, `lm:fedcom_3`
  (`main.tex` L2210–2440): `fedcom_client_stoch_sub_true_sq_le`, `fedcom_serverComp_norm_sq_le`,
  `fedcom_neg_inner_grad_serverComp_le`, `fedcom_local_drift_sq_le`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2301_04430

open Finset Filter MeasureTheory Matrix ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology RealInnerProductSpace

/-! ### 1. Smoothness, Stochastic Gradient Oracle, and Adaptive Compressor Family -/

/-- Smoothness and lower-boundedness assumption on objective `f` with gradient `grad_f`. -/
structure SmoothLowerBoundedAssump {d : ℕ} (L f_star : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- Strictly positive Lipschitz constant `L` of `grad_f`. -/
  hL_pos : 0 < L
  /-- Coordinate-free `L`-smoothness of `f` with gradient `grad_f`. -/
  smooth : TauCeti.HasLipschitzGrad L f grad_f
  /-- Uniform lower bound `f_star ≤ f w` across all `w`. -/
  lower_bound : ∀ w, f_star ≤ f w

/-- Characterization of `SmoothLowerBoundedAssump` as positivity, smoothness, and lower bound. -/
@[simp, grind =] theorem smoothLowerBoundedAssump_iff {d : ℕ} {L f_star : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    SmoothLowerBoundedAssump L f_star f grad_f ↔
      0 < L ∧ TauCeti.HasLipschitzGrad L f grad_f ∧ ∀ w, f_star ≤ f w :=
  ⟨fun h ↦ ⟨h.hL_pos, h.smooth, h.lower_bound⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

namespace SmoothLowerBoundedAssump
variable {d : ℕ} {L f_star : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Linear growth bound `‖grad_f w‖ ≤ ‖grad_f 0‖ + L * ‖w‖` for an `L`-smooth objective. -/
theorem norm_grad_le (hs : SmoothLowerBoundedAssump L f_star f grad_f)
    (w : EuclideanSpace ℝ (Fin d)) : ‖grad_f w‖ ≤ ‖grad_f 0‖ + L * ‖w‖ := by
  have hlip := hs.smooth.lipschitz w 0; rw [sub_zero] at hlip
  linarith [norm_sub_norm_le (grad_f w) (grad_f 0)]

/-- Squared-norm growth bound `‖grad_f w‖^2 ≤ 2 * ‖grad_f 0‖^2 + 2 * L^2 * ‖w‖^2`. -/
theorem norm_grad_sq_le (hs : SmoothLowerBoundedAssump L f_star f grad_f)
    (w : EuclideanSpace ℝ (Fin d)) : ‖grad_f w‖ ^ 2 ≤ 2 * ‖grad_f 0‖ ^ 2 + 2 * L ^ 2 * ‖w‖ ^ 2 := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (hs.norm_grad_le w) 2
  nlinarith [sq_nonneg (‖grad_f 0‖ - L * ‖w‖)]

/-- Evaluating `grad_f` along an `L^2(P)` random vector preserves `L^2(P)` membership. -/
theorem memLp_grad_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (hs : SmoothLowerBoundedAssump L f_star f grad_f)
    {W : Ω → EuclideanSpace ℝ (Fin d)} (hW : MemLp W 2 P) :
    MemLp (fun ω ↦ grad_f (W ω)) 2 P := by
  have hae := hs.smooth.continuous_grad.comp_aestronglyMeasurable hW.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hae).mpr ?_
  have hW_sq := (memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).mp hW
  have hdom : Integrable (fun ω ↦ 2 * ‖grad_f 0‖ ^ 2 + 2 * L ^ 2 * ‖W ω‖ ^ 2) P :=
    (integrable_const _).add (hW_sq.const_mul (2 * L ^ 2))
  refine hdom.mono' (hae.norm.pow 2) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hs.norm_grad_sq_le (W ω)

/-- Evaluating `f` along an `L^2(P)` random vector is Bochner integrable on any finite measure
space. -/
theorem integrable_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (hs : SmoothLowerBoundedAssump L f_star f grad_f)
    {W : Ω → EuclideanSpace ℝ (Fin d)} (hW : MemLp W 2 P) :
    Integrable (fun ω ↦ f (W ω)) P := by
  have hae := hs.smooth.continuous.comp_aestronglyMeasurable hW.aestronglyMeasurable
  have hW_sq := (memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).mp hW
  set C₀ : ℝ := max (|f_star|) (|f 0| + ‖grad_f 0‖ ^ 2 / 2)
  set C₁ : ℝ := (L + 1) / 2
  have hdom : Integrable (fun ω ↦ C₀ + C₁ * ‖W ω‖ ^ 2) P :=
    (integrable_const C₀).add (hW_sq.const_mul C₁)
  refine hdom.mono' hae (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  have h1 : |f_star| ≤ C₀ := le_max_left _ _
  have h2 : 0 ≤ C₁ * ‖W ω‖ ^ 2 := mul_nonneg (by dsimp [C₁]; linarith [hs.hL_pos]) (sq_nonneg _)
  have hup := hs.smooth.apply_le_add_inner_add_div_norm_sq 0 (W ω); rw [sub_zero] at hup
  have hin : ⟪grad_f 0, W ω⟫ ≤ ‖grad_f 0‖ ^ 2 / 2 + ‖W ω‖ ^ 2 / 2 := by
    nlinarith [real_inner_le_norm (grad_f 0) (W ω), sq_nonneg (‖grad_f 0‖ - ‖W ω‖)]
  have h3 : |f 0| + ‖grad_f 0‖ ^ 2 / 2 ≤ C₀ := le_max_right _ _
  exact ⟨by linarith [hs.lower_bound (W ω), neg_abs_le f_star],
    by dsimp only [C₁]; linarith [le_abs_self (f 0)]⟩
end SmoothLowerBoundedAssump

/-- Unbiased bounded-variance stochastic gradient oracle `sg` on `(Z, μ_Z)`. -/
structure UnbiasedBoundedVarSGOracle {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    (μ_Z : Measure Z) (grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ) (sg : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- Nonnegative standard-deviation bound `σ`. -/
  hσ_nonneg : 0 ≤ σ
  /-- Joint strong measurability of `(z, w) ↦ sg z w`. -/
  meas : StronglyMeasurable (Function.uncurry sg)
  /-- Square-integrability of `z ↦ sg z w` for each model `w`. -/
  memLp : ∀ w, MemLp (fun z ↦ sg z w) 2 μ_Z
  /-- Unbiasedness `∫ z, sg z w ∂μ_Z = grad_f w`. -/
  unbiased : ∀ w, ∫ z, sg z w ∂μ_Z = grad_f w
  /-- Variance bound `∫ z, ‖sg z w - grad_f w‖^2 ∂μ_Z ≤ σ^2`. -/
  var_le : ∀ w, ∫ z, ‖sg z w - grad_f w‖ ^ 2 ∂μ_Z ≤ σ ^ 2

/-- Characterization of `UnbiasedBoundedVarSGOracle` via its five constituent conditions. -/
@[simp, grind =] theorem unbiasedBoundedVarSGOracle_iff {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {μ_Z : Measure Z} {grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ} {sg : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    UnbiasedBoundedVarSGOracle μ_Z grad_f σ sg ↔
      0 ≤ σ ∧ StronglyMeasurable (Function.uncurry sg) ∧
        (∀ w, MemLp (fun z ↦ sg z w) 2 μ_Z) ∧ (∀ w, ∫ z, sg z w ∂μ_Z = grad_f w) ∧
        (∀ w, ∫ z, ‖sg z w - grad_f w‖ ^ 2 ∂μ_Z ≤ σ ^ 2) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

namespace UnbiasedBoundedVarSGOracle
variable {d : ℕ} {Z : Type*} [MeasurableSpace Z] {μ_Z : Measure Z}
  {grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
  {sg : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Pointwise square-integrable stochastic gradient error `z ↦ sg z w - grad_f w`. -/
theorem memLp_sub [IsFiniteMeasure μ_Z] (hsg : UnbiasedBoundedVarSGOracle μ_Z grad_f σ sg)
    (w : EuclideanSpace ℝ (Fin d)) : MemLp (fun z ↦ sg z w - grad_f w) 2 μ_Z :=
  (hsg.memLp w).sub (memLp_const _)

/-- On a probability space, the stochastic gradient error has zero mean. -/
theorem integral_sub_eq_zero [IsProbabilityMeasure μ_Z]
    (hsg : UnbiasedBoundedVarSGOracle μ_Z grad_f σ sg) (w : EuclideanSpace ℝ (Fin d)) :
    ∫ z, (sg z w - grad_f w) ∂μ_Z = 0 := by
  rw [integral_sub ((hsg.memLp w).integrable one_le_two) (integrable_const _), hsg.unbiased w,
    integral_const, probReal_univ, one_smul, sub_self]

/-- Second-moment upper bound `∫ z, ‖sg z w‖^2 ∂μ_Z ≤ 2 * ‖grad_f w‖^2 + 2 * σ^2`. -/
theorem integral_norm_sq_le [IsProbabilityMeasure μ_Z]
    (hsg : UnbiasedBoundedVarSGOracle μ_Z grad_f σ sg) (w : EuclideanSpace ℝ (Fin d)) :
    ∫ z, ‖sg z w‖ ^ 2 ∂μ_Z ≤ 2 * ‖grad_f w‖ ^ 2 + 2 * σ ^ 2 := by
  have hint_sg := (memLp_two_iff_integrable_sq_norm (hsg.memLp w).aestronglyMeasurable).mp
    (hsg.memLp w)
  have hsub := hsg.memLp_sub w
  have hint_err := (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub
  have hmono := integral_mono hint_sg
    (g := fun z ↦ 2 * ‖grad_f w‖ ^ 2 + 2 * ‖sg z w - grad_f w‖ ^ 2)
    ((integrable_const _).add (hint_err.const_mul 2)) fun z ↦ by
      have htri := norm_add_le (grad_f w) (sg z w - grad_f w); rw [add_sub_cancel] at htri
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
        sq_nonneg (‖grad_f w‖ - ‖sg z w - grad_f w‖)]
  rw [integral_add (integrable_const _) (hint_err.const_mul 2), integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_const_mul] at hmono
  linarith [hsg.var_le w]

/-- Product-space `L^2`-lifting of `(ω, z) ↦ sg z (W ω)` on `P₀.prod μ_Z` for an `L^2(P₀)` random
model `W`. -/
theorem memLp_prod_comp {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure μ_Z] {L f_star : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hs : SmoothLowerBoundedAssump L f_star f grad_f)
    (hsg : UnbiasedBoundedVarSGOracle μ_Z grad_f σ sg)
    {W : Ω₀ → EuclideanSpace ℝ (Fin d)} (hW_meas : StronglyMeasurable W) (hW : MemLp W 2 P₀) :
    MemLp (fun p : Ω₀ × Z ↦ sg p.2 (W p.1)) 2 (P₀.prod μ_Z) := by
  have hsm : StronglyMeasurable (fun p : Ω₀ × Z ↦ sg p.2 (W p.1)) :=
    hsg.meas.comp_measurable (measurable_snd.prodMk (hW_meas.measurable.comp measurable_fst))
  refine (memLp_two_iff_integrable_sq_norm hsm.aestronglyMeasurable).mpr ?_
  have hsq_ae : AEStronglyMeasurable (fun p : Ω₀ × Z ↦ ‖sg p.2 (W p.1)‖ ^ 2) (P₀.prod μ_Z) :=
    hsm.aestronglyMeasurable.norm.pow 2
  refine (integrable_prod_iff hsq_ae).mpr ⟨ae_of_all _ fun ω ↦
    (memLp_two_iff_integrable_sq_norm (hsg.memLp (W ω)).aestronglyMeasurable).mp (hsg.memLp (W ω)),
    ?_⟩
  have hg := hs.memLp_grad_comp hW
  have hg_sq := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hdom : Integrable (fun ω ↦ 2 * ‖grad_f (W ω)‖ ^ 2 + 2 * σ ^ 2) P₀ :=
    (hg_sq.const_mul 2).add (integrable_const _)
  refine hdom.mono' hsq_ae.norm.integral_prod_right' (ae_of_all _ fun ω ↦ ?_)
  simp_rw [Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact hsg.integral_norm_sq_le (W ω)
end UnbiasedBoundedVarSGOracle

/-- Adaptive family of unbiased variance-bounded compressors indexed by `q ∈ [0, q_max]`. -/
structure AdaptiveCompressorFamily {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (μ_Ξ : Measure Ξ) (q_max : ℝ)
    (quant : Ξ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- Joint strong measurability of `(ξ, x) ↦ quant ξ q x` for each `q ∈ [0, q_max]`. -/
  meas : ∀ q ∈ Set.Icc 0 q_max, StronglyMeasurable (Function.uncurry fun ξ x ↦ quant ξ q x)
  /-- Unbiased `q`-compressor property of `quant · q ·` for each `q ∈ [0, q_max]`. -/
  unbiased : ∀ q ∈ Set.Icc 0 q_max,
    Optimization.IsUnbiasedCompressor (fun ξ x ↦ quant ξ q x) μ_Ξ q

/-- Characterization of `AdaptiveCompressorFamily` via measurability and unbiasedness. -/
@[simp, grind =] theorem adaptiveCompressorFamily_iff {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {μ_Ξ : Measure Ξ} {q_max : ℝ}
    {quant : Ξ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    AdaptiveCompressorFamily μ_Ξ q_max quant ↔
      (∀ q ∈ Set.Icc 0 q_max, StronglyMeasurable (Function.uncurry fun ξ x ↦ quant ξ q x)) ∧
        (∀ q ∈ Set.Icc 0 q_max,
          Optimization.IsUnbiasedCompressor (fun ξ x ↦ quant ξ q x) μ_Ξ q) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Joint strong measurability of `(ξ, x) ↦ qsgdQuantizer b ξ x`. -/
theorem stronglyMeasurable_uncurry_qsgdQuantizer {d : ℕ} (b : ℕ) :
    StronglyMeasurable (Function.uncurry (qsgdQuantizer (d := d) b)) := by
  refine Measurable.stronglyMeasurable ?_
  have htoLp := (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
  have hofLp := PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)
  refine htoLp.comp (measurable_pi_iff.mpr fun i ↦ ?_)
  set M : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ ‖(WithLp.ofLp p.2 : Fin d → ℝ)‖
  set val : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ p.2 i
  set u : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ p.1 i
  have hM : Measurable M := (continuous_norm.comp (hofLp.comp continuous_snd)).measurable
  have hval : Measurable val := ((continuous_apply i).comp (hofLp.comp continuous_snd)).measurable
  have hu : Measurable u := (measurable_pi_apply i).comp measurable_fst
  set s : ℝ := (qsgdLevels b : ℝ)
  set t : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ (|val p| / M p) * s
  have ht : Measurable t := ((continuous_abs.measurable.comp hval).div hM).mul measurable_const
  have hfloor : Measurable (fun x : ℝ ↦ ⌊x⌋₊) := measurable_to_countable' fun k ↦ by
    rcases k with _ | n
    · rw [show (fun x : ℝ ↦ ⌊x⌋₊) ⁻¹' {0} = Set.Iio 1 from Set.ext fun _ ↦ Nat.floor_eq_zero]
      exact measurableSet_Iio
    · rw [show (fun x : ℝ ↦ ⌊x⌋₊) ⁻¹' {n + 1} = Set.Ico ((n + 1 : ℕ) : ℝ) (((n + 1 : ℕ) : ℝ) + 1)
          from Set.ext fun x ↦ ⟨fun hx ↦ Nat.floor_eq_iff (by
            by_contra! hneg; simp [Nat.floor_of_nonpos hneg.le] at hx) |>.mp hx,
            fun hx ↦ (Nat.floor_eq_iff (le_trans (by positivity) hx.1)).mpr hx⟩]
      exact measurableSet_Ico
  set l : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ ((⌊t p⌋₊ : ℕ) : ℝ)
  have hl : Measurable l := measurable_from_nat.comp (hfloor.comp ht)
  set lev : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ if u p < t p - l p then (l p + 1) / s else l p / s
  have hlev : Measurable lev := Measurable.ite (measurableSet_lt hu (ht.sub hl))
    ((hl.add measurable_const).div measurable_const) (hl.div measurable_const)
  exact Measurable.ite (measurableSet_le hM measurable_const) measurable_const
    (hM.mul (Measurable.ite (measurableSet_le measurable_const hval) hlev hlev.neg))

/-- Bit-allocation schedule `max 1 (Nat.clog 2 (⌈√(d / q)⌉₊ + 2))` achieving QSGD normalized
variance at most `q > 0`. -/
def adaptiveQsgdBits (d : ℕ) (q : ℝ) : ℕ :=
  max 1 (Nat.clog 2 (⌈Real.sqrt ((d : ℝ) / q)⌉₊ + 2))

/-- Adaptive QSGD compressor family sending uncompressed vectors at `q ≤ 0` and `adaptiveQsgdBits`
quantization for `q > 0`. -/
def adaptiveQsgdQuantizer (d : ℕ) (ξ : Fin d → ℝ) (q : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if q ≤ 0 then x else qsgdQuantizer (adaptiveQsgdBits d q) ξ x

theorem adaptiveQsgdQuantizer_def (d : ℕ) (ξ : Fin d → ℝ) (q : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    adaptiveQsgdQuantizer d ξ q x =
      if q ≤ 0 then x else qsgdQuantizer (adaptiveQsgdBits d q) ξ x := rfl

/-- Concrete compatibility of `AdaptiveCompressorFamily` with `qsgdQuantizer`: for every dimension
`d` and bound `q_max`, `adaptiveQsgdQuantizer d` on `qsgdMeasure d` is an adaptive unbiased
compressor family over `[0, q_max]`. -/
theorem adaptiveCompressorFamily_adaptiveQsgdQuantizer (d : ℕ) (q_max : ℝ) :
    AdaptiveCompressorFamily (qsgdMeasure d) q_max (adaptiveQsgdQuantizer d) := by
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · by_cases hq0 : q ≤ 0
    · rw [show (Function.uncurry fun ξ x ↦ adaptiveQsgdQuantizer d ξ q x) = Prod.snd by
        ext p i; simp [Function.uncurry, adaptiveQsgdQuantizer, hq0]]
      exact continuous_snd.stronglyMeasurable
    · rw [show (Function.uncurry fun ξ x ↦ adaptiveQsgdQuantizer d ξ q x) =
          Function.uncurry (qsgdQuantizer (d := d) (adaptiveQsgdBits d q)) by
        ext p i; simp [Function.uncurry, adaptiveQsgdQuantizer, hq0]]
      exact stronglyMeasurable_uncurry_qsgdQuantizer _
  · by_cases hq0 : q ≤ 0
    · obtain rfl : q = 0 := le_antisymm hq0 hq.1
      rw [show (fun ξ x ↦ adaptiveQsgdQuantizer d ξ 0 x) = fun _ x ↦ x by
        ext ξ x; simp [adaptiveQsgdQuantizer]]
      exact Optimization.isUnbiasedCompressor_id (qsgdMeasure d)
    · have hq_pos : 0 < q := not_le.mp hq0
      set b := adaptiveQsgdBits d q
      have hb1 : 1 ≤ b := le_max_left 1 _
      have heq : (fun ξ x ↦ adaptiveQsgdQuantizer d ξ q x) = qsgdQuantizer (d := d) b := by
        ext ξ x; simp [adaptiveQsgdQuantizer, hq0, b]
      rw [heq]; refine (isUnbiasedCompressor_qsgdQuantizer (d := d) hb1).mono ?_
      set K := ⌈Real.sqrt ((d : ℝ) / q)⌉₊
      have hpow : K + 2 ≤ 2 ^ b := (Nat.le_pow_clog one_lt_two (K + 2)).trans
        (Nat.pow_le_pow_right (by decide) (le_max_right 1 _))
      have hlev_nat : K + 1 ≤ qsgdLevels b := by rw [qsgdLevels_def]; omega
      have hs_pos : 0 < (qsgdLevels b : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsqrt_le : Real.sqrt ((d : ℝ) / q) ≤ (qsgdLevels b : ℝ) :=
        (Nat.le_ceil _).trans ((Nat.cast_le.mpr (Nat.le_succ K)).trans (Nat.cast_le.mpr hlev_nat))
      have hdiv_le : (d : ℝ) / q ≤ (qsgdLevels b : ℝ) ^ 2 :=
        (Real.sq_sqrt (by positivity)).symm.trans_le
          (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2)
      rw [div_le_iff₀ (pow_pos hs_pos 2)]; linarith [(div_le_iff₀ hq_pos).mp hdiv_le]

/-! ### 2. FedCOM-V Single-Round Evolution and Square-Integrability -/

/-- Measurable equivalence splitting `Fin (k + 1)`-tuples into initial `Fin k` prefix and last
coordinate. -/
def finInitLastEquiv {k : ℕ} (α : Fin (k + 1) → Type*) [∀ i, MeasurableSpace (α i)] :
    (∀ i : Fin (k + 1), α i) ≃ᵐ (∀ i : Fin k, α i.castSucc) × α (Fin.last k) where
  toFun x := (fun i ↦ x i.castSucc, x (Fin.last k))
  invFun p := Fin.snoc p.1 p.2
  left_inv x := by ext i; cases i using Fin.lastCases <;> simp
  right_inv := fun ⟨f, x⟩ ↦ by ext i <;> simp
  measurable_toFun := (Measurable.of_eval fun i : Fin k ↦ measurable_pi_apply i.castSucc).prodMk
    (measurable_pi_apply (Fin.last k))
  measurable_invFun := Measurable.of_eval fun i : Fin (k + 1) ↦ by
    dsimp only [Equiv.coe_fn_symm_mk]
    cases i using Fin.lastCases
    · rw [show (fun c : (∀ j : Fin k, α j.castSucc) × α (Fin.last k) ↦
          Fin.snoc c.1 c.2 (Fin.last k)) = Prod.snd from funext fun c ↦ Fin.snoc_last c.2 c.1]
      exact measurable_snd
    · rename_i j
      rw [show (fun c : (∀ j : Fin k, α j.castSucc) × α (Fin.last k) ↦ Fin.snoc c.1 c.2 j.castSucc)
          = (fun f : ∀ j : Fin k, α j.castSucc ↦ f j) ∘ Prod.fst from
          funext fun c ↦ Fin.snoc_castSucc c.2 c.1 j]
      exact (measurable_pi_apply j).comp measurable_fst

/-- `finInitLastEquiv` preserves finite product measures. -/
theorem measurePreserving_finInitLastEquiv {k : ℕ} {α : Fin (k + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] (ν : ∀ i : Fin (k + 1), Measure (α i)) [∀ i, SigmaFinite (ν i)] :
    MeasurePreserving (finInitLastEquiv α) (Measure.pi ν)
      ((Measure.pi fun i : Fin k ↦ ν i.castSucc).prod (ν (Fin.last k))) := by
  let e := (finInitLastEquiv α).symm
  refine MeasurePreserving.symm e ⟨e.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  have hpre : e ⁻¹' Set.pi Set.univ s =
      (Set.pi Set.univ fun i : Fin k ↦ s i.castSucc) ×ˢ s (Fin.last k) := by
    ext ⟨f, x⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    exact ⟨fun h ↦ ⟨fun i ↦ by simpa [e, finInitLastEquiv] using h i.castSucc,
        by simpa [e, finInitLastEquiv] using h (Fin.last k)⟩,
      fun ⟨h1, h2⟩ i ↦ by
        cases i using Fin.lastCases <;>
          [simpa [e, finInitLastEquiv] using h2; simpa [e, finInitLastEquiv] using h1 _]⟩
  rw [e.measurableEmbedding.map_apply, hpre, Measure.prod_prod, Measure.pi_pi,
    Fin.prod_univ_castSucc]

/-- First projection `Prod.fst` is measure-preserving when the second factor is a probability
measure. -/
theorem measurePreserving_fst_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν] :
    MeasurePreserving Prod.fst (μ.prod ν) μ := ⟨measurable_fst, Measure.fst_prod⟩

/-- Prefix restriction to the first `k ≤ n` coordinates preserves `Measure.pi` of probability
measures. -/
theorem measurePreserving_finPrefix {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    (ν : ∀ i : Fin n, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)] {k : ℕ} (hk : k ≤ n) :
    MeasurePreserving (fun (x : ∀ i : Fin n, α i) (i : Fin k) ↦ x (Fin.castLE hk i))
      (Measure.pi ν) (Measure.pi fun i : Fin k ↦ ν (Fin.castLE hk i)) := by
  induction n with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hk; exact MeasurePreserving.id _
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · exact MeasurePreserving.id _
    · exact (ih (fun j ↦ ν j.castSucc) (Nat.le_of_lt_succ hlt)).comp
        ((measurePreserving_fst_prod _ _).comp (measurePreserving_finInitLastEquiv ν))

/-- Left unit-pairing `ω ↦ ((), ω)` is measure-preserving into `(Measure.dirac ()).prod ν`. -/
theorem measurePreserving_dirac_unit {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [SigmaFinite ν] : MeasurePreserving (fun ω ↦ ((), ω)) ν ((Measure.dirac ()).prod ν) := by
  have hm : Measurable (fun ω : α ↦ ((), ω)) := measurable_const.prodMk measurable_id
  refine ⟨hm, (Measure.prod_eq fun s t hs_m ht_m ↦ ?_).symm⟩
  rw [Measure.map_apply hm (hs_m.prod ht_m)]
  by_cases hunit : () ∈ s
  · rw [show (fun ω : α ↦ ((), ω)) ⁻¹' (s ×ˢ t) = t by ext ω; simp [hunit],
      Measure.dirac_apply' () hs_m, Set.indicator_of_mem hunit, Pi.one_apply, one_mul]
  · rw [show (fun ω : α ↦ ((), ω)) ⁻¹' (s ×ˢ t) = ∅ by ext ω; simp [hunit],
      Measure.dirac_apply' () hs_m, Set.indicator_of_notMem hunit, zero_mul, measure_empty]

/-- Product probability measure on `(Fin m → Fin τ → Z) × (Fin m → Ξ)` for one FedCOM-V round. -/
def fedcomRoundMeasure {Z Ξ : Type*} [MeasurableSpace Z] [MeasurableSpace Ξ]
    (μ_Z : Measure Z) (μ_Ξ : Measure Ξ) (m τ : ℕ) :
    Measure ((Fin m → Fin τ → Z) × (Fin m → Ξ)) :=
  (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin τ ↦ μ_Z).prod (Measure.pi fun _ : Fin m ↦ μ_Ξ)

/-- Definitional unfolding of `fedcomRoundMeasure`. -/
theorem fedcomRoundMeasure_def {Z Ξ : Type*} [MeasurableSpace Z] [MeasurableSpace Ξ]
    (μ_Z : Measure Z) (μ_Ξ : Measure Ξ) (m τ : ℕ) : fedcomRoundMeasure μ_Z μ_Ξ m τ =
      (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin τ ↦ μ_Z).prod
        (Measure.pi fun _ : Fin m ↦ μ_Ξ) := rfl

/-- `fedcomRoundMeasure` is a probability measure whenever `μ_Z` and `μ_Ξ` are probability
measures. -/
instance instIsProbabilityMeasureFedcomRoundMeasure {Z Ξ : Type*}
    [MeasurableSpace Z] [MeasurableSpace Ξ] (μ_Z : Measure Z) (μ_Ξ : Measure Ξ)
    [IsProbabilityMeasure μ_Z] [IsProbabilityMeasure μ_Ξ] (m τ : ℕ) :
    IsProbabilityMeasure (fedcomRoundMeasure μ_Z μ_Ξ m τ) := by
  rw [fedcomRoundMeasure_def]; infer_instance

section RoundDefs
variable {d m τ : ℕ} {Z Ξ : Type*}

/-- Single-client local trajectory `w_j^{k,n}` after `k ≤ τ` stochastic gradient steps. -/
def fedcomLocalStep (sg : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (w : EuclideanSpace ℝ (Fin d)) (z : Fin τ → Z) :
    ∀ k : ℕ, k ≤ τ → EuclideanSpace ℝ (Fin d)
  | 0, _ => w
  | k + 1, hk =>
    let prev := fedcomLocalStep sg η w z k (Nat.le_of_succ_le hk)
    prev - η • sg (z ⟨k, hk⟩) prev

/-- Local client model `w_j^{b,n}` for client `j : Fin m` at local step `b : Fin (τ + 1)`. -/
def fedcomLocalModel (sg : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (w : EuclideanSpace ℝ (Fin d)) (ω : (Fin m → Fin τ → Z) × (Fin m → Ξ))
    (j : Fin m) (b : Fin (τ + 1)) : EuclideanSpace ℝ (Fin d) :=
  fedcomLocalStep sg η w (ω.1 j) b.1 (Nat.le_of_lt_succ b.2)

/-- Initial local model `w_j^{0,n}` coincides with round-start global model `w`. -/
@[simp, grind =] theorem fedcomLocalModel_zero
    (sg : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (ω : (Fin m → Fin τ → Z) × (Fin m → Ξ)) (j : Fin m) :
    fedcomLocalModel sg η w ω j 0 = w := rfl

/-- One-step local SGD recurrence `w_j^{b+1,n} = w_j^{b,n} - η • sg (z_{j,b}) w_j^{b,n}`. -/
@[simp, grind =] theorem fedcomLocalModel_succ
    (sg : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (ω : (Fin m → Fin τ → Z) × (Fin m → Ξ))
    (j : Fin m) (b : Fin τ) : fedcomLocalModel sg η w ω j b.succ =
      fedcomLocalModel sg η w ω j b.castSucc -
        η • sg (ω.1 j b) (fedcomLocalModel sg η w ω j b.castSucc) := rfl

/-- True gradient `g_j^{b,n} = grad_f (w_j^{b,n})` at client `j` and local step `b : Fin τ`. -/
def fedcomTrueStepGrad (grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sg : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (ω : (Fin m → Fin τ → Z) × (Fin m → Ξ))
    (j : Fin m) (b : Fin τ) : EuclideanSpace ℝ (Fin d) :=
  grad_f (fedcomLocalModel sg η w ω j b.castSucc)

/-- Stochastic gradient `g̃_j^{b,n} = sg (z_{j,b}) (w_j^{b,n})` at client `j` and step `b`. -/
def fedcomStochStepGrad (sg : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (ω : (Fin m → Fin τ → Z) × (Fin m → Ξ))
    (j : Fin m) (b : Fin τ) : EuclideanSpace ℝ (Fin d) :=
  sg (ω.1 j b) (fedcomLocalModel sg η w ω j b.castSucc)

theorem fedcomStochStepGrad_def
    (sg : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (ω : (Fin m → Fin τ → Z) × (Fin m → Ξ))
    (j : Fin m) (b : Fin τ) :
    fedcomStochStepGrad sg η w ω j b = sg (ω.1 j b) (fedcomLocalModel sg η w ω j b.castSucc) :=
  rfl

/-- Pre-compressed cumulative stochastic gradient `g̃_j^n = ∑_{b < τ} g̃_j^{b,n}` at client `j`. -/
def fedcomClientPreComp (sg : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (ω : (Fin m → Fin τ → Z) × (Fin m → Ξ))
    (j : Fin m) : EuclideanSpace ℝ (Fin d) := ∑ b : Fin τ, fedcomStochStepGrad sg η w ω j b

theorem fedcomClientPreComp_def
    (sg : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (ω : (Fin m → Fin τ → Z) × (Fin m → Ξ)) (j : Fin m) :
    fedcomClientPreComp sg η w ω j = ∑ b : Fin τ, fedcomStochStepGrad sg η w ω j b := rfl

/-- Cumulative true gradient `g_j^n = ∑_{b < τ} g_j^{b,n}` at client `j`. -/
def fedcomClientTrueSum (grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sg : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (ω : (Fin m → Fin τ → Z) × (Fin m → Ξ))
    (j : Fin m) : EuclideanSpace ℝ (Fin d) := ∑ b : Fin τ, fedcomTrueStepGrad grad_f sg η w ω j b

/-- Compressed client message `g̃_{Q,j}^n = quant (ξ_j) (q_j) g̃_j^n` sent by client `j`. -/
def fedcomClientComp (sg : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (quant : Ξ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (q : Fin m → ℝ) (w : EuclideanSpace ℝ (Fin d)) (ω : (Fin m → Fin τ → Z) × (Fin m → Ξ))
    (j : Fin m) : EuclideanSpace ℝ (Fin d) :=
  quant (ω.2 j) (q j) (fedcomClientPreComp sg η w ω j)

theorem fedcomClientComp_def (sg : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (quant : Ξ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (q : Fin m → ℝ) (w : EuclideanSpace ℝ (Fin d)) (ω : (Fin m → Fin τ → Z) × (Fin m → Ξ))
    (j : Fin m) :
    fedcomClientComp sg quant η q w ω j = quant (ω.2 j) (q j) (fedcomClientPreComp sg η w ω j) :=
  rfl

/-- Uncompressed server average `g̃^n = (1 / m) • ∑ j, g̃_j^n`. -/
def fedcomServerUncomp (sg : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (ω : (Fin m → Fin τ → Z) × (Fin m → Ξ)) :
    EuclideanSpace ℝ (Fin d) := (1 / (m : ℝ)) • ∑ j : Fin m, fedcomClientPreComp sg η w ω j

/-- Server average of client true-gradient sums `g^n = (1 / m) • ∑ j, g_j^n`. -/
def fedcomServerTrue (grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sg : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (ω : (Fin m → Fin τ → Z) × (Fin m → Ξ)) :
    EuclideanSpace ℝ (Fin d) := (1 / (m : ℝ)) • ∑ j : Fin m, fedcomClientTrueSum grad_f sg η w ω j

/-- Compressed server aggregate `g̃_Q^n = (1 / m) • ∑ j, g̃_{Q,j}^n`. -/
def fedcomServerComp (sg : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (quant : Ξ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (q : Fin m → ℝ) (w : EuclideanSpace ℝ (Fin d)) (ω : (Fin m → Fin τ → Z) × (Fin m → Ξ)) :
    EuclideanSpace ℝ (Fin d) := (1 / (m : ℝ)) • ∑ j : Fin m, fedcomClientComp sg quant η q w ω j

theorem fedcomServerComp_def (sg : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (quant : Ξ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (q : Fin m → ℝ) (w : EuclideanSpace ℝ (Fin d)) (ω : (Fin m → Fin τ → Z) × (Fin m → Ξ)) :
    fedcomServerComp sg quant η q w ω =
      (1 / (m : ℝ)) • ∑ j : Fin m, fedcomClientComp sg quant η q w ω j := rfl

/-- Next global model `w^{n+1} = w^n - (η * γ) • g̃_Q^n` after one FedCOM-V round. -/
def fedcomNextModel (sg : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (quant : Ξ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (η γ : ℝ)
    (q : Fin m → ℝ) (w : EuclideanSpace ℝ (Fin d)) (ω : (Fin m → Fin τ → Z) × (Fin m → Ξ)) :
    EuclideanSpace ℝ (Fin d) := w - (η * γ) • fedcomServerComp sg quant η q w ω

/-- Evaluation rule for `fedcomNextModel`. -/
@[simp, grind =]
theorem fedcomNextModel_apply (sg : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (quant : Ξ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (η γ : ℝ)
    (q : Fin m → ℝ) (w : EuclideanSpace ℝ (Fin d)) (ω : (Fin m → Fin τ → Z) × (Fin m → Ξ)) :
    fedcomNextModel sg quant η γ q w ω = w - (η * γ) • fedcomServerComp sg quant η q w ω := rfl

/-- Telescoping identity for local steps: `w - w_j^{b,n} = η • ∑_{a < b} g̃_j^{a,n}`. -/
theorem sub_fedcomLocalModel_eq_smul_sum
    (sg : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (ω : (Fin m → Fin τ → Z) × (Fin m → Ξ))
    (j : Fin m) (b : Fin (τ + 1)) :
    w - fedcomLocalModel sg η w ω j b =
      η • ∑ a : Fin b.1, fedcomStochStepGrad sg η w ω j (Fin.castLE (Nat.le_of_lt_succ b.2) a) := by
  rcases b with ⟨k, hk⟩; induction k with
  | zero => simp [fedcomLocalModel, fedcomLocalStep]
  | succ k ih =>
    have hprev := ih (Nat.lt_of_succ_lt hk)
    change w - (fedcomLocalModel sg η w ω j ⟨k, Nat.lt_of_succ_lt hk⟩ -
        η • fedcomStochStepGrad sg η w ω j ⟨k, Nat.lt_of_succ_lt_succ hk⟩) =
      η • ∑ a : Fin (k + 1), fedcomStochStepGrad sg η w ω j (Fin.castLE (Nat.le_of_lt_succ hk) a)
    rw [Fin.sum_univ_castSucc, smul_add]
    dsimp only [Fin.castLE, Fin.castSucc, Fin.castAdd, Fin.last] at *; rw [← hprev]; abel

/-- Dividing total local displacement `w - w_j^{τ,n}` by `η ≠ 0` recovers `fedcomClientPreComp`. -/
theorem div_sub_fedcomLocalModel_last_eq_clientPreComp
    (sg : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {η : ℝ} (hη : η ≠ 0)
    (w : EuclideanSpace ℝ (Fin d)) (ω : (Fin m → Fin τ → Z) × (Fin m → Ξ)) (j : Fin m) :
    (1 / η) • (w - fedcomLocalModel sg η w ω j (Fin.last τ)) =
      fedcomClientPreComp sg η w ω j := by
  rw [sub_fedcomLocalModel_eq_smul_sum, smul_smul, one_div_mul_cancel hη, one_smul]; rfl
end RoundDefs

/-- Prefix-indexed local SGD iterate depending strictly on `Fin k → Z`. -/
def localPrefixModel {d : ℕ} {Z : Type*}
    (sg : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (w : EuclideanSpace ℝ (Fin d)) : ∀ k : ℕ, (Fin k → Z) → EuclideanSpace ℝ (Fin d)
  | 0, _ => w
  | k + 1, z =>
    let prev := localPrefixModel sg η w k (fun i : Fin k ↦ z i.castSucc)
    prev - η • sg (z (Fin.last k)) prev

/-- `fedcomLocalStep` factors through `localPrefixModel` on the first `k ≤ τ` batch samples. -/
theorem fedcomLocalStep_eq_localPrefixModel {d : ℕ} {Z : Type*}
    (sg : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (w : EuclideanSpace ℝ (Fin d)) {τ : ℕ} (z : Fin τ → Z) (k : ℕ) (hk : k ≤ τ) :
    fedcomLocalStep sg η w z k hk =
      localPrefixModel sg η w k (fun i : Fin k ↦ z (Fin.castLE hk i)) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [fedcomLocalStep, localPrefixModel, ih (Nat.le_of_succ_le hk)]; rfl

private lemma stronglyMeasurable_sum_apply {α β ι : Type*} [MeasurableSpace α]
    [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, StronglyMeasurable (f i)) : StronglyMeasurable (fun a ↦ ∑ i ∈ s, f i a) := by
  have heq : (fun a ↦ ∑ i ∈ s, f i a) = ∑ i ∈ s, f i := funext fun a ↦ (Finset.sum_apply a s f).symm
  rw [heq]; exact s.stronglyMeasurable_sum hf

section RoundLp
variable {d m τ : ℕ} {Z Ξ Ω₀ : Type*} [MeasurableSpace Z] [MeasurableSpace Ξ] [MeasurableSpace Ω₀]
  {μ_Z : Measure Z} {μ_Ξ : Measure Ξ} {P₀ : Measure Ω₀}
  [IsProbabilityMeasure μ_Z] [IsProbabilityMeasure μ_Ξ] [IsProbabilityMeasure P₀]
  {L f_star σ q_max : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {sg : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {quant : Ξ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Strong measurability and `L^2` membership of `localPrefixModel` on `P₀.prod μ_Z^k`. -/
theorem stronglyMeasurable_and_memLp_localPrefixModel
    (hs : SmoothLowerBoundedAssump L f_star f grad_f)
    (hsg : UnbiasedBoundedVarSGOracle μ_Z grad_f σ sg) (η : ℝ)
    {W₀ : Ω₀ → EuclideanSpace ℝ (Fin d)} (hW₀_meas : StronglyMeasurable W₀)
    (hW₀_lp : MemLp W₀ 2 P₀) (k : ℕ) :
    StronglyMeasurable (fun p : Ω₀ × (Fin k → Z) ↦ localPrefixModel sg η (W₀ p.1) k p.2) ∧
      MemLp (fun p : Ω₀ × (Fin k → Z) ↦ localPrefixModel sg η (W₀ p.1) k p.2)
        2 (P₀.prod (Measure.pi fun _ : Fin k ↦ μ_Z)) := by
  induction k with
  | zero => exact ⟨hW₀_meas.comp_measurable measurable_fst, hW₀_lp.comp_fst _⟩
  | succ k ih =>
    obtain ⟨hsm_k, hlp_k⟩ := ih
    let Pk := Measure.pi fun _ : Fin k ↦ μ_Z; let Pk1 := Measure.pi fun _ : Fin (k + 1) ↦ μ_Z
    have hassoc : MeasurePreserving (fun p : Ω₀ × (Fin (k + 1) → Z) ↦
        ((p.1, fun i ↦ p.2 i.castSucc), p.2 (Fin.last k))) (P₀.prod Pk1) ((P₀.prod Pk).prod μ_Z) :=
      (MeasureTheory.measurePreserving_prodAssoc P₀ Pk μ_Z).symm.comp
        ((MeasurePreserving.id P₀).prod (measurePreserving_finInitLastEquiv fun _ ↦ μ_Z))
    have hstep_sm : StronglyMeasurable (fun q : (Ω₀ × (Fin k → Z)) × Z ↦
        localPrefixModel sg η (W₀ q.1.1) k q.1.2 -
          η • sg q.2 (localPrefixModel sg η (W₀ q.1.1) k q.1.2)) :=
      (hsm_k.comp_measurable measurable_fst).sub ((hsg.meas.comp_measurable
        (measurable_snd.prodMk ((hsm_k.comp_measurable measurable_fst).measurable))).const_smul η)
    exact ⟨hstep_sm.comp_measurable hassoc.measurable,
      ((hlp_k.comp_fst μ_Z).sub
        ((hsg.memLp_prod_comp hs hsm_k hlp_k).const_smul η)).comp_measurePreserving hassoc⟩

/-- Strong measurability and `L^2` membership of `fedcomLocalModel` for a deterministic model. -/
theorem stronglyMeasurable_and_memLp_fedcomLocalModel
    (hs : SmoothLowerBoundedAssump L f_star f grad_f)
    (hsg : UnbiasedBoundedVarSGOracle μ_Z grad_f σ sg) (η : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (j : Fin m) (b : Fin (τ + 1)) :
    StronglyMeasurable (fun ω : (Fin m → Fin τ → Z) × (Fin m → Ξ) ↦
        fedcomLocalModel sg η w ω j b) ∧
      MemLp (fun ω : (Fin m → Fin τ → Z) × (Fin m → Ξ) ↦ fedcomLocalModel sg η w ω j b)
        2 (fedcomRoundMeasure μ_Z μ_Ξ m τ) := by
  have hk : b.1 ≤ τ := Nat.le_of_lt_succ b.2
  obtain ⟨hsm_k, hlp_k⟩ := stronglyMeasurable_and_memLp_localPrefixModel (P₀ := Measure.dirac ())
    hs hsg η (W₀ := fun _ : Unit ↦ w) stronglyMeasurable_const (memLp_const w) b.1
  let proj : (Fin m → Fin τ → Z) × (Fin m → Ξ) → Unit × (Fin b.1 → Z) :=
    fun ω ↦ ((), fun i : Fin b.1 ↦ ω.1 j (Fin.castLE hk i))
  have hmp : MeasurePreserving proj (fedcomRoundMeasure μ_Z μ_Ξ m τ)
      ((Measure.dirac ()).prod (Measure.pi fun _ : Fin b.1 ↦ μ_Z)) :=
    (measurePreserving_dirac_unit _).comp (((measurePreserving_finPrefix (fun _ : Fin τ ↦ μ_Z)
      hk).comp (measurePreserving_eval (fun _ : Fin m ↦ Measure.pi fun _ : Fin τ ↦ μ_Z) j)).comp
      (measurePreserving_fst_prod _ _))
  have heq : (fun ω : (Fin m → Fin τ → Z) × (Fin m → Ξ) ↦ fedcomLocalModel sg η w ω j b) =
      fun ω ↦ localPrefixModel sg η w b.1 (proj ω).2 :=
    funext fun ω ↦ fedcomLocalStep_eq_localPrefixModel sg η w (ω.1 j) b.1 hk
  rw [heq]; exact ⟨hsm_k.comp_measurable hmp.measurable, hlp_k.comp_measurePreserving hmp⟩

/-- Strong measurability and `L^2` membership of step stochastic gradients on `P₀.prod P_Z`. -/
theorem stronglyMeasurable_and_memLp_stochStepZ
    (hs : SmoothLowerBoundedAssump L f_star f grad_f)
    (hsg : UnbiasedBoundedVarSGOracle μ_Z grad_f σ sg) (η : ℝ)
    {W₀ : Ω₀ → EuclideanSpace ℝ (Fin d)} (hW₀_meas : StronglyMeasurable W₀)
    (hW₀_lp : MemLp W₀ 2 P₀) (j : Fin m) (b : Fin τ) :
    let P_Z := Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin τ ↦ μ_Z
    StronglyMeasurable (fun pz : Ω₀ × (Fin m → Fin τ → Z) ↦
        sg (pz.2 j b) (fedcomLocalStep sg η (W₀ pz.1) (pz.2 j) b.1 b.2.le)) ∧
      MemLp (fun pz : Ω₀ × (Fin m → Fin τ → Z) ↦
        sg (pz.2 j b) (fedcomLocalStep sg η (W₀ pz.1) (pz.2 j) b.1 b.2.le)) 2 (P₀.prod P_Z) := by
  intro P_Z; have hk : b.1 + 1 ≤ τ := b.2
  obtain ⟨hsm_b, hlp_b⟩ :=
    stronglyMeasurable_and_memLp_localPrefixModel hs hsg η hW₀_meas hW₀_lp b.1
  let Pb := Measure.pi fun _ : Fin b.1 ↦ μ_Z
  let proj : Ω₀ × (Fin m → Fin τ → Z) → (Ω₀ × (Fin b.1 → Z)) × Z :=
    fun pz ↦ ((pz.1, fun i : Fin b.1 ↦ pz.2 j (Fin.castLE b.2.le i)), pz.2 j b)
  have hproj_mp : MeasurePreserving proj (P₀.prod P_Z) ((P₀.prod Pb).prod μ_Z) :=
    ((MeasureTheory.measurePreserving_prodAssoc P₀ Pb μ_Z).symm.comp
      ((MeasurePreserving.id P₀).prod (measurePreserving_finInitLastEquiv fun _ ↦ μ_Z))).comp
      ((MeasurePreserving.id P₀).prod ((measurePreserving_finPrefix (fun _ : Fin τ ↦ μ_Z) hk).comp
        (measurePreserving_eval (fun _ : Fin m ↦ Measure.pi fun _ : Fin τ ↦ μ_Z) j)))
  have hsg_sm : StronglyMeasurable (fun q : (Ω₀ × (Fin b.1 → Z)) × Z ↦
      sg q.2 (localPrefixModel sg η (W₀ q.1.1) b.1 q.1.2)) :=
    hsg.meas.comp_measurable
      (measurable_snd.prodMk ((hsm_b.comp_measurable measurable_fst).measurable))
  have heq : (fun pz : Ω₀ × (Fin m → Fin τ → Z) ↦
        sg (pz.2 j b) (fedcomLocalStep sg η (W₀ pz.1) (pz.2 j) b.1 b.2.le)) =
      fun pz ↦ sg (proj pz).2 (localPrefixModel sg η (W₀ (proj pz).1.1) b.1 (proj pz).1.2) := by
    ext pz; simp only [fedcomLocalStep_eq_localPrefixModel sg η (W₀ pz.1) (pz.2 j) b.1 b.2.le, proj]
  rw [heq]; exact ⟨hsg_sm.comp_measurable hproj_mp.measurable,
    (hsg.memLp_prod_comp hs hsm_b hlp_b).comp_measurePreserving hproj_mp⟩

/-- Strong measurability and `L^2` membership of `fedcomStochStepGrad` for a deterministic model. -/
theorem stronglyMeasurable_and_memLp_fedcomStochStepGrad
    (hs : SmoothLowerBoundedAssump L f_star f grad_f)
    (hsg : UnbiasedBoundedVarSGOracle μ_Z grad_f σ sg) (η : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (j : Fin m) (b : Fin τ) :
    StronglyMeasurable (fun ω : (Fin m → Fin τ → Z) × (Fin m → Ξ) ↦
        fedcomStochStepGrad sg η w ω j b) ∧
      MemLp (fun ω : (Fin m → Fin τ → Z) × (Fin m → Ξ) ↦ fedcomStochStepGrad sg η w ω j b)
        2 (fedcomRoundMeasure μ_Z μ_Ξ m τ) := by
  obtain ⟨hsm, hlp⟩ := stronglyMeasurable_and_memLp_stochStepZ (P₀ := Measure.dirac ())
    hs hsg η (W₀ := fun _ : Unit ↦ w) stronglyMeasurable_const (memLp_const w) j b
  have hmp := (measurePreserving_dirac_unit _).comp (measurePreserving_fst_prod
    (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin τ ↦ μ_Z) (Measure.pi fun _ : Fin m ↦ μ_Ξ))
  exact ⟨hsm.comp_measurable hmp.measurable, hlp.comp_measurePreserving hmp⟩

/-- Strong measurability and `L^2` membership of `fedcomServerComp` on
`P₀.prod (fedcomRoundMeasure μ_Z μ_Ξ m τ)` for a random starting model `W₀`. -/
theorem stronglyMeasurable_and_memLp_fedcomServerComp_prod
    (hs : SmoothLowerBoundedAssump L f_star f grad_f)
    (hsg : UnbiasedBoundedVarSGOracle μ_Z grad_f σ sg)
    (hquant : AdaptiveCompressorFamily μ_Ξ q_max quant)
    (η : ℝ) {q : Fin m → ℝ} (hq : q ∈ CompVecSet m q_max)
    {W₀ : Ω₀ → EuclideanSpace ℝ (Fin d)} (hW₀_meas : StronglyMeasurable W₀)
    (hW₀_lp : MemLp W₀ 2 P₀) :
    StronglyMeasurable (fun p : Ω₀ × ((Fin m → Fin τ → Z) × (Fin m → Ξ)) ↦
        fedcomServerComp sg quant η q (W₀ p.1) p.2) ∧
      MemLp (fun p : Ω₀ × ((Fin m → Fin τ → Z) × (Fin m → Ξ)) ↦
        fedcomServerComp sg quant η q (W₀ p.1) p.2)
        2 (P₀.prod (fedcomRoundMeasure μ_Z μ_Ξ m τ)) := by
  let P_Z := Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin τ ↦ μ_Z
  let P_Ξ := Measure.pi fun _ : Fin m ↦ μ_Ξ
  let preZ (j : Fin m) (pz : Ω₀ × (Fin m → Fin τ → Z)) : EuclideanSpace ℝ (Fin d) :=
    ∑ b : Fin τ, sg (pz.2 j b) (fedcomLocalStep sg η (W₀ pz.1) (pz.2 j) b.1 b.2.le)
  have hpre_sm (j : Fin m) : StronglyMeasurable (preZ j) :=
    stronglyMeasurable_sum_apply _ _ fun b _ ↦
      (stronglyMeasurable_and_memLp_stochStepZ hs hsg η hW₀_meas hW₀_lp j b).1
  have hpre_lp (j : Fin m) : MemLp (preZ j) 2 (P₀.prod P_Z) :=
    memLp_finsetSum _ fun b _ ↦
      (stronglyMeasurable_and_memLp_stochStepZ hs hsg η hW₀_meas hW₀_lp j b).2
  have hassoc : MeasurePreserving MeasurableEquiv.prodAssoc.symm
      (P₀.prod (fedcomRoundMeasure μ_Z μ_Ξ m τ)) ((P₀.prod P_Z).prod P_Ξ) := by
    rw [fedcomRoundMeasure_def]; exact (MeasureTheory.measurePreserving_prodAssoc P₀ P_Z P_Ξ).symm
  have hcomp_j (j : Fin m) :
      StronglyMeasurable (fun r : (Ω₀ × (Fin m → Fin τ → Z)) × (Fin m → Ξ) ↦
        quant (r.2 j) (q j) (preZ j r.1)) ∧
      MemLp (fun r : (Ω₀ × (Fin m → Fin τ → Z)) × (Fin m → Ξ) ↦
        quant (r.2 j) (q j) (preZ j r.1)) 2 ((P₀.prod P_Z).prod P_Ξ) := by
    have hmp_j : MeasurePreserving
        (Prod.map (id : Ω₀ × (Fin m → Fin τ → Z) → _) (Function.eval j))
        ((P₀.prod P_Z).prod P_Ξ) ((P₀.prod P_Z).prod μ_Ξ) :=
      (MeasurePreserving.id _).prod (measurePreserving_eval (fun _ : Fin m ↦ μ_Ξ) j)
    let g_j : (Ω₀ × (Fin m → Fin τ → Z)) × (Fin m → Ξ) → Ξ × EuclideanSpace ℝ (Fin d) :=
      fun r ↦ (r.2 j, preZ j r.1)
    have hg_j : Measurable g_j := ((measurable_pi_apply j).comp measurable_snd).prodMk
      ((hpre_sm j).measurable.comp measurable_fst)
    exact ⟨(hquant.meas (q j) (hq j)).comp_measurable hg_j,
      ((hquant.unbiased (q j) (hq j)).memLp_prod_comp (hquant.meas (q j) (hq j))
        (hpre_lp j)).comp_measurePreserving hmp_j⟩
  have hsrv_sm : StronglyMeasurable (fun r : (Ω₀ × (Fin m → Fin τ → Z)) × (Fin m → Ξ) ↦
      (1 / (m : ℝ)) • ∑ j : Fin m, quant (r.2 j) (q j) (preZ j r.1)) :=
    (stronglyMeasurable_sum_apply _ _ fun j _ ↦ (hcomp_j j).1).const_smul (1 / (m : ℝ))
  have hsrv_lp : MemLp (fun r : (Ω₀ × (Fin m → Fin τ → Z)) × (Fin m → Ξ) ↦
      (1 / (m : ℝ)) • ∑ j : Fin m, quant (r.2 j) (q j) (preZ j r.1))
      2 ((P₀.prod P_Z).prod P_Ξ) :=
    (memLp_finsetSum _ fun j _ ↦ (hcomp_j j).2).const_smul (1 / (m : ℝ))
  have heq : (fun p : Ω₀ × ((Fin m → Fin τ → Z) × (Fin m → Ξ)) ↦
        fedcomServerComp sg quant η q (W₀ p.1) p.2) =
      (fun r : (Ω₀ × (Fin m → Fin τ → Z)) × (Fin m → Ξ) ↦
        (1 / (m : ℝ)) • ∑ j : Fin m, quant (r.2 j) (q j) (preZ j r.1)) ∘
        MeasurableEquiv.prodAssoc.symm := rfl
  rw [heq]; exact ⟨hsrv_sm.comp_measurable hassoc.measurable, hsrv_lp.comp_measurePreserving hassoc⟩

/-- Strong measurability and `L^2` membership of `fedcomNextModel` on
`P₀.prod (fedcomRoundMeasure μ_Z μ_Ξ m τ)` for a random starting model `W₀`. -/
theorem stronglyMeasurable_and_memLp_fedcomNextModel_prod
    (hs : SmoothLowerBoundedAssump L f_star f grad_f)
    (hsg : UnbiasedBoundedVarSGOracle μ_Z grad_f σ sg)
    (hquant : AdaptiveCompressorFamily μ_Ξ q_max quant)
    (η γ : ℝ) {q : Fin m → ℝ} (hq : q ∈ CompVecSet m q_max)
    {W₀ : Ω₀ → EuclideanSpace ℝ (Fin d)} (hW₀_meas : StronglyMeasurable W₀)
    (hW₀_lp : MemLp W₀ 2 P₀) :
    StronglyMeasurable (fun p : Ω₀ × ((Fin m → Fin τ → Z) × (Fin m → Ξ)) ↦
        fedcomNextModel sg quant η γ q (W₀ p.1) p.2) ∧
      MemLp (fun p : Ω₀ × ((Fin m → Fin τ → Z) × (Fin m → Ξ)) ↦
        fedcomNextModel sg quant η γ q (W₀ p.1) p.2)
        2 (P₀.prod (fedcomRoundMeasure μ_Z μ_Ξ m τ)) := by
  obtain ⟨hsrv_sm, hsrv_lp⟩ :=
    stronglyMeasurable_and_memLp_fedcomServerComp_prod hs hsg hquant η hq hW₀_meas hW₀_lp
  exact ⟨(hW₀_meas.comp_measurable measurable_fst).sub (hsrv_sm.const_smul (η * γ)),
    (hW₀_lp.comp_fst _).sub (hsrv_lp.const_smul (η * γ))⟩

/-- Strong measurability and `L^2` membership of `fedcomServerComp` for a deterministic model. -/
theorem stronglyMeasurable_and_memLp_fedcomServerComp
    (hs : SmoothLowerBoundedAssump L f_star f grad_f)
    (hsg : UnbiasedBoundedVarSGOracle μ_Z grad_f σ sg)
    (hquant : AdaptiveCompressorFamily μ_Ξ q_max quant)
    (η : ℝ) {q : Fin m → ℝ} (hq : q ∈ CompVecSet m q_max) (w : EuclideanSpace ℝ (Fin d)) :
    StronglyMeasurable (fun ω : (Fin m → Fin τ → Z) × (Fin m → Ξ) ↦
        fedcomServerComp sg quant η q w ω) ∧
      MemLp (fun ω : (Fin m → Fin τ → Z) × (Fin m → Ξ) ↦ fedcomServerComp sg quant η q w ω)
        2 (fedcomRoundMeasure μ_Z μ_Ξ m τ) := by
  obtain ⟨hsm, hlp⟩ := stronglyMeasurable_and_memLp_fedcomServerComp_prod (τ := τ)
    (P₀ := Measure.dirac ()) hs hsg hquant η hq (W₀ := fun _ : Unit ↦ w)
    stronglyMeasurable_const (memLp_const w)
  have hmp := measurePreserving_dirac_unit (fedcomRoundMeasure μ_Z μ_Ξ m τ)
  have heq : (fun ω : (Fin m → Fin τ → Z) × (Fin m → Ξ) ↦ fedcomServerComp sg quant η q w ω) =
      (fun p : Unit × ((Fin m → Fin τ → Z) × (Fin m → Ξ)) ↦
        fedcomServerComp sg quant η q w p.2) ∘ (fun ω ↦ ((), ω)) := rfl
  rw [heq]; exact ⟨hsm.comp_measurable hmp.measurable, hlp.comp_measurePreserving hmp⟩

/-- Strong measurability and `L^2` membership of `fedcomNextModel` for a deterministic model. -/
theorem stronglyMeasurable_and_memLp_fedcomNextModel
    (hs : SmoothLowerBoundedAssump L f_star f grad_f)
    (hsg : UnbiasedBoundedVarSGOracle μ_Z grad_f σ sg)
    (hquant : AdaptiveCompressorFamily μ_Ξ q_max quant)
    (η γ : ℝ) {q : Fin m → ℝ} (hq : q ∈ CompVecSet m q_max) (w : EuclideanSpace ℝ (Fin d)) :
    StronglyMeasurable (fun ω : (Fin m → Fin τ → Z) × (Fin m → Ξ) ↦
        fedcomNextModel sg quant η γ q w ω) ∧
      MemLp (fun ω : (Fin m → Fin τ → Z) × (Fin m → Ξ) ↦ fedcomNextModel sg quant η γ q w ω)
        2 (fedcomRoundMeasure μ_Z μ_Ξ m τ) := by
  obtain ⟨hsrv_sm, hsrv_lp⟩ :=
    stronglyMeasurable_and_memLp_fedcomServerComp (τ := τ) hs hsg hquant η hq w
  exact ⟨stronglyMeasurable_const.sub (hsrv_sm.const_smul (η * γ)),
    (memLp_const w).sub (hsrv_lp.const_smul (η * γ))⟩
end RoundLp

/-! ### 3. Product-Space `L^2` Helpers, Client Martingale Variance, and Local Drift -/

/-- Bochner integral invariance under a measure-preserving map. -/
theorem integral_comp_measurePreserving {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : α → β} {μ : Measure α} {ν : Measure β}
    (hmp : MeasurePreserving g μ ν) {u : β → E} (hu : AEStronglyMeasurable u ν) :
    ∫ x, u (g x) ∂μ = ∫ y, u y ∂ν := by
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])]

/-- Squared norm of an `L^2` random vector is integrable. -/
theorem integrable_sq_of_memLp {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    {ν : Measure Ω} {u : Ω → H} (hu : MemLp u 2 ν) : Integrable (fun ω ↦ ‖u ω‖ ^ 2) ν :=
  (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu

/-- Inner product of two `L^2` random vectors is integrable. -/
theorem integrable_inner_of_memLp {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ν : Measure Ω} {u v : Ω → H}
    (hu : MemLp u 2 ν) (hv : MemLp v 2 ν) : Integrable (fun ω ↦ ⟪u ω, v ω⟫) ν :=
  memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hu hv)

/-- Commuting left inner product with Bochner integration. -/
theorem integral_inner_const_left {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ν : Measure Ω} (c : H) {u : Ω → H}
    (hu : Integrable u ν) : ∫ ω, ⟪c, u ω⟫ ∂ν = ⟪c, ∫ ω, u ω ∂ν⟫ := by
  simpa only [innerSL_apply_apply ℝ] using (innerSL ℝ c).integral_comp_comm hu

/-- Second-moment triangle bound `∫ ‖u‖^2 ≤ 2 ∫ ‖u - v‖^2 + 2 ∫ ‖v‖^2` for `L^2` vectors. -/
theorem integral_norm_sq_le_two_mul {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    {ν : Measure Ω} {u v : Ω → H} (hu : MemLp u 2 ν) (hv : MemLp v 2 ν) :
    ∫ ω, ‖u ω‖ ^ 2 ∂ν ≤ 2 * (∫ ω, ‖u ω - v ω‖ ^ 2 ∂ν) + 2 * ∫ ω, ‖v ω‖ ^ 2 ∂ν := by
  have hi_u := integrable_sq_of_memLp hu
  have hi_d : Integrable (fun ω ↦ ‖u ω - v ω‖ ^ 2) ν := integrable_sq_of_memLp (hu.sub hv)
  have hi_v := integrable_sq_of_memLp hv
  have h1 := integral_mono hi_u
    (g := fun ω ↦ 2 * ‖u ω - v ω‖ ^ 2 + 2 * ‖v ω‖ ^ 2) ((hi_d.const_mul 2).add (hi_v.const_mul 2))
    fun ω ↦ by
      have h := norm_add_le (u ω - v ω) (v ω); rw [sub_add_cancel] at h
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖u ω - v ω‖ - ‖v ω‖)]
  rwa [integral_add (hi_d.const_mul 2) (hi_v.const_mul 2), integral_const_mul,
    integral_const_mul] at h1

/-- Finite-sum Cauchy–Schwarz bound `∫ ‖∑ i ∈ s, u i ω‖^2 ≤ s.card * ∑ i ∈ s, ∫ ‖u i ω‖^2`. -/
theorem integral_norm_sum_sq_le {ι Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    {ν : Measure Ω} (s : Finset ι) {u : ι → Ω → H}
    (hu : ∀ i ∈ s, MemLp (u i) 2 ν) :
    ∫ ω, ‖∑ i ∈ s, u i ω‖ ^ 2 ∂ν ≤ (s.card : ℝ) * ∑ i ∈ s, ∫ ω, ‖u i ω‖ ^ 2 ∂ν := by
  have hi_sum := integrable_sq_of_memLp (memLp_finsetSum s hu)
  have hi_term : ∀ i ∈ s, Integrable (fun ω ↦ ‖u i ω‖ ^ 2) ν := fun i hi ↦
    integrable_sq_of_memLp (hu i hi)
  refine (integral_mono hi_sum
    (g := fun ω ↦ (s.card : ℝ) * ∑ i ∈ s, ‖u i ω‖ ^ 2)
    ((integrable_finsetSum s hi_term).const_mul _) fun ω ↦ ?_).trans_eq ?_
  · calc ‖∑ i ∈ s, u i ω‖ ^ 2 ≤ (∑ i ∈ s, ‖u i ω‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s _) 2
      _ = (∑ i ∈ s, (1 : ℝ) * ‖u i ω‖) ^ 2 := by simp
      _ ≤ (∑ i ∈ s, (1 : ℝ) ^ 2) * ∑ i ∈ s, ‖u i ω‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ 1) (fun i ↦ ‖u i ω‖)
      _ = (s.card : ℝ) * ∑ i ∈ s, ‖u i ω‖ ^ 2 := by simp
  · rw [integral_const_mul, integral_finsetSum s hi_term]

/-- Exact variance additivity `∫ ‖∑ j, e j (x j)‖^2 ∂(Measure.pi ν) = ∑ j, ∫ ‖e j y‖^2 ∂(ν j)`
for independent zero-mean `L^2` random vectors on a finite product space. -/
theorem integral_pi_norm_sum_sq_eq {m : ℕ} {α : Fin m → Type*}
    [∀ j, MeasurableSpace (α j)] (ν : ∀ j, Measure (α j)) [∀ j, IsProbabilityMeasure (ν j)]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : ∀ j : Fin m, α j → H) (he_lp : ∀ j, MemLp (e j) 2 (ν j))
    (he_zero : ∀ j, ∫ x, e j x ∂(ν j) = 0) :
    ∫ x : (∀ j : Fin m, α j), ‖∑ j : Fin m, e j (x j)‖ ^ 2 ∂(Measure.pi ν) =
      ∑ j : Fin m, ∫ y, ‖e j y‖ ^ 2 ∂(ν j) := by
  let P := Measure.pi ν
  have herr_lp (j : Fin m) : MemLp (fun x : ∀ i, α i ↦ e j (x j)) 2 P :=
    (he_lp j).comp_measurePreserving (measurePreserving_eval ν j)
  have hinner_int (i j : Fin m) : Integrable (fun x : ∀ k, α k ↦ ⟪e i (x i), e j (x j)⟫) P :=
    integrable_inner_of_memLp (herr_lp i) (herr_lp j)
  have hoff {i j : Fin m} (hij : i ≠ j) : ∫ x : ∀ k, α k, ⟪e i (x i), e j (x j)⟫ ∂P = 0 := by
    have hind : (fun x : ∀ k, α k ↦ x i) ⟂ᵢ[P] (fun x ↦ x j) :=
      (iIndepFun_pi (μ := ν) (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)).indepFun hij
    have hint_map (k : Fin m) : Integrable (e k) (P.map (Function.eval k)) := by
      rw [(measurePreserving_eval ν k).map_eq]; exact (he_lp k).integrable one_le_two
    have hbilin := hind.integral_bilin_comp_comp (measurable_pi_apply i).aemeasurable
      (measurable_pi_apply j).aemeasurable (hint_map i) (hint_map j)
      (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ)
    simp only [innerSL_apply_apply ℝ] at hbilin
    have hi0 : ∫ x : ∀ k, α k, e i (x i) ∂P = 0 :=
      (integral_comp_eval (he_lp i).aestronglyMeasurable).trans (he_zero i)
    rw [hbilin, hi0, inner_zero_left]
  simp_rw [show ∀ x : ∀ k, α k, ‖∑ j : Fin m, e j (x j)‖ ^ 2 =
      ∑ i : Fin m, ∑ j : Fin m, ⟪e i (x i), e j (x j)⟫ from fun x ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]; simp_rw [inner_sum]]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hinner_int i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hinner_int i j,
    Finset.sum_eq_single i (fun j _ hji ↦ hoff hji.symm) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp_rw [real_inner_self_eq_norm_sq]
  exact integral_comp_eval ((he_lp i).aestronglyMeasurable.norm.pow 2)

/-- Cumulative local stochastic-minus-true gradient error over `k` prefix steps on `Fin k → Z`. -/
def localPrefixErrSum {d : ℕ} {Z : Type*}
    (grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sg : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (w : EuclideanSpace ℝ (Fin d)) (k : ℕ) (z : Fin k → Z) : EuclideanSpace ℝ (Fin d) :=
  ∑ a : Fin k,
    let w_a := localPrefixModel sg η w a.1 (fun i : Fin a.1 ↦ z (Fin.castLE a.2.le i))
    (sg (z a) w_a - grad_f w_a)

section ClientLemmas
variable {d m τ : ℕ} {Z Ξ : Type*} [MeasurableSpace Z] [MeasurableSpace Ξ]
  {μ_Z : Measure Z} {μ_Ξ : Measure Ξ} [IsProbabilityMeasure μ_Z] [IsProbabilityMeasure μ_Ξ]
  {L f_star σ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {sg : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- `L^2` membership, zero mean, and `k * σ^2` second-moment bound for `localPrefixErrSum`. -/
theorem memLp_and_var_localPrefixErrSum (hs : SmoothLowerBoundedAssump L f_star f grad_f)
    (hsg : UnbiasedBoundedVarSGOracle μ_Z grad_f σ sg) (η : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    let Pk := Measure.pi fun _ : Fin k ↦ μ_Z
    MemLp (localPrefixErrSum grad_f sg η w k) 2 Pk ∧
      (∫ z, localPrefixErrSum grad_f sg η w k z ∂Pk = 0) ∧
      (∫ z, ‖localPrefixErrSum grad_f sg η w k z‖ ^ 2 ∂Pk ≤ (k : ℝ) * σ ^ 2) := by
  induction k with
  | zero => simp [localPrefixErrSum]
  | succ k ih =>
    obtain ⟨hlp_k, hzero_k, hvar_k⟩ := ih
    let Pk := Measure.pi fun _ : Fin k ↦ μ_Z; let Pk1 := Measure.pi fun _ : Fin (k + 1) ↦ μ_Z
    have hmp := measurePreserving_finInitLastEquiv (fun _ : Fin (k + 1) ↦ μ_Z)
    obtain ⟨hWk_sm0, hWk_lp0⟩ := stronglyMeasurable_and_memLp_localPrefixModel
      (P₀ := Measure.dirac ()) hs hsg η (W₀ := fun _ : Unit ↦ w) stronglyMeasurable_const
      (memLp_const w) k
    have hdir := measurePreserving_dirac_unit Pk
    let Wk (z : Fin k → Z) : EuclideanSpace ℝ (Fin d) := localPrefixModel sg η w k z
    have hWk_sm : StronglyMeasurable Wk := hWk_sm0.comp_measurable hdir.measurable
    have hWk_lp : MemLp Wk 2 Pk := hWk_lp0.comp_measurePreserving hdir
    let ek (p : (Fin k → Z) × Z) : EuclideanSpace ℝ (Fin d) := sg p.2 (Wk p.1) - grad_f (Wk p.1)
    have hek_lp : MemLp ek 2 (Pk.prod μ_Z) :=
      (hsg.memLp_prod_comp hs hWk_sm hWk_lp).sub ((hs.memLp_grad_comp hWk_lp).comp_fst μ_Z)
    have hSk_lp : MemLp (fun p : (Fin k → Z) × Z ↦ localPrefixErrSum grad_f sg η w k p.1)
        2 (Pk.prod μ_Z) := hlp_k.comp_fst μ_Z
    let stepSum (p : (Fin k → Z) × Z) := localPrefixErrSum grad_f sg η w k p.1 + ek p
    have hsum_lp : MemLp stepSum 2 (Pk.prod μ_Z) := hSk_lp.add hek_lp
    have hsplit_pt (z : Fin (k + 1) → Z) : localPrefixErrSum grad_f sg η w (k + 1) z =
        stepSum (finInitLastEquiv (fun _ : Fin (k + 1) ↦ Z) z) := by
      simp only [stepSum, finInitLastEquiv, MeasurableEquiv.coe_mk, localPrefixErrSum,
        Fin.sum_univ_castSucc]; rfl
    refine ⟨by rw [show localPrefixErrSum grad_f sg η w (k + 1) =
        stepSum ∘ finInitLastEquiv _ from funext hsplit_pt]
               exact hsum_lp.comp_measurePreserving hmp, ?_, ?_⟩
    · simp_rw [hsplit_pt]
      rw [integral_comp_measurePreserving hmp hsum_lp.aestronglyMeasurable,
        integral_add (hSk_lp.integrable one_le_two) (hek_lp.integrable one_le_two),
        integral_prod _ (hSk_lp.integrable one_le_two),
        integral_prod _ (hek_lp.integrable one_le_two)]
      dsimp only [Pk, ek]
      simp_rw [integral_const, probReal_univ, one_smul, hzero_k, hsg.integral_sub_eq_zero,
        integral_zero, add_zero]
    · simp_rw [hsplit_pt]
      rw [integral_comp_measurePreserving hmp (u := fun p ↦ ‖stepSum p‖ ^ 2)
        (hsum_lp.aestronglyMeasurable.norm.pow 2)]
      simp_rw [stepSum, norm_add_sq_real]
      have hi1 := integrable_sq_of_memLp hSk_lp
      have hi2 : Integrable (fun p : (Fin k → Z) × Z ↦
          2 * ⟪localPrefixErrSum grad_f sg η w k p.1, ek p⟫) (Pk.prod μ_Z) :=
        (integrable_inner_of_memLp hSk_lp hek_lp).const_mul 2
      have hi12 : Integrable (fun p : (Fin k → Z) × Z ↦
          ‖localPrefixErrSum grad_f sg η w k p.1‖ ^ 2 +
            2 * ⟪localPrefixErrSum grad_f sg η w k p.1, ek p⟫) (Pk.prod μ_Z) := hi1.add hi2
      have hi3 := integrable_sq_of_memLp hek_lp
      rw [integral_add hi12 hi3, integral_add hi1 hi2]
      have h1 : ∫ p : (Fin k → Z) × Z, ‖localPrefixErrSum grad_f sg η w k p.1‖ ^ 2
          ∂(Pk.prod μ_Z) ≤ (k : ℝ) * σ ^ 2 := by
        rw [integral_prod _ hi1]; simp_rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
        exact hvar_k
      have h2 : ∫ p : (Fin k → Z) × Z, 2 * ⟪localPrefixErrSum grad_f sg η w k p.1, ek p⟫
          ∂(Pk.prod μ_Z) = 0 := by
        rw [integral_const_mul, integral_prod _ (integrable_inner_of_memLp hSk_lp hek_lp)]
        have h_orth (z0 : Fin k → Z) :
            ∫ z_last, ⟪localPrefixErrSum grad_f sg η w k z0, ek (z0, z_last)⟫ ∂μ_Z = 0 := by
          rw [integral_inner_const_left _ ((hsg.memLp_sub (Wk z0)).integrable one_le_two),
            hsg.integral_sub_eq_zero, inner_zero_right]
        simp_rw [h_orth, integral_zero, mul_zero]
      have h3 : ∫ p : (Fin k → Z) × Z, ‖ek p‖ ^ 2 ∂(Pk.prod μ_Z) ≤ σ ^ 2 := by
        rw [integral_prod _ hi3]
        exact (integral_mono hi3.integral_prod_left (integrable_const (σ ^ 2))
          fun z0 ↦ hsg.var_le (Wk z0)).trans_eq (by simp [probReal_univ])
      push_cast; linarith

/-- Martingale variance bound on cumulative client stochastic-gradient error:
`∫ ω, ‖g̃_j^n - g_j^n‖^2 ∂(fedcomRoundMeasure μ_Z μ_Ξ m τ) ≤ τ * σ^2`. -/
theorem fedcom_client_stoch_sub_true_sq_le
    (hs : SmoothLowerBoundedAssump L f_star f grad_f)
    (hsg : UnbiasedBoundedVarSGOracle μ_Z grad_f σ sg) (η : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (j : Fin m) :
    ∫ ω, ‖fedcomClientPreComp sg η w ω j - fedcomClientTrueSum grad_f sg η w ω j‖ ^ 2
        ∂(fedcomRoundMeasure μ_Z μ_Ξ m τ) ≤ (τ : ℝ) * σ ^ 2 := by
  have hmp : MeasurePreserving (fun ω : (Fin m → Fin τ → Z) × (Fin m → Ξ) ↦ ω.1 j)
      (fedcomRoundMeasure μ_Z μ_Ξ m τ) (Measure.pi fun _ : Fin τ ↦ μ_Z) :=
    (measurePreserving_eval (fun _ : Fin m ↦ Measure.pi fun _ : Fin τ ↦ μ_Z) j).comp
      (measurePreserving_fst_prod _ _)
  obtain ⟨hlp, _, hvar⟩ := memLp_and_var_localPrefixErrSum hs hsg η w τ
  have heq (ω : (Fin m → Fin τ → Z) × (Fin m → Ξ)) :
      ‖fedcomClientPreComp sg η w ω j - fedcomClientTrueSum grad_f sg η w ω j‖ ^ 2 =
        ‖localPrefixErrSum grad_f sg η w τ (ω.1 j)‖ ^ 2 := by
    simp only [fedcomClientPreComp, fedcomClientTrueSum, ← Finset.sum_sub_distrib,
      localPrefixErrSum, fedcomStochStepGrad, fedcomTrueStepGrad, fedcomLocalModel,
      fedcomLocalStep_eq_localPrefixModel]; rfl
  simp_rw [heq]
  rw [integral_comp_measurePreserving hmp (u := fun z ↦ ‖localPrefixErrSum grad_f sg η w τ z‖ ^ 2)
    (hlp.aestronglyMeasurable.norm.pow 2)]
  exact hvar

/-- Local client model drift bound `∫ ‖w - w_j^{b,n}‖^2 ≤ 2 η^2 τ ∑_a ∫ ‖g_j^{a,n}‖^2 + 2 η^2 τ σ^2`
across local step `b : Fin τ`. -/
theorem fedcom_local_drift_sq_le
    (hs : SmoothLowerBoundedAssump L f_star f grad_f)
    (hsg : UnbiasedBoundedVarSGOracle μ_Z grad_f σ sg) (η : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (j : Fin m) (b : Fin τ) :
    let P := fedcomRoundMeasure μ_Z μ_Ξ m τ
    ∫ ω, ‖w - fedcomLocalModel sg η w ω j b.castSucc‖ ^ 2 ∂P ≤
      2 * η ^ 2 * (τ : ℝ) *
        (∑ a : Fin τ, ∫ ω, ‖fedcomTrueStepGrad grad_f sg η w ω j a‖ ^ 2 ∂P) +
      2 * η ^ 2 * (τ : ℝ) * σ ^ 2 := by
  intro P; have hb_le : b.1 ≤ τ := b.2.le
  let S_s (ω : (Fin m → Fin τ → Z) × (Fin m → Ξ)) :=
    ∑ a : Fin b.1, fedcomStochStepGrad sg η w ω j (Fin.castLE hb_le a)
  let S_t (ω : (Fin m → Fin τ → Z) × (Fin m → Ξ)) :=
    ∑ a : Fin b.1, fedcomTrueStepGrad grad_f sg η w ω j (Fin.castLE hb_le a)
  have hSs_lp : MemLp S_s 2 P := memLp_finsetSum _ fun a _ ↦
    (stronglyMeasurable_and_memLp_fedcomStochStepGrad hs hsg η w j (Fin.castLE hb_le a)).2
  have hSt_lp : MemLp S_t 2 P := memLp_finsetSum _ fun a _ ↦ hs.memLp_grad_comp
    (stronglyMeasurable_and_memLp_fedcomLocalModel hs hsg η w j (Fin.castLE hb_le a).castSucc).2
  have hid : ∫ ω, ‖w - fedcomLocalModel sg η w ω j b.castSucc‖ ^ 2 ∂P =
      η ^ 2 * ∫ ω, ‖S_s ω‖ ^ 2 ∂P := by
    simp_rw [sub_fedcomLocalModel_eq_smul_sum, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    exact integral_const_mul (η ^ 2) _
  have hsplit := integral_norm_sq_le_two_mul hSs_lp hSt_lp
  have herr_le : ∫ ω, ‖S_s ω - S_t ω‖ ^ 2 ∂P ≤ (τ : ℝ) * σ ^ 2 := by
    have hmp : MeasurePreserving
        (fun ω : (Fin m → Fin τ → Z) × (Fin m → Ξ) ↦ fun a : Fin b.1 ↦ ω.1 j (Fin.castLE hb_le a))
        P (Measure.pi fun _ : Fin b.1 ↦ μ_Z) :=
      ((measurePreserving_finPrefix (fun _ : Fin τ ↦ μ_Z) hb_le).comp
        (measurePreserving_eval (fun _ : Fin m ↦ Measure.pi fun _ : Fin τ ↦ μ_Z) j)).comp
        (measurePreserving_fst_prod _ _)
    obtain ⟨hlp_b, _, hvar_b⟩ := memLp_and_var_localPrefixErrSum hs hsg η w b.1
    have heq (ω : (Fin m → Fin τ → Z) × (Fin m → Ξ)) : ‖S_s ω - S_t ω‖ ^ 2 =
        ‖localPrefixErrSum grad_f sg η w b.1
          (fun a : Fin b.1 ↦ ω.1 j (Fin.castLE hb_le a))‖ ^ 2 := by
      simp only [S_s, S_t, ← Finset.sum_sub_distrib, localPrefixErrSum, fedcomStochStepGrad,
        fedcomTrueStepGrad, fedcomLocalModel, fedcomLocalStep_eq_localPrefixModel]; rfl
    simp_rw [heq]
    rw [integral_comp_measurePreserving hmp
      (u := fun z ↦ ‖localPrefixErrSum grad_f sg η w b.1 z‖ ^ 2)
      (hlp_b.aestronglyMeasurable.norm.pow 2)]
    exact hvar_b.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb_le) (sq_nonneg σ))
  have htrue_le : ∫ ω, ‖S_t ω‖ ^ 2 ∂P ≤
      (τ : ℝ) * ∑ a : Fin τ, ∫ ω, ‖fedcomTrueStepGrad grad_f sg η w ω j a‖ ^ 2 ∂P := by
    have hcs := integral_norm_sum_sq_le (ν := P) Finset.univ
      (u := fun (a : Fin b.1) ω ↦ fedcomTrueStepGrad grad_f sg η w ω j (Fin.castLE hb_le a))
      fun a _ ↦ hs.memLp_grad_comp
        (stronglyMeasurable_and_memLp_fedcomLocalModel hs hsg η w j (Fin.castLE hb_le a).castSucc).2
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    let emb : Fin b.1 ↪ Fin τ := ⟨Fin.castLE hb_le, Fin.castLE_injective hb_le⟩
    have hsub : ∑ a : Fin b.1, ∫ ω, ‖fedcomTrueStepGrad grad_f sg η w ω j (emb a)‖ ^ 2 ∂P ≤
        ∑ a : Fin τ, ∫ ω, ‖fedcomTrueStepGrad grad_f sg η w ω j a‖ ^ 2 ∂P := by
      rw [← Finset.sum_map Finset.univ emb
        (fun a ↦ ∫ ω, ‖fedcomTrueStepGrad grad_f sg η w ω j a‖ ^ 2 ∂P)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    exact hcs.trans (mul_le_mul (Nat.cast_le.mpr hb_le) hsub
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Nat.cast_nonneg τ))
  rw [hid]; nlinarith [sq_nonneg η, hsplit, herr_le, htrue_le]
end ClientLemmas

/-! ### 4. Server Compressed-Aggregation Variance and Inner-Product Lemmas -/

section ServerLemmas
variable {d m τ : ℕ} {Z Ξ : Type*} [MeasurableSpace Z] [MeasurableSpace Ξ]
  {μ_Z : Measure Z} {μ_Ξ : Measure Ξ} [IsProbabilityMeasure μ_Z] [IsProbabilityMeasure μ_Ξ]
  {L f_star σ q_max : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {sg : Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {quant : Ξ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Second-moment upper bound on the compressed server update `fedcomServerComp` in terms of step
true gradients and average normalized compression variance `avgNormVariance q`. -/
theorem fedcom_serverComp_norm_sq_le
    (hs : SmoothLowerBoundedAssump L f_star f grad_f)
    (hsg : UnbiasedBoundedVarSGOracle μ_Z grad_f σ sg)
    (hquant : AdaptiveCompressorFamily μ_Ξ q_max quant) (η : ℝ)
    {q : Fin m → ℝ} (hq : q ∈ CompVecSet m q_max) (w : EuclideanSpace ℝ (Fin d)) :
    let P := fedcomRoundMeasure μ_Z μ_Ξ m τ
    ∫ ω, ‖fedcomServerComp sg quant η q w ω‖ ^ 2 ∂P ≤
      (2 * (τ : ℝ) / (m : ℝ)) * (q_max / (m : ℝ) + 1) *
        (∑ j : Fin m, ∑ b : Fin τ, ∫ ω, ‖fedcomTrueStepGrad grad_f sg η w ω j b‖ ^ 2 ∂P) +
      (avgNormVariance q + 1) * (2 * (τ : ℝ) * σ ^ 2 / (m : ℝ)) := by
  intro P
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [fedcomServerComp]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let P_client := Measure.pi fun _ : Fin τ ↦ μ_Z
  let P_Z := Measure.pi fun _ : Fin m ↦ P_client
  let P_Ξ := Measure.pi fun _ : Fin m ↦ μ_Ξ
  have hsrv_lp := (stronglyMeasurable_and_memLp_fedcomServerComp (τ := τ) hs hsg hquant η hq w).2
  have hsrv_sq_int := integrable_sq_of_memLp hsrv_lp
  have hstep_lp (j : Fin m) (b : Fin τ) :
      MemLp (fun ω ↦ fedcomStochStepGrad sg η w ω j b) 2 P ∧
        MemLp (fun ω ↦ fedcomTrueStepGrad grad_f sg η w ω j b) 2 P :=
    ⟨(stronglyMeasurable_and_memLp_fedcomStochStepGrad hs hsg η w j b).2,
      hs.memLp_grad_comp (stronglyMeasurable_and_memLp_fedcomLocalModel hs hsg η w j b.castSucc).2⟩
  have hpre_lp (j : Fin m) : MemLp (fun ω ↦ fedcomClientPreComp sg η w ω j) 2 P :=
    memLp_finsetSum _ fun b _ ↦ (hstep_lp j b).1
  have htrue_lp (j : Fin m) : MemLp (fun ω ↦ fedcomClientTrueSum grad_f sg η w ω j) 2 P :=
    memLp_finsetSum _ fun b _ ↦ (hstep_lp j b).2
  have huncomp_lp : MemLp (fun ω ↦ fedcomServerUncomp sg η w ω) 2 P :=
    (memLp_finsetSum _ fun j _ ↦ hpre_lp j).const_smul (1 / (m : ℝ))
  have hsrv_true_lp : MemLp (fun ω ↦ fedcomServerTrue grad_f sg η w ω) 2 P :=
    (memLp_finsetSum _ fun j _ ↦ htrue_lp j).const_smul (1 / (m : ℝ))
  have hstep1 : ∫ ω, ‖fedcomServerComp sg quant η q w ω‖ ^ 2 ∂P ≤
      (∑ j : Fin m, (q j / (m : ℝ) ^ 2) * ∫ ω, ‖fedcomClientPreComp sg η w ω j‖ ^ 2 ∂P) +
        ∫ ω, ‖fedcomServerUncomp sg η w ω‖ ^ 2 ∂P := by
    have hmp_fst : MeasurePreserving Prod.fst P P_Z := measurePreserving_fst_prod _ _
    let preZ (j : Fin m) (z : Fin m → Fin τ → Z) : EuclideanSpace ℝ (Fin d) :=
      ∑ b : Fin τ, sg (z j b) (fedcomLocalStep sg η w (z j) b.1 b.2.le)
    let uncompZ (z : Fin m → Fin τ → Z) : EuclideanSpace ℝ (Fin d) :=
      (1 / (m : ℝ)) • ∑ j : Fin m, preZ j z
    have hpre_z_lp (j : Fin m) : MemLp (preZ j) 2 P_Z :=
      (memLp_finsetSum _ fun b _ ↦ (stronglyMeasurable_and_memLp_stochStepZ
        (P₀ := Measure.dirac ()) hs hsg η (W₀ := fun _ : Unit ↦ w) stronglyMeasurable_const
        (memLp_const w) j b).2).comp_measurePreserving (measurePreserving_dirac_unit P_Z)
    have huncomp_z_lp : MemLp uncompZ 2 P_Z :=
      (memLp_finsetSum _ fun j _ ↦ hpre_z_lp j).const_smul (1 / (m : ℝ))
    have hpt_z (z : Fin m → Fin τ → Z) :
        ∫ ξ, ‖fedcomServerComp sg quant η q w (z, ξ)‖ ^ 2 ∂P_Ξ ≤
          (∑ j : Fin m, (q j / (m : ℝ) ^ 2) * ‖preZ j z‖ ^ 2) + ‖uncompZ z‖ ^ 2 := by
      let v (j : Fin m) := preZ j z; let u := uncompZ z
      let err (j : Fin m) (ξ_j : Ξ) := quant ξ_j (q j) (v j) - v j
      have herr_lp (j : Fin m) : MemLp (err j) 2 μ_Ξ :=
        (hquant.unbiased (q j) (hq j)).memLp_sub (v j)
      have herr_zero (j : Fin m) : ∫ ξ_j, err j ξ_j ∂μ_Ξ = 0 :=
        (hquant.unbiased (q j) (hq j)).integral_sub_eq_zero (v j)
      let avg_err (ξ : Fin m → Ξ) := (1 / (m : ℝ)) • ∑ j : Fin m, err j (ξ j)
      have havg_lp : MemLp avg_err 2 P_Ξ :=
        (memLp_finsetSum _ fun j _ ↦
          (herr_lp j).comp_measurePreserving (measurePreserving_eval _ j)).const_smul (1 / (m : ℝ))
      have havg_zero : ∫ ξ, avg_err ξ ∂P_Ξ = 0 := by
        have hi_j (j : Fin m) : Integrable (fun ξ : Fin m → Ξ ↦ err j (ξ j)) P_Ξ := by
          simpa [Function.comp_def] using
            ((herr_lp j).comp_measurePreserving (measurePreserving_eval _ j)).integrable one_le_two
        dsimp only [avg_err]
        rw [integral_smul, integral_finsetSum _ fun j _ ↦ hi_j j]
        have hev (j : Fin m) : ∫ ξ : Fin m → Ξ, err j (ξ j) ∂P_Ξ = 0 :=
          (integral_comp_measurePreserving (measurePreserving_eval (fun _ : Fin m ↦ μ_Ξ) j)
            (u := err j) (herr_lp j).aestronglyMeasurable).trans (herr_zero j)
        simp_rw [hev]; simp
      have hdecomp (ξ : Fin m → Ξ) : fedcomServerComp sg quant η q w (z, ξ) = u + avg_err ξ := by
        simp only [fedcomServerComp, fedcomClientComp, fedcomClientPreComp,
          fedcomStochStepGrad, fedcomLocalModel, Fin.val_castSucc, u, uncompZ, avg_err, err, v,
          preZ, ← smul_add, ← Finset.sum_add_distrib, add_sub_cancel]
      simp_rw [hdecomp, norm_add_sq_real]
      have hi1 : Integrable (fun _ : Fin m → Ξ ↦ ‖u‖ ^ 2) P_Ξ := integrable_const _
      have hi2 : Integrable (fun ξ ↦ 2 * ⟪u, avg_err ξ⟫) P_Ξ :=
        (integrable_inner_of_memLp (memLp_const u) havg_lp).const_mul 2
      have hi12 : Integrable (fun ξ ↦ ‖u‖ ^ 2 + 2 * ⟪u, avg_err ξ⟫) P_Ξ := hi1.add hi2
      have hi3 := integrable_sq_of_memLp havg_lp
      rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const, probReal_univ,
        smul_eq_mul, one_mul, integral_const_mul,
        integral_inner_const_left u (havg_lp.integrable one_le_two),
        havg_zero, inner_zero_right, mul_zero, add_zero]
      have hvar_le : ∫ ξ, ‖avg_err ξ‖ ^ 2 ∂P_Ξ ≤ ∑ j : Fin m, (q j / (m : ℝ) ^ 2) * ‖v j‖ ^ 2 := by
        simp_rw [show ∀ ξ, ‖avg_err ξ‖ ^ 2 = (1 / (m : ℝ) ^ 2) * ‖∑ j : Fin m, err j (ξ j)‖ ^ 2
          from fun ξ ↦ by
            dsimp only [avg_err]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring]
        rw [integral_const_mul,
          integral_pi_norm_sum_sq_eq (fun _ ↦ μ_Ξ) err herr_lp herr_zero, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hqj := (hquant.unbiased (q j) (hq j)).integral_norm_sub_sq_le (v j)
        calc (1 / (m : ℝ) ^ 2) * ∫ y, ‖err j y‖ ^ 2 ∂μ_Ξ
            ≤ (1 / (m : ℝ) ^ 2) * (q j * ‖v j‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hqj (by positivity)
          _ = (q j / (m : ℝ) ^ 2) * ‖v j‖ ^ 2 := by ring
      linarith
    have hi_pre_z (j : Fin m) := integrable_sq_of_memLp (hpre_z_lp j)
    have hi_un_z := integrable_sq_of_memLp huncomp_z_lp
    have hi_sum_z : Integrable (fun z ↦
        ∑ j : Fin m, (q j / (m : ℝ) ^ 2) * ‖preZ j z‖ ^ 2) P_Z :=
      integrable_finsetSum _ fun j _ ↦ (hi_pre_z j).const_mul _
    have hi_rhs_z : Integrable (fun z ↦
        (∑ j : Fin m, (q j / (m : ℝ) ^ 2) * ‖preZ j z‖ ^ 2) + ‖uncompZ z‖ ^ 2) P_Z :=
      hi_sum_z.add hi_un_z
    dsimp only [P, fedcomRoundMeasure_def] at hsrv_sq_int ⊢
    rw [integral_prod _ hsrv_sq_int]
    refine (integral_mono hsrv_sq_int.integral_prod_left hi_rhs_z hpt_z).trans_eq ?_
    rw [integral_add hi_sum_z hi_un_z, integral_finsetSum _ fun j _ ↦ (hi_pre_z j).const_mul _]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul]; congr 1
      symm; exact integral_comp_measurePreserving hmp_fst
        (u := fun z ↦ ‖preZ j z‖ ^ 2) ((hpre_z_lp j).aestronglyMeasurable.norm.pow 2)
    · symm; exact integral_comp_measurePreserving hmp_fst
        (u := fun z ↦ ‖uncompZ z‖ ^ 2) (huncomp_z_lp.aestronglyMeasurable.norm.pow 2)
  have htrue_sum_le (j : Fin m) : ∫ ω, ‖fedcomClientTrueSum grad_f sg η w ω j‖ ^ 2 ∂P ≤
      (τ : ℝ) * ∑ b : Fin τ, ∫ ω, ‖fedcomTrueStepGrad grad_f sg η w ω j b‖ ^ 2 ∂P := by
    simpa [fedcomClientTrueSum] using integral_norm_sum_sq_le (ν := P) Finset.univ
      (u := fun (b : Fin τ) ω ↦ fedcomTrueStepGrad grad_f sg η w ω j b)
      fun b _ ↦ (hstep_lp j b).2
  have hclient_pre_le (j : Fin m) : ∫ ω, ‖fedcomClientPreComp sg η w ω j‖ ^ 2 ∂P ≤
      2 * (τ : ℝ) * σ ^ 2 +
        2 * (τ : ℝ) * ∑ b : Fin τ, ∫ ω, ‖fedcomTrueStepGrad grad_f sg η w ω j b‖ ^ 2 ∂P := by
    have h1 := integral_norm_sq_le_two_mul (hpre_lp j) (htrue_lp j)
    linarith [fedcom_client_stoch_sub_true_sq_le (τ := τ) (μ_Ξ := μ_Ξ) hs hsg η w j,
      htrue_sum_le j]
  have hsrv_diff_le : ∫ ω, ‖fedcomServerUncomp sg η w ω - fedcomServerTrue grad_f sg η w ω‖ ^ 2 ∂P ≤
      (τ : ℝ) * σ ^ 2 / (m : ℝ) := by
    have hmp_fst : MeasurePreserving Prod.fst P P_Z := measurePreserving_fst_prod _ _
    let e_cl (j : Fin m) := localPrefixErrSum grad_f sg η w τ
    obtain ⟨he_lp, he_zero, he_var⟩ := memLp_and_var_localPrefixErrSum hs hsg η w τ
    have he_sum_lp : MemLp (fun z : Fin m → Fin τ → Z ↦ ∑ j : Fin m, e_cl j (z j)) 2 P_Z :=
      memLp_finsetSum _ fun j _ ↦ he_lp.comp_measurePreserving (measurePreserving_eval _ j)
    have heq (ω : (Fin m → Fin τ → Z) × (Fin m → Ξ)) :
        ‖fedcomServerUncomp sg η w ω - fedcomServerTrue grad_f sg η w ω‖ ^ 2 =
          (1 / (m : ℝ) ^ 2) * ‖∑ j : Fin m, e_cl j (ω.1 j)‖ ^ 2 := by
      simp only [fedcomServerUncomp, fedcomServerTrue, ← smul_sub, ← Finset.sum_sub_distrib,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      congr 1; · ring
      · congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [fedcomClientPreComp, fedcomClientTrueSum, ← Finset.sum_sub_distrib, e_cl,
          localPrefixErrSum, fedcomStochStepGrad, fedcomTrueStepGrad, fedcomLocalModel,
          fedcomLocalStep_eq_localPrefixModel]; rfl
    simp_rw [heq]; rw [integral_const_mul,
      integral_comp_measurePreserving hmp_fst (u := fun z ↦ ‖∑ j : Fin m, e_cl j (z j)‖ ^ 2)
        (he_sum_lp.aestronglyMeasurable.norm.pow 2),
      integral_pi_norm_sum_sq_eq (fun _ ↦ P_client) e_cl (fun _ ↦ he_lp) (fun _ ↦ he_zero)]
    calc (1 / (m : ℝ) ^ 2) * ∑ _j : Fin m, ∫ y, ‖localPrefixErrSum grad_f sg η w τ y‖ ^ 2 ∂P_client
        ≤ (1 / (m : ℝ) ^ 2) * ∑ _j : Fin m, ((τ : ℝ) * σ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ he_var) (by positivity)
      _ = (τ : ℝ) * σ ^ 2 / (m : ℝ) := by simp; field_simp [hm_pos.ne']
  have hsrv_true_le : ∫ ω, ‖fedcomServerTrue grad_f sg η w ω‖ ^ 2 ∂P ≤
      ((τ : ℝ) / (m : ℝ)) *
        ∑ j : Fin m, ∑ b : Fin τ, ∫ ω, ‖fedcomTrueStepGrad grad_f sg η w ω j b‖ ^ 2 ∂P := by
    have hcs := integral_norm_sum_sq_le (ν := P) Finset.univ
      (u := fun (j : Fin m) ω ↦ fedcomClientTrueSum grad_f sg η w ω j) fun j _ ↦ htrue_lp j
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    have h1 : ∫ ω, ‖fedcomServerTrue grad_f sg η w ω‖ ^ 2 ∂P ≤
        (1 / (m : ℝ)) * ∑ j : Fin m, ∫ ω, ‖fedcomClientTrueSum grad_f sg η w ω j‖ ^ 2 ∂P := by
      simp_rw [fedcomServerTrue, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [integral_const_mul]
      calc (1 / (m : ℝ)) ^ 2 * ∫ ω, ‖∑ j : Fin m, fedcomClientTrueSum grad_f sg η w ω j‖ ^ 2 ∂P
          ≤ (1 / (m : ℝ)) ^ 2 *
              ((m : ℝ) * ∑ j : Fin m, ∫ ω, ‖fedcomClientTrueSum grad_f sg η w ω j‖ ^ 2 ∂P) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (1 / (m : ℝ)) * ∑ j : Fin m, ∫ ω, ‖fedcomClientTrueSum grad_f sg η w ω j‖ ^ 2 ∂P := by
            field_simp [hm_pos.ne']
    calc ∫ ω, ‖fedcomServerTrue grad_f sg η w ω‖ ^ 2 ∂P
        ≤ (1 / (m : ℝ)) * ∑ j : Fin m,
            ((τ : ℝ) * ∑ b : Fin τ, ∫ ω, ‖fedcomTrueStepGrad grad_f sg η w ω j b‖ ^ 2 ∂P) :=
          h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ htrue_sum_le j)
            (by positivity))
      _ = ((τ : ℝ) / (m : ℝ)) *
            ∑ j : Fin m, ∑ b : Fin τ, ∫ ω, ‖fedcomTrueStepGrad grad_f sg η w ω j b‖ ^ 2 ∂P := by
          rw [← Finset.mul_sum]; ring
  let G (j : Fin m) : ℝ := ∑ b : Fin τ, ∫ ω, ‖fedcomTrueStepGrad grad_f sg η w ω j b‖ ^ 2 ∂P
  have hG_nn (j : Fin m) : 0 ≤ G j :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hsrv_uncomp_le : ∫ ω, ‖fedcomServerUncomp sg η w ω‖ ^ 2 ∂P ≤
      2 * (τ : ℝ) * σ ^ 2 / (m : ℝ) + (2 * (τ : ℝ) / (m : ℝ)) * ∑ j : Fin m, G j := by
    have h2 := integral_norm_sq_le_two_mul huncomp_lp hsrv_true_lp
    have heq : 2 * ((τ : ℝ) * σ ^ 2 / (m : ℝ)) + 2 * (((τ : ℝ) / (m : ℝ)) * ∑ j : Fin m, G j) =
        2 * (τ : ℝ) * σ ^ 2 / (m : ℝ) + (2 * (τ : ℝ) / (m : ℝ)) * ∑ j : Fin m, G j := by ring
    linarith [h2, hsrv_diff_le, hsrv_true_le, heq]
  have hsum_q : ∑ j : Fin m, (q j / (m : ℝ) ^ 2) * ∫ ω, ‖fedcomClientPreComp sg η w ω j‖ ^ 2 ∂P ≤
      avgNormVariance q * (2 * (τ : ℝ) * σ ^ 2 / (m : ℝ)) +
        (2 * (τ : ℝ) / (m : ℝ)) * (q_max / (m : ℝ)) * ∑ j : Fin m, G j := by
    calc ∑ j : Fin m, (q j / (m : ℝ) ^ 2) * ∫ ω, ‖fedcomClientPreComp sg η w ω j‖ ^ 2 ∂P
        ≤ ∑ j : Fin m, (q j / (m : ℝ) ^ 2) * (2 * (τ : ℝ) * σ ^ 2 + 2 * (τ : ℝ) * G j) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hclient_pre_le j)
            (div_nonneg (hq j).1 (sq_nonneg _))
      _ ≤ ∑ j : Fin m, ((q j / (m : ℝ) ^ 2) * (2 * (τ : ℝ) * σ ^ 2) +
            (q_max / (m : ℝ) ^ 2) * (2 * (τ : ℝ) * G j)) :=
          Finset.sum_le_sum fun j _ ↦ by
            have hqj := mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (hq j).2 (sq_nonneg (m : ℝ)))
              (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * τ) (hG_nn j))
            linarith
      _ = avgNormVariance q * (2 * (τ : ℝ) * σ ^ 2 / (m : ℝ)) +
            (2 * (τ : ℝ) / (m : ℝ)) * (q_max / (m : ℝ)) * ∑ j : Fin m, G j := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum,
            ← Finset.mul_sum, avgNormVariance_apply]; ring
  have halg_end : (avgNormVariance q * (2 * (τ : ℝ) * σ ^ 2 / (m : ℝ)) +
        (2 * (τ : ℝ) / (m : ℝ)) * (q_max / (m : ℝ)) * ∑ j : Fin m, G j) +
      (2 * (τ : ℝ) * σ ^ 2 / (m : ℝ) + (2 * (τ : ℝ) / (m : ℝ)) * ∑ j : Fin m, G j) =
      (2 * (τ : ℝ) / (m : ℝ)) * (q_max / (m : ℝ) + 1) * ∑ j : Fin m, G j +
        (avgNormVariance q + 1) * (2 * (τ : ℝ) * σ ^ 2 / (m : ℝ)) := by ring
  linarith [hstep1, hsum_q, hsrv_uncomp_le, halg_end]

/-- Upper bound on the negative expected inner product `-∫ ⟪grad_f w, fedcomServerComp ... ω⟫`
between the round-start gradient and compressed server update. -/
theorem fedcom_neg_inner_grad_serverComp_le
    (hs : SmoothLowerBoundedAssump L f_star f grad_f)
    (hsg : UnbiasedBoundedVarSGOracle μ_Z grad_f σ sg)
    (hquant : AdaptiveCompressorFamily μ_Ξ q_max quant) (η : ℝ)
    {q : Fin m → ℝ} (hq : q ∈ CompVecSet m q_max) (w : EuclideanSpace ℝ (Fin d)) :
    let P := fedcomRoundMeasure μ_Z μ_Ξ m τ
    (-(∫ ω, ⟪grad_f w, fedcomServerComp sg quant η q w ω⟫ ∂P) ≤
      (1 / (2 * (m : ℝ))) * ∑ j : Fin m, ∑ b : Fin τ,
        (-‖grad_f w‖ ^ 2 - (∫ ω, ‖fedcomTrueStepGrad grad_f sg η w ω j b‖ ^ 2 ∂P) +
          L ^ 2 * ∫ ω, ‖w - fedcomLocalModel sg η w ω j b.castSucc‖ ^ 2 ∂P)) := by
  intro P
  have hsrv_lp := (stronglyMeasurable_and_memLp_fedcomServerComp (τ := τ) hs hsg hquant η hq w).2
  have hmean_step (j : Fin m) (b : Fin τ) :
      ∫ ω, fedcomStochStepGrad sg η w ω j b ∂P =
        ∫ ω, fedcomTrueStepGrad grad_f sg η w ω j b ∂P := by
    let Pb := Measure.pi fun _ : Fin b.1 ↦ μ_Z
    have hmp_b1 : MeasurePreserving
        (fun ω : (Fin m → Fin τ → Z) × (Fin m → Ξ) ↦
          ((fun i : Fin b.1 ↦ ω.1 j (Fin.castLE b.2.le i)), ω.1 j b)) P (Pb.prod μ_Z) :=
      (measurePreserving_finInitLastEquiv (fun _ : Fin (b.1 + 1) ↦ μ_Z)).comp
        (((measurePreserving_finPrefix (fun _ : Fin τ ↦ μ_Z) b.2).comp
          (measurePreserving_eval (fun _ : Fin m ↦ Measure.pi fun _ : Fin τ ↦ μ_Z) j)).comp
          (measurePreserving_fst_prod _ _))
    have hmp_b : MeasurePreserving
        (fun ω : (Fin m → Fin τ → Z) × (Fin m → Ξ) ↦
          fun i : Fin b.1 ↦ ω.1 j (Fin.castLE b.2.le i)) P Pb :=
      (measurePreserving_fst_prod Pb μ_Z).comp hmp_b1
    obtain ⟨hWb_sm0, hWb_lp0⟩ := stronglyMeasurable_and_memLp_localPrefixModel
      (P₀ := Measure.dirac ()) hs hsg η (W₀ := fun _ : Unit ↦ w) stronglyMeasurable_const
      (memLp_const w) b.1
    have hdir := measurePreserving_dirac_unit Pb
    let Wb (z : Fin b.1 → Z) := localPrefixModel sg η w b.1 z
    have hWb_sm : StronglyMeasurable Wb := hWb_sm0.comp_measurable hdir.measurable
    have hWb_lp : MemLp Wb 2 Pb := hWb_lp0.comp_measurePreserving hdir
    have hsg_lp := hsg.memLp_prod_comp hs hWb_sm hWb_lp
    have heq_s (ω : (Fin m → Fin τ → Z) × (Fin m → Ξ)) :
        fedcomStochStepGrad sg η w ω j b =
          sg (ω.1 j b) (Wb (fun i : Fin b.1 ↦ ω.1 j (Fin.castLE b.2.le i))) := by
      simp [fedcomStochStepGrad, fedcomLocalModel, fedcomLocalStep_eq_localPrefixModel, Wb]
    have heq_t (ω : (Fin m → Fin τ → Z) × (Fin m → Ξ)) :
        fedcomTrueStepGrad grad_f sg η w ω j b =
          grad_f (Wb (fun i : Fin b.1 ↦ ω.1 j (Fin.castLE b.2.le i))) := by
      simp [fedcomTrueStepGrad, fedcomLocalModel, fedcomLocalStep_eq_localPrefixModel, Wb]
    simp_rw [heq_s, heq_t]
    rw [integral_comp_measurePreserving hmp_b1 (u := fun p : (Fin b.1 → Z) × Z ↦ sg p.2 (Wb p.1))
        hsg_lp.aestronglyMeasurable,
      integral_prod _ (hsg_lp.integrable one_le_two)]
    simp_rw [hsg.unbiased]
    symm; exact integral_comp_measurePreserving hmp_b (u := fun z ↦ grad_f (Wb z))
      (hs.memLp_grad_comp hWb_lp).aestronglyMeasurable
  have hmean_srv : ∫ ω, fedcomServerComp sg quant η q w ω ∂P =
      (1 / (m : ℝ)) • ∑ j : Fin m, ∑ b : Fin τ,
        ∫ ω, fedcomTrueStepGrad grad_f sg η w ω j b ∂P := by
    let P_Z := Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin τ ↦ μ_Z
    let preZ (j : Fin m) (z : Fin m → Fin τ → Z) : EuclideanSpace ℝ (Fin d) :=
      ∑ b : Fin τ, sg (z j b) (fedcomLocalStep sg η w (z j) b.1 b.2.le)
    have hpre_z_lp (j : Fin m) : MemLp (preZ j) 2 P_Z :=
      (memLp_finsetSum _ fun b _ ↦ (stronglyMeasurable_and_memLp_stochStepZ
        (P₀ := Measure.dirac ()) hs hsg η (W₀ := fun _ : Unit ↦ w) stronglyMeasurable_const
        (memLp_const w) j b).2).comp_measurePreserving (measurePreserving_dirac_unit P_Z)
    have hmp_j (j : Fin m) : MeasurePreserving
        (Prod.map (id : (Fin m → Fin τ → Z) → _) (Function.eval j)) P (P_Z.prod μ_Ξ) := by
      dsimp only [P, fedcomRoundMeasure_def]
      exact (MeasurePreserving.id P_Z).prod (measurePreserving_eval (fun _ : Fin m ↦ μ_Ξ) j)
    have hcl_lp (j : Fin m) : MemLp (fun ω ↦ fedcomClientComp sg quant η q w ω j) 2 P :=
      ((hquant.unbiased (q j) (hq j)).memLp_prod_comp (hquant.meas (q j) (hq j))
        (hpre_z_lp j)).comp_measurePreserving (hmp_j j)
    have hcomp_eq (j : Fin m) : ∫ ω, fedcomClientComp sg quant η q w ω j ∂P =
        ∑ b : Fin τ, ∫ ω, fedcomTrueStepGrad grad_f sg η w ω j b ∂P := by
      have hCj := hquant.unbiased (q j) (hq j); have hCj_sm := hquant.meas (q j) (hq j)
      have hprod_lp := hCj.memLp_prod_comp hCj_sm (hpre_z_lp j)
      change ∫ x, quant (Prod.map id (Function.eval j) x).2 (q j)
        (preZ j (Prod.map id (Function.eval j) x).1) ∂P = _
      rw [integral_comp_measurePreserving (hmp_j j)
          (u := fun p : (Fin m → Fin τ → Z) × Ξ ↦ quant p.2 (q j) (preZ j p.1))
          hprod_lp.aestronglyMeasurable,
        hCj.integral_prod_comp_eq hCj_sm (hpre_z_lp j)]
      have hmp_fst : MeasurePreserving Prod.fst P P_Z := measurePreserving_fst_prod _ _
      rw [← integral_comp_measurePreserving hmp_fst
          (u := fun z ↦ preZ j z) (hpre_z_lp j).aestronglyMeasurable]
      change ∫ ω, fedcomClientPreComp sg η w ω j ∂P = _
      simp_rw [fedcomClientPreComp]
      rw [integral_finsetSum _ fun b _ ↦
        (stronglyMeasurable_and_memLp_fedcomStochStepGrad hs hsg η w j b).2.integrable one_le_two]
      exact Finset.sum_congr rfl fun b _ ↦ hmean_step j b
    dsimp only [fedcomServerComp]
    rw [integral_smul, integral_finsetSum _ fun j _ ↦ (hcl_lp j).integrable one_le_two]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ hcomp_eq j
  have hlhs_eq : -(∫ ω, ⟪grad_f w, fedcomServerComp sg quant η q w ω⟫ ∂P) =
      (1 / (2 * (m : ℝ))) * ∑ j : Fin m, ∑ b : Fin τ,
        ∫ ω, (-2 * ⟪grad_f w, fedcomTrueStepGrad grad_f sg η w ω j b⟫) ∂P := by
    rw [integral_inner_const_left (grad_f w) (hsrv_lp.integrable one_le_two), hmean_srv,
      real_inner_smul_right, inner_sum]
    simp_rw [inner_sum]
    have hjb (j : Fin m) (b : Fin τ) :
        ⟪grad_f w, ∫ ω, fedcomTrueStepGrad grad_f sg η w ω j b ∂P⟫ =
          ∫ ω, ⟪grad_f w, fedcomTrueStepGrad grad_f sg η w ω j b⟫ ∂P :=
      (integral_inner_const_left (grad_f w) ((hs.memLp_grad_comp
        (stronglyMeasurable_and_memLp_fedcomLocalModel (μ_Ξ := μ_Ξ) hs hsg η w j
          b.castSucc).2).integrable one_le_two)).symm
    simp_rw [hjb, integral_const_mul, ← Finset.mul_sum]; ring
  rw [hlhs_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply Finset.sum_le_sum; intro j _; apply Finset.sum_le_sum; intro b _
  have hg_lp := hs.memLp_grad_comp
    (stronglyMeasurable_and_memLp_fedcomLocalModel (μ_Ξ := μ_Ξ) hs hsg η w j b.castSucc).2
  have hg_sq : Integrable (fun ω ↦ ‖fedcomTrueStepGrad grad_f sg η w ω j b‖ ^ 2) P :=
    integrable_sq_of_memLp hg_lp
  have hw_lp : MemLp (fun ω ↦ w - fedcomLocalModel sg η w ω j b.castSucc) 2 P :=
    (memLp_const w).sub
      (stronglyMeasurable_and_memLp_fedcomLocalModel (μ_Ξ := μ_Ξ) hs hsg η w j b.castSucc).2
  have hw_sq := integrable_sq_of_memLp hw_lp
  have hin_int : Integrable (fun ω ↦ -2 * ⟪grad_f w, fedcomTrueStepGrad grad_f sg η w ω j b⟫) P :=
    (integrable_inner_of_memLp (memLp_const _) hg_lp).const_mul (-2)
  have hi_sub : Integrable (fun ω ↦ -‖grad_f w‖ ^ 2 - ‖fedcomTrueStepGrad grad_f sg η w ω j b‖ ^ 2)
      P := (integrable_const (-‖grad_f w‖ ^ 2)).sub hg_sq
  have hi_rhs : Integrable (fun ω ↦ -‖grad_f w‖ ^ 2 - ‖fedcomTrueStepGrad grad_f sg η w ω j b‖ ^ 2 +
      L ^ 2 * ‖w - fedcomLocalModel sg η w ω j b.castSucc‖ ^ 2) P :=
    hi_sub.add (hw_sq.const_mul (L ^ 2))
  refine (integral_mono hin_int hi_rhs fun ω ↦ ?_).trans_eq ?_
  · have hpol := norm_sub_sq_real (grad_f w) (fedcomTrueStepGrad grad_f sg η w ω j b)
    have hlip := pow_le_pow_left₀ (norm_nonneg _)
      (hs.smooth.lipschitz w (fedcomLocalModel sg η w ω j b.castSucc)) 2
    dsimp only [fedcomTrueStepGrad] at hpol ⊢; nlinarith
  · rw [integral_add hi_sub (hw_sq.const_mul _), integral_sub (integrable_const _) hg_sq,
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
end ServerLemmas

end Papers.arxiv_2301_04430
