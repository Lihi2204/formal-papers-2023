module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Duca, Eugenio Pozzoli,
   "Small-Time Controllability for the Nonlinear Schrödinger Equation on \(\mathbb{R}^N\) via
   Bilinear Electromagnetic Fields", arXiv:2307.15819v2, https://arxiv.org/abs/2307.15819v2, DOI:
   https://doi.org/10.1137/23m1590305. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15819.WellPosedness
public import Papers.arxiv_2307_15819.LinearSmallTime

import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Literal Eq. (2.4) Duhamel Kernel Discrepancy and Violation of Control Concatenation

This module formalizes the refutation of the literal Duhamel integral formula printed in
Proposition 2.1 (`prop:well`, eq. (2.4), `revised_ale_2.tex:296`) when combined with the control
concatenation law asserted in Section 6 (`revised_ale_2.tex:640`) of `arXiv:2307.15819`.

Literally interpreted, eq. (2.4) writes `\int_0^{t-\tau} u(s)\,ds` rather than
`\int_\tau^t u(s)\,ds` in the second propagator inside the Duhamel integral. For the genuine
`1`-dimensional linear case (`N = 1`, `s = 1 > 1/2`, `p = 1`, `\kappa = 0`) starting at
`\psi_0 = h_0 \in H^1(\mathbb{R}, \mathbb{C})`, concatenating `u = (1, 0)` on `[0, \delta]` with
`v_\delta = (0, 1/\delta)` on `(0, \delta]` gives distinct terminal states at `2\delta` for small
`\delta > 0`, since `\delta^{-1}(\psi^{\mathrm{lit}}_{v_\delta * u}(2\delta) -
\psi^{\mathrm{lit}}_{v_\delta}(\delta))` converges in `H^1` as `\delta \to 0^+` to a nonzero state.

## Main declarations

* `Papers.«arxiv-2307.15819».IsLiteralDuhamelSolution`: predicate for the literal eq. (2.4)
  Duhamel formula with momentum integral `\int_0^{t-\tau} u(s)\,ds`.
* `Papers.«arxiv-2307.15819».hermiteMultiSobolev_one_one_zero_ne_zero`: non-vacuity witness
  establishing `hermiteMultiSobolev 1 1 0 ≠ 0` in `H^1(\mathbb{R}, \mathbb{C})`.
* `Papers.«arxiv-2307.15819».eq24_literal_violates_concatenation`: refutation showing existence
  and uniqueness of literal solutions for `u`, `v_\delta`, and `v_\delta * u` together with
  `\psi_w(\delta + \delta) \ne \psi_v(\delta)` for some `\delta > 0`.

## Source correspondence

* Section 2 (`prop:well`, eq. (2.4), `revised_ale_2.tex:296`): literal Duhamel mild formulation.
* Section 6 (`sec:proof`, `revised_ale_2.tex:640`): control concatenation identity.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped SchwartzMap FourierTransform BesselPotentialSpace ENNReal NNReal Topology

namespace Papers.arxiv_2307_15819

/-! ### 1. Literal Eq. (2.4) Duhamel Predicate and API -/

/-- Literal Duhamel mild solution predicate corresponding to the printed formula in Proposition 2.1
(`prop:well`, eq. (2.4), `revised_ale_2.tex:296`), using `\int_0^{t-\tau} u(s)\,ds` in the
second propagator. -/
@[expose] def IsLiteralDuhamelSolution (N : ℕ) {s : ℝ} (hs : (N : ℝ) / 2 < s) (κ : ℝ) (p : ℕ)
    (ctrl : ControlLaw N) (ψ₀ : StateSpace N s) (T : ℝ) (ψ : ℝ → StateSpace N s) : Prop :=
  0 ≤ T ∧ ContinuousOn ψ (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T,
      ψ t = freePropagator N s t (controlMomentumIntegral N ctrl 0 t) ψ₀ +
        ∫ τ in (0 : ℝ)..t, (-Complex.I) •
          freePropagator N s (t - τ) (controlMomentumIntegral N ctrl 0 (t - τ))
            ((ctrl τ).1 • potentialMulOp N s (ψ τ) + nlsNonlin N hs κ p (ψ τ))

theorem isLiteralDuhamelSolution_def (N : ℕ) {s : ℝ} (hs : (N : ℝ) / 2 < s) (κ : ℝ) (p : ℕ)
    (ctrl : ControlLaw N) (ψ₀ : StateSpace N s) (T : ℝ) (ψ : ℝ → StateSpace N s) :
    IsLiteralDuhamelSolution N hs κ p ctrl ψ₀ T ψ =
      (0 ≤ T ∧ ContinuousOn ψ (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T,
          ψ t = freePropagator N s t (controlMomentumIntegral N ctrl 0 t) ψ₀ +
            ∫ τ in (0 : ℝ)..t, (-Complex.I) •
              freePropagator N s (t - τ) (controlMomentumIntegral N ctrl 0 (t - τ))
                ((ctrl τ).1 • potentialMulOp N s (ψ τ) + nlsNonlin N hs κ p (ψ τ))) :=
  rfl

@[simp]
theorem isLiteralDuhamelSolution_iff {N : ℕ} {s : ℝ} {hs : (N : ℝ) / 2 < s} {κ : ℝ} {p : ℕ}
    {ctrl : ControlLaw N} {ψ₀ : StateSpace N s} {T : ℝ} {ψ : ℝ → StateSpace N s} :
    IsLiteralDuhamelSolution N hs κ p ctrl ψ₀ T ψ ↔
      0 ≤ T ∧ ContinuousOn ψ (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T,
          ψ t = freePropagator N s t (controlMomentumIntegral N ctrl 0 t) ψ₀ +
            ∫ τ in (0 : ℝ)..t, (-Complex.I) •
              freePropagator N s (t - τ) (controlMomentumIntegral N ctrl 0 (t - τ))
                ((ctrl τ).1 • potentialMulOp N s (ψ τ) + nlsNonlin N hs κ p (ψ τ)) :=
  Iff.rfl

theorem IsLiteralDuhamelSolution.nonneg {N : ℕ} {s : ℝ} {hs : (N : ℝ) / 2 < s} {κ : ℝ} {p : ℕ}
    {ctrl : ControlLaw N} {ψ₀ : StateSpace N s} {T : ℝ} {ψ : ℝ → StateSpace N s}
    (hψ : IsLiteralDuhamelSolution N hs κ p ctrl ψ₀ T ψ) :
    0 ≤ T :=
  hψ.1

theorem IsLiteralDuhamelSolution.continuousOn {N : ℕ} {s : ℝ} {hs : (N : ℝ) / 2 < s} {κ : ℝ}
    {p : ℕ} {ctrl : ControlLaw N} {ψ₀ : StateSpace N s} {T : ℝ} {ψ : ℝ → StateSpace N s}
    (hψ : IsLiteralDuhamelSolution N hs κ p ctrl ψ₀ T ψ) :
    ContinuousOn ψ (Icc 0 T) :=
  hψ.2.1

theorem IsLiteralDuhamelSolution.duhamel {N : ℕ} {s : ℝ} {hs : (N : ℝ) / 2 < s} {κ : ℝ} {p : ℕ}
    {ctrl : ControlLaw N} {ψ₀ : StateSpace N s} {T : ℝ} {ψ : ℝ → StateSpace N s}
    (hψ : IsLiteralDuhamelSolution N hs κ p ctrl ψ₀ T ψ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ψ t = freePropagator N s t (controlMomentumIntegral N ctrl 0 t) ψ₀ +
      ∫ τ in (0 : ℝ)..t, (-Complex.I) •
        freePropagator N s (t - τ) (controlMomentumIntegral N ctrl 0 (t - τ))
          ((ctrl τ).1 • potentialMulOp N s (ψ τ) + nlsNonlin N hs κ p (ψ τ)) :=
  hψ.2.2 t ht

theorem IsLiteralDuhamelSolution.apply_zero {N : ℕ} {s : ℝ} {hs : (N : ℝ) / 2 < s} {κ : ℝ}
    {p : ℕ} {ctrl : ControlLaw N} {ψ₀ : StateSpace N s} {T : ℝ} {ψ : ℝ → StateSpace N s}
    (hψ : IsLiteralDuhamelSolution N hs κ p ctrl ψ₀ T ψ) :
    ψ 0 = ψ₀ := by
  have h0 := hψ.duhamel ⟨le_rfl, hψ.nonneg⟩
  have hmom : controlMomentumIntegral N ctrl 0 0 = 0 := by
    ext j
    simp [controlMomentumIntegral_def]
  simpa [hmom] using h0

/-! ### 2. Non-Vacuity and Pointwise Sobolev Evaluation -/

private theorem finrank_space_one_lt_two :
    (Module.finrank ℝ (Space 1) : ℝ) < 2 * (1 : ℝ) := by
  rw [finrank_euclideanSpace_fin]
  norm_num

private def evalZeroCLM : ZeroAtInftyContinuousMap (Space 1) ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun f ↦ by
      rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact BoundedContinuousFunction.norm_coe_le_norm f.toBCF 0

/-- Non-vacuity of the ground-state Hermite initial datum
`\psi_0 = h_0 \in H^1(\mathbb{R}, \mathbb{C})`. -/
theorem hermiteMultiSobolev_one_one_zero_ne_zero :
    hermiteMultiSobolev 1 1 0 ≠ 0 := by
  intro h0
  have hev := congrArg
    (fun ψ : StateSpace 1 1 ↦
      BesselPotentialSpace.toZeroAtInftyCLM finrank_space_one_lt_two ψ 0) h0
  rw [ContinuousLinearMap.map_zero, FunLike.coe_zero, Pi.zero_apply] at hev
  change BesselPotentialSpace.toZeroAtInftyCLM finrank_space_one_lt_two
      (SchwartzMap.toBesselPotentialSpaceCLM 1 2 (hermiteMultiSchwartz 1 0)) 0 = 0 at hev
  rw [BesselPotentialSpace.toZeroAtInftyCLM_toBesselPotentialSpaceCLM,
    hermiteMultiSchwartz_apply, hermiteMulti_zero_eq, norm_zero, sq, zero_mul, neg_zero, zero_div,
    Real.exp_zero, mul_one] at hev
  exact (Real.rpow_pos_of_pos Real.pi_pos _).ne' (Complex.ofReal_eq_zero.mp hev)

private def hermiteZeroSqSchwartz : 𝓢(Space 1, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (hermiteMultiSchwartz 1 0 : Space 1 → ℂ) (hermiteMultiSchwartz 1 0)

private theorem hermiteZeroSqSchwartz_apply (x : Space 1) :
    hermiteZeroSqSchwartz x = (hermiteMulti 1 0 x : ℂ) ^ 2 := by
  rw [hermiteZeroSqSchwartz,
    SchwartzMap.smulLeftCLM_apply_apply (hermiteMultiSchwartz 1 0).hasTemperateGrowth,
    hermiteMultiSchwartz_apply, smul_eq_mul, sq]

private theorem potentialMulOp_hermiteMultiSobolev_zero :
    potentialMulOp 1 1 (hermiteMultiSobolev 1 1 0) =
      SchwartzMap.toBesselPotentialSpaceCLM 1 2 hermiteZeroSqSchwartz := by
  refine BesselPotentialSpace.ext (DFunLike.ext _ _ fun g ↦ ?_)
  change (BesselPotentialSpace.smulLeftCLM 1 (hermiteMultiSchwartz 1 0)
      (SchwartzMap.toBesselPotentialSpaceCLM 1 2 (hermiteMultiSchwartz 1 0))).toDistr g =
    (SchwartzMap.toBesselPotentialSpaceCLM 1 2 hermiteZeroSqSchwartz).toDistr g
  rw [BesselPotentialSpace.toDistr_smulLeftCLM,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    TemperedDistribution.smulLeftCLM_apply_apply]
  change ∫ x : Space 1,
      (SchwartzMap.smulLeftCLM ℂ (hermiteMultiSchwartz 1 0 : Space 1 → ℂ) g) x •
        (hermiteMultiSchwartz 1 0) x =
      ∫ x : Space 1, g x • hermiteZeroSqSchwartz x
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [SchwartzMap.smulLeftCLM_apply_apply (hermiteMultiSchwartz 1 0).hasTemperateGrowth,
    hermiteZeroSqSchwartz_apply, hermiteMultiSchwartz_apply, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, sq]
  ring

private theorem toZeroAtInftyCLM_freePropagator_zero_schwartz (b : Fin 1 → ℝ) (φ : 𝓢(Space 1, ℂ))
    (x : Space 1) :
    BesselPotentialSpace.toZeroAtInftyCLM finrank_space_one_lt_two
        (freePropagator 1 1 0 b (SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ)) x =
      φ (x + WithLp.toLp 2 b) := by
  let vb : Space 1 := WithLp.toLp 2 b
  let mp := MeasureTheory.measurePreserving_add_right volume vb
  let φ_shift : Lp ℂ 2 (volume : Measure (Space 1)) :=
    Lp.compMeasurePreserving (fun y : Space 1 ↦ y + vb) mp (φ.toLp 2 volume)
  have hshift_ae : (φ_shift : Space 1 → ℂ) =ᵐ[volume] fun y : Space 1 ↦ φ (y + vb) := by
    filter_upwards [Lp.coeFn_compMeasurePreserving (φ.toLp 2 volume) mp,
      mp.quasiMeasurePreserving.ae_eq_comp (φ.coeFn_toLp 2 volume)] with y h1 h2
    exact h1.trans h2
  have hint_shift : Integrable (fun y : Space 1 ↦ φ (y + vb)) volume :=
    (mp.integrable_comp_emb (Homeomorph.addRight vb).measurableEmbedding).mpr φ.integrable
  have hmem_shift : MemLp (fun y : Space 1 ↦ φ (y + vb)) 2 volume :=
    (Lp.memLp φ_shift).ae_eq hshift_ae
  have hft_shift : (𝓕 φ_shift : Lp ℂ 2 volume) =ᵐ[volume]
      fun ξ : Space 1 ↦ ∫ y : Space 1, Real.fourierChar (-inner ℝ y ξ) • φ (y + vb) := by
    rw [Lp.ext (hshift_ae.trans hmem_shift.coeFn_toLp.symm)]
    filter_upwards [hint_shift.coeFn_fourier_toLp hmem_shift] with ξ hξ
    rw [hξ, Real.fourier_eq]
  have hphase_eq :
      TauCeti.phasePropagator ℂ (driftTransportSymbol 1 0 b) 1 (φ.toLp 2 volume) = φ_shift := by
    refine (Lp.fourierTransformₗᵢ (Space 1) ℂ).injective (Lp.ext ?_)
    filter_upwards [TauCeti.coeFn_fourier_phasePropagator (F := ℂ)
        (driftTransportSymbol 1 0 b) 1 (φ.toLp 2 volume),
      hft_shift, (𝓕 φ).coeFn_toLp 2 volume] with ξ h1 h2 h3
    change (𝓕 (TauCeti.phasePropagator ℂ (driftTransportSymbol 1 0 b) 1 (φ.toLp 2 volume)) :
        Lp ℂ 2 volume) ξ = (𝓕 φ_shift : Lp ℂ 2 volume) ξ
    rw [h1, h2, SchwartzMap.toLp_fourier_eq, h3]
    have hchange : (∫ y : Space 1, Real.fourierChar (-inner ℝ y ξ) • φ (y + vb)) =
        ∫ z : Space 1, Real.fourierChar (-inner ℝ (z - vb) ξ) • φ z := by
      simpa only [add_sub_cancel_right] using integral_add_right_eq_self (μ := volume)
        (fun z : Space 1 ↦ Real.fourierChar (-inner ℝ (z - vb) ξ) • φ z) vb
    rw [hchange, SchwartzMap.fourier_coe, Real.fourier_eq]
    have hphase : ∀ z : Space 1,
        Real.fourierChar (-inner ℝ (z - vb) ξ) • φ z =
          Complex.exp (((2 * Real.pi * ∑ j : Fin 1, b j * ξ j : ℝ) : ℂ) * Complex.I) *
            (Real.fourierChar (-inner ℝ z ξ) • φ z) := by
      intro z
      rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul,
        Real.fourierChar_apply, Real.fourierChar_apply, ← mul_assoc, ← Complex.exp_add]
      congr 2
      have hinner : inner ℝ vb ξ = ∑ j : Fin 1, b j * ξ j := by
        rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [vb, mul_comm]
      rw [inner_sub_left, neg_sub, hinner]; push_cast; ring
    simp_rw [hphase]
    rw [integral_const_mul, TauCeti.phaseSymbol_apply, one_mul, driftTransportSymbol_apply,
      smul_eq_mul]
    congr 2; push_cast; ring
  have hae :
      (BesselPotentialSpace.toZeroAtInftyCLM finrank_space_one_lt_two
        (freePropagator 1 1 0 b (SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ)) : Space 1 → ℂ) =ᵐ[
          volume]
        fun y : Space 1 ↦ φ (y + vb) := by
    have hfp : freePropagator 1 1 0 b (SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ) =
        BesselPotentialSpace.phasePropagator 1 (driftTransportSymbol 1 0 b) 1
          (SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ) := rfl
    have hinc_lp :
        (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (freePropagator 1 1 0 b (SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ))).toLp =
          φ_shift := by
      rw [hfp, BesselPotentialSpace.inclusion_phasePropagator,
        BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
        BesselPotentialSpace.toLp_phasePropagator, SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero,
        hphase_eq]
    filter_upwards [BesselPotentialSpace.inclusion_toLp_ae_eq_toZeroAtInftyCLM
        finrank_space_one_lt_two (by norm_num : (0 : ℝ) ≤ 1)
        (freePropagator 1 1 0 b (SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ)),
      hshift_ae] with y hy hsh
    rw [← hy, hinc_lp, hsh]
  exact congrFun ((Continuous.ae_eq_iff_eq volume
    (BesselPotentialSpace.toZeroAtInftyCLM finrank_space_one_lt_two _).continuous
    (φ.continuous.comp (continuous_id.add continuous_const))).1 hae) x

/-! ### 3. Explicit Literal Solutions for `u`, `v_δ`, and `v_δ * u` -/

private theorem nlsNonlin_zero (N : ℕ) {s : ℝ} (hs : (N : ℝ) / 2 < s) (p : ℕ)
    (ψ : StateSpace N s) : nlsNonlin N hs 0 p ψ = 0 := by
  rw [← norm_le_zero_iff]
  simpa using norm_nlsNonlin_le hs 0 p ψ

private theorem real_zero_smul (N : ℕ) (s : ℝ) (ψ : StateSpace N s) : (0 : ℝ) • ψ = 0 :=
  BesselPotentialSpace.ext (DFunLike.ext _ _ fun g ↦ by
    rw [BesselPotentialSpace.toDistr_smul, BesselPotentialSpace.toDistr_zero]
    simp)

private theorem real_one_smul (N : ℕ) (s : ℝ) (ψ : StateSpace N s) : (1 : ℝ) • ψ = ψ :=
  one_smul ℝ ψ

private theorem continuousOn_freePropagator_comp {α : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] {N : ℕ} {s : ℝ} {S : Set α}
    {a : α → ℝ} (ha : ContinuousOn a S)
    {b : α → Fin N → ℝ} (hb : ContinuousOn b S)
    {φ : α → StateSpace N s} (hφ : ContinuousOn φ S) :
    ContinuousOn (fun x ↦ freePropagator N s (a x) (b x) (φ x)) S := by
  intro x₀ hx₀
  have hU : Tendsto (fun x ↦ freePropagator N s (a x) (b x) (φ x₀)) (𝓝[S] x₀)
      (𝓝 (freePropagator N s (a x₀) (b x₀) (φ x₀))) :=
    tendsto_freePropagator_apply N s (ha x₀ hx₀) (hb x₀ hx₀) (φ x₀)
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun x ↦
      ‖φ x - φ x₀‖ +
        ‖freePropagator N s (a x) (b x) (φ x₀) - freePropagator N s (a x₀) (b x₀) (φ x₀)‖)
      (𝓝[S] x₀) (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (hφ x₀ hx₀)).add
      (tendsto_iff_norm_sub_tendsto_zero.mp hU)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) hlim
  rw [show freePropagator N s (a x) (b x) (φ x) - freePropagator N s (a x₀) (b x₀) (φ x₀) =
    freePropagator N s (a x) (b x) (φ x - φ x₀) +
      (freePropagator N s (a x) (b x) (φ x₀) - freePropagator N s (a x₀) (b x₀) (φ x₀)) by
    rw [map_sub]; abel]
  exact (norm_add_le _ _).trans_eq (by rw [norm_freePropagator_apply])

private theorem controlMomentumIntegral_constControl (N : ℕ) (u₀ : ℝ) (c : Fin N → ℝ)
    (a b : ℝ) :
    controlMomentumIntegral N (constControl N u₀ c) a b = fun j ↦ (b - a) * c j := by
  ext j; simp [controlMomentumIntegral_def]

private theorem controlMomentumIntegral_concat_of_le (δ : ℝ) {a : ℝ} (ha0 : 0 ≤ a) (haδ : a ≤ δ) :
    controlMomentumIntegral 1
      (concatControl 1 δ (constControl 1 1 0) (constControl 1 0 (fun _ ↦ 1 / δ))) 0 a = 0 := by
  ext j
  rw [controlMomentumIntegral_def, Pi.zero_apply]
  have heq : EqOn (fun r ↦
      (concatControl 1 δ (constControl 1 1 0) (constControl 1 0 (fun _ ↦ 1 / δ)) r).2 j)
      (fun _ ↦ (0 : ℝ)) (uIcc 0 a) := fun r hr ↦ by
    rw [uIcc_of_le ha0] at hr
    dsimp only; rw [concatControl_apply_of_le (hr.2.trans haδ)]; rfl
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]

private theorem controlMomentumIntegral_concat_of_ge {δ : ℝ} (hδ : 0 < δ) {a : ℝ} (hδa : δ ≤ a) :
    controlMomentumIntegral 1
      (concatControl 1 δ (constControl 1 1 0) (constControl 1 0 (fun _ ↦ 1 / δ))) 0 a =
      fun _ ↦ (a - δ) / δ := by
  let w := concatControl 1 δ (constControl 1 1 0) (constControl 1 0 (fun _ ↦ 1 / δ))
  ext j
  rw [controlMomentumIntegral_def]
  have hint1 : IntervalIntegrable (fun r ↦ (w r).2 j) volume 0 δ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hδ.le).mpr
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le hδ.le).mp
        (intervalIntegrable_const (c := (0 : ℝ)))).congr_fun
        (fun r hr ↦ by simp [w, concatControl_apply_of_le hr.2.le]) measurableSet_Ioo)
  have hint2 : IntervalIntegrable (fun r ↦ (w r).2 j) volume δ a :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hδa).mpr
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le hδa).mp
        (intervalIntegrable_const (c := 1 / δ))).congr_fun
        (fun r hr ↦ by simp [w, concatControl_apply_of_gt hr.1]) measurableSet_Ioo)
  have hI1 : ∫ r in (0 : ℝ)..δ, (w r).2 j = 0 :=
    congrArg (fun f : Fin 1 → ℝ ↦ f j)
      (controlMomentumIntegral_concat_of_le δ (a := δ) hδ.le le_rfl)
  have hI2 : ∫ r in δ..a, (w r).2 j = (a - δ) / δ := by
    have hset : (∫ r in Ioo δ a, (w r).2 j) = ∫ _ in Ioo δ a, (1 / δ : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by simp [w, concatControl_apply_of_gt hr.1]
    rw [intervalIntegral.integral_of_le hδa, ← setIntegral_congr_set Ioo_ae_eq_Ioc, hset,
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hδa]
    simp [div_eq_mul_inv]
  exact (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm.trans
    (by rw [hI1, zero_add, hI2])

private theorem controlMomentumIntegral_concat_nonneg {δ : ℝ} (hδ : 0 < δ) {a : ℝ} (ha : 0 ≤ a) :
    controlMomentumIntegral 1
      (concatControl 1 δ (constControl 1 1 0) (constControl 1 0 (fun _ ↦ 1 / δ))) 0 a =
      fun _ ↦ max 0 (a - δ) / δ := by
  rcases le_total a δ with hle | hge
  · rw [controlMomentumIntegral_concat_of_le δ ha hle, max_eq_left (sub_nonpos.mpr hle), zero_div]
    rfl
  · rw [controlMomentumIntegral_concat_of_ge hδ hge, max_eq_right (sub_nonneg.mpr hge)]

private theorem isLiteralDuhamelSolution_u_iff_isNlsMildSolution {hs : ((1 : ℕ) : ℝ) / 2 < (1 : ℝ)}
    (ψ₀ : StateSpace 1 1) (T : ℝ) (ψ : ℝ → StateSpace 1 1) :
    IsLiteralDuhamelSolution 1 hs 0 1 (constControl 1 1 0) ψ₀ T ψ ↔
      IsNlsMildSolution 1 hs 0 1 (constControl 1 1 0) ψ₀ T ψ := by
  have hmom : ∀ a b : ℝ, controlMomentumIntegral 1 (constControl 1 1 0) a b = 0 := fun a b ↦ by
    ext j; simp [controlMomentumIntegral_constControl]
  simp only [isLiteralDuhamelSolution_iff, isNlsMildSolution_iff, nlsRhs_def,
    controlPropagator_def, hmom, sub_zero]

private theorem isLiteralDuhamelSolution_u_lin {hs : ((1 : ℕ) : ℝ) / 2 < (1 : ℝ)}
    (ψ₀ : StateSpace 1 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsLiteralDuhamelSolution 1 hs 0 1 (constControl 1 1 0) ψ₀ δ
      (fun t ↦ linearPotentialPropagator 1 1 1 t ψ₀) := by
  refine ⟨hδ, (continuousOn_linearPotentialPropagator_apply 1 1 1 ψ₀).mono fun _ h ↦ h.1,
    fun t ht ↦ ?_⟩
  have hmom : ∀ a b : ℝ, controlMomentumIntegral 1 (constControl 1 1 0) a b = 0 := fun a b ↦ by
    ext j; simp [controlMomentumIntegral_constControl]
  dsimp only
  rw [hmom, linearPotentialPropagator_duhamel 1 1 1 ψ₀ ht.1]
  congr 1
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [hmom, constControl_apply, nlsNonlin_zero, add_zero]

private theorem eqOn_linearPotentialPropagator_of_isLiteralDuhamelSolution_u
    {hs : ((1 : ℕ) : ℝ) / 2 < (1 : ℝ)} (ψ₀ : StateSpace 1 1) {δ : ℝ} (hδ : 0 ≤ δ)
    {ψ_u : ℝ → StateSpace 1 1}
    (hψ_u : IsLiteralDuhamelSolution 1 hs 0 1 (constControl 1 1 0) ψ₀ δ ψ_u) :
    EqOn ψ_u (fun t ↦ linearPotentialPropagator 1 1 1 t ψ₀) (Icc 0 δ) := by
  have hpw := IsPiecewiseConstantOn.const hδ 1 (0 : Fin 1 → ℝ)
  exact isNlsMildSolution_unique hpw.intervalIntegrable.1 hpw.intervalIntegrable.2
    ((isLiteralDuhamelSolution_u_iff_isNlsMildSolution ψ₀ δ ψ_u).mp hψ_u)
    ((isLiteralDuhamelSolution_u_iff_isNlsMildSolution ψ₀ δ _).mp
      (isLiteralDuhamelSolution_u_lin ψ₀ hδ))

private theorem exists_and_eval_isLiteralDuhamelSolution_v {hs : ((1 : ℕ) : ℝ) / 2 < (1 : ℝ)}
    (φ₀ : StateSpace 1 1) {δ : ℝ} (hδ : 0 < δ) :
    (∃ ψ_v, IsLiteralDuhamelSolution 1 hs 0 1 (constControl 1 0 (fun _ ↦ 1 / δ)) φ₀ δ ψ_v) ∧
      ∀ ψ_v, IsLiteralDuhamelSolution 1 hs 0 1 (constControl 1 0 (fun _ ↦ 1 / δ)) φ₀ δ ψ_v →
        ψ_v δ = freePropagator 1 1 δ (fun _ ↦ 1) φ₀ := by
  let v := constControl 1 0 (fun _ ↦ 1 / δ)
  have hmom : ∀ t : ℝ, controlMomentumIntegral 1 v 0 t = fun _ ↦ t / δ := fun t ↦ by
    ext j; simp [v, controlMomentumIntegral_constControl, div_eq_mul_inv]
  have hcont : ContinuousOn (fun t : ℝ ↦ freePropagator 1 1 t (fun _ ↦ t / δ) φ₀) (Icc 0 δ) :=
    continuousOn_freePropagator_comp continuousOn_id
      (continuousOn_pi.mpr fun _ ↦ (continuous_id.div_const δ).continuousOn) continuousOn_const
  refine ⟨⟨fun t ↦ freePropagator 1 1 t (fun _ ↦ t / δ) φ₀, hδ.le, hcont, fun t _ ↦ ?_⟩,
      fun ψ_v hψ_v ↦ ?_⟩
  · dsimp only [v]
    rw [hmom t]
    simp_rw [constControl_apply, real_zero_smul, nlsNonlin_zero, add_zero, map_zero, smul_zero,
      intervalIntegral.integral_zero, add_zero]
  · have hdt := hψ_v.duhamel ⟨hδ.le, le_rfl⟩
    simp_rw [constControl_apply, real_zero_smul, nlsNonlin_zero, add_zero, map_zero, smul_zero,
      intervalIntegral.integral_zero, add_zero] at hdt
    change ψ_v δ = freePropagator 1 1 δ (controlMomentumIntegral 1 v 0 δ) φ₀ at hdt
    rwa [hmom δ, div_self hδ.ne'] at hdt

private def wEx (δ : ℝ) (ψ₀ : StateSpace 1 1) (t : ℝ) : StateSpace 1 1 :=
  let w := concatControl 1 δ (constControl 1 1 0) (constControl 1 0 (fun _ ↦ 1 / δ))
  let ψ_u : ℝ → StateSpace 1 1 := fun r ↦ linearPotentialPropagator 1 1 1 r ψ₀
  freePropagator 1 1 t (controlMomentumIntegral 1 w 0 t) ψ₀ +
    ∫ τ in (0 : ℝ)..(min t δ), (-Complex.I) •
      freePropagator 1 1 (t - τ) (controlMomentumIntegral 1 w 0 (t - τ))
        (potentialMulOp 1 1 (ψ_u τ))

private theorem wEx_eq_of_le (δ : ℝ) (ψ₀ : StateSpace 1 1) {t : ℝ}
    (ht0 : 0 ≤ t) (htδ : t ≤ δ) :
    wEx δ ψ₀ t = linearPotentialPropagator 1 1 1 t ψ₀ := by
  dsimp only [wEx]
  rw [min_eq_left htδ, controlMomentumIntegral_concat_of_le δ ht0 htδ,
    linearPotentialPropagator_duhamel 1 1 1 ψ₀ ht0]
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le ht0] at hτ
  rw [controlMomentumIntegral_concat_of_le δ (sub_nonneg.mpr hτ.2) (by linarith [hτ.1, htδ])]
  simp only [real_one_smul]

private def concatKernel (δ : ℝ) (ψ₀ : StateSpace 1 1) (t τ : ℝ) : StateSpace 1 1 :=
  (-Complex.I) • freePropagator 1 1 (t - τ) (fun _ ↦ max 0 ((t - τ) - δ) / δ)
    (potentialMulOp 1 1 (linearPotentialPropagator 1 1 1 (max 0 τ) ψ₀))

private theorem continuous_concatKernel (δ : ℝ) (ψ₀ : StateSpace 1 1) :
    Continuous (Function.uncurry (concatKernel δ ψ₀)) := by
  have hb : ContinuousOn (fun p : ℝ × ℝ ↦ (fun _ : Fin 1 ↦ max 0 ((p.1 - p.2) - δ) / δ)) univ :=
    continuousOn_pi.mpr fun _ ↦
      (by fun_prop : Continuous (fun p : ℝ × ℝ ↦ max 0 ((p.1 - p.2) - δ) / δ)).continuousOn
  have hψ : ContinuousOn (fun p : ℝ × ℝ ↦
      potentialMulOp 1 1 (linearPotentialPropagator 1 1 1 (max 0 p.2) ψ₀)) univ :=
    (potentialMulOp 1 1).continuous.comp_continuousOn
      ((continuousOn_linearPotentialPropagator_apply 1 1 1 ψ₀).comp
        (continuous_const.max continuous_snd).continuousOn fun _ _ ↦ le_max_left _ _)
  exact (continuous_const : Continuous (fun _ : ℝ × ℝ ↦ (-Complex.I : ℂ))).smul
    (continuousOn_univ.mp (continuousOn_freePropagator_comp
      (continuous_fst.sub continuous_snd).continuousOn hb hψ))

private theorem concatKernel_eq {δ : ℝ} (hδ : 0 < δ) (ψ₀ : StateSpace 1 1) {t τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) :
    let w := concatControl 1 δ (constControl 1 1 0) (constControl 1 0 (fun _ ↦ 1 / δ))
    concatKernel δ ψ₀ t τ =
      (-Complex.I) • freePropagator 1 1 (t - τ) (controlMomentumIntegral 1 w 0 (t - τ))
        (potentialMulOp 1 1 (linearPotentialPropagator 1 1 1 τ ψ₀)) := by
  dsimp only [concatKernel]
  rw [max_eq_right hτ0, controlMomentumIntegral_concat_nonneg hδ (sub_nonneg.mpr hτt)]

private theorem integral_concat_eq_of_eqOn {hs : ((1 : ℕ) : ℝ) / 2 < (1 : ℝ)}
    (ψ₀ : StateSpace 1 1) {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (hδt : δ ≤ t)
    {ψ : ℝ → StateSpace 1 1}
    (heq : EqOn ψ (fun r ↦ linearPotentialPropagator 1 1 1 r ψ₀) (Icc 0 δ)) :
    let w := concatControl 1 δ (constControl 1 1 0) (constControl 1 0 (fun _ ↦ 1 / δ))
    (∫ τ in (0 : ℝ)..t, (-Complex.I) •
      freePropagator 1 1 (t - τ) (controlMomentumIntegral 1 w 0 (t - τ))
        ((w τ).1 • potentialMulOp 1 1 (ψ τ) + nlsNonlin 1 hs 0 1 (ψ τ))) =
      ∫ τ in (0 : ℝ)..δ, (-Complex.I) •
        freePropagator 1 1 (t - τ) (controlMomentumIntegral 1 w 0 (t - τ))
          (potentialMulOp 1 1 (linearPotentialPropagator 1 1 1 τ ψ₀)) := by
  let w := concatControl 1 δ (constControl 1 1 0) (constControl 1 0 (fun _ ↦ 1 / δ))
  let F : ℝ → StateSpace 1 1 := fun τ ↦ (-Complex.I) •
    freePropagator 1 1 (t - τ) (controlMomentumIntegral 1 w 0 (t - τ))
      ((w τ).1 • potentialMulOp 1 1 (ψ τ) + nlsNonlin 1 hs 0 1 (ψ τ))
  have hK_slice : IntervalIntegrable (concatKernel δ ψ₀ t) volume 0 δ :=
    ((continuous_concatKernel δ ψ₀).comp (continuous_const.prodMk continuous_id)).intervalIntegrable
      0 δ
  have hint1 : IntervalIntegrable F volume 0 δ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hδ.le).mpr
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le hδ.le).mp hK_slice).congr_fun
        (fun τ hτ ↦ by
          dsimp only [F, w]
          rw [concatKernel_eq hδ ψ₀ hτ.1.le (hτ.2.le.trans hδt),
            heq ⟨hτ.1.le, hτ.2.le⟩, nlsNonlin_zero, add_zero, concatControl_apply_of_le hτ.2.le,
            constControl_apply]
          dsimp only; rw [real_one_smul])
        measurableSet_Ioo)
  have hint2 : IntervalIntegrable F volume δ t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hδt).mpr
      ((integrableOn_zero (μ := volume)).congr_fun (fun τ hτ ↦ by
        dsimp only [F, w]
        rw [concatControl_apply_of_gt hτ.1, constControl_apply]
        dsimp only; rw [real_zero_smul, nlsNonlin_zero, add_zero, map_zero, smul_zero])
        measurableSet_Ioo)
  have hI1 : (∫ τ in (0 : ℝ)..δ, F τ) = ∫ τ in (0 : ℝ)..δ, (-Complex.I) •
      freePropagator 1 1 (t - τ) (controlMomentumIntegral 1 w 0 (t - τ))
        (potentialMulOp 1 1 (linearPotentialPropagator 1 1 1 τ ψ₀)) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hδ.le] at hτ
    dsimp only [F, w]
    rw [heq hτ, nlsNonlin_zero, add_zero, concatControl_apply_of_le hτ.2, constControl_apply]
    dsimp only; rw [real_one_smul]
  have hI2 : (∫ τ in δ..t, F τ) = 0 := by
    rw [intervalIntegral.integral_of_le hδt, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
    dsimp only [F, w]
    rw [concatControl_apply_of_gt hτ.1, constControl_apply]
    dsimp only; rw [real_zero_smul, nlsNonlin_zero, add_zero, map_zero, smul_zero]
  exact (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm.trans
    (by rw [hI1, hI2, add_zero])

private theorem exists_and_eval_isLiteralDuhamelSolution_w {hs : ((1 : ℕ) : ℝ) / 2 < (1 : ℝ)}
    (ψ₀ : StateSpace 1 1) {δ : ℝ} (hδ : 0 < δ) :
    let w := concatControl 1 δ (constControl 1 1 0) (constControl 1 0 (fun _ ↦ 1 / δ))
    IsLiteralDuhamelSolution 1 hs 0 1 w ψ₀ (δ + δ) (wEx δ ψ₀) ∧
      ∀ ψ_w, IsLiteralDuhamelSolution 1 hs 0 1 w ψ₀ (δ + δ) ψ_w →
        ψ_w (δ + δ) = wEx δ ψ₀ (δ + δ) := by
  let w := concatControl 1 δ (constControl 1 1 0) (constControl 1 0 (fun _ ↦ 1 / δ))
  let ψ_u : ℝ → StateSpace 1 1 := fun r ↦ linearPotentialPropagator 1 1 1 r ψ₀
  have hcont_I : ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..δ, concatKernel δ ψ₀ t τ)
      (Icc δ (δ + δ)) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_concatKernel δ ψ₀) 0 δ).continuousOn
  have hcont_wEx : ContinuousOn (wEx δ ψ₀) (Icc 0 (δ + δ)) := by
    have h1 : ContinuousOn (wEx δ ψ₀) (Icc 0 δ) :=
      ((continuousOn_linearPotentialPropagator_apply 1 1 1 ψ₀).mono
        fun _ (h : _ ∈ Icc 0 δ) ↦ h.1).congr fun t ht ↦ wEx_eq_of_le δ ψ₀ ht.1 ht.2
    have hmom_c : ContinuousOn (fun t : ℝ ↦ controlMomentumIntegral 1 w 0 t) (Icc δ (δ + δ)) := by
      refine continuousOn_pi.mpr fun _ ↦ ?_
      have hc : Continuous (fun t : ℝ ↦ max 0 (t - δ) / δ) := by fun_prop
      refine hc.continuousOn.congr fun t ht ↦ ?_
      dsimp only [w]; rw [controlMomentumIntegral_concat_nonneg hδ (hδ.le.trans ht.1)]
    have h0_cont : ContinuousOn (fun t : ℝ ↦
        freePropagator 1 1 t (controlMomentumIntegral 1 w 0 t) ψ₀) (Icc δ (δ + δ)) :=
      continuousOn_freePropagator_comp continuousOn_id hmom_c continuousOn_const
    have h2 : ContinuousOn (wEx δ ψ₀) (Icc δ (δ + δ)) :=
      (h0_cont.add hcont_I).congr fun t ht ↦ by
        have hint_t :
            (∫ τ in (0 : ℝ)..δ, (-Complex.I) • freePropagator 1 1 (t - τ)
              (controlMomentumIntegral 1 w 0 (t - τ)) (potentialMulOp 1 1 (ψ_u τ))) =
            ∫ τ in (0 : ℝ)..δ, concatKernel δ ψ₀ t τ := by
          refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
          rw [uIcc_of_le hδ.le] at hτ
          exact (concatKernel_eq hδ ψ₀ hτ.1 (hτ.2.trans ht.1)).symm
        change wEx δ ψ₀ t = freePropagator 1 1 t (controlMomentumIntegral 1 w 0 t) ψ₀ +
          ∫ τ in (0 : ℝ)..δ, concatKernel δ ψ₀ t τ
        rw [← hint_t]; dsimp only [wEx]; rw [min_eq_right ht.1]
    rw [← Icc_union_Icc_eq_Icc hδ.le (by linarith)]
    exact ContinuousOn.union_of_isClosed h1 h2 isClosed_Icc isClosed_Icc
  constructor
  · refine ⟨by linarith, hcont_wEx, fun t ht ↦ ?_⟩
    by_cases htδ : t ≤ δ
    · have hint_eq :
          (∫ τ in (0 : ℝ)..t, (-Complex.I) •
            freePropagator 1 1 (t - τ) (controlMomentumIntegral 1 w 0 (t - τ))
              ((w τ).1 • potentialMulOp 1 1 (wEx δ ψ₀ τ) + nlsNonlin 1 hs 0 1 (wEx δ ψ₀ τ))) =
            ∫ τ in (0 : ℝ)..t, (-Complex.I) •
              freePropagator 1 1 (t - τ) (controlMomentumIntegral 1 w 0 (t - τ))
                (potentialMulOp 1 1 (ψ_u τ)) := by
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [uIcc_of_le ht.1] at hτ
        rw [wEx_eq_of_le δ ψ₀ hτ.1 (hτ.2.trans htδ), nlsNonlin_zero, add_zero]
        dsimp only [w]
        rw [concatControl_apply_of_le (hτ.2.trans htδ), constControl_apply, real_one_smul]
      rw [hint_eq]; dsimp only [wEx]; rw [min_eq_left htδ]
    · push Not at htδ
      have hsplit := integral_concat_eq_of_eqOn (hs := hs) ψ₀ hδ htδ.le
        (fun τ hτ ↦ wEx_eq_of_le δ ψ₀ hτ.1 hτ.2)
      change wEx δ ψ₀ t =
        freePropagator 1 1 t (controlMomentumIntegral 1 w 0 t) ψ₀ +
          ∫ τ in (0 : ℝ)..t, (-Complex.I) •
            freePropagator 1 1 (t - τ) (controlMomentumIntegral 1 w 0 (t - τ))
              ((w τ).1 • potentialMulOp 1 1 (wEx δ ψ₀ τ) + nlsNonlin 1 hs 0 1 (wEx δ ψ₀ τ))
      rw [hsplit]; dsimp only [wEx]; rw [min_eq_right htδ.le]
  · intro ψ_w hψ_w
    have hψ_w_u : IsLiteralDuhamelSolution 1 hs 0 1 (constControl 1 1 0) ψ₀ δ ψ_w := by
      refine ⟨hδ.le, hψ_w.continuousOn.mono (Icc_subset_Icc_right (by linarith)), fun t ht ↦ ?_⟩
      have hdt := hψ_w.duhamel ⟨ht.1, ht.2.trans (by linarith)⟩
      have hmom_t : controlMomentumIntegral 1 w 0 t =
          controlMomentumIntegral 1 (constControl 1 1 0) 0 t := by
        rw [controlMomentumIntegral_concat_of_le δ ht.1 ht.2, controlMomentumIntegral_constControl]
        ext j; simp
      have hint_eq :
          (∫ τ in (0 : ℝ)..t, (-Complex.I) •
            freePropagator 1 1 (t - τ) (controlMomentumIntegral 1 w 0 (t - τ))
              ((w τ).1 • potentialMulOp 1 1 (ψ_w τ) + nlsNonlin 1 hs 0 1 (ψ_w τ))) =
            ∫ τ in (0 : ℝ)..t, (-Complex.I) •
              freePropagator 1 1 (t - τ)
                (controlMomentumIntegral 1 (constControl 1 1 0) 0 (t - τ))
                ((constControl 1 1 0 τ).1 • potentialMulOp 1 1 (ψ_w τ) +
                  nlsNonlin 1 hs 0 1 (ψ_w τ)) := by
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [uIcc_of_le ht.1] at hτ
        have hmom_sub : controlMomentumIntegral 1 w 0 (t - τ) =
            controlMomentumIntegral 1 (constControl 1 1 0) 0 (t - τ) := by
          rw [controlMomentumIntegral_concat_of_le δ (sub_nonneg.mpr hτ.2)
              (by linarith [hτ.1, ht.2]),
            controlMomentumIntegral_constControl]
          ext j; simp
        rw [hmom_sub]; dsimp only [w]; rw [concatControl_apply_of_le (hτ.2.trans ht.2)]
      rw [hdt, hmom_t, hint_eq]
    have heq_u : EqOn ψ_w ψ_u (Icc 0 δ) :=
      eqOn_linearPotentialPropagator_of_isLiteralDuhamelSolution_u ψ₀ hδ.le hψ_w_u
    have h2δ := hψ_w.duhamel ⟨by linarith, le_rfl⟩
    have hsplit := integral_concat_eq_of_eqOn (hs := hs) ψ₀ hδ (by linarith : δ ≤ δ + δ) heq_u
    dsimp only [wEx]
    rw [h2δ, hsplit, min_eq_right (by linarith)]

/-! ### 4. Small-Time Limit of `δ⁻¹ • (ψ_w(2δ) - ψ_v(δ))` and Main Refutation -/

private def diffIntegrand (ψ₀ : StateSpace 1 1) (δ r : ℝ) : StateSpace 1 1 :=
  let ψ_u := fun t ↦ linearPotentialPropagator 1 1 1 t ψ₀
  (-Complex.I) •
    (freePropagator 1 1 (δ * (2 - r)) (fun _ ↦ 1 - r) (potentialMulOp 1 1 (ψ_u (δ * r))) -
      freePropagator 1 1 (δ * (2 - r)) (fun _ ↦ 1) (potentialMulOp 1 1 (ψ_u (δ * r))))

private theorem smul_diff_eq_integral (ψ₀ : StateSpace 1 1) {δ : ℝ} (hδ : 0 < δ) :
    δ⁻¹ • (wEx δ ψ₀ (δ + δ) -
        freePropagator 1 1 δ (fun _ ↦ 1) (linearPotentialPropagator 1 1 1 δ ψ₀)) =
      ∫ r in (0 : ℝ)..1, diffIntegrand ψ₀ δ r := by
  let w := concatControl 1 δ (constControl 1 1 0) (constControl 1 0 (fun _ ↦ 1 / δ))
  let ψ_u : ℝ → StateSpace 1 1 := fun t ↦ linearPotentialPropagator 1 1 1 t ψ₀
  have hψ_c : ContinuousOn (fun τ ↦ potentialMulOp 1 1 (ψ_u τ)) (Icc 0 δ) :=
    (potentialMulOp 1 1).continuous.comp_continuousOn
      ((continuousOn_linearPotentialPropagator_apply 1 1 1 ψ₀).mono fun _ h ↦ h.1)
  have hmom_2δ : controlMomentumIntegral 1 w 0 (δ + δ) = fun _ ↦ 1 := by
    rw [controlMomentumIntegral_concat_of_ge hδ (by linarith)]
    ext j; simp [add_sub_cancel_right, div_self hδ.ne']
  have hi_u : IntervalIntegrable (fun τ ↦
      (-Complex.I) • freePropagator 1 1 (δ - τ) 0 (potentialMulOp 1 1 (ψ_u τ))) volume 0 δ :=
    ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (-Complex.I : ℂ)) (Icc 0 δ)).smul
      (continuousOn_freePropagator_comp (continuous_const.sub continuous_id).continuousOn
        continuousOn_const hψ_c)).intervalIntegrable_of_Icc hδ.le
  have hdu_u : ψ_u δ = freePropagator 1 1 δ 0 ψ₀ +
      ∫ τ in (0 : ℝ)..δ, (-Complex.I) • freePropagator 1 1 (δ - τ) 0
        (potentialMulOp 1 1 (ψ_u τ)) := by
    have hdu := linearPotentialPropagator_duhamel 1 1 1 ψ₀ hδ.le
    simp_rw [real_one_smul] at hdu
    exact hdu
  have hU_comm : freePropagator 1 1 δ (fun _ ↦ 1)
      (∫ τ in (0 : ℝ)..δ, (-Complex.I) • freePropagator 1 1 (δ - τ) 0
        (potentialMulOp 1 1 (ψ_u τ))) =
      ∫ τ in (0 : ℝ)..δ, (-Complex.I) • freePropagator 1 1 (δ + δ - τ) (fun _ ↦ 1)
        (potentialMulOp 1 1 (ψ_u τ)) := by
    rw [← (freePropagator 1 1 δ (fun _ ↦ 1)).intervalIntegral_comp_comm hi_u]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [map_smul, ← ContinuousLinearMap.comp_apply, freePropagator_comp, add_zero,
      show δ + (δ - τ) = δ + δ - τ by ring]
  have hv_eq : freePropagator 1 1 δ (fun _ ↦ 1) (ψ_u δ) =
      freePropagator 1 1 (δ + δ) (fun _ ↦ 1) ψ₀ +
        ∫ τ in (0 : ℝ)..δ, (-Complex.I) • freePropagator 1 1 (δ + δ - τ) (fun _ ↦ 1)
          (potentialMulOp 1 1 (ψ_u τ)) := by
    rw [hdu_u, map_add, ← ContinuousLinearMap.comp_apply, freePropagator_comp, add_zero, hU_comm]
  have hmom_c : ContinuousOn (fun τ : ℝ ↦ controlMomentumIntegral 1 w 0 (δ + δ - τ)) (Icc 0 δ) := by
    refine continuousOn_pi.mpr fun _ ↦ ?_
    have hc : Continuous (fun τ : ℝ ↦ max (0 : ℝ) ((δ + δ - τ) - δ) / δ) :=
      (continuous_const.max ((continuous_const.sub continuous_id).sub continuous_const)).div_const δ
    refine hc.continuousOn.congr fun τ hτ ↦ ?_
    dsimp only [w]; rw [controlMomentumIntegral_concat_nonneg hδ (by linarith [hτ.2])]
  have hi_w : IntervalIntegrable (fun τ ↦
      (-Complex.I) • freePropagator 1 1 (δ + δ - τ) (controlMomentumIntegral 1 w 0 (δ + δ - τ))
        (potentialMulOp 1 1 (ψ_u τ))) volume 0 δ :=
    ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (-Complex.I : ℂ)) (Icc 0 δ)).smul
      (continuousOn_freePropagator_comp (continuous_const.sub continuous_id).continuousOn
        hmom_c hψ_c)).intervalIntegrable_of_Icc hδ.le
  have hi_v : IntervalIntegrable (fun τ ↦
      (-Complex.I) • freePropagator 1 1 (δ + δ - τ) (fun _ ↦ 1)
        (potentialMulOp 1 1 (ψ_u τ))) volume 0 δ :=
    ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (-Complex.I : ℂ)) (Icc 0 δ)).smul
      (continuousOn_freePropagator_comp (continuous_const.sub continuous_id).continuousOn
        continuousOn_const hψ_c)).intervalIntegrable_of_Icc hδ.le
  have hw_eq : wEx δ ψ₀ (δ + δ) =
      freePropagator 1 1 (δ + δ) (fun _ ↦ 1) ψ₀ +
        ∫ τ in (0 : ℝ)..δ, (-Complex.I) • freePropagator 1 1 (δ + δ - τ)
          (controlMomentumIntegral 1 w 0 (δ + δ - τ)) (potentialMulOp 1 1 (ψ_u τ)) := by
    dsimp only [wEx]
    rw [min_eq_right (by linarith), hmom_2δ]
  have hdiff : wEx δ ψ₀ (δ + δ) - freePropagator 1 1 δ (fun _ ↦ 1) (ψ_u δ) =
      ∫ τ in (0 : ℝ)..δ,
        ((-Complex.I) • freePropagator 1 1 (δ + δ - τ) (controlMomentumIntegral 1 w 0 (δ + δ - τ))
            (potentialMulOp 1 1 (ψ_u τ)) -
          (-Complex.I) • freePropagator 1 1 (δ + δ - τ) (fun _ ↦ 1)
            (potentialMulOp 1 1 (ψ_u τ))) := by
    rw [hw_eq, hv_eq, add_sub_add_comm, sub_self, zero_add, intervalIntegral.integral_sub hi_w hi_v]
  have hres :
      (δ • ∫ r in (0 : ℝ)..1, diffIntegrand ψ₀ δ r) =
        ∫ τ in (0 : ℝ)..δ, diffIntegrand ψ₀ δ (τ / δ) := by
    have hmul := intervalIntegral.smul_integral_comp_mul_left
      (f := fun τ ↦ diffIntegrand ψ₀ δ (τ / δ)) δ (a := 0) (b := 1)
    simp_rw [mul_zero, mul_one, mul_div_cancel_left₀ _ hδ.ne'] at hmul
    exact hmul
  have hcongr :
      (∫ τ in (0 : ℝ)..δ, diffIntegrand ψ₀ δ (τ / δ)) =
        wEx δ ψ₀ (δ + δ) - freePropagator 1 1 δ (fun _ ↦ 1) (ψ_u δ) := by
    rw [hdiff]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hδ.le] at hτ
    have hmom_τ : controlMomentumIntegral 1 w 0 (δ + δ - τ) = fun _ ↦ 1 - τ / δ := by
      dsimp only [w]
      rw [controlMomentumIntegral_concat_of_ge hδ (by linarith [hτ.2])]
      ext j; rw [show δ + δ - τ - δ = δ - τ by ring, sub_div, div_self hδ.ne']
    dsimp only [diffIntegrand, ψ_u]
    rw [hmom_τ, mul_div_cancel₀ _ hδ.ne',
      show δ * (2 - τ / δ) = δ + δ - τ by field_simp [hδ.ne']; ring, smul_sub]
  rw [← hcongr, ← hres]
  exact inv_smul_smul₀ hδ.ne' _

private def diffExt (ψ₀ : StateSpace 1 1) (δ r : ℝ) : StateSpace 1 1 :=
  (-Complex.I) •
    (freePropagator 1 1 (δ * (2 - r)) (fun _ ↦ 1 - r)
        (potentialMulOp 1 1 (linearPotentialPropagator 1 1 1 (max 0 (δ * r)) ψ₀)) -
      freePropagator 1 1 (δ * (2 - r)) (fun _ ↦ 1)
        (potentialMulOp 1 1 (linearPotentialPropagator 1 1 1 (max 0 (δ * r)) ψ₀)))

private theorem tendsto_diffIntegrand_integral (ψ₀ : StateSpace 1 1) :
    Tendsto (fun δ : ℝ ↦ ∫ r in (0 : ℝ)..1, diffIntegrand ψ₀ δ r) (𝓝[>] 0)
      (𝓝 (∫ r in (0 : ℝ)..1, diffIntegrand ψ₀ 0 r)) := by
  have hψ_c : ContinuousOn (fun p : ℝ × ℝ ↦
      potentialMulOp 1 1 (linearPotentialPropagator 1 1 1 (max 0 (p.1 * p.2)) ψ₀)) univ :=
    (potentialMulOp 1 1).continuous.comp_continuousOn
      ((continuousOn_linearPotentialPropagator_apply 1 1 1 ψ₀).comp
        (continuous_const.max (continuous_fst.mul continuous_snd)).continuousOn
        fun _ _ ↦ le_max_left _ _)
  have ht_c : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 * (2 - p.2)) univ :=
    (continuous_fst.mul (continuous_const.sub continuous_snd)).continuousOn
  have hb_c : ContinuousOn (fun p : ℝ × ℝ ↦ (fun _ : Fin 1 ↦ 1 - p.2)) univ :=
    continuousOn_pi.mpr fun _ ↦ (continuous_const.sub continuous_snd).continuousOn
  have hcont : Continuous (Function.uncurry (diffExt ψ₀)) :=
    (continuous_const : Continuous (fun _ : ℝ × ℝ ↦ (-Complex.I : ℂ))).smul
      ((continuousOn_univ.mp (continuousOn_freePropagator_comp ht_c hb_c hψ_c)).sub
        (continuousOn_univ.mp (continuousOn_freePropagator_comp ht_c
          (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ ↦ (fun _ : Fin 1 ↦ (1 : ℝ))) univ)
          hψ_c)))
  have heq : ∀ {δ : ℝ}, 0 ≤ δ →
      (∫ r in (0 : ℝ)..1, diffExt ψ₀ δ r) = ∫ r in (0 : ℝ)..1, diffIntegrand ψ₀ δ r := by
    intro δ hδ
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le zero_le_one] at hr
    dsimp only [diffExt, diffIntegrand]
    rw [max_eq_right (mul_nonneg hδ hr.1)]
  rw [← heq le_rfl]
  exact ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    hcont 0 1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (mem_of_superset self_mem_nhdsWithin fun δ hδ ↦ heq (le_of_lt hδ))

private theorem diffIntegrand_limit_ne_zero :
    (∫ r in (0 : ℝ)..1, diffIntegrand (hermiteMultiSobolev 1 1 0) 0 r) ≠ 0 := by
  let ψ₀ : StateSpace 1 1 := hermiteMultiSobolev 1 1 0
  let ev : StateSpace 1 1 →L[ℂ] ℂ :=
    evalZeroCLM ∘L BesselPotentialSpace.toZeroAtInftyCLM finrank_space_one_lt_two
  intro hL
  have hev0 : Complex.I * ev (∫ r in (0 : ℝ)..1, diffIntegrand ψ₀ 0 r) = 0 := by
    rw [hL, map_zero, mul_zero]
  have hi_0 : IntervalIntegrable (diffIntegrand ψ₀ 0) volume 0 1 := by
    have hcont : ContinuousOn (diffIntegrand ψ₀ 0) (Icc 0 1) := by
      refine (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (-Complex.I : ℂ)) _).smul ?_
      have hsub : ContinuousOn (fun r : ℝ ↦ freePropagator 1 1 0 (fun _ ↦ 1 - r)
          (potentialMulOp 1 1 ψ₀)) (Icc 0 1) :=
        continuousOn_freePropagator_comp continuousOn_const
          (continuousOn_pi.mpr fun _ ↦ (continuous_const.sub continuous_id).continuousOn)
          continuousOn_const
      have hconst : ContinuousOn (fun _ : ℝ ↦
          freePropagator 1 1 0 (fun _ ↦ 1) (potentialMulOp 1 1 ψ₀)) (Icc 0 1) :=
        continuousOn_const
      exact (hsub.sub hconst).congr fun r _ ↦ by
        dsimp only [diffIntegrand]
        simp_rw [zero_mul, linearPotentialPropagator_zero, ContinuousLinearMap.id_apply]
        rfl
    exact hcont.intervalIntegrable_of_Icc zero_le_one
  have hev_eq :
      Complex.I * ev (∫ r in (0 : ℝ)..1, diffIntegrand ψ₀ 0 r) =
        ∫ r in (0 : ℝ)..1, Complex.I * ev (diffIntegrand ψ₀ 0 r) := by
    rw [← ev.intervalIntegral_comp_comm hi_0, ← intervalIntegral.integral_const_mul]
  have hpt : ∀ r : ℝ,
      Complex.I * ev (diffIntegrand ψ₀ 0 r) =
        ((Real.pi ^ (-(1 : ℝ) / 2) *
          (Real.exp (-((1 - r) ^ 2)) - Real.exp (-1)) : ℝ) : ℂ) := by
    intro r
    dsimp only [diffIntegrand, ev]
    simp_rw [zero_mul, linearPotentialPropagator_zero, ContinuousLinearMap.id_apply]
    rw [map_smul, map_sub, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change Complex.I * ((-Complex.I) * (
      BesselPotentialSpace.toZeroAtInftyCLM finrank_space_one_lt_two
        (freePropagator 1 1 0 (fun _ ↦ 1 - r) (potentialMulOp 1 1 (hermiteMultiSobolev 1 1 0))) 0 -
      BesselPotentialSpace.toZeroAtInftyCLM finrank_space_one_lt_two
        (freePropagator 1 1 0 (fun _ ↦ 1) (potentialMulOp 1 1 (hermiteMultiSobolev 1 1 0))) 0)) =
      _
    rw [potentialMulOp_hermiteMultiSobolev_zero,
      toZeroAtInftyCLM_freePropagator_zero_schwartz,
      toZeroAtInftyCLM_freePropagator_zero_schwartz,
      zero_add, zero_add, hermiteZeroSqSchwartz_apply, hermiteZeroSqSchwartz_apply,
      hermiteMulti_zero_eq, hermiteMulti_zero_eq]
    have hnorm : ∀ b : ℝ, ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ b) : Space 1)‖ ^ 2 = b ^ 2 := fun b ↦ by
      rw [EuclideanSpace.norm_sq_eq]; simp
    have hsq_exp : ∀ b : ℝ,
        (Real.pi ^ (-(1 : ℝ) / 4) * Real.exp (-(b ^ 2) / 2)) ^ 2 =
          Real.pi ^ (-(1 : ℝ) / 2) * Real.exp (-(b ^ 2)) := fun b ↦ by
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le, ← Real.exp_nat_mul]
      congr 2 <;> ring
    have hI : ∀ z : ℂ, Complex.I * ((-Complex.I) * z) = z := fun z ↦ by
      linear_combination -z * Complex.I_sq
    rw [hnorm (1 - r), hnorm 1, Nat.cast_one,
      ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      hsq_exp (1 - r), hsq_exp 1, one_pow, ← Complex.ofReal_sub, hI]
    congr 1; ring
  rw [hev_eq] at hev0
  simp_rw [hpt, intervalIntegral.integral_ofReal, Complex.ofReal_eq_zero] at hev0
  let f : ℝ → ℝ := fun r ↦ Real.pi ^ (-(1 : ℝ) / 2) * (Real.exp (-((1 - r) ^ 2)) - Real.exp (-1))
  have hf_cont : Continuous f := by fun_prop
  have hpi : 0 < Real.pi ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hf_nn : ∀ r ∈ Ioc (0 : ℝ) 1, 0 ≤ f r := fun r hr ↦ by
    have h1 : 0 ≤ 1 - r := by linarith [hr.2]
    have h2 : 1 - r ≤ 1 := by linarith [hr.1]
    exact mul_nonneg hpi.le (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))
  have hf_1 : 0 < f 1 := by
    simp only [f, sub_self, zero_pow two_ne_zero, neg_zero, Real.exp_zero]
    exact mul_pos hpi (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
  have hpos := intervalIntegral.integral_pos zero_lt_one hf_cont.continuousOn hf_nn
    ⟨1, ⟨zero_le_one, le_rfl⟩, hf_1⟩
  exact hpos.ne' hev0

/-- **Refutation of the literal eq. (2.4) Duhamel formula with control concatenation.**
In `prop:well` (`revised_ale_2.tex:296`), the literal Duhamel formula writes
`\int_0^{t-\tau} u(s)\,ds` instead of `\int_\tau^t u(s)\,ds` in the second propagator. For the
genuine `1`-dimensional linear instance (`N = 1`, `s = 1 > 1/2`, `p = 1`, `\kappa = 0`,
`\psi_0 = h_0 \ne 0`), concatenating `u = (1, 0)` on `[0, \delta]` and `v_\delta = (0, 1/\delta)` on
`(0, \delta]` yields well-posed literal solutions whose concatenated terminal state
`\psi_w(\delta + \delta)` differs from the sequential state `\psi_v(\delta)` for some
`\delta > 0`. -/
theorem eq24_literal_violates_concatenation :
    ∃ δ : ℝ, 0 < δ ∧
      let ψ₀ : StateSpace 1 1 := hermiteMultiSobolev 1 1 0
      let hs : ((1 : ℕ) : ℝ) / 2 < (1 : ℝ) := by norm_num
      let u : ControlLaw 1 := constControl 1 1 0
      let v : ControlLaw 1 := constControl 1 0 (fun _ ↦ 1 / δ)
      let w : ControlLaw 1 := concatControl 1 δ u v
      (∃ ψ_u, IsLiteralDuhamelSolution 1 hs 0 1 u ψ₀ δ ψ_u) ∧
      (∀ ψ_u, IsLiteralDuhamelSolution 1 hs 0 1 u ψ₀ δ ψ_u →
        (∃ ψ_v, IsLiteralDuhamelSolution 1 hs 0 1 v (ψ_u δ) δ ψ_v) ∧
        (∃ ψ_w, IsLiteralDuhamelSolution 1 hs 0 1 w ψ₀ (δ + δ) ψ_w)) ∧
      ∀ (ψ_u ψ_v ψ_w : ℝ → StateSpace 1 1),
        IsLiteralDuhamelSolution 1 hs 0 1 u ψ₀ δ ψ_u →
        IsLiteralDuhamelSolution 1 hs 0 1 v (ψ_u δ) δ ψ_v →
        IsLiteralDuhamelSolution 1 hs 0 1 w ψ₀ (δ + δ) ψ_w →
        ψ_w (δ + δ) ≠ ψ_v δ := by
  let ψ₀ : StateSpace 1 1 := hermiteMultiSobolev 1 1 0
  let L : StateSpace 1 1 := ∫ r in (0 : ℝ)..1, diffIntegrand ψ₀ 0 r
  have hL_ne : L ≠ 0 := diffIntegrand_limit_ne_zero
  have hev_ne : ∀ᶠ δ : ℝ in 𝓝[>] 0, (∫ r in (0 : ℝ)..1, diffIntegrand ψ₀ δ r) ≠ 0 :=
    (tendsto_diffIntegrand_integral ψ₀).eventually (isOpen_compl_singleton.mem_nhds hL_ne)
  obtain ⟨δ, hδ_ne, hδ_pos⟩ := (hev_ne.and self_mem_nhdsWithin).exists
  have hδ : 0 < δ := hδ_pos
  refine ⟨δ, hδ, ?_, ?_, ?_⟩
  · exact ⟨fun t ↦ linearPotentialPropagator 1 1 1 t ψ₀,
      isLiteralDuhamelSolution_u_lin ψ₀ hδ.le⟩
  · intro ψ_u _
    exact ⟨(exists_and_eval_isLiteralDuhamelSolution_v (ψ_u δ) hδ).1,
      ⟨wEx δ ψ₀, (exists_and_eval_isLiteralDuhamelSolution_w ψ₀ hδ).1⟩⟩
  · intro ψ_u ψ_v ψ_w hψ_u hψ_v hψ_w heq
    have hψ_u_δ : ψ_u δ = linearPotentialPropagator 1 1 1 δ ψ₀ :=
      eqOn_linearPotentialPropagator_of_isLiteralDuhamelSolution_u ψ₀ hδ.le hψ_u ⟨hδ.le, le_rfl⟩
    have hψ_v_δ : ψ_v δ =
        freePropagator 1 1 δ (fun _ ↦ 1) (linearPotentialPropagator 1 1 1 δ ψ₀) := by
      rw [(exists_and_eval_isLiteralDuhamelSolution_v (ψ_u δ) hδ).2 ψ_v hψ_v, hψ_u_δ]
    have hψ_w_2δ : ψ_w (δ + δ) = wEx δ ψ₀ (δ + δ) :=
      (exists_and_eval_isLiteralDuhamelSolution_w ψ₀ hδ).2 ψ_w hψ_w
    have hzero : δ⁻¹ • (wEx δ ψ₀ (δ + δ) -
        freePropagator 1 1 δ (fun _ ↦ 1) (linearPotentialPropagator 1 1 1 δ ψ₀)) = 0 := by
      rw [← hψ_w_2δ, ← hψ_v_δ, heq, sub_self]
      exact smul_zero _
    rw [smul_diff_eq_integral ψ₀ hδ] at hzero
    exact hδ_ne hzero

end Papers.arxiv_2307_15819
