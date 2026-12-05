module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wafa Ahmedi, Akram Ben Aissa,
   "Stabilization of a locally transmission problems of two strongly-weakly coupled wave
   systems", arXiv:2310.08290, https://arxiv.org/abs/2310.08290. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2310_08290.AppendixAndErrata
public import Papers.arxiv_2310_08290.InterfaceAndLeftEstimates
public import Papers.arxiv_2310_08290.SpectralUniqueness
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Normed.Operator.Resolvent.Analytic
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

/-!
# Strong, Exponential, and Polynomial Stability of the Coupled Transmission System

Main stabilization theorems for the locally damped strongly-weakly coupled wave transmission
semigroup `(systemSemigroup P)` from Sections 3 and 4 of `arXiv:2310.08290v1` under standard
Lean axioms:

1. **Imaginary-axis resolvent and strong stability (`\label{pap}`, Section 3)**: compact resolvent
   `R(0, \mathcal{A})` plus imaginary-axis eigenvalue triviality gives `iℝ ⊆ ρ(\mathcal{A})` and
   strong stability via Arendt--Batty (`appendix_arendt_batty`).
2. **High-frequency resolvent-sequence contradiction (`freqResolventSeq_tendsto_zero`)**:
   assembling the subinterval energy estimates on `(0, L₀)`, `(L₀, β₂ + 3δ)`, `(β₂ + 3δ, β₃ - 2δ)`,
   and `(β₃ - 2δ, L)` forces `‖U_n‖_{\mathcal{H}} → 0` whenever `a₂ = 1` or `2 ≤ ℓ`.
3. **Exponential stability (`\label{port}`, Section 4)** for equal wave speeds `a₂ = 1` via
   Huang--Prüss (`appendix_huang_pruss`), and **polynomial `t⁻¹` energy decay (`\label{portt}`,
   Section 4)** with respect to the graph norm on `D(\mathcal{A})` via Borichev--Tomilov
   (`appendix_borichev_tomilov_isBigO`), verified jointly on concrete non-degenerate configurations
   `exampleCoeffsExp` (`a₂ = 1`) and `exampleCoeffsPoly` (`a₂ = 2 ≠ 1`).

## Main declarations

- `imag_axis_mem_resolventSet_systemOperator`: `iℝ ⊆ ρ(\mathcal{A})`.
- `systemSemigroup_strong_stability`, `systemSemigroup_tendsto_zero`: strong stability of
  `(e^{t\mathcal{A}})_{t ≥ 0}`.
- `freqResolventSeq_tendsto_zero`: `‖U_n‖_{\mathcal{H}} → 0` along any `FreqResolventSeq` when
  `a₂ = 1` or `2 ≤ ℓ`.
- `systemSemigroup_exponential_stability`, `systemSemigroup_exponential_decay_rate`: exponential
  stability when `a₂ = 1`.
- `systemSemigroup_polynomial_stability`, `systemSemigroup_isPolynomiallyStable`: polynomial
  energy decay `E(t) ≤ (C / t) ‖U₀‖²_{D(\mathcal{A})}`.
- `exampleCoeffsExp_satisfies_exponential_stability`,
  `exampleCoeffsPoly_satisfies_polynomial_stability`: joint non-vacuity witnesses.

## Source correspondence

- `\label{pap}` (lines 344–528 of `probl__me_de_transmission.tex` in `arXiv:2310.08290v1`):
  `imag_axis_mem_resolventSet_systemOperator`, `systemSemigroup_strong_stability`,
  `systemSemigroup_tendsto_zero`.
- `\label{port}` (lines 531–537, 1139–1166): `systemSemigroup_exponential_stability`,
  `systemSemigroup_exponential_decay_rate`.
- `\label{portt}` (lines 538–544, 1167–1201): `systemSemigroup_polynomial_stability`,
  `systemSemigroup_isPolynomiallyStable`. Note that `(4.1)` (`\label{c2}`, line 550) prints
  `ℓ = 1` while the proof (lines 1173–1199) and Theorem A.4 use `ℓ = 2` for the
  `O(|λ|²)` resolvent growth giving `t^{-1} = t^{-2/ℓ}` energy decay; moreover the `ℓ = 2` decay
  bound holds unconditionally for every `P : TransmissionCoefficients` (generalizing `a₂ ≠ 1`).

## Formalization notes

Lemmas 4.2–4.9 require `ValidCutoffStep P δ` (repaired from line 608, instantiated via
`defaultCutoffStep P`), and Theorem 4.2 uses the repaired `D(\mathcal{A})` graph-norm polynomial
stability formulation matching Appendix Theorem A.4; see
`Papers/arxiv_2310_08290/README.md` (`## Formalization Notes`).
-/

public section
noncomputable section
namespace Papers.arxiv_2310_08290

open Asymptotics Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open TauCeti.Semigroups
open scoped ENNReal InnerProductSpace Interval NNReal Real Topology

/-! ### Section 1: Imaginary-Axis Resolvent and Strong Stability (Theorem 3.1) -/

section StrongStability

/-- Every purely imaginary point `i μ` (`μ ∈ ℝ`) belongs to `ρ(\mathcal{A})`. -/
theorem imag_axis_mem_resolventSet_systemOperator (P : TransmissionCoefficients) (μ : ℝ) :
    ((μ : ℂ) * I) ∈ (systemOperator P).resolventSet :=
  ((systemOperator P).mem_resolventSet_iff_of_isCompactOperator_resolvent_zero
    (zero_mem_resolventSet_systemOperator P)
    (isCompactOperator_resolvent_zero_systemOperator P) ((μ : ℂ) * I)).mpr
    (eq_zero_of_systemOperator_eq_imag_smul P μ)

/-- The imaginary axis meets no spectral points of `\mathcal{A}`: `σ(\mathcal{A}) ∩ iℝ = ∅`. -/
theorem spectrum_systemOperator_inter_imag_eq_empty (P : TransmissionCoefficients) :
    (systemOperator P).spectrum ∩ Set.range (fun μ : ℝ ↦ (μ : ℂ) * I) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hz_spec, μ, hμ⟩ ↦
    ((systemOperator P).mem_spectrum_iff _).mp hz_spec
      (hμ ▸ imag_axis_mem_resolventSet_systemOperator P μ)

/-- Every purely imaginary point `i μ` belongs to the resolvent set of the complex semigroup
generator of `systemSemigroup P`. -/
theorem imag_axis_mem_resolventSet_complexGenerator (P : TransmissionCoefficients) (μ : ℝ) :
    ((μ : ℂ) * I) ∈ ((systemSemigroup P).toStronglyContinuousSemigroup.complexGenerator
      (systemSemigroup_isComplexLinear P)).resolventSet := by
  rw [complexGenerator_systemSemigroup P]
  exact imag_axis_mem_resolventSet_systemOperator P μ

/-- **Theorem 3.1**: the contraction `C₀`-semigroup `(e^{t\mathcal{A}})_{t ≥ 0}`
on `EnergySpace P` is strongly stable. -/
theorem systemSemigroup_strong_stability (P : TransmissionCoefficients) :
    IsStronglyStableContractionSemigroup (systemSemigroup P) := by
  refine appendix_arendt_batty (systemSemigroup P) (systemSemigroup_isComplexLinear P)
    (fun μ ↦ ?_) ?_
  · exact (congrArg (fun (T : EnergySpace P →ₗ.[ℂ] EnergySpace P) ↦
        ∀ x : T.domain, T x = ((μ : ℂ) * I) • (x : EnergySpace P) → (x : EnergySpace P) = 0)
      (complexGenerator_systemSemigroup P)).mpr (eq_zero_of_systemOperator_eq_imag_smul P μ)
  · rw [complexGenerator_systemSemigroup P, spectrum_systemOperator_inter_imag_eq_empty P]
    exact Set.countable_empty

/-- Explicit norm-limit formulation of **Theorem 3.1**:
`lim_{t → +∞} ‖e^{t\mathcal{A}} U₀‖_{\mathcal{H}} = 0` for every `U₀ ∈ \mathcal{H}`. -/
theorem systemSemigroup_tendsto_zero (P : TransmissionCoefficients) (U₀ : EnergySpace P) :
    Tendsto (fun t : ℝ ↦
      ‖(systemSemigroup P).toStronglyContinuousSemigroup.realOperator t U₀‖) atTop (𝓝 0) :=
  (isStronglyStableContractionSemigroup_iff_norm (systemSemigroup P)).mp
    (systemSemigroup_strong_stability P) U₀

end StrongStability

/-! ### Section 2: Energy Norm Decomposition and High-Frequency Decay -/

section EnergyAsymptoticContradiction

private lemma left_rawNormSq_eq_intervalIntegral (P : TransmissionCoefficients)
    (U : EnergySpace P) :
    P.a₁ * ‖derivIntervalL 0 P.L₀ U.u.1‖ ^ 2 + ‖U.v‖ ^ 2 +
        ‖derivIntervalL 0 P.L₀ U.y.1‖ ^ 2 + ‖U.z‖ ^ 2 =
      ∫ x in (0 : ℝ)..P.L₀, ‖U.v x‖ ^ 2 + P.a₁ * ‖derivIntervalL 0 P.L₀ U.u.1 x‖ ^ 2 +
        ‖U.z x‖ ^ 2 + ‖derivIntervalL 0 P.L₀ U.y.1 x‖ ^ 2 := by
  have hL0 := P.L₀_pos
  have hc0 : (0 : ℝ) ∈ Icc 0 P.L₀ := left_mem_Icc.mpr hL0.le
  have hd0 : P.L₀ ∈ Icc 0 P.L₀ := right_mem_Icc.mpr hL0.le
  have iv := intervalIntegrable_norm_sq_sub hL0 hc0 hd0 U.v
  have iu := (intervalIntegrable_norm_sq_sub hL0 hc0 hd0 (derivIntervalL 0 P.L₀ U.u.1)).const_mul
    P.a₁
  have iz := intervalIntegrable_norm_sq_sub hL0 hc0 hd0 U.z
  have iy := intervalIntegrable_norm_sq_sub hL0 hc0 hd0 (derivIntervalL 0 P.L₀ U.y.1)
  rw [norm_l2Interval_sq_eq_intervalIntegral hL0.le, norm_l2Interval_sq_eq_intervalIntegral hL0.le,
    norm_l2Interval_sq_eq_intervalIntegral hL0.le, norm_l2Interval_sq_eq_intervalIntegral hL0.le,
    ← intervalIntegral.integral_const_mul]
  have hadd := ((iv.add iu).add iz).add iy
  rw [intervalIntegral.integral_add ((iv.add iu).add iz) iy,
    intervalIntegral.integral_add (iv.add iu) iz,
    intervalIntegral.integral_add iv iu]
  ring

private lemma right_rawNormSq_eq_intervalIntegral (P : TransmissionCoefficients)
    (U : EnergySpace P) :
    P.a₂ * ‖derivIntervalL P.L₀ P.L U.φ.1‖ ^ 2 + ‖U.η‖ ^ 2 +
        ‖derivIntervalL P.L₀ P.L U.ψ.1‖ ^ 2 + ‖U.ξ‖ ^ 2 =
      ∫ x in P.L₀..P.L, ‖U.η x‖ ^ 2 + P.a₂ * ‖derivIntervalL P.L₀ P.L U.φ.1 x‖ ^ 2 +
        ‖U.ξ x‖ ^ 2 + ‖derivIntervalL P.L₀ P.L U.ψ.1 x‖ ^ 2 := by
  have hL := P.L₀_lt_L
  have hc0 : P.L₀ ∈ Icc P.L₀ P.L := left_mem_Icc.mpr hL.le
  have hd0 : P.L ∈ Icc P.L₀ P.L := right_mem_Icc.mpr hL.le
  have iη := intervalIntegrable_norm_sq_sub hL hc0 hd0 U.η
  have iφ := (intervalIntegrable_norm_sq_sub hL hc0 hd0
    (derivIntervalL P.L₀ P.L U.φ.1)).const_mul P.a₂
  have iξ := intervalIntegrable_norm_sq_sub hL hc0 hd0 U.ξ
  have iψ := intervalIntegrable_norm_sq_sub hL hc0 hd0 (derivIntervalL P.L₀ P.L U.ψ.1)
  rw [norm_l2Interval_sq_eq_intervalIntegral hL.le, norm_l2Interval_sq_eq_intervalIntegral hL.le,
    norm_l2Interval_sq_eq_intervalIntegral hL.le, norm_l2Interval_sq_eq_intervalIntegral hL.le,
    ← intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_add ((iη.add iφ).add iξ) iψ,
    intervalIntegral.integral_add (iη.add iφ) iξ,
    intervalIntegral.integral_add iη iφ]
  ring

private lemma mul_asymptotic_tendsto_zero {P : TransmissionCoefficients} {ℓ : ℝ} {μ : ℕ → ℝ}
    {U : ℕ → (systemOperator P).domain} (K : ℝ) (h : FreqResolventSeq P ℓ μ U)
    {ε₁ : ℕ → ℝ} (hε₁_nn : ∀ n, 0 ≤ ε₁ n)
    (hε₁_o : ε₁ =o[atTop] fun n ↦ |μ n| ^ (-min (ℓ / 2) (ℓ / 4 + 1 / 2)))
    (hcase : P.a₂ = 1 ∨ 2 ≤ ℓ) :
    Tendsto (fun n ↦ K * |P.a₂ - 1| * |μ n| * ε₁ n) atTop (𝓝 0) := by
  rcases hcase with ha₂ | hℓ2
  · simp [ha₂]
  · have hmin : 1 ≤ min (ℓ / 2) (ℓ / 4 + 1 / 2) := le_min (by linarith) (by linarith)
    have hε₁_m1 := h.isLittleO_rpow_mono (neg_le_neg hmin) hε₁_o
    rw [h.isLittleO_rpow_iff] at hε₁_m1
    have hμ_t : Tendsto (fun n ↦ |μ n| * ε₁ n) atTop (𝓝 0) := by
      refine hε₁_m1.congr fun n ↦ ?_
      rw [neg_neg, Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (hε₁_nn n)]
    simpa only [mul_zero, mul_assoc] using hμ_t.const_mul (K * |P.a₂ - 1|)

/-- Along any high-frequency resolvent sequence `(μ_n, U_n)` with `a₂ = 1` or `2 ≤ ℓ`, the
asymptotic energy estimates on `(0, L₀)` and `(L₀, L)` force `‖U_n‖_{\mathcal{H}} → 0`. -/
theorem freqResolventSeq_tendsto_zero {P : TransmissionCoefficients} {ℓ : ℝ} {μ : ℕ → ℝ}
    {U : ℕ → (systemOperator P).domain} (h : FreqResolventSeq P ℓ μ U)
    (hcase : P.a₂ = 1 ∨ 2 ≤ ℓ) :
    Tendsto (fun n ↦ ‖(U n : EnergySpace P)‖) atTop (𝓝 0) := by
  let δ := defaultCutoffStep P
  have hδ : ValidCutoffStep P δ := validCutoffStep_default P
  let m := P.β₂ + 3 * δ
  let d := P.β₃ - 2 * δ
  have hm_lt_d : m < d := hδ.add_three_lt_sub_two
  have hL0_lt_m : P.L₀ < m := P.L₀_lt_β₁.trans hδ.β₁_lt_add_three
  have hd_lt_L : d < P.L :=
    (hδ.sub_two_lt_sub_one.trans (hδ.sub_one_lt_β₃.trans P.β₃_lt_β₄)).trans P.β₄_lt_L
  have hL0I : P.L₀ ∈ Icc P.L₀ P.L := left_mem_Icc.mpr P.L₀_lt_L.le
  have hmI : m ∈ Icc P.L₀ P.L := ⟨hL0_lt_m.le, (hm_lt_d.trans hd_lt_L).le⟩
  have hdI : d ∈ Icc P.L₀ P.L := ⟨(hL0_lt_m.trans hm_lt_d).le, hd_lt_L.le⟩
  have hLI : P.L ∈ Icc P.L₀ P.L := right_mem_Icc.mpr P.L₀_lt_L.le
  let K₁ : ℝ := (4 / |P.c₂|) * (1 + (P.β₃ - 2 * δ - P.L₀) * cutoff4DerivMax P δ)
  let K₂ : ℝ := (4 / |P.c₂|) * (1 + (P.L - (P.β₂ + 3 * δ)) * cutoff5DerivMax P δ)
  let K₃ : ℝ := K₁ / (P.β₁ - P.L₀)
  obtain ⟨εL, rL, hεL_nn, hεL_o, hrL_t, hL_bd⟩ := left_subinterval_energy_asymptotic h hδ
  obtain ⟨εR1, rR1, hεR1_nn, hεR1_o, hrR1_t, hR1_bd⟩ :=
    right_energy_left_boundary_asymptotic h hδ
  obtain ⟨εR2, rR2, hεR2_nn, hεR2_o, hrR2_t, hR2_bd⟩ :=
    right_energy_right_boundary_asymptotic h hδ
  obtain ⟨εψ, rψ, hεψ_nn, hεψ_o, hrψ_t, hψ_bd⟩ := deriv_psi_cutoff_asymptotic h hδ
  obtain ⟨εξ, rξ, hεξ_nn, hεξ_o, hrξ_t, hξ_bd⟩ := xi_cutoff_asymptotic h hδ
  have hη_t : Tendsto (fun n ↦ ∫ x in P.β₂..P.β₄, ‖(U n).1.η x‖ ^ 2) atTop (𝓝 0) :=
    h.tendsto_zero_of_isLittleO_rpow_nonpos (neg_nonpos.mpr h.nonneg_ord)
      (eta_damping_isLittleO h)
  have hφ_t : Tendsto (fun n ↦ P.a₂ * ∫ x in (P.β₂ + δ)..(P.β₄ - δ),
      ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2) atTop (𝓝 0) := by
    have hmin_le : -min ℓ (ℓ / 2 + 1) ≤ 0 :=
      neg_nonpos.mpr (le_min h.nonneg_ord (by linarith [h.nonneg_ord]))
    have ht0 := h.tendsto_zero_of_isLittleO_rpow_nonpos hmin_le (deriv_phi_cutoff_isLittleO h hδ)
    simpa only [mul_zero] using ht0.const_mul P.a₂
  let bound : ℕ → ℝ := fun n ↦ (1 + P.couplingRatio) * (
    (P.L₀ * K₃ * |P.a₂ - 1| * |μ n| * εL n + rL n) +
    (K₁ * |P.a₂ - 1| * |μ n| * εR1 n + rR1 n) +
    (∫ x in P.β₂..P.β₄, ‖(U n).1.η x‖ ^ 2) +
    (P.a₂ * ∫ x in (P.β₂ + δ)..(P.β₄ - δ), ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2) +
    ((3 * |P.a₂ - 1| * |μ n| / |P.c₂|) * εξ n + rξ n) +
    ((|P.a₂ - 1| * |μ n| / |P.c₂|) * εψ n + rψ n) +
    (K₂ * |P.a₂ - 1| * |μ n| * εR2 n + rR2 n))
  have hbound_t : Tendsto bound atTop (𝓝 0) := by
    have tL := (mul_asymptotic_tendsto_zero (P.L₀ * K₃) h hεL_nn hεL_o hcase).add hrL_t
    have tR1 := (mul_asymptotic_tendsto_zero K₁ h hεR1_nn hεR1_o hcase).add hrR1_t
    have tR2 := (mul_asymptotic_tendsto_zero K₂ h hεR2_nn hεR2_o hcase).add hrR2_t
    have tξ : Tendsto (fun n ↦ (3 * |P.a₂ - 1| * |μ n| / |P.c₂|) * εξ n + rξ n) atTop (𝓝 0) := by
      have hm := mul_asymptotic_tendsto_zero (3 / |P.c₂|) h hεξ_nn hεξ_o hcase
      have hcong : Tendsto (fun n ↦ (3 * |P.a₂ - 1| * |μ n| / |P.c₂|) * εξ n) atTop (𝓝 0) :=
        hm.congr fun n ↦ by ring
      simpa only [add_zero] using hcong.add hrξ_t
    have tψ : Tendsto (fun n ↦ (|P.a₂ - 1| * |μ n| / |P.c₂|) * εψ n + rψ n) atTop (𝓝 0) := by
      have hm := mul_asymptotic_tendsto_zero (1 / |P.c₂|) h hεψ_nn hεψ_o hcase
      have hcong : Tendsto (fun n ↦ (|P.a₂ - 1| * |μ n| / |P.c₂|) * εψ n) atTop (𝓝 0) :=
        hm.congr fun n ↦ by ring
      simpa only [add_zero] using hcong.add hrψ_t
    have hsum_t := (((((tL.add tR1).add hη_t).add hφ_t).add tξ).add tψ).add tR2
    simpa only [add_zero, mul_zero] using hsum_t.const_mul (1 + P.couplingRatio)
  have hsq_t : Tendsto (fun n ↦ ‖(U n : EnergySpace P)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hbound_t
    have hc1_nn : 0 ≤ 1 + P.couplingRatio := by linarith [P.couplingRatio_pos]
    have hraw_le := (rawNormSq_equiv_energyNorm_sq P (U n : EnergySpace P)).2
    have hsplit1 := intervalIntegral_energy_right_add_split hL0_lt_m.le (hm_lt_d.trans hd_lt_L).le
      hL0I hmI hLI (w := fun _ ↦ (1 : ℝ)) continuousOn_const (U n).1
    have hsplit2 := intervalIntegral_energy_right_add_split hm_lt_d.le hd_lt_L.le hmI hdI hLI
      (w := fun _ ↦ (1 : ℝ)) continuousOn_const (U n).1
    simp only [one_mul] at hsplit1 hsplit2
    have hmid_split :
        ∫ x in m..d, ‖(U n).1.η x‖ ^ 2 + P.a₂ * ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2 +
            ‖(U n).1.ξ x‖ ^ 2 + ‖derivIntervalL P.L₀ P.L (U n).1.ψ.1 x‖ ^ 2 =
          (∫ x in m..d, ‖(U n).1.η x‖ ^ 2) +
            P.a₂ * (∫ x in m..d, ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2) +
            (∫ x in m..d, ‖(U n).1.ξ x‖ ^ 2) +
            (∫ x in m..d, ‖derivIntervalL P.L₀ P.L (U n).1.ψ.1 x‖ ^ 2) := by
      have iη := intervalIntegrable_norm_sq_sub P.L₀_lt_L hmI hdI (U n).1.η
      have iφ := (intervalIntegrable_norm_sq_sub P.L₀_lt_L hmI hdI
        (derivIntervalL P.L₀ P.L (U n).1.φ.1)).const_mul P.a₂
      have iξ := intervalIntegrable_norm_sq_sub P.L₀_lt_L hmI hdI (U n).1.ξ
      have iψ := intervalIntegrable_norm_sq_sub P.L₀_lt_L hmI hdI
        (derivIntervalL P.L₀ P.L (U n).1.ψ.1)
      rw [intervalIntegral.integral_add ((iη.add iφ).add iξ) iψ,
        intervalIntegral.integral_add (iη.add iφ) iξ,
        intervalIntegral.integral_add iη iφ,
        intervalIntegral.integral_const_mul]
    have hη_le : ∫ x in m..d, ‖(U n).1.η x‖ ^ 2 ≤ ∫ x in P.β₂..P.β₄, ‖(U n).1.η x‖ ^ 2 :=
      intervalIntegral_norm_sq_mono P.L₀_lt_L (P.L₀_lt_β₁.trans P.β₁_lt_β₂).le
        (by linarith [hδ.pos]) hm_lt_d.le
        ((hδ.sub_two_lt_sub_one.trans hδ.sub_one_lt_β₃).trans P.β₃_lt_β₄).le P.β₄_lt_L.le _
    have hφ_le : P.a₂ * ∫ x in m..d, ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2 ≤
        P.a₂ * ∫ x in (P.β₂ + δ)..(P.β₄ - δ), ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2 :=
      mul_le_mul_of_nonneg_left
        (intervalIntegral_norm_sq_mono P.L₀_lt_L ((P.L₀_lt_β₁.trans P.β₁_lt_β₂).trans
          hδ.β₂_lt_add_one).le (by linarith [hδ.pos]) hm_lt_d.le
          (hδ.sub_two_lt_sub_one.trans (hδ.sub_one_lt_β₃.trans hδ.β₃_lt_β₄_sub_one)).le
          (hδ.β₄_sub_one_lt_β₄.trans P.β₄_lt_L).le _)
        P.a₂_pos.le
    have hψ_le : ∫ x in m..d, ‖derivIntervalL P.L₀ P.L (U n).1.ψ.1 x‖ ^ 2 ≤
        ∫ x in (P.β₂ + 2 * δ)..(P.β₃ - δ), ‖derivIntervalL P.L₀ P.L (U n).1.ψ.1 x‖ ^ 2 :=
      intervalIntegral_norm_sq_mono P.L₀_lt_L
        (((P.L₀_lt_β₁.trans P.β₁_lt_β₂).trans hδ.β₂_lt_add_one).trans hδ.add_one_lt_add_two).le
        hδ.add_two_lt_add_three.le hm_lt_d.le hδ.sub_two_lt_sub_one.le
        (hδ.sub_one_lt_β₃.trans (P.β₃_lt_β₄.trans P.β₄_lt_L)).le _
    have hraw_eq : rawNormSq P (U n : EnergySpace P) =
        (∫ x in (0 : ℝ)..P.L₀, ‖(U n).1.v x‖ ^ 2 +
          P.a₁ * ‖derivIntervalL 0 P.L₀ (U n).1.u.1 x‖ ^ 2 +
          ‖(U n).1.z x‖ ^ 2 + ‖derivIntervalL 0 P.L₀ (U n).1.y.1 x‖ ^ 2) +
        (∫ x in P.L₀..P.L, ‖(U n).1.η x‖ ^ 2 + P.a₂ * ‖derivIntervalL P.L₀ P.L (U n).1.φ.1 x‖ ^ 2 +
          ‖(U n).1.ξ x‖ ^ 2 + ‖derivIntervalL P.L₀ P.L (U n).1.ψ.1 x‖ ^ 2) := by
      rw [rawNormSq_def]
      linear_combination left_rawNormSq_eq_intervalIntegral P (U n).1 +
        right_rawNormSq_eq_intervalIntegral P (U n).1
    refine hraw_le.trans (mul_le_mul_of_nonneg_left ?_ hc1_nn)
    have bL := hL_bd n; have bR1 := hR1_bd n; have bR2 := hR2_bd n
    have bψ := hψ_bd n; have bξ := hξ_bd n
    dsimp only [K₃, K₁, K₂] at bL bR1 bR2 ⊢
    linarith
  have hsqrt : Tendsto (fun n ↦ Real.sqrt (‖(U n : EnergySpace P)‖ ^ 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsq_t
  exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)

end EnergyAsymptoticContradiction

/-! ### Section 3: Exponential and Polynomial Stability (Theorems 4.1 and 4.2) -/

section ExponentialAndPolynomialStability

private lemma linearPMap_apply_eq_of_eq {E : Type*} [AddCommGroup E] [Module ℂ E]
    {T₁ T₂ : E →ₗ.[ℂ] E} (h : T₁ = T₂) {x : E} (hx₁ : x ∈ T₁.domain) (hx₂ : x ∈ T₂.domain) :
    T₁ ⟨x, hx₁⟩ = T₂ ⟨x, hx₂⟩ := by
  subst h; rfl

private lemma continuous_norm_resolvent_imag (P : TransmissionCoefficients) :
    Continuous (fun μ : ℝ ↦ ‖LinearPMap.resolvent (systemOperator P) ((μ : ℂ) * I)‖) :=
  continuous_norm.comp <| continuous_iff_continuousAt.mpr fun μ ↦
    ContinuousAt.comp (f := fun t : ℝ ↦ (t : ℂ) * I)
      (LinearPMap.analyticOnNhd_resolvent (systemOperator P) _
        (imag_axis_mem_resolventSet_systemOperator P μ)).continuousAt
      ((Complex.continuous_ofReal.mul continuous_const).continuousAt)

private lemma resolvent_imag_poly_bound (P : TransmissionCoefficients) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hcase : P.a₂ = 1 ∨ 2 ≤ ℓ) :
    ∃ K > (0 : ℝ), ∀ μ : ℝ, 1 ≤ |μ| →
      ‖LinearPMap.resolvent (systemOperator P) ((μ : ℂ) * I)‖ ≤ K * |μ| ^ ℓ := by
  by_contra! hnot
  have hstep : ∀ n : ℕ, ∃ (μ : ℝ) (U : (systemOperator P).domain),
      1 ≤ |μ| ∧ ‖(U : EnergySpace P)‖ = 1 ∧
      ‖((|μ| ^ ℓ : ℝ) : ℂ) • (((μ : ℂ) * I) • (U : EnergySpace P) - systemOperator P U)‖ ≤
        ((n : ℝ) + 1)⁻¹ := fun n ↦ by
    obtain ⟨μ, hμ1, hlt⟩ := hnot ((n : ℝ) + 1) (by positivity)
    set T := LinearPMap.resolvent (systemOperator P) ((μ : ℂ) * I)
    have hpow_pos : 0 < |μ| ^ ℓ :=
      Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hμ1) ℓ
    have hcoeff_nn : 0 ≤ ((n : ℝ) + 1) * |μ| ^ ℓ := by positivity
    have hy_ex : ∃ y : EnergySpace P, ((n : ℝ) + 1) * |μ| ^ ℓ * ‖y‖ < ‖T y‖ := by
      by_contra! hle
      exact hlt.not_ge (ContinuousLinearMap.opNorm_le_bound T hcoeff_nn hle)
    obtain ⟨y, hy⟩ := hy_ex
    let W := T y
    have hW_pos : 0 < ‖W‖ :=
      lt_of_le_of_lt (mul_nonneg hcoeff_nn (norm_nonneg y)) hy
    have hW_dom : W ∈ (systemOperator P).domain :=
      LinearPMap.resolvent_mem_domain (imag_axis_mem_resolventSet_systemOperator P μ) y
    let U : (systemOperator P).domain := ((‖W‖⁻¹ : ℝ) : ℂ) • ⟨W, hW_dom⟩
    have hU_norm : ‖(U : EnergySpace P)‖ = 1 := by
      rw [Submodule.coe_smul_of_tower, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hW_pos), inv_mul_cancel₀ hW_pos.ne']
    have hres_eq : ((μ : ℂ) * I) • (U : EnergySpace P) - systemOperator P U =
        ((‖W‖⁻¹ : ℝ) : ℂ) • y := by
      have hsm := LinearPMap.smul_sub_apply_resolvent
        (imag_axis_mem_resolventSet_systemOperator P μ) y
      change ((μ : ℂ) * I) • W - systemOperator P ⟨W, hW_dom⟩ = y at hsm
      rw [show (U : EnergySpace P) = ((‖W‖⁻¹ : ℝ) : ℂ) • W from rfl,
        (systemOperator P).map_smul, smul_comm, ← smul_sub, hsm]
    refine ⟨μ, U, hμ1, hU_norm, ?_⟩
    rw [hres_eq, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpow_pos,
      abs_of_pos (inv_pos.mpr hW_pos)]
    have hdiv : |μ| ^ ℓ * (‖W‖⁻¹ * ‖y‖) = (|μ| ^ ℓ * ‖y‖) / ‖W‖ := by ring
    rw [hdiv, div_le_iff₀ hW_pos]
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hy' : |μ| ^ ℓ * ‖y‖ < ((n : ℝ) + 1)⁻¹ * ‖W‖ := by
      rw [inv_mul_eq_div, lt_div_iff₀' hn_pos]; linarith
    exact hy'.le.trans_eq (by ring)
  choose μ U hμ1 hU_norm hF_le using hstep
  have hμ_top : Tendsto (fun n ↦ |μ n|) atTop atTop := by
    rw [tendsto_atTop]
    intro R
    rw [eventually_atTop]
    set R' : ℝ := max R 1
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-R') R') (continuous_norm_resolvent_imag P).continuousOn
    refine ⟨Nat.ceil (max M₀ 0) + 1, fun n hn ↦ ?_⟩
    have hpow_ge : 1 ≤ |μ n| ^ ℓ := Real.one_le_rpow (hμ1 n) hℓ
    have hpow_pos : 0 < |μ n| ^ ℓ := zero_lt_one.trans_le hpow_ge
    have hM₀_lt : M₀ < (n : ℝ) + 1 := by
      have hceil : max M₀ 0 ≤ (Nat.ceil (max M₀ 0) : ℝ) := Nat.le_ceil _
      have hn' : (Nat.ceil (max M₀ 0) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [le_max_left M₀ 0]
    have hM₀_lt_res : M₀ < ‖LinearPMap.resolvent (systemOperator P) ((μ n : ℂ) * I)‖ := by
      let z : EnergySpace P := ((μ n : ℂ) * I) • (U n : EnergySpace P) - systemOperator P (U n)
      have hz_eq : LinearPMap.resolvent (systemOperator P) ((μ n : ℂ) * I) z =
          (U n : EnergySpace P) :=
        LinearPMap.resolvent_smul_sub_apply
          (imag_axis_mem_resolventSet_systemOperator P (μ n)) (U n)
      have h1_le : 1 ≤ ‖LinearPMap.resolvent (systemOperator P) ((μ n : ℂ) * I)‖ * ‖z‖ := by
        rw [← hU_norm n, ← hz_eq]
        exact (LinearPMap.resolvent (systemOperator P) ((μ n : ℂ) * I)).le_opNorm z
      have hFn := hF_le n
      change ‖((|μ n| ^ ℓ : ℝ) : ℂ) • z‖ ≤ ((n : ℝ) + 1)⁻¹ at hFn
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpow_pos] at hFn
      have hz_le : ‖z‖ ≤ ((n : ℝ) + 1)⁻¹ :=
        (le_mul_of_one_le_left (norm_nonneg z) hpow_ge).trans hFn
      have h1_inv : 1 ≤
          ‖LinearPMap.resolvent (systemOperator P) ((μ n : ℂ) * I)‖ * ((n : ℝ) + 1)⁻¹ :=
        h1_le.trans (mul_le_mul_of_nonneg_left hz_le (norm_nonneg _))
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn_le := mul_le_mul_of_nonneg_right h1_inv hn_pos.le
      rw [one_mul, mul_assoc, inv_mul_cancel₀ hn_pos.ne', mul_one] at hn_le
      exact hM₀_lt.trans_le hn_le
    have hnot_mem : μ n ∉ Icc (-R') R' := fun hmem ↦ by
      have hbd := hM₀ (μ n) hmem
      rw [Real.norm_of_nonneg (norm_nonneg _)] at hbd
      linarith
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot_mem
    have hR'_lt : R' < |μ n| := hnot_mem.elim
      (fun hlt ↦ lt_of_lt_of_le (by linarith) (neg_le_abs _))
      (fun hlt ↦ lt_of_lt_of_le hlt (le_abs_self _))
    exact (le_max_left R 1).trans hR'_lt.le
  have hF_t : Tendsto (freqResidual P ℓ μ U) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (freqResidual_def P ℓ μ U n).symm ▸ hF_le n) ?_
    simpa only [Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hseq : FreqResolventSeq P ℓ μ U :=
    FreqResolventSeq.of_norm_eq_one hℓ
      (fun n ↦ abs_pos.mp (lt_of_lt_of_le zero_lt_one (hμ1 n))) hμ_top hU_norm hF_t
  have hU_t := freqResolventSeq_tendsto_zero hseq hcase
  have h1_eq_0 : (1 : ℝ) = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hU_norm n).symm) hU_t
  exact one_ne_zero h1_eq_0

/-- Uniform imaginary-axis resolvent bound when `a₂ = 1`. -/
theorem systemSemigroup_resolvent_bounded_imag (P : TransmissionCoefficients) (ha₂ : P.a₂ = 1) :
    BddAbove (Set.range fun μ : ℝ ↦
      ‖LinearPMap.resolvent (systemOperator P) ((μ : ℂ) * I)‖) := by
  obtain ⟨K, _, hK⟩ := resolvent_imag_poly_bound P le_rfl (Or.inl ha₂)
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1) (continuous_norm_resolvent_imag P).continuousOn
  refine ⟨max K₀ K, ?_⟩
  rintro _ ⟨μ, rfl⟩
  by_cases hμ : μ ∈ Icc (-1 : ℝ) 1
  · have h1 := hK₀ μ hμ
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left K₀ K)
  · rw [mem_Icc, not_and_or, not_le, not_le] at hμ
    have hμ1 : 1 ≤ |μ| := hμ.elim (fun h ↦ by linarith [neg_le_abs μ])
      (fun h ↦ h.le.trans (le_abs_self μ))
    have h1 := hK μ hμ1
    rw [Real.rpow_zero, mul_one] at h1
    exact h1.trans (le_max_right K₀ K)

/-- **Theorem 4.1**: when `a₂ = 1`, the contraction `C₀`-semigroup
`(e^{t\mathcal{A}})_{t ≥ 0}` is exponentially stable (`‖e^{t\mathcal{A}} U₀‖ ≤ M e^{-ε t} ‖U₀‖`). -/
theorem systemSemigroup_exponential_stability (P : TransmissionCoefficients) (ha₂ : P.a₂ = 1) :
    IsExponentiallyStableContractionSemigroup (systemSemigroup P) := by
  rw [appendix_huang_pruss (systemSemigroup P) (systemSemigroup_isComplexLinear P)
    (imag_axis_mem_resolventSet_complexGenerator P), complexGenerator_systemSemigroup P]
  exact systemSemigroup_resolvent_bounded_imag P ha₂

/-- Explicit `M ≥ 1` decay rate form of **Theorem 4.1**: when `a₂ = 1`, there
exist `M ≥ 1` and `ε > 0` independent of `U₀ ∈ \mathcal{H}` with
`‖e^{t\mathcal{A}} U₀‖_{\mathcal{H}} ≤ M e^{-ε t} ‖U₀‖_{\mathcal{H}}` for all `t ≥ 0`. -/
theorem systemSemigroup_exponential_decay_rate (P : TransmissionCoefficients) (ha₂ : P.a₂ = 1) :
    ∃ M ≥ (1 : ℝ), ∃ ε > (0 : ℝ), ∀ t ≥ (0 : ℝ), ∀ U₀ : EnergySpace P,
      ‖(systemSemigroup P).toStronglyContinuousSemigroup.realOperator t U₀‖ ≤
        M * Real.exp (-ε * t) * ‖U₀‖ := by
  have hexp := (isExponentiallyStableContractionSemigroup_iff_isUniformlyExponentiallyStable
    (systemSemigroup P)).mp (systemSemigroup_exponential_stability P ha₂)
  obtain ⟨ε, hε, M, hb⟩ :=
    (systemSemigroup P).toStronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff.mp hexp
  refine ⟨M, hb.one_le, ε, hε, fun t ht U₀ ↦ ?_⟩
  exact (((systemSemigroup P).toStronglyContinuousSemigroup.realOperator t).le_opNorm U₀).trans
    (mul_le_mul_of_nonneg_right (hb.bound t ht) (norm_nonneg U₀))

/-- Quadratic imaginary-axis resolvent growth `‖(i μ I - \mathcal{A})⁻¹‖ = O(|μ|²)` as
`|μ| → ∞`. -/
theorem systemSemigroup_resolvent_quad_isBigO (P : TransmissionCoefficients) :
    (fun μ : ℝ ↦ ‖LinearPMap.resolvent (systemOperator P) ((μ : ℂ) * I)‖) =O[cocompact ℝ]
      (fun μ : ℝ ↦ |μ| ^ (2 : ℝ)) := by
  obtain ⟨K, _, hK⟩ := resolvent_imag_poly_bound P (by norm_num) (Or.inr le_rfl)
  rw [Asymptotics.isBigO_iff]
  refine ⟨K, ?_⟩
  rw [cocompact_eq_atBot_atTop, eventually_sup]
  have hbd : ∀ μ : ℝ, 1 ≤ |μ| →
      ‖‖LinearPMap.resolvent (systemOperator P) ((μ : ℂ) * I)‖‖ ≤ K * ‖|μ| ^ (2 : ℝ)‖ :=
    fun μ hμ1 ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity)]
      exact hK μ hμ1
  exact ⟨(eventually_le_atBot (-1)).mono fun μ hμ ↦ hbd μ (by linarith [neg_le_abs μ]),
    (eventually_ge_atTop 1).mono fun μ hμ ↦ hbd μ (hμ.trans (le_abs_self μ))⟩

/-- **Theorem 4.2**: there exists `C > 0` such that for every
`U₀ ∈ D(\mathcal{A})` and every `t > 0`, `E(e^{t\mathcal{A}} U₀) ≤ (C / t) ‖U₀‖²_{D(\mathcal{A})}`
(valid unconditionally for every `P : TransmissionCoefficients`, in particular when `a₂ ≠ 1`). -/
theorem systemSemigroup_polynomial_stability (P : TransmissionCoefficients) :
    ∃ C > (0 : ℝ), ∀ t > (0 : ℝ), ∀ U₀ : (systemOperator P).domain,
      systemEnergy P
        ((systemSemigroup P).toStronglyContinuousSemigroup.realOperator t (U₀ : EnergySpace P)) ≤
        (C / t) * graphNormSq P U₀ := by
  have hbig :
      (fun μ : ℝ ↦ ‖LinearPMap.resolvent
        ((systemSemigroup P).toStronglyContinuousSemigroup.complexGenerator
          (systemSemigroup_isComplexLinear P)) ((μ : ℂ) * I)‖) =O[cocompact ℝ]
        (fun μ : ℝ ↦ |μ| ^ (2 : ℝ)) := by
    rw [complexGenerator_systemSemigroup P]
    exact systemSemigroup_resolvent_quad_isBigO P
  obtain ⟨C₁, hC₁_pos, hdecay⟩ :=
    (appendix_borichev_tomilov_isBigO (systemSemigroup P) (systemSemigroup_isComplexLinear P)
      (imag_axis_mem_resolventSet_complexGenerator P) (by norm_num : (0 : ℝ) < 2)).mp hbig
  refine ⟨C₁ / 2, half_pos hC₁_pos, fun t ht U₀ ↦ ?_⟩
  have hgen := complexGenerator_systemSemigroup P
  have hU₀' : (U₀ : EnergySpace P) ∈
      ((systemSemigroup P).toStronglyContinuousSemigroup.complexGenerator
        (systemSemigroup_isComplexLinear P)).domain := by
    rw [hgen]; exact U₀.2
  have happly : (systemSemigroup P).toStronglyContinuousSemigroup.complexGenerator
      (systemSemigroup_isComplexLinear P) ⟨(U₀ : EnergySpace P), hU₀'⟩ = systemOperator P U₀ :=
    linearPMap_apply_eq_of_eq hgen hU₀' U₀.2
  have h1 := hdecay t ht ⟨(U₀ : EnergySpace P), hU₀'⟩
  rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one] at h1
  rw [systemEnergy_def, graphNormSq_def]
  have hhalf := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hgraph_eq : ‖(U₀ : EnergySpace P)‖ ^ 2 +
      ‖(systemSemigroup P).toStronglyContinuousSemigroup.complexGenerator
        (systemSemigroup_isComplexLinear P) ⟨(U₀ : EnergySpace P), hU₀'⟩‖ ^ 2 =
      ‖(U₀ : EnergySpace P)‖ ^ 2 + ‖systemOperator P U₀‖ ^ 2 := by
    rw [happly]
  rw [hgraph_eq] at hhalf
  calc (1 / 2) * ‖(systemSemigroup P).toStronglyContinuousSemigroup.realOperator t
          (U₀ : EnergySpace P)‖ ^ 2
      ≤ (1 / 2) * ((C₁ / t) * (‖(U₀ : EnergySpace P)‖ ^ 2 + ‖systemOperator P U₀‖ ^ 2)) := hhalf
    _ = ((C₁ / 2) / t) * (‖(U₀ : EnergySpace P)‖ ^ 2 + ‖systemOperator P U₀‖ ^ 2) := by ring

/-- Graph-norm `IsPolynomiallyStableContractionSemigroup` formulation of **Theorem 4.2**
(`‖e^{t\mathcal{A}} U₀‖ ≤ C t^{-1/2} ‖U₀‖_{D(\mathcal{A})}`). -/
theorem systemSemigroup_isPolynomiallyStable (P : TransmissionCoefficients) :
    IsPolynomiallyStableContractionSemigroup (systemSemigroup P)
      (systemSemigroup_isComplexLinear P) := by
  rw [isPolynomiallyStableContractionSemigroup_iff]
  obtain ⟨C, hC_pos, hdecay⟩ := systemSemigroup_polynomial_stability P
  refine ⟨Real.sqrt (2 * C), Real.sqrt_pos.mpr (by positivity), 1 / 2, by norm_num,
    fun t ht U₀ ↦ ?_⟩
  have hU₀' : (U₀ : EnergySpace P) ∈ (systemOperator P).domain := by
    rw [← complexGenerator_systemSemigroup P]; exact U₀.2
  have happly : (systemSemigroup P).toStronglyContinuousSemigroup.complexGenerator
      (systemSemigroup_isComplexLinear P) U₀ = systemOperator P ⟨(U₀ : EnergySpace P), hU₀'⟩ :=
    linearPMap_apply_eq_of_eq (complexGenerator_systemSemigroup P) U₀.2 hU₀'
  have hd := hdecay t ht ⟨(U₀ : EnergySpace P), hU₀'⟩
  rw [systemEnergy_def, graphNormSq_def] at hd
  dsimp only at hd
  have hsq : ‖(systemSemigroup P).toStronglyContinuousSemigroup.realOperator t
        (U₀ : EnergySpace P)‖ ^ 2 ≤
      (2 * C / t) *
        (‖(U₀ : EnergySpace P)‖ ^ 2 + ‖systemOperator P ⟨(U₀ : EnergySpace P), hU₀'⟩‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 2)
    calc ‖(systemSemigroup P).toStronglyContinuousSemigroup.realOperator t
          (U₀ : EnergySpace P)‖ ^ 2
        = 2 * (1 / 2 * ‖(systemSemigroup P).toStronglyContinuousSemigroup.realOperator t
            (U₀ : EnergySpace P)‖ ^ 2) := by ring
      _ ≤ 2 * (C / t * (‖(U₀ : EnergySpace P)‖ ^ 2 +
            ‖systemOperator P ⟨(U₀ : EnergySpace P), hU₀'⟩‖ ^ 2)) := hmul
      _ = (2 * C / t) * (‖(U₀ : EnergySpace P)‖ ^ 2 +
            ‖systemOperator P ⟨(U₀ : EnergySpace P), hU₀'⟩‖ ^ 2) := by ring
  have htr : t ^ (-(1 / 2 : ℝ)) = (Real.sqrt t)⁻¹ := by
    rw [Real.rpow_neg ht.le, Real.sqrt_eq_rpow]
  have hsq_rhs : (Real.sqrt (2 * C) * t ^ (-(1 / 2 : ℝ)) *
        Real.sqrt (‖(U₀ : EnergySpace P)‖ ^ 2 +
          ‖(systemSemigroup P).toStronglyContinuousSemigroup.complexGenerator
            (systemSemigroup_isComplexLinear P) U₀‖ ^ 2)) ^ 2 =
      (2 * C / t) *
        (‖(U₀ : EnergySpace P)‖ ^ 2 + ‖systemOperator P ⟨(U₀ : EnergySpace P), hU₀'⟩‖ ^ 2) := by
    rw [happly, htr, mul_pow, mul_pow, Real.sq_sqrt (by positivity), inv_pow,
      Real.sq_sqrt ht.le, Real.sq_sqrt (by positivity), div_eq_mul_inv]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (hsq.trans_eq hsq_rhs.symm)

/-! ### Section 4: Joint Non-Vacuity Witnesses -/

/-- Joint non-vacuity check in the equal-wave-speed regime (`a₂ = 1`): `exampleCoeffsExp` has a
nonzero `D(\mathcal{A})` state and satisfies strong and exponential stability simultaneously. -/
theorem exampleCoeffsExp_satisfies_exponential_stability :
    exampleCoeffsExp.a₂ = 1 ∧
      IsStronglyStableContractionSemigroup (systemSemigroup exampleCoeffsExp) ∧
      IsExponentiallyStableContractionSemigroup (systemSemigroup exampleCoeffsExp) ∧
      (exampleDomainState exampleCoeffsExp : EnergySpace exampleCoeffsExp) ≠ 0 :=
  ⟨exampleCoeffsExp_a₂, systemSemigroup_strong_stability exampleCoeffsExp,
    systemSemigroup_exponential_stability exampleCoeffsExp exampleCoeffsExp_a₂,
    exampleDomainState_ne_zero exampleCoeffsExp⟩

/-- Joint non-vacuity check in the distinct-wave-speed regime (`a₂ ≠ 1`): `exampleCoeffsPoly`
has `a₂ = 2 ≠ 1`, a nonzero `D(\mathcal{A})` state, strong stability, and `O(t⁻¹)` energy decay. -/
theorem exampleCoeffsPoly_satisfies_polynomial_stability :
    exampleCoeffsPoly.a₂ ≠ 1 ∧
      IsStronglyStableContractionSemigroup (systemSemigroup exampleCoeffsPoly) ∧
      (∃ C > (0 : ℝ), ∀ t > (0 : ℝ), ∀ U₀ : (systemOperator exampleCoeffsPoly).domain,
        systemEnergy exampleCoeffsPoly
          ((systemSemigroup exampleCoeffsPoly).toStronglyContinuousSemigroup.realOperator t
            (U₀ : EnergySpace exampleCoeffsPoly)) ≤
          (C / t) * graphNormSq exampleCoeffsPoly U₀) ∧
      (exampleDomainState exampleCoeffsPoly : EnergySpace exampleCoeffsPoly) ≠ 0 :=
  ⟨exampleCoeffsPoly_a₂_ne_one, systemSemigroup_strong_stability exampleCoeffsPoly,
    systemSemigroup_polynomial_stability exampleCoeffsPoly,
    exampleDomainState_ne_zero exampleCoeffsPoly⟩

end ExponentialAndPolynomialStability

end Papers.arxiv_2310_08290
end
